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

public import Papers.arxiv_2001_06936.TwistedConvolution
public import Papers.arxiv_2001_06936.TypeSetRegions

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2001_06936.TypeSetNecessary

/-!
# Pool's Universal $L^2$ Twisted-Convolution Bound and Remark 8 Counterexamples

This module formalizes:

1. **Pool's universal $L^2(\mathbb{R}^{2n})$ inequality for $\lambda$-twisted convolution**:
   for all $n \in \mathbb{N}$, $\lambda \ne 0$, and $f, g \in L^1(\mathbb{R}^{2n}) \cap
   L^2(\mathbb{R}^{2n})$,
   $$\|f \times_\lambda g\|_{L^2(\mathbb{R}^{2n})} \le \pi^{n/2} |\lambda|^{-n/2}
   \|f\|_{L^2(\mathbb{R}^{2n})} \|g\|_{L^2(\mathbb{R}^{2n})},$$
   without any determinant hypothesis on a quadratic phase matrix.
2. **Remark 8 degenerate diagonal examples and the $n = 2$ consecutive-pair counterexample**:
   explicit symmetric diagonal matrices `degenerateDiagMatrix n` with
   $\det(2 A \pm J) = 0$ from Lemma 1, and a complete proof that for $n = 2$ the literal
   consecutive-block pairing $A_{\mathrm{consec}} = \mathrm{diag}(1/2, 1/2, -1/2, -1/2)$ with
   symplectic matrix $J$ from Eq. (1) violates $(5/6, 1/6) \in E_{\nu_0}$ for every smooth radial
   cut-off $\eta$.

## Main declarations

- `Papers.arxiv_2001_06936.eLpNorm_twistedConv_two_le`.
- `Papers.arxiv_2001_06936.det_two_smul_diagonal_add_symplecticJ`,
  `Papers.arxiv_2001_06936.det_two_smul_diagonal_sub_symplecticJ`,
  `Papers.arxiv_2001_06936.det_two_smul_diagonal_add_symplecticJ_eq_zero_iff`,
  `Papers.arxiv_2001_06936.degenerateDiagMatrix`,
  `Papers.arxiv_2001_06936.isSymm_degenerateDiagMatrix`,
  `Papers.arxiv_2001_06936.det_two_smul_degenerateDiagMatrix_add_symplecticJ`,
  `Papers.arxiv_2001_06936.det_two_smul_degenerateDiagMatrix_sub_symplecticJ`.
- `Papers.arxiv_2001_06936.consecutivePairMatrixTwo`,
  `Papers.arxiv_2001_06936.isSymm_consecutivePairMatrixTwo`,
  `Papers.arxiv_2001_06936.quadForm_consecutivePairMatrixTwo`,
  `Papers.arxiv_2001_06936.det_two_smul_consecutivePairMatrixTwo_add_symplecticJ`,
  `Papers.arxiv_2001_06936.typeSet_consecutivePairMatrixTwo_bound`,
  `Papers.arxiv_2001_06936.bestVertex_notMem_typeSet_consecutivePairMatrixTwo`,
  `Papers.arxiv_2001_06936.typeSet_consecutivePairMatrixTwo_ne_typeTriangle`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 2 (`L220–L241`): universal $L^2$ twisted-convolution bound
    (`eLpNorm_twistedConv_two_le`).
  - Section 3, Remark 8 (`L386–L391`, `L108`): degenerate diagonal examples from Lemma 1 and
    the consecutive-pair vs. symplectic-pair discrepancy at $n = 2$.

## Implementation notes

- In Remark 8 (`L387–L391`), the claim that $\varphi(y) = \sum_{j=1}^n \alpha_j |y_j|^2$
  ($y_j \in \mathbb{R}^2$) always yields $E_{\nu_0} = \mathrm{typeTriangle}\,n$ irrespective of
  $\det(2A \pm J)$ relies on the block-diagonal symplectic matrix of Godoy--Rocha (2013) rather
  than Eq. (1)'s $J = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$; under Eq. (1),
  $A_{\mathrm{consec}} = \mathrm{diag}(1/2, 1/2, -1/2, -1/2)$ satisfies $\det(2A + J) = 0$ and
  excludes `bestVertex 2 = (5/6, 1/6)` from $E_{\nu_0}$
  (`typeSet_consecutivePairMatrixTwo_ne_typeTriangle`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2001_06936

/-! ### 1. Pool's Universal $L^2(\mathbb{R}^{2n})$ Inequality for $\lambda$-Twisted Convolution -/

section PoolTwistedConvolution

private noncomputable def splitLinIso (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * n)) where
  toFun uv := WithLp.toLp 2 (fun i : Fin (2 * n) ↦
    if h : i.val < n then uv.fst ⟨i.val, h⟩ else uv.snd ⟨i.val - n, by omega⟩)
  invFun x := WithLp.toLp 2
    (WithLp.toLp 2 (fun j : Fin n ↦ x ⟨j.val, by omega⟩),
     WithLp.toLp 2 (fun j : Fin n ↦ x ⟨n + j.val, by omega⟩))
  left_inv uv := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp [Fin.is_lt, show ¬ n + i.val < n by omega]
  right_inv x := by
    apply PiLp.ext; intro i; dsimp only; split_ifs with h
    · rfl
    · exact congrArg x (Fin.ext (by dsimp; omega))
  map_add' u v := by
    apply PiLp.ext; intro i; dsimp only; split_ifs with h <;> simp [h]
  map_smul' c u := by
    apply PiLp.ext; intro i; dsimp only; split_ifs with h <;> simp [h]
  norm_map' uv := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← (sumEquivTwoMul n).sum_comp, Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [sumEquivTwoMul_apply_left, Fin.is_lt]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        simp [sumEquivTwoMul_apply_right, show ¬ n + j.val < n by omega]

private noncomputable def splitEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin (2 * n)) :=
  (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).trans
    (splitLinIso n).toMeasurableEquiv

private lemma splitEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (splitEquiv n) (volume.prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  exact (splitLinIso n).measurePreserving.comp (WithLp.volume_preserving_toLp _ _)

private lemma splitEquiv_sub {n : ℕ}
    (a b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    splitEquiv n a - splitEquiv n b = splitEquiv n (a - b) := by
  change (splitLinIso n) (WithLp.toLp 2 a) - (splitLinIso n) (WithLp.toLp 2 b) =
    (splitLinIso n) (WithLp.toLp 2 (a - b))
  rw [← map_sub]; rfl

private lemma symplecticForm_splitEquiv {n : ℕ} (u v p q : EuclideanSpace ℝ (Fin n)) :
    symplecticForm n (splitEquiv n (u, v)) (splitEquiv n (p, q)) =
      inner ℝ u q - inner ℝ v p := by
  have hl (a b : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
      splitEquiv n (a, b) ⟨j.val, by omega⟩ = a j := by
    change (splitLinIso n (WithLp.toLp 2 (a, b))) ⟨j.val, by omega⟩ = a j
    simp [splitLinIso, Fin.is_lt]
  have hr (a b : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
      splitEquiv n (a, b) ⟨n + j.val, by omega⟩ = b j := by
    change (splitLinIso n (WithLp.toLp 2 (a, b))) ⟨n + j.val, by omega⟩ = b j
    simp [splitLinIso, show ¬ n + j.val < n by omega]
  rw [symplecticForm_eq_sub, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
  simp only [star_trivial, hl, hr, mul_comm]

private lemma enorm_exp_I_mul_ofReal (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ))‖ₑ = 1 := by
  rw [← ofReal_norm, Complex.norm_exp]
  simp

private noncomputable def weylKernel {n : ℕ} (lam : ℝ)
    (h : EuclideanSpace ℝ (Fin (2 * n)) → ℂ) (x y : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ v : EuclideanSpace ℝ (Fin n),
    h (splitEquiv n (x - y, v)) *
      Complex.exp (Complex.I * (lam : ℂ) * (inner ℝ (x + y) v : ℂ))

private lemma measurable_weylKernel {n : ℕ} (lam : ℝ)
    {h : EuclideanSpace ℝ (Fin (2 * n)) → ℂ} (hh : Measurable h) :
    Measurable (Function.uncurry (weylKernel lam h)) := by
  have hm : Measurable (Function.uncurry fun
      (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) ↦
      h (splitEquiv n (p.1 - p.2, v)) *
        Complex.exp (Complex.I * (lam : ℂ) * (inner ℝ (p.1 + p.2) v : ℂ))) :=
    (hh.comp ((splitEquiv n).measurable.comp
      ((measurable_fst.comp measurable_fst |>.sub (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd))).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (((continuous_fst.comp continuous_fst |>.add
            (continuous_snd.comp continuous_fst)).inner continuous_snd).measurable))))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma weylKernel_eq_smul_bochnerFourier {n : ℕ} (lam : ℝ)
    (h : EuclideanSpace ℝ (Fin (2 * n)) → ℂ) (x y : EuclideanSpace ℝ (Fin n)) :
    weylKernel lam h x y =
      ((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) •
        bochnerFourier (fun v ↦ h (splitEquiv n (x - y, v))) ((-lam) • (x + y)) := by
  rw [weylKernel, bochnerFourier_def, finrank_euclideanSpace_fin, smul_smul,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi),
    show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_smul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, real_inner_smul_right, real_inner_comm]
  congr 2; push_cast; ring

private lemma lintegral_enorm_sq_weylKernel {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {h : EuclideanSpace ℝ (Fin (2 * n)) → ℂ} (hh_meas : Measurable h)
    (hh1 : Integrable h) (hh2 : MemLp h 2) :
    ∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖weylKernel lam h p.1 p.2‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (Real.pi ^ (n : ℝ) * |lam| ^ (-(n : ℝ))) *
        ∫⁻ a : EuclideanSpace ℝ (Fin (2 * n)), ‖h a‖ₑ ^ (2 : ℝ) := by
  let hs : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ :=
    fun p ↦ h (splitEquiv n p)
  have hmp := splitEquiv_measurePreserving n
  have hs_meas : Measurable hs := hh_meas.comp (splitEquiv n).measurable
  have hs1 : Integrable hs (volume.prod volume) :=
    (hmp.integrable_comp_emb (splitEquiv n).measurableEmbedding).mpr hh1
  have hs2 : MemLp hs 2 (volume.prod volume) := hh2.comp_measurePreserving hmp
  have hae2 : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      MemLp (fun v ↦ hs (u, v)) 2 volume := by
    filter_upwards [(hs2.integrable_norm_pow (by norm_num)).prod_right_ae] with u hu
    exact (memLp_two_iff_integrable_sq_norm
      (hs_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hu
  have hfiber : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∫⁻ ξ : EuclideanSpace ℝ (Fin n), ‖bochnerFourier (fun v ↦ hs (u, v)) ξ‖ₑ ^
          (2 : ℝ) =
        ∫⁻ v : EuclideanSpace ℝ (Fin n), ‖hs (u, v)‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hs1.prod_right_ae, hae2] with u hu1 hu2
    have hpow := congrArg (fun t : ℝ≥0∞ ↦ t ^ (2 : ℝ)) (eLpNorm_bochnerFourier_two_eq hu1 hu2)
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
        (memLp_bochnerFourier_two hu1 hu2).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hu2.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at hpow
    simpa only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one] using hpow
  have hbf_meas : Measurable (Function.uncurry fun u ξ : EuclideanSpace ℝ (Fin n) ↦
      bochnerFourier (fun v ↦ hs (u, v)) ξ) := by
    have hker : Measurable (Function.uncurry fun (p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) ↦
        Complex.exp (-(inner ℝ v p.2 : ℂ) * Complex.I) * hs (p.1, v)) :=
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (continuous_snd.inner (continuous_snd.comp continuous_fst)).measurable).neg.mul
          measurable_const)).mul
        (hs_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have heq : (Function.uncurry fun u ξ : EuclideanSpace ℝ (Fin n) ↦
        bochnerFourier (fun v ↦ hs (u, v)) ξ) =
        fun p ↦ ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
          ∫ v : EuclideanSpace ℝ (Fin n),
            Complex.exp (-(inner ℝ v p.2 : ℂ) * Complex.I) * hs (p.1, v) := by
      ext ⟨u, ξ⟩
      rw [Function.uncurry_apply_pair, bochnerFourier_def,
        finrank_euclideanSpace_fin]
      exact congrArg (_ • ·) (integral_congr_ae (ae_of_all _ fun v ↦ smul_eq_mul _ _))
    rw [heq]
    have hker_int : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ∫ v : EuclideanSpace ℝ (Fin n),
          Complex.exp (-(inner ℝ v p.2 : ℂ) * Complex.I) * hs (p.1, v) :=
      hker.stronglyMeasurable.integral_prod_right'.measurable
    exact (measurable_const (a := ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ))).smul hker_int
  have hker_enorm (x y : EuclideanSpace ℝ (Fin n)) :
      ‖weylKernel lam h x y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((2 * Real.pi) ^ (n : ℝ)) *
        ‖bochnerFourier (fun v ↦ hs (x - y, v)) ((-lam) • (x + y))‖ₑ ^ (2 : ℝ) := by
    have hc : ‖((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ)‖ₑ =
        ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2)) := Real.eNorm_eq_ofReal (by positivity)
    rw [weylKernel_eq_smul_bochnerFourier, eNorm_smul, hc,
      ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two,
      ← Real.rpow_mul (by positivity)]
    congr 3; ring
  have hcomp_meas : Measurable (Function.uncurry fun y u : EuclideanSpace ℝ (Fin n) ↦
      ‖bochnerFourier (fun v ↦ hs (u, v)) ((-lam) • (u + (2 : ℝ) • y))‖ₑ ^
        (2 : ℝ)) := by
    have hm_map : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (p.2, (-lam) • (p.2 + (2 : ℝ) • p.1))) :=
      (continuous_snd.prodMk ((continuous_const (y := -lam)).smul
        (continuous_snd.add ((continuous_const (y := (2 : ℝ))).smul continuous_fst)))).measurable
    exact (hbf_meas.comp hm_map).eNorm.pow_const (2 : ℝ)
  have hswap1 :
      ∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ‖weylKernel lam h p.1 p.2‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((2 * Real.pi) ^ (n : ℝ)) *
          ∫⁻ u : EuclideanSpace ℝ (Fin n), ∫⁻ y : EuclideanSpace ℝ (Fin n),
            ‖bochnerFourier (fun v ↦ hs (u, v))
              ((-lam) • (u + (2 : ℝ) • y))‖ₑ ^ (2 : ℝ) := by
    rw [Measure.volume_eq_prod (α := EuclideanSpace ℝ (Fin n)) (β := EuclideanSpace ℝ (Fin n)),
      lintegral_prod (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖weylKernel lam h p.1 p.2‖ₑ ^ (2 : ℝ))
        ((measurable_weylKernel lam hh_meas).eNorm.pow_const 2).aemeasurable,
      lintegral_lintegral_swap ((measurable_weylKernel lam hh_meas).eNorm.pow_const 2).aemeasurable]
    have hsub :
        (∫⁻ y, ∫⁻ x, ‖weylKernel lam h x y‖ₑ ^ (2 : ℝ)) =
          ENNReal.ofReal ((2 * Real.pi) ^ (n : ℝ)) *
            ∫⁻ y, ∫⁻ u, ‖bochnerFourier (fun v ↦ hs (u, v))
              ((-lam) • (u + (2 : ℝ) • y))‖ₑ ^ (2 : ℝ) := by
      have hrow (y : EuclideanSpace ℝ (Fin n)) :
          (∫⁻ x, ‖weylKernel lam h x y‖ₑ ^ (2 : ℝ)) =
            ENNReal.ofReal ((2 * Real.pi) ^ (n : ℝ)) *
              ∫⁻ u, ‖bochnerFourier (fun v ↦ hs (u, v))
                ((-lam) • (u + (2 : ℝ) • y))‖ₑ ^ (2 : ℝ) := by
        rw [← lintegral_add_right_eq_self (fun x ↦ ‖weylKernel lam h x y‖ₑ ^ (2 : ℝ)) y,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun u ↦ by
          rw [hker_enorm, add_sub_cancel_right, add_assoc, ← two_smul ℝ y]
      simp_rw [hrow, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hsub, lintegral_lintegral_swap hcomp_meas.aemeasurable]
  have hscale (u : EuclideanSpace ℝ (Fin n)) :
      (∫⁻ y : EuclideanSpace ℝ (Fin n),
          ‖bochnerFourier (fun v ↦ hs (u, v)) ((-lam) • (u + (2 : ℝ) • y))‖ₑ ^
            (2 : ℝ)) =
        ENNReal.ofReal |(-2 * lam) ^ n|⁻¹ *
          ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
            ‖bochnerFourier (fun v ↦ hs (u, v)) ξ‖ₑ ^ (2 : ℝ) := by
    let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun ξ ↦ ‖bochnerFourier (fun v ↦ hs (u, v)) ξ‖ₑ ^ (2 : ℝ)
    have hF_meas : Measurable F :=
      (hbf_meas.comp (measurable_const.prodMk measurable_id)).eNorm.pow_const 2
    have hc : (-2 * lam) ≠ 0 := mul_ne_zero (by norm_num) hlam
    have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ‖bochnerFourier (fun v ↦ hs (u, v)) ((-lam) • (u + (2 : ℝ) • y))‖ₑ ^
          (2 : ℝ)) = fun y ↦ (fun z ↦ F ((-lam) • u + z)) ((-2 * lam) • y) := by
      ext y; dsimp [F]; congr 2; rw [smul_add, smul_smul, show (-lam) * 2 = -2 * lam by ring]
    rw [hrew, ← lintegral_map' (f := fun z ↦ F ((-lam) • u + z))
        (hF_meas.comp (measurable_const_add ((-lam) • u))).aemeasurable
        (measurable_const_smul (-2 * lam)).aemeasurable,
      Measure.map_addHaar_smul volume hc, finrank_euclideanSpace_fin, lintegral_smul_measure,
      smul_eq_mul, lintegral_add_left_eq_self F ((-lam) • u), abs_inv]
  have hinner :
      (∫⁻ u, ∫⁻ v, ‖hs (u, v)‖ₑ ^ (2 : ℝ)) =
        ∫⁻ a : EuclideanSpace ℝ (Fin (2 * n)), ‖h a‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_prod (fun p ↦ ‖hs p‖ₑ ^ (2 : ℝ)) (hs_meas.eNorm.pow_const 2).aemeasurable]
    exact hmp.lintegral_comp_emb (splitEquiv n).measurableEmbedding (fun a ↦ ‖h a‖ₑ ^ (2 : ℝ))
  rw [hswap1]
  simp_rw [hscale, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_congr_ae hfiber, hinner, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have h2pow : (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) = 1 := by
    rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
  rw [abs_pow, abs_mul, abs_neg, abs_of_pos zero_lt_two, mul_pow, mul_inv,
    ← Real.rpow_natCast 2 n, ← Real.rpow_natCast |lam| n,
    ← Real.rpow_neg zero_le_two, ← Real.rpow_neg (abs_nonneg lam),
    Real.mul_rpow (by positivity) (by positivity)]
  linear_combination (Real.pi ^ (n : ℝ) * |lam| ^ (-(n : ℝ))) * h2pow

private lemma twistedConv_integrable_and_memLp {n : ℕ} (lam : ℝ)
    {f g : EuclideanSpace ℝ (Fin (2 * n)) → ℂ}
    (hf_meas : Measurable f) (hf1 : Integrable f)
    (hg_meas : Measurable g) (hg1 : Integrable g) (hg2 : MemLp g 2) :
    Measurable (twistedConv lam f g) ∧ Integrable (twistedConv lam f g) ∧
      MemLp (twistedConv lam f g) 2 := by
  let K : EuclideanSpace ℝ (Fin (2 * n)) → EuclideanSpace ℝ (Fin (2 * n)) → ℂ :=
    fun x y ↦ f (x - y) * g y * Complex.exp (-Complex.I * lam * (symplecticForm n x y : ℂ))
  have hK_meas : Measurable (Function.uncurry K) :=
    ((hf_meas.comp (continuous_fst.sub continuous_snd).measurable).mul
      (hg_meas.comp measurable_snd)).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (continuous_symplecticForm n).measurable)))
  have htw_eq : twistedConv lam f g = fun x ↦ ∫ y, K x y :=
    funext fun x ↦ twistedConv_def lam f g x
  have htw_meas : Measurable (twistedConv lam f g) := by
    rw [htw_eq]; exact hK_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hnorm_K (x y : EuclideanSpace ℝ (Fin (2 * n))) :
      ‖K x y‖ₑ = ‖f (x - y)‖ₑ * ‖g y‖ₑ := by
    have hexp : ‖Complex.exp (-Complex.I * lam * (symplecticForm n x y : ℂ))‖ₑ = 1 := by
      simpa [mul_assoc, neg_mul] using enorm_exp_I_mul_ofReal (-(lam * symplecticForm n x y))
    dsimp [K]
    rw [eNorm_mul, eNorm_mul, hexp, mul_one]
  have hK_int : Integrable (Function.uncurry K) (volume.prod volume) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod
        (fun p : EuclideanSpace ℝ (Fin (2 * n)) × EuclideanSpace ℝ (Fin (2 * n)) ↦
          ‖Function.uncurry K p‖ₑ) hK_meas.eNorm.aemeasurable]
    simp only [Function.uncurry_apply_pair]
    rw [lintegral_lintegral_swap hK_meas.eNorm.aemeasurable]
    simp_rw [hnorm_K, lintegral_mul_const' _ _ eNorm_ne_top,
      lintegral_sub_right_eq_self (fun x ↦ ‖f x‖ₑ), lintegral_const_mul _ hg_meas.eNorm]
    exact ENNReal.mul_lt_top hf1.2 hg1.2
  have htw_int : Integrable (twistedConv lam f g) := by rw [htw_eq]; exact hK_int.integral_prod_left
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hpt (x : EuclideanSpace ℝ (Fin (2 * n))) :
      ‖twistedConv lam f g x‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ u, ‖f u‖ₑ) * ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
    have h1 : ‖twistedConv lam f g x‖ₑ ≤ ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ := by
      rw [twistedConv_def]
      exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ (hnorm_K x y).le)
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      (f := fun y ↦ ‖f (x - y)‖ₑ ^ (1 / 2 : ℝ))
      (g := fun y ↦ ‖f (x - y)‖ₑ ^ (1 / 2 : ℝ) * ‖g y‖ₑ)
      ((hf_meas.eNorm.comp (measurable_const.sub measurable_id)).pow_const _).aemeasurable
      (((hf_meas.eNorm.comp (measurable_const.sub measurable_id)).pow_const _).mul
        hg_meas.eNorm).aemeasurable
    have hprod_eq : (fun y ↦ ‖f (x - y)‖ₑ ^ (1 / 2 : ℝ) *
        (‖f (x - y)‖ₑ ^ (1 / 2 : ℝ) * ‖g y‖ₑ)) = fun y ↦ ‖f (x - y)‖ₑ * ‖g y‖ₑ := by
      ext y
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    have hcs' : ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ ≤
        (∫⁻ y, (‖f (x - y)‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫⁻ y, (‖f (x - y)‖ₑ ^ (1 / 2 : ℝ) * ‖g y‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      simpa only [Pi.mul_apply, hprod_eq] using hcs
    have hpow := ENNReal.rpow_le_rpow (h1.trans hcs') zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    have hsub1 : (∫⁻ y, (‖f (x - y)‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) = ∫⁻ u, ‖f u‖ₑ := by
      simp_rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      exact lintegral_sub_left_eq_self (fun u ↦ ‖f u‖ₑ) x
    have hsub2 : (∫⁻ y, (‖f (x - y)‖ₑ ^ (1 / 2 : ℝ) * ‖g y‖ₑ) ^ (2 : ℝ)) =
        ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    rwa [hsub1, hsub2] at hpow
  have hprod_g : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin (2 * n)) ↦
      ‖f (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ)) :=
    (hf_meas.eNorm.comp (continuous_fst.sub continuous_snd).measurable).mul
      ((hg_meas.eNorm.pow_const 2).comp measurable_snd)
  have htw_sq : ∫⁻ x, ‖twistedConv lam f g x‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ u, ‖f u‖ₑ) * ((∫⁻ u, ‖f u‖ₑ) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ)) := by
    calc ∫⁻ x, ‖twistedConv lam f g x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x, (∫⁻ u, ‖f u‖ₑ) * ∫⁻ y, ‖f (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := lintegral_mono hpt
      _ = (∫⁻ u, ‖f u‖ₑ) * ∫⁻ y, ∫⁻ x, ‖f (x - y)‖ₑ * ‖g y‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_const_mul' _ _ hf1.2.ne, lintegral_lintegral_swap hprod_g.aemeasurable]
      _ = (∫⁻ u, ‖f u‖ₑ) * ((∫⁻ u, ‖f u‖ₑ) * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ)) := by
          congr 1
          simp_rw [lintegral_mul_const' _ _
              (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_ne_top),
            lintegral_sub_right_eq_self (fun u ↦ ‖f u‖ₑ)]
          exact lintegral_const_mul _ (hg_meas.eNorm.pow_const 2)
  have hg2_sq : ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) < ⊤ := by
    have h := ENNReal.rpow_lt_top_of_nonneg zero_le_two hg2.eLpNorm_lt_top.ne
    rwa [eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num) hg2.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one] at h
  refine ⟨htw_meas, htw_int, ?_⟩
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num)
      htw_meas.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (htw_sq.trans_lt (ENNReal.mul_lt_top hf1.2 (ENNReal.mul_lt_top hf1.2 hg2_sq))).ne

private lemma weylKernel_twistedConv_ae {n : ℕ} (lam : ℝ)
    {f g : EuclideanSpace ℝ (Fin (2 * n)) → ℂ}
    (hf_meas : Measurable f) (hf1 : Integrable f)
    (hg_meas : Measurable g) (hg1 : Integrable g) :
    ∀ᵐ xy ∂(volume.prod (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      weylKernel lam (twistedConv lam f g) xy.1 xy.2 =
        ∫ w : EuclideanSpace ℝ (Fin n), weylKernel lam f xy.1 w * weylKernel lam g w xy.2 := by
  let hmp := splitEquiv_measurePreserving n
  let Φ_norm : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
        ℝ≥0∞ :=
    fun u z ↦ ‖f (splitEquiv n (u - z.2.1, z.1 - z.2.2))‖ₑ * ‖g (splitEquiv n z.2)‖ₑ
  have hΦ_meas : Measurable (Function.uncurry Φ_norm) :=
    (hf_meas.eNorm.comp ((splitEquiv n).measurable.comp
      ((measurable_fst.sub (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_fst.comp measurable_snd).sub
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).mul
      (hg_meas.eNorm.comp ((splitEquiv n).measurable.comp (measurable_snd.comp measurable_snd)))
  have htot : ∫⁻ u : EuclideanSpace ℝ (Fin n),
      ∫⁻ z : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        Φ_norm u z ∂(volume.prod (volume.prod volume)) < ⊤ := by
    rw [lintegral_lintegral_swap hΦ_meas.aemeasurable]
    have hinner (z : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
        (∫⁻ u, Φ_norm u z) =
          (∫⁻ u, ‖f (splitEquiv n (u, z.1 - z.2.2))‖ₑ) * ‖g (splitEquiv n z.2)‖ₑ := by
      simp_rw [Φ_norm, lintegral_mul_const' _ _ eNorm_ne_top]
      rw [lintegral_sub_right_eq_self (fun u ↦ ‖f (splitEquiv n (u, z.1 - z.2.2))‖ₑ)]
    simp_rw [hinner]
    have hm1 : Measurable (Function.uncurry fun v (pq : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) ↦
        (∫⁻ u, ‖f (splitEquiv n (u, v - pq.2))‖ₑ) * ‖g (splitEquiv n pq)‖ₑ) := by
      have hfu : Measurable (Function.uncurry fun u
          (vpq : EuclideanSpace ℝ (Fin n) ×
            (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) ↦
          ‖f (splitEquiv n (u, vpq.1 - vpq.2.2))‖ₑ) :=
        hf_meas.eNorm.comp ((splitEquiv n).measurable.comp (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp
            (measurable_snd.comp measurable_snd)))))
      exact hfu.lintegral_prod_left.mul
        (hg_meas.eNorm.comp ((splitEquiv n).measurable.comp measurable_snd))
    rw [lintegral_prod (fun z : EuclideanSpace ℝ (Fin n) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          (∫⁻ u, ‖f (splitEquiv n (u, z.1 - z.2.2))‖ₑ) * ‖g (splitEquiv n z.2)‖ₑ)
        hm1.aemeasurable,
      lintegral_lintegral_swap hm1.aemeasurable]
    have hinner2 (pq : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
        (∫⁻ v : EuclideanSpace ℝ (Fin n),
            (∫⁻ u, ‖f (splitEquiv n (u, v - pq.2))‖ₑ) * ‖g (splitEquiv n pq)‖ₑ) =
          (∫⁻ a, ‖f a‖ₑ) * ‖g (splitEquiv n pq)‖ₑ := by
      have hm_u : Measurable (Function.uncurry fun u v : EuclideanSpace ℝ (Fin n) ↦
          ‖f (splitEquiv n (u, v))‖ₑ) := hf_meas.eNorm.comp (splitEquiv n).measurable
      have hm_u' : Measurable (Function.uncurry fun v u : EuclideanSpace ℝ (Fin n) ↦
          ‖f (splitEquiv n (u, v))‖ₑ) := hm_u.comp measurable_swap
      rw [lintegral_mul_const' _ _ eNorm_ne_top,
        lintegral_sub_right_eq_self (fun v ↦ ∫⁻ u, ‖f (splitEquiv n (u, v))‖ₑ),
        lintegral_lintegral_swap hm_u'.aemeasurable,
        ← lintegral_prod (fun p ↦ ‖f (splitEquiv n p)‖ₑ) hm_u.aemeasurable,
        hmp.lintegral_comp_emb (splitEquiv n).measurableEmbedding (fun a ↦ ‖f a‖ₑ)]
    simp_rw [hinner2, lintegral_const_mul' _ _ hf1.2.ne,
      hmp.lintegral_comp_emb (splitEquiv n).measurableEmbedding (fun a ↦ ‖g a‖ₑ)]
    exact ENNReal.mul_lt_top hf1.2 hg1.2
  have hae_xy : ∀ᵐ xy ∂(volume.prod (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      ∫⁻ z : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        Φ_norm (xy.1 - xy.2) z ∂(volume.prod (volume.prod volume)) < ⊤ := by
    let N : Set (EuclideanSpace ℝ (Fin n)) :=
      {u | ∫⁻ z, Φ_norm u z ∂(volume.prod (volume.prod volume)) = ⊤}
    have hN_meas : MeasurableSet N :=
      measurableSet_eq_fun hΦ_meas.lintegral_prod_right' measurable_const
    have hN_vol : volume N = 0 := by
      have hae_u := ae_lt_top hΦ_meas.lintegral_prod_right' htot.ne
      rw [ae_iff] at hae_u
      convert hae_u using 2
      ext u; simp [N]
    have hpre_meas : MeasurableSet {xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
        xy.1 - xy.2 ∈ N} := (continuous_fst.sub continuous_snd).measurable hN_meas
    have hpre_vol : (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin n))))
        {xy | xy.1 - xy.2 ∈ N} = 0 := by
      rw [Measure.prod_apply hpre_meas]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.zero_apply]
      have hsec : Prod.mk x ⁻¹'
          {xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | xy.1 - xy.2 ∈ N} =
            (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) ⁻¹' N := rfl
      rw [hsec, (Measure.measurePreserving_sub_left volume x).measure_preimage
        hN_meas.nullMeasurableSet, hN_vol]
    rw [ae_iff]
    convert hpre_vol using 2
    ext ⟨x, y⟩; simp [N, lt_top_iff_ne_top]
  filter_upwards [hae_xy] with ⟨x, y⟩ hxy
  dsimp only at hxy ⊢
  let Φ : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℂ :=
    fun (v, pq) ↦ f (splitEquiv n (x - y - pq.1, v - pq.2)) * g (splitEquiv n pq) *
      Complex.exp (-Complex.I * lam *
        (symplecticForm n (splitEquiv n (x - y, v)) (splitEquiv n pq) : ℂ)) *
      Complex.exp (Complex.I * lam * (inner ℝ (x + y) v : ℂ))
  have hΦ_m : Measurable Φ :=
    (((hf_meas.comp ((splitEquiv n).measurable.comp
        ((measurable_const.sub (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fst.sub (measurable_snd.comp measurable_snd))))).mul
      (hg_meas.comp ((splitEquiv n).measurable.comp measurable_snd))).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp ((continuous_symplecticForm n).measurable.comp
          (((splitEquiv n).measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
            ((splitEquiv n).measurable.comp measurable_snd))))))).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_const.inner continuous_fst).measurable))))
  have hΦ_int : Integrable Φ (volume.prod (volume.prod volume)) := by
    refine ⟨hΦ_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hnorm : (fun z ↦ ‖Φ z‖ₑ) = Φ_norm (x - y) := by
      ext ⟨v, pq⟩
      have h1 : ‖Complex.exp (-Complex.I * lam *
          (symplecticForm n (splitEquiv n (x - y, v)) (splitEquiv n pq) : ℂ))‖ₑ = 1 := by
        simpa [mul_assoc, neg_mul] using
          enorm_exp_I_mul_ofReal (-(lam * symplecticForm n (splitEquiv n (x - y, v))
            (splitEquiv n pq)))
      have h2 : ‖Complex.exp (Complex.I * lam * (inner ℝ (x + y) v : ℂ))‖ₑ = 1 := by
        simpa [mul_assoc] using enorm_exp_I_mul_ofReal (lam * inner ℝ (x + y) v)
      simp only [Φ, Φ_norm, eNorm_mul, h1, h2, mul_one]
    rwa [hnorm]
  have hstep1 : weylKernel lam (twistedConv lam f g) x y =
      ∫ v : EuclideanSpace ℝ (Fin n),
        ∫ pq : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          Φ (v, pq) ∂(volume.prod volume) := by
    rw [weylKernel]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [twistedConv_def, ← hmp.integral_comp'
      (fun b ↦ f (splitEquiv n (x - y, v) - b) * g b *
        Complex.exp (-Complex.I * lam * (symplecticForm n (splitEquiv n (x - y, v)) b : ℂ))),
      ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun ⟨p, q⟩ ↦ by simp [Φ, splitEquiv_sub])
  rw [hstep1, ← integral_prod Φ hΦ_int, integral_prod_symm Φ hΦ_int,
    integral_prod (fun pq : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ∫ v : EuclideanSpace ℝ (Fin n), Φ (v, pq))
      hΦ_int.integral_prod_right]
  have hinner_int (p q : EuclideanSpace ℝ (Fin n)) :
      (∫ v : EuclideanSpace ℝ (Fin n), Φ (v, (p, q))) =
        weylKernel lam f x (y + p) *
          (g (splitEquiv n (p, q)) *
            Complex.exp (Complex.I * lam * (inner ℝ ((y + p) + y) q : ℂ))) := by
    rw [← integral_add_right_eq_self (fun v ↦ Φ (v, (p, q))) q, weylKernel, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun v' ↦ ?_)
    have hexp :
        Complex.exp (-Complex.I * lam *
            (symplecticForm n (splitEquiv n (x - y, v' + q)) (splitEquiv n (p, q)) : ℂ)) *
          Complex.exp (Complex.I * lam * (inner ℝ (x + y) (v' + q) : ℂ)) =
        Complex.exp (Complex.I * lam * (inner ℝ (x + (y + p)) v' : ℂ)) *
          Complex.exp (Complex.I * lam * (inner ℝ ((y + p) + y) q : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, symplecticForm_splitEquiv,
        inner_add_left v' q p, inner_add_right (x + y) v' q, inner_sub_left x y q,
        inner_add_left x (y + p) v', inner_add_left y p v', inner_add_left x y v',
        inner_add_left (y + p) y q, inner_add_left y p q, inner_add_left x y q,
        real_inner_comm v' p, real_inner_comm q p]
      congr 1; push_cast; ring
    simp only [Φ, add_sub_cancel_right, show x - (y + p) = x - y - p by abel]
    calc f (splitEquiv n (x - y - p, v')) * g (splitEquiv n (p, q)) *
          Complex.exp (-Complex.I * lam *
            (symplecticForm n (splitEquiv n (x - y, v' + q)) (splitEquiv n (p, q)) : ℂ)) *
          Complex.exp (Complex.I * lam * (inner ℝ (x + y) (v' + q) : ℂ))
        = f (splitEquiv n (x - y - p, v')) * g (splitEquiv n (p, q)) *
            (Complex.exp (-Complex.I * lam *
              (symplecticForm n (splitEquiv n (x - y, v' + q)) (splitEquiv n (p, q)) : ℂ)) *
            Complex.exp (Complex.I * lam * (inner ℝ (x + y) (v' + q) : ℂ))) := by ring
      _ = f (splitEquiv n (x - y - p, v')) *
            Complex.exp (Complex.I * lam * (inner ℝ (x + (y + p)) v' : ℂ)) *
            (g (splitEquiv n (p, q)) *
            Complex.exp (Complex.I * lam * (inner ℝ ((y + p) + y) q : ℂ))) := by
          rw [hexp]; ring
  have hwk_g (p : EuclideanSpace ℝ (Fin n)) :
      (∫ q : EuclideanSpace ℝ (Fin n), g (splitEquiv n (p, q)) *
          Complex.exp (Complex.I * lam * (inner ℝ ((y + p) + y) q : ℂ))) =
        weylKernel lam g (y + p) y := by
    simp [weylKernel]
  simp_rw [hinner_int, integral_const_mul, hwk_g]
  rw [← integral_sub_right_eq_self
    (fun p ↦ weylKernel lam f x (y + p) * weylKernel lam g (y + p) y) y]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by simp only [add_sub_cancel])

/-- **Pool's universal $L^2$ inequality for $\lambda$-twisted convolution**: for $\lambda \ne 0$
and $f, g \in L^1(\mathbb{R}^{2n}) \cap L^2(\mathbb{R}^{2n})$,
$$\|f \times_\lambda g\|_{L^2(\mathbb{R}^{2n})} \le
\pi^{n/2} |\lambda|^{-n/2} \|f\|_{L^2(\mathbb{R}^{2n})} \|g\|_{L^2(\mathbb{R}^{2n})}.$$ -/
theorem eLpNorm_twistedConv_two_le {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f g : EuclideanSpace ℝ (Fin (2 * n)) → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    eLpNorm (twistedConv lam f g) 2 volume ≤
      ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2) * |lam| ^ (-(n : ℝ) / 2)) *
        eLpNorm f 2 volume * eLpNorm g 2 volume := by
  let f' := hf1.aestronglyMeasurable.mk f
  let g' := hg1.aestronglyMeasurable.mk g
  have hf_eq : f =ᵐ[volume] f' := hf1.aestronglyMeasurable.ae_eq_mk
  have hg_eq : g =ᵐ[volume] g' := hg1.aestronglyMeasurable.ae_eq_mk
  have hf'_meas : Measurable f' := hf1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg'_meas : Measurable g' := hg1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf'1 : Integrable f' := hf1.congr hf_eq
  have hg'1 : Integrable g' := hg1.congr hg_eq
  have hf'2 : MemLp f' 2 := hf2.ae_eq hf_eq
  have hg'2 : MemLp g' 2 := hg2.ae_eq hg_eq
  have htw_eq : twistedConv lam f g = twistedConv lam f' g' := by
    ext x; rw [twistedConv_def, twistedConv_def]
    refine integral_congr_ae ?_
    have hsub_ae :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hf_eq
    filter_upwards [hsub_ae, hg_eq] with y hyf hyg
    dsimp only [Function.comp_apply] at hyf
    rw [hyf, hyg]
  rw [htw_eq, eLpNorm_congr_ae hf_eq, eLpNorm_congr_ae hg_eq]
  obtain ⟨htw_meas, htw_int, htw_memLp⟩ :=
    twistedConv_integrable_and_memLp lam hf'_meas hf'1 hg'_meas hg'1 hg'2
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hae_cs : ∀ᵐ xy ∂(volume.prod (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      ‖weylKernel lam (twistedConv lam f' g') xy.1 xy.2‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ w, ‖weylKernel lam f' xy.1 w‖ₑ ^ (2 : ℝ)) *
          (∫⁻ w, ‖weylKernel lam g' w xy.2‖ₑ ^ (2 : ℝ)) := by
    filter_upwards [weylKernel_twistedConv_ae lam hf'_meas hf'1 hg'_meas hg'1] with xy hxy
    have hle1 : ‖weylKernel lam (twistedConv lam f' g') xy.1 xy.2‖ₑ ≤
        ∫⁻ w, ‖weylKernel lam f' xy.1 w‖ₑ * ‖weylKernel lam g' w xy.2‖ₑ := by
      rw [hxy]
      exact (eNorm_integral_le_lintegral_eNorm _).trans
        (lintegral_mono fun w ↦ (eNorm_mul _ _).le)
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      (f := fun w ↦ ‖weylKernel lam f' xy.1 w‖ₑ)
      (g := fun w ↦ ‖weylKernel lam g' w xy.2‖ₑ)
      ((measurable_weylKernel lam hf'_meas).comp (measurable_const.prodMk measurable_id)
        |>.eNorm).aemeasurable
      ((measurable_weylKernel lam hg'_meas).comp (measurable_id.prodMk measurable_const)
        |>.eNorm).aemeasurable
    have hpow := ENNReal.rpow_le_rpow
      (hle1.trans (by simpa only [Pi.mul_apply] using hcs)) zero_le_two
    rwa [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.pi ^ (n : ℝ) * |lam| ^ (-(n : ℝ)))
  have hc_pos : 0 < Real.pi ^ (n : ℝ) * |lam| ^ (-(n : ℝ)) := by
    have : 0 < |lam| := abs_pos.mpr hlam
    positivity
  have hc_ne0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm_f : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ w, ‖weylKernel lam f' x w‖ₑ ^ (2 : ℝ) :=
    ((measurable_weylKernel lam hf'_meas).eNorm.pow_const 2).lintegral_prod_right'
  have hm_g : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ w, ‖weylKernel lam g' w y‖ₑ ^ (2 : ℝ) :=
    (((measurable_weylKernel lam hg'_meas).comp measurable_swap).eNorm.pow_const
      2).lintegral_prod_right'
  have hkern_ineq :
      c * ∫⁻ a, ‖twistedConv lam f' g' a‖ₑ ^ (2 : ℝ) ≤
        c * (c * (∫⁻ a, ‖f' a‖ₑ ^ (2 : ℝ)) * (∫⁻ b, ‖g' b‖ₑ ^ (2 : ℝ))) := by
    calc c * ∫⁻ a, ‖twistedConv lam f' g' a‖ₑ ^ (2 : ℝ)
        = ∫⁻ xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            ‖weylKernel lam (twistedConv lam f' g') xy.1 xy.2‖ₑ ^ (2 : ℝ) :=
          (lintegral_enorm_sq_weylKernel hlam htw_meas htw_int htw_memLp).symm
      _ ≤ ∫⁻ xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            (∫⁻ w, ‖weylKernel lam f' xy.1 w‖ₑ ^ (2 : ℝ)) *
              (∫⁻ w, ‖weylKernel lam g' w xy.2‖ₑ ^ (2 : ℝ)) ∂(volume.prod volume) := by
          rw [← Measure.volume_eq_prod]; exact lintegral_mono_ae hae_cs
      _ = (∫⁻ x, ∫⁻ w, ‖weylKernel lam f' x w‖ₑ ^ (2 : ℝ)) *
            (∫⁻ y, ∫⁻ w, ‖weylKernel lam g' w y‖ₑ ^ (2 : ℝ)) :=
          lintegral_prod_mul hm_f.aemeasurable hm_g.aemeasurable
      _ = (∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
            ‖weylKernel lam f' p.1 p.2‖ₑ ^ (2 : ℝ)) *
            (∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
              ‖weylKernel lam g' p.1 p.2‖ₑ ^ (2 : ℝ)) := by
          congr 1
          · rw [Measure.volume_eq_prod (α := EuclideanSpace ℝ (Fin n))
                (β := EuclideanSpace ℝ (Fin n)),
              lintegral_prod (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                ‖weylKernel lam f' p.1 p.2‖ₑ ^ (2 : ℝ))
                ((measurable_weylKernel lam hf'_meas).eNorm.pow_const 2).aemeasurable]
          · rw [lintegral_lintegral_swap
                (((measurable_weylKernel lam hg'_meas).comp measurable_swap).eNorm.pow_const
                  2).aemeasurable,
              Measure.volume_eq_prod (α := EuclideanSpace ℝ (Fin n))
                (β := EuclideanSpace ℝ (Fin n)),
              lintegral_prod (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                ‖weylKernel lam g' p.1 p.2‖ₑ ^ (2 : ℝ))
                ((measurable_weylKernel lam hg'_meas).eNorm.pow_const 2).aemeasurable]
      _ = (c * ∫⁻ a, ‖f' a‖ₑ ^ (2 : ℝ)) * (c * ∫⁻ b, ‖g' b‖ₑ ^ (2 : ℝ)) := by
          rw [lintegral_enorm_sq_weylKernel hlam hf'_meas hf'1 hf'2,
            lintegral_enorm_sq_weylKernel hlam hg'_meas hg'1 hg'2]
      _ = c * (c * (∫⁻ a, ‖f' a‖ₑ ^ (2 : ℝ)) * (∫⁻ b, ‖g' b‖ₑ ^ (2 : ℝ))) := by ring
  rw [mul_comm c, mul_comm c (c * _ * _)] at hkern_ineq
  have hsq_ineq := (ENNReal.mul_le_mul_iff_left hc_ne0 hc_top).mp hkern_ineq
  have hpow := ENNReal.rpow_le_rpow hsq_ineq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hc_pos.le (by norm_num),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (Real.pi_pos.le), ← Real.rpow_mul (abs_nonneg lam),
    show (n : ℝ) * (1 / 2 : ℝ) = (n : ℝ) / 2 by ring,
    show -(n : ℝ) * (1 / 2 : ℝ) = -(n : ℝ) / 2 by ring] at hpow
  simpa only [
    eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num) htw_meas.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num) hf'_meas.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by norm_num) hg'_meas.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat] using hpow

end PoolTwistedConvolution

/-! ### 2. Remark 8: Degenerate Diagonal Matrices and $n = 2$ Counterexample -/

section Remark8

/-- **Lemma 1 for $2A + J$**: for any diagonal matrix $A = \mathrm{diag}(a)$,
$\det(2A + J) = \prod_{j=0}^{n-1} (4 a_j a_{n+j} + 1)$. -/
theorem det_two_smul_diagonal_add_symplecticJ (n : ℕ) (a : Fin (2 * n) → ℝ) :
    ((2 : ℝ) • Matrix.diagonal a + symplecticJ n).det =
      ∏ j : Fin n, (4 * a ⟨j.val, by omega⟩ * a ⟨n + j.val, by omega⟩ + 1) := by
  have hsmul : (2 : ℝ) • Matrix.diagonal a = Matrix.diagonal (fun i ↦ 2 * a i) := by
    ext i j; simp [Matrix.diagonal_apply]
  rw [hsmul, det_diagonal_add_symplecticJ]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- **Lemma 1 for $2A - J$**: for any diagonal matrix $A = \mathrm{diag}(a)$,
$\det(2A - J) = \prod_{j=0}^{n-1} (4 a_j a_{n+j} + 1)$. -/
theorem det_two_smul_diagonal_sub_symplecticJ (n : ℕ) (a : Fin (2 * n) → ℝ) :
    ((2 : ℝ) • Matrix.diagonal a - symplecticJ n).det =
      ∏ j : Fin n, (4 * a ⟨j.val, by omega⟩ * a ⟨n + j.val, by omega⟩ + 1) := by
  rw [det_sub_symplecticJ_eq_det_add_symplecticJ (Matrix.IsSymm.smul (Matrix.isSymm_diagonal a) 2),
    det_two_smul_diagonal_add_symplecticJ]

/-- Vanishing criterion for $\det(2 \mathrm{diag}(a) + J)$: it vanishes if and only if
$4 a_j a_{n+j} + 1 = 0$ for some symplectic pair $(j, n + j)$. -/
theorem det_two_smul_diagonal_add_symplecticJ_eq_zero_iff (n : ℕ) (a : Fin (2 * n) → ℝ) :
    ((2 : ℝ) • Matrix.diagonal a + symplecticJ n).det = 0 ↔
      ∃ j : Fin n, 4 * a ⟨j.val, by omega⟩ * a ⟨n + j.val, by omega⟩ + 1 = 0 := by
  rw [det_two_smul_diagonal_add_symplecticJ, Finset.prod_eq_zero_iff]; simp

/-- Canonical degenerate symmetric diagonal matrix $A = \mathrm{diag}(1/2, \dots, 1/2, -1/2, \dots,
-1/2)$ of Remark 8 satisfying $\det(2A \pm J) = 0$ for all $1 \le n$. -/
noncomputable def degenerateDiagMatrix (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.diagonal fun i : Fin (2 * n) ↦ if i.val < n then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

theorem degenerateDiagMatrix_def (n : ℕ) :
    degenerateDiagMatrix n =
      Matrix.diagonal fun i : Fin (2 * n) ↦ if i.val < n then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl

/-- `degenerateDiagMatrix n` is symmetric for every $n \in \mathbb{N}$. -/
theorem isSymm_degenerateDiagMatrix (n : ℕ) : (degenerateDiagMatrix n).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Degeneracy $\det(2 A + J) = 0$ for `degenerateDiagMatrix n` when $1 \le n$. -/
theorem det_two_smul_degenerateDiagMatrix_add_symplecticJ {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) • degenerateDiagMatrix n + symplecticJ n).det = 0 := by
  rw [degenerateDiagMatrix_def, det_two_smul_diagonal_add_symplecticJ_eq_zero_iff]
  have h0 : 0 < n := hn
  refine ⟨⟨0, hn⟩, ?_⟩
  simp [h0]
  norm_num

/-- Degeneracy $\det(2 A - J) = 0$ for `degenerateDiagMatrix n` when $1 \le n$. -/
theorem det_two_smul_degenerateDiagMatrix_sub_symplecticJ {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) • degenerateDiagMatrix n - symplecticJ n).det = 0 := by
  rw [det_sub_symplecticJ_eq_det_add_symplecticJ
    (Matrix.IsSymm.smul (isSymm_degenerateDiagMatrix n) 2)]
  exact det_two_smul_degenerateDiagMatrix_add_symplecticJ hn

/-- Consecutive-pair diagonal matrix $A_{\mathrm{consec}} = \mathrm{diag}(1/2, 1/2, -1/2, -1/2)$
on $\mathbb{R}^4$ ($n = 2$), corresponding to $\varphi(y_1, y_2) = \frac{1}{2}|y_1|^2 -
\frac{1}{2}|y_2|^2$ with $y_1, y_2 \in \mathbb{R}^2$. -/
noncomputable def consecutivePairMatrixTwo : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ :=
  degenerateDiagMatrix 2

theorem consecutivePairMatrixTwo_def :
    consecutivePairMatrixTwo = degenerateDiagMatrix 2 := by rfl

/-- `consecutivePairMatrixTwo` is symmetric. -/
theorem isSymm_consecutivePairMatrixTwo : consecutivePairMatrixTwo.IsSymm :=
  isSymm_degenerateDiagMatrix 2

/-- Explicit quadratic form formula $\varphi(y) = \frac{1}{2}(y_0^2 + y_1^2 - y_2^2 - y_3^2)$
for `consecutivePairMatrixTwo`. -/
theorem quadForm_consecutivePairMatrixTwo (y : EuclideanSpace ℝ (Fin (2 * 2))) :
    quadForm consecutivePairMatrixTwo y =
      (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 - (y 2 ^ 2 + y 3 ^ 2)) := by
  simp only [quadForm_def, consecutivePairMatrixTwo_def, degenerateDiagMatrix_def,
    dotProduct, Matrix.mulVec_diagonal]
  rw [Fin.sum_univ_four]
  norm_num; ring

/-- `consecutivePairMatrixTwo` satisfies $\det(2 A_{\mathrm{consec}} + J) = 0$. -/
theorem det_two_smul_consecutivePairMatrixTwo_add_symplecticJ :
    ((2 : ℝ) • consecutivePairMatrixTwo + symplecticJ 2).det = 0 :=
  det_two_smul_degenerateDiagMatrix_add_symplecticJ (by norm_num)

private noncomputable def pairSplitIso :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * 2)) where
  toFun p := WithLp.toLp 2 ![p.fst.ofLp.1, p.snd.ofLp.1, p.fst.ofLp.2, p.snd.ofLp.2]
  invFun x := WithLp.toLp 2 (WithLp.toLp 2 (x 0, x 2), WithLp.toLp 2 (x 1, x 3))
  left_inv _ := rfl
  right_inv x := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  map_add' p q := by apply PiLp.ext; intro i; fin_cases i <;> simp
  map_smul' c p := by apply PiLp.ext; intro i; fin_cases i <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      Fin.sum_univ_four]
    simp only [Nat.reduceMul, Fin.isValue, WithLp.ofLp_fst, WithLp.ofLp_snd, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma volume_rotatedRect {δ : ℝ} (hδ : 0 < δ) :
    volume {p : ℝ × ℝ | |p.1 + p.2| ≤ 1 / 4 ∧ |p.1 - p.2| ≤ δ} = ENNReal.ofReal (δ / 2) := by
  let R : Set (ℝ × ℝ) := {p | |p.1 + p.2| ≤ 1 / 4 ∧ |p.1 - p.2| ≤ δ}
  have hR_meas : MeasurableSet R :=
    (isClosed_le (continuous_fst.add continuous_snd).abs continuous_const).inter
      (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const) |>.measurableSet
  have hR_meas_u : Measurable (Function.uncurry fun a b : ℝ ↦
      R.indicator (1 : ℝ × ℝ → ℝ≥0∞) (a, b)) :=
    measurable_one.indicator hR_meas
  rw [← lintegral_indicator_one hR_meas, Measure.volume_eq_prod (α := ℝ) (β := ℝ),
    lintegral_prod (fun p : ℝ × ℝ ↦ R.indicator 1 p)
      (measurable_one.indicator hR_meas).aemeasurable,
    lintegral_lintegral_swap hR_meas_u.aemeasurable]
  have hsub (b : ℝ) :
      (∫⁻ a : ℝ, R.indicator 1 (a, b)) =
        ∫⁻ u : ℝ, (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator 1 u *
          (Set.Icc ((u - δ) / 2) ((u + δ) / 2)).indicator 1 b := by
    rw [← lintegral_sub_right_eq_self (fun a ↦ R.indicator 1 (a, b)) b]
    refine lintegral_congr fun u ↦ ?_
    classical
    have hiff : (-δ ≤ u - b - b ∧ u - b - b ≤ δ) ↔
        ((u - δ) / 2 ≤ b ∧ b ≤ (u + δ) / 2) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [R, Set.indicator_apply, Set.mem_ofPred_eq, sub_add_cancel, Pi.one_apply,
      Set.mem_Icc, abs_le, hiff]
    norm_num
    by_cases hb : (u - δ) / 2 ≤ b ∧ b ≤ (u + δ) / 2 <;> simp [hb]
  simp_rw [hsub]
  have hm_ind : Measurable (Function.uncurry fun b u : ℝ ↦
      (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (1 : ℝ → ℝ≥0∞) u *
        (Set.Icc ((u - δ) / 2) ((u + δ) / 2)).indicator 1 b) := by
    have hs : MeasurableSet {p : ℝ × ℝ | (p.2 - δ) / 2 ≤ p.1 ∧ p.1 ≤ (p.2 + δ) / 2} :=
      (measurableSet_le (by fun_prop) measurable_fst).inter
        (measurableSet_le measurable_fst (by fun_prop))
    have h2 : Measurable fun p : ℝ × ℝ ↦
        (Set.Icc ((p.2 - δ) / 2) ((p.2 + δ) / 2)).indicator (1 : ℝ → ℝ≥0∞) p.1 := by
      classical
      have heq : (fun p : ℝ × ℝ ↦
          (Set.Icc ((p.2 - δ) / 2) ((p.2 + δ) / 2)).indicator (1 : ℝ → ℝ≥0∞) p.1) =
          {p : ℝ × ℝ | (p.2 - δ) / 2 ≤ p.1 ∧ p.1 ≤ (p.2 + δ) / 2}.indicator (fun _ ↦ 1) := by
        ext ⟨b, u⟩
        simp only [Set.indicator_apply, Set.mem_Icc, Set.mem_ofPred_eq, Pi.one_apply]
      rw [heq]
      exact measurable_const.indicator hs
    exact ((measurable_one.indicator measurableSet_Icc).comp measurable_snd).mul h2
  rw [lintegral_lintegral_swap hm_ind.aemeasurable]
  have hinner (u : ℝ) :
      (∫⁻ b : ℝ, (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (1 : ℝ → ℝ≥0∞) u *
          (Set.Icc ((u - δ) / 2) ((u + δ) / 2)).indicator 1 b) =
        (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).indicator (fun _ ↦ ENNReal.ofReal δ) u := by
    rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Icc),
      lintegral_indicator_one measurableSet_Icc, Real.volume_Icc,
      show (u + δ) / 2 - (u - δ) / 2 = δ by ring,
      Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp only [Pi.one_apply, one_mul, zero_mul]
  simp_rw [hinner, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul hδ.le]
  congr 1; norm_num; ring

/-- **Remark 8 $n = 2$ consecutive-pair counterexample (necessary scaling constraint)**:
every point $z = (1/p, 1/q)$ in the type set $E_{\nu_0}$ for `consecutivePairMatrixTwo` and any
cut-off `η` satisfies $3 z_1 - 2 \le 2 z_2$. -/
theorem typeSet_consecutivePairMatrixTwo_bound
    {η : EuclideanSpace ℝ (Fin (2 * 2)) → ℝ} (hη : IsCutoff 2 η) {z : ℝ × ℝ}
    (hz : z ∈ typeSet 2 (nuGamma consecutivePairMatrixTwo η 0)) :
    3 * z.1 - 2 ≤ 2 * z.2 := by
  have : IsFiniteMeasure (nuGamma consecutivePairMatrixTwo η 0) :=
    isFiniteMeasure_nuZero 2 consecutivePairMatrixTwo hη
  rw [mem_typeSet_iff] at hz
  obtain ⟨hz₁, hz₂, hB⟩ := hz
  obtain ⟨M, hM⟩ := hasLpBoundedness_iff_exists_hasLpBoundWith.mp hB
  let A := consecutivePairMatrixTwo
  let c₀ : ℝ := unitBallVol 2 / 16
  let cU : ℝ := 1 / 2
  let cS : ℝ := 8 * unitBallVol 2
  have hc₀_pos : 0 < c₀ := div_pos (unitBallVol_pos 2) (by norm_num)
  have hcU_pos : 0 < cU := by norm_num
  have hcS_pos : 0 < cS := mul_pos (by norm_num) (unitBallVol_pos 2)
  have hsmall : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      (c₀ * cU ^ z.2) * δ ^ (4 + 4 * z.2) ≤ ((M : ℝ) * cS ^ z.1) * δ ^ (6 * z.1) := by
    intro δ hδ hδ_half
    let Sδ : Set (HeisenbergGroup 2) := shearedBox 0 δ (4 * δ ^ 2)
    let Rδ : Set (ℝ × ℝ) := {p | |p.1 + p.2| ≤ 1 / 4 ∧ |p.1 - p.2| ≤ δ}
    let Uδ : Set (HeisenbergGroup 2) :=
      {a | (a.x 0, a.x 2) ∈ Rδ ∧ (a.x 1, a.x 3) ∈ Rδ ∧ |a.t - quadForm A a.x| ≤ δ ^ 2}
    have hS_meas : MeasurableSet Sδ := measurableSet_shearedBox continuous_const δ (4 * δ ^ 2)
    have hR_meas : MeasurableSet Rδ :=
      (isClosed_le (continuous_fst.add continuous_snd).abs continuous_const).inter
        (isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const) |>.measurableSet
    have hU_meas : MeasurableSet Uδ := by
      have hc (i : Fin (2 * 2)) : Continuous fun a : HeisenbergGroup 2 ↦ a.x i :=
        (PiLp.continuous_apply 2 _ i).comp HeisenbergGroup.continuous_x
      have hm02 : Measurable fun a : HeisenbergGroup 2 ↦ (a.x 0, a.x 2) :=
        ((hc 0).prodMk (hc 2)).measurable
      have hm13 : Measurable fun a : HeisenbergGroup 2 ↦ (a.x 1, a.x 3) :=
        ((hc 1).prodMk (hc 3)).measurable
      have hmt : MeasurableSet {a : HeisenbergGroup 2 | |a.t - quadForm A a.x| ≤ δ ^ 2} :=
        (isClosed_le (HeisenbergGroup.continuous_t.sub
          ((contDiff_quadForm (m := 0) A).continuous.comp HeisenbergGroup.continuous_x)).abs
          continuous_const).measurableSet
      exact (hm02 hR_meas).inter ((hm13 hR_meas).inter hmt)
    have hS_vol : volume Sδ = ENNReal.ofReal (cS * δ ^ 6) := by
      rw [volume_shearedBox (φ := 0) continuous_const hδ.le]; congr 1; dsimp [cS]; ring
    have hU_vol : volume Uδ = ENNReal.ofReal (cU * δ ^ 4) := by
      let shear : EuclideanSpace ℝ (Fin (2 * 2)) × ℝ ≃ₜ EuclideanSpace ℝ (Fin (2 * 2)) × ℝ :=
        { toFun := fun q ↦ (q.1, q.2 + quadForm A q.1)
          invFun := fun q ↦ (q.1, q.2 - quadForm A q.1)
          left_inv := fun q ↦ by ext <;> simp
          right_inv := fun q ↦ by ext <;> simp
          continuous_toFun := continuous_fst.prodMk
            (continuous_snd.add ((contDiff_quadForm (m := 0) A).continuous.comp continuous_fst))
          continuous_invFun := continuous_fst.prodMk
            (continuous_snd.sub ((contDiff_quadForm (m := 0) A).continuous.comp continuous_fst)) }
      have hshear_mp : MeasurePreserving shear volume volume :=
        MeasurePreserving.skew_product (MeasurePreserving.id volume)
          (continuous_snd.add
            ((contDiff_quadForm (m := 0) A).continuous.comp continuous_fst)).measurable
          (Eventually.of_forall fun x ↦ (measurePreserving_add_right volume (quadForm A x)).map_eq)
      let e12 : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ) :=
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).prodCongr (MeasurableEquiv.toLp 2 (ℝ × ℝ))
      let e3 : WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (2 * 2)) :=
        (MeasurableEquiv.toLp 2 _).trans pairSplitIso.toMeasurableEquiv
      let e4 : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ ≃ᵐ HeisenbergGroup 2 :=
        ((e12.trans e3).prodCongr (MeasurableEquiv.refl ℝ)).trans
          (shear.toMeasurableEquiv.trans HeisenbergGroup.measurableEquivProd.symm)
      have he4_mp : MeasurePreserving e4 volume volume := by
        have h1 : MeasurePreserving e12 volume volume := by
          rw [Measure.volume_eq_prod]
          exact (WithLp.volume_preserving_toLp ℝ ℝ).prod (WithLp.volume_preserving_toLp ℝ ℝ)
        have h2 : MeasurePreserving e3 volume volume :=
          pairSplitIso.measurePreserving.comp (WithLp.volume_preserving_toLp _ _)
        have h3 := (h2.comp h1).prod (MeasurePreserving.id (volume : Measure ℝ))
        rw [← Measure.volume_eq_prod] at h3
        exact (HeisenbergGroup.measurableEquivProd_measurePreserving.symm.comp hshear_mp).comp h3
      have he4_apply (p q : ℝ × ℝ) (s : ℝ) :
          e4 ((p, q), s) =
            ⟨WithLp.toLp 2 ![p.1, q.1, p.2, q.2],
              s + quadForm A (WithLp.toLp 2 ![p.1, q.1, p.2, q.2])⟩ := by
        change HeisenbergGroup.measurableEquivProd.symm
          (shear (pairSplitIso (WithLp.toLp 2 (WithLp.toLp 2 p, WithLp.toLp 2 q)), s)) = _
        rw [HeisenbergGroup.measurableEquivProd_symm_apply]
        rfl
      have hpre : e4 ⁻¹' Uδ = (Rδ ×ˢ Rδ) ×ˢ Set.Icc (-(δ ^ 2)) (δ ^ 2) := by
        ext ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, s⟩
        rw [Set.mem_preimage, he4_apply]
        simp only [Uδ, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, add_sub_cancel_right,
          abs_le, and_assoc]
        exact Iff.rfl
      rw [← he4_mp.measure_preimage hU_meas.nullMeasurableSet, hpre,
        Measure.volume_eq_prod (α := (ℝ × ℝ) × (ℝ × ℝ)) (β := ℝ), Measure.prod_prod,
        Measure.volume_eq_prod (α := ℝ × ℝ) (β := ℝ × ℝ), Measure.prod_prod,
        volume_rotatedRect hδ, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [cU]; ring
    have hS_pos : 0 < volume Sδ := by rw [hS_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hS_top : volume Sδ < ⊤ := by rw [hS_vol]; exact ENNReal.ofReal_lt_top
    have hU_pos : 0 < volume Uδ := by rw [hU_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hU_top : volume Uδ < ⊤ := by rw [hU_vol]; exact ENNReal.ofReal_lt_top
    have hlow : ∀ a ∈ Uδ, ENNReal.ofReal (c₀ * δ ^ 4) ≤
        ∫⁻ w, Sδ.indicator 1 (a * w⁻¹) ∂(nuGamma A η 0) := by
      intro a ha
      rcases ha with ⟨⟨h02_add, h02_sub⟩, ⟨h13_add, h13_sub⟩, hat⟩
      have hm_sec : Measurable fun w : HeisenbergGroup 2 ↦ (Sδ.indicator 1 (a * w⁻¹) : ℝ≥0∞) :=
        (measurable_one.indicator hS_meas).comp ((measurable_const (a := a)).mul measurable_inv)
      rw [lintegral_nuGamma A hη.measurable 0 hm_sec]
      have hax_le : ‖a.x‖ ≤ 3 / 4 := by
        have hax_sq : ‖a.x‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [Real.norm_eq_abs, sq_abs]
          have hid : (a.x 0) ^ 2 + (a.x 1) ^ 2 + (a.x 2) ^ 2 + (a.x 3) ^ 2 =
              ((a.x 0 + a.x 2) ^ 2 + (a.x 0 - a.x 2) ^ 2 +
                (a.x 1 + a.x 3) ^ 2 + (a.x 1 - a.x 3) ^ 2) / 2 := by ring
          have hq02a : (a.x 0 + a.x 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
            sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)])
          have hq13a : (a.x 1 + a.x 3) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
            sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)])
          have hq02s : (a.x 0 - a.x 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              exact h02_sub.trans hδ_half)
          have hq13s : (a.x 1 - a.x 3) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              exact h13_sub.trans hδ_half)
          linarith
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hax_sq
      let B := Metric.closedBall a.x (δ / 2)
      have hB_vol : volume B = ENNReal.ofReal (c₀ * δ ^ 4) := by
        have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * 2))) = 4 := by
          simp [finrank_euclideanSpace]
        have hvol1 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * 2))) 1) ≠ ⊤ :=
          (isCompact_closedBall _ 1).measure_lt_top.ne
        rw [Measure.addHaar_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin (2 * 2))))
            a.x (by positivity), hfin, ← ENNReal.ofReal_toReal hvol1,
          ← unitBallVol_def, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [c₀]; ring
      have hle : ∀ y : EuclideanSpace ℝ (Fin (2 * 2)),
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ≤
            Sδ.indicator 1 (a * (graphMap A y)⁻¹) * ENNReal.ofReal (η y * ‖y‖ ^ (-(0 : ℝ))) := by
        intro y
        by_cases hy : y ∈ B
        · have hy_dist : ‖y - a.x‖ ≤ δ / 2 := by
            simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy
          have hy_norm : ‖y‖ ≤ 1 := by
            calc ‖y‖ = ‖a.x + (y - a.x)‖ := by abel_nf
              _ ≤ ‖a.x‖ + ‖y - a.x‖ := norm_add_le _ _
              _ ≤ 3 / 4 + δ / 2 := add_le_add hax_le hy_dist
              _ ≤ 1 := by linarith
          let d := a.x - y
          have hd_norm : ‖d‖ ≤ δ / 2 := by simpa [d, norm_sub_rev] using hy_dist
          have hd_coord (i : Fin (2 * 2)) : |d i| ≤ δ / 2 := by
            calc |d i| = ‖d.ofLp i‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖d‖ := PiLp.norm_apply_le d i
              _ ≤ δ / 2 := hd_norm
          have hd_sq : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 ≤ (δ / 2) ^ 2 := by
            have hnsq : ‖d‖ ^ 2 ≤ (δ / 2) ^ 2 :=
              sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]
                exact hd_norm)
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hnsq
            simpa [Real.norm_eq_abs, sq_abs] using hnsq
          have hy_S : a * (graphMap A y)⁻¹ ∈ Sδ := by
            refine mem_shearedBox_iff.mpr
              ⟨by simpa [sub_eq_add_neg, d] using hd_norm.trans (by linarith), ?_⟩
            simp only [Pi.zero_apply, sub_zero, HeisenbergGroup.mul_t, HeisenbergGroup.inv_x,
              HeisenbergGroup.inv_t, graphMap_x, graphMap_t, symplecticForm_neg_right]
            have hsymp : symplecticForm 2 a.x y =
                a.x 0 * y 2 + a.x 1 * y 3 - (a.x 2 * y 0 + a.x 3 * y 1) := by
              rw [symplecticForm_eq_sub, Fin.sum_univ_two, Fin.sum_univ_two]; simp
            have hy_eq (i : Fin (2 * 2)) : y i = a.x i - d i := by simp [d]
            have hquad_y := quadForm_consecutivePairMatrixTwo y
            have hquad_x := quadForm_consecutivePairMatrixTwo a.x
            have hid : a.t + -quadForm A y + -symplecticForm 2 a.x y =
                (a.t - quadForm A a.x) + (a.x 0 - a.x 2) * (d 0 + d 2) +
                  (a.x 1 - a.x 3) * (d 1 + d 3) -
                  (1 / 2 : ℝ) * (d 0 ^ 2 + d 1 ^ 2 - d 2 ^ 2 - d 3 ^ 2) := by
              dsimp only [A]
              rw [hquad_y, hquad_x, hsymp, hy_eq 0, hy_eq 1, hy_eq 2, hy_eq 3]
              ring
            rw [hid]
            have h1 : |(a.x 0 - a.x 2) * (d 0 + d 2)| ≤ δ ^ 2 := by
              rw [abs_mul]
              have hd02 : |d 0 + d 2| ≤ δ :=
                (abs_add_le _ _).trans (by linarith [hd_coord 0, hd_coord 2])
              calc |a.x 0 - a.x 2| * |d 0 + d 2| ≤ δ * δ :=
                    mul_le_mul h02_sub hd02 (abs_nonneg _) hδ.le
                _ = δ ^ 2 := by ring
            have h2 : |(a.x 1 - a.x 3) * (d 1 + d 3)| ≤ δ ^ 2 := by
              rw [abs_mul]
              have hd13 : |d 1 + d 3| ≤ δ :=
                (abs_add_le _ _).trans (by linarith [hd_coord 1, hd_coord 3])
              calc |a.x 1 - a.x 3| * |d 1 + d 3| ≤ δ * δ :=
                    mul_le_mul h13_sub hd13 (abs_nonneg _) hδ.le
                _ = δ ^ 2 := by ring
            have habs : |d 0 ^ 2 + d 1 ^ 2 - d 2 ^ 2 - d 3 ^ 2| ≤ (δ / 2) ^ 2 :=
              abs_le.mpr ⟨by linarith [hd_sq, sq_nonneg (d 0), sq_nonneg (d 1)],
                by linarith [hd_sq, sq_nonneg (d 2), sq_nonneg (d 3)]⟩
            have h3 : |(1 / 2 : ℝ) * (d 0 ^ 2 + d 1 ^ 2 - d 2 ^ 2 - d 3 ^ 2)| ≤ δ ^ 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              have hq : (1 / 2 : ℝ) * (δ / 2) ^ 2 ≤ δ ^ 2 := by linarith [sq_nonneg δ]
              linarith
            have htri : |(a.t - quadForm A a.x) + (a.x 0 - a.x 2) * (d 0 + d 2) +
                (a.x 1 - a.x 3) * (d 1 + d 3) -
                (1 / 2 : ℝ) * (d 0 ^ 2 + d 1 ^ 2 - d 2 ^ 2 - d 3 ^ 2)| ≤
                |a.t - quadForm A a.x| + |(a.x 0 - a.x 2) * (d 0 + d 2)| +
                |(a.x 1 - a.x 3) * (d 1 + d 3)| +
                |(1 / 2 : ℝ) * (d 0 ^ 2 + d 1 ^ 2 - d 2 ^ 2 - d 3 ^ 2)| :=
              (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
                (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
            linarith
          simp [hy, hy_S, hη.eq_one_of_norm_le_one hy_norm]
        · simp [hy]
      calc ENNReal.ofReal (c₀ * δ ^ 4)
          = volume B := hB_vol.symm
        _ = ∫⁻ y, B.indicator 1 y := (lintegral_indicator_one measurableSet_closedBall).symm
        _ ≤ ∫⁻ y, Sδ.indicator 1 (a * (graphMap A y)⁻¹) *
              ENNReal.ofReal (η y * ‖y‖ ^ (-(0 : ℝ))) := lintegral_mono hle
    have hind := typeSet_indicator_bound hz₁ hz₂ hM hS_meas hU_meas hS_pos hS_top hU_pos hU_top
      (by positivity) hlow
    rw [hU_vol, hS_vol, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), Real.mul_rpow hcU_pos.le (pow_nonneg hδ.le 4),
      Real.mul_rpow hcS_pos.le (pow_nonneg hδ.le 6), ← Real.rpow_natCast δ 4,
      ← Real.rpow_natCast δ 6, ← Real.rpow_mul hδ.le, ← Real.rpow_mul hδ.le] at hind
    simp only [Nat.cast_ofNat] at hind
    rw [Real.rpow_add hδ]
    calc (c₀ * cU ^ z.2) * (δ ^ (4 : ℝ) * δ ^ (4 * z.2))
        = (c₀ * δ ^ (4 : ℝ)) * (cU ^ z.2 * δ ^ (4 * z.2)) := mul_mul_mul_comm _ _ _ _
      _ ≤ (M : ℝ) * (cS ^ z.1 * δ ^ (6 * z.1)) := hind
      _ = ((M : ℝ) * cS ^ z.1) * δ ^ (6 * z.1) := (mul_assoc _ _ _).symm
  have hle := le_of_small_pos_rpow (mul_pos hc₀_pos (Real.rpow_pos_of_pos hcU_pos _)) hsmall
  linarith

/-- `bestVertex 2 = (5/6, 1/6)` does NOT belong to $E_{\nu_0}$ for `consecutivePairMatrixTwo`
under Eq. (1)'s symplectic matrix $J$. -/
theorem bestVertex_notMem_typeSet_consecutivePairMatrixTwo
    {η : EuclideanSpace ℝ (Fin (2 * 2)) → ℝ} (hη : IsCutoff 2 η) :
    bestVertex 2 ∉ typeSet 2 (nuGamma consecutivePairMatrixTwo η 0) := by
  intro hz
  have hbound := typeSet_consecutivePairMatrixTwo_bound hη hz
  simp only [bestVertex_fst, bestVertex_snd] at hbound
  norm_num at hbound

/-- For any smooth radial cut-off $\eta$, the $n = 2$ consecutive-pair type set
$E_{\nu_0(A_{\mathrm{consec}}, \eta)}$ is strictly different from `typeTriangle 2`. -/
theorem typeSet_consecutivePairMatrixTwo_ne_typeTriangle
    {η : EuclideanSpace ℝ (Fin (2 * 2)) → ℝ} (hη : IsCutoff 2 η) :
    typeSet 2 (nuGamma consecutivePairMatrixTwo η 0) ≠ typeTriangle 2 := by
  intro heq
  have hmem : bestVertex 2 ∈ typeTriangle 2 := by
    rw [mem_typeTriangle_iff (by norm_num)]
    simp only [bestVertex_fst, bestVertex_snd]
    norm_num
  rw [← heq] at hmem
  exact bestVertex_notMem_typeSet_consecutivePairMatrixTwo hη hmem

end Remark8

end Papers.arxiv_2001_06936
