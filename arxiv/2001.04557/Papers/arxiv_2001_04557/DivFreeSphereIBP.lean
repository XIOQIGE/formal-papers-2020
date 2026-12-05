module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn P. Drake, Grady B. Wright, "A
   stable algorithm for divergence-free radial basis functions in the flat limit",
   arXiv:2001.04557 (v2), https://arxiv.org/abs/2001.04557, DOI:
   https://doi.org/10.1016/j.jcp.2020.109595. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_04557.DivFreeKernel
public import Papers.arxiv_2001_04557.VectorSphericalHarmonics

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Bernstein
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Sphere Integration by Parts and Divergence-Free $L^2(\mathbb{S}^2)$ Kernel Column Subspace

Establishes the rotational invariance integration-by-parts identity for tangential angular
derivatives on $\mathbb{S}^2$, the spectral moment pairing of `kernelColumnStreamFunction` with
scalar spherical harmonics, and uniform Bernstein polynomial approximation showing that every column
of `divFreeRbfKernel` belongs to `SphericalHarmonic.divFreeL2Subspace` (used for Section 2.4,
Eq. (14) in `DivFreeKernelMercer.lean`).

## Main declarations

* `RadialBasis.divFreeRbfKernelSphere`,
  `RadialBasis.divFreeRbfKernelSphere_mem_divFreeL2Subspace`: $C(\mathbb{S}^2, \mathbb{R}^3)$
  kernel columns and membership in $L^2_{\mathrm{div}}(\mathbb{S}^2)$.
* `RadialBasis.integral_toSphere_dotProduct_surfaceCurl_divFreeVSH`,
  `RadialBasis.integral_toSphere_kernelColumnStreamFunction_mul_cartesianRealHarmonic`:
  vector integration by parts and Mercer coefficient pairing on $\mathbb{S}^2$.

## Source correspondence

* `vector_rbf_qr_short_arxiv.tex` (`arXiv:2001.04557v2`),
  Section 2.4 (Eq. (14), lines 580–586).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2001_04557
open Papers.arxiv_2001_04557

noncomputable section

open Matrix MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Real Topology

namespace RadialBasis

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ## Rotational Integration by Parts on $\mathbb{S}^2$ -/

private noncomputable def rot01 (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]

private noncomputable def rot01' (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-Real.sin t, -Real.cos t, 0; Real.cos t, -Real.sin t, 0; 0, 0, 0]

private lemma rot01_orth (t : ℝ) : (rot01 t)ᵀ * rot01 t = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot01, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq t]

private def permMat : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

private lemma permMat_orth : permMatᵀ * permMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [permMat, Matrix.mul_apply, Fin.sum_univ_three]

private def isomOfOrthMat (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : Mᵀ * M = 1) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (M *ᵥ x.ofLp)
  invFun x := WithLp.toLp 2 (Mᵀ *ᵥ x.ofLp)
  map_add' x y := by simp [mulVec_add]
  map_smul' c x := by simp [mulVec_smul]
  left_inv x := by simp [mulVec_mulVec, hM]
  right_inv x := by simp [mulVec_mulVec, mul_eq_one_comm.mp hM]
  norm_map' x := by
    change ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : E3)‖ = ‖x‖
    have hdot : dotProduct (M *ᵥ x.ofLp) (M *ᵥ x.ofLp) = dotProduct x.ofLp x.ofLp := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hM, one_mulVec]
    have hsq : ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : E3)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      simpa only [dotProduct, sq] using hdot
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma isomOfOrthMat_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : Mᵀ * M = 1) (x : E3) :
    isomOfOrthMat M hM x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

private lemma integral_toSphere_isom_eq (e : E3 ≃ₗᵢ[ℝ] E3) (g : (Fin 3 → ℝ) → ℝ) :
    ∫ x : S2, g (e x.1).ofLp ∂(volume : Measure E3).toSphere =
      ∫ x : S2, g x.1.ofLp ∂(volume : Measure E3).toSphere := by
  rw [MvPolynomial.toSphere_volume_fin_three_eq_smul_uniformSphereMeasure,
    integral_smul_measure, integral_smul_measure]
  congr 1
  let h : S2 ≃ₜ S2 :=
    { toFun := Subtype.map e fun x hx ↦ by simpa using hx
      invFun := Subtype.map e.symm fun x hx ↦ by simpa using hx
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
      continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _ }
  have hmp : MeasurePreserving h (TauCeti.Probability.uniformSphereMeasure E3)
      (TauCeti.Probability.uniformSphereMeasure E3) :=
    ⟨h.continuous.measurable, e.map_uniformSphereMeasure⟩
  exact hmp.integral_comp h.toMeasurableEquiv.measurableEmbedding (fun x : S2 ↦ g x.1.ofLp)

private lemma sphere_ofLp_mem_closedBall2 (x : S2) :
    x.1.ofLp ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2 := by
  rw [mem_closedBall, dist_zero_right]
  have hle : ‖x.1.ofLp‖ ≤ ‖x.1‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ PiLp.norm_apply_le x.1 k
  linarith [norm_eq_of_mem_sphere x]

private lemma continuous_toLp_e3 : Continuous (fun u : Fin 3 → ℝ ↦ (WithLp.toLp 2 u : E3)) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

private lemma continuous_ofLp_e3 : Continuous (fun x : E3 ↦ x.ofLp) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).continuous

private lemma continuous_sphere_ofLp : Continuous (fun x : S2 ↦ x.1.ofLp) :=
  continuous_ofLp_e3.comp continuous_subtype_val

private lemma integral_toSphere_angularDeriv_01_eq_zero
    {h : (Fin 3 → ℝ) → ℝ} (hh : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2, ContDiffAt ℝ 1 h x) :
    ∫ x : S2,
      (x.1.ofLp 0 * TangentialCalculus.ambientGrad h x.1.ofLp 1 -
        x.1.ofLp 1 * TangentialCalculus.ambientGrad h x.1.ofLp 0)
      ∂(volume : Measure E3).toSphere = 0 := by
  let F : ℝ → S2 → ℝ := fun t x ↦ h (rot01 t *ᵥ x.1.ofLp)
  let F' : ℝ → S2 → ℝ := fun t x ↦
    dotProduct (TangentialCalculus.ambientGrad h (rot01 t *ᵥ x.1.ofLp)) (rot01' t *ᵥ x.1.ofLp)
  have hnorm_rot (t : ℝ) (x : S2) : rot01 t *ᵥ x.1.ofLp ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2 := by
    rw [mem_closedBall, dist_zero_right]
    have hnorm1 : ‖(WithLp.toLp 2 (rot01 t *ᵥ x.1.ofLp) : E3)‖ = 1 := by
      rw [← isomOfOrthMat_apply (rot01 t) (rot01_orth t) x.1]
      exact ((isomOfOrthMat (rot01 t) (rot01_orth t)).norm_map x.1).trans
        (norm_eq_of_mem_sphere x)
    have hle : ‖rot01 t *ᵥ x.1.ofLp‖ ≤ ‖(WithLp.toLp 2 (rot01 t *ᵥ x.1.ofLp) : E3)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
        PiLp.norm_apply_le (WithLp.toLp 2 (rot01 t *ᵥ x.1.ofLp)) i
    linarith
  have hconst (t : ℝ) : ∫ x : S2, F t x ∂(volume : Measure E3).toSphere =
      ∫ x : S2, F 0 x ∂(volume : Measure E3).toSphere := by
    have h1 := integral_toSphere_isom_eq (isomOfOrthMat (rot01 t) (rot01_orth t)) h
    have h2 := integral_toSphere_isom_eq (isomOfOrthMat (rot01 0) (rot01_orth 0)) h
    simp only [isomOfOrthMat_apply, WithLp.ofLp_toLp] at h1 h2
    exact h1.trans h2.symm
  have hcont_grad : ContinuousOn (TangentialCalculus.ambientGrad h)
      (Metric.closedBall (0 : Fin 3 → ℝ) 2) := by
    rw [continuousOn_pi]; intro k z hz
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).continuous.continuousAt.comp
      ((hh z hz).fderiv_right (m := 0) le_rfl).continuousAt).continuousWithinAt
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) 2).exists_bound_of_continuousOn
    hcont_grad
  have hrot_cont (t : ℝ) : Continuous (fun x : S2 ↦ rot01 t *ᵥ x.1.ofLp) := by
    rw [continuous_pi_iff]; intro i; simp only [mulVec, dotProduct, Fin.sum_univ_three]
    fun_prop
  have hh_cont : ContinuousOn h (Metric.closedBall (0 : Fin 3 → ℝ) 2) :=
    fun z hz ↦ (hh z hz).continuousAt.continuousWithinAt
  have hF_cont (t : ℝ) : Continuous (F t) :=
    hh_cont.comp_continuous (hrot_cont t) (hnorm_rot t)
  have hF'_cont : Continuous (F' 0) := by
    have hgrad0 :
        Continuous (fun x : S2 ↦ TangentialCalculus.ambientGrad h (rot01 0 *ᵥ x.1.ofLp)) :=
      hcont_grad.comp_continuous (hrot_cont 0) (hnorm_rot 0)
    have heq : F' 0 = fun x : S2 ↦
        TangentialCalculus.ambientGrad h (rot01 0 *ᵥ x.1.ofLp) 0 * (rot01' 0 *ᵥ x.1.ofLp) 0 +
        (TangentialCalculus.ambientGrad h (rot01 0 *ᵥ x.1.ofLp) 1 * (rot01' 0 *ᵥ x.1.ofLp) 1 +
         TangentialCalculus.ambientGrad h (rot01 0 *ᵥ x.1.ofLp) 2 * (rot01' 0 *ᵥ x.1.ofLp) 2) := by
      funext x; dsimp only [F']; simp [dotProduct, Fin.sum_univ_three]; ring
    rw [heq]
    have hcoord (i : Fin 3) : Continuous (fun x : S2 ↦ (rot01' 0 *ᵥ x.1.ofLp) i) := by
      simp only [mulVec, dotProduct, Fin.sum_univ_three]; fun_prop
    exact (((continuous_apply 0).comp hgrad0).mul (hcoord 0)).add
      ((((continuous_apply 1).comp hgrad0).mul (hcoord 1)).add
        (((continuous_apply 2).comp hgrad0).mul (hcoord 2)))
  have hbound : ∀ᵐ x ∂(volume : Measure E3).toSphere,
      ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t x‖ ≤ 3 * (max Cg 0 * 3) := by
    refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    have hgrad_le : ‖TangentialCalculus.ambientGrad h (rot01 t *ᵥ x.1.ofLp)‖ ≤ max Cg 0 :=
      (hCg _ (hnorm_rot t x)).trans (le_max_left _ _)
    have hx_le (j : Fin 3) : |x.1.ofLp j| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le x.1 j).trans_eq (norm_eq_of_mem_sphere x)
    have hrot'_entry (a b : Fin 3) : |rot01' t a b| ≤ 1 := by
      fin_cases a <;> fin_cases b <;>
        simp [rot01', Real.abs_sin_le_one, Real.abs_cos_le_one]
    have hrot'_le (i : Fin 3) : |(rot01' t *ᵥ x.1.ofLp) i| ≤ 3 := by
      rw [mulVec, dotProduct]
      calc |∑ j : Fin 3, rot01' t i j * x.1.ofLp j|
          ≤ ∑ j : Fin 3, |rot01' t i j * x.1.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact (mul_le_mul (hrot'_entry i j) (hx_le j) (abs_nonneg _) zero_le_one).trans_eq
              (one_mul 1)
        _ = 3 := by norm_num
    rw [Real.norm_eq_abs]
    calc |dotProduct (TangentialCalculus.ambientGrad h (rot01 t *ᵥ x.1.ofLp))
            (rot01' t *ᵥ x.1.ofLp)|
        ≤ ∑ i : Fin 3, |TangentialCalculus.ambientGrad h (rot01 t *ᵥ x.1.ofLp) i *
            (rot01' t *ᵥ x.1.ofLp) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, max Cg 0 * 3 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul ((norm_le_pi_norm _ i).trans hgrad_le) (hrot'_le i) (abs_nonneg _)
            (le_max_right _ _)
      _ = 3 * (max Cg 0 * 3) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hdiff : ∀ᵐ x ∂(volume : Measure E3).toSphere,
      ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    have hrot_d (i j : Fin 3) : HasDerivAt (fun s ↦ rot01 s i j) (rot01' t i j) t := by
      fin_cases i <;> fin_cases j <;> dsimp only [rot01, rot01']
      · exact Real.hasDerivAt_cos t
      · exact (Real.hasDerivAt_sin t).neg
      · exact hasDerivAt_const t (0 : ℝ)
      · exact Real.hasDerivAt_sin t
      · exact Real.hasDerivAt_cos t
      · exact hasDerivAt_const t (0 : ℝ)
      · exact hasDerivAt_const t (0 : ℝ)
      · exact hasDerivAt_const t (0 : ℝ)
      · exact hasDerivAt_const t (1 : ℝ)
    have hvec_coord (i : Fin 3) :
        HasDerivAt (fun s ↦ (rot01 s *ᵥ x.1.ofLp) i) ((rot01' t *ᵥ x.1.ofLp) i) t := by
      simp only [mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun j _ ↦ (hrot_d i j).mul_const (x.1.ofLp j)
    have hvec : HasDerivAt (fun s ↦ rot01 s *ᵥ x.1.ofLp) (rot01' t *ᵥ x.1.ofLp) t := by
      have hsum :
          HasDerivAt (fun s ↦ ∑ i : Fin 3, (rot01 s *ᵥ x.1.ofLp) i • (Pi.single i (1 : ℝ) :
            Fin 3 → ℝ))
          (∑ i : Fin 3, (rot01' t *ᵥ x.1.ofLp) i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) t :=
        HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
          (hvec_coord i).smul_const (Pi.single i (1 : ℝ) : Fin 3 → ℝ)
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · ext k; simp [Finset.sum_apply, Pi.single_apply]
      · ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hcomp :=
      ((hh _ (hnorm_rot t x)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hvec
    refine hcomp.congr_deriv ?_
    change (fderiv ℝ h (rot01 t *ᵥ x.1.ofLp)) (rot01' t *ᵥ x.1.ofLp) = F' t x
    rw [TangentialCalculus.fderiv_apply_eq_dotProduct_ambientGrad]
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    ((hF_cont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'_cont.aestronglyMeasurable hbound (integrable_const (3 * (max Cg 0 * 3))) hdiff).2
  have hd_zero : HasDerivAt (fun t : ℝ ↦ ∫ x : S2, F t x ∂(volume : Measure E3).toSphere) 0 0 := by
    rw [show (fun t : ℝ ↦ ∫ x : S2, F t x ∂(volume : Measure E3).toSphere) =
      fun _ ↦ ∫ x : S2, F 0 x ∂(volume : Measure E3).toSphere from funext hconst]
    exact hasDerivAt_const 0 _
  have h0 := hderiv_int.unique hd_zero
  refine Eq.trans ?_ h0; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hr0 : rot01 0 *ᵥ x.1.ofLp = x.1.ofLp := by
    ext i; fin_cases i <;>
      simp [rot01, mulVec, dotProduct, Fin.sum_univ_three]
  simp only [F', hr0, rot01', dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Real.sin_zero, Real.cos_zero, neg_zero]
  ring

private lemma permMat_mulVec (v : Fin 3 → ℝ) :
    permMat *ᵥ v = ![v 1, v 2, v 0] := by
  ext i; fin_cases i <;> simp [permMat, mulVec, dotProduct, Fin.sum_univ_three]

private lemma permMat_mulVec_0 (v : Fin 3 → ℝ) : (permMat *ᵥ v) 0 = v 1 := by
  simp [permMat, mulVec, dotProduct, Fin.sum_univ_three]

private lemma permMat_mulVec_1 (v : Fin 3 → ℝ) : (permMat *ᵥ v) 1 = v 2 := by
  simp [permMat, mulVec, dotProduct, Fin.sum_univ_three]

private lemma permMat_mulVec_2 (v : Fin 3 → ℝ) : (permMat *ᵥ v) 2 = v 0 := by
  simp [permMat, mulVec, dotProduct, Fin.sum_univ_three]

private lemma permMat_transpose_mulVec (v : Fin 3 → ℝ) :
    permMatᵀ *ᵥ v = ![v 2, v 0, v 1] := by
  ext i; fin_cases i <;> simp [permMat, mulVec, dotProduct, Fin.sum_univ_three]

private noncomputable def permLinCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  { toFun := fun z ↦ permMatᵀ *ᵥ z
    map_add' := fun u v ↦ mulVec_add _ u v
    map_smul' := fun c u ↦ mulVec_smul _ c u
    cont := by
      rw [continuous_pi_iff]; intro k
      simp only [mulVec, dotProduct, Fin.sum_univ_three]; fun_prop }

private lemma permLinCLM_apply (z : Fin 3 → ℝ) : permLinCLM z = permMatᵀ *ᵥ z := rfl

private lemma ambientGrad_comp_permLin {g : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g (permLinCLM z)) :
    TangentialCalculus.ambientGrad (fun w ↦ g (permLinCLM w)) z =
      permMat *ᵥ TangentialCalculus.ambientGrad g (permLinCLM z) := by
  have hp0 : permLinCLM (Pi.single 0 (1 : ℝ)) = Pi.single 1 (1 : ℝ) := by
    rw [permLinCLM_apply, permMat_transpose_mulVec]; ext a; fin_cases a <;> simp
  have hp1 : permLinCLM (Pi.single 1 (1 : ℝ)) = Pi.single 2 (1 : ℝ) := by
    rw [permLinCLM_apply, permMat_transpose_mulVec]; ext a; fin_cases a <;> simp
  have hp2 : permLinCLM (Pi.single 2 (1 : ℝ)) = Pi.single 0 (1 : ℝ) := by
    rw [permLinCLM_apply, permMat_transpose_mulVec]; ext a; fin_cases a <;> simp
  have hcomp : fderiv ℝ (g ∘ permLinCLM) z = (fderiv ℝ g (permLinCLM z)).comp permLinCLM :=
    (hg.hasFDerivAt.comp z permLinCLM.hasFDerivAt).fderiv
  ext k
  rw [TangentialCalculus.ambientGrad_apply]
  change fderiv ℝ (g ∘ permLinCLM) z (Pi.single k 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply]
  fin_cases k
  · change (fderiv ℝ g (permLinCLM z)) (permLinCLM (Pi.single 0 (1 : ℝ))) =
      (permMat *ᵥ TangentialCalculus.ambientGrad g (permLinCLM z)) 0
    rw [hp0, ← TangentialCalculus.ambientGrad_apply, permMat_mulVec]; rfl
  · change (fderiv ℝ g (permLinCLM z)) (permLinCLM (Pi.single 1 (1 : ℝ))) =
      (permMat *ᵥ TangentialCalculus.ambientGrad g (permLinCLM z)) 1
    rw [hp1, ← TangentialCalculus.ambientGrad_apply, permMat_mulVec]; rfl
  · change (fderiv ℝ g (permLinCLM z)) (permLinCLM (Pi.single 2 (1 : ℝ))) =
      (permMat *ᵥ TangentialCalculus.ambientGrad g (permLinCLM z)) 2
    rw [hp2, ← TangentialCalculus.ambientGrad_apply, permMat_mulVec]; rfl

private lemma integral_toSphere_angularDeriv_eq_zero_of_contDiff
    {h : (Fin 3 → ℝ) → ℝ} (hh : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2, ContDiffAt ℝ 1 h x)
    (i j : Fin 3) :
    ∫ x : S2,
      (x.1.ofLp i * TangentialCalculus.ambientGrad h x.1.ofLp j -
        x.1.ofLp j * TangentialCalculus.ambientGrad h x.1.ofLp i)
      ∂(volume : Measure E3).toSphere = 0 := by
  have hperm_mem {z : Fin 3 → ℝ} (hz : z ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2) :
      permLinCLM z ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2 := by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hz ⊢
    rw [permLinCLM_apply, permMat_transpose_mulVec]
    intro k; fin_cases k
    · exact hz 2
    · exact hz 0
    · exact hz 1
  have hperm_step {g : (Fin 3 → ℝ) → ℝ}
      (hg : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2, ContDiffAt ℝ 1 g x)
      (hg01 : ∫ x : S2, (x.1.ofLp 0 * TangentialCalculus.ambientGrad g x.1.ofLp 1 -
        x.1.ofLp 1 * TangentialCalculus.ambientGrad g x.1.ofLp 0)
        ∂(volume : Measure E3).toSphere = 0) :
      ∫ x : S2, (x.1.ofLp 1 * TangentialCalculus.ambientGrad g x.1.ofLp 2 -
        x.1.ofLp 2 * TangentialCalculus.ambientGrad g x.1.ofLp 1)
        ∂(volume : Measure E3).toSphere = 0 := by
    let g' : (Fin 3 → ℝ) → ℝ := fun z ↦ g (permLinCLM z)
    have hg'_c1 : ∀ z ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2, ContDiffAt ℝ 1 g' z := fun z hz ↦
      (hg _ (hperm_mem hz)).comp z permLinCLM.contDiff.contDiffAt
    have h01' := integral_toSphere_angularDeriv_01_eq_zero hg'_c1
    have hisom := integral_toSphere_isom_eq (isomOfOrthMat permMat permMat_orth)
      (fun u ↦ u 0 * TangentialCalculus.ambientGrad g' u 1 -
        u 1 * TangentialCalculus.ambientGrad g' u 0)
    rw [h01'] at hisom
    refine Eq.trans ?_ hisom
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hx_mem :
        (isomOfOrthMat permMat permMat_orth x.1).ofLp ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2 :=
      sphere_ofLp_mem_closedBall2 ⟨isomOfOrthMat permMat permMat_orth x.1, by simp⟩
    have hlin_eq : permLinCLM (isomOfOrthMat permMat permMat_orth x.1).ofLp = x.1.ofLp := by
      simp [permLinCLM_apply, isomOfOrthMat_apply, mulVec_mulVec, permMat_orth]
    have hdiff_pt :
        DifferentiableAt ℝ g (permLinCLM (isomOfOrthMat permMat permMat_orth x.1).ofLp) := by
      rw [hlin_eq]; exact (hg _ (sphere_ofLp_mem_closedBall2 x)).differentiableAt (by norm_num)
    have hgrad_g' := ambientGrad_comp_permLin hdiff_pt
    change _ = (isomOfOrthMat permMat permMat_orth x.1).ofLp 0 *
        TangentialCalculus.ambientGrad (fun w ↦ g (permLinCLM w))
          (isomOfOrthMat permMat permMat_orth x.1).ofLp 1 -
      (isomOfOrthMat permMat permMat_orth x.1).ofLp 1 *
        TangentialCalculus.ambientGrad (fun w ↦ g (permLinCLM w))
          (isomOfOrthMat permMat permMat_orth x.1).ofLp 0
    rw [hgrad_g', hlin_eq, isomOfOrthMat_apply,
      show (WithLp.toLp 2 (permMat *ᵥ x.1.ofLp) : E3).ofLp = permMat *ᵥ x.1.ofLp from rfl]
    simp only [permMat_mulVec_0, permMat_mulVec_1]
  have h01 := integral_toSphere_angularDeriv_01_eq_zero hh
  have h12 := hperm_step hh h01
  let h1 : (Fin 3 → ℝ) → ℝ := fun z ↦ h (permLinCLM z)
  have hh1 : ∀ z ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2, ContDiffAt ℝ 1 h1 z := fun z hz ↦
    (hh _ (hperm_mem hz)).comp z permLinCLM.contDiff.contDiffAt
  have h20 : ∫ x : S2,
      (x.1.ofLp 2 * TangentialCalculus.ambientGrad h x.1.ofLp 0 -
        x.1.ofLp 0 * TangentialCalculus.ambientGrad h x.1.ofLp 2)
      ∂(volume : Measure E3).toSphere = 0 := by
    have h12' := hperm_step hh1 (integral_toSphere_angularDeriv_01_eq_zero hh1)
    have hisom := integral_toSphere_isom_eq (isomOfOrthMat permMat permMat_orth)
      (fun u ↦ u 1 * TangentialCalculus.ambientGrad h1 u 2 -
        u 2 * TangentialCalculus.ambientGrad h1 u 1)
    rw [h12'] at hisom
    refine Eq.trans ?_ hisom
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hlin_eq : permLinCLM (isomOfOrthMat permMat permMat_orth x.1).ofLp = x.1.ofLp := by
      simp [permLinCLM_apply, isomOfOrthMat_apply, mulVec_mulVec, permMat_orth]
    have hdiff_pt :
        DifferentiableAt ℝ h (permLinCLM (isomOfOrthMat permMat permMat_orth x.1).ofLp) := by
      rw [hlin_eq]; exact (hh _ (sphere_ofLp_mem_closedBall2 x)).differentiableAt (by norm_num)
    have hgrad_h1 := ambientGrad_comp_permLin hdiff_pt
    change _ = (isomOfOrthMat permMat permMat_orth x.1).ofLp 1 *
        TangentialCalculus.ambientGrad (fun w ↦ h (permLinCLM w))
          (isomOfOrthMat permMat permMat_orth x.1).ofLp 2 -
      (isomOfOrthMat permMat permMat_orth x.1).ofLp 2 *
        TangentialCalculus.ambientGrad (fun w ↦ h (permLinCLM w))
          (isomOfOrthMat permMat permMat_orth x.1).ofLp 1
    rw [hgrad_h1, hlin_eq, isomOfOrthMat_apply,
      show (WithLp.toLp 2 (permMat *ᵥ x.1.ofLp) : E3).ofLp = permMat *ᵥ x.1.ofLp from rfl]
    simp only [permMat_mulVec_1, permMat_mulVec_2]
  have hflip {f g : S2 → ℝ} (hf : ∫ x : S2, (f x - g x) ∂(volume : Measure E3).toSphere = 0) :
      ∫ x : S2, (g x - f x) ∂(volume : Measure E3).toSphere = 0 := by
    have heq : (fun x : S2 ↦ g x - f x) = fun x : S2 ↦ -(f x - g x) := by funext x; ring
    rw [heq, integral_neg, hf, neg_zero]
  fin_cases i <;> fin_cases j
  · simp
  · exact h01
  · exact hflip h20
  · exact hflip h01
  · simp
  · exact h12
  · exact h20
  · exact hflip h12
  · simp

private lemma contDiff_top_aeval_mvPoly (Q : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦ MvPolynomial.aeval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [contDiff_const]
  | add p q ihp ihq => simp_rw [map_add]; exact ihp.add ihq
  | mul_X p j ih =>
    simp_rw [map_mul, MvPolynomial.aeval_X]
    exact ih.mul (ContinuousLinearMap.contDiff
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j))

private lemma ambientGrad_aeval_mvPoly (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    TangentialCalculus.ambientGrad (fun z ↦ MvPolynomial.aeval z P) x i =
      MvPolynomial.aeval x (MvPolynomial.pderiv i P) := by
  have heq : (fun y : Fin 3 → ℝ ↦ MvPolynomial.aeval y P) = fun y ↦ MvPolynomial.eval y P :=
    funext fun y ↦ congrFun (MvPolynomial.aeval_eq_eval y) P
  rw [TangentialCalculus.ambientGrad_apply, heq, (P.hasFDerivAt_eval x).fderiv,
    congrFun (MvPolynomial.aeval_eq_eval x) (MvPolynomial.pderiv i P)]; simp [Pi.single_apply]

private lemma continuous_finsetSum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integrable_finsetSum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finsetSum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum' s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma eval_finsetSum' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Vector integration by parts on $\mathbb{S}^2$ pairing $\mathbf{L}_{\mathbf{x}} f$ against
$\mathbf{w}_\mu^\nu = \mathbf{L}_{\mathbf{x}} Y_\mu^\nu$. -/
theorem integral_toSphere_dotProduct_surfaceCurl_divFreeVSH
    {f : (Fin 3 → ℝ) → ℝ} (hf : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2, ContDiffAt ℝ 1 f x)
    (μ₀ : ℕ) (ν₀ : ℤ) :
    ∫ x : S2, dotProduct (TangentialCalculus.surfaceCurl f x.1.ofLp)
        (SphericalHarmonic.divFreeVSH μ₀ ν₀ x.1.ofLp) ∂(volume : Measure E3).toSphere =
      (μ₀ : ℝ) * (μ₀ + 1) *
        ∫ x : S2, f x.1.ofLp * SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp
          ∂(volume : Measure E3).toSphere := by
  set P := SphericalHarmonic.cartesianRealHarmonicMvPoly μ₀ ν₀
  have hcont_f : ContinuousOn (TangentialCalculus.ambientGrad f)
      (Metric.closedBall (0 : Fin 3 → ℝ) 2) := by
    rw [continuousOn_pi]; intro k z hz
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).continuous.continuousAt.comp
      ((hf z hz).fderiv_right (m := 0) le_rfl).continuousAt).continuousWithinAt
  have hg_cont : Continuous (fun x : S2 ↦ TangentialCalculus.ambientGrad f x.1.ofLp) :=
    hcont_f.comp_continuous continuous_sphere_ofLp sphere_ofLp_mem_closedBall2
  have hf_cont : Continuous (fun x : S2 ↦ f x.1.ofLp) :=
    ContinuousOn.comp_continuous
      (fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt)
      continuous_sphere_ofLp sphere_ofLp_mem_closedBall2
  have hpt (x : Fin 3 → ℝ) :
      dotProduct (TangentialCalculus.surfaceCurl f x) (SphericalHarmonic.divFreeVSH μ₀ ν₀ x) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        (x i * TangentialCalculus.ambientGrad f x j - x j * TangentialCalculus.ambientGrad f x i) *
          MvPolynomial.aeval x (MvPolynomial.angularDeriv i j P) := by
    rw [SphericalHarmonic.divFreeVSH_eq_aeval_angularDeriv]
    simp only [TangentialCalculus.surfaceCurl_eq_cross, cross_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, MvPolynomial.angularDeriv_apply, map_sub, map_mul, MvPolynomial.aeval_X]
    ring
  have hcont_term (i j : Fin 3) : Continuous (fun x : S2 ↦
      (x.1.ofLp i * TangentialCalculus.ambientGrad f x.1.ofLp j -
        x.1.ofLp j * TangentialCalculus.ambientGrad f x.1.ofLp i) *
      MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P)) :=
    ((((continuous_apply i).comp continuous_sphere_ofLp).mul
      ((continuous_apply j).comp hg_cont)).sub
      (((continuous_apply j).comp continuous_sphere_ofLp).mul
        ((continuous_apply i).comp hg_cont))).mul
      ((contDiff_top_aeval_mvPoly (MvPolynomial.angularDeriv i j P)).continuous.comp
        continuous_sphere_ofLp)
  have hint_sum (i j : Fin 3) : Integrable (fun x : S2 ↦
      (x.1.ofLp i * TangentialCalculus.ambientGrad f x.1.ofLp j -
        x.1.ofLp j * TangentialCalculus.ambientGrad f x.1.ofLp i) *
      MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P))
      (volume : Measure E3).toSphere :=
    (hcont_term i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sum_row (i : Fin 3) : Integrable (fun x : S2 ↦ ∑ j : Fin 3,
      (x.1.ofLp i * TangentialCalculus.ambientGrad f x.1.ofLp j -
        x.1.ofLp j * TangentialCalculus.ambientGrad f x.1.ofLp i) *
      MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P))
      (volume : Measure E3).toSphere :=
    (continuous_finsetSum' Finset.univ _ fun j _ ↦ hcont_term i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcont_cas (i j : Fin 3) : Continuous (fun x : S2 ↦
      f x.1.ofLp * MvPolynomial.aeval x.1.ofLp
        (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P))) :=
    hf_cont.mul ((contDiff_top_aeval_mvPoly
      (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P))).continuous.comp
      continuous_sphere_ofLp)
  have hint_cas (i j : Fin 3) : Integrable (fun x : S2 ↦
      f x.1.ofLp * MvPolynomial.aeval x.1.ofLp
        (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P)))
      (volume : Measure E3).toSphere :=
    (hcont_cas i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_cas_row (i : Fin 3) : Integrable (fun x : S2 ↦ ∑ j : Fin 3,
      f x.1.ofLp * MvPolynomial.aeval x.1.ofLp
        (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P)))
      (volume : Measure E3).toSphere :=
    (continuous_finsetSum' Finset.univ _ fun j _ ↦ hcont_cas i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hibp (i j : Fin 3) :
      ∫ x : S2,
        (x.1.ofLp i * TangentialCalculus.ambientGrad f x.1.ofLp j -
          x.1.ofLp j * TangentialCalculus.ambientGrad f x.1.ofLp i) *
        MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P)
        ∂(volume : Measure E3).toSphere =
      -∫ x : S2, f x.1.ofLp * MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P))
        ∂(volume : Measure E3).toSphere := by
    let Q := MvPolynomial.angularDeriv i j P
    have h0 := integral_toSphere_angularDeriv_eq_zero_of_contDiff
      (fun x hx ↦ (hf x hx).mul ((contDiff_top_aeval_mvPoly Q).of_le (by norm_num)).contDiffAt) i j
    have hleib (x : S2) :
        x.1.ofLp i * TangentialCalculus.ambientGrad (fun z ↦ f z * MvPolynomial.aeval z Q)
          x.1.ofLp j - x.1.ofLp j *
          TangentialCalculus.ambientGrad (fun z ↦ f z * MvPolynomial.aeval z Q) x.1.ofLp i =
        (x.1.ofLp i * TangentialCalculus.ambientGrad f x.1.ofLp j -
          x.1.ofLp j * TangentialCalculus.ambientGrad f x.1.ofLp i) *
          MvPolynomial.aeval x.1.ofLp Q +
        f x.1.ofLp * MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j Q) := by
      have hgrad := TangentialCalculus.ambientGrad_mul
        ((hf x.1.ofLp (sphere_ofLp_mem_closedBall2 x)).differentiableAt (by norm_num))
        ((contDiff_top_aeval_mvPoly Q).differentiable (by norm_num) x.1.ofLp)
      have hgi := congrFun hgrad i; have hgj := congrFun hgrad j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ambientGrad_aeval_mvPoly] at hgi hgj
      rw [hgi, hgj, MvPolynomial.angularDeriv_apply, map_sub, map_mul, map_mul,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X]; ring
    simp_rw [hleib] at h0; rw [integral_add (hint_sum i j) (hint_cas i j)] at h0; linarith
  have hrow_eq (i : Fin 3) :
      ∫ x : S2, (∑ j : Fin 3,
          (x.1.ofLp i * TangentialCalculus.ambientGrad f x.1.ofLp j -
            x.1.ofLp j * TangentialCalculus.ambientGrad f x.1.ofLp i) *
          MvPolynomial.aeval x.1.ofLp (MvPolynomial.angularDeriv i j P))
          ∂(volume : Measure E3).toSphere =
        -∫ x : S2, (∑ j : Fin 3, f x.1.ofLp * MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P)))
          ∂(volume : Measure E3).toSphere := by
    rw [integral_finsetSum' Finset.univ _ fun j _ ↦ hint_sum i j,
      integral_finsetSum' Finset.univ _ fun j _ ↦ hint_cas i j, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hibp i j
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum' Finset.univ _ fun i _ ↦ hint_sum_row i]
  simp_rw [hrow_eq]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum' Finset.univ _ fun i _ ↦ hint_cas_row i,
    mul_neg, ← neg_mul, ← integral_const_mul]
  have hcas : ∀ x : S2, -(1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, f x.1.ofLp *
        MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P)) =
      (μ₀ : ℝ) * (μ₀ + 1) *
        (f x.1.ofLp * SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) := by
    intro x
    have hmul : ∑ i : Fin 3, ∑ j : Fin 3, f x.1.ofLp * MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P)) =
        f x.1.ofLp * ∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.aeval x.1.ofLp
          (MvPolynomial.angularDeriv i j (MvPolynomial.angularDeriv i j P)) := by
      simp_rw [← Finset.mul_sum]
    have hs := SphericalHarmonic.sum_sq_angularDeriv_cartesianRealHarmonicMvPoly_sphere μ₀ ν₀ x
    rw [hmul]
    dsimp only [P]
    linear_combination -f x.1.ofLp * hs
  simp_rw [hcas, integral_const_mul]

private lemma integral_toSphere_radial_mul_cartesianRealHarmonic
    {ψ : ℝ → ℝ} {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 1))
    (y : S2) (μ₀ : ℕ) {ν₀ : ℤ} (hν₀ : |ν₀| ≤ (μ₀ : ℤ)) :
    ∫ x : S2, ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp)) *
        SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp ∂(volume : Measure E3).toSphere =
      (1 / 2 : ℝ) * c μ₀ * ε ^ (2 * μ₀) *
        SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ y.1.ofLp := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ (X := S2)).exists_bound_of_continuousOn
    ((SphericalHarmonic.continuous_cartesianRealHarmonic μ₀ ν₀).comp
      continuous_sphere_ofLp).continuousOn
  let M : ℝ := max M₀ 0
  let F : ℕ → S2 → ℝ := fun μ x ↦
    (∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
      SphericalHarmonic.halvedOrderWeight ν *
        (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
        SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp) *
      SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp
  let bound : ℕ → S2 → ℝ := fun μ _ ↦ M * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 1)
  have hF_meas (μ : ℕ) : AEStronglyMeasurable (F μ) (volume : Measure E3).toSphere :=
    (((continuous_finsetSum' _ _ fun ν _ ↦ continuous_const.mul
      ((SphericalHarmonic.continuous_cartesianRealHarmonic μ ν).comp continuous_sphere_ofLp)).mul
      ((SphericalHarmonic.continuous_cartesianRealHarmonic μ₀ ν₀).comp
        continuous_sphere_ofLp))).aestronglyMeasurable
  have hF_le (μ : ℕ) : ∀ᵐ x ∂(volume : Measure E3).toSphere, ‖F μ x‖ ≤ bound μ x := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hadd : ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
        SphericalHarmonic.halvedOrderWeight ν *
          (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
          SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp =
        (c μ * ε ^ (2 * μ)) * ((2 * (μ : ℝ) + 1) / (8 * π) *
          (Polynomial.legendre μ).eval ⟪(x : E3), (y : E3)⟫_ℝ) := by
      have hsum_eq : ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp =
          (c μ * ε ^ (2 * μ)) * ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
            SphericalHarmonic.halvedOrderWeight ν *
              SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp *
              SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ by ring
      rw [hsum_eq, SphericalHarmonic.sum_halvedOrderWeight_cartesianRealHarmonic_mul]
    have hinner : ⟪(x : E3), (y : E3)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
      have h := abs_real_inner_le_norm (x : E3) (y : E3)
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h; exact abs_le.mp h
    have hleg := Polynomial.abs_legendre_eval_le_one μ hinner
    have hcoeff : |(2 * (μ : ℝ) + 1) / (8 * π)| ≤ (μ : ℝ) + 1 := by
      have hpi : (2 : ℝ) ≤ 8 * π := by linarith [Real.two_le_pi]
      rw [abs_of_pos (by positivity)]
      have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * (μ : ℝ) + 1)
        (by norm_num : (0 : ℝ) < 2) hpi
      linarith
    have hy0 : |SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp| ≤ M :=
      (hM₀ x (mem_univ x)).trans (le_max_left M₀ 0)
    dsimp only [F, bound]; rw [hadd, Real.norm_eq_abs, abs_mul, abs_mul]
    calc |c μ * ε ^ (2 * μ)| *
          |(2 * (μ : ℝ) + 1) / (8 * π) * (Polynomial.legendre μ).eval ⟪(x : E3), (y : E3)⟫_ℝ| *
          |SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp|
        = |c μ * ε ^ (2 * μ)| * (|(2 * (μ : ℝ) + 1) / (8 * π)| *
            |(Polynomial.legendre μ).eval ⟪(x : E3), (y : E3)⟫_ℝ|) *
            |SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp| := by
          rw [abs_mul ((2 * (μ : ℝ) + 1) / (8 * π))]
      _ ≤ |c μ * ε ^ (2 * μ)| * (((μ : ℝ) + 1) * 1) * M := by gcongr
      _ = M * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 1) := by ring
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Filter.Eventually.of_forall fun _ ↦ hsumm.mul_left M)
    (integrable_const (∑' μ : ℕ, M * (|c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 1)))
    (Filter.Eventually.of_forall fun x ↦
      (hmercer x y).mul_right (SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp))
  have hterm (μ : ℕ) : ∫ x : S2, F μ x ∂(volume : Measure E3).toSphere =
      if μ = μ₀ then (1 / 2 : ℝ) * c μ₀ * ε ^ (2 * μ₀) *
        SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ y.1.ofLp else 0 := by
    let term : ℤ → S2 → ℝ := fun ν x ↦
      (SphericalHarmonic.halvedOrderWeight ν *
        (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp)) *
        (SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp *
          SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp)
    have hsplit : F μ = fun x : S2 ↦ ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ, term ν x := by
      funext x; dsimp only [F, term]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    have hint_term (ν : ℤ) : Integrable (term ν) (volume : Measure E3).toSphere :=
      (continuous_const.mul (((SphericalHarmonic.continuous_cartesianRealHarmonic μ ν).comp
        continuous_sphere_ofLp).mul ((SphericalHarmonic.continuous_cartesianRealHarmonic μ₀ ν₀).comp
        continuous_sphere_ofLp))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hsplit, integral_finsetSum' (Finset.Icc (-(μ : ℤ)) μ) term fun ν _ ↦ hint_term ν]
    by_cases hμ : μ = μ₀
    · subst hμ; rw [ite_eq_left rfl, Finset.sum_eq_single ν₀]
      · rw [integral_const_mul,
          SphericalHarmonic.integral_toSphere_cartesianRealHarmonic_mul hν₀ hν₀, ite_eq_left rfl]
        by_cases h0 : ν₀ = 0 <;> simp [SphericalHarmonic.halvedOrderWeight_def, h0] <;> ring
      · intro ν _ hν; rw [integral_const_mul,
          SphericalHarmonic.integral_toSphere_cartesianRealHarmonic_mul_eq_zero_of_ne
            (fun h ↦ hν (Prod.mk.inj h).2), mul_zero]
      · intro hmem; exact absurd (Finset.mem_Icc.mpr (abs_le.mp hν₀)) hmem
    · rw [ite_eq_right hμ]; refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [integral_const_mul,
        SphericalHarmonic.integral_toSphere_cartesianRealHarmonic_mul_eq_zero_of_ne
          (fun h ↦ hμ (Prod.mk.inj h).1), mul_zero]
  simp_rw [hterm] at hdom; exact hdom.unique (hasSum_ite_eq μ₀ _)

private lemma exists_open_interval_contDiffAt3 {ψ : ℝ → ℝ}
    (hψ : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Ioo (-δ) (30 + δ), ContDiffAt ℝ 3 ψ s := by
  have hopen : IsOpen {s : ℝ | ContDiffAt ℝ 3 ψ s} :=
    isOpen_iff_mem_nhds.mpr fun s hs ↦ hs.eventually (by norm_num)
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hopen hψ
  refine ⟨δ, hδ, fun s hs ↦ hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  rcases le_total s 0 with hs0 | hs0
  · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hs0]; linarith [hs.1]
  · rcases le_total s 30 with hs30 | hs30
    · exact ⟨s, ⟨hs0, hs30⟩, by simpa⟩
    · refine ⟨30, ⟨by norm_num, le_rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hs.2]

/-- Spectral moment pairing between `kernelColumnStreamFunction` and scalar spherical harmonics
on $\mathbb{S}^2$. -/
theorem integral_toSphere_kernelColumnStreamFunction_mul_cartesianRealHarmonic
    {ψ : ℝ → ℝ} (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s)
    {c : ℕ → ℝ} {ε : ℝ}
    (hmercer : ∀ x y : S2, HasSum (fun μ : ℕ ↦
        ∑ ν ∈ Finset.Icc (-(μ : ℤ)) μ,
          SphericalHarmonic.halvedOrderWeight ν *
            (c μ * ε ^ (2 * μ) * SphericalHarmonic.cartesianRealHarmonic μ ν y.1.ofLp) *
            SphericalHarmonic.cartesianRealHarmonic μ ν x.1.ofLp)
      (ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))))
    (hsumm : Summable (fun μ : ℕ ↦ |c μ * ε ^ (2 * μ)| * ((μ : ℝ) + 1) ^ 1))
    (y : S2) (v : Fin 3 → ℝ) (μ₀ : ℕ) {ν₀ : ℤ} (hν₀ : |ν₀| ≤ (μ₀ : ℤ)) :
    ∫ x : S2, kernelColumnStreamFunction ψ y.1.ofLp v x.1.ofLp *
        SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp ∂(volume : Measure E3).toSphere =
      (1 / 2 : ℝ) * ε ^ (2 * μ₀) * c μ₀ *
        dotProduct (SphericalHarmonic.divFreeVSH μ₀ ν₀ y.1.ofLp) v := by
  obtain ⟨δ, hδ, hψ_open⟩ := exists_open_interval_contDiffAt3 hψ_c3
  let U : Set (Fin 3 → ℝ) := {z : Fin 3 → ℝ | ‖(WithLp.toLp 2 z : E3)‖ < 3}
  have hUo : IsOpen U := isOpen_lt continuous_toLp_e3.norm continuous_const
  have hz_mem_U (z : S2) : z.1.ofLp ∈ U := by
    change ‖z.1‖ < 3; rw [norm_eq_of_mem_sphere z]; norm_num
  have hyU : y.1.ofLp ∈ U := hz_mem_U y
  let F : (Fin 3 → ℝ) → ℝ := fun z ↦
    ∫ x : S2, ψ (dotProduct (x.1.ofLp - z) (x.1.ofLp - z)) *
      SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp ∂(volume : Measure E3).toSphere
  let G : (Fin 3 → ℝ) → ℝ := fun z ↦
    (1 / 2 : ℝ) * c μ₀ * ε ^ (2 * μ₀) *
      SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ z
  have hsq_mem (z : Fin 3 → ℝ) (hz : z ∈ U) (x : S2) :
      dotProduct (x.1.ofLp - z) (x.1.ofLp - z) ∈ Set.Ioo (-δ) (30 + δ) := by
    rw [dotProduct_eq_norm_sq_e3]
    refine ⟨by linarith [sq_nonneg ‖(WithLp.toLp 2 (x.1.ofLp - z) : E3)‖], ?_⟩
    have hvec : (WithLp.toLp 2 (x.1.ofLp - z) : E3) = x.1 - WithLp.toLp 2 z := rfl
    have hnorm : ‖x.1 - WithLp.toLp 2 z‖ < 4 := by
      calc ‖x.1 - WithLp.toLp 2 z‖ ≤ ‖x.1‖ + ‖WithLp.toLp 2 z‖ := norm_sub_le _ _
        _ < 1 + 3 := add_lt_add_of_le_of_lt (le_of_eq (norm_eq_of_mem_sphere x)) hz
        _ = 4 := by norm_num
    rw [hvec]; nlinarith [norm_nonneg (x.1 - WithLp.toLp 2 z)]
  let Φ : (Fin 3 → ℝ) → S2 → ℝ := fun z x ↦
    ψ (dotProduct (x.1.ofLp - z) (x.1.ofLp - z)) *
      SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp
  let Φ' : (Fin 3 → ℝ) → S2 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun z x ↦
    ∑ i : Fin 3,
      (-2 * deriv ψ (dotProduct (x.1.ofLp - z) (x.1.ofLp - z)) *
        (x.1.ofLp i - z i) * SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hΦ_fderiv (z : Fin 3 → ℝ) (hz : z ∈ U) (x : S2) :
      HasFDerivAt (fun w ↦ Φ w x) (Φ' z x) z := by
    let s : (Fin 3 → ℝ) → ℝ := fun w ↦ dotProduct (x.1.ofLp - w) (x.1.ofLp - w)
    have hs_eq : s = fun w ↦ dotProduct (w - x.1.ofLp) (w - x.1.ofLp) := funext fun w ↦ by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply]; ring
    have hs_diff : DifferentiableAt ℝ s z := by
      rw [hs_eq]; exact differentiableAt_dotProduct_sub_self x.1.ofLp z
    have hψ_d : DifferentiableAt ℝ ψ (s z) :=
      (hψ_open _ (hsq_mem z hz x)).differentiableAt (by norm_num)
    have hcomp := (hψ_d.hasFDerivAt.comp z hs_diff.hasFDerivAt).mul_const
      (SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp)
    refine hcomp.congr_fderiv ?_
    ext w
    simp only [Φ', sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hfs : fderiv ℝ s z w = ∑ i : Fin 3, (2 * (z i - x.1.ofLp i)) * w i := by
      have h1 : fderiv ℝ s z = fderiv ℝ (fun u ↦ dotProduct (u - x.1.ofLp) (u - x.1.ofLp)) z := by
        rw [hs_eq]
      rw [h1]
      have hw_eq : w = ∑ i : Fin 3, w i • Pi.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw_eq]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← TangentialCalculus.ambientGrad_apply,
        ambientGrad_dotProduct_sub_self]
      simp [mul_comm]
    change SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp *
        (fderiv ℝ ψ (s z) (fderiv ℝ s z w)) = _
    rw [hfs, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hder : fderiv ℝ ψ (s z) (2 * (z i - x.1.ofLp i) * w i) =
        deriv ψ (s z) * (2 * (z i - x.1.ofLp i) * w i) := by
      rw [show 2 * (z i - x.1.ofLp i) * w i = (2 * (z i - x.1.ofLp i) * w i) • (1 : ℝ) from by
        simp, map_smul, smul_eq_mul]
      change _ * deriv ψ (s z) = _
      ring
    rw [hder]; ring
  have hΦ_cont : ContinuousOn Φ.uncurry (U ×ˢ Set.univ) := by
    intro p hp
    have hsq_cont : Continuous (fun q : (Fin 3 → ℝ) × S2 ↦
        dotProduct (q.2.1.ofLp - q.1) (q.2.1.ofLp - q.1)) := by
      simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three]; fun_prop
    have hψ_cont : ContinuousOn ψ (Set.Ioo (-δ) (30 + δ)) :=
      fun s hs ↦ (hψ_open s hs).continuousAt.continuousWithinAt
    have hmaps : Set.MapsTo (fun q : (Fin 3 → ℝ) × S2 ↦
        dotProduct (q.2.1.ofLp - q.1) (q.2.1.ofLp - q.1)) (U ×ˢ Set.univ) (Set.Ioo (-δ) (30 + δ)) :=
      fun q hq ↦ hsq_mem q.1 hq.1 q.2
    exact ((hψ_cont.comp hsq_cont.continuousOn hmaps).mul
      ((SphericalHarmonic.continuous_cartesianRealHarmonic μ₀ ν₀).comp
        (continuous_sphere_ofLp.comp continuous_snd)).continuousOn) p hp
  have hΦ'_cont : ContinuousOn (fun p : (Fin 3 → ℝ) × S2 ↦ fderiv ℝ (fun w ↦ Φ w p.2) p.1)
      (U ×ˢ Set.univ) := by
    have heq : Set.EqOn (fun p : (Fin 3 → ℝ) × S2 ↦ fderiv ℝ (fun w ↦ Φ w p.2) p.1)
        (fun p : (Fin 3 → ℝ) × S2 ↦ Φ' p.1 p.2) (U ×ˢ Set.univ) :=
      fun p hp ↦ (hΦ_fderiv p.1 hp.1 p.2).fderiv
    rw [continuousOn_congr heq]
    have hsq_cont : Continuous (fun q : (Fin 3 → ℝ) × S2 ↦
        dotProduct (q.2.1.ofLp - q.1) (q.2.1.ofLp - q.1)) := by
      simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three]; fun_prop
    have hd1_cont : ContinuousOn (deriv ψ) (Set.Ioo (-δ) (30 + δ)) := fun s hs ↦
      (contDiffAt_deriv_of_contDiffAt_succ (n := 2) (hψ_open s hs)).continuousAt.continuousWithinAt
    have hmaps : Set.MapsTo (fun q : (Fin 3 → ℝ) × S2 ↦
        dotProduct (q.2.1.ofLp - q.1) (q.2.1.ofLp - q.1)) (U ×ˢ Set.univ) (Set.Ioo (-δ) (30 + δ)) :=
      fun q hq ↦ hsq_mem q.1 hq.1 q.2
    have hterm (i : Fin 3) : ContinuousOn (fun p : (Fin 3 → ℝ) × S2 ↦
        (-2 * deriv ψ (dotProduct (p.2.1.ofLp - p.1) (p.2.1.ofLp - p.1)) *
          (p.2.1.ofLp i - p.1 i) * SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ p.2.1.ofLp) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) (U ×ˢ Set.univ) := by
      refine ContinuousOn.smul ((((continuousOn_const.mul (hd1_cont.comp hsq_cont.continuousOn
        hmaps)).mul (((continuous_apply i).comp (continuous_sphere_ofLp.comp continuous_snd)).sub
          ((continuous_apply i).comp continuous_fst)).continuousOn).mul
        ((SphericalHarmonic.continuous_cartesianRealHarmonic μ₀ ν₀).comp
          (continuous_sphere_ofLp.comp continuous_snd)).continuousOn)) continuousOn_const
    have hsum3 : (fun p : (Fin 3 → ℝ) × S2 ↦ Φ' p.1 p.2) =
        fun p ↦
          (((-2 * deriv ψ (dotProduct (p.2.1.ofLp - p.1) (p.2.1.ofLp - p.1)) *
            (p.2.1.ofLp 0 - p.1 0) * SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ p.2.1.ofLp) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) +
          ((-2 * deriv ψ (dotProduct (p.2.1.ofLp - p.1) (p.2.1.ofLp - p.1)) *
            (p.2.1.ofLp 1 - p.1 1) * SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ p.2.1.ofLp) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1)) +
          ((-2 * deriv ψ (dotProduct (p.2.1.ofLp - p.1) (p.2.1.ofLp - p.1)) *
            (p.2.1.ofLp 2 - p.1 2) * SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ p.2.1.ofLp) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) := by
      funext p; dsimp only [Φ']; rw [Fin.sum_univ_three]
    rw [hsum3]; exact ((hterm 0).add (hterm 1)).add (hterm 2)
  have hdiff_F (z : Fin 3 → ℝ) (hz : z ∈ U) :
      HasFDerivAt F (∫ x : S2, fderiv ℝ (fun w ↦ Φ w x) z ∂(volume : Measure E3).toSphere) z := by
    have heq : F = fun w ↦ ∫ x in (Set.univ : Set S2), Φ w x ∂(volume : Measure E3).toSphere := by
      funext w; simp [F, Φ]
    have hres := hasFDerivAt_integral_of_continuousOn_fderiv (hUo.mem_nhds hz)
      isCompact_univ MeasurableSet.univ (measure_ne_top ((volume : Measure E3).toSphere) Set.univ)
      Subset.rfl hΦ_cont (fun x _ w hw ↦ (hΦ_fderiv w hw x).differentiableAt.differentiableWithinAt)
      hΦ'_cont
    simpa only [heq, setIntegral_univ] using hres
  have hdy := hdiff_F y.1.ofLp hyU
  have hcurl_zero : TangentialCalculus.surfaceCurl (fun w ↦ F w - G w) y.1.ofLp = 0 := by
    have hdiff_sub (z : S2) : DifferentiableAt ℝ (fun w ↦ F w - G w) z.1.ofLp :=
      (hdiff_F z.1.ofLp (hz_mem_U z)).differentiableAt.sub
        (((SphericalHarmonic.contDiff_cartesianRealHarmonic μ₀ ν₀).differentiable
          (by norm_num) z.1.ofLp).const_mul _)
    exact (TangentialCalculus.surfaceCurl_eq_zero_on_sphere_iff_eq_const hdiff_sub).mpr
      ⟨0, fun z ↦ sub_eq_zero.mpr
        (integral_toSphere_radial_mul_cartesianRealHarmonic hmercer hsumm z μ₀ hν₀)⟩ y
  rw [TangentialCalculus.surfaceCurl_sub hdy.differentiableAt
    (((SphericalHarmonic.contDiff_cartesianRealHarmonic μ₀ ν₀).differentiable
      (by norm_num) y.1.ofLp).const_mul _), sub_eq_zero] at hcurl_zero
  have hint_fd : Integrable (fun x : S2 ↦ fderiv ℝ (fun w ↦ Φ w x) y.1.ofLp)
      (volume : Measure E3).toSphere :=
    (hΦ'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨hyU, mem_univ x⟩).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hΦ_coord (x : S2) (j : Fin 3) :
      (fderiv ℝ (fun w ↦ Φ w x) y.1.ofLp) (Pi.single j 1) =
        ((SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
          TangentialCalculus.ambientGrad
            (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp) j := by
    have hsq' :
        DifferentiableAt ℝ (fun w ↦ dotProduct (x.1.ofLp - w) (x.1.ofLp - w)) y.1.ofLp := by
      rw [show (fun w ↦ dotProduct (x.1.ofLp - w) (x.1.ofLp - w)) =
        fun w ↦ dotProduct (w - x.1.ofLp) (w - x.1.ofLp) from funext fun w ↦ by
          simp only [dotProduct]; refine Finset.sum_congr rfl fun _ _ ↦ by
            simp only [Pi.sub_apply]; ring]
      exact differentiableAt_dotProduct_sub_self x.1.ofLp y.1.ofLp
    have hd_x :
        DifferentiableAt ℝ (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp :=
      ((hψ_open _ (hsq_mem y.1.ofLp hyU x)).differentiableAt (by norm_num)).comp y.1.ofLp hsq'
    have hΦ_eq : (fun w ↦ Φ w x) = fun w ↦
        ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w)) *
          SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp := rfl
    rw [hΦ_eq, fderiv_mul_const hd_x, smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
      TangentialCalculus.ambientGrad_apply]
  have hint_coord (j : Fin 3) : Integrable (fun x : S2 ↦
      ((SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
        TangentialCalculus.ambientGrad
          (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp) j)
      (volume : Measure E3).toSphere := by
    simp_rw [← hΦ_coord _ j]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).integrable_comp hint_fd
  have hint_vec : Integrable (fun x : S2 ↦
      (SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
        TangentialCalculus.ambientGrad
          (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp)
      (volume : Measure E3).toSphere :=
    integrable_pi_iff.mpr hint_coord
  have hgrad_F : TangentialCalculus.ambientGrad F y.1.ofLp =
      ∫ x : S2, (SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
          (TangentialCalculus.ambientGrad
            (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp)
        ∂(volume : Measure E3).toSphere := by
    ext k; rw [TangentialCalculus.ambientGrad_apply, hdy.fderiv,
      ContinuousLinearMap.integral_apply hint_fd]
    simp_rw [hΦ_coord _ k]
    exact (eval_integral hint_coord k).symm
  have hcurl_G : TangentialCalculus.surfaceCurl G y.1.ofLp =
      ((1 / 2 : ℝ) * ε ^ (2 * μ₀) * c μ₀) •
        SphericalHarmonic.divFreeVSH μ₀ ν₀ y.1.ofLp := by
    have heq : G = fun z ↦ ((1 / 2 : ℝ) * ε ^ (2 * μ₀) * c μ₀) *
        SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ z := by funext z; dsimp only [G]; ring
    rw [heq, TangentialCalculus.surfaceCurl_const_smul, SphericalHarmonic.divFreeVSH_def]
  have hdot := congrArg (fun u ↦ dotProduct u v) hcurl_zero
  rw [hcurl_G, smul_dotProduct, smul_eq_mul] at hdot
  have hmul_int : (TauCeti.crossProductMatrix ℝ y.1.ofLp) *ᵥ (∫ x : S2,
        (SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
          (TangentialCalculus.ambientGrad
            (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp)
        ∂(volume : Measure E3).toSphere) =
      ∫ x : S2, (TauCeti.crossProductMatrix ℝ y.1.ofLp) *ᵥ
        ((SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
          (TangentialCalculus.ambientGrad
            (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp))
        ∂(volume : Measure E3).toSphere := by
    let Mclm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      (TauCeti.crossProductMatrix ℝ y.1.ofLp).mulVecLin.toContinuousLinearMap
    exact (Mclm.integral_comp_comm hint_vec).symm
  have hint_vec2 : Integrable (fun x : S2 ↦ (TauCeti.crossProductMatrix ℝ y.1.ofLp) *ᵥ
      ((SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
        (TangentialCalculus.ambientGrad
          (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp)))
      (volume : Measure E3).toSphere := by
    let Mclm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
      (TauCeti.crossProductMatrix ℝ y.1.ofLp).mulVecLin.toContinuousLinearMap
    exact Mclm.integrable_comp hint_vec
  have hdot_int : dotProduct (∫ x : S2, (TauCeti.crossProductMatrix ℝ y.1.ofLp) *ᵥ
        ((SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
          (TangentialCalculus.ambientGrad
            (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp))
        ∂(volume : Measure E3).toSphere) v =
      ∫ x : S2, dotProduct ((TauCeti.crossProductMatrix ℝ y.1.ofLp) *ᵥ
        ((SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
          (TangentialCalculus.ambientGrad
            (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp))) v
        ∂(volume : Measure E3).toSphere := by
    let Vlin : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ dotProduct w v
        map_add' := fun w₁ w₂ ↦ add_dotProduct w₁ w₂ v
        map_smul' := fun c w ↦ by simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply] }
    let Vclm : (Fin 3 → ℝ) →L[ℝ] ℝ := Vlin.toContinuousLinearMap
    have hc := Vclm.integral_comp_comm hint_vec2
    change (∫ x : S2, dotProduct ((TauCeti.crossProductMatrix ℝ y.1.ofLp) *ᵥ
      ((SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
        (TangentialCalculus.ambientGrad
          (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp))) v
      ∂(volume : Measure E3).toSphere) =
      dotProduct (∫ x : S2, (TauCeti.crossProductMatrix ℝ y.1.ofLp) *ᵥ
        ((SphericalHarmonic.cartesianRealHarmonic μ₀ ν₀ x.1.ofLp) •
          (TangentialCalculus.ambientGrad
            (fun w ↦ ψ (dotProduct (x.1.ofLp - w) (x.1.ofLp - w))) y.1.ofLp))
        ∂(volume : Measure E3).toSphere) v at hc
    exact hc.symm
  rw [← hdot, TangentialCalculus.surfaceCurl_def, hgrad_F, hmul_int, hdot_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mulVec_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm _ v,
    TangentialCalculus.dotProduct_crossProductMatrix_mulVec,
    ambientGrad_radial_swap, dotProduct_neg, neg_neg, dotProduct_comm,
    kernelColumnStreamFunction_def]; ring

/-! ## Polynomial Density and $L^2_{\mathrm{div}}(\mathbb{S}^2)$ Subspace Membership -/

private def surfaceCurlSphereC (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) :
    C(S2, E3) where
  toFun x := WithLp.toLp 2 (TangentialCalculus.surfaceCurl F x.1.ofLp)
  continuous_toFun := continuous_toLp_e3.comp
    ((TangentialCalculus.contDiff_surfaceCurl (m := 0) hF (by norm_num)).continuous.comp
      continuous_sphere_ofLp)

private lemma surfaceCurlSphereC_apply (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (x : S2) :
    surfaceCurlSphereC F hF x = WithLp.toLp 2 (TangentialCalculus.surfaceCurl F x.1.ofLp) := rfl

private def surfaceCurlMvPolySphere (P : MvPolynomial (Fin 3) ℝ) : C(S2, E3) :=
  surfaceCurlSphereC (fun z ↦ MvPolynomial.aeval z P)
    ((contDiff_top_aeval_mvPoly P).of_le (by norm_num))

private lemma surfaceCurlMvPolySphere_mem_divFreeL2Subspace (P : MvPolynomial (Fin 3) ℝ) :
    ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ (surfaceCurlMvPolySphere P) ∈
      SphericalHarmonic.divFreeL2Subspace := by
  let M : Submodule ℝ C(S2, ℝ) :=
    { carrier := {f : C(S2, ℝ) | ∃ (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 1 F),
        (∀ x : S2, F x.1.ofLp = f x) ∧
        ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ (surfaceCurlSphereC F hF) ∈
          SphericalHarmonic.divFreeL2Subspace}
      zero_mem' := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl, by
        convert Submodule.zero_mem SphericalHarmonic.divFreeL2Subspace
        rw [← map_zero (ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ)]
        congr 1; ext x i; simp [surfaceCurlSphereC]⟩
      add_mem' := by
        rintro f₁ f₂ ⟨F₁, hF₁, hf₁, hm₁⟩ ⟨F₂, hF₂, hf₂, hm₂⟩
        refine ⟨fun z ↦ F₁ z + F₂ z, hF₁.add hF₂, fun x ↦ by simp [hf₁ x, hf₂ x], ?_⟩
        have heq : surfaceCurlSphereC (fun z ↦ F₁ z + F₂ z) (hF₁.add hF₂) =
            surfaceCurlSphereC F₁ hF₁ + surfaceCurlSphereC F₂ hF₂ := by
          ext x i
          change TangentialCalculus.surfaceCurl (fun z ↦ F₁ z + F₂ z) x.1.ofLp i =
            TangentialCalculus.surfaceCurl F₁ x.1.ofLp i +
              TangentialCalculus.surfaceCurl F₂ x.1.ofLp i
          rw [TangentialCalculus.surfaceCurl_add
            ((hF₁.differentiable (by norm_num)) x.1.ofLp)
            ((hF₂.differentiable (by norm_num)) x.1.ofLp)]; rfl
        rw [heq, map_add]; exact Submodule.add_mem _ hm₁ hm₂
      smul_mem' := by
        rintro c f ⟨F, hF, hf, hm⟩
        refine ⟨fun z ↦ c * F z, contDiff_const.mul hF, fun x ↦ by simp [hf x], ?_⟩
        have heq : surfaceCurlSphereC (fun z ↦ c * F z) (contDiff_const.mul hF) =
            c • surfaceCurlSphereC F hF := by
          ext x i
          change TangentialCalculus.surfaceCurl (fun z ↦ c * F z) x.1.ofLp i =
            c * TangentialCalculus.surfaceCurl F x.1.ofLp i
          rw [TangentialCalculus.surfaceCurl_const_smul]; rfl
        rw [heq, map_smul]; exact Submodule.smul_mem _ c hm }
  have hle : (⨆ (d : ℕ) (_ : d ≤ P.totalDegree),
      MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d) ≤ M := by
    refine iSup₂_le fun μ _ ↦ ?_
    rw [← SphericalHarmonic.span_unitCartesianRealHarmonicSphere_eq μ, Submodule.span_le]
    rintro _ ⟨⟨ν, hν⟩, rfl⟩
    refine ⟨SphericalHarmonic.unitCartesianRealHarmonic μ ν,
      (SphericalHarmonic.contDiff_unitCartesianRealHarmonic μ ν).of_le (by norm_num),
      fun x ↦ (SphericalHarmonic.unitCartesianRealHarmonicSphere_apply μ ν x).symm, ?_⟩
    by_cases hμ0 : μ = 0
    · subst hμ0
      convert Submodule.zero_mem SphericalHarmonic.divFreeL2Subspace
      rw [← map_zero (ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ)]
      congr 1; ext x i
      have h0_curl : TangentialCalculus.surfaceCurl
          (SphericalHarmonic.unitCartesianRealHarmonic 0 ν) x.1.ofLp = 0 := by
        have heq : SphericalHarmonic.unitCartesianRealHarmonic 0 ν =
            fun z ↦ (if ν = 0 then 1 else Real.sqrt 2) *
              SphericalHarmonic.cartesianRealHarmonic 0 ν z :=
          funext (SphericalHarmonic.unitCartesianRealHarmonic_def 0 ν)
        rw [heq, TangentialCalculus.surfaceCurl_const_smul, ← SphericalHarmonic.divFreeVSH_def,
          SphericalHarmonic.divFreeVSH_zero_left, smul_zero]
      change TangentialCalculus.surfaceCurl
          (SphericalHarmonic.unitCartesianRealHarmonic 0 ν) x.1.ofLp i = 0
      rw [h0_curl]; rfl
    · have hpos : 0 < Real.sqrt ((μ : ℝ) * ((μ : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
      have hsp : surfaceCurlSphereC (SphericalHarmonic.unitCartesianRealHarmonic μ ν)
          ((SphericalHarmonic.contDiff_unitCartesianRealHarmonic μ ν).of_le (by norm_num)) =
          Real.sqrt ((μ : ℝ) * ((μ : ℝ) + 1)) • SphericalHarmonic.unitDivFreeVSHSphere μ ν := by
        ext x i
        rw [surfaceCurlSphereC_apply, ContinuousMap.smul_apply,
          SphericalHarmonic.unitDivFreeVSHSphere_apply, WithLp.ofLp_smul, Pi.smul_apply,
          show (WithLp.toLp 2 (TangentialCalculus.surfaceCurl
            (SphericalHarmonic.unitCartesianRealHarmonic μ ν) x.1.ofLp) : E3).ofLp =
            TangentialCalculus.surfaceCurl
              (SphericalHarmonic.unitCartesianRealHarmonic μ ν) x.1.ofLp from rfl,
          show (WithLp.toLp 2 (SphericalHarmonic.unitDivFreeVSH μ ν x.1.ofLp) : E3).ofLp =
            SphericalHarmonic.unitDivFreeVSH μ ν x.1.ofLp from rfl,
          smul_eq_mul, SphericalHarmonic.unitDivFreeVSH_def, ite_eq_right hμ0, Pi.smul_apply,
          smul_eq_mul, ← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]
      have hν_abs : |ν| ≤ (μ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hν)
      rw [hsp, map_smul,
        ← SphericalHarmonic.unitDivFreeVSHLp_def ⟨(μ, ν), Nat.pos_of_ne_zero hμ0, hν_abs⟩]
      exact Submodule.smul_mem _ _ (SphericalHarmonic.unitDivFreeVSHLp_mem_divFreeL2Subspace _)
  rcases hle (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule (le_refl P.totalDegree))
    with ⟨F, hF, hFeq, hFmem⟩
  have h0 := (TangentialCalculus.surfaceCurl_eq_zero_on_sphere_iff_eq_const
    (fun x : S2 ↦ ((contDiff_top_aeval_mvPoly P).differentiable (by norm_num) x.1.ofLp).sub
      ((hF.differentiable (by norm_num)) x.1.ofLp))).mpr
    ⟨0, fun x ↦ by
      dsimp only [Pi.sub_apply]
      rw [sub_eq_zero, hFeq x, MvPolynomial.sphereEval_apply,
        ← congrFun (MvPolynomial.aeval_eq_eval x.1.ofLp) P]⟩
  have hsp_eq : surfaceCurlMvPolySphere P = surfaceCurlSphereC F hF := by
    ext x i
    have hx0 := h0 x
    rw [show (fun y ↦ MvPolynomial.aeval y P) - F = fun y ↦ MvPolynomial.aeval y P - F y from rfl,
      TangentialCalculus.surfaceCurl_sub
        ((contDiff_top_aeval_mvPoly P).differentiable (by norm_num) x.1.ofLp)
        ((hF.differentiable (by norm_num)) x.1.ofLp), sub_eq_zero] at hx0
    rw [surfaceCurlMvPolySphere, surfaceCurlSphereC_apply, surfaceCurlSphereC_apply, hx0]
  rwa [hsp_eq]

/-- Bundled continuous vector field on $\mathbb{S}^2$ for the column $\mathbf{x} \mapsto
\Phi_{\mathrm{div}}(\mathbf{x}, \mathbf{y})\mathbf{v}$. -/
def divFreeRbfKernelSphere {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s) (y : S2) (v : Fin 3 → ℝ) :
    C(S2, E3) where
  toFun x := WithLp.toLp 2 (divFreeRbfKernel ψ x.1.ofLp y.1.ofLp *ᵥ v)
  continuous_toFun := by
    obtain ⟨δ, _, hψ_open⟩ := exists_open_interval_contDiffAt3 hψ_c3
    have heq : (fun x : S2 ↦ divFreeRbfKernel ψ x.1.ofLp y.1.ofLp *ᵥ v) =
        fun x : S2 ↦
          let s₀ := dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp)
          ((2 * deriv ψ s₀) • (TauCeti.crossProductMatrix ℝ x.1.ofLp *
            TauCeti.crossProductMatrix ℝ y.1.ofLp) -
            (4 * deriv (deriv ψ) s₀) •
              Matrix.vecMulVec (crossProduct x.1.ofLp y.1.ofLp)
                (crossProduct x.1.ofLp y.1.ofLp)) *ᵥ v := by
      funext x; dsimp only
      rw [divFreeRbfKernel_eq_of_contDiffAt
        ((hψ_c3 _ (dotProduct_sub_sphere_mem_Icc x y)).of_le (by norm_num))]
    refine continuous_toLp_e3.comp ?_
    rw [heq]; refine continuous_pi fun i ↦ ?_
    have hsq_cont :
        Continuous (fun x : S2 ↦ dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp)) := by
      simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three]; fun_prop
    have hmaps : Set.MapsTo (fun x : S2 ↦ dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))
        Set.univ (Set.Ioo (-δ) (30 + δ)) := fun x _ ↦
      ⟨by linarith [(dotProduct_sub_sphere_mem_Icc x y).1],
       by linarith [(dotProduct_sub_sphere_mem_Icc x y).2]⟩
    have hd1_on : ContinuousOn (deriv ψ) (Set.Ioo (-δ) (30 + δ)) := fun s hs ↦
      (contDiffAt_deriv_of_contDiffAt_succ (n := 2) (hψ_open s hs)).continuousAt.continuousWithinAt
    have hd2_on : ContinuousOn (deriv (deriv ψ)) (Set.Ioo (-δ) (30 + δ)) := fun s hs ↦
      (contDiffAt_deriv_of_contDiffAt_succ (n := 1) (contDiffAt_deriv_of_contDiffAt_succ (n := 2)
        (hψ_open s hs))).continuousAt.continuousWithinAt
    have hd1 : Continuous (fun x : S2 ↦
        deriv ψ (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))) :=
      continuousOn_univ.mp (hd1_on.comp hsq_cont.continuousOn hmaps)
    have hd2 : Continuous (fun x : S2 ↦
        deriv (deriv ψ) (dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp))) :=
      continuousOn_univ.mp (hd2_on.comp hsq_cont.continuousOn hmaps)
    have hc (k : Fin 3) : Continuous (fun x : S2 ↦ x.1.ofLp k) :=
      (continuous_apply k).comp continuous_sphere_ofLp
    have hQ (a b : Fin 3) :
        Continuous (fun x : S2 ↦ TauCeti.crossProductMatrix ℝ x.1.ofLp a b) := by
      fin_cases a <;> fin_cases b <;> simp only [TauCeti.crossProductMatrix_apply, Matrix.of_apply]
      · exact continuous_const
      · exact (hc 2).neg
      · exact hc 1
      · exact hc 2
      · exact continuous_const
      · exact (hc 0).neg
      · exact (hc 1).neg
      · exact hc 0
      · exact continuous_const
    have hmat (a b : Fin 3) : Continuous (fun x : S2 ↦
        (TauCeti.crossProductMatrix ℝ x.1.ofLp * TauCeti.crossProductMatrix ℝ y.1.ofLp) a b) := by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum' Finset.univ _ fun k _ ↦ (hQ a k).mul continuous_const
    have hcross (k : Fin 3) : Continuous (fun x : S2 ↦ crossProduct x.1.ofLp y.1.ofLp k) := by
      fin_cases k <;> simp only [cross_apply]
      · exact ((hc 1).mul continuous_const).sub ((hc 2).mul continuous_const)
      · exact ((hc 2).mul continuous_const).sub ((hc 0).mul continuous_const)
      · exact ((hc 0).mul continuous_const).sub ((hc 1).mul continuous_const)
    simp only [mulVec, dotProduct]
    refine continuous_finsetSum' Finset.univ _ fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact ((((continuous_const.mul hd1).mul (hmat i j)).sub
      ((continuous_const.mul hd2).mul ((hcross i).mul (hcross j))))).mul continuous_const

/-- Pointwise evaluation of `divFreeRbfKernelSphere` at a sphere point `WithLp.toLp 2 x ∈ S2`. -/
theorem divFreeRbfKernelSphere_apply {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s) (y : S2) (v x : Fin 3 → ℝ)
    (hx : WithLp.toLp 2 x ∈ S2) :
    divFreeRbfKernelSphere hψ_c3 y v ⟨WithLp.toLp 2 x, hx⟩ =
      WithLp.toLp 2 (divFreeRbfKernel ψ x y.1.ofLp *ᵥ v) := by rfl

@[simp, grind =] theorem divFreeRbfKernelSphere_apply' {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s) (y : S2) (v : Fin 3 → ℝ) (x : S2) :
    divFreeRbfKernelSphere hψ_c3 y v x =
      WithLp.toLp 2 (divFreeRbfKernel ψ x.1.ofLp y.1.ofLp *ᵥ v) := by rfl

private lemma polynomial_hasDerivAt_eval (p : Polynomial ℝ) (u : ℝ) :
    HasDerivAt (fun s ↦ p.eval s) (p.derivative.eval u) u := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.eval_add, Polynomial.derivative_add]; exact ih₁.add ih₂
  | monomial m a =>
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    by_cases hm0 : m = 0
    · subst hm0; simpa using hasDerivAt_const u a
    · exact (((hasDerivAt_id u).fun_pow m).const_mul a).congr_deriv (by simp; ring)

private lemma aeval_polynomial_mv (ly : MvPolynomial (Fin 3) ℝ) (p : Polynomial ℝ)
    (x : Fin 3 → ℝ) :
    MvPolynomial.aeval x (Polynomial.aeval ly p) = p.eval (MvPolynomial.aeval x ly) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial m a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private lemma pderiv_aeval_polynomial (k : Fin 3) (ly : MvPolynomial (Fin 3) ℝ)
    (p : Polynomial ℝ) :
    MvPolynomial.pderiv k (Polynomial.aeval ly p) =
      Polynomial.aeval ly p.derivative * MvPolynomial.pderiv k ly := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, add_mul]
  | monomial m a =>
    simp [Polynomial.aeval_monomial, Polynomial.derivative_monomial, mul_assoc, mul_left_comm,
      mul_comm]

private lemma exists_poly_deriv_approx (hfun g : ℝ → ℝ)
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hh_deriv : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt hfun (g t) t)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ q : Polynomial ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |q.derivative.eval t - g t| ≤ δ₀ ∧ |q.eval t - hfun t| ≤ δ₀ := by
  let fI : C(unitInterval, ℝ) :=
    ⟨fun u ↦ g (2 * (u : ℝ) - 1), hg_cont.comp_continuous
      ((continuous_const.mul continuous_subtype_val).sub continuous_const) fun u ↦
      ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩
  rcases Metric.tendsto_atTop.mp (bernsteinApproximation_uniform fI) δ₀ hδ₀ with ⟨N, hN⟩
  let r : Polynomial ℝ := ∑ k : Fin (N + 1),
    Polynomial.C (fI (bernstein.z k) * (N.choose k.1 : ℝ)) *
      (((Polynomial.X + 1) * Polynomial.C (1 / 2)) ^ k.1 *
        ((1 - (Polynomial.X + 1) * Polynomial.C (1 / 2)) ^ (N - k.1)))
  have hr_eval (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : |r.eval t - g t| ≤ δ₀ := by
    let u : unitInterval := ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hr_sum : r.eval t = ∑ k : Fin (N + 1),
        (fI (bernstein.z k) * (N.choose k.1 : ℝ)) *
          (((t + 1) * (1 / 2)) ^ k.1 * (1 - (t + 1) * (1 / 2)) ^ (N - k.1)) := by
      dsimp only [r]; rw [eval_finsetSum']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have hb_sum : bernsteinApproximation N fI u =
        ∑ k : Fin (N + 1), fI (bernstein.z k) * bernstein N k u := by
      rw [bernsteinApproximation.apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
    have hev : r.eval t = bernsteinApproximation N fI u := by
      rw [hr_sum, hb_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [bernstein_apply]
      have hu1 : (t + 1) * (1 / 2 : ℝ) = (u : ℝ) := by dsimp [u]; ring
      rw [hu1]; ring
    rw [hev, ← show 2 * (u : ℝ) - 1 = t by dsimp [u]; ring]
    have hd := ContinuousMap.norm_coe_le_norm (bernsteinApproximation N fI - fI) u
    have hdist : dist (bernsteinApproximation N fI) fI < δ₀ := hN N le_rfl
    rw [dist_eq_norm] at hdist
    have hd' : |bernsteinApproximation N fI u - g (2 * (u : ℝ) - 1)| ≤
        ‖bernsteinApproximation N fI - fI‖ := by
      simpa [Real.norm_eq_abs, fI] using hd
    exact hd'.trans hdist.le
  let q : Polynomial ℝ := Polynomial.C (hfun 0) +
    ∑ m ∈ r.support, Polynomial.C (r.coeff m / ((m : ℝ) + 1)) * Polynomial.X ^ (m + 1)
  have hq_deriv : q.derivative = r := by
    simp only [q, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow]
    conv_rhs => rw [r.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; rw [div_mul_cancel₀ _ hm]
  refine ⟨q, fun t ht ↦ ⟨by rw [hq_deriv]; exact hr_eval t ht, ?_⟩⟩
  have huIcc {u : ℝ} (hu : u ∈ Set.uIcc (0 : ℝ) t) : u ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.1], by linarith⟩
  have hcont_sub : ContinuousOn (fun u ↦ q.derivative.eval u - g u) (Set.Icc (-1 : ℝ) 1) :=
    q.derivative.continuous.continuousOn.sub hg_cont
  have hftc : ∫ u in (0 : ℝ)..t, (q.derivative.eval u - g u) =
      (q.eval t - hfun t) - (q.eval 0 - hfun 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ (polynomial_hasDerivAt_eval q u).sub (hh_deriv u (huIcc hu)))
      (hcont_sub.mono fun u hu ↦ huIcc hu).intervalIntegrable
  have h0 : q.eval 0 - hfun 0 = 0 := by simp [q, eval_finsetSum']
  rw [h0, sub_zero, hq_deriv] at hftc
  have habs : ‖∫ u in (0 : ℝ)..t, (r.eval u - g u)‖ ≤ δ₀ * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
      rw [Real.norm_eq_abs]; exact hr_eval u (huIcc (Set.uIoc_subset_uIcc hu))
  rw [hftc, Real.norm_eq_abs] at habs
  have ht_abs : |t - 0| ≤ 1 := by rw [sub_zero]; exact abs_le.mpr ht
  calc |q.eval t - hfun t| ≤ δ₀ * |t - 0| := habs
    _ ≤ δ₀ * 1 := by gcongr
    _ = δ₀ := mul_one _

/-- Membership of every column of `divFreeRbfKernel` in `SphericalHarmonic.divFreeL2Subspace`,
proved via Bernstein polynomial uniform approximation on $[-1, 1]$. -/
theorem divFreeRbfKernelSphere_mem_divFreeL2Subspace {ψ : ℝ → ℝ}
    (hψ_c3 : ∀ s ∈ Set.Icc (0 : ℝ) 30, ContDiffAt ℝ 3 ψ s) (y : S2) (v : Fin 3 → ℝ) :
    ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ (divFreeRbfKernelSphere hψ_c3 y v) ∈
      SphericalHarmonic.divFreeL2Subspace := by
  obtain ⟨δ, hδ, hψ_open⟩ := exists_open_interval_contDiffAt3 hψ_c3
  let d : Fin 3 → ℝ := TauCeti.crossProductMatrix ℝ y.1.ofLp *ᵥ v
  let g : ℝ → ℝ := fun t ↦ -4 * deriv (deriv ψ) (2 - 2 * t)
  let hfun : ℝ → ℝ := fun t ↦ 2 * deriv ψ (2 - 2 * t)
  have hd2_on : ContinuousOn (deriv (deriv ψ)) (Set.Ioo (-δ) (30 + δ)) :=
    fun s hs ↦ (contDiffAt_deriv_of_contDiffAt_succ (n := 1)
      (contDiffAt_deriv_of_contDiffAt_succ (n := 2) (hψ_open s hs))).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul (hd2_on.comp
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hh_deriv (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : HasDerivAt hfun (g t) t := by
    have hmem : 2 - 2 * t ∈ Set.Ioo (-δ) (30 + δ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd1 := (contDiffAt_deriv_of_contDiffAt_succ (n := 2)
      (hψ_open _ hmem)).differentiableAt (by norm_num)
    have hs_d : HasDerivAt (fun s : ℝ ↦ 2 - 2 * s) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 2
    have hcomp := (hd1.hasDerivAt.comp t hs_d).const_mul 2
    change HasDerivAt (fun s : ℝ ↦ 2 * deriv ψ (2 - 2 * s)) (g t) t
    rw [show g t = 2 * (deriv (deriv ψ) (2 - 2 * t) * -2) by dsimp only [g]; ring]
    exact hcomp
  have happrox (n : ℕ) : ∃ P : MvPolynomial (Fin 3) ℝ,
      ‖surfaceCurlMvPolySphere P - divFreeRbfKernelSphere hψ_c3 y v‖ ≤
        (2 * ‖WithLp.toLp 2 d‖) * (1 / ((n : ℝ) + 1)) := by
    obtain ⟨q, hq⟩ := exists_poly_deriv_approx hfun g hg_cont hh_deriv
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    let ly : MvPolynomial (Fin 3) ℝ := ∑ k : Fin 3, MvPolynomial.C (y.1.ofLp k) * MvPolynomial.X k
    let ld : MvPolynomial (Fin 3) ℝ := ∑ k : Fin 3, MvPolynomial.C (d k) * MvPolynomial.X k
    refine ⟨Polynomial.aeval ly q * ld, ?_⟩
    rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    let t := dotProduct x.1.ofLp y.1.ofLp
    have ht_icc : t ∈ Set.Icc (-1 : ℝ) 1 := by
      have h := abs_real_inner_le_norm x.1 y.1
      rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h
      have hdot : ⟪x.1, y.1⟫_ℝ = t := by simp [t, PiLp.inner_apply, dotProduct, mul_comm]
      rw [hdot] at h; exact abs_le.mp h
    have hr_eval := (hq t ht_icc).1
    have hq_eval := (hq t ht_icc).2
    have hs_eq : dotProduct (x.1.ofLp - y.1.ofLp) (x.1.ofLp - y.1.ofLp) = 2 - 2 * t := by
      have hx1 := TangentialCalculus.dotProduct_ofLp_mem_sphere_self x
      have hy1 := TangentialCalculus.dotProduct_ofLp_mem_sphere_self y
      simp only [t, dotProduct, Pi.sub_apply, Fin.sum_univ_three] at hx1 hy1 ⊢; linarith
    have hmul_vecMulVec (a b c : Fin 3 → ℝ) :
        Matrix.vecMulVec a b *ᵥ c = dotProduct b c • a := by
      ext i
      simp [mulVec, dotProduct, Matrix.vecMulVec_apply, mul_comm, mul_left_comm, Finset.mul_sum]
    have hker_eq : divFreeRbfKernel ψ x.1.ofLp y.1.ofLp *ᵥ v =
        (g t * dotProduct x.1.ofLp d) • crossProduct x.1.ofLp y.1.ofLp +
          hfun t • crossProduct x.1.ofLp d := by
      rw [divFreeRbfKernel_eq_of_contDiffAt
        ((hψ_c3 _ (dotProduct_sub_sphere_mem_Icc x y)).of_le (by norm_num))]; dsimp only
      rw [hs_eq, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec,
        TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
        hmul_vecMulVec]
      have hd_eq : d = crossProduct y.1.ofLp v := TauCeti.crossProductMatrix_mulVec _ _
      have hdet : dotProduct (crossProduct x.1.ofLp y.1.ofLp) v = dotProduct x.1.ofLp d := by
        simp [d, TauCeti.crossProductMatrix_mulVec, cross_apply, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        ring
      rw [hdet, ← hd_eq]; dsimp only [hfun, g]; ext i
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hpoly_curl :
        TangentialCalculus.surfaceCurl (fun z ↦ MvPolynomial.aeval z (Polynomial.aeval ly q * ld))
          x.1.ofLp =
        (q.derivative.eval t * dotProduct x.1.ofLp d) • crossProduct x.1.ofLp y.1.ofLp +
          q.eval t • crossProduct x.1.ofLp d := by
      have hgrad : TangentialCalculus.ambientGrad
          (fun z ↦ MvPolynomial.aeval z (Polynomial.aeval ly q * ld)) x.1.ofLp =
          (q.derivative.eval t * dotProduct x.1.ofLp d) • y.1.ofLp + q.eval t • d := by
        ext k
        rw [ambientGrad_aeval_mvPoly, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
          pderiv_aeval_polynomial, map_mul, aeval_polynomial_mv, aeval_polynomial_mv,
          show MvPolynomial.aeval x.1.ofLp ly = t by simp [ly, t, dotProduct, mul_comm],
          show MvPolynomial.aeval x.1.ofLp ld = dotProduct x.1.ofLp d by
            simp [ld, dotProduct, mul_comm],
          show MvPolynomial.aeval x.1.ofLp (MvPolynomial.pderiv k ly) = y.1.ofLp k by
            simp [ly, map_sum, MvPolynomial.pderiv_X, Pi.single_apply, Finset.sum_ite_eq'],
          show MvPolynomial.aeval x.1.ofLp (MvPolynomial.pderiv k ld) = d k by
            simp [ld, map_sum, MvPolynomial.pderiv_X, Pi.single_apply, Finset.sum_ite_eq']]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [TangentialCalculus.surfaceCurl_eq_cross, hgrad, map_add, map_smul, map_smul]
    have hdiff_vec :
        (surfaceCurlMvPolySphere (Polynomial.aeval ly q * ld) -
          divFreeRbfKernelSphere hψ_c3 y v) x =
        WithLp.toLp 2
          (((q.derivative.eval t - g t) * dotProduct x.1.ofLp d) • crossProduct x.1.ofLp y.1.ofLp +
            (q.eval t - hfun t) • crossProduct x.1.ofLp d) := by
      simp only [ContinuousMap.sub_apply, surfaceCurlMvPolySphere, surfaceCurlSphereC_apply,
        divFreeRbfKernelSphere_apply', hpoly_curl, hker_eq]
      ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff_vec]
    have hcross_le (u w : Fin 3 → ℝ) (hu1 : ‖(WithLp.toLp 2 u : E3)‖ = 1) :
        ‖(WithLp.toLp 2 (crossProduct u w) : E3)‖ ≤ ‖(WithLp.toLp 2 w : E3)‖ := by
      have hsq : ‖(WithLp.toLp 2 (crossProduct u w) : E3)‖ ^ 2 ≤
          ‖(WithLp.toLp 2 w : E3)‖ ^ 2 := by
        have hu_dot : dotProduct u u = 1 := by
          have := dotProduct_eq_norm_sq_e3 u; rw [hu1, one_pow] at this; exact this
        rw [← dotProduct_eq_norm_sq_e3, ← dotProduct_eq_norm_sq_e3]
        simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          at hu_dot ⊢
        nlinarith [sq_nonneg (u 0 * w 0 + u 1 * w 1 + u 2 * w 2)]
      nlinarith [norm_nonneg (WithLp.toLp 2 (crossProduct u w) : E3),
        norm_nonneg (WithLp.toLp 2 w : E3)]
    have hxd_le : |dotProduct x.1.ofLp d| ≤ ‖(WithLp.toLp 2 d : E3)‖ := by
      have h := abs_real_inner_le_norm x.1 (WithLp.toLp 2 d)
      rw [norm_eq_of_mem_sphere x, one_mul] at h
      simpa [PiLp.inner_apply, dotProduct, mul_comm] using h
    calc ‖WithLp.toLp 2
          (((q.derivative.eval t - g t) * dotProduct x.1.ofLp d) • crossProduct x.1.ofLp y.1.ofLp +
            (q.eval t - hfun t) • crossProduct x.1.ofLp d)‖
        ≤ ‖WithLp.toLp 2 (((q.derivative.eval t - g t) * dotProduct x.1.ofLp d) •
            crossProduct x.1.ofLp y.1.ofLp)‖ +
          ‖WithLp.toLp 2 ((q.eval t - hfun t) • crossProduct x.1.ofLp d)‖ := norm_add_le _ _
      _ = |q.derivative.eval t - g t| * |dotProduct x.1.ofLp d| *
            ‖(WithLp.toLp 2 (crossProduct x.1.ofLp y.1.ofLp) : E3)‖ +
          |q.eval t - hfun t| * ‖(WithLp.toLp 2 (crossProduct x.1.ofLp d) : E3)‖ := by
        simp [norm_smul, Real.norm_eq_abs]
      _ ≤ (1 / ((n : ℝ) + 1)) * ‖(WithLp.toLp 2 d : E3)‖ * 1 +
            (1 / ((n : ℝ) + 1)) * ‖(WithLp.toLp 2 d : E3)‖ := by
        gcongr
        · exact (hcross_le x.1.ofLp y.1.ofLp (norm_eq_of_mem_sphere x)).trans
            (le_of_eq (norm_eq_of_mem_sphere y))
        · exact hcross_le x.1.ofLp d (norm_eq_of_mem_sphere x)
      _ = (2 * ‖WithLp.toLp 2 d‖) * (1 / ((n : ℝ) + 1)) := by ring
  choose P hP using happrox
  have htend_c : Filter.Tendsto (fun n : ℕ ↦ surfaceCurlMvPolySphere (P n)) Filter.atTop
      (𝓝 (divFreeRbfKernelSphere hψ_c3 y v)) := by
    rw [Metric.tendsto_atTop]; intro ε₀ hε₀
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ‖WithLp.toLp 2 d‖) / ε₀)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ‖surfaceCurlMvPolySphere (P n) - divFreeRbfKernelSphere hψ_c3 y v‖
        ≤ (2 * ‖WithLp.toLp 2 d‖) * (1 / ((n : ℝ) + 1)) := hP n
      _ < ε₀ := by
        rw [mul_one_div, div_lt_iff₀ hpos]
        have hn' : (2 * ‖WithLp.toLp 2 d‖) / ε₀ < (n : ℝ) + 1 :=
          hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
        have := (div_lt_iff₀ hε₀).mp hn'; linarith
  have htend_lp := ((ContinuousMap.toLp 2 (volume : Measure E3).toSphere ℝ).continuous.tendsto
    (divFreeRbfKernelSphere hψ_c3 y v)).comp htend_c
  have hcl : IsClosed
      (SphericalHarmonic.divFreeL2Subspace : Set (Lp E3 2 (volume : Measure E3).toSphere)) := by
    rw [SphericalHarmonic.divFreeL2Subspace_def]; exact Submodule.isClosed_topologicalClosure _
  exact hcl.mem_of_tendsto htend_lp
    (Filter.Eventually.of_forall fun n ↦ surfaceCurlMvPolySphere_mem_divFreeL2Subspace (P n))

end RadialBasis

end

end Papers.arxiv_2001_04557
