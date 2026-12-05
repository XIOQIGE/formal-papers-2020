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

public import Papers.arxiv_2001_06936.TypeSetConvexity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Necessary Conditions for the Type Set $E_{\nu_\gamma}$ on $\mathbb{H}^n$

This module formalizes the sheared-box volume formulas, indicator testing bounds, and the four
necessary conditions Eqs. (4)–(5) for membership in $E_{\nu_\gamma}$ from Section 1 and Section 3
of Pablo Rocha, *"$L^p$-improving properties of certain singular measures on the Heisenberg
group"* (`arXiv:2001.06936v2`).

## Main declarations

- `Papers.arxiv_2001_06936.unitBallVol`, `Papers.arxiv_2001_06936.unitBallVol_pos`,
  `Papers.arxiv_2001_06936.shearedBox`,
  `Papers.arxiv_2001_06936.measurableSet_shearedBox`,
  `Papers.arxiv_2001_06936.volume_shearedBox`,
  `Papers.arxiv_2001_06936.typeSet_indicator_bound`,
  `Papers.arxiv_2001_06936.le_of_eventually_nat_rpow`,
  `Papers.arxiv_2001_06936.le_of_small_pos_rpow`.
- `Papers.arxiv_2001_06936.typeSet_nuGamma_snd_le_fst`,
  `Papers.arxiv_2001_06936.typeSet_nuGamma_steep_lower`,
  `Papers.arxiv_2001_06936.typeSet_nuGamma_gentle_lower`,
  `Papers.arxiv_2001_06936.typeSet_nuGamma_fractional_lower`.

## Source correspondence

- `main.tex` (`arXiv:2001.06936v2`):
  - Section 1 (`\label{restriccion 1}`, `\label{restriccion 2}`, `L131–L145`):
    necessary conditions Eqs. (4)–(5) on $(1/p, 1/q) \in E_{\nu_\gamma}$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2001_06936

/-! ### Necessary Conditions Eqs. (4) and (5) -/

section NecessaryConditions

variable {n : ℕ}

private def matrixEntrySum (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) : ℝ :=
  ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), |A i j|

private lemma matrixEntrySum_nonneg (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :
    0 ≤ matrixEntrySum A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_dotProduct_mulVec_le (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    |x.ofLp ⬝ᵥ (A *ᵥ y.ofLp)| ≤ matrixEntrySum A * ‖x‖ * ‖y‖ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, matrixEntrySum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have hx : |x.ofLp i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  have hy : |y.ofLp j| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y j
  calc |x.ofLp i| * (|A i j| * |y.ofLp j|)
      = |A i j| * |x.ofLp i| * |y.ofLp j| := by ring
    _ ≤ |A i j| * ‖x‖ * ‖y‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) hy (abs_nonneg _) (by positivity)

private lemma abs_quadForm_le (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (y : EuclideanSpace ℝ (Fin (2 * n))) :
    |quadForm A y| ≤ matrixEntrySum A * ‖y‖ ^ 2 := by
  simpa [quadForm_def, sq, mul_assoc] using abs_dotProduct_mulVec_le A y y

private lemma abs_quadForm_sub_le (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    |quadForm A x - quadForm A y| ≤ matrixEntrySum A * ‖x - y‖ * (‖x‖ + ‖y‖) := by
  have hid : quadForm A x - quadForm A y =
      (x - y).ofLp ⬝ᵥ (A *ᵥ x.ofLp) + y.ofLp ⬝ᵥ (A *ᵥ (x - y).ofLp) := by
    simp only [quadForm_def, WithLp.ofLp_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
    ring
  rw [hid]
  calc |(x - y).ofLp ⬝ᵥ (A *ᵥ x.ofLp) + y.ofLp ⬝ᵥ (A *ᵥ (x - y).ofLp)|
      ≤ |(x - y).ofLp ⬝ᵥ (A *ᵥ x.ofLp)| + |y.ofLp ⬝ᵥ (A *ᵥ (x - y).ofLp)| := abs_add_le _ _
    _ ≤ matrixEntrySum A * ‖x - y‖ * ‖x‖ + matrixEntrySum A * ‖y‖ * ‖x - y‖ :=
        add_le_add (abs_dotProduct_mulVec_le A (x - y) x) (abs_dotProduct_mulVec_le A y (x - y))
    _ = matrixEntrySum A * ‖x - y‖ * (‖x‖ + ‖y‖) := by ring

/-- Lebesgue volume of the closed unit Euclidean ball in $\mathbb{R}^{2n}$. -/
noncomputable def unitBallVol (n : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1)).toReal

/-- Definitional unfolding of `unitBallVol`. -/
theorem unitBallVol_def (n : ℕ) :
    unitBallVol n =
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1)).toReal := by rfl

/-- Positivity of the Euclidean unit ball volume `unitBallVol n` for all $n \in \mathbb{N}$. -/
theorem unitBallVol_pos (n : ℕ) : 0 < unitBallVol n :=
  ENNReal.toReal_pos
    ((measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (2 * n))) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).measure_lt_top.ne

/-- Sheared cylindrical box $\{(x, t) \in \mathbb{H}^n : \|x\| \le r_x,\; |t - \varphi(x)| \le
r_t\}$. -/
def shearedBox (φ : EuclideanSpace ℝ (Fin (2 * n)) → ℝ) (rx rt : ℝ) :
    Set (HeisenbergGroup n) :=
  {p | ‖p.x‖ ≤ rx ∧ |p.t - φ p.x| ≤ rt}

/-- Definitional unfolding of `shearedBox`. -/
theorem shearedBox_def (φ : EuclideanSpace ℝ (Fin (2 * n)) → ℝ) (rx rt : ℝ) :
    shearedBox φ rx rt = {p | ‖p.x‖ ≤ rx ∧ |p.t - φ p.x| ≤ rt} := by rfl

@[simp]
theorem mem_shearedBox_iff {φ : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} {rx rt : ℝ}
    {p : HeisenbergGroup n} :
    p ∈ shearedBox φ rx rt ↔ ‖p.x‖ ≤ rx ∧ |p.t - φ p.x| ≤ rt := by rfl

/-- Measurability of `shearedBox φ rx rt` when $\varphi$ is continuous. -/
theorem measurableSet_shearedBox {φ : EuclideanSpace ℝ (Fin (2 * n)) → ℝ}
    (hφ : Continuous φ) (rx rt : ℝ) : MeasurableSet (shearedBox φ rx rt) :=
  (isClosed_le HeisenbergGroup.continuous_x.norm continuous_const).inter
    (isClosed_le (HeisenbergGroup.continuous_t.sub (hφ.comp HeisenbergGroup.continuous_x)).abs
      continuous_const) |>.measurableSet

/-- Exact Haar volume of `shearedBox φ rx rt` for continuous $\varphi$, $r_x \ge 0$, and $r_t \in
\mathbb{R}$. -/
theorem volume_shearedBox {φ : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hφ : Continuous φ)
    {rx rt : ℝ} (hrx : 0 ≤ rx) :
    volume (shearedBox φ rx rt) =
      ENNReal.ofReal (2 * unitBallVol n * rx ^ (2 * n) * rt) := by
  let shear : EuclideanSpace ℝ (Fin (2 * n)) × ℝ ≃ₜ EuclideanSpace ℝ (Fin (2 * n)) × ℝ :=
    { toFun := fun q ↦ (q.1, q.2 + φ q.1)
      invFun := fun q ↦ (q.1, q.2 - φ q.1)
      left_inv := fun q ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp
      continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hφ.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hφ.comp continuous_fst)) }
  have hshear_mp : MeasurePreserving shear volume volume :=
    MeasurePreserving.skew_product (MeasurePreserving.id volume)
      (continuous_snd.add (hφ.comp continuous_fst)).measurable
      (Eventually.of_forall fun x ↦ (measurePreserving_add_right volume (φ x)).map_eq)
  let emb : EuclideanSpace ℝ (Fin (2 * n)) × ℝ ≃ᵐ HeisenbergGroup n :=
    shear.toMeasurableEquiv.trans HeisenbergGroup.measurableEquivProd.symm
  have hemb_mp : MeasurePreserving emb volume volume :=
    HeisenbergGroup.measurableEquivProd_measurePreserving.symm.comp hshear_mp
  have hpre : emb ⁻¹' shearedBox φ rx rt =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) rx ×ˢ Set.Icc (-rt) rt := by
    ext ⟨u, s⟩
    simp [emb, shear, mem_shearedBox_iff, Metric.mem_closedBall, dist_zero_right,
      add_sub_cancel_right, abs_le]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n := by
    simp [finrank_euclideanSpace]
  have hvol1 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).measure_lt_top.ne
  have hvol_nonneg : 0 ≤ unitBallVol n := (unitBallVol_pos n).le
  rw [← hemb_mp.measure_preimage (measurableSet_shearedBox hφ rx rt).nullMeasurableSet, hpre,
    Measure.volume_eq_prod, Measure.prod_prod,
    Measure.addHaar_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))) 0 hrx,
    hfin, Real.volume_Icc, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_toReal hvol1,
    ← unitBallVol_def]
  rw [← ENNReal.ofReal_mul (pow_nonneg hrx _),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hrx _) hvol_nonneg)]
  congr 1
  ring

/-- Indicator testing inequality: if $T_\mu(\mathbf{1}_S) \ge c$ on $U$ and $\|T_\mu\|_{p, q}
\le M$, then $c \, |U|^{1/q} \le M \, |S|^{1/p}$. -/
theorem typeSet_indicator_bound {μ : Measure (HeisenbergGroup n)} [IsFiniteMeasure μ]
    {z : ℝ × ℝ} {M : ℝ≥0} (hz₁ : z.1 ∈ Set.Icc (0 : ℝ) 1) (hz₂ : z.2 ∈ Set.Icc (0 : ℝ) 1)
    (hM : HasLpBoundWith n μ (ENNReal.ofReal z.1)⁻¹ (ENNReal.ofReal z.2)⁻¹ M)
    {S U : Set (HeisenbergGroup n)} (hS : MeasurableSet S) (hU : MeasurableSet U)
    (hS_pos : 0 < volume S) (hS_top : volume S < ⊤)
    (hU_pos : 0 < volume U) (hU_top : volume U < ⊤)
    {c : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ a ∈ U, ENNReal.ofReal c ≤ ∫⁻ w, S.indicator 1 (a * w⁻¹) ∂μ) :
    c * (volume U).toReal ^ z.2 ≤ (M : ℝ) * (volume S).toReal ^ z.1 := by
  let f : HeisenbergGroup n → ℂ := S.indicator fun _ ↦ 1
  have hf_meas : Measurable f := measurable_const.indicator hS
  have hp0 : (ENNReal.ofReal z.1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hq0 : (ENNReal.ofReal z.2)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hfp_eq : eLpNorm f (ENNReal.ofReal z.1)⁻¹ volume = (volume S) ^ z.1 := by
    simpa [f, ENNReal.toReal_ofReal hz₁.1] using
      eLpNorm_indicator_const' hS.nullMeasurableSet hS_pos.ne' hp0 (c := (1 : ℂ))
  have hfp_top : eLpNorm f (ENNReal.ofReal z.1)⁻¹ volume < ⊤ := by
    rw [hfp_eq]; exact ENNReal.rpow_lt_top_of_nonneg hz₁.1 hS_top.ne
  let g : HeisenbergGroup n → ℂ := U.indicator fun _ ↦ (c : ℂ)
  have hg_meas : Measurable g := measurable_const.indicator hU
  have hgq_eq : eLpNorm g (ENNReal.ofReal z.2)⁻¹ volume =
      ENNReal.ofReal c * (volume U) ^ z.2 := by
    have hnorm : ‖(c : ℂ)‖ₑ = ENNReal.ofReal c := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc]
    simpa [g, hnorm, ENNReal.toReal_ofReal hz₂.1] using
      eLpNorm_indicator_const' hU.nullMeasurableSet hU_pos.ne' hq0 (c := (c : ℂ))
  have hpt : ∀ a : HeisenbergGroup n, ‖g a‖ₑ ≤ ‖rightConv μ f a‖ₑ := by
    intro a
    by_cases ha : a ∈ U
    · have hint : Integrable (fun w : HeisenbergGroup n ↦
          S.indicator (1 : HeisenbergGroup n → ℝ) (a * w⁻¹)) μ :=
        Integrable.of_bound
          ((measurable_one.indicator hS).comp (by fun_prop)).aestronglyMeasurable 1
          (ae_of_all _ fun w ↦ by by_cases hw : a * w⁻¹ ∈ S <;> simp [hw])
      have hrc : rightConv μ f a =
          ((∫ w, S.indicator (1 : HeisenbergGroup n → ℝ) (a * w⁻¹) ∂μ : ℝ) : ℂ) := by
        rw [rightConv_def]
        have hf_coe : (fun w ↦ f (a * w⁻¹)) =
            fun w ↦ ((S.indicator (1 : HeisenbergGroup n → ℝ) (a * w⁻¹) : ℝ) : ℂ) := by
          ext w; by_cases hw : a * w⁻¹ ∈ S <;> simp [f, hw]
        rw [hf_coe]
        exact integral_ofReal
      have hrc_enorm : ‖rightConv μ f a‖ₑ = ∫⁻ w, S.indicator 1 (a * w⁻¹) ∂μ := by
        rw [hrc, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (integral_nonneg fun w ↦ by
            by_cases hw : a * w⁻¹ ∈ S <;> simp [hw]),
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun w ↦ by
            by_cases hw : a * w⁻¹ ∈ S <;> simp [hw])]
        refine lintegral_congr fun w ↦ ?_
        by_cases hw : a * w⁻¹ ∈ S <;> simp [hw]
      rw [hrc_enorm]
      simp only [g, Set.indicator_of_mem ha, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hc]
      exact hlow a ha
    · simp [g, ha]
  have hineq : ENNReal.ofReal c * (volume U) ^ z.2 ≤ (M : ℝ≥0∞) * (volume S) ^ z.1 := by
    rw [← hgq_eq, ← hfp_eq]
    exact (eLpNorm_mono_eNorm hg_meas.aestronglyMeasurable hpt).trans
      (hasLpBoundWith_iff.mp hM f hf_meas hfp_top)
  have hU_pos_real : 0 < (volume U).toReal := ENNReal.toReal_pos hU_pos.ne' hU_top.ne
  have hS_pos_real : 0 < (volume S).toReal := ENNReal.toReal_pos hS_pos.ne' hS_top.ne
  rw [← ENNReal.ofReal_toReal hU_top.ne, ← ENNReal.ofReal_toReal hS_top.ne,
    ENNReal.ofReal_rpow_of_pos hU_pos_real, ENNReal.ofReal_rpow_of_pos hS_pos_real,
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg M)] at hineq
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hineq

private lemma nuGamma_conv_lower_bound (hn : 1 ≤ n) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {S : Set (HeisenbergGroup n)} (hS : MeasurableSet S) {a : HeisenbergGroup n}
    (x₀ : EuclideanSpace ℝ (Fin (2 * n))) {r R : ℝ} (hr : 0 < r) (hR₀ : 0 < R) (hR₁ : R ≤ 1)
    (hsub_norm : ∀ y ∈ Metric.closedBall x₀ r, ‖y‖ ≤ R)
    (hsub_S : ∀ y ∈ Metric.closedBall x₀ r, a * (graphMap A y)⁻¹ ∈ S) :
    ENNReal.ofReal (unitBallVol n * r ^ (2 * n) * R ^ (-γ)) ≤
      ∫⁻ w, S.indicator 1 (a * w⁻¹) ∂(nuGamma A η γ) := by
  have hm_sec : Measurable fun w : HeisenbergGroup n ↦ (S.indicator 1 (a * w⁻¹) : ℝ≥0∞) :=
    (measurable_one.indicator hS).comp ((measurable_const (a := a)).mul measurable_inv)
  rw [lintegral_nuGamma A hη.measurable γ hm_sec]
  let B' : Set (EuclideanSpace ℝ (Fin (2 * n))) := Metric.closedBall x₀ r \ {0}
  have hB'_meas : MeasurableSet B' := measurableSet_closedBall.diff (measurableSet_singleton 0)
  have hnull0 : (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))) {0} = 0 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin (2 * n))) := by
      rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
      exact Nat.mul_pos zero_lt_two hn
    exact measure_singleton 0
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) = 2 * n := by
    simp [finrank_euclideanSpace]
  have hvol1 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) 1).measure_lt_top.ne
  have hB'_vol : volume B' = ENNReal.ofReal (unitBallVol n * r ^ (2 * n)) := by
    rw [measure_sdiff_null hnull0,
      Measure.addHaar_closedBall' (volume : Measure (EuclideanSpace ℝ (Fin (2 * n)))) x₀ hr.le,
      hfin, ← ENNReal.ofReal_toReal hvol1, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    congr 1
    rw [unitBallVol_def]
    ring
  have hle : ∀ y : EuclideanSpace ℝ (Fin (2 * n)),
      B'.indicator (fun _ ↦ ENNReal.ofReal (R ^ (-γ))) y ≤
        S.indicator 1 (a * (graphMap A y)⁻¹) * ENNReal.ofReal (η y * ‖y‖ ^ (-γ)) := by
    intro y
    by_cases hy : y ∈ B'
    · have hy_norm : ‖y‖ ≤ R := hsub_norm y hy.1
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hsub_S y hy.1), Pi.one_apply, one_mul,
        hη.eq_one_of_norm_le_one (hy_norm.trans hR₁), one_mul]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hy_pos hy_norm (neg_nonpos.mpr hγ₀))
    · simp [hy]
  calc ENNReal.ofReal (unitBallVol n * r ^ (2 * n) * R ^ (-γ))
      = ENNReal.ofReal (R ^ (-γ)) * volume B' := by
          rw [hB'_vol, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR₀.le _)]
          congr 1; ring
    _ = ∫⁻ y, B'.indicator (fun _ ↦ ENNReal.ofReal (R ^ (-γ))) y :=
          (lintegral_indicator_const hB'_meas _).symm
    _ ≤ ∫⁻ y, S.indicator 1 (a * (graphMap A y)⁻¹) * ENNReal.ofReal (η y * ‖y‖ ^ (-γ)) :=
          lintegral_mono hle

/-- Large-scale exponent comparison: if $c_1 (N + 1)^b \le c_2 (N + 1)^a$ eventually as $N \to
\infty$ with $c_1 > 0$, then $b \le a$. -/
theorem le_of_eventually_nat_rpow {c₁ c₂ a b : ℝ} (hc₁ : 0 < c₁)
    (h : ∀ᶠ N : ℕ in atTop, c₁ * (N + 1 : ℝ) ^ b ≤ c₂ * (N + 1 : ℝ) ^ a) : b ≤ a := by
  by_contra hlt
  push Not at hlt
  have hlim : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N, hN_bound, hN_gt⟩ := (h.and (hlim.eventually_gt_atTop ((c₂ + 1) / c₁))).exists
  have hpos : 0 < (N + 1 : ℝ) := by positivity
  have hmul : c₁ * (N + 1 : ℝ) ^ (b - a) ≤ c₂ := by
    calc c₁ * (N + 1 : ℝ) ^ (b - a)
        = (c₁ * (N + 1 : ℝ) ^ b) * (N + 1 : ℝ) ^ (-a) := by
          rw [sub_eq_add_neg, Real.rpow_add hpos, mul_assoc]
      _ ≤ (c₂ * (N + 1 : ℝ) ^ a) * (N + 1 : ℝ) ^ (-a) :=
          mul_le_mul_of_nonneg_right hN_bound (Real.rpow_nonneg hpos.le _)
      _ = c₂ := by rw [mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hgt : c₂ + 1 < c₁ * (N + 1 : ℝ) ^ (b - a) := (div_lt_iff₀' hc₁).mp hN_gt
  linarith

/-- Small-scale exponent comparison: if $c_1 \delta^\alpha \le c_2 \delta^\beta$ for all
$0 < \delta \le 1/2$ with $c_1 > 0$, then $\beta \le \alpha$. -/
theorem le_of_small_pos_rpow {c₁ c₂ α β : ℝ} (hc₁ : 0 < c₁)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → c₁ * δ ^ α ≤ c₂ * δ ^ β) : β ≤ α := by
  have hev : ∀ᶠ N : ℕ in atTop, c₁ * (N + 1 : ℝ) ^ (-α) ≤ c₂ * (N + 1 : ℝ) ^ (-β) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (2 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hN
    have hpos : 0 < (N + 1 : ℝ) := by linarith
    have hδ_le : (N + 1 : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hN1
    have hineq := h (N + 1 : ℝ)⁻¹ (inv_pos.mpr hpos) hδ_le
    rwa [Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le,
      Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le] at hineq
  linarith [le_of_eventually_nat_rpow hc₁ hev]

/-- **Necessary condition 1** (`\label{restriccion 1}`, $p \le q$): if $(1/p, 1/q) \in
E_{\nu_\gamma}$ for $1 \le n$ and $0 \le \gamma < 2n$, then $1/q \le 1/p$. -/
theorem typeSet_nuGamma_snd_le_fst (hn : 1 ≤ n) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 2 * n) {z : ℝ × ℝ}
    (hz : z ∈ typeSet n (nuGamma A η γ)) : z.2 ≤ z.1 := by
  have : IsFiniteMeasure (nuGamma A η γ) := isFiniteMeasure_nuGamma hn A hη hγ₀ hγ
  have hvol_pos : 0 < unitBallVol n := unitBallVol_pos n
  rw [mem_typeSet_iff] at hz
  obtain ⟨hz₁, hz₂, hB⟩ := hz
  obtain ⟨M, hM⟩ := hasLpBoundedness_iff_exists_hasLpBoundWith.mp hB
  let rt₀ : ℝ := 1 + matrixEntrySum A + matrixEntrySum (symplecticJ n)
  have hrt₀ : 0 < rt₀ := by
    dsimp [rt₀]; linarith [matrixEntrySum_nonneg A, matrixEntrySum_nonneg (symplecticJ n)]
  let B₀ : Set (HeisenbergGroup n) := shearedBox 0 2 rt₀
  let U₀ : Set (HeisenbergGroup n) := shearedBox 0 1 1
  have hB₀_meas : MeasurableSet B₀ := measurableSet_shearedBox continuous_const 2 rt₀
  have hU₀_meas : MeasurableSet U₀ := measurableSet_shearedBox continuous_const 1 1
  have hB₀_vol : volume B₀ = ENNReal.ofReal (2 * unitBallVol n * 2 ^ (2 * n) * rt₀) :=
    volume_shearedBox (φ := 0) continuous_const zero_le_two
  have hU₀_vol : volume U₀ = ENNReal.ofReal (2 * unitBallVol n) := by
    rw [volume_shearedBox (n := n) (φ := 0) continuous_const zero_le_one]
    simp
  have hvU₀_pos : 0 < 2 * unitBallVol n := by linarith
  have hvB₀_pos : 0 < 2 * unitBallVol n * 2 ^ (2 * n) * rt₀ := by positivity
  have hB₀_sub (a : HeisenbergGroup n) (ha : a ∈ U₀)
      (y : EuclideanSpace ℝ (Fin (2 * n))) (hy : y ∈ Metric.closedBall 0 1) :
      a * (graphMap A y)⁻¹ ∈ B₀ := by
    have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hax : ‖a.x‖ ≤ 1 := (mem_shearedBox_iff.mp ha).1
    have hat : |a.t| ≤ 1 := by simpa using (mem_shearedBox_iff.mp ha).2
    refine mem_shearedBox_iff.mpr ⟨?_, ?_⟩
    · calc ‖(a * (graphMap A y)⁻¹).x‖ = ‖a.x - y‖ := by simp [sub_eq_add_neg]
        _ ≤ ‖a.x‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    · simp only [Pi.zero_apply, sub_zero, HeisenbergGroup.mul_t, HeisenbergGroup.inv_x,
        HeisenbergGroup.inv_t, graphMap_x, graphMap_t, symplecticForm_neg_right]
      have hq : |quadForm A y| ≤ matrixEntrySum A := by
        calc |quadForm A y| ≤ matrixEntrySum A * ‖y‖ ^ 2 := abs_quadForm_le A y
          _ ≤ matrixEntrySum A * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hy_norm)
                (matrixEntrySum_nonneg A)
          _ = matrixEntrySum A := mul_one _
      have hs : |symplecticForm n a.x y| ≤ matrixEntrySum (symplecticJ n) := by
        rw [symplecticForm_def]
        calc |a.x.ofLp ⬝ᵥ (symplecticJ n *ᵥ y.ofLp)|
            ≤ matrixEntrySum (symplecticJ n) * ‖a.x‖ * ‖y‖ :=
              abs_dotProduct_mulVec_le (symplecticJ n) a.x y
          _ ≤ matrixEntrySum (symplecticJ n) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hax (matrixEntrySum_nonneg (symplecticJ n)))
                hy_norm (norm_nonneg _)
                (mul_nonneg (matrixEntrySum_nonneg (symplecticJ n)) zero_le_one)
          _ = matrixEntrySum (symplecticJ n) := by ring
      have htri : |a.t + -quadForm A y + -symplecticForm n a.x y| ≤
          |a.t| + |quadForm A y| + |symplecticForm n a.x y| := by
        calc |a.t + -quadForm A y + -symplecticForm n a.x y|
            ≤ |a.t + -quadForm A y| + |-symplecticForm n a.x y| := abs_add_le _ _
          _ ≤ |a.t| + |-quadForm A y| + |-symplecticForm n a.x y| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = |a.t| + |quadForm A y| + |symplecticForm n a.x y| := by simp
      linarith [htri, hat, hq, hs]
  let e₀ : EuclideanSpace ℝ (Fin (2 * n)) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let g : ℕ → HeisenbergGroup n := fun m ↦ ⟨(10 * (m : ℝ)) • e₀, 0⟩
  have hdisj {R : ℝ} (hR : R ≤ 2) {T : Set (HeisenbergGroup n)}
      (hT : ∀ p ∈ T, ‖p.x‖ ≤ R) :
      Pairwise fun m₁ m₂ : ℕ ↦ Disjoint ((fun p ↦ (g m₁)⁻¹ * p) ⁻¹' T)
        ((fun p ↦ (g m₂)⁻¹ * p) ⁻¹' T) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have hx₁ : ‖p.x - (10 * (m₁ : ℝ)) • e₀‖ ≤ R := by
      simpa [g, sub_eq_add_neg, add_comm] using hT _ hp₁
    have hx₂ : ‖p.x - (10 * (m₂ : ℝ)) • e₀‖ ≤ R := by
      simpa [g, sub_eq_add_neg, add_comm] using hT _ hp₂
    have hdiff : ‖(10 * (m₁ : ℝ) - 10 * (m₂ : ℝ)) • e₀‖ ≤ 2 * R := by
      have heq : (10 * (m₁ : ℝ) - 10 * (m₂ : ℝ)) • e₀ =
          (p.x - (10 * (m₂ : ℝ)) • e₀) - (p.x - (10 * (m₁ : ℝ)) • e₀) := by
        rw [sub_smul]; abel
      rw [heq]
      linarith [norm_sub_le (p.x - (10 * (m₂ : ℝ)) • e₀) (p.x - (10 * (m₁ : ℝ)) • e₀)]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hdiff
    have hge1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
    linarith
  let vU₀ : ℝ := 2 * unitBallVol n
  let vB₀ : ℝ := 2 * unitBallVol n * 2 ^ (2 * n) * rt₀
  have hbound : ∀ N : ℕ,
      (unitBallVol n * vU₀ ^ z.2) * (N + 1 : ℝ) ^ z.2 ≤
        ((M : ℝ) * vB₀ ^ z.1) * (N + 1 : ℝ) ^ z.1 := by
    intro N
    let SN : Set (HeisenbergGroup n) :=
      ⋃ m ∈ Finset.range (N + 1), (fun p ↦ (g m)⁻¹ * p) ⁻¹' B₀
    let UN : Set (HeisenbergGroup n) :=
      ⋃ m ∈ Finset.range (N + 1), (fun p ↦ (g m)⁻¹ * p) ⁻¹' U₀
    have hSN_meas : MeasurableSet SN :=
      Finset.measurableSet_biUnion _ fun m _ ↦ hB₀_meas.preimage (by fun_prop)
    have hUN_meas : MeasurableSet UN :=
      Finset.measurableSet_biUnion _ fun m _ ↦ hU₀_meas.preimage (by fun_prop)
    have hSN_vol : volume SN = ENNReal.ofReal ((N + 1 : ℝ) * vB₀) := by
      rw [measure_biUnion_finset (fun m₁ _ m₂ _ hne ↦
        hdisj le_rfl (T := B₀) (fun _ hp ↦ (mem_shearedBox_iff.mp hp).1) hne)
        (fun m _ ↦ hB₀_meas.preimage (by fun_prop))]
      simp only [measure_preimage_mul, hB₀_vol, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_mul (by positivity), Nat.cast_add,
        Nat.cast_one]
    have hUN_vol : volume UN = ENNReal.ofReal ((N + 1 : ℝ) * vU₀) := by
      rw [measure_biUnion_finset (fun m₁ _ m₂ _ hne ↦
        hdisj one_le_two (T := U₀) (fun _ hp ↦ (mem_shearedBox_iff.mp hp).1) hne)
        (fun m _ ↦ hU₀_meas.preimage (by fun_prop))]
      simp only [measure_preimage_mul, hU₀_vol, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast (N + 1), ← ENNReal.ofReal_mul (by positivity), Nat.cast_add,
        Nat.cast_one]
    have hSN_pos : 0 < volume SN := by rw [hSN_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hSN_top : volume SN < ⊤ := by rw [hSN_vol]; exact ENNReal.ofReal_lt_top
    have hUN_pos : 0 < volume UN := by rw [hUN_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hUN_top : volume UN < ⊤ := by rw [hUN_vol]; exact ENNReal.ofReal_lt_top
    have hlow : ∀ a ∈ UN, ENNReal.ofReal (unitBallVol n) ≤
        ∫⁻ w, SN.indicator 1 (a * w⁻¹) ∂(nuGamma A η γ) := by
      intro a ha
      obtain ⟨m, hm, ham⟩ := Set.mem_iUnion₂.mp ha
      have hconv := nuGamma_conv_lower_bound hn A hη hγ₀ hSN_meas (a := a) 0 zero_lt_one
        zero_lt_one le_rfl
        (fun y hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
        (fun y hy ↦ Set.mem_iUnion₂.mpr ⟨m, hm, by
          change (g m)⁻¹ * (a * (graphMap A y)⁻¹) ∈ B₀
          rw [← mul_assoc]
          exact hB₀_sub ((g m)⁻¹ * a) ham y hy⟩)
      simpa using hconv
    have hind := typeSet_indicator_bound hz₁ hz₂ hM hSN_meas hUN_meas hSN_pos hSN_top
      hUN_pos hUN_top hvol_pos.le hlow
    rw [hUN_vol, hSN_vol, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) hvU₀_pos.le,
      Real.mul_rpow (by positivity) hvB₀_pos.le] at hind
    linarith
  exact le_of_eventually_nat_rpow (mul_pos hvol_pos (Real.rpow_pos_of_pos hvU₀_pos _))
    (Eventually.of_forall hbound)

/-- **Necessary condition 2** (`\label{restriccion 1}`, $\frac{1}{q} \ge \frac{2n+1}{p} - 2n$):
if $(1/p, 1/q) \in E_{\nu_\gamma}$ for $1 \le n$ and $0 \le \gamma < 2n$, then
$(2n + 1) z_1 - 2n \le z_2$. -/
theorem typeSet_nuGamma_steep_lower (hn : 1 ≤ n) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 2 * n) {z : ℝ × ℝ}
    (hz : z ∈ typeSet n (nuGamma A η γ)) :
    (2 * (n : ℝ) + 1) * z.1 - 2 * (n : ℝ) ≤ z.2 := by
  have : IsFiniteMeasure (nuGamma A η γ) := isFiniteMeasure_nuGamma hn A hη hγ₀ hγ
  have hvol_pos : 0 < unitBallVol n := unitBallVol_pos n
  have hmatA : 0 ≤ matrixEntrySum A := matrixEntrySum_nonneg A
  have hmatJ : 0 ≤ matrixEntrySum (symplecticJ n) := matrixEntrySum_nonneg (symplecticJ n)
  rw [mem_typeSet_iff] at hz
  obtain ⟨hz₁, hz₂, hB⟩ := hz
  obtain ⟨M, hM⟩ := hasLpBoundedness_iff_exists_hasLpBoundWith.mp hB
  let K_lin : ℝ := 1 + 2 * matrixEntrySum A + matrixEntrySum (symplecticJ n)
  have hK_pos : 0 < K_lin := by dsimp [K_lin]; linarith
  let cU : ℝ := 2 * unitBallVol n * (1 / 2 : ℝ) ^ (2 * n)
  let cS : ℝ := 2 * unitBallVol n * K_lin
  have hcU_pos : 0 < cU := by dsimp [cU]; positivity
  have hcS_pos : 0 < cS := by dsimp [cS]; positivity
  have hsmall : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      (unitBallVol n * cU ^ z.2) * δ ^ (2 * (n : ℝ) + z.2) ≤
        ((M : ℝ) * cS ^ z.1) * δ ^ ((2 * (n : ℝ) + 1) * z.1) := by
    intro δ hδ hδ_half
    let Sδ : Set (HeisenbergGroup n) := shearedBox 0 δ (K_lin * δ)
    let Uδ : Set (HeisenbergGroup n) := shearedBox (quadForm A) (1 / 2) δ
    have hS_meas : MeasurableSet Sδ := measurableSet_shearedBox continuous_const δ (K_lin * δ)
    have hU_meas : MeasurableSet Uδ :=
      measurableSet_shearedBox (contDiff_quadForm (m := 0) A).continuous (1 / 2) δ
    have hS_vol : volume Sδ = ENNReal.ofReal (cS * δ ^ (2 * (n : ℝ) + 1)) := by
      rw [volume_shearedBox (φ := 0) continuous_const hδ.le]
      congr 1
      dsimp [cS]
      rw [Real.rpow_add hδ, Real.rpow_one, ← Nat.cast_two, ← Nat.cast_mul, Real.rpow_natCast]
      ring
    have hU_vol : volume Uδ = ENNReal.ofReal (cU * δ) := by
      rw [volume_shearedBox (contDiff_quadForm (m := 0) A).continuous (by norm_num)]
    have hS_pos : 0 < volume Sδ := by rw [hS_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hS_top : volume Sδ < ⊤ := by rw [hS_vol]; exact ENNReal.ofReal_lt_top
    have hU_pos : 0 < volume Uδ := by rw [hU_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hU_top : volume Uδ < ⊤ := by rw [hU_vol]; exact ENNReal.ofReal_lt_top
    have hlow : ∀ a ∈ Uδ, ENNReal.ofReal (unitBallVol n * δ ^ (2 * n)) ≤
        ∫⁻ w, Sδ.indicator 1 (a * w⁻¹) ∂(nuGamma A η γ) := by
      intro a ha
      have hax : ‖a.x‖ ≤ 1 / 2 := (mem_shearedBox_iff.mp ha).1
      have hat : |a.t - quadForm A a.x| ≤ δ := (mem_shearedBox_iff.mp ha).2
      have hconv := nuGamma_conv_lower_bound hn A hη hγ₀ hS_meas (a := a) a.x hδ zero_lt_one le_rfl
        (fun y hy ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm] at hy
          calc ‖y‖ = ‖a.x + (y - a.x)‖ := by abel_nf
            _ ≤ ‖a.x‖ + ‖y - a.x‖ := norm_add_le _ _
            _ ≤ 1 / 2 + 1 / 2 := add_le_add hax (hy.trans hδ_half)
            _ = 1 := by norm_num)
        (fun y hy ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
          have hy_norm : ‖y‖ ≤ 1 := by
            calc ‖y‖ = ‖a.x - (a.x - y)‖ := by abel_nf
              _ ≤ ‖a.x‖ + ‖a.x - y‖ := norm_sub_le _ _
              _ ≤ 1 := by linarith
          refine mem_shearedBox_iff.mpr ⟨by simpa [sub_eq_add_neg] using hy, ?_⟩
          simp only [Pi.zero_apply, sub_zero, HeisenbergGroup.mul_t, HeisenbergGroup.inv_x,
            HeisenbergGroup.inv_t, graphMap_x, graphMap_t, symplecticForm_neg_right]
          have hq : |quadForm A a.x - quadForm A y| ≤ 2 * matrixEntrySum A * δ := by
            calc |quadForm A a.x - quadForm A y|
                ≤ matrixEntrySum A * ‖a.x - y‖ * (‖a.x‖ + ‖y‖) := abs_quadForm_sub_le A a.x y
              _ ≤ matrixEntrySum A * δ * 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hy hmatA)
                    (by linarith) (by positivity) (by positivity)
              _ = 2 * matrixEntrySum A * δ := by ring
          have hsym_eq : symplecticForm n a.x y = -symplecticForm n a.x (a.x - y) := by
            have : y = a.x - (a.x - y) := by abel
            conv_lhs => rw [this]
            rw [sub_eq_add_neg, symplecticForm_add_right, symplecticForm_self, zero_add,
              symplecticForm_neg_right]
          have hs : |symplecticForm n a.x y| ≤ matrixEntrySum (symplecticJ n) * δ := by
            rw [hsym_eq, abs_neg, symplecticForm_def]
            calc |a.x.ofLp ⬝ᵥ (symplecticJ n *ᵥ (a.x - y).ofLp)|
                ≤ matrixEntrySum (symplecticJ n) * ‖a.x‖ * ‖a.x - y‖ :=
                  abs_dotProduct_mulVec_le (symplecticJ n) a.x (a.x - y)
              _ ≤ matrixEntrySum (symplecticJ n) * 1 * δ :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hax.trans (by norm_num)) hmatJ)
                    hy (norm_nonneg _) (by positivity)
              _ = matrixEntrySum (symplecticJ n) * δ := by ring
          have hdecomp : a.t + -quadForm A y + -symplecticForm n a.x y =
              (a.t - quadForm A a.x) + (quadForm A a.x - quadForm A y) -
                symplecticForm n a.x y := by ring
          rw [hdecomp]
          have htri : |(a.t - quadForm A a.x) + (quadForm A a.x - quadForm A y) -
              symplecticForm n a.x y| ≤ |a.t - quadForm A a.x| +
                |quadForm A a.x - quadForm A y| + |symplecticForm n a.x y| := by
            calc |(a.t - quadForm A a.x) + (quadForm A a.x - quadForm A y) -
                  symplecticForm n a.x y|
                ≤ |(a.t - quadForm A a.x) + (quadForm A a.x - quadForm A y)| +
                    |symplecticForm n a.x y| := abs_sub _ _
              _ ≤ |a.t - quadForm A a.x| + |quadForm A a.x - quadForm A y| +
                    |symplecticForm n a.x y| := add_le_add (abs_add_le _ _) le_rfl
          have hk : δ + 2 * matrixEntrySum A * δ + matrixEntrySum (symplecticJ n) * δ =
              K_lin * δ := by dsimp [K_lin]; ring
          linarith [htri, hat, hq, hs, hk])
      simpa using hconv
    have hind := typeSet_indicator_bound hz₁ hz₂ hM hS_meas hU_meas hS_pos hS_top hU_pos hU_top
      (by positivity) hlow
    rw [hU_vol, hS_vol, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow hcU_pos.le hδ.le,
      Real.mul_rpow hcS_pos.le (Real.rpow_nonneg hδ.le _),
      ← Real.rpow_mul hδ.le] at hind
    have hpow_add : δ ^ (2 * n) * δ ^ z.2 = δ ^ (2 * (n : ℝ) + z.2) := by
      rw [Real.rpow_add hδ, ← Real.rpow_natCast δ (2 * n), Nat.cast_mul, Nat.cast_two]
    calc (unitBallVol n * cU ^ z.2) * δ ^ (2 * (n : ℝ) + z.2)
        = (unitBallVol n * δ ^ (2 * n)) * (cU ^ z.2 * δ ^ z.2) := by rw [← hpow_add]; ring
      _ ≤ (M : ℝ) * (cS ^ z.1 * δ ^ ((2 * (n : ℝ) + 1) * z.1)) := hind
      _ = ((M : ℝ) * cS ^ z.1) * δ ^ ((2 * (n : ℝ) + 1) * z.1) := by ring
  have hle := le_of_small_pos_rpow (mul_pos hvol_pos (Real.rpow_pos_of_pos hcU_pos _)) hsmall
  linarith

/-- **Necessary condition 3** (`\label{restriccion 1}`, $\frac{1}{q} \ge \frac{1}{(2n+1)p}$):
if $(1/p, 1/q) \in E_{\nu_\gamma}$ for $1 \le n$ and $0 \le \gamma < 2n$, then
$z_1 / (2n + 1) \le z_2$. -/
theorem typeSet_nuGamma_gentle_lower (hn : 1 ≤ n) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 2 * n) {z : ℝ × ℝ}
    (hz : z ∈ typeSet n (nuGamma A η γ)) :
    z.1 / (2 * (n : ℝ) + 1) ≤ z.2 := by
  have hz' : z ∈ typeSet n (nuGamma (-(-A)) (fun y ↦ (fun w ↦ η (-w)) (-y)) γ) := by
    simpa using hz
  have hdual := mem_typeSet_nuGamma_dual hn (-A) hη.comp_neg hγ₀ hγ hz'
  have hsteep := typeSet_nuGamma_steep_lower hn (-A) hη.comp_neg hγ₀ hγ hdual
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  linarith

/-- **Necessary condition 4** (`\label{restriccion 2}`,
$\frac{1}{q} \ge \frac{1}{p} - \frac{2n - \gamma}{2n + 2}$): if $(1/p, 1/q) \in E_{\nu_\gamma}$
for $1 \le n$ and $0 \le \gamma < 2n$, then $z_1 - \frac{2n - \gamma}{2n + 2} \le z_2$. -/
theorem typeSet_nuGamma_fractional_lower (hn : 1 ≤ n) (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    {η : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hη : IsCutoff n η)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 2 * n) {z : ℝ × ℝ}
    (hz : z ∈ typeSet n (nuGamma A η γ)) :
    z.1 - (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) ≤ z.2 := by
  have : IsFiniteMeasure (nuGamma A η γ) := isFiniteMeasure_nuGamma hn A hη hγ₀ hγ
  have hvol_pos : 0 < unitBallVol n := unitBallVol_pos n
  have hmatA : 0 ≤ matrixEntrySum A := matrixEntrySum_nonneg A
  have hmatJ : 0 ≤ matrixEntrySum (symplecticJ n) := matrixEntrySum_nonneg (symplecticJ n)
  rw [mem_typeSet_iff] at hz
  obtain ⟨hz₁, hz₂, hB⟩ := hz
  obtain ⟨M, hM⟩ := hasLpBoundedness_iff_exists_hasLpBoundWith.mp hB
  let K_par : ℝ := 1 + matrixEntrySum A + matrixEntrySum (symplecticJ n)
  have hK_pos : 0 < K_par := by dsimp [K_par]; linarith
  let cU : ℝ := 2 * unitBallVol n
  let cS : ℝ := 2 * unitBallVol n * 2 ^ (2 * n) * K_par
  have hcU_pos : 0 < cU := by dsimp [cU]; linarith
  have hcS_pos : 0 < cS := by dsimp [cS]; positivity
  have hsmall : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      (unitBallVol n * cU ^ z.2) * δ ^ ((2 * (n : ℝ) - γ) + (2 * (n : ℝ) + 2) * z.2) ≤
        ((M : ℝ) * cS ^ z.1) * δ ^ ((2 * (n : ℝ) + 2) * z.1) := by
    intro δ hδ hδ_half
    have hδ_le1 : δ ≤ 1 := hδ_half.trans (by norm_num)
    let Sδ : Set (HeisenbergGroup n) := shearedBox 0 (2 * δ) (K_par * δ ^ 2)
    let Uδ : Set (HeisenbergGroup n) := shearedBox 0 δ (δ ^ 2)
    have hS_meas : MeasurableSet Sδ :=
      measurableSet_shearedBox continuous_const (2 * δ) (K_par * δ ^ 2)
    have hU_meas : MeasurableSet Uδ := measurableSet_shearedBox continuous_const δ (δ ^ 2)
    have hS_vol : volume Sδ = ENNReal.ofReal (cS * δ ^ (2 * (n : ℝ) + 2)) := by
      rw [volume_shearedBox (φ := 0) continuous_const (by positivity)]
      congr 1
      dsimp [cS]
      rw [mul_pow, Real.rpow_add hδ, ← Nat.cast_two, ← Nat.cast_mul, Real.rpow_natCast,
        Real.rpow_natCast]
      ring
    have hU_vol : volume Uδ = ENNReal.ofReal (cU * δ ^ (2 * (n : ℝ) + 2)) := by
      rw [volume_shearedBox (φ := 0) continuous_const hδ.le]
      congr 1
      dsimp [cU]
      rw [Real.rpow_add hδ, ← Nat.cast_two, ← Nat.cast_mul, Real.rpow_natCast, Real.rpow_natCast]
      ring
    have hS_pos : 0 < volume Sδ := by rw [hS_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hS_top : volume Sδ < ⊤ := by rw [hS_vol]; exact ENNReal.ofReal_lt_top
    have hU_pos : 0 < volume Uδ := by rw [hU_vol]; exact ENNReal.ofReal_pos.mpr (by positivity)
    have hU_top : volume Uδ < ⊤ := by rw [hU_vol]; exact ENNReal.ofReal_lt_top
    have hlow : ∀ a ∈ Uδ, ENNReal.ofReal (unitBallVol n * δ ^ (2 * (n : ℝ) - γ)) ≤
        ∫⁻ w, Sδ.indicator 1 (a * w⁻¹) ∂(nuGamma A η γ) := by
      intro a ha
      have hconv := nuGamma_conv_lower_bound hn A hη hγ₀ hS_meas (a := a) 0 hδ hδ hδ_le1
        (fun y hy ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
        (fun y hy ↦ by
          have hy_norm : ‖y‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
          have hax : ‖a.x‖ ≤ δ := (mem_shearedBox_iff.mp ha).1
          have hat : |a.t| ≤ δ ^ 2 := by simpa using (mem_shearedBox_iff.mp ha).2
          refine mem_shearedBox_iff.mpr ⟨?_, ?_⟩
          · calc ‖(a * (graphMap A y)⁻¹).x‖ = ‖a.x - y‖ := by simp [sub_eq_add_neg]
              _ ≤ ‖a.x‖ + ‖y‖ := norm_sub_le _ _
              _ ≤ 2 * δ := by linarith
          · simp only [Pi.zero_apply, sub_zero, HeisenbergGroup.mul_t, HeisenbergGroup.inv_x,
              HeisenbergGroup.inv_t, graphMap_x, graphMap_t, symplecticForm_neg_right]
            have hq : |quadForm A y| ≤ matrixEntrySum A * δ ^ 2 :=
              (abs_quadForm_le A y).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2) hmatA)
            have hs : |symplecticForm n a.x y| ≤ matrixEntrySum (symplecticJ n) * δ ^ 2 := by
              rw [symplecticForm_def]
              calc |a.x.ofLp ⬝ᵥ (symplecticJ n *ᵥ y.ofLp)|
                  ≤ matrixEntrySum (symplecticJ n) * ‖a.x‖ * ‖y‖ :=
                    abs_dotProduct_mulVec_le (symplecticJ n) a.x y
                _ ≤ matrixEntrySum (symplecticJ n) * δ * δ :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hax hmatJ) hy_norm
                      (norm_nonneg _) (by positivity)
                _ = matrixEntrySum (symplecticJ n) * δ ^ 2 := by ring
            have htri : |a.t + -quadForm A y + -symplecticForm n a.x y| ≤
                |a.t| + |quadForm A y| + |symplecticForm n a.x y| := by
              calc |a.t + -quadForm A y + -symplecticForm n a.x y|
                  ≤ |a.t + -quadForm A y| + |-symplecticForm n a.x y| := abs_add_le _ _
                _ ≤ |a.t| + |-quadForm A y| + |-symplecticForm n a.x y| :=
                    add_le_add (abs_add_le _ _) le_rfl
                _ = |a.t| + |quadForm A y| + |symplecticForm n a.x y| := by simp
            have hk : δ ^ 2 + matrixEntrySum A * δ ^ 2 + matrixEntrySum (symplecticJ n) * δ ^ 2 =
                K_par * δ ^ 2 := by dsimp [K_par]; ring
            linarith [htri, hat, hq, hs, hk])
      have hexp : δ ^ (2 * n) * δ ^ (-γ) = δ ^ (2 * (n : ℝ) - γ) := by
        rw [sub_eq_add_neg, Real.rpow_add hδ, ← Real.rpow_natCast δ (2 * n), Nat.cast_mul,
          Nat.cast_two]
      simpa [mul_assoc, hexp] using hconv
    have hind := typeSet_indicator_bound hz₁ hz₂ hM hS_meas hU_meas hS_pos hS_top hU_pos hU_top
      (by positivity) hlow
    rw [hU_vol, hS_vol, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow hcU_pos.le (Real.rpow_nonneg hδ.le _),
      Real.mul_rpow hcS_pos.le (Real.rpow_nonneg hδ.le _),
      ← Real.rpow_mul hδ.le, ← Real.rpow_mul hδ.le] at hind
    calc (unitBallVol n * cU ^ z.2) * δ ^ ((2 * (n : ℝ) - γ) + (2 * (n : ℝ) + 2) * z.2)
        = (unitBallVol n * δ ^ (2 * (n : ℝ) - γ)) * (cU ^ z.2 * δ ^ ((2 * (n : ℝ) + 2) * z.2)) := by
          rw [Real.rpow_add hδ]; ring
      _ ≤ (M : ℝ) * (cS ^ z.1 * δ ^ ((2 * (n : ℝ) + 2) * z.1)) := hind
      _ = ((M : ℝ) * cS ^ z.1) * δ ^ ((2 * (n : ℝ) + 2) * z.1) := by ring
  have hle := le_of_small_pos_rpow (mul_pos hvol_pos (Real.rpow_pos_of_pos hcU_pos _)) hsmall
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hdiv := div_le_div_of_nonneg_right hle hpos.le
  have hdiv_eq : z.2 + (2 * (n : ℝ) - γ) / (2 * (n : ℝ) + 2) =
      (2 * (n : ℝ) - γ + (2 * (n : ℝ) + 2) * z.2) / (2 * (n : ℝ) + 2) := by
    field_simp [hpos.ne']; ring
  have hz1_eq : z.1 = ((2 * (n : ℝ) + 2) * z.1) / (2 * (n : ℝ) + 2) := by
    field_simp [hpos.ne']
  linarith

end NecessaryConditions

end Papers.arxiv_2001_06936
