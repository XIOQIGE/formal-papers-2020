module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katerina Papagiannouli, "A Lepski\u{i}-type
   stopping rule for the covariance estimation of multi-dimensional L\'evy processes",
   arXiv:2011.12697, https://arxiv.org/abs/2011.12697. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12697.Defs
public import Papers.arxiv_2011_12697.UniformCharFun
public import Papers.arxiv_2011_12697.LepskiStopping
public import Papers.arxiv_2011_12697.TruncatedCharFun
public import Papers.arxiv_2011_12697.StochasticError

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Section 4: Data-Dependent Bounds (`\label{stochastictcf}`) & `\label{whbstocherror}`

Formalization of Eq. `\label{stochastictcf}` (`L603`) and Corollary `\label{whbstocherror}`
(`L606-614`) of Katerina Papagiannouli, *A Lepskiĭ-type stopping rule for the covariance estimation
of multi-dimensional Lévy processes* (`arXiv:2011.12697`), under standard Lean axioms.

## Main declarations

* Data-dependent truncated characteristic bounds `stochastictcf_le_on_favorable` and
  `stochastictcf_repaired` on `ℰ ∩ ℰ̃`.
* Literal counterexamples to Corollary `\label{whbstocherror}` for both a fixed bivariate Gaussian
  law (`whbstocherror_literal_counterexample`) and the high-frequency Lévy semigroup
  `levyKhintchineSemigroup τ (1 / n)` (`whbstocherror_levy_literal_counterexample`).
* Repaired high-probability versions of Corollary `\label{whbstocherror}` under `lemma_set_inter`
  and `lemma_set_inter_of_moment_le`: `cor_whbstocherror_repaired_of_moment_le`,
  `cor_whbstocherror_repaired`, and `cor_whbstocherror_tcf_repaired`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12697

private lemma zpow_neg_two_nonneg_whb (x : ℝ) : 0 ≤ x ^ (-2 : ℤ) := by
  rw [zpow_neg]; exact inv_nonneg.mpr (sq_nonneg x)

/-! ### 1. Data-Dependent Stochastic Bound (`\label{stochastictcf}`, `L603`) -/

private lemma half_norm_inv_le_truncatedInvCharFun_of_close {κ δ : ℝ} (hκ : 0 < κ) {n : ℕ}
    (hn : 1 ≤ n) {xvec : Fin n → EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {u : EuclideanSpace ℝ (Fin 2)}
    (hthr : thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹ ≤ ‖φ u‖)
    (hfav : ‖empiricalCharFun2D xvec u - φ u‖ ≤
      (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹) :
    (1 / 2 : ℝ) * ‖φ u‖⁻¹ ≤ ‖truncatedInvCharFun κ δ xvec u‖ := by
  by_cases hφ0 : ‖φ u‖ = 0
  · simp [hφ0]
  have hφ_pos : 0 < ‖φ u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hφ0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hw_pos : 0 < logWeight δ (u 0) := logWeight_pos δ (u 0)
  have hthr_eq : thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹ =
      (κ / 2) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ := by
    rw [thresholdKappa_def, Real.sqrt_div hlog_nn]; ring
  have hthr_nn : 0 ≤ thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹ := by
    rw [hthr_eq]; positivity
  have hemp_le : ‖empiricalCharFun2D xvec u‖ ≤ (3 / 2 : ℝ) * ‖φ u‖ := by
    have htri := norm_sub_norm_le (empiricalCharFun2D xvec u) (φ u)
    have hfav' : ‖empiricalCharFun2D xvec u - φ u‖ ≤ (1 / 2 : ℝ) * ‖φ u‖ := by
      have : ‖empiricalCharFun2D xvec u - φ u‖ ≤
          (1 / 2 : ℝ) * (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹) := by
        rw [hthr_eq]; linarith
      exact this.trans (mul_le_mul_of_nonneg_left hthr (by norm_num))
    linarith
  have hthr_le : thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹ ≤ (3 / 2 : ℝ) * ‖φ u‖ :=
    hthr.trans (by linarith [norm_nonneg (φ u)])
  have hemp_pos : 0 < ‖empiricalCharFun2D xvec u‖ := by
    have htri' := norm_sub_norm_le (φ u) (empiricalCharFun2D xvec u)
    have hfav' : ‖empiricalCharFun2D xvec u - φ u‖ ≤ (1 / 2 : ℝ) * ‖φ u‖ := by
      have : ‖empiricalCharFun2D xvec u - φ u‖ ≤
          (1 / 2 : ℝ) * (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹) := by
        rw [hthr_eq]; linarith
      exact this.trans (mul_le_mul_of_nonneg_left hthr (by norm_num))
    rw [norm_sub_rev] at htri'
    linarith
  have h23 : (1 / 2 : ℝ) * ‖φ u‖⁻¹ ≤ ((3 / 2 : ℝ) * ‖φ u‖)⁻¹ := by
    rw [mul_inv]; linarith [inv_nonneg.mpr hφ_pos.le]
  rw [truncatedInvCharFun_def]; dsimp only
  split_ifs with hc
  · rw [norm_inv]
    exact h23.trans
      ((inv_le_inv₀ (by positivity : 0 < (3 / 2 : ℝ) * ‖φ u‖) hemp_pos).mpr hemp_le)
  · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hthr_nn]
    rcases eq_or_lt_of_le hthr_nn with h0 | hthr_pos
    · exact absurd (h0.symm.le.trans (norm_nonneg _)) hc
    · exact h23.trans
        ((inv_le_inv₀ (by positivity : 0 < (3 / 2 : ℝ) * ‖φ u‖) hthr_pos).mpr hthr_le)

/-- Pointwise data-dependent bound (`\label{stochastictcf}`, `L603`) on `ℰ ∩ ℰ̃`:
`|stochasticError| ≤ κ U⁻² √(n log n) w(U)⁻¹ max(‖1 / φ̃_n(u)‖, ‖1 / φ̃_n(ũ)‖)`. -/
theorem stochastictcf_le_on_favorable {Ω : Type*} {κ δ : ℝ} (hκ : 0 < κ) {n : ℕ}
    (hn : 2 ≤ n) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} {ω : Ω}
    (hω : ω ∈ favorableEventDiag κ δ φ Y ∩ favorableEventAntiDiag κ δ φ Y)
    {U : ℝ} (hU : U ≠ 0)
    (hthr : thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ ≤
      min ‖φ (diagVec U)‖ ‖φ (antiDiagVec U)‖) :
    |stochasticError (fun k ↦ Y k ω) φ U| ≤
      κ * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
        max ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖
          ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U)‖ := by
  have hn1 : 1 ≤ n := by omega
  have h1 := (stochasticError_abs_le_on_favorable hκ hn hω hU hthr).2.2.2
  have hD := half_norm_inv_le_truncatedInvCharFun_of_close hκ hn1 (φ := φ) (u := diagVec U)
    (by simpa [diagVec_apply] using hthr.trans (min_le_left _ _))
    (by simpa [diagVec_apply] using (mem_favorableEventDiag_iff.mp hω.1) U)
  have hA := half_norm_inv_le_truncatedInvCharFun_of_close hκ hn1 (φ := φ) (u := antiDiagVec U)
    (by simpa [antiDiagVec_apply_zero] using hthr.trans (min_le_right _ _))
    (by simpa [antiDiagVec_apply_zero] using (mem_favorableEventAntiDiag_iff.mp hω.2) U)
  have hmax : max (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹) ≤
      2 * max ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖
        ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U)‖ := by
    rw [mul_max_of_nonneg _ _ (by norm_num)]
    exact max_le_max (by linarith) (by linarith)
  have hpref : 0 ≤ (κ / 2) * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) *
      (logWeight δ U)⁻¹ := by
    have := zpow_neg_two_nonneg_whb U; have := (logWeight_pos δ U).le; positivity
  exact h1.trans ((mul_le_mul_of_nonneg_left hmax hpref).trans_eq (by ring))

/-- Repaired data-dependent expectation bound (`\label{stochastictcf}`, `L603`) on `ℰ ∩ ℰ̃`. -/
theorem stochastictcf_repaired {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    {κ δ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 2 ≤ n)
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} (hY_law : ∀ j, HasLaw (Y j) μ₀ μ)
    {U : ℝ} (hU : U ≠ 0)
    (hthr : thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ ≤
      min ‖charFun μ₀ (diagVec U)‖ ‖charFun μ₀ (antiDiagVec U)‖) :
    ∫ ω in favorableEventDiag κ δ (charFun μ₀) Y ∩
        favorableEventAntiDiag κ δ (charFun μ₀) Y,
      |stochasticError (fun k ↦ Y k ω) (charFun μ₀) U| ∂μ ≤
      ∫ ω in favorableEventDiag κ δ (charFun μ₀) Y ∩
          favorableEventAntiDiag κ δ (charFun μ₀) Y,
        (κ * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
          max ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖
            ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U)‖) ∂μ := by
  have : IsProbabilityMeasure μ₀ := by
    rw [← (hY_law ⟨0, by omega⟩).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hY_law ⟨0, by omega⟩).aemeasurable).mpr
      inferInstance
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ↦ (hY_law j).aemeasurable.mk (Y j)
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ (hY_law j).aemeasurable.measurable_mk
  have hZ_ae : ∀ᵐ ω ∂μ, ∀ j : Fin n, Y j ω = Z j ω :=
    ae_all_iff.mpr fun j ↦ (hY_law j).aemeasurable.ae_eq_mk
  let φ := charFun μ₀
  let S := favorableEventDiag κ δ φ Y ∩ favorableEventAntiDiag κ δ φ Y
  let S_Z := favorableEventDiag κ δ φ Z ∩ favorableEventAntiDiag κ δ φ Z
  have hS_Z_meas : MeasurableSet S_Z :=
    (measurableSet_favorableEventDiag κ δ continuous_charFun hZ_meas).inter
      (measurableSet_favorableEventAntiDiag κ δ continuous_charFun hZ_meas)
  have hS_ae : (S : Set Ω) =ᵐ[μ] S_Z := by
    refine hZ_ae.mono fun ω hω ↦ ?_
    have hfun : (fun k ↦ Y k ω) = (fun k ↦ Z k ω) := funext hω
    simp [S, S_Z, mem_favorableEventDiag_iff, mem_favorableEventAntiDiag_iff, hfun]
  have h_res_eq : μ.restrict S = μ.restrict S_Z := Measure.restrict_congr_set hS_ae
  have hf_ae : (fun ω ↦ |stochasticError (fun k ↦ Y k ω) φ U|) =ᵐ[μ.restrict S_Z]
      fun ω ↦ |stochasticError (fun k ↦ Z k ω) φ U| :=
    ae_restrict_of_ae (hZ_ae.mono fun ω hω ↦ by simp [funext hω])
  let rhs : (Fin n → Ω → EuclideanSpace ℝ (Fin 2)) → Ω → ℝ := fun W ω ↦
    κ * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
      max ‖truncatedInvCharFun κ δ (fun k ↦ W k ω) (diagVec U)‖
        ‖truncatedInvCharFun κ δ (fun k ↦ W k ω) (antiDiagVec U)‖
  have hg_ae : rhs Y =ᵐ[μ.restrict S_Z] rhs Z :=
    ae_restrict_of_ae (hZ_ae.mono fun ω hω ↦ by simp [rhs, funext hω])
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hthr_pos : 0 < thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ :=
    mul_pos (thresholdKappa_pos hκ δ hn U) (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos))
  let B : ℝ := (κ / 2) * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
    max (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹)
  have hZ_int : IntegrableOn (fun ω ↦ |stochasticError (fun k ↦ Z k ω) φ U|) S_Z μ := by
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp
        (measurable_stochasticError hZ_meas φ U)).aestronglyMeasurable) B ?_
    refine (ae_restrict_mem hS_Z_meas).mono fun ω hω ↦ ?_
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (stochasticError_abs_le_on_favorable hκ hn hω hU hthr).2.2.2
  have h_meas_trunc : ∀ u : EuclideanSpace ℝ (Fin 2),
      Measurable fun ω ↦ ‖truncatedInvCharFun κ δ (fun k ↦ Z k ω) u‖ := fun u ↦ by
    have heq : ∀ ω : Ω, truncatedInvCharFun κ δ (fun k ↦ Z k ω) u =
        if thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹ ≤
            ‖empiricalCharFun2D (fun k ↦ Z k ω) u‖ then
          (empiricalCharFun2D (fun k ↦ Z k ω) u)⁻¹
        else
          (((thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹ : ℝ) : ℂ)⁻¹) :=
      fun ω ↦ truncatedInvCharFun_def κ δ _ u
    simp_rw [heq]
    have hp := measurable_empiricalCharFun2D_at hZ_meas u
    exact (Measurable.ite (measurableSet_le measurable_const hp.norm) hp.inv measurable_const).norm
  have hrhs_meas : Measurable (rhs Z) :=
    measurable_const.mul ((h_meas_trunc (diagVec U)).max (h_meas_trunc (antiDiagVec U)))
  let B_rhs : ℝ := κ * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
    (thresholdKappa κ δ n U * (Real.sqrt n)⁻¹)⁻¹
  have hrhs_int : IntegrableOn (rhs Z) S_Z μ := by
    refine Integrable.of_bound hrhs_meas.aestronglyMeasurable B_rhs (ae_of_all _ fun ω ↦ ?_)
    have hnorm : ∀ u : EuclideanSpace ℝ (Fin 2), u 0 = U →
        ‖truncatedInvCharFun κ δ (fun k ↦ Z k ω) u‖ ≤
          (thresholdKappa κ δ n U * (Real.sqrt n)⁻¹)⁻¹ := fun u hu0 ↦ by
      have h1 := norm_truncatedInvCharFun_le_thr_inv (fun k ↦ Z k ω) u
        (by simpa [hu0] using hthr_pos)
      rwa [hu0] at h1
    have hmax : max ‖truncatedInvCharFun κ δ (fun k ↦ Z k ω) (diagVec U)‖
        ‖truncatedInvCharFun κ δ (fun k ↦ Z k ω) (antiDiagVec U)‖ ≤
        (thresholdKappa κ δ n U * (Real.sqrt n)⁻¹)⁻¹ :=
      max_le (hnorm (diagVec U) (diagVec_apply U 0))
        (hnorm (antiDiagVec U) (antiDiagVec_apply_zero U))
    have hpref : 0 ≤ κ * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) *
        (logWeight δ U)⁻¹ := by
      have := zpow_neg_two_nonneg_whb U; have := (logWeight_pos δ U).le; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hpref (le_max_of_le_left (norm_nonneg _)))]
    exact mul_le_mul_of_nonneg_left hmax hpref
  calc ∫ ω in S, |stochasticError (fun k ↦ Y k ω) φ U| ∂μ
      = ∫ ω in S_Z, |stochasticError (fun k ↦ Y k ω) φ U| ∂μ := by rw [h_res_eq]
    _ = ∫ ω in S_Z, |stochasticError (fun k ↦ Z k ω) φ U| ∂μ := integral_congr_ae hf_ae
    _ ≤ ∫ ω in S_Z, rhs Z ω ∂μ :=
        setIntegral_mono_on hZ_int hrhs_int hS_Z_meas fun ω hω ↦
          stochastictcf_le_on_favorable hκ hn hω hU hthr
    _ = ∫ ω in S_Z, rhs Y ω ∂μ := integral_congr_ae hg_ae.symm
    _ = ∫ ω in S, rhs Y ω ∂μ := by rw [← h_res_eq]

/-! ### 2. Counterexamples for Corollary `\label{whbstocherror}` (`L606-614`) -/

private lemma norm_cexp_add_ge_abs_sin_sub (Z : ℝ) (S : ℂ) :
    |Real.sin (Z - S.arg)| ≤ ‖Complex.exp ((Z : ℂ) * Complex.I) + S‖ := by
  have h1 : Complex.exp ((Z : ℂ) * Complex.I) + S =
      (Complex.exp (((Z - S.arg : ℝ) : ℂ) * Complex.I) + (‖S‖ : ℂ)) *
        Complex.exp ((S.arg : ℂ) * Complex.I) := by
    rw [add_mul, ← Complex.exp_add, Complex.norm_mul_exp_arg_mul_I]
    congr 2; push_cast; ring
  have h2 : ‖Complex.exp ((Z : ℂ) * Complex.I) + S‖ =
      ‖Complex.exp (((Z - S.arg : ℝ) : ℂ) * Complex.I) + (‖S‖ : ℂ)‖ := by
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [h2]
  have him : (Complex.exp (((Z - S.arg : ℝ) : ℂ) * Complex.I) + (‖S‖ : ℂ)).im =
      Real.sin (Z - S.arg) := by
    rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.exp_ofReal_mul_I_im]
  rw [← him]
  exact Complex.abs_im_le_norm _

private lemma gaussianReal_prob_abs_sin_sub_lt_le {v ε α : ℝ} (hv_sqrt : 1 ≤ Real.sqrt v)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    (gaussianReal 0 v.toNNReal).real {x : ℝ | |Real.sin (x - α)| < ε} ≤ 1 / 4 := by
  let s : ℝ := Real.sqrt v
  have hs1 : 1 ≤ s := hv_sqrt
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hv_pos : 0 < v := by
    by_contra! hv_le; have : s = 0 := Real.sqrt_eq_zero_of_nonpos hv_le; linarith
  have hv_sq : s ^ 2 = v := Real.sq_sqrt hv_pos.le
  let vnn : ℝ≥0 := v.toNNReal
  have hvnn_val : (vnn : ℝ) = v := Real.coe_toNNReal v hv_pos.le
  have hvnn_ne : vnn ≠ 0 := by intro h; rw [h, NNReal.coe_zero] at hvnn_val; linarith
  let μg : Measure ℝ := gaussianReal 0 vnn
  let S₁ : Set ℝ := {x : ℝ | 4 * s ≤ |x|}
  let S₂ : Set ℝ := Set.Icc (-4 * s) (4 * s) ∩ {x : ℝ | |Real.sin (x - α)| < ε}
  have hS_sub : {x : ℝ | |Real.sin (x - α)| < ε} ⊆ S₁ ∪ S₂ := fun x hx ↦ by
    by_cases h4 : 4 * s ≤ |x|
    · exact Or.inl h4
    · refine Or.inr ⟨?_, hx⟩
      have := abs_lt.mp (not_le.mp h4)
      exact ⟨by linarith, by linarith⟩
  have hS₁_meas : MeasurableSet S₁ :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hS₁_le : μg.real S₁ ≤ 1 / 16 := by
    have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μg := by
      have hm : MemLp (id : ℝ → ℝ) 2 μg := memLp_id_gaussianReal 2
      simpa using hm.integrable_sq
    have h_var : ∫ x : ℝ, x ^ 2 ∂μg = v := by
      have h1 := variance_of_integral_eq_zero (X := (id : ℝ → ℝ)) (μ := μg)
        measurable_id.aemeasurable integral_id_gaussianReal
      rw [variance_id_gaussianReal] at h1
      change (vnn : ℝ) = ∫ x : ℝ, x ^ 2 ∂μg at h1
      linarith [hvnn_val]
    have h_mono : ∫ x in S₁, (16 * v : ℝ) ∂μg ≤ ∫ x in S₁, x ^ 2 ∂μg := by
      refine setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top μg S₁).ne))
        hsq_int.integrableOn hS₁_meas fun x hx ↦ ?_
      have h4 : (4 * s) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
      rw [mul_pow, sq_abs, hv_sq] at h4; linarith
    have h_le_int : ∫ x in S₁, x ^ 2 ∂μg ≤ ∫ x, x ^ 2 ∂μg :=
      setIntegral_le_integral hsq_int (ae_of_all _ fun x ↦ sq_nonneg x)
    rw [setIntegral_const, smul_eq_mul] at h_mono
    have hprod : μg.real S₁ * (16 * v) ≤ v := h_mono.trans (h_le_int.trans_eq h_var)
    rw [← le_div_iff₀ (by positivity : 0 < 16 * v)] at hprod
    refine hprod.trans_eq ?_; field_simp [hv_pos.ne']
  let a : ℤ := ⌈(-4 * s - α - Real.pi / 2) / Real.pi⌉
  let b : ℤ := ⌊(4 * s - α + Real.pi / 2) / Real.pi⌋
  let J : ℤ → Set ℝ := fun k ↦
    Set.Icc (α + (k : ℝ) * Real.pi - (Real.pi / 2) * ε)
      (α + (k : ℝ) * Real.pi + (Real.pi / 2) * ε)
  have hS₂_sub : S₂ ⊆ ⋃ k ∈ Finset.Icc a b, J k := fun x ⟨hxI, hx_sin⟩ ↦ by
    let k : ℤ := ⌊(x - α) / Real.pi + 1 / 2⌋
    have hk_le : (k : ℝ) ≤ (x - α) / Real.pi + 1 / 2 := Int.floor_le _
    have hk_lt : (x - α) / Real.pi + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hdist_pi : |(x - α) - (k : ℝ) * Real.pi| ≤ Real.pi / 2 := by
      have h1 : (k : ℝ) * Real.pi ≤ x - α + Real.pi / 2 := by
        have hm := mul_le_mul_of_nonneg_right hk_le Real.pi_pos.le
        rw [add_mul, div_mul_cancel₀ _ Real.pi_ne_zero] at hm
        linarith
      have h2 : x - α + Real.pi / 2 < ((k : ℝ) + 1) * Real.pi := by
        have hm := mul_lt_mul_of_pos_right hk_lt Real.pi_pos
        rw [add_mul, div_mul_cancel₀ _ Real.pi_ne_zero] at hm
        linarith
      rw [abs_le]; constructor <;> linarith
    have hjord := Real.mul_abs_le_abs_sin hdist_pi
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at hjord
    have hx_J : x ∈ J k := by
      have hdist_le : |(x - α) - (k : ℝ) * Real.pi| ≤ (Real.pi / 2) * ε := by
        have : (2 / Real.pi) * |(x - α) - (k : ℝ) * Real.pi| ≤ ε := hjord.trans hx_sin.le
        have h1 := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ Real.pi / 2)
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        rwa [← mul_assoc, show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [hpi], one_mul]
          at h1
      rw [abs_le] at hdist_le
      exact ⟨by linarith, by linarith⟩
    have ha_le : a ≤ k := Int.ceil_le.mpr (by
      rw [div_le_iff₀ Real.pi_pos]
      have hx_l := hxI.1
      have h_half : (Real.pi / 2) * ε ≤ Real.pi / 2 :=
        mul_le_of_le_one_right (half_pos Real.pi_pos).le (by linarith)
      linarith [hx_J.2])
    have hk_le_b : k ≤ b := Int.le_floor.mpr (by
      rw [le_div_iff₀ Real.pi_pos]
      have hx_r := hxI.2
      have h_half : (Real.pi / 2) * ε ≤ Real.pi / 2 :=
        mul_le_of_le_one_right (half_pos Real.pi_pos).le (by linarith)
      linarith [hx_J.1])
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨ha_le, hk_le_b⟩, hx_J⟩
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 vnn x ≤ (2 * s)⁻¹ := fun x ↦ by
    rw [gaussianPDFReal_def]
    have hsqrt_ge : 2 * s ≤ Real.sqrt (2 * Real.pi * (vnn : ℝ)) := by
      have h4 : (4 : ℝ) * s ^ 2 ≤ 2 * Real.pi * (vnn : ℝ) := by
        rw [hvnn_val, hv_sq]; nlinarith [Real.pi_gt_three]
      calc 2 * s = Real.sqrt (4 * s ^ 2) := by
            rw [show 4 * s ^ 2 = (2 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt (2 * Real.pi * (vnn : ℝ)) := Real.sqrt_le_sqrt h4
    have hexp_le : Real.exp (-(x - 0) ^ 2 / (2 * (vnn : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by rw [hvnn_val]; positivity))
    calc (Real.sqrt (2 * Real.pi * (vnn : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (vnn : ℝ)))
        ≤ (Real.sqrt (2 * Real.pi * (vnn : ℝ)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (Real.sqrt (2 * Real.pi * (vnn : ℝ)))⁻¹ := mul_one _
      _ ≤ (2 * s)⁻¹ := inv_anti₀ (by positivity) hsqrt_ge
  have hJ_le : ∀ k : ℤ, μg.real (J k) ≤ (2 * s)⁻¹ * (Real.pi * ε) := fun k ↦ by
    have hmeas_J : MeasurableSet (J k) := measurableSet_Icc
    have hlo_hi : α + (k : ℝ) * Real.pi - (Real.pi / 2) * ε ≤
        α + (k : ℝ) * Real.pi + (Real.pi / 2) * ε := by
      linarith [mul_pos (half_pos Real.pi_pos) hε_pos]
    have hμg_eq : μg (J k) = ENNReal.ofReal (∫ x in J k, gaussianPDFReal 0 vnn x) :=
      gaussianReal_apply_eq_integral 0 hvnn_ne (J k)
    have h_int_nn : 0 ≤ ∫ x in J k, gaussianPDFReal 0 vnn x :=
      setIntegral_nonneg hmeas_J fun x _ ↦ gaussianPDFReal_nonneg 0 vnn x
    have h_mono : ∫ x in J k, gaussianPDFReal 0 vnn x ≤ ∫ _ in J k, (2 * s)⁻¹ := by
      have hfin_J : volume (J k) ≠ ⊤ := by
        dsimp only [J]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      exact setIntegral_mono_on (integrable_gaussianPDFReal 0 vnn).integrableOn
        (integrableOn_const (hs := hfin_J)) hmeas_J fun x _ ↦ hpdf_le x
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hlo_hi,
      show α + (k : ℝ) * Real.pi + (Real.pi / 2) * ε -
        (α + (k : ℝ) * Real.pi - (Real.pi / 2) * ε) = Real.pi * ε by ring] at h_mono
    rw [Measure.real_def, hμg_eq, ENNReal.toReal_ofReal h_int_nn]
    exact h_mono.trans_eq (mul_comm _ _)
  have hS₂_le : μg.real S₂ ≤ 1 / 10 := by
    have h_enn : μg S₂ ≤ ∑ k ∈ Finset.Icc a b, μg (J k) :=
      (measure_mono hS₂_sub).trans (measure_biUnion_finset_le (Finset.Icc a b) J)
    have h_union : μg.real S₂ ≤ ∑ k ∈ Finset.Icc a b, μg.real (J k) := by
      rw [Measure.real_def]
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ ↦ measure_ne_top μg _)
        h_enn).trans_eq ?_
      rw [ENNReal.toReal_sum fun k _ ↦ measure_ne_top μg _]; rfl
    have h_sum_le : ∑ k ∈ Finset.Icc a b, μg.real (J k) ≤
        ((Finset.Icc a b).card : ℝ) * ((2 * s)⁻¹ * (Real.pi * ε)) :=
      (Finset.sum_le_sum fun k _ ↦ hJ_le k).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard_le : ((Finset.Icc a b).card : ℝ) ≤ 5 * s := by
      rcases lt_or_ge b a with hlt | hle
      · rw [Finset.Icc_eq_empty (not_le.mpr hlt), Finset.card_empty, Nat.cast_zero]; positivity
      · have hcard_int : ((Finset.Icc a b).card : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
          rw [Int.card_Icc]; have : (0 : ℤ) ≤ b + 1 - a := by omega
          exact_mod_cast Int.toNat_of_nonneg this
        have ha_ge : (-4 * s - α - Real.pi / 2) / Real.pi ≤ (a : ℝ) := Int.le_ceil _
        have hb_le : (b : ℝ) ≤ (4 * s - α + Real.pi / 2) / Real.pi := Int.floor_le _
        have hba_sub : (b : ℝ) - (a : ℝ) ≤ 8 * s / Real.pi + 1 := by
          have h1 := sub_le_sub hb_le ha_ge
          have h2 : (4 * s - α + Real.pi / 2) / Real.pi -
              (-4 * s - α - Real.pi / 2) / Real.pi = 8 * s / Real.pi + 1 := by
            field_simp [Real.pi_ne_zero]; ring
          linarith
        have hdiff : ((b + 1 - a : ℤ) : ℝ) ≤ 8 * s / Real.pi + 2 := by
          push_cast; linarith
        have hpi3 : 8 * s / Real.pi ≤ 8 * s / 3 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.pi_gt_three.le
        rw [hcard_int]; linarith
    calc μg.real S₂ ≤ ((Finset.Icc a b).card : ℝ) * ((2 * s)⁻¹ * (Real.pi * ε)) :=
          h_union.trans h_sum_le
      _ ≤ (5 * s) * ((2 * s)⁻¹ * (Real.pi * ε)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (5 * Real.pi / 2) * ε := by field_simp [hs_pos.ne']
      _ ≤ (5 * 4 / 2) * (1 / 100) := by
          have hpi4 := Real.pi_lt_four.le; gcongr
      _ = 1 / 10 := by norm_num
  exact (measureReal_mono hS_sub).trans ((measureReal_union_le S₁ S₂).trans (by linarith))

private lemma pi_multivariateGaussian_prob_ecf_diag_ge {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosSemidef) {n : ℕ} (hn : 1 ≤ n) {U : ℝ} (hU : 1 ≤ U * Real.sqrt (covSum A)) :
    (3 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 A).real
      {ω : Fin n → EuclideanSpace ℝ (Fin 2) |
        (1 / 100 : ℝ) / (n : ℝ) ≤ ‖empiricalCharFun2D ω (diagVec U)‖} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) A
  let μ := Measure.pi fun _ : Fin (m + 1) ↦ μ₀
  let μrest := Measure.pi fun _ : Fin m ↦ μ₀
  let v : ℝ := U ^ 2 * covSum A
  have hv_sqrt : 1 ≤ Real.sqrt v := by
    have hcov_nn : 0 ≤ covSum A := by
      have hnn := hA.dotProduct_mulVec_nonneg (diagVec 1).ofLp
      rwa [star_trivial, diagVec_quadForm_eq_covSum, one_pow, mul_one] at hnn
    have hU_nn : 0 ≤ U := by
      by_contra! hU_neg
      have : U * Real.sqrt (covSum A) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hU_neg.le (Real.sqrt_nonneg _)
      linarith
    calc 1 ≤ U * Real.sqrt (covSum A) := hU
      _ = Real.sqrt (U ^ 2) * Real.sqrt (covSum A) := by rw [Real.sqrt_sq hU_nn]
      _ = Real.sqrt v := by rw [← Real.sqrt_mul (sq_nonneg U)]
  have hcov_pos : 0 < covSum A := by
    by_contra! hc
    have hcov_nn : 0 ≤ covSum A := by
      have hnn := hA.dotProduct_mulVec_nonneg (diagVec 1).ofLp
      rwa [star_trivial, diagVec_quadForm_eq_covSum, one_pow, mul_one] at hnn
    have : covSum A = 0 := le_antisymm hc hcov_nn
    simp [this] at hU; linarith
  have hv_pos : 0 < v := by
    have hU_pos : 0 < U := by
      by_contra! hU_le
      have : U * Real.sqrt (covSum A) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hU_le (Real.sqrt_nonneg _)
      linarith
    dsimp only [v]; positivity
  let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪diagVec U, x⟫
  have hL_meas : Measurable L := (continuous_const.inner continuous_id).measurable
  have hL_law : μ₀.map L = gaussianReal 0 v.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hcf1 : charFun (μ₀.map L) t = charFun μ₀ (t • diagVec U) := by
      rw [charFun_apply, integral_map hL_meas.aemeasurable
          (by fun_prop : Continuous fun y : ℝ ↦
            Complex.exp ((⟪y, t⟫ : ℂ) * Complex.I)).aestronglyMeasurable,
        charFun_apply]
      congr 1; ext x; dsimp only [L]
      have hL_inner : ⟪⟪diagVec U, x⟫, t⟫ = t * ⟪x, diagVec U⟫ := by
        rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, real_inner_comm x (diagVec U)]
      have hR_inner : ⟪x, t • diagVec U⟫ = t * ⟪x, diagVec U⟫ := by
        rw [real_inner_comm, inner_smul_left, real_inner_comm, starRingEnd_apply, star_trivial]
      rw [hL_inner, hR_inner]
    rw [hcf1, charFun_multivariateGaussian hA, inner_zero_right, Complex.ofReal_zero, zero_mul,
      zero_sub, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      Real.coe_toNNReal v hv_pos.le]
    have hq : (t • diagVec U).ofLp ⬝ᵥ A.mulVec (t • diagVec U).ofLp = t ^ 2 * v := by
      change (t • (diagVec U).ofLp) ⬝ᵥ A.mulVec (t • (diagVec U).ofLp) = t ^ 2 * v
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, diagVec_quadForm_eq_covSum]
      dsimp only [v]; simp only [smul_eq_mul]; ring
    rw [hq]; push_cast; ring_nf
  let E : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :=
    {ω | (1 / 100 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ‖empiricalCharFun2D ω (diagVec U)‖}
  have hE_cont : Continuous (fun ω : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) ↦
      ‖empiricalCharFun2D ω (diagVec U)‖) := by
    have heq : (fun ω : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) ↦
        empiricalCharFun2D ω (diagVec U)) = fun ω ↦ ((m + 1 : ℕ) : ℂ)⁻¹ *
        ∑ j : Fin (m + 1), Complex.exp ((⟪diagVec U, ω j⟫ : ℂ) * Complex.I) :=
      funext fun ω ↦ empiricalCharFun2D_def ω (diagVec U)
    exact Continuous.norm (by rw [heq]; fun_prop)
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hE_cont.measurable
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 2)) 0
  have he_mp : MeasurePreserving e μ (μ₀.prod μrest) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₀) 0
  have hEc_meas : MeasurableSet (e.symm ⁻¹' Eᶜ) := e.symm.measurable hE_meas.compl
  have hEc_le : μ Eᶜ ≤ ENNReal.ofReal (1 / 4) := by
    have hpre : Eᶜ = e ⁻¹' (e.symm ⁻¹' Eᶜ) := by ext ω; simp
    rw [hpre, he_mp.measure_preimage hEc_meas.nullMeasurableSet,
      Measure.prod_apply_symm hEc_meas]
    have h_slice : ∀ y : Fin m → EuclideanSpace ℝ (Fin 2),
        μ₀ ((fun x ↦ (x, y)) ⁻¹' (e.symm ⁻¹' Eᶜ)) ≤ ENNReal.ofReal (1 / 4) := fun y ↦ by
      let S : ℂ := ∑ j : Fin m, Complex.exp ((⟪diagVec U, y j⟫ : ℂ) * Complex.I)
      have hsub : (fun x ↦ (x, y)) ⁻¹' (e.symm ⁻¹' Eᶜ) ⊆
          L ⁻¹' {z : ℝ | |Real.sin (z - S.arg)| < 1 / 100} := fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_le] at hx
        have he_sum : ∑ i : Fin (m + 1), Complex.exp ((⟪diagVec U, (e.symm (x, y)) i⟫ : ℂ) *
            Complex.I) = Complex.exp ((L x : ℂ) * Complex.I) + S := by
          rw [Fin.sum_univ_succ]
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq, L, S]
        have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        rw [empiricalCharFun2D_def, he_sum, norm_mul, norm_inv, Complex.norm_natCast] at hx
        have hlt : ‖Complex.exp ((L x : ℂ) * Complex.I) + S‖ < 1 / 100 := by
          have := mul_lt_mul_of_pos_left hx hm1_pos
          rwa [← mul_assoc, mul_inv_cancel₀ hm1_pos.ne', one_mul,
            mul_div_cancel₀ _ hm1_pos.ne'] at this
        exact (norm_cexp_add_ge_abs_sin_sub (L x) S).trans_lt hlt
      have hmap_le : μ₀ (L ⁻¹' {z : ℝ | |Real.sin (z - S.arg)| < 1 / 100}) ≤
          ENNReal.ofReal (1 / 4) := by
        have hm_set : MeasurableSet {z : ℝ | |Real.sin (z - S.arg)| < 1 / 100} :=
          measurableSet_lt
            (Real.continuous_sin.comp (continuous_id.sub continuous_const)).abs.measurable
            measurable_const
        rw [← Measure.map_apply hL_meas hm_set, hL_law,
          ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal
          (gaussianReal_prob_abs_sin_sub_lt_le hv_sqrt (by norm_num) le_rfl)
      exact (measure_mono hsub).trans hmap_le
    calc ∫⁻ y, μ₀ ((fun x ↦ (x, y)) ⁻¹' (e.symm ⁻¹' Eᶜ)) ∂μrest
        ≤ ∫⁻ _, ENNReal.ofReal (1 / 4) ∂μrest := lintegral_mono h_slice
      _ = ENNReal.ofReal (1 / 4) := by rw [lintegral_const, measure_univ, mul_one]
  have hEc_real : μ.real Eᶜ ≤ 1 / 4 := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hEc_le).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  rw [measureReal_compl hE_meas, probReal_univ] at hEc_real
  linarith

private lemma posSemidef_two_one : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma integrable_rpow_two_add_of_isGaussian {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsGaussian μ₀] {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ := by
  have h2γ : (0 : ℝ) < 2 + γ := by linarith
  have hmem := IsGaussian.memLp_id μ₀ (ENNReal.ofReal (2 + γ)) ENNReal.ofReal_ne_top
  have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) 1 μ₀ := by
    simpa [ENNReal.toReal_ofReal h2γ.le,
      ENNReal.div_self (ENNReal.ofReal_pos.mpr h2γ).ne' ENNReal.ofReal_ne_top]
      using hmem.norm_rpow_div (ENNReal.ofReal (2 + γ))
  exact memLp_one_iff_integrable.mp h1

private lemma inv_logWeight_le_mul_self (δ : ℝ) {U : ℝ} (hU : 1 ≤ U) :
    let m : ℕ := max 1 (Nat.ceil ((1 / 2 : ℝ) + δ))
    (logWeight δ U)⁻¹ ≤ (4 * (m : ℝ) ^ m) * U := by
  intro m
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have h12_le : (1 / 2 : ℝ) + δ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil ((1 / 2 : ℝ) + δ)))
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU
  let y : ℝ := Real.exp 1 + U
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hy_le : y ≤ 4 * U := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    dsimp only [y]; linarith
  have hlog_ge1 : 1 ≤ Real.log y := by
    simpa [abs_of_pos hU_pos, y] using one_le_log_exp_add_abs U
  have hinv_eq : (logWeight δ U)⁻¹ = (Real.log y) ^ ((1 / 2 : ℝ) + δ) := by
    rw [logWeight_def, abs_of_pos hU_pos, show -(1 / 2 : ℝ) - δ = -((1 / 2 : ℝ) + δ) by ring,
      Real.rpow_neg (by linarith)]
    simp [y]
  have hrpow_le : (Real.log y) ^ ((1 / 2 : ℝ) + δ) ≤ (Real.log y) ^ m := by
    calc (Real.log y) ^ ((1 / 2 : ℝ) + δ) ≤ (Real.log y) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge1 h12_le
      _ = (Real.log y) ^ m := Real.rpow_natCast _ m
  have hlog_le_root : Real.log y ≤ (m : ℝ) * y ^ ((1 : ℝ) / (m : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos ((1 : ℝ) / (m : ℝ)))
    rw [Real.log_rpow hy_pos] at h1
    have h2 : (1 : ℝ) / (m : ℝ) * Real.log y ≤ y ^ ((1 : ℝ) / (m : ℝ)) := by linarith
    have := mul_le_mul_of_nonneg_left h2 hm_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at this
  have hpow_le : (Real.log y) ^ m ≤ (m : ℝ) ^ m * y := by
    have h1 := pow_le_pow_left₀ (by linarith) hlog_le_root m
    rw [mul_pow, ← Real.rpow_natCast (y ^ ((1 : ℝ) / (m : ℝ))) m,
      ← Real.rpow_mul hy_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one] at h1
    exact h1
  calc (logWeight δ U)⁻¹ = (Real.log y) ^ ((1 / 2 : ℝ) + δ) := hinv_eq
    _ ≤ (Real.log y) ^ m := hrpow_le
    _ ≤ (m : ℝ) ^ m * y := hpow_le
    _ ≤ (m : ℝ) ^ m * (4 * U) := mul_le_mul_of_nonneg_left hy_le (by positivity)
    _ = (4 * (m : ℝ) ^ m) * U := by ring

private lemma whbstocherror_counterexample_of_scaled_gaussian {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosSemidef) (hQ01 : 0 < Q 0 1) {p C C' : ℝ} (hp : 0 < p) (hC : 0 < C)
    (hC' : 0 < C') (δ : ℝ) (N₀ : ℕ) (s : ℕ → ℝ) (hs_pos : ∀ n, 2 ≤ n → 0 < s n) :
    ∃ (n : ℕ) (U : ℝ), N₀ ≤ n ∧ 2 ≤ n ∧ U ≠ 0 ∧
      let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 (s n • Q)
      C' * (n : ℝ) ^ (-p) < (Measure.pi fun _ : Fin n ↦ μ₀).real {ω |
        (C / U ^ 2) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ <
          |stochasticError ω (charFun μ₀) U|} := by
  have hSymm : Q.IsSymm := Matrix.ext fun i j ↦ by simpa using hQ.isHermitian.apply i j
  have hcov_pos : 0 < covSum Q := by
    have hnn := hQ.dotProduct_mulVec_nonneg (antiDiagVec 1).ofLp
    rw [star_trivial, antiDiagVec_quadForm_eq, one_pow, mul_one] at hnn
    have h10 : Q 1 0 = Q 0 1 := by simpa using hSymm.apply 0 1
    rw [covSum_def]; linarith
  obtain ⟨n, hn_ge⟩ := exists_nat_ge (max (max N₀ 2)
    (Nat.ceil ((4 * C') ^ (1 / p)) + 1))
  have hn_N₀ : N₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn_ge)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn_ge)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h_n_tail : C' * (n : ℝ) ^ (-p) < 3 / 4 := by
    have hn_gt : (4 * C') ^ (1 / p) < (n : ℝ) := by
      have hceil : Nat.ceil ((4 * C') ^ (1 / p)) < n :=
        lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn_ge)
      exact Nat.lt_of_ceil_lt hceil
    have hnp_gt : 4 * C' < (n : ℝ) ^ p := by
      have := Real.rpow_lt_rpow (by positivity) hn_gt hp
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at this
    have h1 : C' * (n : ℝ) ^ (-p) < 1 / 4 := by
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
      linarith
    linarith
  let sn : ℝ := s n
  have hsn : 0 < sn := hs_pos n hn2
  let A : Matrix (Fin 2) (Fin 2) ℝ := sn • Q
  have hA : A.PosSemidef := hQ.smul hsn.le
  have hA_cov : covSum A = sn * covSum Q := by
    dsimp only [A]; simp only [covSum_def, Matrix.smul_apply, smul_eq_mul]; ring
  have hA_cov_pos : 0 < covSum A := by rw [hA_cov]; positivity
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) A
  let Ω := Fin n → EuclideanSpace ℝ (Fin 2)
  let μ : Measure Ω := Measure.pi fun _ : Fin n ↦ μ₀
  let m : ℕ := max 1 (Nat.ceil ((1 / 2 : ℝ) + δ))
  let K : ℝ := C * Real.sqrt ((n : ℝ) * Real.log n) * (4 * (m : ℝ) ^ m)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  let U : ℝ := 1 + (Real.sqrt (covSum A))⁻¹ +
    Real.sqrt (Real.log (100 * (n : ℝ)) / (sn * Q 0 1)) +
    (2 * K + 1) / ((n : ℝ) * sn * Q 0 1)
  have hU_ge1 : 1 ≤ U := by
    dsimp only [U]
    have := Real.sqrt_nonneg (Real.log (100 * (n : ℝ)) / (sn * Q 0 1))
    linarith [inv_pos.mpr (Real.sqrt_pos.mpr hA_cov_pos),
      show 0 ≤ (2 * K + 1) / ((n : ℝ) * sn * Q 0 1) by positivity]
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU_ge1
  have hU_cov : 1 ≤ U * Real.sqrt (covSum A) := by
    have hge : (Real.sqrt (covSum A))⁻¹ ≤ U := by
      dsimp only [U]
      have := Real.sqrt_nonneg (Real.log (100 * (n : ℝ)) / (sn * Q 0 1))
      linarith [show 0 ≤ (2 * K + 1) / ((n : ℝ) * sn * Q 0 1) by positivity]
    calc 1 = (Real.sqrt (covSum A))⁻¹ * Real.sqrt (covSum A) :=
          (inv_mul_cancel₀ (Real.sqrt_pos.mpr hA_cov_pos).ne').symm
      _ ≤ U * Real.sqrt (covSum A) := mul_le_mul_of_nonneg_right hge (Real.sqrt_nonneg _)
  have hlog_nn : 0 ≤ Real.log (100 * (n : ℝ)) := by
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    exact Real.log_nonneg (by linarith)
  have hlog_le_U : Real.log (100 * (n : ℝ)) ≤ sn * Q 0 1 * U ^ 2 := by
    have hge : Real.sqrt (Real.log (100 * (n : ℝ)) / (sn * Q 0 1)) ≤ U := by
      dsimp only [U]; linarith [inv_pos.mpr (Real.sqrt_pos.mpr hA_cov_pos),
        show 0 ≤ (2 * K + 1) / ((n : ℝ) * sn * Q 0 1) by positivity]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    rw [Real.sq_sqrt (div_nonneg hlog_nn (by positivity))] at hsq
    rwa [div_le_iff₀ (by positivity : 0 < sn * Q 0 1), mul_comm _ (sn * Q 0 1)] at hsq
  have hK_div_lt : K / U < (n : ℝ) * sn * Q 0 1 / 2 := by
    have hge : (2 * K + 1) / ((n : ℝ) * sn * Q 0 1) ≤ U := by
      dsimp only [U]; have := Real.sqrt_nonneg (Real.log (100 * (n : ℝ)) / (sn * Q 0 1))
      linarith [inv_pos.mpr (Real.sqrt_pos.mpr hA_cov_pos)]
    have hdiv := div_le_div_of_nonneg_left hK_nn
      (by positivity : 0 < (2 * K + 1) / ((n : ℝ) * sn * Q 0 1)) hge
    calc K / U ≤ K / ((2 * K + 1) / ((n : ℝ) * sn * Q 0 1)) := hdiv
      _ = (K / (2 * K + 1)) * ((n : ℝ) * sn * Q 0 1) := by rw [div_div_eq_mul_div]; ring
      _ < (1 / 2 : ℝ) * ((n : ℝ) * sn * Q 0 1) := by
          refine mul_lt_mul_of_pos_right ?_ (by positivity)
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      _ = (n : ℝ) * sn * Q 0 1 / 2 := by ring
  have hrhs_lt : (C / U ^ 2) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ <
      (n : ℝ) * sn * Q 0 1 / 2 := by
    have hw := inv_logWeight_le_mul_self δ hU_ge1
    calc (C / U ^ 2) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹
        ≤ (C / U ^ 2) * Real.sqrt ((n : ℝ) * Real.log n) * ((4 * (m : ℝ) ^ m) * U) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = K / U := by dsimp only [K]; field_simp [hU_pos.ne']
      _ < (n : ℝ) * sn * Q 0 1 / 2 := hK_div_lt
  have hcf_log_ratio :
      Real.log ‖charFun μ₀ (antiDiagVec U) / charFun μ₀ (diagVec U)‖ =
        2 * sn * Q 0 1 * U ^ 2 := by
    rw [norm_div, charFun_multivariateGaussian hA, charFun_multivariateGaussian hA,
      Complex.norm_exp, Complex.norm_exp]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
      Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
    rw [← Real.exp_sub, Real.log_exp]
    have hq_sub : (diagVec U).ofLp ⬝ᵥ A.mulVec (diagVec U).ofLp -
        (antiDiagVec U).ofLp ⬝ᵥ A.mulVec (antiDiagVec U).ofLp =
        4 * sn * Q 0 1 * U ^ 2 := by
      change (diagVec U).ofLp ⬝ᵥ (sn • Q).mulVec (diagVec U).ofLp -
        (antiDiagVec U).ofLp ⬝ᵥ (sn • Q).mulVec (antiDiagVec U).ofLp = 4 * sn * Q 0 1 * U ^ 2
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_sub,
        diagVec_sub_antiDiagVec_quadForm hSymm U]
      ring
    linarith
  let E : Set Ω := {ω | (1 / 100 : ℝ) / (n : ℝ) ≤ ‖empiricalCharFun2D ω (diagVec U)‖}
  have hE_ge : (3 / 4 : ℝ) ≤ μ.real E := pi_multivariateGaussian_prob_ecf_diag_ge hA hn1 hU_cov
  have hE_sub : E ⊆ {ω | (C / U ^ 2) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ <
      |stochasticError ω (charFun μ₀) U|} := fun ω hω ↦ by
    have hpD_ge : (1 / 100 : ℝ) / (n : ℝ) ≤ ‖empiricalCharFun2D ω (diagVec U)‖ := hω
    have hpD_pos : 0 < ‖empiricalCharFun2D ω (diagVec U)‖ :=
      lt_of_lt_of_le (by positivity) hpD_ge
    have hpD_ne : empiricalCharFun2D ω (diagVec U) ≠ 0 := norm_pos_iff.mp hpD_pos
    have hinner_ge : sn * Q 0 1 * U ^ 2 ≤
        Real.log ‖charFun μ₀ (antiDiagVec U) / charFun μ₀ (diagVec U)‖ -
          if empiricalCharFun2D ω (antiDiagVec U) ≠ 0 ∧
              empiricalCharFun2D ω (diagVec U) ≠ 0 then
            Real.log ‖empiricalCharFun2D ω (antiDiagVec U) /
              empiricalCharFun2D ω (diagVec U)‖
          else 0 := by
      rw [hcf_log_ratio]
      by_cases hpA : empiricalCharFun2D ω (antiDiagVec U) = 0
      · simp only [hpA, ne_eq, not_true_eq_false, false_and, ↓reduceIte, sub_zero]
        nlinarith [sq_nonneg U]
      · simp only [ne_eq, hpA, not_false_eq_true, hpD_ne, and_self, ↓reduceIte]
        have hratio_pos :
            0 < ‖empiricalCharFun2D ω (antiDiagVec U) / empiricalCharFun2D ω (diagVec U)‖ := by
          rw [norm_div]; exact div_pos (norm_pos_iff.mpr hpA) hpD_pos
        have hratio_le :
            ‖empiricalCharFun2D ω (antiDiagVec U) / empiricalCharFun2D ω (diagVec U)‖ ≤
              100 * (n : ℝ) := by
          rw [norm_div, div_le_iff₀ hpD_pos]
          calc ‖empiricalCharFun2D ω (antiDiagVec U)‖ ≤ 1 := norm_empiricalCharFun2D_le_one _ _
            _ = (100 * (n : ℝ)) * ((1 / 100 : ℝ) / (n : ℝ)) := by field_simp [hn_pos.ne']
            _ ≤ (100 * (n : ℝ)) * ‖empiricalCharFun2D ω (diagVec U)‖ :=
                mul_le_mul_of_nonneg_left hpD_ge (by positivity)
        have hlog_le :
            Real.log ‖empiricalCharFun2D ω (antiDiagVec U) / empiricalCharFun2D ω (diagVec U)‖ ≤
              Real.log (100 * (n : ℝ)) :=
          Real.log_le_log hratio_pos hratio_le
        linarith
    have hsto_ge : (n : ℝ) * sn * Q 0 1 / 2 ≤ |stochasticError ω (charFun μ₀) U| := by
      rw [stochasticError_def]; dsimp only
      have hprod_ge := mul_le_mul_of_nonneg_left hinner_ge
        (by positivity : 0 ≤ (n : ℝ) / (2 * U ^ 2))
      have hmul_eq : ((n : ℝ) / (2 * U ^ 2)) * (sn * Q 0 1 * U ^ 2) =
          (n : ℝ) * sn * Q 0 1 / 2 := by
        field_simp [hU_pos.ne']
      rw [hmul_eq] at hprod_ge
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (n : ℝ) / (2 * U ^ 2)),
        abs_of_nonneg (le_trans (by positivity) hinner_ge)]
      exact hprod_ge
    exact hrhs_lt.trans_le hsto_ge
  exact ⟨n, U, hn_N₀, hn2, hU_pos.ne', h_n_tail.trans_le (hE_ge.trans (measureReal_mono hE_sub))⟩

private lemma whbstocherror_gaussian_witness {p C C' : ℝ} (δ : ℝ) {γ : ℝ} (hp : 0 < p)
    (hC : 0 < C) (hC' : 0 < C') (hγ : 0 < γ) (N₀ : ℕ) :
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 !![2, 1; 1, 2]
    IsProbabilityMeasure μ₀ ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ ∧
      ∃ (n : ℕ) (U : ℝ), N₀ ≤ n ∧ 2 ≤ n ∧ U ≠ 0 ∧
        let Ω := Fin n → EuclideanSpace ℝ (Fin 2)
        let μ : Measure Ω := Measure.pi fun _ : Fin n ↦ μ₀
        let Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ ω j
        C' * (n : ℝ) ^ (-p) < μ.real {ω |
          (C / U ^ 2) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ <
            |stochasticError (fun k ↦ Y k ω) (charFun μ₀) U|} := by
  refine ⟨inferInstance, integrable_rpow_two_add_of_isGaussian hγ, ?_⟩
  obtain ⟨n, U, hn_N₀, hn2, hU, hgt⟩ := whbstocherror_counterexample_of_scaled_gaussian
    posSemidef_two_one (by norm_num) hp hC hC' δ N₀ (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
  exact ⟨n, U, hn_N₀, hn2, hU, by simpa using hgt⟩

/-- Literal counterexample to Corollary `\label{whbstocherror}` (`L606-614`) for a fixed
`(2 + γ)`-integrable bivariate Gaussian law `μ₀ = multivariateGaussian 0 !![2, 1; 1, 2]`:
without the threshold hypothesis `thresholdKappa ≤ min ‖φ u‖ ‖φ ũ‖` and the
`max(‖φ u‖⁻¹, ‖φ ũ‖⁻¹)` factor, for every `p, C, C', δ > 0` and every `N₀` there exist
`n ≥ max N₀ 2` and `U ≠ 0` such that `ℙ[|H_n(U)| > C U⁻² √(n log n) w(U)⁻¹] > C' n^{-p}`
(and in particular the universally quantified literal corollary fails). -/
theorem whbstocherror_literal_counterexample :
    (∀ {p C C' δ γ : ℝ}, 0 < p → 0 < C → 0 < C' → 0 < δ → 0 < γ → ∀ N₀ : ℕ,
      let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 !![2, 1; 1, 2]
      IsProbabilityMeasure μ₀ ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ ∧
        ∃ (n : ℕ) (U : ℝ), N₀ ≤ n ∧ 2 ≤ n ∧ U ≠ 0 ∧
          let Ω := Fin n → EuclideanSpace ℝ (Fin 2)
          let μ : Measure Ω := Measure.pi fun _ : Fin n ↦ μ₀
          let Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ ω j
          C' * (n : ℝ) ^ (-p) < μ.real {ω |
            (C / U ^ 2) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ <
              |stochasticError (fun k ↦ Y k ω) (charFun μ₀) U|}) ∧
    ¬ (∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₀]
      {γ : ℝ}, 0 < γ → Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ →
      ∀ {δ p β κ : ℝ}, 0 < δ → 1 / 2 < p → 0 < β → 4 * (Real.sqrt (32 * p) + β) ≤ κ →
        ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ),
          ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
            {n : ℕ}, 2 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
              iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) → ∀ U : ℝ, U ≠ 0 →
                μ.real {ω |
                  (C / U ^ 2) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ <
                    |stochasticError (fun k ↦ Y k ω) (charFun μ₀) U|} ≤ C' * (n : ℝ) ^ (-p)) := by
  refine ⟨fun {p C C' δ γ} hp hC hC' _ hγ N₀ ↦
    whbstocherror_gaussian_witness δ hp hC hC' hγ N₀, fun h ↦ ?_⟩
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 !![2, 1; 1, 2]
  let κ : ℝ := 4 * (Real.sqrt (32 * 1) + 1)
  obtain ⟨C, hC, C', hC', hbd⟩ := h μ₀ zero_lt_one
    (integrable_rpow_two_add_of_isGaussian zero_lt_one)
    (δ := 1) (p := 1) (β := 1) (κ := κ) zero_lt_one (by norm_num) zero_lt_one le_rfl
  obtain ⟨_, _, n, U, _, hn2, hU, hlt⟩ :=
    whbstocherror_gaussian_witness 1 zero_lt_one hC hC' zero_lt_one 2
  have hle := hbd hn2 (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩) U hU
  exact absurd (hlt.trans_le hle) (lt_irrefl _)

/-- Literal counterexample to Corollary `\label{whbstocherror}` (`L606-614`) in the actual
high-frequency Lévy setting `τ = LevyTriplet.gaussian 0 !![2, 1; 1, 2] hQ ∈ InLevyCoJumpClass 4 1 τ`
with increment law `μ₀ = levyKhintchineSemigroup τ (1 / n)`. -/
theorem whbstocherror_levy_literal_counterexample :
    ∃ (τ : LevyTriplet 2), InLevyCoJumpClass 4 1 τ ∧ 0 < covSum τ.cov ∧
      ∀ {p C C' δ : ℝ}, 0 < p → 0 < C → 0 < C' → 0 < δ → ∀ N₀ : ℕ,
        ∃ (n : ℕ) (U : ℝ), N₀ ≤ n ∧ 2 ≤ n ∧ U ≠ 0 ∧
          let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
            levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal
          let Ω := Fin n → EuclideanSpace ℝ (Fin 2)
          let μ : Measure Ω := Measure.pi fun _ : Fin n ↦ μ₀
          let Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ ω j
          C' * (n : ℝ) ^ (-p) < μ.real {ω |
            (C / U ^ 2) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ <
              |stochasticError (fun k ↦ Y k ω) (charFun μ₀) U|} := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let τ : LevyTriplet 2 := LevyTriplet.gaussian 0 Q posSemidef_two_one
  have hQ_inf : covRowInfNorm Q < 4 := by
    rw [covRowInfNorm_def]
    have h0 : |Q 0 0 + Q 0 1| = 3 := by dsimp only [Q]; norm_num
    have h1 : |Q 1 0 + Q 1 1| = 3 := by dsimp only [Q]; norm_num
    rw [h0, h1]; norm_num
  refine ⟨τ, inLevyCoJumpClass_gaussian posSemidef_two_one (by norm_num) zero_le_one (by norm_num)
    hQ_inf, by simp [τ, Q, covSum_def]; norm_num, fun {p C C' δ} hp hC hC' _ N₀ ↦ ?_⟩
  obtain ⟨n, U, hn_N₀, hn2, hU, hgt⟩ := whbstocherror_counterexample_of_scaled_gaussian
    posSemidef_two_one (by norm_num) hp hC hC' δ N₀ (fun n ↦ 1 / (n : ℝ))
    (fun n hn ↦ one_div_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have hsem : levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal =
      multivariateGaussian 0 ((1 / (n : ℝ)) • Q) := by
    dsimp only [τ]
    rw [levyKhintchineSemigroup_gaussian 0 Q posSemidef_two_one (1 / (n : ℝ)).toNNReal,
      Real.coe_toNNReal _ (by positivity), smul_zero]
  exact ⟨n, U, hn_N₀, hn2, hU, by simpa only [hsem] using hgt⟩

/-! ### 3. Repaired High-Probability Bounds for Corollary `\label{whbstocherror}` -/

/-- Repaired Corollary `\label{whbstocherror}` (`L606-614`) with constant `C` uniform over all
laws satisfying `∫ ‖x‖² ∂μ₀ ≤ M₂`: whenever `U ≠ 0` and `thresholdKappa ≤ min ‖φ u‖ ‖φ ũ‖`,
`ℙ[|H_n(U)| > (κ/2) U⁻² √(n log n) w(U)⁻¹ max(‖φ u‖⁻¹, ‖φ ũ‖⁻¹)] ≤ C n^{-p}`. -/
theorem cor_whbstocherror_repaired_of_moment_le {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂)
    {δ p β κ : ℝ} (hδ : 0 < δ) (hp : 1 / 2 ≤ p) (hβ : 0 < β)
    (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C > (0 : ℝ), ∀ {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀],
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₀ →
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ∂μ₀ ≤ M₂) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {n : ℕ}, 2 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
        iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        ∀ {U : ℝ}, U ≠ 0 →
          thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ ≤
            min ‖charFun μ₀ (diagVec U)‖ ‖charFun μ₀ (antiDiagVec U)‖ →
          μ.real {ω |
            (κ / 2) * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
              max (‖charFun μ₀ (diagVec U)‖⁻¹) (‖charFun μ₀ (antiDiagVec U)‖⁻¹) <
            |stochasticError (fun k ↦ Y k ω) (charFun μ₀) U|} ≤ C * (n : ℝ) ^ (-p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hsqrt_pos : 0 < Real.sqrt (32 * p) := Real.sqrt_pos.mpr (by positivity)
  have hκ_pos : 0 < κ := by linarith
  obtain ⟨C, hC_pos, hbd⟩ := lemma_set_inter_of_moment_le hM₂_nn hδ hp hβ hκ
  refine ⟨C, hC_pos, fun {μ₀} _ hsq hM₂ {Ω} _ μ _ n hn Y hY_indep hY_law U hU hthr ↦ ?_⟩
  refine (measureReal_mono ?_).trans (hbd hsq hM₂ (by omega) hY_indep hY_law)
  intro ω hgt hfav
  exact absurd (stochasticError_abs_le_on_favorable hκ_pos hn hfav hU hthr).2.2.2
    (not_le.mpr hgt)

/-- Repaired Corollary `\label{whbstocherror}` (`L606-614`) for a fixed `(2 + γ)`-integrable
law `μ₀`: on the threshold-large locus `thresholdKappa ≤ min ‖φ u‖ ‖φ ũ‖`,
`ℙ[|H_n(U)| > (κ/2) U⁻² √(n log n) w(U)⁻¹ max(‖φ u‖⁻¹, ‖φ ũ‖⁻¹)] ≤ C n^{-p}`. -/
theorem cor_whbstocherror_repaired {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ p β κ : ℝ} (hδ : 0 < δ) (hp : 1 / 2 ≤ p) (hβ : 0 < β)
    (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 2 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
      ∀ {U : ℝ}, U ≠ 0 →
        thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ ≤
          min ‖charFun μ₀ (diagVec U)‖ ‖charFun μ₀ (antiDiagVec U)‖ →
        μ.real {ω |
          (κ / 2) * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
            max (‖charFun μ₀ (diagVec U)‖⁻¹) (‖charFun μ₀ (antiDiagVec U)‖⁻¹) <
          |stochasticError (fun k ↦ Y k ω) (charFun μ₀) U|} ≤ C * (n : ℝ) ^ (-p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hsqrt_pos : 0 < Real.sqrt (32 * p) := Real.sqrt_pos.mpr (by positivity)
  have hκ_pos : 0 < κ := by linarith
  obtain ⟨C, hC_pos, hbd⟩ := lemma_set_inter hγ hInt hδ hp hβ hκ
  refine ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law U hU hthr ↦ ?_⟩
  refine (measureReal_mono ?_).trans (hbd (by omega) hY_indep hY_law)
  intro ω hgt hfav
  exact absurd (stochasticError_abs_le_on_favorable hκ_pos hn hfav hU hthr).2.2.2
    (not_le.mpr hgt)

/-- Repaired data-dependent Corollary `\label{whbstocherror}` / `\label{stochastictcf}`:
`ℙ[|H_n(U)| > κ U⁻² √(n log n) w(U)⁻¹ max(‖1/φ̃_n(u)‖, ‖1/φ̃_n(ũ)‖)] ≤ C n^{-p}` whenever
`thresholdKappa ≤ min ‖φ u‖ ‖φ ũ‖`. -/
theorem cor_whbstocherror_tcf_repaired {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ p β κ : ℝ} (hδ : 0 < δ) (hp : 1 / 2 ≤ p) (hβ : 0 < β)
    (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 2 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
      ∀ {U : ℝ}, U ≠ 0 →
        thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ ≤
          min ‖charFun μ₀ (diagVec U)‖ ‖charFun μ₀ (antiDiagVec U)‖ →
        μ.real {ω |
          κ * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
            max ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖
              ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U)‖ <
          |stochasticError (fun k ↦ Y k ω) (charFun μ₀) U|} ≤ C * (n : ℝ) ^ (-p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hsqrt_pos : 0 < Real.sqrt (32 * p) := Real.sqrt_pos.mpr (by positivity)
  have hκ_pos : 0 < κ := by linarith
  obtain ⟨C, hC_pos, hbd⟩ := lemma_set_inter hγ hInt hδ hp hβ hκ
  refine ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law U hU hthr ↦ ?_⟩
  refine (measureReal_mono ?_).trans (hbd (by omega) hY_indep hY_law)
  intro ω hgt hfav
  exact absurd (stochastictcf_le_on_favorable hκ_pos hn hfav hU hthr) (not_le.mpr hgt)

end Papers.arxiv_2011_12697
