module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, "One-Bit Compressed Sensing via
   One-Shot Hard Thresholding", arXiv:2007.03641 (v1), https://arxiv.org/abs/2007.03641v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03641.MainResults
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Norm Estimation Extension (Section 4.2, Theorem 4.5)

This module formalizes Section 4.2 of Jie Shen,
*One-Bit Compressed Sensing via One-Shot Hard Thresholding* (`arXiv:2007.03641v1`):

1. **Augmented Gaussian law and model reduction (`hasLaw_appendCoord_div`,
   `signOne_inner_augmentedSignal`, `generalOneBitModel_normSign`)**: under (A2) and (A4),
   $a_i' = (a_i; b_i / R) \sim N(0, I_{d+1})$ and Model (4.2) reduces to the noiseless 1-bit model
   in $\mathbb{R}^{d+1}$ for the unit $(s+1)$-sparse signal $\bar{x}'$.
2. **Unconditional boundary branch $t_0 = 0$ (`norm_estimation_t0_eq_zero_unconditional`)**: holds
   for all $n \ge 1$ without any sample-size threshold.
3. **Repaired Theorem 4.5 (`norm_estimation_repaired`, `norm_estimation_repaired_unnormalized`,
   `norm_estimation_sign_model`, `exists_norm_estimation_sign_model`)**: adds the explicit
   sample-size threshold $(4 c_\infty / \lambda)\sqrt{k \log d / n} \le 1 / (2\sqrt{2})$ required
   for the $t_0 \neq 0$ branch.
4. **Counterexample to the literal statement (`counterexample_theorem_norm_literal`)**: proves that
   omitting a sample-size condition causes the literal statement of Theorem 4.5 to fail for every
   constant $C \in \mathbb{R}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2007_03641

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

/-! ### 1. Augmented Gaussian Law and Reduction of Model (4.2) -/

private lemma measurable_appendCoord_pair {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ appendCoord p.1 p.2) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ appendCoord p.1 p.2) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ appendCoord p.1 p.2) =
        (WithLp.toLp 2) ∘ fun p j ↦ Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp p.1) p.2 j := by
      ext p j; rw [appendCoord_def]; rfl
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    refine Fin.lastCases ?_ ?_ j
    · simpa only [Fin.snoc_last] using continuous_snd
    · intro i
      have h : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp p.1) p.2 i.castSucc) =
          (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ∘ Prod.fst := by
        ext p; simp [Fin.snoc_castSucc]
      rw [h]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst
  exact hcont.measurable

private lemma measurable_initCoords {d : ℕ} :
    Measurable (initCoords (d := d)) := by
  have hcont : Continuous (initCoords (d := d)) := by
    rw [funext initCoords_def]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) j.castSucc)
  exact hcont.measurable

private lemma measureReal_le_of_ae_imp' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E G : Set Ω} {P : Ω → Prop}
    (hP : ∀ᵐ ω ∂μ, P ω) (hsub : ∀ ω, ω ∈ E → P ω → ω ∈ G) :
    μ.real E ≤ μ.real G := by
  have hle_ae : E ≤ᵐ[μ] G := by
    filter_upwards [hP] with ω hωP hωE
    exact hsub ω hωE hωP
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle_ae)

/-- Appending an independent $N(0, R^2)$ scalar normalized by $R > 0$ to a standard Gaussian
vector $a \sim N(0, I_d)$ yields a standard Gaussian vector $(a; b/R) \sim N(0, I_{d+1})$. -/
theorem hasLaw_appendCoord_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {a : Ω → EuclideanSpace ℝ (Fin d)} {b : Ω → ℝ}
    {R : ℝ} (hR : 0 < R)
    (ha : HasLaw a (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (hb : HasLaw b (gaussianReal 0 (⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0)) μ)
    (hind : IndepFun a b μ) :
    HasLaw (fun ω ↦ appendCoord (a ω) (b ω / R))
      (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) μ := by
  have hb_div : HasLaw (fun ω ↦ b ω / R) (gaussianReal 0 1) μ := by
    have hmul := gaussianReal_const_mul hb R⁻¹
    have hfun : (fun ω ↦ R⁻¹ * b ω) = fun ω ↦ b ω / R := by ext ω; ring
    rw [hfun] at hmul
    convert hmul using 2
    · ring
    · ext
      change (1 : ℝ) = R⁻¹ ^ 2 * R ^ 2
      field_simp [hR.ne']
  have hind_div : IndepFun a (fun ω ↦ b ω / R) μ :=
    hind.comp measurable_id (measurable_id.div_const R)
  let a' : Ω → EuclideanSpace ℝ (Fin (d + 1)) := fun ω ↦ appendCoord (a ω) (b ω / R)
  have ha'_meas : AEMeasurable a' μ :=
    measurable_appendCoord_pair.comp_aemeasurable (ha.aemeasurable.prodMk hb_div.aemeasurable)
  refine ⟨ha'_meas, ?_⟩
  have : IsFiniteMeasure (μ.map a') := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFunDual ?_
  ext L
  let u : EuclideanSpace ℝ (Fin (d + 1)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm L
  have hL_apply : ∀ v : EuclideanSpace ℝ (Fin (d + 1)), L v = ⟪v, u⟫ := fun v ↦ by
    have h := InnerProductSpace.toDual_symm_apply (x := v) (y := L)
    rw [real_inner_comm]
    exact h.symm
  have hL_norm : ‖L‖ = ‖u‖ := by
    simp [u]
  let u0 : EuclideanSpace ℝ (Fin d) := initCoords u
  let t : ℝ := u (Fin.last d)
  have hu_eq : u = appendCoord u0 t := (appendCoord_initCoords_last u).symm
  have hu_norm_sq : ‖u‖ ^ 2 = ‖u0‖ ^ 2 + t ^ 2 := by
    conv_lhs => rw [hu_eq]
    exact norm_sq_appendCoord u0 t
  let X : Ω → ℝ := fun ω ↦ ⟪a ω, u0⟫
  let Y : Ω → ℝ := fun ω ↦ t * (b ω / R)
  have hX_law : HasLaw X (gaussianReal 0 (‖u0‖₊ ^ 2)) μ := hasLaw_inner_stdGaussian ha u0
  have hY_law : HasLaw Y (gaussianReal 0 (‖t‖₊ ^ 2)) μ := by
    have hmul := gaussianReal_const_mul hb_div t
    convert hmul using 2
    · ring
    · ext
      change ‖t‖ ^ 2 = t ^ 2 * 1
      simp
  have hXY_ind : IndepFun X Y μ :=
    hind_div.comp
      (continuous_inner.measurable.comp (measurable_id.prodMk measurable_const))
      (measurable_const_mul t)
  have hL_a' : L ∘ a' = X + Y := by
    ext ω
    simp only [Function.comp_def, Pi.add_apply, a', X, Y, hL_apply]
    conv_lhs => rw [hu_eq]
    rw [inner_appendCoord]
    ring
  have hcf_map : charFunDual (μ.map a') L = charFun (μ.map (X + Y)) 1 := by
    have h1 := charFun_map_eq_charFunDual_smul (μ := μ.map a') L 1
    rw [one_smul, AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable
      ha'_meas, hL_a'] at h1
    exact h1.symm
  rw [hcf_map, hXY_ind.charFun_map_add_eq_mul hX_law.aemeasurable hY_law.aemeasurable,
    Pi.mul_apply, hX_law.map_eq, hY_law.map_eq, charFun_gaussianReal, charFun_gaussianReal,
    charFunDual_stdGaussian, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_one, one_pow,
    mul_one, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, hL_norm]
  have hnorm_c : (‖u‖ : ℂ) ^ 2 = (‖u0‖ : ℂ) ^ 2 + (t : ℂ) ^ 2 := by
    exact_mod_cast hu_norm_sq
  have habs_t : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    norm_cast
    exact sq_abs t
  rw [hnorm_c]
  push_cast
  rw [habs_t]
  ring

/-- Sign equivalence between Model (4.2) $y_i = \mathrm{sign}(\langle a_i, \bar{x} \rangle + b_i)$
and the augmented unit-norm model $y_i = \mathrm{sign}(\langle a_i', \bar{x}' \rangle)$ with
$a_i' = (a_i; b_i / R)$ and $\bar{x}' = (\bar{x}; R) / \sqrt{\|\bar{x}\|_2^2 + R^2}$. -/
lemma signOne_inner_augmentedSignal {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (xbar : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    signOne (⟪a, xbar⟫ + b) = signOne ⟪appendCoord a (b / R), augmentedSignal xbar R⟫ := by
  have hpos : 0 < Real.sqrt (‖xbar‖ ^ 2 + R ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [augmentedSignal_def, inner_smul_right, inner_appendCoord, div_mul_cancel₀ b hR.ne',
    signOne_mul_pos (inv_pos.mpr hpos)]

/-- Reduction of the dithered 1-bit norm-estimation model $y_i = \mathrm{sign}(\langle a_i,
\bar{x} \rangle + b_i)$ under (A2)+(A4) to `GeneralOneBitModel` in $\mathbb{R}^{d+1}$ for the
augmented unit signal $\bar{x}'$. -/
theorem generalOneBitModel_normSign {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} (hn : 1 ≤ n)
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {b : Fin n → Ω → ℝ}
    {xbar : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (ha_meas : ∀ i, Measurable (a i)) (hb_meas : ∀ i, Measurable (b i))
    (ha_law : ∀ i, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (hb_law : ∀ i, HasLaw (b i) (gaussianReal 0 (⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0)) μ)
    (hab_ind : ∀ i, IndepFun (a i) (b i) μ)
    (hind_pairs : iIndepFun (fun i ω ↦ (a i ω, b i ω)) μ) :
    GeneralOneBitModel μ (fun i ω ↦ appendCoord (a i ω) (b i ω / R))
      (fun i ω ↦ signOne (⟪a i ω, xbar⟫ + b i ω)) (fun _ ↦ signOne)
      (augmentedSignal xbar R) := by
  have ha'_meas : ∀ i, Measurable (fun ω ↦ appendCoord (a i ω) (b i ω / R)) := fun i ↦
    measurable_appendCoord_pair.comp ((ha_meas i).prodMk ((hb_meas i).div_const R))
  have ha'_law : ∀ i, HasLaw (fun ω ↦ appendCoord (a i ω) (b i ω / R))
      (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) μ := fun i ↦
    hasLaw_appendCoord_div hR (ha_law i) (hb_law i) (hab_ind i)
  have hmap_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      appendCoord p.1 (p.2 / R)) :=
    measurable_appendCoord_pair.comp (measurable_fst.prodMk (measurable_snd.div_const R))
  have ha'_ind : iIndepFun (fun i ω ↦ appendCoord (a i ω) (b i ω / R)) μ :=
    hind_pairs.comp (fun _ p ↦ appendCoord p.1 (p.2 / R)) (fun _ ↦ hmap_meas)
  exact generalOneBitModel_noiseless ha'_meas ha'_law ha'_ind
    (fun i ω ↦ signOne_inner_augmentedSignal (a i ω) (b i ω) xbar hR) hn

/-! ### 2. Unconditional $t_0 = 0$ Branch and Repaired Theorem 4.5 -/

/-- Absolute constant in the repaired norm-estimation error bound. -/
noncomputable def cNorm : ℝ := 16 * cInfNorm

lemma cNorm_def : cNorm = 16 * cInfNorm := by rfl

lemma cNorm_pos : 0 < cNorm := by
  rw [cNorm_def]
  exact mul_pos (by norm_num) cInfNorm_pos

private lemma log_succ_le_two_mul_log {d : ℕ} (hd : 2 ≤ d) :
    Real.log ((d + 1 : ℕ) : ℝ) ≤ 2 * Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_two : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hle : ((d + 1 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
    push_cast
    nlinarith
  calc Real.log ((d + 1 : ℕ) : ℝ)
      ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
    _ = 2 * Real.log (d : ℝ) := by rw [Real.log_pow]; norm_num

private lemma augmented_delta_bound {n d k : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) :
    (2 * Real.sqrt (2 * (k : ℝ)) / lam) *
        (cInfNorm * Real.sqrt (Real.log ((d + 1 : ℕ) : ℝ) / n)) ≤
      (4 * cInfNorm / lam) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hlog_le : Real.log ((d + 1 : ℕ) : ℝ) / n ≤ 2 * Real.log (d : ℝ) / n :=
    div_le_div_of_nonneg_right (log_succ_le_two_mul_log hd) hn_pos.le
  have hsqrt_le :
      Real.sqrt (Real.log ((d + 1 : ℕ) : ℝ) / n) ≤ Real.sqrt (2 * Real.log (d : ℝ) / n) :=
    Real.sqrt_le_sqrt hlog_le
  have hcoef : 0 ≤ (2 * Real.sqrt (2 * (k : ℝ)) / lam) * cInfNorm :=
    mul_nonneg (div_nonneg (by positivity) hlam.le) cInfNorm_pos.le
  calc (2 * Real.sqrt (2 * (k : ℝ)) / lam) *
          (cInfNorm * Real.sqrt (Real.log ((d + 1 : ℕ) : ℝ) / n))
      = (2 * Real.sqrt (2 * (k : ℝ)) / lam) * cInfNorm *
          Real.sqrt (Real.log ((d + 1 : ℕ) : ℝ) / n) := by ring
    _ ≤ (2 * Real.sqrt (2 * (k : ℝ)) / lam) * cInfNorm *
          Real.sqrt (2 * Real.log (d : ℝ) / n) :=
        mul_le_mul_of_nonneg_left hsqrt_le hcoef
    _ = (4 * cInfNorm / lam) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (k : ℝ),
          mul_div_assoc (2 : ℝ) (Real.log (d : ℝ)) (n : ℝ),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_div_assoc (k : ℝ) (Real.log (d : ℝ)) (n : ℝ),
          Real.sqrt_mul hk_nn]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc (2 * (Real.sqrt 2 * Real.sqrt (k : ℝ)) / lam) * cInfNorm *
              (Real.sqrt 2 * Real.sqrt (Real.log (d : ℝ) / n))
            = (2 * (Real.sqrt 2 * Real.sqrt 2) * cInfNorm / lam) *
                (Real.sqrt (k : ℝ) * Real.sqrt (Real.log (d : ℝ) / n)) := by ring
          _ = (4 * cInfNorm / lam) * (Real.sqrt (k : ℝ) * Real.sqrt (Real.log (d : ℝ) / n)) := by
              rw [h2]; ring

private lemma norm_estimation_ae_error_prob {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a' : Fin n → Ω → EuclideanSpace ℝ (Fin (d + 1))} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hmodel : GeneralOneBitModel μ a' y θ (augmentedSignal xbar R))
    (hR : 0 < R) (hxbar_sparse : l0Norm xbar = s)
    (hsk : s + 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) {P : Ω → Prop}
    (himp : ∀ᵐ ω ∂μ,
      correlationVec (fun i ↦ a' i ω) (fun i ↦ y i ω) ≠ 0 →
      ‖augmentedSignal xbar R - oneShotEstimator (fun i ↦ a' i ω) (fun i ↦ y i ω) k‖ ≤
        (4 * cInfNorm / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n) →
      P ω) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤ μ.real {ω | P ω} := by
  by_cases hd1 : d = 1
  · subst hd1
    have hzero : 1 - ((1 : ℕ) : ℝ) ^ (-10 : ℤ) = 0 := by norm_num
    rw [hzero]
    exact measureReal_nonneg
  · have hd2 : 2 ≤ d := by omega
    have hk : 1 ≤ k := by omega
    have hxbar'_norm : ‖augmentedSignal xbar R‖ = 1 := norm_augmentedSignal xbar hR
    have hxbar'_sparse : l0Norm (augmentedSignal xbar R) ≤ k := by
      rw [l0Norm_augmentedSignal xbar hR, hxbar_sparse]
      exact hsk
    have hA_ind : iIndepFun a' μ :=
      hmodel.indep_samples.comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)
    have hae : ∀ᵐ ω ∂μ, correlationVec (fun i ↦ a' i ω) (fun i ↦ y i ω) ≠ 0 :=
      ae_correlationVec_ne_zero hn (by omega) hmodel.a_hasLaw hA_ind hmodel.y_mem_sign
    have hprob := prob_lInfNorm_avg_sub_le hmodel hxbar'_norm hn (by omega)
    have hd_pow : ((d + 1 : ℕ) : ℝ) ^ (-10 : ℤ) ≤ (d : ℝ) ^ (-10 : ℤ) := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hd_le : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
      rw [zpow_neg, zpow_neg]
      exact inv_anti₀ (by positivity) (by exact_mod_cast pow_le_pow_left₀ hd_pos.le hd_le 10)
    have hprob_d : 1 - (d : ℝ) ^ (-10 : ℤ) ≤
        μ.real {ω | lInfNorm ((n : ℝ)⁻¹ • correlationVec (fun i ↦ a' i ω) (fun i ↦ y i ω) -
          avgCorrParam θ • augmentedSignal xbar R) ≤
          cInfNorm * Real.sqrt (Real.log ((d + 1 : ℕ) : ℝ) / n)} := by
      linarith
    have hboth : ∀ᵐ ω ∂μ, correlationVec (fun i ↦ a' i ω) (fun i ↦ y i ω) ≠ 0 ∧
        (correlationVec (fun i ↦ a' i ω) (fun i ↦ y i ω) ≠ 0 →
          ‖augmentedSignal xbar R - oneShotEstimator (fun i ↦ a' i ω) (fun i ↦ y i ω) k‖ ≤
            (4 * cInfNorm / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n) →
          P ω) := by
      filter_upwards [hae, himp] with ω hN hP
      exact ⟨hN, hP⟩
    refine hprob_d.trans (measureReal_le_of_ae_imp' hboth fun ω hE ⟨hN, hP⟩ ↦ ?_)
    have hopt := isGlobalOpt_oneShotEstimator (a := fun i ↦ a' i ω) (y := fun i ↦ y i ω) hk hN
    have hdet := norm_sub_le_of_isGlobalOpt hn hk hmodel.avgCorr_pos hxbar'_norm hxbar'_sparse hopt
    have hcoef : 0 ≤ 2 * Real.sqrt (2 * (k : ℝ)) / avgCorrParam θ :=
      div_nonneg (by positivity) hmodel.avgCorr_pos.le
    have hδ : ‖augmentedSignal xbar R - oneShotEstimator (fun i ↦ a' i ω) (fun i ↦ y i ω) k‖ ≤
        (4 * cInfNorm / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n) := by
      rw [norm_sub_rev]
      calc ‖oneShotEstimator (fun i ↦ a' i ω) (fun i ↦ y i ω) k - augmentedSignal xbar R‖
          ≤ (2 * Real.sqrt (2 * (k : ℝ)) / avgCorrParam θ) *
              lInfNorm ((n : ℝ)⁻¹ • correlationVec (fun i ↦ a' i ω) (fun i ↦ y i ω) -
                avgCorrParam θ • augmentedSignal xbar R) := hdet
        _ ≤ (2 * Real.sqrt (2 * (k : ℝ)) / avgCorrParam θ) *
              (cInfNorm * Real.sqrt (Real.log ((d + 1 : ℕ) : ℝ) / n)) :=
            mul_le_mul_of_nonneg_left hE hcoef
        _ ≤ (4 * cInfNorm / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n) :=
            augmented_delta_bound hd2 hn hmodel.avgCorr_pos
    exact hP hN hδ

/-- Unconditional norm estimation guarantee on the boundary branch $t_0 = 0$: without any
sample-size threshold on $n$, with probability at least $1 - d^{-10}$, whenever $t_0 = 0$ we have
$x_0 \neq 0$ and $\|(R / \|x_0\|_2) x_0 - \bar{x}\|_2 \le (8 c_\infty R / \lambda)
\sqrt{k \log d / n}$. -/
theorem norm_estimation_t0_eq_zero_unconditional {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a' : Fin n → Ω → EuclideanSpace ℝ (Fin (d + 1))} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hmodel : GeneralOneBitModel μ a' y θ (augmentedSignal xbar R))
    (hR : 0 < R) (hxbar_le : ‖xbar‖ ≤ R) (hxbar_sparse : l0Norm xbar = s)
    (hsk : s + 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    let xhat' : Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun ω ↦ oneShotEstimator (fun i ↦ a' i ω) (fun i ↦ y i ω) k
    let x0 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ initCoords (xhat' ω)
    let t0 : Ω → ℝ := fun ω ↦ xhat' ω (Fin.last d)
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω | t0 ω = 0 →
        x0 ω ≠ 0 ∧ ‖(R / ‖x0 ω‖) • x0 ω - xbar‖ ≤
          (8 * cInfNorm * R / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n)} := by
  intro xhat' x0 t0
  have hk : 1 ≤ k := by omega
  refine norm_estimation_ae_error_prob hmodel hR hxbar_sparse hsk hn hd ?_
  refine Filter.Eventually.of_forall fun ω hN hδ_raw ht0 ↦ ?_
  have hunit : ‖xhat' ω‖ = 1 := norm_oneShotEstimator hk hN
  have hxhat_eq : xhat' ω = appendCoord (x0 ω) 0 := by
    simpa only [x0, t0, ht0] using (appendCoord_initCoords_last (xhat' ω)).symm
  have hx0_norm : ‖x0 ω‖ = 1 := by
    have hsq := norm_sq_appendCoord (x0 ω) 0
    rw [← hxhat_eq, hunit, one_pow, zero_pow (by norm_num), add_zero] at hsq
    nlinarith [norm_nonneg (x0 ω)]
  have hx0_ne : x0 ω ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx0_norm
    norm_num at hx0_norm
  let δ : ℝ := (4 * cInfNorm / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n)
  have hδ : ‖augmentedSignal xbar R - appendCoord (‖x0 ω‖⁻¹ • x0 ω) 0‖ ≤ δ := by
    rw [hx0_norm, inv_one, one_smul, ← hxhat_eq]
    exact hδ_raw
  refine ⟨hx0_ne, ?_⟩
  have hbound := norm_est_deterministic_t0_eq_zero hR hxbar_le hx0_ne hδ
  have hconst : 2 * R * δ =
      (8 * cInfNorm * R / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n) := by
    dsimp only [δ]
    ring
  rwa [hconst] at hbound

/-- Repaired norm estimation guarantee (Theorem 4.5): under the general 1-bit model in
$\mathbb{R}^{d+1}$ for $\bar{x}'$, $\|\bar{x}\|_2 \le R$, $\|\bar{x}\|_0 = s$, $s + 1 \le k$, and
the explicit sample-size condition
$$(4 c_\infty / \lambda)\sqrt{k \log d / n} \le \frac{1}{2\sqrt{2}},$$
the reconstructed estimator recovers $\bar{x}$ (both direction and norm) within
$(c_{\mathrm{norm}} R / \lambda)\sqrt{k \log d / n}$ with probability at least $1 - d^{-10}$. -/
theorem norm_estimation_repaired {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a' : Fin n → Ω → EuclideanSpace ℝ (Fin (d + 1))} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hmodel : GeneralOneBitModel μ a' y θ (augmentedSignal xbar R))
    (hR : 0 < R) (hxbar_le : ‖xbar‖ ≤ R) (hxbar_sparse : l0Norm xbar = s)
    (hsk : s + 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hsample : (4 * cInfNorm / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n) ≤
      1 / (2 * Real.sqrt 2)) :
    let xhat' : Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun ω ↦ oneShotEstimator (fun i ↦ a' i ω) (fun i ↦ y i ω) k
    let x0 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ initCoords (xhat' ω)
    let t0 : Ω → ℝ := fun ω ↦ xhat' ω (Fin.last d)
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω |
        (t0 ω = 0 ∧ x0 ω ≠ 0 ∧
          ‖(R / ‖x0 ω‖) • x0 ω - xbar‖ ≤
            (cNorm * R / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n)) ∨
        (t0 ω ≠ 0 ∧
          ‖(R / t0 ω) • x0 ω - xbar‖ ≤
            (cNorm * R / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n))} := by
  intro xhat' x0 t0
  have hk : 1 ≤ k := by omega
  refine norm_estimation_ae_error_prob hmodel hR hxbar_sparse hsk hn hd ?_
  refine Filter.Eventually.of_forall fun ω hN hδ_raw ↦ ?_
  have hunit : ‖appendCoord (x0 ω) (t0 ω)‖ = 1 := by
    rw [appendCoord_initCoords_last]
    exact norm_oneShotEstimator hk hN
  let δ : ℝ := (4 * cInfNorm / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n)
  have hδ : ‖augmentedSignal xbar R - appendCoord (x0 ω) (t0 ω)‖ ≤ δ := by
    rw [appendCoord_initCoords_last]
    exact hδ_raw
  have hmain := norm_est_deterministic_t0_ne_zero hR hxbar_le hunit hsample hδ
  have ht0_ne : t0 ω ≠ 0 := (lt_of_lt_of_le (by positivity) hmain.1).ne'
  have hconst : 4 * R * δ =
      (cNorm * R / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n) := by
    dsimp only [δ]
    rw [cNorm_def]
    ring
  exact Or.inr ⟨ht0_ne, hconst ▸ hmain.2⟩

/-- Repaired norm estimation corollary for the dithered sign model (4.2)
$y_i = \mathrm{sign}(\langle a_i, \bar{x} \rangle + b_i)$ under (A2)+(A4), where
$\lambda = \sqrt{2 / \pi}$. -/
theorem norm_estimation_sign_model {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {b : Fin n → Ω → ℝ}
    {xbar : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (hxbar_le : ‖xbar‖ ≤ R) (hxbar_sparse : l0Norm xbar = s)
    (hsk : s + 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (ha_meas : ∀ i, Measurable (a i)) (hb_meas : ∀ i, Measurable (b i))
    (ha_law : ∀ i, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ)
    (hb_law : ∀ i, HasLaw (b i) (gaussianReal 0 (⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0)) μ)
    (hab_ind : ∀ i, IndepFun (a i) (b i) μ)
    (hind_pairs : iIndepFun (fun i ω ↦ (a i ω, b i ω)) μ)
    (hsample : (4 * cInfNorm / Real.sqrt (2 / Real.pi)) * Real.sqrt ((k : ℝ) * Real.log d / n) ≤
      1 / (2 * Real.sqrt 2)) :
    let a' : Fin n → Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun i ω ↦ appendCoord (a i ω) (b i ω / R)
    let y : Fin n → Ω → ℝ := fun i ω ↦ signOne (⟪a i ω, xbar⟫ + b i ω)
    let xhat' : Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun ω ↦ oneShotEstimator (fun i ↦ a' i ω) (fun i ↦ y i ω) k
    let x0 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ initCoords (xhat' ω)
    let t0 : Ω → ℝ := fun ω ↦ xhat' ω (Fin.last d)
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω |
        (t0 ω = 0 ∧ x0 ω ≠ 0 ∧
          ‖(R / ‖x0 ω‖) • x0 ω - xbar‖ ≤
            (cNorm * R / Real.sqrt (2 / Real.pi)) * Real.sqrt ((k : ℝ) * Real.log d / n)) ∨
        (t0 ω ≠ 0 ∧
          ‖(R / t0 ω) • x0 ω - xbar‖ ≤
            (cNorm * R / Real.sqrt (2 / Real.pi)) * Real.sqrt ((k : ℝ) * Real.log d / n))} := by
  have hmodel := generalOneBitModel_normSign (xbar := xbar) hn hR ha_meas hb_meas ha_law hb_law
    hab_ind hind_pairs
  have hlam : avgCorrParam (fun _ : Fin n ↦ signOne) = Real.sqrt (2 / Real.pi) :=
    avgCorrParam_signOne hn
  simpa only [hlam] using
    norm_estimation_repaired hmodel hR hxbar_le hxbar_sparse hsk hn hd (by rwa [hlam])

/-- Repaired norm estimation guarantee stated directly for any unnormalized pair
$(x_0(\omega), t_0(\omega))$ representing the optimal augmented direction
$\hat{x}'(\omega) = (x_0(\omega); t_0(\omega)) / \|(x_0(\omega); t_0(\omega))\|_2$ (for instance
$(x_0; t_0) = \mathcal{H}_k((A')^\top y)$ as in `content.tex:304,310`). -/
theorem norm_estimation_repaired_unnormalized {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n d s k : ℕ}
    {a' : Fin n → Ω → EuclideanSpace ℝ (Fin (d + 1))} {y : Fin n → Ω → ℝ}
    {θ : Fin n → ℝ → ℝ} {xbar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} {t0 : Ω → ℝ}
    (hmodel : GeneralOneBitModel μ a' y θ (augmentedSignal xbar R))
    (hR : 0 < R) (hxbar_le : ‖xbar‖ ≤ R) (hxbar_sparse : l0Norm xbar = s)
    (hsk : s + 1 ≤ k) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hsample : (4 * cInfNorm / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n) ≤
      1 / (2 * Real.sqrt 2))
    (hrep : ∀ᵐ ω ∂μ, 0 < ‖x0 ω‖ ^ 2 + (t0 ω) ^ 2 ∧
      oneShotEstimator (fun i ↦ a' i ω) (fun i ↦ y i ω) k =
        (‖appendCoord (x0 ω) (t0 ω)‖)⁻¹ • appendCoord (x0 ω) (t0 ω)) :
    1 - (d : ℝ) ^ (-10 : ℤ) ≤
      μ.real {ω |
        (t0 ω = 0 ∧ x0 ω ≠ 0 ∧
          ‖(R / ‖x0 ω‖) • x0 ω - xbar‖ ≤
            (cNorm * R / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n)) ∨
        (t0 ω ≠ 0 ∧
          ‖(R / t0 ω) • x0 ω - xbar‖ ≤
            (cNorm * R / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log d / n))} := by
  refine norm_estimation_ae_error_prob hmodel hR hxbar_sparse hsk hn hd ?_
  filter_upwards [hrep] with ω ⟨hpos, hxeq⟩ _ hδ_raw
  let δ : ℝ := (4 * cInfNorm / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n)
  have hδ : ‖augmentedSignal xbar R -
      (‖appendCoord (x0 ω) (t0 ω)‖)⁻¹ • appendCoord (x0 ω) (t0 ω)‖ ≤ δ := by
    rw [← hxeq]
    exact hδ_raw
  have hmain := norm_est_deterministic_unnormalized_t0_ne_zero hR hxbar_le hpos hsample hδ
  have hconst : 4 * R * δ =
      (cNorm * R / avgCorrParam θ) * Real.sqrt ((k : ℝ) * Real.log (d : ℝ) / n) := by
    dsimp only [δ]
    rw [cNorm_def]
    ring
  exact Or.inr ⟨hmain.1.ne', hconst ▸ hmain.2⟩

/-- Joint-hypothesis non-vacuity witness for `norm_estimation_sign_model`: for every dimension
$d \ge 2$, radius $R > 0$, $s$-sparse signal $\bar{x}$ with $\|\bar{x}\|_2 \le R$, and $k \ge s+1$,
there exists $n \ge 1$ such that the canonical product Gaussian space
$\Omega = (\mathbb{R}^d \times \mathbb{R})^n$ satisfies all hypotheses (including the sample-size
threshold) and the conclusion of `norm_estimation_sign_model`. -/
theorem exists_norm_estimation_sign_model {d s k : ℕ} (hd : 2 ≤ d)
    {xbar : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R) (hxbar_le : ‖xbar‖ ≤ R)
    (hxbar_sparse : l0Norm xbar = s) (hsk : s + 1 ≤ k) :
    ∃ (n : ℕ) (_ : 1 ≤ n),
      let ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
        (stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (gaussianReal 0 (⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0))
      let Ω := Fin n → EuclideanSpace ℝ (Fin d) × ℝ
      let μ : Measure Ω := Measure.pi (fun _ : Fin n ↦ ν)
      let a : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ (ω i).1
      let b : Fin n → Ω → ℝ := fun i ω ↦ (ω i).2
      let a' : Fin n → Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
        fun i ω ↦ appendCoord (a i ω) (b i ω / R)
      let y : Fin n → Ω → ℝ := fun i ω ↦ signOne (⟪a i ω, xbar⟫ + b i ω)
      let xhat' : Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
        fun ω ↦ oneShotEstimator (fun i ↦ a' i ω) (fun i ↦ y i ω) k
      let x0 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ initCoords (xhat' ω)
      let t0 : Ω → ℝ := fun ω ↦ xhat' ω (Fin.last d)
      (4 * cInfNorm / Real.sqrt (2 / Real.pi)) * Real.sqrt ((k : ℝ) * Real.log d / n) ≤
        1 / (2 * Real.sqrt 2) ∧
      1 - (d : ℝ) ^ (-10 : ℤ) ≤
        μ.real {ω |
          (t0 ω = 0 ∧ x0 ω ≠ 0 ∧
            ‖(R / ‖x0 ω‖) • x0 ω - xbar‖ ≤
              (cNorm * R / Real.sqrt (2 / Real.pi)) * Real.sqrt ((k : ℝ) * Real.log d / n)) ∨
          (t0 ω ≠ 0 ∧
            ‖(R / t0 ω) • x0 ω - xbar‖ ≤
              (cNorm * R / Real.sqrt (2 / Real.pi)) * Real.sqrt ((k : ℝ) * Real.log d / n))} := by
  let lam : ℝ := Real.sqrt (2 / Real.pi)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  let B : ℝ := 8 * (4 * cInfNorm / lam) ^ 2 * ((k : ℝ) * Real.log d)
  obtain ⟨n0, hn0⟩ := exists_nat_gt B
  let n : ℕ := max n0 1
  have hn1 : 1 ≤ n := le_max_right n0 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hsample :
      (4 * cInfNorm / lam) * Real.sqrt ((k : ℝ) * Real.log d / n) ≤ 1 / (2 * Real.sqrt 2) := by
    have hsq :
        ((4 * cInfNorm / lam) * Real.sqrt ((k : ℝ) * Real.log d / n)) ^ 2 ≤
          (1 / (2 * Real.sqrt 2)) ^ 2 := by
      have hrad_nn : 0 ≤ (k : ℝ) * Real.log d / n := by positivity
      have hB_le : B ≤ n := le_trans hn0.le (by exact_mod_cast le_max_left n0 1)
      have hcoef_eq : (4 * cInfNorm / lam) ^ 2 * ((k : ℝ) * Real.log d / n) = B / (8 * n) := by
        dsimp only [B]; ring
      have hrhs : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [mul_pow, Real.sq_sqrt hrad_nn, hcoef_eq, hrhs,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  refine ⟨n, hn1, hsample, ?_⟩
  have : IsProbabilityMeasure (gaussianReal 0 (⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0)) :=
    instIsProbabilityMeasureGaussianReal 0 _
  let ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 (⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0))
  let Ω := Fin n → EuclideanSpace ℝ (Fin d) × ℝ
  let μ : Measure Ω := Measure.pi (fun _ : Fin n ↦ ν)
  have heval : ∀ i : Fin n, HasLaw (fun ω : Ω ↦ ω i) ν μ := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw
  have ha_meas : ∀ i : Fin n, Measurable (fun ω : Ω ↦ (ω i).1) := fun i ↦
    measurable_fst.comp (measurable_pi_apply i)
  have hb_meas : ∀ i : Fin n, Measurable (fun ω : Ω ↦ (ω i).2) := fun i ↦
    measurable_snd.comp (measurable_pi_apply i)
  have ha_law : ∀ i : Fin n, HasLaw (fun ω : Ω ↦ (ω i).1)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) μ := fun i ↦
    MeasureTheory.measurePreserving_fst.hasLaw.fun_comp (heval i)
  have hb_law : ∀ i : Fin n, HasLaw (fun ω : Ω ↦ (ω i).2)
      (gaussianReal 0 (⟨R ^ 2, sq_nonneg R⟩ : ℝ≥0)) μ := fun i ↦
    MeasureTheory.measurePreserving_snd.hasLaw.fun_comp (heval i)
  have hab_ind : ∀ i : Fin n, IndepFun (fun ω : Ω ↦ (ω i).1) (fun ω : Ω ↦ (ω i).2) μ := fun i ↦
    (indepFun_iff_hasLaw_prodMk_prod (ha_law i) (hb_law i)).mpr (heval i)
  have hind_pairs : iIndepFun (fun i (ω : Ω) ↦ ((ω i).1, (ω i).2)) μ :=
    iIndepFun_pi (fun _ : Fin n ↦ aemeasurable_id)
  exact norm_estimation_sign_model hR hxbar_le hxbar_sparse hsk hn1 (by omega)
    ha_meas hb_meas ha_law hb_law hab_ind hind_pairs hsample

/-! ### 3. Counterexample to the Literal Statement of Theorem 4.5 -/

private lemma gaussianReal_Icc_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2) * (b - a) ≤
      (gaussianReal 0 1).real (Set.Icc a b) := by
  have hvar : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hdens_eq : (gaussianReal 0 1) (Set.Icc a b) =
      ∫⁻ x in Set.Icc a b, ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [gaussianReal_of_var_ne_zero 0 hvar,
      withDensity_apply _ measurableSet_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
    simp [gaussianPDF_def]
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)
  have hc_nn : 0 ≤ c := by positivity
  have hpoint : ∀ x ∈ Set.Icc a b,
      ENNReal.ofReal c ≤ ENNReal.ofReal (gaussianPDFReal 0 1 x) := fun x hx ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hsq : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    have hexp : Real.exp (-2) ≤ Real.exp (-(x ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    simpa only [c, neg_div] using mul_le_mul_of_nonneg_left hexp (by positivity)
  have hlint : ENNReal.ofReal (c * (b - a)) ≤ (gaussianReal 0 1) (Set.Icc a b) := by
    rw [hdens_eq]
    calc ENNReal.ofReal (c * (b - a))
        = ENNReal.ofReal c * ENNReal.ofReal (b - a) := ENNReal.ofReal_mul hc_nn
      _ = ENNReal.ofReal c * volume (Set.Icc a b) := by rw [Real.volume_Icc]
      _ = ∫⁻ _ in Set.Icc a b, ENNReal.ofReal c := (setLIntegral_const (Set.Icc a b) _).symm
      _ ≤ ∫⁻ x in Set.Icc a b, ENNReal.ofReal (gaussianPDFReal 0 1 x) :=
          setLIntegral_mono' measurableSet_Icc hpoint
  have hreal := ENNReal.toReal_mono (measure_ne_top (gaussianReal 0 1) _) hlint
  rwa [ENNReal.toReal_ofReal (mul_nonneg hc_nn (sub_nonneg.mpr hab))] at hreal

private lemma hasLaw_initCoords_prod_last (d : ℕ) :
    HasLaw (fun ω : EuclideanSpace ℝ (Fin (d + 1)) ↦ (initCoords ω, ω (Fin.last d)))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 1))
      (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) := by
  let μ0 : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 1)
  have hfst : HasLaw Prod.fst (stdGaussian (EuclideanSpace ℝ (Fin d))) μ0 :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd (gaussianReal 0 1) μ0 :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hind : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _) Prod.snd μ0 :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr ⟨aemeasurable_id, by simp [μ0]⟩
  have h1 : (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := by ext; norm_num
  have happ : HasLaw (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ appendCoord p.1 (p.2 / 1))
      (stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))) μ0 :=
    hasLaw_appendCoord_div (by norm_num : (0 : ℝ) < 1) hfst (by rwa [h1]) hind
  have hsplit_meas : Measurable
      (fun ω : EuclideanSpace ℝ (Fin (d + 1)) ↦ (initCoords ω, ω (Fin.last d))) :=
    measurable_initCoords.prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).measurable
  have happ_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ appendCoord p.1 (p.2 / 1)) :=
    measurable_appendCoord_pair.comp (measurable_fst.prodMk (measurable_snd.div_const 1))
  refine ⟨hsplit_meas.aemeasurable, ?_⟩
  rw [← happ.map_eq, Measure.map_map hsplit_meas happ_meas]
  have hcomp :
      (fun ω ↦ (initCoords ω, ω (Fin.last d))) ∘
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ appendCoord p.1 (p.2 / 1)) = id := by
    refine funext fun p ↦ Prod.ext ?_ ?_
    · ext j
      simp
    · simp
  rw [hcomp, Measure.map_id]

/-- Counterexample showing that the literal statement of Theorem 4.5 without a sample-size
condition fails for every constant $C \in \mathbb{R}$: with $n = 1$, $s = 1$, $k = d$, $R = 1$,
and $\bar{x} = e_0$, the event where $|a_0| \ge 1$, $|a_1| < \varepsilon/2$, and
$\varepsilon/2 \le |b| \le \varepsilon$ keeps both coordinates $0$ and $d$ in the top-$d$ support
and forces $\|(1 / t_0) x_0 - \bar{x}\|_2 \ge 1/\varepsilon - 1 > C \lambda^{-1} \sqrt{d \log d}$
with probability $\Omega(d^{-2}) > d^{-10}$ for large $d$. -/
theorem counterexample_theorem_norm_literal (C : ℝ) :
    ∃ (d : ℕ) (hd : 2 ≤ d),
      let Ω := EuclideanSpace ℝ (Fin (d + 1))
      let μ : Measure Ω := stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))
      let a : Fin 1 → Ω → EuclideanSpace ℝ (Fin d) := fun _ ω ↦ initCoords ω
      let b : Fin 1 → Ω → ℝ := fun _ ω ↦ ω (Fin.last d)
      let xbar : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
      let y : Fin 1 → Ω → ℝ := fun i ω ↦ signOne (⟪a i ω, xbar⟫ + b i ω)
      let a' : Fin 1 → Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
        fun i ω ↦ appendCoord (a i ω) (b i ω / 1)
      let θ : Fin 1 → ℝ → ℝ := fun _ ↦ signOne
      let xhat' : Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
        fun ω ↦ oneShotEstimator (fun i ↦ a' i ω) (fun i ↦ y i ω) d
      let x0 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ initCoords (xhat' ω)
      let t0 : Ω → ℝ := fun ω ↦ xhat' ω (Fin.last d)
      ‖xbar‖ ≤ (1 : ℝ) ∧ l0Norm xbar = 1 ∧ 1 + 1 ≤ d ∧
      (∀ i, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ) ∧
      (∀ i, HasLaw (b i) (gaussianReal 0 1) μ) ∧
      (∀ i, IndepFun (a i) (b i) μ) ∧
      GeneralOneBitModel μ a' y θ (augmentedSignal xbar 1) ∧
      μ.real {ω |
        (t0 ω = 0 ∧ x0 ω ≠ 0 ∧
          ‖((1 : ℝ) / ‖x0 ω‖) • x0 ω - xbar‖ ≤
            (C * 1 / avgCorrParam θ) * Real.sqrt ((d : ℝ) * Real.log d / 1)) ∨
        (t0 ω ≠ 0 ∧
          ‖((1 : ℝ) / t0 ω) • x0 ω - xbar‖ ≤
            (C * 1 / avgCorrParam θ) * Real.sqrt ((d : ℝ) * Real.log d / 1))} <
        1 - (d : ℝ) ^ (-10 : ℤ) := by
  let lam : ℝ := Real.sqrt (2 / Real.pi)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)
  let K : ℝ := max C 0 / lam
  have hK_nn : 0 ≤ K := div_nonneg (le_max_right C 0) hlam_pos.le
  let cg : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2)
  have hcg_pos : 0 < cg := by positivity
  let c1 : ℝ := cg ^ 3 / (32 * (K + 2) ^ 2)
  have hc1_pos : 0 < c1 := by positivity
  obtain ⟨d0, hd0⟩ := exists_nat_gt (c1⁻¹ + 2)
  let d : ℕ := max d0 2
  have hd : 2 ≤ d := le_max_right d0 2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt : c1⁻¹ + 2 < (d : ℝ) := lt_of_lt_of_le hd0 (by exact_mod_cast le_max_left d0 2)
  refine ⟨d, hd, ?_⟩
  let Ω := EuclideanSpace ℝ (Fin (d + 1))
  let μ : Measure Ω := stdGaussian (EuclideanSpace ℝ (Fin (d + 1)))
  let a : Fin 1 → Ω → EuclideanSpace ℝ (Fin d) := fun _ ω ↦ initCoords ω
  let b : Fin 1 → Ω → ℝ := fun _ ω ↦ ω (Fin.last d)
  let xbar : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let y : Fin 1 → Ω → ℝ := fun i ω ↦ signOne (⟪a i ω, xbar⟫ + b i ω)
  let a' : Fin 1 → Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun i ω ↦ appendCoord (a i ω) (b i ω / 1)
  let θ : Fin 1 → ℝ → ℝ := fun _ ↦ signOne
  let xhat' : Ω → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun ω ↦ oneShotEstimator (fun i ↦ a' i ω) (fun i ↦ y i ω) d
  let x0 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ initCoords (xhat' ω)
  let t0 : Ω → ℝ := fun ω ↦ xhat' ω (Fin.last d)
  have hxbar_norm : ‖xbar‖ ≤ (1 : ℝ) := by
    simp [xbar]
  have hxbar_l0 : l0Norm xbar = 1 := by
    have hsupp : supp xbar = {⟨0, by omega⟩} := by
      ext j
      simp [xbar, EuclideanSpace.single, eq_comm]
    rw [l0Norm_def, hsupp, Finset.card_singleton]
  have hsplit := hasLaw_initCoords_prod_last d
  have ha_law : ∀ i : Fin 1, HasLaw (a i) (stdGaussian (EuclideanSpace ℝ (Fin d))) μ := by
    intro _
    have hcomp := MeasureTheory.measurePreserving_fst.hasLaw.fun_comp hsplit
    simpa only [Function.comp_def, a] using hcomp
  have hb_law : ∀ i : Fin 1, HasLaw (b i) (gaussianReal 0 1) μ := by
    intro _
    have hcomp := MeasureTheory.measurePreserving_snd.hasLaw.fun_comp hsplit
    simpa only [Function.comp_def, b] using hcomp
  have hab_ind : ∀ i : Fin 1, IndepFun (a i) (b i) μ := fun i ↦
    (indepFun_iff_hasLaw_prodMk_prod (ha_law i) (hb_law i)).mpr hsplit
  have ha_meas : ∀ i : Fin 1, Measurable (a i) := fun _ ↦ measurable_initCoords
  have hb_meas : ∀ i : Fin 1, Measurable (b i) := fun _ ↦
    (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).measurable
  have hind_pairs : iIndepFun (fun i ω ↦ (a i ω, b i ω)) μ :=
    iIndepFun.of_subsingleton
  have h1 : (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := by ext; norm_num
  have hmodel : GeneralOneBitModel μ a' y θ (augmentedSignal xbar 1) :=
    generalOneBitModel_normSign (xbar := xbar) (by omega) (by norm_num : (0 : ℝ) < 1)
      ha_meas hb_meas ha_law (fun i ↦ by rw [h1]; exact hb_law i) hab_ind hind_pairs
  refine ⟨hxbar_norm, hxbar_l0, hd, ha_law, hb_law, hab_ind, hmodel, ?_⟩
  let M : ℝ := K * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))
  have hM_nn : 0 ≤ M := mul_nonneg hK_nn (Real.sqrt_nonneg _)
  let ε : ℝ := (2 * (M + 2))⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by linarith)
  have hε_le_quarter : ε ≤ 1 / 4 := by
    rw [show (1 : ℝ) / 4 = (2 * 2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  let j0 : Fin (d + 1) := ⟨0, by omega⟩
  let j1 : Fin (d + 1) := ⟨1, by omega⟩
  let jl : Fin (d + 1) := Fin.last d
  have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  have hj0l : j0 ≠ jl := by simp [j0, jl, Fin.ext_iff]; omega
  have hj1l : j1 ≠ jl := by simp [j1, jl, Fin.ext_iff]; omega
  let S0 : Set ℝ := Set.Icc 1 2
  let S1 : Set ℝ := Set.Icc 0 (ε / 4)
  let Sl : Set ℝ := Set.Icc (ε / 2) ε
  let S : Fin (d + 1) → Set ℝ := fun j ↦
    if j = j0 then S0 else if j = j1 then S1 else if j = jl then Sl else Set.univ
  let Bad : Set Ω := {ω | ω j0 ∈ S0 ∧ ω j1 ∈ S1 ∧ ω jl ∈ Sl}
  have hBad_meas : MeasurableSet Bad := by
    have hm : ∀ j : Fin (d + 1), Measurable (fun ω : Ω ↦ ω j) := fun j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) j).measurable
    exact (measurableSet_Icc.preimage (hm j0)).inter
      ((measurableSet_Icc.preimage (hm j1)).inter (measurableSet_Icc.preimage (hm jl)))
  have hBad_pre : (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → Ω) ⁻¹' Bad = Set.univ.pi S := by
    ext x
    simp only [Set.mem_preimage, Bad, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1, hl⟩ j
      by_cases hjj0 : j = j0
      · subst hjj0; simpa [S] using h0
      · by_cases hjj1 : j = j1
        · subst hjj1; simpa [S, hj01.symm] using h1
        · by_cases hjjl : j = jl
          · subst hjjl; simpa [S, hj0l.symm, hj1l.symm] using hl
          · simp [S, hjj0, hjj1, hjjl]
    · intro hx
      refine ⟨?_, ?_, ?_⟩
      · simpa [S] using hx j0
      · simpa [S, hj01.symm] using hx j1
      · simpa [S, hj0l.symm, hj1l.symm] using hx jl
  have hμBad_eq :
      μ.real Bad =
        (gaussianReal 0 1).real S0 * (gaussianReal 0 1).real S1 * (gaussianReal 0 1).real Sl := by
    have hmap : μ = (Measure.pi (fun _ : Fin (d + 1) ↦ gaussianReal 0 1)).map (WithLp.toLp 2) :=
      map_pi_eq_stdGaussian.symm
    have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → Ω) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).measurable
    have hμ_val : μ Bad = ∏ j : Fin (d + 1), gaussianReal 0 1 (S j) := by
      rw [hmap, Measure.map_apply htoLp_meas hBad_meas, hBad_pre, Measure.pi_pi]
    have hprod : ∏ j : Fin (d + 1), gaussianReal 0 1 (S j) =
        gaussianReal 0 1 S0 * gaussianReal 0 1 S1 * gaussianReal 0 1 Sl := by
      let T : Finset (Fin (d + 1)) := {j0, j1, jl}
      have hT_eq : ∏ j : Fin (d + 1), gaussianReal 0 1 (S j) =
          ∏ j ∈ T, gaussianReal 0 1 (S j) := by
        symm
        refine Finset.prod_subset (Finset.subset_univ T) fun j _ hjT ↦ ?_
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hjT
        simp [S, hjT.1, hjT.2.1, hjT.2.2]
      rw [hT_eq]
      have hj0_not : j0 ∉ ({j1, jl} : Finset (Fin (d + 1))) := by simp [hj01, hj0l]
      have hj1_not : j1 ∉ ({jl} : Finset (Fin (d + 1))) := by simp [hj1l]
      rw [Finset.prod_insert hj0_not, Finset.prod_insert hj1_not, Finset.prod_singleton]
      simp [S, hj01.symm, hj0l.symm, hj1l.symm, mul_assoc]
    simp only [Measure.real, hμ_val, hprod, ENNReal.toReal_mul]
  have hS0_ge : cg * 1 ≤ (gaussianReal 0 1).real S0 := by
    have h := gaussianReal_Icc_lower (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
    simpa only [S0, cg, show (2 : ℝ) - 1 = 1 by norm_num] using h
  have hS1_ge : cg * (ε / 4) ≤ (gaussianReal 0 1).real S1 := by
    have h := gaussianReal_Icc_lower (a := 0) (b := ε / 4) le_rfl (by linarith) (by linarith)
    simpa only [S1, cg, sub_zero] using h
  have hSl_ge : cg * (ε / 2) ≤ (gaussianReal 0 1).real Sl := by
    have h := gaussianReal_Icc_lower (a := ε / 2) (b := ε) (by linarith) (by linarith) (by linarith)
    simpa only [Sl, cg, show ε - ε / 2 = ε / 2 by ring] using h
  have hBad_ge_eps : cg ^ 3 * ε ^ 2 / 8 ≤ μ.real Bad := by
    rw [hμBad_eq]
    have hmul1 : (cg * 1) * (cg * (ε / 4)) ≤
        (gaussianReal 0 1).real S0 * (gaussianReal 0 1).real S1 :=
      mul_le_mul hS0_ge hS1_ge (by positivity) measureReal_nonneg
    have hmul2 : (cg * 1) * (cg * (ε / 4)) * (cg * (ε / 2)) ≤
        (gaussianReal 0 1).real S0 * (gaussianReal 0 1).real S1 * (gaussianReal 0 1).real Sl :=
      mul_le_mul hmul1 hSl_ge (by positivity) (mul_nonneg measureReal_nonneg measureReal_nonneg)
    linarith
  have hM_le : M ≤ K * d := by
    have hlog_le : Real.log (d : ℝ) ≤ (d : ℝ) := by
      have := Real.log_le_sub_one_of_pos hd_pos
      linarith
    have hsqrt_le : Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) ≤ (d : ℝ) := by
      calc Real.sqrt ((d : ℝ) * Real.log (d : ℝ))
          ≤ Real.sqrt ((d : ℝ) * (d : ℝ)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le hd_pos.le)
        _ = (d : ℝ) := Real.sqrt_mul_self hd_pos.le
    exact mul_le_mul_of_nonneg_left hsqrt_le hK_nn
  have hε_ge : (2 * (K + 2) * d)⁻¹ ≤ ε := by
    refine inv_anti₀ (by linarith) ?_
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith
  have hBad_ge_d : c1 * (d : ℝ) ^ (-2 : ℤ) ≤ μ.real Bad := by
    have hsq : ((2 * (K + 2) * d)⁻¹) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (by positivity) hε_ge 2
    have h1 : cg ^ 3 * ((2 * (K + 2) * d)⁻¹) ^ 2 / 8 ≤ cg ^ 3 * ε ^ 2 / 8 := by
      gcongr
    have h2 : cg ^ 3 * ((2 * (K + 2) * d)⁻¹) ^ 2 / 8 = c1 * (d : ℝ) ^ (-2 : ℤ) := by
      rw [zpow_neg, show (d : ℝ) ^ (2 : ℤ) = (d : ℝ) ^ 2 by norm_cast]
      dsimp only [c1]
      field_simp [hd_pos.ne', (show K + 2 ≠ 0 by linarith)]
      ring
    linarith
  have hBad_gt_pow : (d : ℝ) ^ (-10 : ℤ) < μ.real Bad := by
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hd_le_pow8 : (d : ℝ) ≤ (d : ℝ) ^ (8 : ℕ) := by
      calc (d : ℝ) = (d : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (d : ℝ) ^ (8 : ℕ) := pow_le_pow_right₀ hd_ge1 (by norm_num)
    have h1_lt : 1 < c1 * (d : ℝ) ^ (8 : ℕ) := by
      calc (1 : ℝ) = c1 * c1⁻¹ := (mul_inv_cancel₀ hc1_pos.ne').symm
        _ < c1 * (d : ℝ) := mul_lt_mul_of_pos_left (by linarith) hc1_pos
        _ ≤ c1 * (d : ℝ) ^ (8 : ℕ) := mul_le_mul_of_nonneg_left hd_le_pow8 hc1_pos.le
    have hmul := mul_lt_mul_of_pos_right h1_lt (zpow_pos hd_pos (-10 : ℤ))
    have hpow_eq : c1 * (d : ℝ) ^ (8 : ℕ) * (d : ℝ) ^ (-10 : ℤ) = c1 * (d : ℝ) ^ (-2 : ℤ) := by
      rw [mul_assoc, show (d : ℝ) ^ (8 : ℕ) = (d : ℝ) ^ (8 : ℤ) by norm_cast,
        ← zpow_add₀ hd_pos.ne']
      norm_num
    rw [one_mul, hpow_eq] at hmul
    exact lt_of_lt_of_le hmul hBad_ge_d
  let Good : Set Ω := {ω |
    (t0 ω = 0 ∧ x0 ω ≠ 0 ∧
      ‖((1 : ℝ) / ‖x0 ω‖) • x0 ω - xbar‖ ≤
        (C * 1 / avgCorrParam θ) * Real.sqrt ((d : ℝ) * Real.log d / 1)) ∨
    (t0 ω ≠ 0 ∧
      ‖((1 : ℝ) / t0 ω) • x0 ω - xbar‖ ≤
        (C * 1 / avgCorrParam θ) * Real.sqrt ((d : ℝ) * Real.log d / 1))}
  have hGood_sub : Good ⊆ Badᶜ := by
    intro ω hω hωB
    rcases hωB with ⟨h0, h1, hl⟩
    have ha'_eq : a' 0 ω = ω := by
      simp only [a', a, b, div_one, appendCoord_initCoords_last]
    let v : EuclideanSpace ℝ (Fin (d + 1)) := correlationVec (fun i ↦ a' i ω) (fun i ↦ y i ω)
    have hv_eq : v = y 0 ω • ω := by
      simp [v, correlationVec_def, ha'_eq]
    have hv_abs : ∀ j : Fin (d + 1), |v j| = |ω j| := fun j ↦ by
      rw [hv_eq, PiLp.smul_apply, smul_eq_mul, abs_mul]
      have hy_abs : |y 0 ω| = 1 := abs_signOne _
      rw [hy_abs, one_mul]
    have hv1_lt_vl : |v j1| < |v jl| := by
      rw [hv_abs j1, hv_abs jl, abs_of_nonneg h1.1, abs_of_pos (by linarith [hl.1])]
      linarith [h1.2, hl.1]
    have hvl_lt_v0 : |v jl| < |v j0| := by
      rw [hv_abs jl, hv_abs j0, abs_of_pos (by linarith [hl.1]), abs_of_pos (by linarith [h0.1])]
      linarith [hl.2, h0.1]
    have hcard_top : (topMagSupp d v).card = d := by
      rw [card_topMagSupp]
      omega
    have hnot_both_out : ∀ p q : Fin (d + 1), p ≠ q →
        p ∉ topMagSupp d v → q ∈ topMagSupp d v := by
      intro p q hpq hp_out
      by_contra hq_out
      have hsub : topMagSupp d v ⊆ (Finset.univ.erase p).erase q := by
        intro r hr
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨fun hrq ↦ hq_out (hrq ▸ hr), fun hrp ↦ hp_out (hrp ▸ hr), Finset.mem_univ r⟩
      have hle := Finset.card_le_card hsub
      have hcard_erase : ((Finset.univ.erase p).erase q).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
          Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
        omega
      omega
    have hj0_in : j0 ∈ topMagSupp d v := by
      by_contra hj0_out
      have hj1_in : j1 ∈ topMagSupp d v := hnot_both_out j0 j1 hj01 hj0_out
      have hle := Matrix.abs_le_of_mem_topMagSupport
        (topMagSupp_def d v ▸ hj1_in) (topMagSupp_def d v ▸ hj0_out)
      exact not_lt.mpr hle (hv1_lt_vl.trans hvl_lt_v0)
    have hjl_in : jl ∈ topMagSupp d v := by
      by_contra hjl_out
      have hj1_in : j1 ∈ topMagSupp d v := hnot_both_out jl j1 hj1l.symm hjl_out
      have hle := Matrix.abs_le_of_mem_topMagSupport
        (topMagSupp_def d v ▸ hj1_in) (topMagSupp_def d v ▸ hjl_out)
      exact not_lt.mpr hle hv1_lt_vl
    have hv_ne : v ≠ 0 := by
      intro h
      have h0_eq := congrArg (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦ |u j0|) h
      rw [hv_abs j0, PiLp.zero_apply, abs_zero] at h0_eq
      linarith [h0.1, le_abs_self (ω j0)]
    have hht_norm_pos : 0 < ‖hardThreshold d v‖ :=
      norm_hardThreshold_pos_of_ne_zero (by omega) hv_ne
    let cnorm : ℝ := ‖hardThreshold d v‖⁻¹
    have hcnorm_ne : cnorm ≠ 0 := inv_ne_zero hht_norm_pos.ne'
    have hy0_ne : y 0 ω ≠ 0 := by
      rcases signOne_mem_sign (⟪a 0 ω, xbar⟫ + b 0 ω) with h | h <;> simp [y, h]
    have ht0_eq : t0 ω = cnorm * (y 0 ω * ω jl) := by
      simp only [t0, xhat', oneShotEstimator_def, normalizedHardThreshold_def]
      change (cnorm • hardThreshold d v) jl = _
      rw [PiLp.smul_apply, smul_eq_mul, hardThreshold_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hjl_in h), hv_eq, PiLp.smul_apply, smul_eq_mul]
    have ht0_ne : t0 ω ≠ 0 := by
      rw [ht0_eq]
      have hwl_ne : ω jl ≠ 0 := by linarith [hl.1]
      exact mul_ne_zero hcnorm_ne (mul_ne_zero hy0_ne hwl_ne)
    have hx0_0 : x0 ω ⟨0, by omega⟩ = cnorm * (y 0 ω * ω j0) := by
      simp only [x0, initCoords_apply, xhat', oneShotEstimator_def, normalizedHardThreshold_def]
      change (cnorm • hardThreshold d v) j0 = _
      rw [PiLp.smul_apply, smul_eq_mul, hardThreshold_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd hj0_in h), hv_eq, PiLp.smul_apply, smul_eq_mul]
    have hratio : ((1 : ℝ) / t0 ω) * x0 ω ⟨0, by omega⟩ = ω j0 / ω jl := by
      rw [ht0_eq, hx0_0]
      have hwl_ne : ω jl ≠ 0 := by linarith [hl.1]
      field_simp [hcnorm_ne, hy0_ne, hwl_ne]
    have hnorm_gt : M < ‖((1 : ℝ) / t0 ω) • x0 ω - xbar‖ := by
      have hcoord : |(((1 : ℝ) / t0 ω) • x0 ω - xbar) ⟨0, by omega⟩| ≤
          ‖((1 : ℝ) / t0 ω) • x0 ω - xbar‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (((1 : ℝ) / t0 ω) • x0 ω - xbar) ⟨0, by omega⟩
      have hval : (((1 : ℝ) / t0 ω) • x0 ω - xbar) ⟨0, by omega⟩ = ω j0 / ω jl - 1 := by
        simp [xbar, EuclideanSpace.single]
        simpa [one_div] using hratio
      have hwl_pos : 0 < ω jl := by linarith [hl.1]
      have hdiv_ge : 1 / ε ≤ ω j0 / ω jl := by
        calc 1 / ε ≤ 1 / ω jl := div_le_div_of_nonneg_left (by norm_num) hwl_pos hl.2
          _ ≤ ω j0 / ω jl := div_le_div_of_nonneg_right h0.1 hwl_pos.le
      have hinv_eps : 1 / ε = 2 * M + 4 := by
        dsimp only [ε]
        rw [one_div, inv_inv]
        ring
      have hsub_gt : M < ω j0 / ω jl - 1 := by linarith
      have habs_ge : ω j0 / ω jl - 1 ≤ |ω j0 / ω jl - 1| := le_abs_self _
      rw [hval] at hcoord
      linarith
    rcases hω with ⟨ht0_zero, _, _⟩ | ⟨_, hle⟩
    · exact ht0_ne ht0_zero
    · have hrhs_le : (C * 1 / avgCorrParam θ) * Real.sqrt ((d : ℝ) * Real.log d / 1) ≤ M := by
        rw [avgCorrParam_signOne (by omega), mul_one, div_one]
        have hC_le : C / lam ≤ K := div_le_div_of_nonneg_right (le_max_left C 0) hlam_pos.le
        exact mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)
      exact not_lt.mpr (hle.trans hrhs_le) hnorm_gt
  calc μ.real Good ≤ μ.real Badᶜ := measureReal_mono hGood_sub (measure_ne_top _ _)
    _ = 1 - μ.real Bad := by rw [measureReal_compl hBad_meas, probReal_univ]
    _ < 1 - (d : ℝ) ^ (-10 : ℤ) := by linarith

end Papers.arxiv_2007_03641
