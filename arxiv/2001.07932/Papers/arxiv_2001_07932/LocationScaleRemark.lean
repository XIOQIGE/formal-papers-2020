module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudheesh Kattumannil, "A new goodness of
   fit test for normal distribution based on Stein's characterization", arXiv:2001.07932 (v4),
   https://arxiv.org/abs/2001.07932 (source Skk_22_November_2023.tex). Original paper copyright
   (c) 2020-2023 Sudheesh Kattumannil, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2001_07932.Defs

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Scale Invariance and Remark 1 (Centered Composite-Normal Test) for `arXiv:2001.07932v4`

Formalizes the positive-scale invariance of $\widehat{\Delta}$ (Section 2, Equation (5)) and
Remark 1 (line 127) of Sudheesh K. Kattumannil, *A new goodness of fit test for normal
distribution based on Stein's characterization* (`arXiv:2001.07932v4`, `Skk_22_November_2023.tex`),
which implements $\widehat{\Delta}$ on centered observations $Y_i = X_i - \bar{X}$
(`ProbabilityTheory.centerVec x`).

## Main results

* `steinUStatOne_const_mul`, `steinUStatOne_div_const`: exact quadratic equivariance of
  $\widehat{\Delta}_1$ under positive rescaling.
* `steinDeltaHat_const_mul`, `steinDeltaHat_div_const`: strict positive-scale invariance
  $\widehat{\Delta}(c X) = \widehat{\Delta}(X)$ for all $c > 0$.
* `steinUStatOne_sub_const`, `steinUStatOne_centerVec`: exact finite-sample location-shift
  identities for $\widehat{\Delta}_1$.
* `steinDeltaHat_centerVec_add_const`, `steinDeltaHat_centerVec_const_mul`,
  `steinDeltaHat_centerVec_affine`: strict location-scale (positive-affine) invariance of Remark 1's
  centered test statistic $\widehat{\Delta}(X - \bar{X})$.
* `map_steinDeltaHat_centerVec_gaussianReal`: exact finite-sample pivotality of Remark 1's
  centered test statistic across the entire composite normal family
  $\{N(\mu, \sigma^2) : \mu \in \mathbb{R}, \sigma^2 > 0\}$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2001_07932

/-! ### 1. Positive-Scale Invariance of `steinDeltaHat` -/

section ScaleInvariance

private lemma steinKernel_const_mul (y : Fin 2 → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    steinKernel (fun i ↦ c * y i) = c ^ 2 * steinKernel y := by
  rw [steinKernel_apply, steinKernel_apply, ← mul_min_of_nonneg (y 0) (y 1) hc]
  ring

/-- Exact quadratic equivariance of `steinUStatOne` under nonnegative rescaling `x i ↦ c * x i`. -/
theorem steinUStatOne_const_mul {ι : Type*} [Fintype ι] (x : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    steinUStatOne (fun i ↦ c * x i) = c ^ 2 * steinUStatOne x := by
  have hkern : (fun y : Fin 2 → ℝ ↦ steinKernel (fun i ↦ c * y i)) =
      fun y ↦ (c ^ 2) • steinKernel y := by
    funext y
    simpa [smul_eq_mul] using steinKernel_const_mul y hc
  have hcomp : steinUStatOne (fun i ↦ c * x i) =
      ProbabilityTheory.orderedUStatistic (fun y : Fin 2 → ℝ ↦ steinKernel (fun i ↦ c * y i))
        x := by
    simp only [steinUStatOne_apply, ProbabilityTheory.orderedUStatistic_def]
    rfl
  rw [hcomp, hkern, ProbabilityTheory.orderedUStatistic_smul, ← steinUStatOne_apply, smul_eq_mul]

/-- Exact quadratic scaling of `steinUStatOne` under positive division `x i ↦ x i / s`. -/
theorem steinUStatOne_div_const {ι : Type*} [Fintype ι] (x : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    steinUStatOne (fun i ↦ x i / s) = steinUStatOne x / s ^ 2 := by
  have hrew : (fun i : ι ↦ x i / s) = fun i ↦ s⁻¹ * x i := funext fun i ↦ by ring
  rw [hrew, steinUStatOne_const_mul x (inv_nonneg.mpr hs.le), inv_pow, inv_mul_eq_div]

/-- Strict positive-scale invariance of the test statistic `steinDeltaHat`:
for every `c > 0` and every finite sample `x`, `steinDeltaHat (c * x) = steinDeltaHat x`. -/
theorem steinDeltaHat_const_mul {ι : Type*} [Fintype ι] (x : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    steinDeltaHat (fun i ↦ c * x i) = steinDeltaHat x := by
  rw [steinDeltaHat_apply, steinDeltaHat_apply, steinUStatOne_const_mul x hc.le,
    ProbabilityTheory.unbiasedSampleVariance_const_mul c x]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  by_cases hS : ProbabilityTheory.unbiasedSampleVariance x = 0
  · simp [hS]
  · field_simp [hc2, hS]

/-- Strict positive-scale invariance of `steinDeltaHat` under division by `s > 0`. -/
theorem steinDeltaHat_div_const {ι : Type*} [Fintype ι] (x : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    steinDeltaHat (fun i ↦ x i / s) = steinDeltaHat x := by
  have hrew : (fun i : ι ↦ x i / s) = fun i ↦ s⁻¹ * x i := funext fun i ↦ by ring
  rw [hrew, steinDeltaHat_const_mul x (inv_pos.mpr hs)]

end ScaleInvariance

/-! ### 2. Remark 1: Location-Shift Identity, Affine Invariance, and Composite-Normal Pivotality -/

section Remark1CenteredTest

/-- Pointwise location-shift identity for `steinKernel`:
`h(a - m, b - m) = h(a, b) + m * |a - b|`. -/
theorem steinKernel_sub_const (a b m : ℝ) :
    steinKernel ![a - m, b - m] = steinKernel ![a, b] + m * absDiffKernel ![a, b] := by
  simp only [steinKernel_apply, absDiffKernel_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [min_sub_sub_right]
  have hab : a + b - 2 * min a b = |a - b| := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  calc
    (min a b - m) ^ 2 - (a - m) * (b - m)
        = (min a b ^ 2 - a * b) + m * (a + b - 2 * min a b) := by ring
    _ = (min a b ^ 2 - a * b) + m * |a - b| := by rw [hab]

private lemma steinKernel_fun_sub_const (y : Fin 2 → ℝ) (m : ℝ) :
    steinKernel (fun i ↦ y i - m) = steinKernel y + m * absDiffKernel y := by
  have hy : y = ![y 0, y 1] := by funext i; fin_cases i <;> rfl
  have hsub : (fun i : Fin 2 ↦ y i - m) = ![y 0 - m, y 1 - m] := by
    funext i; fin_cases i <;> rfl
  rw [hsub, steinKernel_sub_const (y 0) (y 1) m, ← hy]

/-- Exact finite-sample location-shift identity for `steinUStatOne`:
`steinUStatOne (x - m) = steinUStatOne x + m * orderedUStatistic absDiffKernel x`. -/
theorem steinUStatOne_sub_const {ι : Type*} [Fintype ι] (x : ι → ℝ) (m : ℝ) :
    steinUStatOne (fun i ↦ x i - m) =
      steinUStatOne x + m * ProbabilityTheory.orderedUStatistic absDiffKernel x := by
  have hcomp : steinUStatOne (fun i ↦ x i - m) =
      ProbabilityTheory.orderedUStatistic (fun y : Fin 2 → ℝ ↦ steinKernel (fun i ↦ y i - m))
        x := by
    simp only [steinUStatOne_apply, ProbabilityTheory.orderedUStatistic_def]
    rfl
  have hkern : (fun y : Fin 2 → ℝ ↦ steinKernel (fun i ↦ y i - m)) =
      fun y ↦ steinKernel y + m • absDiffKernel y := by
    funext y
    simpa [smul_eq_mul] using steinKernel_fun_sub_const y m
  rw [hcomp, hkern, ProbabilityTheory.orderedUStatistic_add,
    ProbabilityTheory.orderedUStatistic_smul, ← steinUStatOne_apply, smul_eq_mul]

/-- Exact centering identity for `steinUStatOne` under Remark 1's transformation
`Y_i = X_i - X̄` (`ProbabilityTheory.centerVec x`). -/
theorem steinUStatOne_centerVec {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    steinUStatOne (ProbabilityTheory.centerVec x) =
      steinUStatOne x +
        ProbabilityTheory.sampleMean x * ProbabilityTheory.orderedUStatistic absDiffKernel x := by
  simpa only [ProbabilityTheory.centerVec_def] using
    steinUStatOne_sub_const x (ProbabilityTheory.sampleMean x)

/-- Strict location invariance of Remark 1's centered test statistic
`x ↦ steinDeltaHat (centerVec x)`. -/
theorem steinDeltaHat_centerVec_add_const {ι : Type*} [Fintype ι] (x : ι → ℝ) (b : ℝ) :
    steinDeltaHat (ProbabilityTheory.centerVec (fun i ↦ x i + b)) =
      steinDeltaHat (ProbabilityTheory.centerVec x) := by
  rw [ProbabilityTheory.centerVec_add_const]

/-- Strict positive-scale invariance of Remark 1's centered test statistic
`x ↦ steinDeltaHat (centerVec x)`. -/
theorem steinDeltaHat_centerVec_const_mul {ι : Type*} [Fintype ι] (x : ι → ℝ) {a : ℝ}
    (ha : 0 < a) :
    steinDeltaHat (ProbabilityTheory.centerVec (fun i ↦ a * x i)) =
      steinDeltaHat (ProbabilityTheory.centerVec x) := by
  have hcv : ProbabilityTheory.centerVec (fun i ↦ a * x i) =
      fun i ↦ a * ProbabilityTheory.centerVec x i := by
    ext i
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun (ProbabilityTheory.centerVec_const_mul a x) i
  rw [hcv, steinDeltaHat_const_mul _ ha]

/-- **Remark 1** (location-scale invariance): for every positive scale `a > 0` and shift `b : ℝ`,
Remark 1's centered statistic `steinDeltaHat (centerVec x)` is strictly invariant under
`x i ↦ a * x i + b`. -/
theorem steinDeltaHat_centerVec_affine {ι : Type*} [Fintype ι] (x : ι → ℝ) {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    steinDeltaHat (ProbabilityTheory.centerVec (fun i ↦ a * x i + b)) =
      steinDeltaHat (ProbabilityTheory.centerVec x) := by
  rw [steinDeltaHat_centerVec_add_const (fun i ↦ a * x i) b,
    steinDeltaHat_centerVec_const_mul x ha]

/-- **Remark 1** (exact composite-normal pivotality): for every sample size `n`, mean `m : ℝ`,
and variance `v ≠ 0`, the distribution of Remark 1's centered test statistic
`steinDeltaHat (centerVec x)` under `(gaussianReal m v)^{\otimes n}` coincides identically with its
distribution under `(gaussianReal 0 1)^{\otimes n}`. -/
theorem map_steinDeltaHat_centerVec_gaussianReal (n : ℕ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal m v).map
        (fun x : Fin n → ℝ ↦ steinDeltaHat (ProbabilityTheory.centerVec x)) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun x : Fin n → ℝ ↦ steinDeltaHat (ProbabilityTheory.centerVec x)) := by
  let σ : ℝ := √(v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg v)
  let aff1 : ℝ → ℝ := fun z ↦ σ * z + m
  have hmap1 : (gaussianReal 0 1).map aff1 = gaussianReal m v := by
    have hm := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 (1 : ℝ≥0) m σ
    have hfun : aff1 = fun z ↦ m + σ * z := funext fun z ↦ add_comm _ _
    rw [hfun]
    convert hm using 2
    · ring
    · ext; simp [hσ_sq]
  let affN : (Fin n → ℝ) → (Fin n → ℝ) := fun z i ↦ aff1 (z i)
  have hmpN : MeasurePreserving affN (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal m v) := by
    have h1 : ∀ _i : Fin n, MeasurePreserving aff1 (gaussianReal 0 1) (gaussianReal m v) := fun _ ↦
      ⟨by dsimp only [aff1]; fun_prop, hmap1⟩
    exact MeasureTheory.measurePreserving_pi _ _ h1
  have hmeas_u1 : Measurable (steinUStatOne : (Fin n → ℝ) → ℝ) := by
    have hfun : (steinUStatOne : (Fin n → ℝ) → ℝ) = fun x ↦
        ((Fintype.card (Fin 2 ↪ Fin n) : ℕ) : ℝ)⁻¹ *
          ∑ e : Fin 2 ↪ Fin n, steinKernel (x ∘ e) := funext fun x ↦ by
      simp [steinUStatOne_apply, ProbabilityTheory.orderedUStatistic_def, smul_eq_mul]
    rw [hfun]
    refine measurable_const.mul
      (Finset.measurable_fun_sum (Finset.univ : Finset (Fin 2 ↪ Fin n)) fun e _ ↦ ?_)
    exact measurable_steinKernel.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j))
  have hmeas_hat : Measurable (steinDeltaHat : (Fin n → ℝ) → ℝ) := by
    have hfun : (steinDeltaHat : (Fin n → ℝ) → ℝ) = fun x ↦
        steinUStatOne x / (2 * ProbabilityTheory.unbiasedSampleVariance x) - 1 / 2 :=
      steinDeltaHat_def
    rw [hfun]
    exact (hmeas_u1.div (measurable_const.mul
      ProbabilityTheory.measurable_unbiasedSampleVariance)).sub measurable_const
  have hmeas_cv : Measurable (ProbabilityTheory.centerVec : (Fin n → ℝ) → (Fin n → ℝ)) := by
    have hmean : Measurable (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) :=
      (Finset.measurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        measurable_pi_apply i).div_const _
    exact measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).sub hmean
  change (Measure.pi fun _ : Fin n ↦ gaussianReal m v).map
      (steinDeltaHat ∘ ProbabilityTheory.centerVec) =
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
      (steinDeltaHat ∘ ProbabilityTheory.centerVec)
  rw [← hmpN.map_eq, Measure.map_map (hmeas_hat.comp hmeas_cv) hmpN.measurable]
  congr 1
  funext z
  exact steinDeltaHat_centerVec_affine z hσ_pos m

end Remark1CenteredTest

end Papers.arxiv_2001_07932

end
