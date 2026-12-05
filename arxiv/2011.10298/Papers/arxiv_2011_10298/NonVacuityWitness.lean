module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Andrea Zanelli, Quoc
   Tran-Dinh, Moritz Diehl, Frank Hutter, "Convergence Analysis of Homotopy-SGD for non-convex
   optimization", arXiv:2011.10298 (v1), https://arxiv.org/abs/2011.10298. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10298.LinearConvergence
public import Papers.arxiv_2011_10298.RemarksAndModels
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Intended-Domain Non-Vacuity Model and Joint Witness (`arXiv:2011.10298v1`)

Constructs the concrete 2-component non-convex finite-sum homotopy objective `sinPerturbObj`
($f(w, \lambda) = \frac{1}{2}\sum_{j=0}^1 f_j(w, \lambda) = \frac{w^2}{2} -
\frac{1}{10}\lambda_0 \sin w$ on $E = \mathbb{R}$, $\lambda \in [0, 1]^1$) with moving
minimizer track `sinPerturbSolTrack` ($w^*(0) = 0 \neq w^*(1)$), mini-batch stochastic gradient
oracle ($N = 2$, $M = 1$, positive variance $\sigma^2 = 1$), and product probability space
`Measure.pi` on `Fin 4 → Bool`:

- Proves `HasRegularSolLoc`, `IsParamLipschitz`, `IsOptValLipschitz`, `HasParamLipschitzGrad`,
  `TauCeti.IsPolyakLojasiewicz` (both for $\mu = 7/10$ and $\mu = 1/2$), and
  `HasBoundedGradVariance` globally on $\mathbb{R} \times [0, 1]^1$.
- `exists_hsgd_joint_nonvacuity_witness`: verifies joint satisfiability of **all** assumptions
  (including `iIndepFun`, `IndepFun`, `HasStepBoundedVariance` via
  `hsgdIter_memLp_and_stepBoundedVariance`, and `HasExpectedPL`) and discharges
  `hsgd_linear_convergence` along a full Algorithm 1 schedule from $\lambda_0 = 0$ to
  $\lambda_2 = 1$.

## Main declarations

- `Papers.arxiv_2011_10298.sinPerturbObj`, `Papers.arxiv_2011_10298.sinPerturbGrad`,
  `Papers.arxiv_2011_10298.sinPerturbStochGrad`,
  `Papers.arxiv_2011_10298.sinPerturbSolTrack`.
- `Papers.arxiv_2011_10298.sinPerturbObj_regularity0`,
  `Papers.arxiv_2011_10298.sinPerturbObj_regularity1`,
  `Papers.arxiv_2011_10298.sinPerturbObj_regularity2`,
  `Papers.arxiv_2011_10298.sinPerturbObj_hasLipschitzGrad`,
  `Papers.arxiv_2011_10298.sinPerturbObj_hasBoundedGradVariance`,
  `Papers.arxiv_2011_10298.sinPerturbObj_isPolyakLojasiewicz_sevenTenths`,
  `Papers.arxiv_2011_10298.sinPerturbObj_isPolyakLojasiewicz`.
- `Papers.arxiv_2011_10298.exists_hsgd_joint_nonvacuity_witness`.

## Source correspondence

- Joint satisfiability of Assumptions 3.1–3.6 and Theorem 3.11
  (`iclr2021_conference.tex:206-277, 347-362`): `exists_hsgd_joint_nonvacuity_witness`.

## Formalization notes

None in this module; see `Papers/arxiv_2011_10298/Counterexamples.lean` and
`## Formalization Notes` in `Papers/arxiv_2011_10298/README.md` for Theorem 3.11 counterexamples
built on `sinPerturbObj`. -/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

section SinPerturbModel

/-- Two-component finite-sum homotopy objective
$f(w, \lambda) = \frac{1}{2}\sum_{j=0}^1 f_j(w, \lambda) =
\frac{w^2}{2} - \frac{1}{10}\lambda_0 \sin(w)$ on $\mathbb{R} \times [0, 1]^1$. -/
def sinPerturbObj (w : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  TauCeti.finiteSumObj
    (fun (j : Fin 2) x ↦
      if j = 0 then x ^ 2 / 2 - (1 / 10) * lam 0 * Real.sin x + x
      else x ^ 2 / 2 - (1 / 10) * lam 0 * Real.sin x - x) w

/-- Exact gradient $\nabla_w f(w, \lambda) = w - \frac{1}{10}\lambda_0 \cos(w)$ of
`sinPerturbObj`. -/
def sinPerturbGrad (w : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  TauCeti.finiteSumGrad
    (fun (j : Fin 2) x ↦
      if j = 0 then x - (1 / 10) * lam 0 * Real.cos x + 1
      else x - (1 / 10) * lam 0 * Real.cos x - 1) w

/-- Mini-batch stochastic gradient estimator ($N = 2$, $M = 1$) for `sinPerturbObj`, selecting
component $0$ when `b = true` and component $1$ when `b = false`. -/
def sinPerturbStochGrad (w : ℝ) (b : Bool) (lam : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  miniBatchGrad
    (fun (j : Fin 2) x ↦
      if j = 0 then x - (1 / 10) * lam 0 * Real.cos x + 1
      else x - (1 / 10) * lam 0 * Real.cos x - 1) 1 w (if b then ![1, 0] else ![0, 1])

/-- Closed-form identity for `sinPerturbObj`:
`sinPerturbObj w lam = w ^ 2 / 2 - (1 / 10) * lam 0 * Real.sin w`. -/
theorem sinPerturbObj_eq (w : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) :
    sinPerturbObj w lam = w ^ 2 / 2 - (1 / 10) * lam 0 * Real.sin w := by
  simp only [sinPerturbObj, TauCeti.finiteSumObj_def, Fin.sum_univ_two]
  norm_num [Fin.ext_iff]
  ring

/-- Closed-form identity for `sinPerturbGrad`:
`sinPerturbGrad w lam = w - (1 / 10) * lam 0 * Real.cos w`. -/
theorem sinPerturbGrad_eq (w : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) :
    sinPerturbGrad w lam = w - (1 / 10) * lam 0 * Real.cos w := by
  simp only [sinPerturbGrad, TauCeti.finiteSumGrad_def, Fin.sum_univ_two, smul_eq_mul]
  norm_num [Fin.ext_iff]
  ring

/-- Closed-form identity for `sinPerturbStochGrad`:
`sinPerturbStochGrad w b lam = if b then sinPerturbGrad w lam + 1 else sinPerturbGrad w lam - 1`. -/
theorem sinPerturbStochGrad_eq (w : ℝ) (b : Bool) (lam : EuclideanSpace ℝ (Fin 1)) :
    sinPerturbStochGrad w b lam =
      if b then sinPerturbGrad w lam + 1 else sinPerturbGrad w lam - 1 := by
  cases b <;>
    simp [sinPerturbStochGrad, miniBatchGrad_apply, Fin.sum_univ_two, sinPerturbGrad_eq]

private lemma abs_tenth_mul_cos_sub_le {lam : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam ∈ EuclideanSpace.unitCube 1) (x y : ℝ) :
    |(1 / 10 : ℝ) * lam 0 * (Real.cos x - Real.cos y)| ≤ (1 / 10) * |x - y| := by
  have hlam0 := hlam 0
  have hcos : |Real.cos x - Real.cos y| ≤ |x - y| := Real.abs_cos_sub_cos_le x y
  have hlam_abs : |lam 0| ≤ 1 := abs_le.mpr ⟨by linarith [hlam0.1], hlam0.2⟩
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  calc (1 / 10 : ℝ) * |lam 0| * |Real.cos x - Real.cos y|
      ≤ (1 / 10) * 1 * |x - y| :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlam_abs (by norm_num)) hcos (abs_nonneg _)
          (by norm_num)
    _ = (1 / 10) * |x - y| := by ring

private lemma sinPerturbObj_hasLipschitzGrad_elevenTenths {lam : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam ∈ EuclideanSpace.unitCube 1) :
    TauCeti.HasLipschitzGrad (11 / 10) (fun w ↦ sinPerturbObj w lam)
      (fun w ↦ sinPerturbGrad w lam) := by
  refine ⟨by norm_num, fun w ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasDerivAt (fun x : ℝ ↦ sinPerturbObj x lam) (sinPerturbGrad w lam) w := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - (1 / 10) * lam 0 * Real.sin x)
          (((2 : ℕ) * w ^ (2 - 1) / 2) - (1 / 10) * lam 0 * Real.cos w) w :=
        (((hasDerivAt_pow 2 w).div_const 2).sub
          ((Real.hasDerivAt_sin w).const_mul ((1 / 10) * lam 0)))
      have hfun : (fun x : ℝ ↦ sinPerturbObj x lam) =
          fun x ↦ x ^ 2 / 2 - (1 / 10) * lam 0 * Real.sin x := by
        ext x; exact sinPerturbObj_eq x lam
      rw [hfun]
      convert h1 using 1
      rw [sinPerturbGrad_eq]; ring
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp
  · dsimp only
    rw [sinPerturbGrad_eq, sinPerturbGrad_eq]
    have hdiff : (x - (1 / 10) * lam 0 * Real.cos x) - (y - (1 / 10) * lam 0 * Real.cos y) =
        (x - y) - (1 / 10) * lam 0 * (Real.cos x - Real.cos y) := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff]
    linarith [abs_sub (x - y) ((1 / 10) * lam 0 * (Real.cos x - Real.cos y)),
      abs_tenth_mul_cos_sub_le hlam x y]

/-- For every $\lambda \in [0, 1]^1$, `sinPerturbObj` has $2$-Lipschitz gradient
`sinPerturbGrad`. -/
theorem sinPerturbObj_hasLipschitzGrad {lam : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam ∈ EuclideanSpace.unitCube 1) :
    TauCeti.HasLipschitzGrad 2 (fun w ↦ sinPerturbObj w lam) (fun w ↦ sinPerturbGrad w lam) := by
  have hs := sinPerturbObj_hasLipschitzGrad_elevenTenths hlam
  refine ⟨by norm_num, hs.hasFDerivAt, fun x y ↦ ?_⟩
  linarith [hs.lipschitz x y, norm_nonneg (x - y)]

private lemma sinPerturbGrad_strict_monotone {lam : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam ∈ EuclideanSpace.unitCube 1) {x y : ℝ} :
    (9 / 10 : ℝ) * |x - y| ≤ |sinPerturbGrad x lam - sinPerturbGrad y lam| := by
  rw [sinPerturbGrad_eq, sinPerturbGrad_eq]
  have hdiff : (x - (1 / 10) * lam 0 * Real.cos x) - (y - (1 / 10) * lam 0 * Real.cos y) =
      (x - y) - (1 / 10) * lam 0 * (Real.cos x - Real.cos y) := by ring
  rw [hdiff]
  have hrev := abs_sub_abs_le_abs_sub (x - y) ((1 / 10) * lam 0 * (Real.cos x - Real.cos y))
  linarith [abs_tenth_mul_cos_sub_le hlam x y]

private lemma sinPerturbGrad_mul_sub_nonneg {lam : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam ∈ EuclideanSpace.unitCube 1) {x y : ℝ} (hxy : x ≤ y) :
    (9 / 10 : ℝ) * (y - x) ≤ sinPerturbGrad y lam - sinPerturbGrad x lam := by
  rw [sinPerturbGrad_eq, sinPerturbGrad_eq]
  have hbd := abs_tenth_mul_cos_sub_le hlam y x
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hbd
  linarith [(abs_le.mp hbd).2]

/-- Existence of a stationary point $w^*(\lambda)$ with $\nabla_w f(w^*(\lambda), \lambda) = 0$
for `sinPerturbObj`. -/
theorem exists_sinPerturb_zero_grad_any (lam : EuclideanSpace ℝ (Fin 1)) :
    ∃ wStar : ℝ, sinPerturbGrad wStar lam = 0 := by
  let R : ℝ := 1 + |lam 0| / 10
  have hR_le : (-R : ℝ) ≤ R := by dsimp only [R]; linarith [abs_nonneg (lam 0)]
  have hcont : ContinuousOn (fun w : ℝ ↦ sinPerturbGrad w lam) (Icc (-R) R) := by
    have hfun : (fun w : ℝ ↦ sinPerturbGrad w lam) =
        fun w ↦ w - (1 / 10) * lam 0 * Real.cos w := by
      ext w; exact sinPerturbGrad_eq w lam
    rw [hfun]
    fun_prop
  have hbd_negR : |(1 / 10) * lam 0 * Real.cos (-R)| ≤ |lam 0| / 10 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    calc (1 / 10 : ℝ) * |lam 0| * |Real.cos (-R)|
        ≤ (1 / 10) * |lam 0| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (mul_nonneg (by norm_num) (abs_nonneg _))
      _ = |lam 0| / 10 := by ring
  have hbd_R : |(1 / 10) * lam 0 * Real.cos R| ≤ |lam 0| / 10 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    calc (1 / 10 : ℝ) * |lam 0| * |Real.cos R|
        ≤ (1 / 10) * |lam 0| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (mul_nonneg (by norm_num) (abs_nonneg _))
      _ = |lam 0| / 10 := by ring
  have hneg : sinPerturbGrad (-R) lam ≤ 0 := by
    rw [sinPerturbGrad_eq]
    dsimp only [R]
    linarith [(abs_le.mp hbd_negR).1]
  have hpos : 0 ≤ sinPerturbGrad R lam := by
    rw [sinPerturbGrad_eq]
    dsimp only [R]
    linarith [(abs_le.mp hbd_R).2]
  have hmem : (0 : ℝ) ∈ (fun w : ℝ ↦ sinPerturbGrad w lam) '' Icc (-R) R :=
    intermediate_value_Icc hR_le hcont ⟨hneg, hpos⟩
  rcases hmem with ⟨wStar, _, hgrad0⟩
  exact ⟨wStar, hgrad0⟩

/-- Unique stationary point / global minimizer track $w^*(\lambda)$ of `sinPerturbObj` as a
function of $\lambda$. -/
def sinPerturbSolTrack (lam : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (exists_sinPerturb_zero_grad_any lam).choose

/-- At every $\lambda$, `sinPerturbGrad (sinPerturbSolTrack lam) lam = 0`. -/
theorem sinPerturbSolTrack_grad_eq_zero (lam : EuclideanSpace ℝ (Fin 1)) :
    sinPerturbGrad (sinPerturbSolTrack lam) lam = 0 :=
  (exists_sinPerturb_zero_grad_any lam).choose_spec

/-- Uniqueness of stationary points of `sinPerturbObj` on $\lambda \in [0, 1]^1$. -/
theorem sinPerturbSolTrack_eq_of_grad_eq_zero {lam : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam ∈ EuclideanSpace.unitCube 1) {y : ℝ} (hy : sinPerturbGrad y lam = 0) :
    y = sinPerturbSolTrack lam := by
  have hmono := sinPerturbGrad_strict_monotone hlam (x := y) (y := sinPerturbSolTrack lam)
  rw [hy, sinPerturbSolTrack_grad_eq_zero lam, sub_zero, abs_zero] at hmono
  have h0 : |y - sinPerturbSolTrack lam| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

/-- Global minimality of `sinPerturbSolTrack lam` for `sinPerturbObj` on $\lambda \in [0, 1]^1$. -/
theorem sinPerturbSolTrack_isMinOn {lam : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam ∈ EuclideanSpace.unitCube 1) :
    IsMinOn (fun w ↦ sinPerturbObj w lam) Set.univ (sinPerturbSolTrack lam) := by
  intro w _
  dsimp only
  set w₀ := sinPerturbSolTrack lam
  change sinPerturbObj w₀ lam ≤ sinPerturbObj w lam
  have hs := sinPerturbObj_hasLipschitzGrad hlam
  have hgrad0 : sinPerturbGrad w₀ lam = 0 := sinPerturbSolTrack_grad_eq_zero lam
  rcases le_total w₀ w with hle | hle
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hmvt := exists_hasDerivAt_eq_slope (fun x ↦ sinPerturbObj x lam)
        (fun x ↦ sinPerturbGrad x lam) hlt
        (fun x _ ↦ hs.continuous.continuousWithinAt)
        (fun x _ ↦ by
          have hf := (hs.hasFDerivAt x).hasDerivAt
          simpa using hf)
      rcases hmvt with ⟨c, hc, hslope⟩
      have hgrad_c : 0 ≤ sinPerturbGrad c lam := by
        have h1 := sinPerturbGrad_mul_sub_nonneg hlam hc.1.le
        linarith [hgrad0, hc.1, h1]
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      linarith [hslope, mul_nonneg hgrad_c (sub_pos.mpr hlt).le]
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hmvt := exists_hasDerivAt_eq_slope (fun x ↦ sinPerturbObj x lam)
        (fun x ↦ sinPerturbGrad x lam) hlt
        (fun x _ ↦ hs.continuous.continuousWithinAt)
        (fun x _ ↦ by
          have hf := (hs.hasFDerivAt x).hasDerivAt
          simpa using hf)
      rcases hmvt with ⟨c, hc, hslope⟩
      have hgrad_c : sinPerturbGrad c lam ≤ 0 := by
        have h1 := sinPerturbGrad_mul_sub_nonneg hlam hc.2.le
        linarith [hgrad0, hc.2, h1]
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      have hneg : 0 ≤ sinPerturbGrad c lam * (w - w₀) :=
        mul_nonneg_of_nonpos_of_nonpos hgrad_c (sub_neg.mpr hlt).le
      linarith [hslope, hneg]

private lemma sinPerturbSolTrack_lipschitz :
    ∀ lam₁ ∈ EuclideanSpace.unitCube 1, ∀ lam₂ ∈ EuclideanSpace.unitCube 1,
      ‖sinPerturbSolTrack lam₁ - sinPerturbSolTrack lam₂‖ ≤ (1 / 9 : ℝ) * ‖lam₁ - lam₂‖ := by
  intro lam₁ h₁ lam₂ h₂
  set w₁ := sinPerturbSolTrack lam₁
  set w₂ := sinPerturbSolTrack lam₂
  have hg₁ : sinPerturbGrad w₁ lam₁ = 0 := sinPerturbSolTrack_grad_eq_zero lam₁
  have hg₂ : sinPerturbGrad w₂ lam₂ = 0 := sinPerturbSolTrack_grad_eq_zero lam₂
  rw [sinPerturbGrad_eq] at hg₁ hg₂
  have hw₁ : w₁ = (1 / 10) * lam₁ 0 * Real.cos w₁ := by linarith
  have hw₂ : w₂ = (1 / 10) * lam₂ 0 * Real.cos w₂ := by linarith
  have hdiff : w₁ - w₂ =
      (1 / 10) * ((lam₁ 0 - lam₂ 0) * Real.cos w₁ + lam₂ 0 * (Real.cos w₁ - Real.cos w₂)) := by
    calc w₁ - w₂ = (1 / 10) * lam₁ 0 * Real.cos w₁ - (1 / 10) * lam₂ 0 * Real.cos w₂ := by
          rw [← hw₁, ← hw₂]
      _ = (1 / 10) * ((lam₁ 0 - lam₂ 0) * Real.cos w₁ +
          lam₂ 0 * (Real.cos w₁ - Real.cos w₂)) := by ring
  have hlam₂_abs : |lam₂ 0| ≤ 1 := abs_le.mpr ⟨by linarith [(h₂ 0).1], (h₂ 0).2⟩
  have hcos1 : |Real.cos w₁| ≤ 1 := Real.abs_cos_le_one w₁
  have hcos_lip : |Real.cos w₁ - Real.cos w₂| ≤ |w₁ - w₂| := Real.abs_cos_sub_cos_le w₁ w₂
  have hnorm_lam : |lam₁ 0 - lam₂ 0| = ‖lam₁ - lam₂‖ := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have habs : |w₁ - w₂| ≤ (1 / 10) * (‖lam₁ - lam₂‖ + |w₁ - w₂|) := by
    have htri := abs_add_le ((lam₁ 0 - lam₂ 0) * Real.cos w₁) (lam₂ 0 * (Real.cos w₁ - Real.cos w₂))
    have hterm1 : |(lam₁ 0 - lam₂ 0) * Real.cos w₁| ≤ ‖lam₁ - lam₂‖ := by
      rw [abs_mul, hnorm_lam]
      calc ‖lam₁ - lam₂‖ * |Real.cos w₁| ≤ ‖lam₁ - lam₂‖ * 1 :=
            mul_le_mul_of_nonneg_left hcos1 (norm_nonneg _)
        _ = ‖lam₁ - lam₂‖ := mul_one _
    have hterm2 : |lam₂ 0 * (Real.cos w₁ - Real.cos w₂)| ≤ |w₁ - w₂| := by
      rw [abs_mul]
      calc |lam₂ 0| * |Real.cos w₁ - Real.cos w₂| ≤ 1 * |w₁ - w₂| :=
            mul_le_mul hlam₂_abs hcos_lip (abs_nonneg _) zero_le_one
        _ = |w₁ - w₂| := one_mul _
    calc |w₁ - w₂|
        = (1 / 10) * |(lam₁ 0 - lam₂ 0) * Real.cos w₁ + lam₂ 0 * (Real.cos w₁ - Real.cos w₂)| := by
          rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      _ ≤ (1 / 10) * (|(lam₁ 0 - lam₂ 0) * Real.cos w₁| +
          |lam₂ 0 * (Real.cos w₁ - Real.cos w₂)|) :=
          mul_le_mul_of_nonneg_left htri (by norm_num)
      _ ≤ (1 / 10) * (‖lam₁ - lam₂‖ + |w₁ - w₂|) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by norm_num)
  rw [Real.norm_eq_abs]
  linarith

/-- Assumption 3.1 (`HasRegularSolLoc`) holds for `sinPerturbObj` on
`Set.univ ×ˢ EuclideanSpace.unitCube 1`. -/
theorem sinPerturbObj_regularity0 :
    let S : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := Set.univ ×ˢ EuclideanSpace.unitCube 1
    let fStar : EuclideanSpace ℝ (Fin 1) → ℝ := fun lam ↦ sinPerturbObj (sinPerturbSolTrack lam) lam
    HasRegularSolLoc S sinPerturbObj fStar := by
  intro S fStar
  refine ⟨Subset.rfl, fun lam hlam ↦ ?_, ?_, fun lam hlam y hy ↦ ?_⟩
  · have hslice : localizedSolSet S sinPerturbObj lam = {sinPerturbSolTrack lam} := by
      ext y
      simp only [mem_localizedSolSet_iff, S, Set.mem_prod, Set.mem_univ, true_and,
        mem_singleton_iff]
      refine ⟨fun ⟨_, hymin⟩ ↦ ?_, fun hy ↦ ?_⟩
      · have hs := sinPerturbObj_hasLipschitzGrad hlam
        have hd : HasDerivAt (fun w ↦ sinPerturbObj w lam) (sinPerturbGrad y lam) y := by
          simpa using (hs.hasFDerivAt y).hasDerivAt
        have hgrad0 : sinPerturbGrad y lam = 0 := IsLocalMin.hasDerivAt_eq_zero hymin hd
        exact sinPerturbSolTrack_eq_of_grad_eq_zero hlam hgrad0
      · subst hy
        exact ⟨hlam, (sinPerturbSolTrack_isMinOn hlam).isLocalMin Filter.univ_mem⟩
    rw [hslice]
    exact isConnected_singleton
  · have hgraph : solutionGraph S sinPerturbObj =
        (fun lam ↦ (sinPerturbSolTrack lam, lam)) '' EuclideanSpace.unitCube 1 := by
      ext p
      simp only [mem_solutionGraph_iff, mem_localizedSolSet_iff, S, Set.mem_prod, Set.mem_univ,
        Set.mem_image]
      constructor
      · rintro ⟨hp2, ⟨_, hymin⟩⟩
        have hs := sinPerturbObj_hasLipschitzGrad hp2
        have hd : HasDerivAt (fun w ↦ sinPerturbObj w p.2) (sinPerturbGrad p.1 p.2) p.1 := by
          simpa using (hs.hasFDerivAt p.1).hasDerivAt
        have hgrad0 : sinPerturbGrad p.1 p.2 = 0 := IsLocalMin.hasDerivAt_eq_zero hymin hd
        exact ⟨p.2, hp2, Prod.ext (sinPerturbSolTrack_eq_of_grad_eq_zero hp2 hgrad0).symm rfl⟩
      · rintro ⟨lam, hlam, rfl⟩
        exact ⟨hlam, ⟨trivial, hlam⟩, (sinPerturbSolTrack_isMinOn hlam).isLocalMin Filter.univ_mem⟩
    rw [hgraph]
    have hcont :
        ContinuousOn (fun lam ↦ (sinPerturbSolTrack lam, lam)) (EuclideanSpace.unitCube 1) := by
      refine ContinuousOn.prodMk ?_ continuousOn_id
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      refine ⟨9 * ε, by linarith, fun y hy hxy ↦ ?_⟩
      have hlip := sinPerturbSolTrack_lipschitz y hy x hx
      rw [dist_eq_norm] at hxy ⊢
      linarith
    exact IsConnected.image (isConnected_unitCube 1) _ hcont
  · simp only [mem_localizedSolSet_iff, S, Set.mem_prod, Set.mem_univ] at hy
    have hs := sinPerturbObj_hasLipschitzGrad hlam
    have hd : HasDerivAt (fun w ↦ sinPerturbObj w lam) (sinPerturbGrad y lam) y := by
      simpa using (hs.hasFDerivAt y).hasDerivAt
    have hgrad0 : sinPerturbGrad y lam = 0 := IsLocalMin.hasDerivAt_eq_zero hy.2 hd
    rw [sinPerturbSolTrack_eq_of_grad_eq_zero hlam hgrad0]

/-- Assumption 3.2 (`IsParamLipschitz`) holds for `sinPerturbObj` with $\delta = 1/10$. -/
theorem sinPerturbObj_regularity1 :
    IsParamLipschitz sinPerturbObj (1 / 10) := by
  refine ⟨by norm_num, fun w lam₁ _ lam₂ _ ↦ ?_⟩
  rw [sinPerturbObj_eq, sinPerturbObj_eq]
  have hdiff : (w ^ 2 / 2 - (1 / 10) * lam₁ 0 * Real.sin w) -
      (w ^ 2 / 2 - (1 / 10) * lam₂ 0 * Real.sin w) =
      -((1 / 10) * (lam₁ 0 - lam₂ 0) * Real.sin w) := by ring
  have hnorm : |lam₁ 0 - lam₂ 0| = ‖lam₁ - lam₂‖ := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  rw [hdiff, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10), hnorm]
  calc (1 / 10 : ℝ) * ‖lam₁ - lam₂‖ * |Real.sin w|
      ≤ (1 / 10) * ‖lam₁ - lam₂‖ * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one w) (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = (1 / 10) * ‖lam₁ - lam₂‖ := mul_one _

/-- Assumption 3.3 (`IsOptValLipschitz`) holds for `sinPerturbObj` along
`sinPerturbSolTrack` with $\gamma = 1/10$. -/
theorem sinPerturbObj_regularity2 :
    IsOptValLipschitz (fun lam ↦ sinPerturbObj (sinPerturbSolTrack lam) lam) (1 / 10) := by
  refine ⟨by norm_num, fun lam₁ h₁ lam₂ h₂ ↦ ?_⟩
  have hmin₁ : sinPerturbObj (sinPerturbSolTrack lam₁) lam₁ ≤
      sinPerturbObj (sinPerturbSolTrack lam₂) lam₁ :=
    sinPerturbSolTrack_isMinOn h₁ (Set.mem_univ _)
  have hmin₂ : sinPerturbObj (sinPerturbSolTrack lam₂) lam₂ ≤
      sinPerturbObj (sinPerturbSolTrack lam₁) lam₂ :=
    sinPerturbSolTrack_isMinOn h₂ (Set.mem_univ _)
  have hreg1 := sinPerturbObj_regularity1.2 (sinPerturbSolTrack lam₂) lam₁ h₁ lam₂ h₂
  have hreg2 := sinPerturbObj_regularity1.2 (sinPerturbSolTrack lam₁) lam₁ h₁ lam₂ h₂
  rw [abs_le] at hreg1 hreg2 ⊢
  constructor <;> linarith

/-- Pointwise PL constant $\mu = 7/10$ for `sinPerturbObj` on $[0, 1]^1$. -/
theorem sinPerturbObj_isPolyakLojasiewicz_sevenTenths {lam : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam ∈ EuclideanSpace.unitCube 1) :
    TauCeti.IsPolyakLojasiewicz (7 / 10) (sinPerturbObj (sinPerturbSolTrack lam) lam)
      (fun w ↦ sinPerturbObj w lam) (fun w ↦ sinPerturbGrad w lam) := by
  refine TauCeti.isPolyakLojasiewicz_iff.mpr ⟨by norm_num, fun w ↦ ?_⟩
  refine ⟨sinPerturbSolTrack_isMinOn hlam (Set.mem_univ w), ?_⟩
  set w₀ := sinPerturbSolTrack lam
  have hmono := sinPerturbGrad_strict_monotone hlam (x := w) (y := w₀)
  rw [sinPerturbSolTrack_grad_eq_zero lam, sub_zero] at hmono
  have hw_le : ‖w - w₀‖ ≤ (10 / 9 : ℝ) * ‖sinPerturbGrad w lam‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hs11 := sinPerturbObj_hasLipschitzGrad_elevenTenths hlam
  have hquad := hs11.sub_le_half_mul_norm_sub_sq_of_isMin (sinPerturbSolTrack_isMinOn hlam) w
  have hsq : ‖w - w₀‖ ^ 2 ≤ ((10 / 9 : ℝ) * ‖sinPerturbGrad w lam‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hw_le 2
  nlinarith [sq_nonneg ‖sinPerturbGrad w lam‖]

/-- Pointwise PL constant $\mu = 1/2$ for `sinPerturbObj` on $[0, 1]^1$. -/
theorem sinPerturbObj_isPolyakLojasiewicz {lam : EuclideanSpace ℝ (Fin 1)}
    (hlam : lam ∈ EuclideanSpace.unitCube 1) :
    TauCeti.IsPolyakLojasiewicz (1 / 2) (sinPerturbObj (sinPerturbSolTrack lam) lam)
      (fun w ↦ sinPerturbObj w lam) (fun w ↦ sinPerturbGrad w lam) :=
  (sinPerturbObj_isPolyakLojasiewicz_sevenTenths hlam).mono (by norm_num) (by norm_num)

/-- Assumption 3.5 (`HasBoundedGradVariance`) holds for the mini-batch stochastic gradient
`sinPerturbStochGrad` under the uniform distribution on `Bool` with $\sigma^2 = 1$. -/
theorem sinPerturbObj_hasBoundedGradVariance :
    HasBoundedGradVariance (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
      sinPerturbStochGrad sinPerturbGrad 1 := by
  let P_bool : Measure Bool := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  have : IsProbabilityMeasure P_bool := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  refine ⟨zero_le_one, fun w lam _ ↦ ⟨Integrable.of_finite, ?_, Integrable.of_finite, ?_⟩⟩
  · have hint : ∫ b, sinPerturbStochGrad w b lam ∂P_bool =
        ∑ b : Bool, P_bool.real {b} • sinPerturbStochGrad w b lam :=
      integral_fintype (f := fun b ↦ sinPerturbStochGrad w b lam) Integrable.of_finite
    rw [hint, Fintype.sum_bool]
    have hp : ∀ b : Bool, P_bool.real {b} = (1 / 2 : ℝ) := fun b ↦ by
      rw [measureReal_def, ProbabilityTheory.uniformOn_univ]
      simp
    rw [hp true, hp false, sinPerturbStochGrad_eq, sinPerturbStochGrad_eq]
    norm_num [smul_eq_mul]; ring
  · have hint : ∫ b, ‖sinPerturbStochGrad w b lam - sinPerturbGrad w lam‖ ^ 2 ∂P_bool =
        ∑ b : Bool, P_bool.real {b} •
          ‖sinPerturbStochGrad w b lam - sinPerturbGrad w lam‖ ^ 2 :=
      integral_fintype
        (f := fun b ↦ ‖sinPerturbStochGrad w b lam - sinPerturbGrad w lam‖ ^ 2)
        Integrable.of_finite
    rw [hint, Fintype.sum_bool]
    have hp : ∀ b : Bool, P_bool.real {b} = (1 / 2 : ℝ) := fun b ↦ by
      rw [measureReal_def, ProbabilityTheory.uniformOn_univ]
      simp
    rw [hp true, hp false, sinPerturbStochGrad_eq, sinPerturbStochGrad_eq]
    norm_num [smul_eq_mul]

/-- **Joint Intended-Domain Non-Vacuity Witness**:
exhibits a genuine 2-component finite-sum homotopy objective
$f(w, \lambda) = \frac{1}{2}\sum_{j=0}^1 f_j(w, \lambda) = \frac{w^2}{2} - \frac{1}{10}
\lambda_0 \sin w$ on $E = \mathbb{R}$, $\lambda \in [0, 1]^1$, with moving minimizers
$w^*(0) = 0 \neq w^*(1)$, mini-batch gradient estimator (`M = 1`, `N = 2`, positive variance
$\sigma^2 = 1$), product probability space `Measure.pi` on `Fin 4 → Bool`, and $n = 2$ homotopy
stages with $k = 2$ inner SGD steps from $\lambda_0 = 0$ to $\lambda_2 = 1$, proving that
**all** assumptions (`HasRegularSolLoc`, `IsParamLipschitz`, `IsOptValLipschitz`,
`HasParamLipschitzGrad`, `HasBoundedGradVariance`, `iIndepFun`, `IndepFun`,
`HasStepBoundedVariance` via `hsgdIter_memLp_and_stepBoundedVariance`,
`HasExpectedPL`, and `IsHomotopySchedule`) and all hypotheses of
`hsgd_optimality_tracking`, `hsgd_linear_convergence`, and
`hsgd_linear_convergence_of_branch_one` are jointly satisfied. -/
theorem exists_hsgd_joint_nonvacuity_witness :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (gradF : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : ℝ → Bool → EuclideanSpace ℝ (Fin 1) → ℝ) (fStar : EuclideanSpace ℝ (Fin 1) → ℝ)
      (S : Set (ℝ × EuclideanSpace ℝ (Fin 1))) (h : ℕ → ℝ)
      (lam : ℕ → EuclideanSpace ℝ (Fin 1)) (w₀ : Ω → ℝ) (ξ : ℕ → ℕ → Ω → Bool)
      (δ γ L σSq B μ α r ρTilde η : ℝ) (k n : ℕ),
      σSq > 0 ∧ n = 2 ∧ k = 2 ∧
      IsHomotopySchedule n h ∧
      (∀ i, lam i = homotopyScalarSeq h i) ∧
      lam 0 = 0 ∧ lam n = targetParam 1 ∧
      localizedSolSet S f (lam 0) ≠ localizedSolSet S f (lam n) ∧
      HasRegularSolLoc S f fStar ∧
      IsParamLipschitz f δ ∧
      IsOptValLipschitz fStar γ ∧
      HasParamLipschitzGrad f gradF L ∧
      HasBoundedGradVariance (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
        g gradF σSq ∧
      StronglyMeasurable w₀ ∧ MemLp w₀ 2 P ∧
      (∀ i < n, ∀ s < k, Measurable (ξ i s)) ∧
      (∀ i < n, StronglyMeasurable (fun p : ℝ × Bool ↦ g p.1 p.2 (lam (i + 1)))) ∧
      ProbabilityTheory.iIndepFun (fun p : Fin n × Fin k ↦ ξ p.1 p.2) P ∧
      ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin n × Fin k) ↦ ξ p.1 p.2 ω) P ∧
      (∀ i < n, ∀ s < k, HasBoundedGradVariance (P.map (ξ i s)) g gradF σSq) ∧
      (∀ i < n, ∀ s < k, HasStepBoundedVariance P f gradF g α (lam (i + 1))
        (hsgdInnerIter g α k lam w₀ ξ i s) (ξ i s) σSq) ∧
      (∀ i < n, ∀ s < k, HasExpectedPL P f gradF fStar B μ σSq
        (hsgdInnerIter g α k lam w₀ ξ i s) (lam (i + 1))) ∧
      (0 < μ ∧ 0 < α ∧ α ≤ 1 / L ∧ α * μ < 1) ∧
      (0 < expectedGap P f fStar w₀ (lam 0) ∧ expectedGap P f fStar w₀ (lam 0) ≤ r) ∧
      (σSq / (2 * μ * (1 - ρTilde)) ≤ r ∧ r ≤ B) ∧
      ((1 - α * μ) ^ k < ρTilde ∧ ρTilde < 1) ∧
      (-Real.log (hsgdLinearConvConst (1 - α * μ) ρTilde δ γ
        (expectedGap P f fStar w₀ (lam 0)) k * ρTilde) ≤ η) ∧
      (∀ i < n, ‖lam (i + 1) - lam i‖ ≤ trackingEps₁ B r δ γ) ∧
      (∀ i < n, ‖lam (i + 1) - lam i‖ ≤ Real.exp (-η * ((i + 1 : ℕ) : ℝ))) ∧
      (∀ i ≤ n, expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤ r ∧
        expectedGap P f fStar (hsgdIter g α k lam w₀ ξ i) (lam i) ≤
          ρTilde ^ i * expectedGap P f fStar w₀ (lam 0) +
            (σSq / (2 * μ)) * ∑ j ∈ Finset.range i, ρTilde ^ j) := by
  let Ω := Fin 4 → Bool
  let mΩ : MeasurableSpace Ω := inferInstance
  let P_bool : Measure Bool := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  have hP_bool : IsProbabilityMeasure P_bool :=
    ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  let P : Measure Ω := Measure.pi (fun _ : Fin 4 ↦ P_bool)
  have hP : IsProbabilityMeasure P := inferInstance
  let h : ℕ → ℝ := fun i ↦ if i = 1 then 3 / 5 else if i = 2 then 2 / 5 else 0
  let lam : ℕ → EuclideanSpace ℝ (Fin 1) := homotopyScalarSeq h
  let w₀ : Ω → ℝ := fun _ ↦ 3
  let ξ : ℕ → ℕ → Ω → Bool := fun i s ω ↦
    match i, s with
    | 0, 0 => ω 0
    | 0, _ => ω 1
    | _, 0 => ω 2
    | _, _ => ω 3
  let δ : ℝ := 1 / 10
  let γ : ℝ := 1 / 10
  let L : ℝ := 2
  let σSq : ℝ := 1
  let B : ℝ := 10
  let μ : ℝ := 1 / 2
  let α : ℝ := 1 / 2
  let r : ℝ := 8
  let ρTilde : ℝ := 4 / 5
  let η : ℝ := Real.log (5 / 4)
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := Set.univ ×ˢ EuclideanSpace.unitCube 1
  let fStar : EuclideanSpace ℝ (Fin 1) → ℝ := fun lam ↦ sinPerturbObj (sinPerturbSolTrack lam) lam
  have hsched : IsHomotopySchedule 2 h := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
      interval_cases i <;> simp [h] <;> norm_num
    · have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
      rw [hIcc, Finset.sum_pair (by omega)]
      simp [h]; norm_num
  have hlam0 : lam 0 = 0 := homotopyScalarSeq_zero h
  have hlam2 : lam 2 = targetParam 1 := homotopyScalarSeq_at_n hsched
  have hlam_mem : ∀ i ≤ 2, lam i ∈ EuclideanSpace.unitCube 1 := fun i hi ↦
    homotopyScalarSeq_mem_unitCube hsched hi
  have hlam1_val : lam 1 = scalarParam (3 / 5) := by
    ext j
    simp only [lam, homotopyScalarSeq_apply, scalarParam_apply]
    have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_singleton]
    simp [h]
  have hw_neq : localizedSolSet S sinPerturbObj (lam 0) ≠
      localizedSolSet S sinPerturbObj (lam 2) := by
    have h0_mem : (0 : ℝ) ∈ localizedSolSet S sinPerturbObj (lam 0) := by
      have h0 : sinPerturbSolTrack (lam 0) = 0 := by
        refine (sinPerturbSolTrack_eq_of_grad_eq_zero (hlam_mem 0 (by omega)) ?_).symm
        simp [hlam0, sinPerturbGrad_eq]
      rw [← h0]
      exact ⟨⟨trivial, hlam_mem 0 (by omega)⟩,
        (sinPerturbSolTrack_isMinOn (hlam_mem 0 (by omega))).isLocalMin Filter.univ_mem⟩
    have h0_not_mem2 : (0 : ℝ) ∉ localizedSolSet S sinPerturbObj (lam 2) := by
      intro hmem
      have hs := sinPerturbObj_hasLipschitzGrad (hlam_mem 2 (by omega))
      have hd : HasDerivAt (fun w ↦ sinPerturbObj w (lam 2)) (sinPerturbGrad 0 (lam 2)) 0 := by
        simpa using (hs.hasFDerivAt 0).hasDerivAt
      have hgrad0 : sinPerturbGrad 0 (lam 2) = 0 :=
        IsLocalMin.hasDerivAt_eq_zero (mem_localizedSolSet_iff.mp hmem).2 hd
      rw [hlam2, sinPerturbGrad_eq] at hgrad0
      norm_num at hgrad0
    intro heq
    rw [← heq] at h0_not_mem2
    exact h0_not_mem2 h0_mem
  have hpi : ProbabilityTheory.iIndepFun (fun idx : Fin 4 ↦ fun ω : Ω ↦ ω idx) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hξ_indep : ProbabilityTheory.iIndepFun (fun p : Fin 2 × Fin 2 ↦ ξ p.1 p.2) P := by
    have hξ_eq : (fun p : Fin 2 × Fin 2 ↦ ξ p.1 p.2) =
        fun p ω ↦ ω (finProdFinEquiv p) := by
      ext p ω
      rcases p with ⟨i, s⟩
      fin_cases i <;> fin_cases s <;> rfl
    rw [hξ_eq]
    exact hpi.precomp (β := fun _ : Fin 4 ↦ Bool) finProdFinEquiv.injective
  have hw₀_indep : ProbabilityTheory.IndepFun w₀ (fun ω (p : Fin 2 × Fin 2) ↦ ξ p.1 p.2 ω) P :=
    ProbabilityTheory.indepFun_const_left _ _
  have hξ_coord : ∀ i < 2, ∀ s < 2, ∃ idx : Fin 4, ξ i s = fun ω ↦ ω idx := by
    intro i hi s hs
    refine ⟨finProdFinEquiv (⟨i, hi⟩, ⟨s, hs⟩), ?_⟩
    ext ω
    interval_cases i <;> interval_cases s <;> rfl
  have hξ_meas : ∀ i < 2, ∀ s < 2, Measurable (ξ i s) := fun i hi s hs ↦ by
    obtain ⟨idx, hidx⟩ := hξ_coord i hi s hs
    rw [hidx]
    exact measurable_pi_apply idx
  have hg_meas : ∀ i < 2,
      StronglyMeasurable (fun p : ℝ × Bool ↦ sinPerturbStochGrad p.1 p.2 (lam (i + 1))) := by
    intro i _
    have hfun : (fun p : ℝ × Bool ↦ sinPerturbStochGrad p.1 p.2 (lam (i + 1))) =
        fun p ↦ if p.2 = true then
          (p.1 - (1 / 10) * lam (i + 1) 0 * Real.cos p.1) + 1
        else (p.1 - (1 / 10) * lam (i + 1) 0 * Real.cos p.1) - 1 := by
      ext p
      cases p.2 <;> simp [sinPerturbStochGrad_eq, sinPerturbGrad_eq]
    rw [hfun]
    have hmeas : Measurable fun p : ℝ × Bool ↦
        if p.2 = true then (p.1 - (1 / 10) * lam (i + 1) 0 * Real.cos p.1) + 1
        else (p.1 - (1 / 10) * lam (i + 1) 0 * Real.cos p.1) - 1 :=
      Measurable.ite (measurable_snd (measurableSet_singleton true))
        (by fun_prop) (by fun_prop)
    exact hmeas.stronglyMeasurable
  have hmap_bool : ∀ i < 2, ∀ s < 2, P.map (ξ i s) = P_bool := fun i hi s hs ↦ by
    obtain ⟨idx, hidx⟩ := hξ_coord i hi s hs
    rw [hidx]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ P_bool) idx).map_eq
  have hbv_map : ∀ i < 2, ∀ s < 2,
      HasBoundedGradVariance (P.map (ξ i s)) sinPerturbStochGrad sinPerturbGrad σSq :=
    fun i hi s hs ↦ by
      rw [hmap_bool i hi s hs]
      exact sinPerturbObj_hasBoundedGradVariance
  have hsmooth : HasParamLipschitzGrad sinPerturbObj sinPerturbGrad L :=
    ⟨by norm_num [L], fun _ hlam ↦ sinPerturbObj_hasLipschitzGrad hlam⟩
  have hbridge := hsgdIter_memLp_and_stepBoundedVariance α 2 2 hlam_mem hsmooth
    stronglyMeasurable_const (memLp_const _) hξ_meas hg_meas hξ_indep hw₀_indep hbv_map
  have hbv : ∀ i < 2, ∀ s < 2, HasStepBoundedVariance P sinPerturbObj sinPerturbGrad
      sinPerturbStochGrad α (lam (i + 1)) (hsgdInnerIter sinPerturbStochGrad α 2 lam w₀ ξ i s)
      (ξ i s) σSq :=
    hbridge.2.2.1
  have hpl : ∀ i < 2, ∀ s < 2, HasExpectedPL P sinPerturbObj sinPerturbGrad fStar B μ σSq
      (hsgdInnerIter sinPerturbStochGrad α 2 lam w₀ ξ i s) (lam (i + 1)) := by
    intro i hi s _
    exact hasExpectedPL_of_isPolyakLojasiewicz
      (sinPerturbObj_isPolyakLojasiewicz (hlam_mem (i + 1) (by omega)))
      (by norm_num [σSq, μ, B]) Integrable.of_finite Integrable.of_finite
  have hgap0_val : expectedGap P sinPerturbObj fStar w₀ (lam 0) = 9 / 2 := by
    have hfstar0 : fStar (lam 0) = 0 := by
      have h0 : sinPerturbSolTrack (lam 0) = 0 := by
        refine (sinPerturbSolTrack_eq_of_grad_eq_zero (hlam_mem 0 (by omega)) ?_).symm
        simp [hlam0, sinPerturbGrad_eq]
      dsimp only [fStar]
      rw [h0, hlam0]
      simp [sinPerturbObj_eq]
    rw [show w₀ = fun _ ↦ (3 : ℝ) from rfl, expectedGap_const, hfstar0, hlam0]
    simp [sinPerturbObj_eq]
    norm_num
  have hη_bound : -Real.log (hsgdLinearConvConst (1 - α * μ) ρTilde δ γ
      (expectedGap P sinPerturbObj fStar w₀ (lam 0)) 2 * ρTilde) ≤ η := by
    rw [hgap0_val]
    have hC1 : hsgdLinearConvConst (1 - α * μ) ρTilde δ γ (9 / 2) 2 = 1 := by
      rw [hsgdLinearConvConst_def, ite_eq_left_iff]
      intro hlt; exfalso; apply hlt; norm_num [α, μ, δ, γ, ρTilde]
    rw [hC1, one_mul]
    have hinv : Real.log (5 / 4 : ℝ) = -Real.log (4 / 5 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [show ρTilde = 4 / 5 from rfl, ← hinv]
  have hdist_eps₁ : ∀ i < 2, ‖lam (i + 1) - lam i‖ ≤ trackingEps₁ B r δ γ := by
    intro i hi
    rw [trackingEps₁_def]
    interval_cases i
    · rw [hlam1_val, hlam0, ← scalarParam_zero, norm_scalarParam_sub]
      norm_num [B, r, δ, γ]
    · rw [hlam2, hlam1_val, ← scalarParam_one, norm_scalarParam_sub]
      norm_num [B, r, δ, γ]
  have hdist_exp : ∀ i < 2, ‖lam (i + 1) - lam i‖ ≤ Real.exp (-η * ((i + 1 : ℕ) : ℝ)) := by
    intro i hi
    have hexp_inv : Real.exp (-η) = 4 / 5 := by
      dsimp only [η]
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    interval_cases i
    · rw [hlam1_val, hlam0, ← scalarParam_zero, norm_scalarParam_sub]
      norm_num [Nat.cast_one, mul_one, hexp_inv]
    · rw [hlam2, hlam1_val, ← scalarParam_one, norm_scalarParam_sub]
      have he2 : Real.exp (-η * ((1 + 1 : ℕ) : ℝ)) = (Real.exp (-η)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [he2, hexp_inv]
      norm_num
  have hreg0 : HasRegularSolLoc S sinPerturbObj fStar := sinPerturbObj_regularity0
  have hconv := hsgd_linear_convergence (z := 1) (k := 2) (n := 2) hlam_mem
    sinPerturbObj_regularity1 sinPerturbObj_regularity2 hsmooth
    (by norm_num [σSq]) (by norm_num [μ]) (by norm_num [σSq, μ, ρTilde, r])
    (by norm_num [α]) (by norm_num [α, L]) (by norm_num [α, μ])
    (by norm_num [α, μ, ρTilde]) (by norm_num [ρTilde]) (by rw [hgap0_val]; norm_num)
    hη_bound hdist_eps₁ hdist_exp stronglyMeasurable_const (memLp_const _)
    hξ_meas hg_meas hξ_indep hw₀_indep hbv_map hpl (by rw [hgap0_val]; norm_num [r])
  exact ⟨Ω, mΩ, P, hP, sinPerturbObj, sinPerturbGrad, sinPerturbStochGrad, fStar, S, h, lam,
    w₀, ξ, δ, γ, L, σSq, B, μ, α, r, ρTilde, η, 2, 2, by norm_num [σSq], rfl, rfl, hsched,
    fun _ ↦ rfl, hlam0, hlam2, hw_neq, hreg0, sinPerturbObj_regularity1,
    sinPerturbObj_regularity2, hsmooth, sinPerturbObj_hasBoundedGradVariance,
    stronglyMeasurable_const, memLp_const _, hξ_meas, hg_meas,
    hξ_indep, hw₀_indep, hbv_map, hbv, hpl,
    ⟨by norm_num [μ], by norm_num [α], by norm_num [α, L], by norm_num [α, μ]⟩,
    ⟨by rw [hgap0_val]; norm_num, by rw [hgap0_val]; norm_num [r]⟩,
    ⟨by norm_num [σSq, μ, ρTilde, r], by norm_num [r, B]⟩,
    ⟨by norm_num [α, μ, ρTilde], by norm_num [ρTilde]⟩,
    hη_bound, hdist_eps₁, hdist_exp, hconv⟩

end SinPerturbModel

end Papers.arxiv_2011_10298

end
