module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanyang Wang, "Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms",
arXiv:2008.02455 (v6), https://arxiv.org/abs/2008.02455. Original paper copyright (c) 2020–2021
Guanyang Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2008_02455.GeneralIMH

/-!
# Exact Convergence Speed and Pointwise Convergence Rate Bounds for General IMH

This module formalizes the exact convergence speed (Theorem 2, Eq. 3.4–3.5 and Remark 1) and
pointwise convergence rate bounds (Corollary 2) from Sections 3.1–3.2 of Guanyang Wang, *Exact
Convergence Analysis of the Independent Metropolis-Hastings Algorithms* (`arXiv:2008.02455v6`),
under standard Lean axioms.

## Main declarations

- **Exact convergence speed and point-mass mixture (Theorem 2, Remark 1)**:
  `Papers.arxiv_2008_02455.sub_le_maxVarDist_imhKernel_of_lt`,
  `Papers.arxiv_2008_02455.max_zero_sub_le_maxVarDist_imhKernel`,
  `Papers.arxiv_2008_02455.maxVarDist_imhKernel_eq`,
  `Papers.arxiv_2008_02455.tendsto_maxVarDist_rpow_inv`,
  `Papers.arxiv_2008_02455.imhKernel_pow_eq_smul_dirac_add_smul_target`,
  `Papers.arxiv_2008_02455.probTvDist_imhKernel_pow_at_maxWeight`.
- **Pointwise convergence rate bounds (Corollary 2)**:
  `Papers.arxiv_2008_02455.imhRejProb_le_convRateLower`,
  `Papers.arxiv_2008_02455.convRateUpper_le_one_sub_inv_imhWeightSup`,
  `Papers.arxiv_2008_02455.imhRejProb_le_convRateLower_le_convRateUpper_le`,
  `Papers.arxiv_2008_02455.iSup_convRateLower_eq`,
  `Papers.arxiv_2008_02455.iSup_convRateUpper_eq`,
  `Papers.arxiv_2008_02455.hasConvRate_imhKernel_of_eq_imhWeightSup`.

## Source correspondence

In `imh.tex` (`arXiv:2008.02455v6`):
- Theorem 2 (`\label{thm: exact convergence speed}`, Eq. 3.4):
  `sub_le_maxVarDist_imhKernel_of_lt`, `max_zero_sub_le_maxVarDist_imhKernel`,
  `maxVarDist_imhKernel_eq`, `tendsto_maxVarDist_rpow_inv`.
- Theorem 2 (`\label{thm: exact convergence speed}`, Eq. 3.5) and Remark 1
  (`\label{rem: general state convergence}`):
  `imhKernel_pow_eq_smul_dirac_add_smul_target`, `probTvDist_imhKernel_pow_at_maxWeight`.
- Corollary 2 (`\label{cor: bound on convergence rate}`): `imhRejProb_le_convRateLower`,
  `convRateUpper_le_one_sub_inv_imhWeightSup`, `imhRejProb_le_convRateLower_le_convRateUpper_le`,
  `iSup_convRateLower_eq`, `iSup_convRateUpper_eq`, `hasConvRate_imhKernel_of_eq_imhWeightSup`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2008_02455

open ProbabilityTheory

/-! ### 1. Exact convergence speed and point-mass mixture (Theorem 2, Remark 1) -/

section ExactConvergenceSpeed

variable {E : Type*} [MeasurableSpace E]

private lemma exists_imhRejProb_gt_sub (ν : Measure E) [SFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 - 1 / imhWeightSup πDens pDens) :
    ∃ x : E, 0 < πDens x ∧ 1 - 1 / imhWeightSup πDens pDens - ε < imhRejProb ν πDens pDens x := by
  let wStar := imhWeightSup πDens pDens
  have hw_ge : 1 ≤ wStar := one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hw_gt : 1 < wStar := by
    by_contra hle
    have h1 : wStar = 1 := le_antisymm (not_lt.mp hle) hw_ge
    simp only [wStar] at h1
    rw [h1, div_one, sub_self] at hε1
    linarith
  have hlt_wStar : 1 / (1 / wStar + ε) < wStar := by
    have hpos : 0 < 1 / wStar + ε := by positivity
    rw [div_lt_iff₀ hpos]
    have hmul : (1 / wStar + ε) * wStar = 1 + ε * wStar := by
      field_simp [hw_gt.ne']
    nlinarith [mul_pos hε0 (zero_lt_one.trans hw_gt)]
  have hnot : ¬ (∀ x : E, imhWeight πDens pDens x ≤ 1 / (1 / wStar + ε)) := by
    intro hle
    have hsup : wStar ≤ 1 / (1 / wStar + ε) :=
      Real.iSup_le hle (by positivity)
    linarith
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  have hw_x_pos : 0 < imhWeight πDens pDens x := lt_trans (by positivity) hx
  have hxp : 0 < pDens x := by
    by_contra hle
    have hp0 : pDens x = 0 := le_antisymm (not_lt.mp hle) (hp_nn x)
    have hw0 : imhWeight πDens pDens x = 0 := by simp [imhWeight_apply, hp0]
    linarith
  have hxπ : 0 < πDens x := by
    have : imhWeight πDens pDens x * pDens x = πDens x := by
      rw [imhWeight_apply, div_mul_cancel₀ _ hxp.ne']
    nlinarith
  have hinv_lt : 1 / imhWeight πDens pDens x < 1 / wStar + ε := by
    have h1 := div_lt_div_of_pos_left zero_lt_one (by positivity) hx
    rwa [one_div_div, div_one] at h1
  have hR := one_sub_inv_imhWeight_le_imhRejProb ν hπ hp hπ_int hp_int hπ_nn hp_nn hxπ hxp
  exact ⟨x, hxπ, by linarith⟩

/-- Guarded ε-approximation lower bound in the proof of Theorem 2:
for `0 < ε < 1 - 1 / w⋆`,
`(1 - 1 / w⋆ - ε) ^ n ≤ maxVarDist (imhKernel ν πDens pDens) (imhTarget ν πDens) n`. -/
theorem sub_le_maxVarDist_imhKernel_of_lt [TopologicalSpace E] [BorelSpace E]
    (ν : Measure E) [SigmaFinite ν] [ν.IsOpenPosMeasure] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ_cont : Continuous πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 - 1 / imhWeightSup πDens pDens) (n : ℕ) :
    (1 - 1 / imhWeightSup πDens pDens - ε) ^ n ≤
      maxVarDist (imhKernel ν πDens pDens) (imhTarget ν πDens) n := by
  have hπ := hπ_cont.measurable
  have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν hπ hp hp_int
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  obtain ⟨x, hxπ, hx⟩ :=
    exists_imhRejProb_gt_sub ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd hε0 hε1
  have hx_supp : x ∈ (imhTarget ν πDens).support :=
    mem_support_imhTarget_of_pos ν hπ_cont hπ_int hxπ
  have hbase : 0 ≤ 1 - 1 / imhWeightSup πDens pDens - ε := sub_nonneg.mpr hε1.le
  calc (1 - 1 / imhWeightSup πDens pDens - ε) ^ n
    _ ≤ (imhRejProb ν πDens pDens x) ^ n := pow_le_pow_left₀ hbase hx.le n
    _ ≤ probTvDist ((imhKernel ν πDens pDens ^ n) x) (imhTarget ν πDens) :=
      imhRejProb_pow_le_probTvDist ν hπ hp hπ_int hp_int n x
    _ ≤ maxVarDist (imhKernel ν πDens pDens) (imhTarget ν πDens) n :=
      probTvDist_le_maxVarDist n hx_supp

/-- Clamped `max 0` ε-approximation lower bound for any `0 < ε`. -/
theorem max_zero_sub_le_maxVarDist_imhKernel [TopologicalSpace E] [BorelSpace E]
    (ν : Measure E) [SigmaFinite ν] [ν.IsOpenPosMeasure] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ_cont : Continuous πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    {ε : ℝ} (hε0 : 0 < ε) (n : ℕ) :
    (max 0 (1 - 1 / imhWeightSup πDens pDens - ε)) ^ n ≤
      maxVarDist (imhKernel ν πDens pDens) (imhTarget ν πDens) n := by
  by_cases hε1 : ε < 1 - 1 / imhWeightSup πDens pDens
  · rw [max_eq_right (sub_nonneg.mpr hε1.le)]
    exact sub_le_maxVarDist_imhKernel_of_lt ν hπ_cont hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd
      hε0 hε1 n
  · rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hε1))]
    by_cases hn0 : n = 0
    · subst hn0
      have hπ := hπ_cont.measurable
      have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν hπ hp hp_int
      have : IsProbabilityMeasure (imhTarget ν πDens) :=
        isProbabilityMeasure_imhTarget_of_eq_one hπ_int
      have hx_pos : ∃ x : E, 0 < πDens x := by
        by_contra hnot
        push Not at hnot
        have h0 : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 0 :=
          lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hπ) |>.mpr
            (Eventually.of_forall fun y ↦ ENNReal.ofReal_eq_zero.mpr (hnot y))
        exact one_ne_zero (hπ_int.symm.trans h0)
      obtain ⟨x, hxπ⟩ := hx_pos
      have hx_supp : x ∈ (imhTarget ν πDens).support :=
        mem_support_imhTarget_of_pos ν hπ_cont hπ_int hxπ
      have h1 : (1 : ℝ) ≤ probTvDist ((imhKernel ν πDens pDens ^ 0) x) (imhTarget ν πDens) := by
        rw [pow_zero, Kernel.one_def, Kernel.id_apply, probTvDist_dirac_left,
          Measure.real, imhTarget_singleton_eq_zero ν πDens x, ENNReal.toReal_zero, sub_zero]
      rw [pow_zero]
      exact h1.trans (probTvDist_le_maxVarDist 0 hx_supp)
    · rw [zero_pow hn0]
      exact maxVarDist_nonneg _ _ n

/-- Exact convergence speed (Theorem 2, Eq. 3.4), unconditional on whether `w⋆` is attained:
for a continuous target density `πDens` and measurable proposal density `pDens` over an
open-positive atomless `σ`-finite reference measure `ν`,
`maxVarDist (imhKernel ν πDens pDens) (imhTarget ν πDens) n = (1 - 1 / w⋆) ^ n`. -/
theorem maxVarDist_imhKernel_eq [TopologicalSpace E] [BorelSpace E]
    (ν : Measure E) [SigmaFinite ν] [ν.IsOpenPosMeasure] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ_cont : Continuous πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) (n : ℕ) :
    maxVarDist (imhKernel ν πDens pDens) (imhTarget ν πDens) n =
      (1 - 1 / imhWeightSup πDens pDens) ^ n := by
  have hπ := hπ_cont.measurable
  refine le_antisymm
    (maxVarDist_imhKernel_le ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd n) ?_
  have hw_ge : 1 ≤ imhWeightSup πDens pDens :=
    one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hr_nn : 0 ≤ 1 - 1 / imhWeightSup πDens pDens :=
    sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hw_ge)).mpr hw_ge)
  have hlim_eps : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_sub : Tendsto (fun k : ℕ ↦ 1 - 1 / imhWeightSup πDens pDens - 1 / ((k : ℝ) + 1))
      atTop (𝓝 (1 - 1 / imhWeightSup πDens pDens)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlim_eps
  have hlim_max : Tendsto
      (fun k : ℕ ↦ (max (0 : ℝ) (1 - 1 / imhWeightSup πDens pDens - 1 / ((k : ℝ) + 1))) ^ n)
      atTop (𝓝 ((1 - 1 / imhWeightSup πDens pDens) ^ n)) := by
    simpa only [max_eq_right hr_nn] using ((tendsto_const_nhds (x := (0 : ℝ))).max hlim_sub).pow n
  exact le_of_tendsto hlim_max (Eventually.of_forall fun k ↦
    max_zero_sub_le_maxVarDist_imhKernel ν hπ_cont hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd
      (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) n)

/-- Asymptotic convergence rate of `maxVarDist`:
`maxVarDist (imhKernel ν πDens pDens) (imhTarget ν πDens) n ^ (1 / n) → 1 - 1 / w⋆`. -/
theorem tendsto_maxVarDist_rpow_inv [TopologicalSpace E] [BorelSpace E]
    (ν : Measure E) [SigmaFinite ν] [ν.IsOpenPosMeasure] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ_cont : Continuous πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) :
    Tendsto
      (fun n : ℕ ↦ maxVarDist (imhKernel ν πDens pDens) (imhTarget ν πDens) n ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (1 - 1 / imhWeightSup πDens pDens)) := by
  have hw_ge : 1 ≤ imhWeightSup πDens pDens :=
    one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hr_nn : 0 ≤ 1 - 1 / imhWeightSup πDens pDens :=
    sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hw_ge)).mpr hw_ge)
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only
  rw [maxVarDist_imhKernel_eq ν hπ_cont hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd n,
    ← Real.rpow_natCast _ n, ← Real.rpow_mul hr_nn, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

private lemma imhKernel_apply_at_maxWeight (ν : Measure E) [SFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    {xStar : E} (hxStar : imhWeight πDens pDens xStar = imhWeightSup πDens pDens) :
    imhKernel ν πDens pDens xStar =
      ENNReal.ofReal (1 - 1 / imhWeightSup πDens pDens) • Measure.dirac xStar +
        ENNReal.ofReal (1 / imhWeightSup πDens pDens) • imhTarget ν πDens := by
  let wStar := imhWeightSup πDens pDens
  have hw_ge : 1 ≤ wStar := one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hw_pos : 0 < wStar := lt_of_lt_of_le zero_lt_one hw_ge
  have hx_pos : 0 < imhWeight πDens pDens xStar := hxStar ▸ hw_pos
  have hxp : 0 < pDens xStar := by
    by_contra hle
    have hp0 : pDens xStar = 0 := le_antisymm (not_lt.mp hle) (hp_nn xStar)
    have hw0 : imhWeight πDens pDens xStar = 0 := by simp [imhWeight_apply, hp0]
    linarith
  have hxπ : 0 < πDens xStar := by
    have : imhWeight πDens pDens xStar * pDens xStar = πDens xStar := by
      rw [imhWeight_apply, div_mul_cancel₀ _ hxp.ne']
    nlinarith
  have hacc_eq : ∀ y, ENNReal.ofReal (pDens y) *
      mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ z ↦ ENNReal.ofReal (pDens z)) xStar y =
      ENNReal.ofReal (1 / wStar) * ENNReal.ofReal (πDens y) := by
    intro y
    rcases eq_or_lt_of_le (hp_nn y) with hy0 | hyp
    · have hπ0 : πDens y = 0 := hsupp y hy0.symm
      simp [← hy0, hπ0]
    · have hmul_ne : (ENNReal.ofReal ∘ πDens) xStar * ENNReal.ofReal (pDens y) ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr hxπ).ne' (ENNReal.ofReal_pos.mpr hyp).ne'
      have hratio_le : ((ENNReal.ofReal ∘ πDens) y * ENNReal.ofReal (pDens xStar)) /
          ((ENNReal.ofReal ∘ πDens) xStar * ENNReal.ofReal (pDens y)) ≤ 1 := by
        rw [Function.comp_apply, Function.comp_apply,
          ← ENNReal.ofReal_mul (hπ_nn y), ← ENNReal.ofReal_mul hxπ.le,
          ← ENNReal.ofReal_div_of_pos (mul_pos hxπ hyp), ENNReal.ofReal_le_one]
        have hwy : imhWeight πDens pDens y ≤ wStar := le_imhWeightSup hbdd y
        dsimp only [wStar] at hwy
        rw [← hxStar, imhWeight_apply, imhWeight_apply] at hwy
        exact (div_le_one (mul_pos hxπ hyp)).mpr (by
          have := (div_le_div_iff₀ hyp hxp).mp hwy
          linarith)
      rw [mhAcceptProb_of_mul_ne_zero hmul_ne, min_eq_right hratio_le, Function.comp_apply,
        Function.comp_apply, ← ENNReal.ofReal_mul (hπ_nn y), ← ENNReal.ofReal_mul hxπ.le,
        ← ENNReal.ofReal_div_of_pos (mul_pos hxπ hyp),
        ← ENNReal.ofReal_mul hyp.le, ← ENNReal.ofReal_mul (div_nonneg zero_le_one hw_pos.le)]
      congr 1
      dsimp only [wStar]
      rw [← hxStar, imhWeight_apply]
      field_simp [hxπ.ne', hxp.ne', hyp.ne']
  have hwd : (ν.withDensity (fun y ↦ ENNReal.ofReal (pDens y))).withDensity
      (mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y)) xStar) =
      ENNReal.ofReal (1 / wStar) • imhTarget ν πDens := by
    ext s hs
    have hα_meas := (measurable_uncurry_mhAcceptProb (ENNReal.measurable_ofReal.comp hπ)
      (show Measurable (Function.uncurry fun (_ : E) (y : E) ↦ ENNReal.ofReal (pDens y)) from
        (ENNReal.measurable_ofReal.comp hp).comp measurable_snd)).of_uncurry_left (x := xStar)
    have hset : (∫⁻ x in s,
        mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y)) xStar x
          ∂(ν.withDensity fun y ↦ ENNReal.ofReal (pDens y))) =
        ∫⁻ y in s, ENNReal.ofReal (pDens y) *
          mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y)) xStar y ∂ν :=
      setLIntegral_withDensity_eq_setLIntegral_mul ν (ENNReal.measurable_ofReal.comp hp) hα_meas hs
    rw [withDensity_apply _ hs]
    change (∫⁻ x in s,
        mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y)) xStar x
          ∂(ν.withDensity fun y ↦ ENNReal.ofReal (pDens y))) =
        (ENNReal.ofReal (1 / wStar) • imhTarget ν πDens) s
    rw [hset, smul_apply, smul_eq_mul, imhTarget_apply ν πDens hs, hπ_int, inv_one, one_mul]
    have hcm : ENNReal.ofReal (1 / wStar) * ∫⁻ x in s, ENNReal.ofReal (πDens x) ∂ν =
        ∫⁻ x in s, ENNReal.ofReal (1 / wStar) * ENNReal.ofReal (πDens x) ∂ν :=
      (lintegral_const_mul (ENNReal.ofReal (1 / wStar))
        (ENNReal.measurable_ofReal.comp hπ)).symm
    rw [hcm]
    exact lintegral_congr hacc_eq
  rw [imhKernel_apply_of_lintegral_eq_one ν hπ hp hp_int xStar,
    imhRejProb_eq_one_sub_inv_of_eq_imhWeightSup ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd
      hxStar, hwd, add_comm]

/-- Point-mass mixture representation (Remark 1): at a maximizer `xStar` of `imhWeight`,
`(imhKernel ν πDens pDens ^ n) xStar` equals
`ENNReal.ofReal ((1 - 1 / w⋆) ^ n) • Measure.dirac xStar +`
`ENNReal.ofReal (1 - (1 - 1 / w⋆) ^ n) • imhTarget ν πDens`. -/
theorem imhKernel_pow_eq_smul_dirac_add_smul_target (ν : Measure E) [SigmaFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    {xStar : E} (hxStar : imhWeight πDens pDens xStar = imhWeightSup πDens pDens) (n : ℕ) :
    (imhKernel ν πDens pDens ^ n) xStar =
      ENNReal.ofReal ((1 - 1 / imhWeightSup πDens pDens) ^ n) • Measure.dirac xStar +
        ENNReal.ofReal (1 - (1 - 1 / imhWeightSup πDens pDens) ^ n) • imhTarget ν πDens := by
  let P : Kernel E E := imhKernel ν πDens pDens
  let π : Measure E := imhTarget ν πDens
  let r : ℝ := 1 - 1 / imhWeightSup πDens pDens
  have : IsMarkovKernel P := isMarkovKernel_imhKernel ν hπ hp hp_int
  have hinv : P.Invariant π := invariant_imhKernel ν hπ hp hp_int
  have hw_ge : 1 ≤ imhWeightSup πDens pDens :=
    one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hr_nn : 0 ≤ r := sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le zero_lt_one hw_ge)).mpr hw_ge)
  have hr_le : r ≤ 1 := sub_le_self 1 (div_nonneg zero_le_one (zero_le_one.trans hw_ge))
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, pow_zero, sub_self, ENNReal.ofReal_one,
      ENNReal.ofReal_zero, one_smul, zero_smul, add_zero]
  | succ n ih =>
    have hpow_succ : (P ^ (n + 1)) xStar = P ∘ₘ ((P ^ n) xStar) := by
      rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply]
    have hdirac_comp : P ∘ₘ Measure.dirac xStar = P xStar :=
      Measure.dirac_bind P.measurable xStar
    have hπ_comp : P ∘ₘ π = π := hinv.def
    have hP_xStar :=
      imhKernel_apply_at_maxWeight ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd hxStar
    have hrn_nn : 0 ≤ r ^ n := pow_nonneg hr_nn n
    have hrn_le : r ^ n ≤ 1 := pow_le_one₀ hr_nn hr_le
    rw [hpow_succ, ih, Measure.comp_add, Measure.comp_smul, Measure.comp_smul, hdirac_comp,
      hπ_comp, hP_xStar, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
      ← ENNReal.ofReal_mul hrn_nn, ← ENNReal.ofReal_mul hrn_nn,
      ← ENNReal.ofReal_add (mul_nonneg hrn_nn (div_nonneg zero_le_one (zero_le_one.trans hw_ge)))
        (sub_nonneg.mpr hrn_le)]
    have hcoef1 : ENNReal.ofReal (r ^ n * (1 - 1 / imhWeightSup πDens pDens)) =
        ENNReal.ofReal ((1 - 1 / imhWeightSup πDens pDens) ^ (n + 1)) := by
      congr 1
    have hcoef2 : ENNReal.ofReal (r ^ n * (1 / imhWeightSup πDens pDens) + (1 - r ^ n)) =
        ENNReal.ofReal (1 - (1 - 1 / imhWeightSup πDens pDens) ^ (n + 1)) := by
      congr 1
      dsimp only [r]
      ring
    rw [hcoef1, hcoef2]

/-- Exact pointwise total variation distance at a maximizer `xStar` of `imhWeight`
(Theorem 2, Eq. 3.5; Remark 1):
`probTvDist ((imhKernel ν πDens pDens ^ n) xStar) (imhTarget ν πDens) = (1 - 1 / w⋆) ^ n`. -/
theorem probTvDist_imhKernel_pow_at_maxWeight (ν : Measure E) [SigmaFinite ν] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    {xStar : E} (hxStar : imhWeight πDens pDens xStar = imhWeightSup πDens pDens) (n : ℕ) :
    probTvDist ((imhKernel ν πDens pDens ^ n) xStar) (imhTarget ν πDens) =
      (1 - 1 / imhWeightSup πDens pDens) ^ n := by
  refine le_antisymm ?_ ?_
  · exact probTvDist_imhKernel_pow_le ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp
      (le_imhWeightSup hbdd) n xStar
  · rw [← imhRejProb_eq_one_sub_inv_of_eq_imhWeightSup ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp
      hbdd hxStar]
    exact imhRejProb_pow_le_probTvDist ν hπ hp hπ_int hp_int n xStar

end ExactConvergenceSpeed

/-! ### 2. Pointwise convergence rate bounds (Corollary 2) -/

section PointwiseRateBounds

variable {E : Type*} [MeasurableSpace E]

/-- Pointwise lower bound on the lower convergence rate (Corollary 2):
`imhRejProb ν πDens pDens x ≤ convRateLower (imhKernel ν πDens pDens) (imhTarget ν πDens) x`. -/
theorem imhRejProb_le_convRateLower (ν : Measure E) [SFinite ν] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) (x : E) :
    imhRejProb ν πDens pDens x ≤
      convRateLower (imhKernel ν πDens pDens) (imhTarget ν πDens) x := by
  have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν hπ hp hp_int
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  rcases eq_or_lt_of_le (imhRejProb_nonneg ν πDens pDens x) with h0 | hpos
  · rw [← h0]
    exact convRateLower_nonneg _ _ x
  · refine le_convRateLower_of_eventually_le (c := 1) (r := imhRejProb ν πDens pDens x)
      zero_lt_one hpos.le (Eventually.of_forall fun n ↦ ?_)
    rw [one_mul]
    exact imhRejProb_pow_le_probTvDist ν hπ hp hπ_int hp_int n x

/-- Pointwise upper bound on the upper convergence rate (Corollary 2):
`convRateUpper (imhKernel ν πDens pDens) (imhTarget ν πDens) x` is at most
`1 - 1 / imhWeightSup πDens pDens`. -/
theorem convRateUpper_le_one_sub_inv_imhWeightSup (ν : Measure E) [SigmaFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) (x : E) :
    convRateUpper (imhKernel ν πDens pDens) (imhTarget ν πDens) x ≤
      1 - 1 / imhWeightSup πDens pDens := by
  have hw_ge : 1 ≤ imhWeightSup πDens pDens :=
    one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hr_nn : 0 ≤ 1 - 1 / imhWeightSup πDens pDens :=
    sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hw_ge)).mpr hw_ge)
  refine convRateUpper_le_of_eventually_le zero_le_one hr_nn (Eventually.of_forall fun n ↦ ?_)
  rw [one_mul]
  exact probTvDist_imhKernel_pow_le ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp
    (le_imhWeightSup hbdd) n x

/-- Combined pointwise convergence-rate chain (Corollary 2):
`imhRejProb x ≤ convRateLower x ≤ convRateUpper x ≤ 1 - 1 / imhWeightSup`. -/
theorem imhRejProb_le_convRateLower_le_convRateUpper_le (ν : Measure E) [SigmaFinite ν]
    [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) (x : E) :
    imhRejProb ν πDens pDens x ≤
        convRateLower (imhKernel ν πDens pDens) (imhTarget ν πDens) x ∧
      convRateLower (imhKernel ν πDens pDens) (imhTarget ν πDens) x ≤
        convRateUpper (imhKernel ν πDens pDens) (imhTarget ν πDens) x ∧
      convRateUpper (imhKernel ν πDens pDens) (imhTarget ν πDens) x ≤
        1 - 1 / imhWeightSup πDens pDens := by
  have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν hπ hp hp_int
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  exact ⟨imhRejProb_le_convRateLower ν hπ hp hπ_int hp_int x,
    convRateLower_le_convRateUpper _ _ x,
    convRateUpper_le_one_sub_inv_imhWeightSup ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd x⟩

/-- Supremum of `convRateLower` over all initial states equals `1 - 1 / imhWeightSup πDens pDens`
(Corollary 2). -/
theorem iSup_convRateLower_eq (ν : Measure E) [SigmaFinite ν] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) :
    ⨆ x : E, convRateLower (imhKernel ν πDens pDens) (imhTarget ν πDens) x =
      1 - 1 / imhWeightSup πDens pDens := by
  have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν hπ hp hp_int
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  have hw_ge : 1 ≤ imhWeightSup πDens pDens :=
    one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hr_nn : 0 ≤ 1 - 1 / imhWeightSup πDens pDens :=
    sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hw_ge)).mpr hw_ge)
  have hbdd_lo : BddAbove (Set.range fun x : E ↦
      convRateLower (imhKernel ν πDens pDens) (imhTarget ν πDens) x) :=
    ⟨1 - 1 / imhWeightSup πDens pDens, by
      rintro _ ⟨x, rfl⟩
      have hchain := imhRejProb_le_convRateLower_le_convRateUpper_le ν hπ hp hπ_int hp_int hπ_nn
        hp_nn hsupp hbdd x
      exact hchain.2.1.trans hchain.2.2⟩
  refine le_antisymm ?_ ?_
  · exact Real.iSup_le (fun x ↦
      have hchain := imhRejProb_le_convRateLower_le_convRateUpper_le ν hπ hp hπ_int hp_int hπ_nn
        hp_nn hsupp hbdd x
      hchain.2.1.trans hchain.2.2) hr_nn
  · rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · rw [← hr0]
      exact Real.iSup_nonneg fun x ↦ convRateLower_nonneg _ _ x
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let ε' := min ε (1 - 1 / imhWeightSup πDens pDens) / 2
      have hε'0 : 0 < ε' := half_pos (lt_min hε hr_pos)
      have hε'1 : ε' < 1 - 1 / imhWeightSup πDens pDens :=
        (half_lt_self (lt_min hε hr_pos)).trans_le (min_le_right _ _)
      obtain ⟨x, _, hx⟩ := exists_imhRejProb_gt_sub ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd
        hε'0 hε'1
      have hle_sup : convRateLower (imhKernel ν πDens pDens) (imhTarget ν πDens) x ≤
          ⨆ y : E, convRateLower (imhKernel ν πDens pDens) (imhTarget ν πDens) y :=
        le_ciSup hbdd_lo x
      have hR_le := imhRejProb_le_convRateLower ν hπ hp hπ_int hp_int x
      have hε'_le : ε' ≤ ε := (half_le_self (lt_min hε hr_pos).le).trans (min_le_left _ _)
      linarith

/-- Supremum of `convRateUpper` over all initial states equals `1 - 1 / imhWeightSup πDens pDens`
(Corollary 2). -/
theorem iSup_convRateUpper_eq (ν : Measure E) [SigmaFinite ν] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) :
    ⨆ x : E, convRateUpper (imhKernel ν πDens pDens) (imhTarget ν πDens) x =
      1 - 1 / imhWeightSup πDens pDens := by
  have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν hπ hp hp_int
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  have hw_ge : 1 ≤ imhWeightSup πDens pDens :=
    one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hr_nn : 0 ≤ 1 - 1 / imhWeightSup πDens pDens :=
    sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hw_ge)).mpr hw_ge)
  have hbdd_hi : BddAbove (Set.range fun x : E ↦
      convRateUpper (imhKernel ν πDens pDens) (imhTarget ν πDens) x) :=
    ⟨1 - 1 / imhWeightSup πDens pDens, by
      rintro _ ⟨x, rfl⟩
      exact convRateUpper_le_one_sub_inv_imhWeightSup ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp
        hbdd x⟩
  refine le_antisymm ?_ ?_
  · exact Real.iSup_le (convRateUpper_le_one_sub_inv_imhWeightSup ν hπ hp hπ_int hp_int hπ_nn
      hp_nn hsupp hbdd) hr_nn
  · rw [← iSup_convRateLower_eq ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd]
    exact ciSup_mono hbdd_hi fun x ↦ convRateLower_le_convRateUpper _ _ x

/-- At a maximizer `xStar` of `imhWeight`, the IMH kernel has exact convergence rate
`1 - 1 / imhWeightSup πDens pDens` (Corollary 2). -/
theorem hasConvRate_imhKernel_of_eq_imhWeightSup (ν : Measure E) [SigmaFinite ν]
    [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    {xStar : E} (hxStar : imhWeight πDens pDens xStar = imhWeightSup πDens pDens) :
    HasConvRate (imhKernel ν πDens pDens) (imhTarget ν πDens) xStar
      (1 - 1 / imhWeightSup πDens pDens) := by
  have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν hπ hp hp_int
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  have hchain := imhRejProb_le_convRateLower_le_convRateUpper_le ν hπ hp hπ_int hp_int hπ_nn hp_nn
    hsupp hbdd xStar
  have hrej := imhRejProb_eq_one_sub_inv_of_eq_imhWeightSup ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp
    hbdd hxStar
  rw [hrej] at hchain
  exact hasConvRate_iff_convRateLower_eq_and_convRateUpper_eq.mpr
    ⟨le_antisymm (hchain.2.1.trans hchain.2.2) hchain.1,
     le_antisymm hchain.2.2 (hchain.1.trans hchain.2.1)⟩

end PointwiseRateBounds

end Papers.arxiv_2008_02455
