module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanyang Wang, "Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms",
arXiv:2008.02455 (v6), https://arxiv.org/abs/2008.02455. Original paper copyright (c) 2020–2021
Guanyang Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2008_02455.GeneralIMHConvergence

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smith–Tierney Expansion for General-State Independent Metropolis–Hastings

This module formalizes the Smith–Tierney `n`-step transition kernel representation
(Theorem 4, Eq. 3.15–3.16) from Section 3.2 of Guanyang Wang, *Exact Convergence Analysis of the
Independent Metropolis-Hastings Algorithms* (`arXiv:2008.02455v6`), under standard Lean axioms.
The application to pointwise convergence rates at every initial state (Theorem 3) is developed in
`Papers.arxiv_2008_02455.EveryPointConvergence`.

## Main declarations

- **Target/proposal weight CDFs and `λ` function (Eq. 3.14)**:
  - `Papers.arxiv_2008_02455.imhTargetCdf`, `Papers.arxiv_2008_02455.imhProposalCdf`,
    `Papers.arxiv_2008_02455.imhLambda`: cumulative target/proposal distributions along
    weight sublevel sets and `λ(v) = P̃(v) - Π̃(v) / v`.
  - `Papers.arxiv_2008_02455.imhLambda_eq_integral_max`,
    `Papers.arxiv_2008_02455.imhLambda_nonneg`,
    `Papers.arxiv_2008_02455.imhLambda_le_one`, `Papers.arxiv_2008_02455.monotone_imhLambda`,
    `Papers.arxiv_2008_02455.imhLambda_eq_one_sub_inv_of_imhWeightSup_le`,
    `Papers.arxiv_2008_02455.imhLambda_imhWeight_eq_imhRejProb`: integral representation,
    monotonicity, saturation above `w⋆`, and identity `λ(w(x)) = R(x)`.
- **Smith–Tierney `n`-step density coefficient (Eq. 3.16)**:
  - `Papers.arxiv_2008_02455.smithTierneyCoeff`:
    `T_n(w) = ∫_w^∞ n * λ(v) ^ (n - 1) / v ^ 2 dv`.
  - `Papers.arxiv_2008_02455.smithTierneyCoeff_nonneg`,
    `Papers.arxiv_2008_02455.smithTierneyCoeff_le_div`,
    `Papers.arxiv_2008_02455.smithTierneyCoeff_one`,
    `Papers.arxiv_2008_02455.smithTierneyCoeff_eq_integral_Ioc_add`,
    `Papers.arxiv_2008_02455.smithTierneyCoeff_le_of_le`,
    `Papers.arxiv_2008_02455.smithTierneyCoeff_le_one_sub_half_pow`,
    `Papers.arxiv_2008_02455.smithTierneyCoeff_succ_max`: monotonicity, upper bounds, and
    the recursive Chapman–Kolmogorov identity for `T_{n+1}`.
- **Smith–Tierney `n`-step transition kernel (Theorem 4, Eq. 3.15)**:
  - `Papers.arxiv_2008_02455.smithTierney_kernel_pow`: for every `n ≥ 1` and `x : E`,
    `P^n(x, ·) = T_n(max (w x) (w ·)) π + R(x)^n δ_x`.

## Source correspondence

In `imh.tex` (`arXiv:2008.02455v6`):
- Eq. 3.14 (`\label{eqn: lambda function}`): `imhTargetCdf`, `imhProposalCdf`, `imhLambda`,
  `imhLambda_eq_integral_max`, `imhLambda_nonneg`, `imhLambda_le_one`, `monotone_imhLambda`,
  `imhLambda_eq_one_sub_inv_of_imhWeightSup_le`, `imhLambda_imhWeight_eq_imhRejProb`.
- Eq. 3.16 (`\label{eqn: T_n}`): `smithTierneyCoeff`, `smithTierneyCoeff_nonneg`,
  `smithTierneyCoeff_le_div`, `smithTierneyCoeff_one`, `smithTierneyCoeff_eq_integral_Ioc_add`,
  `smithTierneyCoeff_le_of_le`, `smithTierneyCoeff_le_one_sub_half_pow`,
  `smithTierneyCoeff_succ_max`.
- Theorem 4 (`\label{thm: Smith Tierney}`, Eq. 3.15 `\label{eqn: n-step transition}`):
  `smithTierney_kernel_pow`.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2008_02455

open ProbabilityTheory

private structure PosIMHHyp {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (πDens pDens : E → ℝ) : Prop where
  hπ : Measurable πDens
  hp : Measurable pDens
  hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1
  hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1
  hπ_pos : ∀ y, 0 < πDens y
  hp_pos : ∀ y, 0 < pDens y

private lemma PosIMHHyp.hπ_nn {E : Type*} [MeasurableSpace E] {ν : Measure E} {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) (y : E) : 0 ≤ πDens y := (h.hπ_pos y).le
private lemma PosIMHHyp.hp_nn {E : Type*} [MeasurableSpace E] {ν : Measure E} {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) (y : E) : 0 ≤ pDens y := (h.hp_pos y).le
private lemma PosIMHHyp.hsupp {E : Type*} [MeasurableSpace E] {ν : Measure E} {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) (y : E) (hy : pDens y = 0) : πDens y = 0 :=
  absurd hy (h.hp_pos y).ne'
private lemma PosIMHHyp.hw_pos {E : Type*} [MeasurableSpace E] {ν : Measure E} {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) (y : E) : 0 < imhWeight πDens pDens y :=
  div_pos (h.hπ_pos y) (h.hp_pos y)

private lemma integrable_prod_of_mul_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₂]
    {F : α × β → ℝ} (hF : Measurable F) {g₁ : α → ℝ} {g₂ : β → ℝ}
    (hg₁ : Integrable g₁ μ₁) (hg₂ : Integrable g₂ μ₂)
    (hbound : ∀ᵐ x ∂μ₁, ∀ᵐ y ∂μ₂, ‖F (x, y)‖ ≤ g₁ x * g₂ y) :
    Integrable F (μ₁.prod μ₂) := by
  rw [integrable_prod_iff hF.aestronglyMeasurable]
  refine ⟨hbound.mono fun x hx ↦ (hg₂.const_mul (g₁ x)).mono'
    (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hx,
    (hg₁.mul_const (∫ y, g₂ y ∂μ₂)).mono'
      hF.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (hbound.mono fun x hx ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← integral_const_mul]
  exact integral_mono_ae ((hg₂.const_mul (g₁ x)).mono'
    (hF.norm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (hx.mono fun y hy ↦ by rw [norm_norm]; exact hy)) (hg₂.const_mul (g₁ x)) hx

/-! ### 1. Sublevel CDFs and Smith–Tierney $\lambda$ function (Eq. 3.19) -/

section SublevelCdfs

variable {E : Type*} [MeasurableSpace E]

/-- Target cumulative distribution function of the importance weight,
$\tilde{\Pi}(w) = \pi(C(w))$. -/
noncomputable def imhTargetCdf (ν : Measure E) (πDens pDens : E → ℝ) (w : ℝ) : ℝ :=
  (imhTarget ν πDens).real (imhSublevel πDens pDens w)

/-- Definitional unfolding of `Papers.arxiv_2008_02455.imhTargetCdf`. -/
theorem imhTargetCdf_def (ν : Measure E) (πDens pDens : E → ℝ) (w : ℝ) :
    imhTargetCdf ν πDens pDens w = (imhTarget ν πDens).real (imhSublevel πDens pDens w) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2008_02455.imhTargetCdf`. -/
@[simp, grind =]
theorem imhTargetCdf_apply (ν : Measure E) (πDens pDens : E → ℝ) (w : ℝ) :
    imhTargetCdf ν πDens pDens w = (imhTarget ν πDens).real (imhSublevel πDens pDens w) := rfl

/-- Proposal cumulative distribution function of the importance weight,
$\tilde{P}(w) = P_{\mathrm{prop}}(C(w))$. -/
noncomputable def imhProposalCdf (ν : Measure E) (πDens pDens : E → ℝ) (w : ℝ) : ℝ :=
  (imhProposal ν pDens).real (imhSublevel πDens pDens w)

/-- Definitional unfolding of `Papers.arxiv_2008_02455.imhProposalCdf`. -/
theorem imhProposalCdf_def (ν : Measure E) (πDens pDens : E → ℝ) (w : ℝ) :
    imhProposalCdf ν πDens pDens w = (imhProposal ν pDens).real (imhSublevel πDens pDens w) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2008_02455.imhProposalCdf`. -/
@[simp, grind =]
theorem imhProposalCdf_apply (ν : Measure E) (πDens pDens : E → ℝ) (w : ℝ) :
    imhProposalCdf ν πDens pDens w = (imhProposal ν pDens).real (imhSublevel πDens pDens w) := rfl

/-- Smith–Tierney function $\lambda(v) = \tilde{P}(v) - \tilde{\Pi}(v) / v$ for $v > 0$,
extended by $0$ on $(-\infty, 0]$ (Eq. 3.19). -/
noncomputable def imhLambda (ν : Measure E) (πDens pDens : E → ℝ) (v : ℝ) : ℝ :=
  if v ≤ 0 then 0
  else imhProposalCdf ν πDens pDens v - imhTargetCdf ν πDens pDens v / v

/-- Definitional unfolding of `Papers.arxiv_2008_02455.imhLambda`. -/
theorem imhLambda_def (ν : Measure E) (πDens pDens : E → ℝ) (v : ℝ) :
    imhLambda ν πDens pDens v =
      if v ≤ 0 then 0
      else imhProposalCdf ν πDens pDens v - imhTargetCdf ν πDens pDens v / v :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2008_02455.imhLambda`. -/
@[simp, grind =]
theorem imhLambda_apply (ν : Measure E) (πDens pDens : E → ℝ) (v : ℝ) :
    imhLambda ν πDens pDens v =
      if v ≤ 0 then 0
      else imhProposalCdf ν πDens pDens v - imhTargetCdf ν πDens pDens v / v :=
  rfl

private lemma measureReal_le_one_of_prob (μ : Measure E) [IsProbabilityMeasure μ] (s : Set E) :
    μ.real s ≤ 1 := by
  rw [Measure.real, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma measureReal_compl_of_prob (μ : Measure E) [IsProbabilityMeasure μ] {s : Set E}
    (hs : MeasurableSet s) : μ.real sᶜ = 1 - μ.real s := by
  rw [Measure.real, prob_compl_eq_one_sub hs,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]; rfl

private lemma integrable_density_of_lintegral_eq_one {ν : Measure E} {f : E → ℝ}
    (hf : Measurable f) (hf_int : ∫⁻ y, ENNReal.ofReal (f y) ∂ν = 1)
    (hf_nn : ∀ y, 0 ≤ f y) : Integrable f ν := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  have hnorm : (∫⁻ y, ‖f y‖ₑ ∂ν) = ∫⁻ y, ENNReal.ofReal (f y) ∂ν :=
    lintegral_congr fun y ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn y)]
  rw [HasFiniteIntegral, hnorm, hf_int]; exact ENNReal.one_lt_top

private lemma integrable_max_sub_div_mul (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y ↦ max 0 (1 - imhWeight πDens pDens y / v) * pDens y) ν := by
  refine (integrable_density_of_lintegral_eq_one hp hp_int hp_nn).mono'
    (((measurable_const.max (measurable_const.sub ((hπ.div hp).div_const v))).mul
      hp).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_left 0 _) (hp_nn y))]
  refine mul_le_of_le_one_left (hp_nn y) (max_le zero_le_one ?_)
  linarith [div_nonneg (imhWeight_nonneg (hπ_nn y) (hp_nn y)) hv.le]

/-- Integral representation $\lambda(v) = \int \max(0, 1 - w(y)/v) p(y) \, \mathrm{d}\nu(y)$ for
$v > 0$. -/
theorem imhLambda_eq_integral_max (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0) {v : ℝ} (hv : 0 < v) :
    imhLambda ν πDens pDens v =
      ∫ y, max 0 (1 - imhWeight πDens pDens y / v) * pDens y ∂ν := by
  let C : Set E := imhSublevel πDens pDens v
  have hCm : MeasurableSet C := measurableSet_imhSublevel hπ hp v
  have hp_int' := integrable_density_of_lintegral_eq_one hp hp_int hp_nn
  have hπ_int' := integrable_density_of_lintegral_eq_one hπ hπ_int hπ_nn
  have hf_C : (∫ y in C, max 0 (1 - imhWeight πDens pDens y / v) * pDens y ∂ν) =
      (∫ y in C, pDens y ∂ν) - (∫ y in C, πDens y ∂ν) / v := by
    have hcongr : EqOn (fun y ↦ max 0 (1 - imhWeight πDens pDens y / v) * pDens y)
        (fun y ↦ pDens y - πDens y / v) C := by
      intro y hy
      have hpw : pDens y * imhWeight πDens pDens y = πDens y := by
        rcases eq_or_lt_of_le (hp_nn y) with hy0 | hyp
        · rw [← hy0, zero_mul, hsupp y hy0.symm]
        · rw [imhWeight_apply, mul_div_cancel₀ _ hyp.ne']
      calc max 0 (1 - imhWeight πDens pDens y / v) * pDens y
        _ = (1 - imhWeight πDens pDens y / v) * pDens y := by
          rw [max_eq_right (sub_nonneg.mpr ((div_le_one hv).mpr hy))]
        _ = pDens y - (pDens y * imhWeight πDens pDens y) / v := by ring
        _ = pDens y - πDens y / v := by rw [hpw]
    rw [setIntegral_congr_fun hCm hcongr,
      integral_sub hp_int'.integrableOn (hπ_int'.div_const v).integrableOn, integral_div]
  have hf_Cc : (∫ y in Cᶜ, max 0 (1 - imhWeight πDens pDens y / v) * pDens y ∂ν) = 0 := by
    have hcongr : EqOn (fun y ↦ max 0 (1 - imhWeight πDens pDens y / v) * pDens y)
        (fun _ ↦ 0) Cᶜ := fun y hy ↦ by
      simp only [max_eq_left (sub_nonpos.mpr ((one_le_div hv).mpr (not_le.mp hy).le)), zero_mul]
    rw [setIntegral_congr_fun hCm.compl hcongr, integral_zero]
  rw [imhLambda_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hv.not_ge,
    ← integral_add_compl hCm (integrable_max_sub_div_mul ν hπ hp hp_int hπ_nn hp_nn hv),
    hf_C, hf_Cc, add_zero, imhProposalCdf_apply, imhTargetCdf_apply,
    imhProposal_real_apply ν pDens hCm, imhTarget_real_apply ν πDens hCm,
    hp_int, hπ_int, ENNReal.toReal_one, div_one, div_one,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp_nn) hp.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hπ_nn) hπ.aestronglyMeasurable]

/-- Nonnegativity of `imhLambda`. -/
theorem imhLambda_nonneg (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0) (v : ℝ) :
    0 ≤ imhLambda ν πDens pDens v := by
  rcases le_or_gt v 0 with hv | hv
  · simp [imhLambda_apply, hv]
  · rw [imhLambda_eq_integral_max ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hv]
    exact integral_nonneg fun y ↦ mul_nonneg (le_max_left 0 _) (hp_nn y)

/-- Upper bound `imhLambda ν πDens pDens v ≤ 1`. -/
theorem imhLambda_le_one (ν : Measure E) {πDens pDens : E → ℝ}
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) (v : ℝ) :
    imhLambda ν πDens pDens v ≤ 1 := by
  have : IsProbabilityMeasure (imhProposal ν pDens) :=
    isProbabilityMeasure_imhProposal_of_eq_one hp_int
  rcases le_or_gt v 0 with hv | hv
  · simp [imhLambda_apply, hv]
  · rw [imhLambda_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hv.not_ge, imhProposalCdf_apply]
    have := measureReal_le_one_of_prob (imhProposal ν pDens) (imhSublevel πDens pDens v)
    have : 0 ≤ imhTargetCdf ν πDens pDens v / v := div_nonneg measureReal_nonneg hv.le
    linarith

/-- Monotonicity of `imhLambda` on `ℝ`. -/
theorem monotone_imhLambda (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0) :
    Monotone (imhLambda ν πDens pDens) := by
  intro v₁ v₂ hv
  rcases le_or_gt v₁ 0 with hv₁ | hv₁
  · simp only [imhLambda_apply, hv₁, ↓reduceIte]
    exact imhLambda_nonneg ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp v₂
  · have hv₂ : 0 < v₂ := hv₁.trans_le hv
    rw [imhLambda_eq_integral_max ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hv₁,
      imhLambda_eq_integral_max ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hv₂]
    refine integral_mono (integrable_max_sub_div_mul ν hπ hp hp_int hπ_nn hp_nn hv₁)
      (integrable_max_sub_div_mul ν hπ hp hp_int hπ_nn hp_nn hv₂) fun y ↦ ?_
    refine mul_le_mul_of_nonneg_right (max_le_max_left 0 ?_) (hp_nn y)
    linarith [div_le_div_of_nonneg_left (imhWeight_nonneg (hπ_nn y) (hp_nn y)) hv₁ hv]

/-- Measurability of `imhLambda`. -/
theorem measurable_imhLambda (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0) :
    Measurable (imhLambda ν πDens pDens) :=
  (monotone_imhLambda ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp).measurable

/-- Above the essential/pointwise supremum weight $w^\star$, $\lambda(v) = 1 - 1 / v$. -/
theorem imhLambda_eq_one_sub_inv_of_imhWeightSup_le (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    {v : ℝ} (hv_pos : 0 < v) (hv : imhWeightSup πDens pDens ≤ v) :
    imhLambda ν πDens pDens v = 1 - 1 / v := by
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  have : IsProbabilityMeasure (imhProposal ν pDens) :=
    isProbabilityMeasure_imhProposal_of_eq_one hp_int
  have hsub : imhSublevel πDens pDens v = Set.univ := by
    ext z; simp only [mem_imhSublevel_iff, mem_univ, iff_true]
    exact (le_imhWeightSup hbdd z).trans hv
  rw [imhLambda_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hv_pos.not_ge,
    imhProposalCdf_apply, imhTargetCdf_apply, hsub, probReal_univ, probReal_univ]

/-- Evaluation at the importance weight $w(x)$: $\lambda(w(x)) = R(x)$ for every $x \in E$. -/
theorem imhLambda_imhWeight_eq_imhRejProb (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0) (x : E) :
    imhLambda ν πDens pDens (imhWeight πDens pDens x) = imhRejProb ν πDens pDens x := by
  have : IsProbabilityMeasure (imhProposal ν pDens) :=
    isProbabilityMeasure_imhProposal_of_eq_one hp_int
  rcases le_or_gt (imhWeight πDens pDens x) 0 with hw_le | hw_pos
  · have hw0 := le_antisymm hw_le (imhWeight_nonneg (hπ_nn x) (hp_nn x))
    have hπx0 : πDens x = 0 := by
      rcases eq_or_lt_of_le (hp_nn x) with hpx0 | hpx
      · exact hsupp x hpx0.symm
      · rw [imhWeight_apply, div_eq_zero_iff] at hw0; exact hw0.resolve_right hpx.ne'
    rw [hw0, imhLambda_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      imhRejProb_eq_integral ν hπ hp hp_int hπ_nn hp_nn x]
    symm; exact integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ by simp [hπx0])
  · have hpx_pos : 0 < pDens x := by
      rcases eq_or_lt_of_le (hp_nn x) with hpx0 | hpx
      · exfalso; simp [imhWeight_apply, ← hpx0] at hw_pos
      · exact hpx
    have hπx_pos : 0 < πDens x := by
      rcases eq_or_lt_of_le (hπ_nn x) with hπx0 | hπx
      · exfalso; simp [imhWeight_apply, ← hπx0] at hw_pos
      · exact hπx
    have hcompl := measureReal_compl_of_prob (imhProposal ν pDens)
      (measurableSet_imhSublevel hπ hp (imhWeight πDens pDens x))
    rw [imhLambda_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hw_pos.not_ge,
      imhRejProb_eq_sub_sub_of_pos ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hπx_pos hpx_pos,
      imhProposalCdf_apply, imhTargetCdf_apply]
    linarith
end SublevelCdfs

/-! ### 2. Smith–Tierney coefficient $T_n(w)$ and Fubini recurrence (`eqn: T_n`) -/

section SmithTierneyCoeff

variable {E : Type*} [MeasurableSpace E]

/-- Smith–Tierney coefficient $T_n(w) = \int_w^\infty \frac{n \lambda(v)^{n-1}}{v^2} \, \mathrm{d}v$
(`eqn: T_n`). -/
noncomputable def smithTierneyCoeff (ν : Measure E) (πDens pDens : E → ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  ∫ v in Set.Ioi w, (n : ℝ) * (imhLambda ν πDens pDens v) ^ (n - 1) / v ^ 2

/-- Definitional unfolding of `Papers.arxiv_2008_02455.smithTierneyCoeff`. -/
theorem smithTierneyCoeff_def (ν : Measure E) (πDens pDens : E → ℝ) (n : ℕ) (w : ℝ) :
    smithTierneyCoeff ν πDens pDens n w =
      ∫ v in Set.Ioi w, (n : ℝ) * (imhLambda ν πDens pDens v) ^ (n - 1) / v ^ 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2008_02455.smithTierneyCoeff`. -/
@[simp, grind =]
theorem smithTierneyCoeff_apply (ν : Measure E) (πDens pDens : E → ℝ) (n : ℕ) (w : ℝ) :
    smithTierneyCoeff ν πDens pDens n w =
      ∫ v in Set.Ioi w, (n : ℝ) * (imhLambda ν πDens pDens v) ^ (n - 1) / v ^ 2 :=
  rfl

private lemma hasDerivAt_neg_inv {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t : ℝ ↦ -(1 / t)) (1 / v ^ 2) v := by
  rw [show (fun t : ℝ ↦ -(1 / t)) = fun t : ℝ ↦ -t⁻¹ by ext t; simp [one_div],
    show (1 / v ^ 2 : ℝ) = - -(v ^ 2)⁻¹ by simp [one_div]]
  exact (hasDerivAt_inv hv.ne').neg

private lemma tendsto_neg_inv_atTop : Tendsto (fun t : ℝ ↦ -(1 / t)) atTop (𝓝 0) := by
  rw [show (fun t : ℝ ↦ -(1 / t)) = fun t : ℝ ↦ -t⁻¹ by ext t; simp [one_div]]
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg

private lemma integrableOn_Ioi_one_div_sq {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun v : ℝ ↦ 1 / v ^ 2) (Set.Ioi w) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun v hv ↦ hasDerivAt_neg_inv (hw.trans_le hv)) (fun v _ ↦ by positivity) tendsto_neg_inv_atTop

private lemma integral_Ioi_one_div_sq {w : ℝ} (hw : 0 < w) :
    ∫ v in Set.Ioi w, 1 / v ^ 2 = 1 / w := by
  linarith [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun v hv ↦ hasDerivAt_neg_inv (hw.trans_le hv))
    (fun v _ ↦ by positivity) tendsto_neg_inv_atTop]

private lemma integral_Ioc_one_div_sq {w wStar : ℝ} (hw : 0 < w) (hle : w ≤ wStar) :
    ∫ v in Set.Ioc w wStar, 1 / v ^ 2 = (wStar - w) / (w * wStar) := by
  have hwStar : 0 < wStar := hw.trans_le hle
  have hint := integrableOn_Ioi_one_div_sq hw
  have hu := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hle))
  rw [Set.Ioc_union_Ioi_eq_Ioi hle, integral_Ioi_one_div_sq hw,
    integral_Ioi_one_div_sq hwStar] at hu
  have hdiff : 1 / w - 1 / wStar = (wStar - w) / (w * wStar) := by field_simp [hw.ne', hwStar.ne']
  linarith

private lemma integral_Ioi_nat_mul_one_sub_inv_pow_div_sq (n : ℕ) {w : ℝ} (hw : 1 ≤ w) :
    ∫ v in Set.Ioi w, (n : ℝ) * (1 - 1 / v) ^ (n - 1) / v ^ 2 = 1 - (1 - 1 / w) ^ n := by
  have hw_pos : 0 < w := zero_lt_one.trans_le hw
  have hlim : Tendsto (fun t : ℝ ↦ (1 - 1 / t) ^ n) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ 1 / t) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have h1 : Tendsto (fun t : ℝ ↦ 1 - 1 / t) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
    rw [sub_zero] at h1; simpa using h1.pow n
  refine integral_Ioi_of_hasDerivAt_of_nonneg' (fun v hv ↦ ?_) (fun v hv ↦ ?_) hlim
  · have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 1 / t) (1 / v ^ 2) v := by
      simpa [sub_eq_add_neg] using (hasDerivAt_neg_inv (hw_pos.trans_le hv)).const_add 1
    convert h1.pow n using 1; ring
  · have hv1 : 1 ≤ v := hw.trans hv.le
    have : 0 ≤ 1 - 1 / v := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hv1)).mpr hv1)
    positivity

private lemma lam_pow_bounds (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0) (k : ℕ) (v : ℝ) :
    0 ≤ (imhLambda ν πDens pDens v) ^ k ∧ (imhLambda ν πDens pDens v) ^ k ≤ 1 :=
  ⟨pow_nonneg (imhLambda_nonneg ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp v) k,
   pow_le_one₀ (imhLambda_nonneg ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp v)
     (imhLambda_le_one ν hp_int v)⟩

/-- Integrability of the Smith–Tierney integrand on `(w, ∞)` for `w > 0`. -/
theorem integrableOn_smithTierney_integrand (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0) (n : ℕ) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun v : ℝ ↦ (n : ℝ) * (imhLambda ν πDens pDens v) ^ (n - 1) / v ^ 2)
      (Set.Ioi w) := by
  have hmeas : Measurable (fun v : ℝ ↦ (n : ℝ) * (imhLambda ν πDens pDens v) ^ (n - 1) / v ^ 2) :=
    (measurable_const.mul ((measurable_imhLambda ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp).pow_const
      (n - 1))).div (measurable_id.pow_const 2)
  refine ((integrableOn_Ioi_one_div_sq hw).const_mul (n : ℝ)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
  obtain ⟨hpow_nn, hpow_le⟩ := lam_pow_bounds ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp (n - 1) v
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (n : ℝ) * (imhLambda ν πDens pDens v) ^ (n - 1) / v ^ 2
    _ ≤ (n : ℝ) * 1 / v ^ 2 := by gcongr
    _ = (n : ℝ) * (1 / v ^ 2) := by ring

/-- Nonnegativity of `smithTierneyCoeff`. -/
theorem smithTierneyCoeff_nonneg (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0) (n : ℕ) (w : ℝ) :
    0 ≤ smithTierneyCoeff ν πDens pDens n w := by
  rw [smithTierneyCoeff_apply]
  refine setIntegral_nonneg measurableSet_Ioi fun v _ ↦ ?_
  have := imhLambda_nonneg ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp v; positivity

/-- Uniform upper bound `smithTierneyCoeff ν πDens pDens n w ≤ n / w` for `0 < w`. -/
theorem smithTierneyCoeff_le_div (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0) (n : ℕ) {w : ℝ} (hw : 0 < w) :
    smithTierneyCoeff ν πDens pDens n w ≤ (n : ℝ) / w := by
  rw [smithTierneyCoeff_apply]
  have h1 := setIntegral_mono_on
    (integrableOn_smithTierney_integrand ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp n hw)
    ((integrableOn_Ioi_one_div_sq hw).const_mul (n : ℝ)) measurableSet_Ioi fun v _ ↦ ?_
  · rw [integral_const_mul, integral_Ioi_one_div_sq hw] at h1
    linarith [show (n : ℝ) * (1 / w) = (n : ℝ) / w by ring]
  · obtain ⟨_, hpow_le⟩ := lam_pow_bounds ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp (n - 1) v
    calc (n : ℝ) * (imhLambda ν πDens pDens v) ^ (n - 1) / v ^ 2
      _ ≤ (n : ℝ) * 1 / v ^ 2 := by gcongr
      _ = (n : ℝ) * (1 / v ^ 2) := by ring

/-- First Smith–Tierney coefficient: $T_1(w) = 1 / w$ for $w > 0$. -/
theorem smithTierneyCoeff_one (ν : Measure E) (πDens pDens : E → ℝ) {w : ℝ} (hw : 0 < w) :
    smithTierneyCoeff ν πDens pDens 1 w = 1 / w := by
  simpa [smithTierneyCoeff_apply] using integral_Ioi_one_div_sq hw

/-- Decomposition of $T_n(w)$ at $w^\star$ when $0 < w \le w^\star$ and $w(y) \le w^\star$
everywhere. -/
theorem smithTierneyCoeff_eq_integral_Ioc_add (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    (n : ℕ) {w wStar : ℝ} (hw : 0 < w) (hw_le : w ≤ wStar)
    (hwStar : imhWeightSup πDens pDens ≤ wStar) :
    smithTierneyCoeff ν πDens pDens n w =
      (∫ v in Set.Ioc w wStar, (n : ℝ) * (imhLambda ν πDens pDens v) ^ (n - 1) / v ^ 2) +
        (1 - (1 - 1 / wStar) ^ n) := by
  have hwStar_ge_one : 1 ≤ wStar :=
    (one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd).trans hwStar
  have hint := integrableOn_smithTierney_integrand ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp n hw
  rw [smithTierneyCoeff_apply, ← Set.Ioc_union_Ioi_eq_Ioi hw_le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hw_le))]
  congr 1
  have hcongr : EqOn (fun v : ℝ ↦ (n : ℝ) * (imhLambda ν πDens pDens v) ^ (n - 1) / v ^ 2)
      (fun v : ℝ ↦ (n : ℝ) * (1 - 1 / v) ^ (n - 1) / v ^ 2) (Set.Ioi wStar) := fun v hv ↦ by
    dsimp only; rw [imhLambda_eq_one_sub_inv_of_imhWeightSup_le ν hπ_int hp_int hbdd
      ((zero_lt_one.trans_le hwStar_ge_one).trans hv) (hwStar.trans hv.le)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_nat_mul_one_sub_inv_pow_div_sq n hwStar_ge_one]

/-- Upper bound on $T_n(w)$ for $0 < w \le w^\star$ (`eqn` line 1110). -/
theorem smithTierneyCoeff_le_of_le (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    (n : ℕ) {w wStar : ℝ} (hw : 0 < w) (hw_le : w ≤ wStar)
    (hwStar : imhWeightSup πDens pDens ≤ wStar) :
    smithTierneyCoeff ν πDens pDens n w ≤
      (n : ℝ) * (1 - 1 / wStar) ^ (n - 1) * ((wStar - w) / (w * wStar)) +
        (1 - (1 - 1 / wStar) ^ n) := by
  have hwStar_ge_one : 1 ≤ wStar :=
    (one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd).trans hwStar
  have hwStar_pos : 0 < wStar := zero_lt_one.trans_le hwStar_ge_one
  have hr_nn : 0 ≤ 1 - 1 / wStar := sub_nonneg.mpr ((div_le_one hwStar_pos).mpr hwStar_ge_one)
  rw [smithTierneyCoeff_eq_integral_Ioc_add ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd n hw
    hw_le hwStar]
  gcongr
  have hmono := setIntegral_mono_on
    ((integrableOn_smithTierney_integrand ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp n hw).mono_set
      (Set.Ioc_subset_Ioi_self (a := wStar)))
    (((integrableOn_Ioi_one_div_sq hw).mono_set (Set.Ioc_subset_Ioi_self (a := wStar))).const_mul
      ((n : ℝ) * (1 - 1 / wStar) ^ (n - 1))) measurableSet_Ioc fun v hv ↦ ?_
  · rw [integral_const_mul, integral_Ioc_one_div_sq hw hw_le] at hmono; exact hmono
  · have hlam_le : imhLambda ν πDens pDens v ≤ 1 - 1 / wStar :=
      (monotone_imhLambda ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hv.2).trans_eq
        (imhLambda_eq_one_sub_inv_of_imhWeightSup_le ν hπ_int hp_int hbdd hwStar_pos hwStar)
    have hpow_le := pow_le_pow_left₀
      (imhLambda_nonneg ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp v) hlam_le (n - 1)
    calc (n : ℝ) * (imhLambda ν πDens pDens v) ^ (n - 1) / v ^ 2
      _ ≤ (n : ℝ) * (1 - 1 / wStar) ^ (n - 1) / v ^ 2 := by gcongr
      _ = (n : ℝ) * (1 - 1 / wStar) ^ (n - 1) * (1 / v ^ 2) := by ring

/-- High-weight cap: for $1 \le n$, $1 < w^\star$, and $w^\star - \frac{w^\star - 1}{2n} \le w \le
w^\star$, $T_n(w) \le 1 - \frac{1}{2}(1 - 1/w^\star)^n$. -/
theorem smithTierneyCoeff_le_one_sub_half_pow (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    {n : ℕ} (hn : 1 ≤ n) {w : ℝ}
    (hw_ge : imhWeightSup πDens pDens - (imhWeightSup πDens pDens - 1) / (2 * (n : ℝ)) ≤ w)
    (hw_le : w ≤ imhWeightSup πDens pDens) :
    smithTierneyCoeff ν πDens pDens n w ≤
      1 - (1 / 2 : ℝ) * (1 - 1 / imhWeightSup πDens pDens) ^ n := by
  let wStar := imhWeightSup πDens pDens
  have hwStar_ge_one : 1 ≤ wStar := one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hwStar_pos : 0 < wStar := zero_lt_one.trans_le hwStar_ge_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hw_ge_one : 1 ≤ w := by
    have : (wStar - 1) / (2 * (n : ℝ)) ≤ wStar - 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hw_pos : 0 < w := zero_lt_one.trans_le hw_ge_one
  have hr_nn : 0 ≤ 1 - 1 / wStar := sub_nonneg.mpr ((div_le_one hwStar_pos).mpr hwStar_ge_one)
  have h1 := smithTierneyCoeff_le_of_le ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd n hw_pos
    hw_le le_rfl
  have hfrac_le : (wStar - w) / (w * wStar) ≤ (1 - 1 / wStar) / (2 * (n : ℝ)) := by
    calc (wStar - w) / (w * wStar)
      _ ≤ ((wStar - 1) / (2 * (n : ℝ))) / wStar :=
        div_le_div₀ (by positivity) (by linarith) hwStar_pos
          (le_mul_of_one_le_left hwStar_pos.le hw_ge_one)
      _ = (1 - 1 / wStar) / (2 * (n : ℝ)) := by field_simp [hwStar_pos.ne', hn_pos.ne']
  have hterm : (n : ℝ) * (1 - 1 / wStar) ^ (n - 1) * ((wStar - w) / (w * wStar)) ≤
      (1 / 2 : ℝ) * (1 - 1 / wStar) ^ n := by
    calc (n : ℝ) * (1 - 1 / wStar) ^ (n - 1) * ((wStar - w) / (w * wStar))
      _ ≤ (n : ℝ) * (1 - 1 / wStar) ^ (n - 1) * ((1 - 1 / wStar) / (2 * (n : ℝ))) := by gcongr
      _ = (1 / 2 : ℝ) * ((1 - 1 / wStar) ^ (n - 1) * (1 - 1 / wStar)) := by
        field_simp [hn_pos.ne']
      _ = (1 / 2 : ℝ) * (1 - 1 / wStar) ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  linarith

section FubiniRecurrence

private noncomputable def imhLtTargetCdf (ν : Measure E) (πDens pDens : E → ℝ) (r : ℝ) : ℝ :=
  (imhTarget ν πDens).real {z : E | imhWeight πDens pDens z < r}

private lemma measurable_imhLtTargetCdf (ν : Measure E) {πDens : E → ℝ}
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1) (pDens : E → ℝ) :
    Measurable (imhLtTargetCdf ν πDens pDens) := by
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  have hmono : Monotone (imhLtTargetCdf ν πDens pDens) :=
    fun _ _ hr ↦ measureReal_mono fun _ hz ↦ lt_of_lt_of_le hz hr
  exact hmono.measurable

private lemma integrableOn_imhLtTargetCdf_div_sq (ν : Measure E) {πDens : E → ℝ}
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1) (pDens : E → ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r : ℝ ↦ imhLtTargetCdf ν πDens pDens r / r ^ 2) (Set.Ioi t) := by
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  refine (integrableOn_Ioi_one_div_sq ht).mono'
    ((measurable_imhLtTargetCdf ν hπ_int pDens).div (measurable_id.pow_const 2)
      ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
  dsimp only [imhLtTargetCdf]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg measureReal_nonneg (sq_nonneg r))]
  exact div_le_div_of_nonneg_right (measureReal_le_one_of_prob _ _) (sq_nonneg r)

private lemma integral_Ioi_imhLtTargetCdf_div_sq (ν : Measure E) {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) {t : ℝ} (ht : 0 < t) :
    ∫ r in Set.Ioi t, imhLtTargetCdf ν πDens pDens r / r ^ 2 =
      1 - imhLambda ν πDens pDens t := by
  let π := imhTarget ν πDens
  have hprobπ : IsProbabilityMeasure π := isProbabilityMeasure_imhTarget_of_eq_one h.hπ_int
  have hprobP : IsProbabilityMeasure (imhProposal ν pDens) :=
    isProbabilityMeasure_imhProposal_of_eq_one h.hp_int
  let μ : Measure ℝ := volume.restrict (Set.Ioi t)
  let F : ℝ × E → ℝ := fun q ↦ if imhWeight πDens pDens q.2 < q.1 then 1 / q.1 ^ 2 else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt ((h.hπ.div h.hp).comp measurable_snd) measurable_fst)
      (measurable_const.div (measurable_fst.pow_const 2)) measurable_const
  have hF_int : Integrable F (μ.prod π) :=
    integrable_prod_of_mul_bound hF_meas (integrableOn_Ioi_one_div_sq ht) (integrable_const 1)
      (Eventually.of_forall fun r ↦ Eventually.of_forall fun z ↦ by
        dsimp only [F]; split_ifs <;> simp [Real.norm_eq_abs, sq_nonneg])
  have hswap := integral_prod_symm F hF_int
  rw [integral_prod F hF_int] at hswap
  have hlhs : (∫ r in Set.Ioi t, ∫ z, F (r, z) ∂π) =
      ∫ r in Set.Ioi t, imhLtTargetCdf ν πDens pDens r / r ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hcongr : (fun z ↦ F (r, z)) =
        {z : E | imhWeight πDens pDens z < r}.indicator (fun _ ↦ 1 / r ^ 2) := by
      ext z; simp only [F, Set.indicator_apply, Set.mem_ofPred_eq]
    have hlt_meas : MeasurableSet {z : E | imhWeight πDens pDens z < r} :=
      measurableSet_lt (h.hπ.div h.hp) measurable_const
    rw [hcongr, integral_indicator_const (1 / r ^ 2) hlt_meas, smul_eq_mul]
    dsimp only [imhLtTargetCdf, π]; ring
  have hrhs : (∫ z, (∫ r in Set.Ioi t, F (r, z)) ∂π) =
      ∫ z, 1 / max t (imhWeight πDens pDens z) ∂π := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hm_pos : 0 < max t (imhWeight πDens pDens z) := lt_of_lt_of_le ht (le_max_left _ _)
    have hcongr : EqOn (fun r ↦ F (r, z))
        ((Set.Ioi (max t (imhWeight πDens pDens z))).indicator (fun r ↦ 1 / r ^ 2))
        (Set.Ioi t) := by
      intro r hr; simp only [F, Set.indicator_apply, Set.mem_Ioi, max_lt_iff] at hr ⊢
      by_cases hwr : imhWeight πDens pDens z < r
      · simp only [hwr, hr, and_self, ↓reduceIte]
      · simp only [hwr, hr, and_false, ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioi,
      Set.Ioi_inter_Ioi, ← max_assoc, max_self, integral_Ioi_one_div_sq hm_pos]
  change (∫ r in Set.Ioi t, ∫ z, F (r, z) ∂π) = (∫ z, (∫ r in Set.Ioi t, F (r, z)) ∂π) at hswap
  rw [hlhs, hrhs] at hswap; rw [hswap]
  let C : Set E := imhSublevel πDens pDens t
  have hCm : MeasurableSet C := measurableSet_imhSublevel h.hπ h.hp t
  have hint_max : Integrable (fun z ↦ 1 / max t (imhWeight πDens pDens z)) π := by
    refine (integrable_const (1 / t)).mono'
      ((measurable_const.div (measurable_const.max (h.hπ.div h.hp))).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    have hm_pos : 0 < max t (imhWeight πDens pDens z) := lt_of_lt_of_le ht (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one ht (le_max_left _ _)
  have hC_int : (∫ z in C, 1 / max t (imhWeight πDens pDens z) ∂π) =
      imhTargetCdf ν πDens pDens t / t := by
    rw [setIntegral_congr_fun hCm (fun z (hz : imhWeight πDens pDens z ≤ t) ↦
        show 1 / max t (imhWeight πDens pDens z) = 1 / t by rw [max_eq_left hz]),
      setIntegral_const, smul_eq_mul, imhTargetCdf_apply]
    dsimp only [π, C]; ring
  have hCc_int : (∫ z in Cᶜ, 1 / max t (imhWeight πDens pDens z) ∂π) =
      1 - imhProposalCdf ν πDens pDens t := by
    have hcongr : EqOn (fun z ↦ 1 / max t (imhWeight πDens pDens z))
        (fun z ↦ 1 / imhWeight πDens pDens z) Cᶜ := fun z hz ↦ by
      dsimp only; rw [max_eq_right (not_le.mp hz).le]
    have hmeas_inv : Measurable (fun z ↦ ENNReal.ofReal (1 / imhWeight πDens pDens z)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.div (h.hπ.div h.hp))
    rw [setIntegral_congr_fun hCm.compl hcongr]
    dsimp only [π]
    rw [imhTarget_eq_withDensity h.hπ_int, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun z ↦ div_nonneg zero_le_one
          (imhWeight_nonneg (h.hπ_nn z) (h.hp_nn z)))
        (measurable_const.div (h.hπ.div h.hp)).aestronglyMeasurable,
      setLIntegral_withDensity_eq_setLIntegral_mul ν (ENNReal.measurable_ofReal.comp h.hπ)
        hmeas_inv hCm.compl, imhProposalCdf_apply,
      ← measureReal_compl_of_prob (imhProposal ν pDens) hCm,
      imhProposal_real_apply ν pDens hCm.compl, h.hp_int, ENNReal.toReal_one, div_one]
    congr 1
    refine setLIntegral_congr_fun hCm.compl fun z _ ↦ ?_
    rw [Pi.mul_apply, Function.comp_apply, ← ENNReal.ofReal_mul (h.hπ_nn z), imhWeight_apply]
    congr 1; field_simp [(h.hπ_pos z).ne', (h.hp_pos z).ne']
  rw [← integral_add_compl hCm hint_max, hC_int, hCc_int,
    imhLambda_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht.not_ge]
  ring

private lemma integral_Ioo_imhLtTargetCdf_div_sq (ν : Measure E) {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Set.Ioo a b, imhLtTargetCdf ν πDens pDens r / r ^ 2 =
      imhLambda ν πDens pDens b - imhLambda ν πDens pDens a := by
  have hint := integrableOn_imhLtTargetCdf_div_sq ν h.hπ_int pDens ha
  have hunion := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hab))
  rw [Set.Ioc_union_Ioi_eq_Ioi hab, integral_Ioc_eq_integral_Ioo,
    integral_Ioi_imhLtTargetCdf_div_sq ν h ha,
    integral_Ioi_imhLtTargetCdf_div_sq ν h (ha.trans_le hab)] at hunion
  linarith

private lemma integrableOn_lam_pow_mul_g (ν : Measure E) {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) (c : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun r : ℝ ↦ c * (imhLambda ν πDens pDens r) ^ k *
      (imhLtTargetCdf ν πDens pDens r / r ^ 2)) (Set.Ioi x) := by
  have hmeas : Measurable (fun r : ℝ ↦ c * (imhLambda ν πDens pDens r) ^ k *
      (imhLtTargetCdf ν πDens pDens r / r ^ 2)) :=
    (measurable_const.mul ((measurable_imhLambda ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn
      h.hsupp).pow_const k)).mul ((measurable_imhLtTargetCdf ν h.hπ_int pDens).div
      (measurable_id.pow_const 2))
  refine ((integrableOn_imhLtTargetCdf_div_sq ν h.hπ_int pDens hx).const_mul |c|).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
  obtain ⟨hpow_nn, hpow_le⟩ := lam_pow_bounds ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn
    h.hsupp k r
  have hg_nn : 0 ≤ imhLtTargetCdf ν πDens pDens r / r ^ 2 :=
    div_nonneg measureReal_nonneg (sq_nonneg r)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpow_nn, abs_of_nonneg hg_nn]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg c) hpow_le) hg_nn

private lemma integrableOn_lam_pow_div_sq (ν : Measure E) {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) (c : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ c * (imhLambda ν πDens pDens u) ^ k / u ^ 2) (Set.Ioi x) := by
  have hmeas : Measurable (fun u : ℝ ↦ c * (imhLambda ν πDens pDens u) ^ k / u ^ 2) :=
    (measurable_const.mul ((measurable_imhLambda ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn
      h.hsupp).pow_const k)).div (measurable_id.pow_const 2)
  refine ((integrableOn_Ioi_one_div_sq hx).const_mul |c|).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  obtain ⟨hpow_nn, hpow_le⟩ := lam_pow_bounds ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn
    h.hsupp k u
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hpow_nn, abs_of_nonneg (sq_nonneg u),
    mul_one_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg c) hpow_le) (sq_nonneg u)

private lemma integral_Ioo_nat_mul_lam_pow_mul_g (ν : Measure E) {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) :
    ∀ (n : ℕ), 1 ≤ n → ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∫ r in Set.Ioo a b, (n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) *
        (imhLtTargetCdf ν πDens pDens r / r ^ 2) =
        (imhLambda ν πDens pDens b) ^ n - (imhLambda ν πDens pDens a) ^ n := by
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one h.hπ_int
  have hlam_meas := measurable_imhLambda ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn h.hsupp
  let g : ℝ → ℝ := fun r ↦ imhLtTargetCdf ν πDens pDens r / r ^ 2
  have hg_meas : Measurable g :=
    (measurable_imhLtTargetCdf ν h.hπ_int pDens).div (measurable_id.pow_const 2)
  have hint_ck (c : ℝ) (k : ℕ) {x y : ℝ} (hx : 0 < x) :
      IntegrableOn (fun r : ℝ ↦ c * (imhLambda ν πDens pDens r) ^ k * g r) (Set.Ioo x y) :=
    (integrableOn_lam_pow_mul_g ν h c k hx).mono_set (Set.Ioo_subset_Ioi_self (a := y))
  intro n; induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro _ a b ha hab
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simpa [g] using integral_Ioo_imhLtTargetCdf_div_sq ν h ha hab
    · have ih_ab := ih hn_pos ha hab
      let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
      have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
      let H : ℝ × ℝ → ℝ := fun q ↦
        (n : ℝ) * (imhLambda ν πDens pDens q.1) ^ (n - 1) * g q.1 * g q.2
      have hH_meas : Measurable H :=
        ((measurable_const.mul (hlam_meas.pow_const (n - 1))).mul hg_meas).comp measurable_fst
          |>.mul (hg_meas.comp measurable_snd)
      have hH_int : Integrable H (μ.prod μ) :=
        integrable_prod_of_mul_bound hH_meas (hint_ck (n : ℝ) (n - 1) ha)
          ((integrableOn_imhLtTargetCdf_div_sq ν h.hπ_int pDens ha).mono_set
            (Set.Ioo_subset_Ioi_self (a := b)))
          (Eventually.of_forall fun r ↦ Eventually.of_forall fun s ↦ by
            have hg_r_nn : 0 ≤ g r := div_nonneg measureReal_nonneg (sq_nonneg r)
            have hg_s_nn : 0 ≤ g s := div_nonneg measureReal_nonneg (sq_nonneg s)
            have hpow_nn := (lam_pow_bounds ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn
              h.hsupp (n - 1) r).1
            dsimp only [H]
            rw [Real.norm_eq_abs, abs_of_nonneg
              (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hpow_nn) hg_r_nn) hg_s_nn)])
      have hprod1 : (∫ q, H q ∂(μ.prod μ)) =
          ((imhLambda ν πDens pDens b) ^ n - (imhLambda ν πDens pDens a) ^ n) *
            (imhLambda ν πDens pDens b - imhLambda ν πDens pDens a) := by
        rw [integral_prod H hH_int]; simp only [H, integral_const_mul, μ]
        rw [integral_mul_const, ih_ab, integral_Ioo_imhLtTargetCdf_div_sq ν h ha hab]
      let S₁ : Set (ℝ × ℝ) := {q | q.2 < q.1}
      have hS₁m : MeasurableSet S₁ := measurableSet_lt measurable_snd measurable_fst
      have hpart1 : (∫ q in S₁, H q ∂(μ.prod μ)) =
          ∫ r in Set.Ioo a b, (n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) *
            (imhLambda ν πDens pDens r - imhLambda ν πDens pDens a) * g r := by
        rw [← integral_indicator hS₁m, integral_prod _ (hH_int.indicator hS₁m)]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hcongr : EqOn (fun s ↦ S₁.indicator H (r, s))
            ((Set.Ioo a r).indicator (fun s ↦
              (n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) * g r * g s)) (Set.Ioo a b) := by
          intro s hs; simp only [S₁, H, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioo] at hs ⊢
          by_cases hsr : s < r
          · simp only [hsr, hs.1, and_self, ↓reduceIte]
          · simp only [hsr, and_false, ↓reduceIte]
        change (∫ s in Set.Ioo a b, S₁.indicator H (r, s)) = _
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
          setIntegral_indicator measurableSet_Ioo, Set.Ioo_inter_Ioo, max_self,
          min_eq_right hr.2.le, integral_const_mul,
          integral_Ioo_imhLtTargetCdf_div_sq ν h ha hr.1.le]; ring
      have hpart2 : (∫ q in S₁ᶜ, H q ∂(μ.prod μ)) =
          ∫ s in Set.Ioo a b,
            ((imhLambda ν πDens pDens s) ^ n - (imhLambda ν πDens pDens a) ^ n) * g s := by
        rw [← integral_indicator hS₁m.compl, integral_prod_symm _ (hH_int.indicator hS₁m.compl)]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hcongr : EqOn (fun r ↦ S₁ᶜ.indicator H (r, s))
            ((Set.Ioc a s).indicator (fun r ↦
              ((n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) * g r) * g s)) (Set.Ioo a b) := by
          intro r hr; simp only [S₁, H, Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq,
            not_lt, Set.mem_Ioc, Set.mem_Ioo] at hr ⊢
          by_cases hrs : r ≤ s
          · simp only [hrs, hr.1, and_self, ↓reduceIte]
          · simp only [hrs, and_false, ↓reduceIte]
        change (∫ r in Set.Ioo a b, S₁ᶜ.indicator H (r, s)) = _
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
          setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioo_right hs.2),
          integral_mul_const, integral_Ioc_eq_integral_Ioo, ih hn_pos ha hs.1.le]
      have hpow_r (r : ℝ) : (imhLambda ν πDens pDens r) ^ (n - 1) * imhLambda ν πDens pDens r =
          (imhLambda ν πDens pDens r) ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn_pos]
      have hi1 : IntegrableOn (fun r : ℝ ↦ (n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) *
          (imhLambda ν πDens pDens r - imhLambda ν πDens pDens a) * g r) (Set.Ioo a b) := by
        have heq : (fun r : ℝ ↦ (n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) *
            (imhLambda ν πDens pDens r - imhLambda ν πDens pDens a) * g r) = fun r : ℝ ↦
            (n : ℝ) * (imhLambda ν πDens pDens r) ^ n * g r -
              (imhLambda ν πDens pDens a * (n : ℝ)) * (imhLambda ν πDens pDens r) ^ (n - 1) *
                g r := by ext r; linear_combination (n : ℝ) * g r * hpow_r r
        rw [heq]; exact (hint_ck (n : ℝ) n ha).sub (hint_ck _ (n - 1) ha)
      have hi2 : IntegrableOn (fun r : ℝ ↦
          ((imhLambda ν πDens pDens r) ^ n - (imhLambda ν πDens pDens a) ^ n) * g r)
          (Set.Ioo a b) := by
        have heq : (fun r : ℝ ↦
            ((imhLambda ν πDens pDens r) ^ n - (imhLambda ν πDens pDens a) ^ n) * g r) = fun r : ℝ ↦
            (1 : ℝ) * (imhLambda ν πDens pDens r) ^ n * g r -
              ((imhLambda ν πDens pDens a) ^ n) * (imhLambda ν πDens pDens r) ^ 0 * g r := by
          ext r; simp only [pow_zero, mul_one]; ring
        rw [heq]; exact (hint_ck 1 n ha).sub (hint_ck _ 0 ha)
      have hg_int_Ioo := (integrableOn_imhLtTargetCdf_div_sq ν h.hπ_int pDens ha).mono_set
        (Set.Ioo_subset_Ioi_self (a := b))
      have hsum_int : ((∫ r in Set.Ioo a b, (n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) *
            (imhLambda ν πDens pDens r - imhLambda ν πDens pDens a) * g r) +
          (∫ r in Set.Ioo a b,
            ((imhLambda ν πDens pDens r) ^ n - (imhLambda ν πDens pDens a) ^ n) * g r)) +
          (imhLambda ν πDens pDens a *
            (∫ r in Set.Ioo a b, (n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) * g r) +
          (imhLambda ν πDens pDens a) ^ n * (∫ r in Set.Ioo a b, g r)) =
          ∫ r in Set.Ioo a b, ((n + 1 : ℕ) : ℝ) * (imhLambda ν πDens pDens r) ^ n * g r := by
        have hpt : (fun r : ℝ ↦ ((n + 1 : ℕ) : ℝ) * (imhLambda ν πDens pDens r) ^ n * g r) =
            fun r : ℝ ↦ (((n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) *
              (imhLambda ν πDens pDens r - imhLambda ν πDens pDens a) * g r +
              ((imhLambda ν πDens pDens r) ^ n - (imhLambda ν πDens pDens a) ^ n) * g r) +
              (imhLambda ν πDens pDens a *
                ((n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) * g r) +
                (imhLambda ν πDens pDens a) ^ n * g r)) := by
          ext r; dsimp only [g]; push_cast
          have h1 := congrArg (fun x ↦ ((n : ℝ) * x + imhLambda ν πDens pDens r ^ n) *
            (imhLtTargetCdf ν πDens pDens r / r ^ 2)) (hpow_r r)
          linarith [show ((n : ℝ) + 1) * imhLambda ν πDens pDens r ^ n *
              (imhLtTargetCdf ν πDens pDens r / r ^ 2) =
              ((n : ℝ) * imhLambda ν πDens pDens r ^ n + imhLambda ν πDens pDens r ^ n) *
                (imhLtTargetCdf ν πDens pDens r / r ^ 2) by ring]
        have hi3 : IntegrableOn (fun r ↦ imhLambda ν πDens pDens a *
            ((n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) * g r)) (Set.Ioo a b) ℙ :=
          (hint_ck (n : ℝ) (n - 1) ha).const_mul (imhLambda ν πDens pDens a)
        have hi4 : IntegrableOn (fun r ↦ (imhLambda ν πDens pDens a) ^ n * g r) (Set.Ioo a b) ℙ :=
          hg_int_Ioo.const_mul ((imhLambda ν πDens pDens a) ^ n)
        have hi12 : IntegrableOn (fun r ↦ (n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) *
            (imhLambda ν πDens pDens r - imhLambda ν πDens pDens a) * g r +
            ((imhLambda ν πDens pDens r) ^ n - (imhLambda ν πDens pDens a) ^ n) * g r)
            (Set.Ioo a b) ℙ := hi1.add hi2
        have hi34 : IntegrableOn (fun r ↦ imhLambda ν πDens pDens a *
            ((n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) * g r) +
            (imhLambda ν πDens pDens a) ^ n * g r) (Set.Ioo a b) ℙ := hi3.add hi4
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2,
          ← integral_add hi3 hi4, ← integral_add hi12 hi34, ← hpt]
      rw [← integral_add_compl hS₁m hH_int, hpart1, hpart2] at hprod1
      rw [ih_ab, integral_Ioo_imhLtTargetCdf_div_sq ν h ha hab] at hsum_int
      have halg : (imhLambda ν πDens pDens b) ^ (n + 1) - (imhLambda ν πDens pDens a) ^ (n + 1) =
          ((imhLambda ν πDens pDens b) ^ n - (imhLambda ν πDens pDens a) ^ n) *
            (imhLambda ν πDens pDens b - imhLambda ν πDens pDens a) +
          (imhLambda ν πDens pDens a *
            ((imhLambda ν πDens pDens b) ^ n - (imhLambda ν πDens pDens a) ^ n) +
            (imhLambda ν πDens pDens a) ^ n *
              (imhLambda ν πDens pDens b - imhLambda ν πDens pDens a)) := by
        rw [pow_succ, pow_succ]; ring
      simp only [Nat.add_sub_cancel]; linarith

private lemma integral_Ioi_lam_pow_sub_div_sq (ν : Measure E) {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in Set.Ioi b, ((imhLambda ν πDens pDens u) ^ n - (imhLambda ν πDens pDens a) ^ n) /
        u ^ 2 =
      ∫ r in Set.Ioi a, (n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) *
        (imhLtTargetCdf ν πDens pDens r / r ^ 2) / max r b := by
  have hb : 0 < b := ha.trans_le hab
  have hlam_meas := measurable_imhLambda ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn h.hsupp
  let g : ℝ → ℝ := fun r ↦ imhLtTargetCdf ν πDens pDens r / r ^ 2
  have hg_meas : Measurable g :=
    (measurable_imhLtTargetCdf ν h.hπ_int pDens).div (measurable_id.pow_const 2)
  let K : ℝ × ℝ → ℝ := fun q ↦
    if q.2 < q.1 then (n : ℝ) * (imhLambda ν πDens pDens q.2) ^ (n - 1) * g q.2 / q.1 ^ 2 else 0
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (((measurable_const.mul (hlam_meas.pow_const (n - 1))).mul hg_meas).comp measurable_snd
        |>.div (measurable_fst.pow_const 2)) measurable_const
  have hK_int : Integrable K ((volume.restrict (Set.Ioi b)).prod (volume.restrict (Set.Ioi a))) :=
    integrable_prod_of_mul_bound hK_meas ((integrableOn_Ioi_one_div_sq hb).const_mul (n : ℝ))
      (integrableOn_imhLtTargetCdf_div_sq ν h.hπ_int pDens ha)
      (Eventually.of_forall fun u ↦ Eventually.of_forall fun r ↦ by
        dsimp only [K]
        obtain ⟨_, hpow_le⟩ := lam_pow_bounds ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn
          h.hsupp (n - 1) r
        have hg_nn : 0 ≤ g r := div_nonneg measureReal_nonneg (sq_nonneg r)
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc (n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) * g r / u ^ 2
            _ ≤ (n : ℝ) * 1 * g r / u ^ 2 := by gcongr
            _ = (n : ℝ) * (1 / u ^ 2) * g r := by ring
        · simp only [norm_zero]; positivity)
  have hswap := integral_prod_symm K hK_int
  rw [integral_prod K hK_int] at hswap
  have hlhs : (∫ u in Set.Ioi b, ∫ r in Set.Ioi a, K (u, r)) =
      ∫ u in Set.Ioi b, ((imhLambda ν πDens pDens u) ^ n - (imhLambda ν πDens pDens a) ^ n) /
        u ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hcongr : EqOn (fun r ↦ K (u, r))
        ((Set.Ioo a u).indicator (fun r ↦
          ((n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) * g r) / u ^ 2)) (Set.Ioi a) := by
      intro r hr; simp only [K, Set.indicator_apply, Set.mem_Ioo, Set.mem_Ioi] at hr ⊢
      by_cases hru : r < u <;> simp [hr, hru]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioo,
      Set.Ioi_inter_Ioo, max_self, integral_div,
      integral_Ioo_nat_mul_lam_pow_mul_g ν h n hn ha (hab.trans hu.le)]
  have hrhs : (∫ r in Set.Ioi a, ∫ u in Set.Ioi b, K (u, r)) =
      ∫ r in Set.Ioi a, (n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) * g r / max r b := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hm_pos : 0 < max r b := lt_of_lt_of_le hb (le_max_right _ _)
    have hcongr : EqOn (fun u ↦ K (u, r))
        ((Set.Ioi (max r b)).indicator (fun u ↦
          ((n : ℝ) * (imhLambda ν πDens pDens r) ^ (n - 1) * g r) * (1 / u ^ 2))) (Set.Ioi b) := by
      intro u hu; simp only [K, Set.indicator_apply, Set.mem_Ioi, max_lt_iff] at hu ⊢
      by_cases hru : r < u
      · simp only [hru, hu, and_true, ↓reduceIte]; ring
      · simp [hru]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_left_comm, max_self, integral_const_mul,
      integral_Ioi_one_div_sq hm_pos]; ring
  change (∫ u in Set.Ioi b, ∫ r in Set.Ioi a, K (u, r)) =
    (∫ r in Set.Ioi a, ∫ u in Set.Ioi b, K (u, r)) at hswap
  rw [hlhs, hrhs] at hswap; exact hswap

/-- Unified Fubini / integration-by-parts recurrence for `smithTierneyCoeff`: for $1 \le n$ and
$a, b > 0$, $T_{n+1}(\max(a, b)) = \lambda(a)^n T_1(\max(a, b)) + \lambda(b) T_n(\max(a, b)) +
\int T_n(\max(a, w(z))) T_1(\max(w(z), b)) \, \mathrm{d}\pi(z)$. -/
theorem smithTierneyCoeff_succ_max (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_pos : ∀ y, 0 < πDens y) (hp_pos : ∀ y, 0 < pDens y)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    smithTierneyCoeff ν πDens pDens (n + 1) (max a b) =
      (imhLambda ν πDens pDens a) ^ n * smithTierneyCoeff ν πDens pDens 1 (max a b) +
        imhLambda ν πDens pDens b * smithTierneyCoeff ν πDens pDens n (max a b) +
        ∫ z, smithTierneyCoeff ν πDens pDens n (max a (imhWeight πDens pDens z)) *
          smithTierneyCoeff ν πDens pDens 1 (max (imhWeight πDens pDens z) b)
          ∂(imhTarget ν πDens) := by
  have hh : PosIMHHyp ν πDens pDens := ⟨hπ, hp, hπ_int, hp_int, hπ_pos, hp_pos⟩
  let m := max a b
  have hm : 0 < m := lt_of_lt_of_le ha (le_max_left a b)
  have hlam_meas := measurable_imhLambda ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp
  have hw_meas : Measurable (imhWeight πDens pDens) := hπ.div hp
  let π := imhTarget ν πDens
  have hprobπ : IsProbabilityMeasure π := isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  let g : ℝ → ℝ := fun r ↦ imhLtTargetCdf ν πDens pDens r / r ^ 2
  let μa : Measure ℝ := volume.restrict (Set.Ioi a)
  let μb : Measure ℝ := volume.restrict (Set.Ioi b)
  let Φ : (ℝ × ℝ) × E → ℝ := fun q ↦
    if imhWeight πDens pDens q.2 < q.1.1 ∧ imhWeight πDens pDens q.2 < q.1.2 then
      ((n : ℝ) * (imhLambda ν πDens pDens q.1.1) ^ (n - 1) / q.1.1 ^ 2) * (1 / q.1.2 ^ 2)
    else 0
  have hΦ_meas : Measurable Φ :=
    Measurable.ite
      ((measurableSet_lt (hw_meas.comp measurable_snd) (measurable_fst.comp measurable_fst)).inter
        (measurableSet_lt (hw_meas.comp measurable_snd) (measurable_snd.comp measurable_fst)))
      (((measurable_const.mul (hlam_meas.pow_const (n - 1))).div (measurable_id.pow_const 2)).comp
        (measurable_fst.comp measurable_fst) |>.mul
        ((measurable_const.div (measurable_id.pow_const 2)).comp
          (measurable_snd.comp measurable_fst))) measurable_const
  have hΦ_int : Integrable Φ ((μa.prod μb).prod π) :=
    integrable_prod_of_mul_bound hΦ_meas
      (((integrableOn_Ioi_one_div_sq ha).const_mul (n : ℝ)).mul_prod
        (integrableOn_Ioi_one_div_sq hb)) (integrable_const 1)
      (Eventually.of_forall fun ⟨u, v⟩ ↦ Eventually.of_forall fun z ↦ by
        dsimp only [Φ]
        obtain ⟨_, hpow_le⟩ := lam_pow_bounds ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn
          hh.hsupp (n - 1) u
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc ((n : ℝ) * (imhLambda ν πDens pDens u) ^ (n - 1) / u ^ 2) * (1 / v ^ 2)
            _ ≤ ((n : ℝ) * 1 / u ^ 2) * (1 / v ^ 2) := by gcongr
            _ = ((n : ℝ) * (1 / u ^ 2)) * (1 / v ^ 2) * 1 := by ring
        · simp only [norm_zero]; positivity)
  have hswap := integral_prod_symm Φ hΦ_int
  rw [integral_prod Φ hΦ_int] at hswap
  have h_z_side : (∫ z, ∫ p, Φ (p, z) ∂(μa.prod μb) ∂π) =
      ∫ z, smithTierneyCoeff ν πDens pDens n (max a (imhWeight πDens pDens z)) *
        smithTierneyCoeff ν πDens pDens 1 (max (imhWeight πDens pDens z) b) ∂π := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hcongr_on : EqOn (fun p : ℝ × ℝ ↦ Φ (p, z))
        (fun p : ℝ × ℝ ↦
          ((Set.Ioi (max a (imhWeight πDens pDens z))).indicator
            (fun u ↦ (n : ℝ) * (imhLambda ν πDens pDens u) ^ (n - 1) / u ^ 2) p.1) *
          ((Set.Ioi (max (imhWeight πDens pDens z) b)).indicator
            (fun v ↦ (1 : ℝ) / v ^ 2) p.2)) (Set.Ioi a ×ˢ Set.Ioi b) := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      simp only [Φ, Set.indicator_apply, Set.mem_Ioi, max_lt_iff] at hu hv ⊢
      by_cases hwu : imhWeight πDens pDens z < u <;> by_cases hwv : imhWeight πDens pDens z < v
      · simp only [hu, hv, hwu, hwv, and_self, ↓reduceIte]
      · simp only [hu, hv, hwu, hwv, and_true, and_false, ↓reduceIte, mul_zero]
      · simp only [hu, hv, hwu, hwv, and_true, and_false, ↓reduceIte, zero_mul]
      · simp only [hu, hv, hwu, hwv, and_false, ↓reduceIte, zero_mul]
    have hae_ab : ∀ᵐ p ∂(μa.prod μb), p ∈ Set.Ioi a ×ˢ Set.Ioi b := by
      dsimp only [μa, μb]; rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    rw [integral_congr_ae (hae_ab.mono fun p hp ↦ hcongr_on hp), integral_prod_mul,
      setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, ← max_assoc, max_self,
      setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
      show max b (max (imhWeight πDens pDens z) b) = max (imhWeight πDens pDens z) b by
        rw [max_comm b, max_assoc, max_self]]
    simp only [smithTierneyCoeff_apply, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
  have h_p_side : (∫ p, ∫ z, Φ (p, z) ∂π ∂(μa.prod μb)) =
      ∫ p : ℝ × ℝ, ((n : ℝ) * (imhLambda ν πDens pDens p.1) ^ (n - 1) / p.1 ^ 2) *
        (1 / p.2 ^ 2) * imhLtTargetCdf ν πDens pDens (min p.1 p.2) ∂(μa.prod μb) := by
    refine integral_congr_ae (Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
    dsimp only
    have hcongr_z : (fun z ↦ Φ ((u, v), z)) =
        {z : E | imhWeight πDens pDens z < min u v}.indicator
          (fun _ ↦ ((n : ℝ) * (imhLambda ν πDens pDens u) ^ (n - 1) / u ^ 2) * (1 / v ^ 2)) := by
      ext z; simp only [Φ, Set.indicator_apply, Set.mem_ofPred_eq, lt_min_iff]
    rw [hcongr_z, integral_indicator_const _ (measurableSet_lt hw_meas measurable_const),
      smul_eq_mul, mul_comm]; rfl
  let Ψ : ℝ × ℝ → ℝ := fun p ↦
    ((n : ℝ) * (imhLambda ν πDens pDens p.1) ^ (n - 1) / p.1 ^ 2) *
      (1 / p.2 ^ 2) * imhLtTargetCdf ν πDens pDens (min p.1 p.2)
  have hΨ_int : Integrable Ψ (μa.prod μb) := by
    have hmeas_Ψ : Measurable Ψ :=
      (((measurable_const.mul (hlam_meas.pow_const (n - 1))).div (measurable_id.pow_const 2)).comp
        measurable_fst |>.mul ((measurable_const.div (measurable_id.pow_const 2)).comp
        measurable_snd)).mul
        ((measurable_imhLtTargetCdf ν hπ_int pDens).comp (measurable_fst.min measurable_snd))
    refine (((integrableOn_Ioi_one_div_sq ha).const_mul (n : ℝ)).mul_prod
      (integrableOn_Ioi_one_div_sq hb)).mono' hmeas_Ψ.aestronglyMeasurable
      (Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
    dsimp only [Ψ]
    obtain ⟨_, hpow_le⟩ := lam_pow_bounds ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp (n - 1) u
    have hlt_nn : 0 ≤ imhLtTargetCdf ν πDens pDens (min u v) := measureReal_nonneg
    have hlt_le : imhLtTargetCdf ν πDens pDens (min u v) ≤ 1 := measureReal_le_one_of_prob _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ((n : ℝ) * (imhLambda ν πDens pDens u) ^ (n - 1) / u ^ 2) * (1 / v ^ 2) *
          imhLtTargetCdf ν πDens pDens (min u v)
      _ ≤ ((n : ℝ) * 1 / u ^ 2) * (1 / v ^ 2) * 1 := by gcongr
      _ = ((n : ℝ) * (1 / u ^ 2)) * (1 / v ^ 2) := by ring
  let L : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hLm : MeasurableSet L := measurableSet_lt measurable_fst measurable_snd
  have hi_1 := integrableOn_lam_pow_div_sq ν hh 1 n hm
  have hi_n1 := integrableOn_lam_pow_div_sq ν hh (n : ℝ) n hm
  have hL_part : (∫ p in L, Ψ p ∂(μa.prod μb)) =
      (∫ u in Set.Ioi m, (1 : ℝ) * (imhLambda ν πDens pDens u) ^ n / u ^ 2) -
        (imhLambda ν πDens pDens a) ^ n * smithTierneyCoeff ν πDens pDens 1 m := by
    rw [← integral_indicator hLm, integral_prod _ (hΨ_int.indicator hLm)]
    have h_inner : (∫ u in Set.Ioi a, ∫ v in Set.Ioi b, L.indicator Ψ (u, v)) =
        ∫ u in Set.Ioi a, (n : ℝ) * (imhLambda ν πDens pDens u) ^ (n - 1) * g u / max u m := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hm_ub : 0 < max u b := lt_of_lt_of_le hb (le_max_right _ _)
      have hmax_eq : max u b = max u m :=
        le_antisymm (max_le (le_max_left _ _) ((le_max_right a b).trans (le_max_right u _)))
          (max_le (le_max_left _ _) (max_le (hu.le.trans (le_max_left u b)) (le_max_right u b)))
      have hcongr_v : EqOn (fun v ↦ L.indicator Ψ (u, v))
          ((Set.Ioi (max u b)).indicator (fun v ↦
            ((n : ℝ) * (imhLambda ν πDens pDens u) ^ (n - 1) * g u) * (1 / v ^ 2)))
        (Set.Ioi b) := by
        intro v hv; simp only [L, Ψ, g, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi,
          max_lt_iff] at hv ⊢
        by_cases huv : u < v
        · rw [min_eq_left huv.le]; simp only [huv, hv, and_true, ↓reduceIte]; ring
        · simp [huv]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_v, setIntegral_indicator measurableSet_Ioi,
        Set.Ioi_inter_Ioi, max_left_comm, max_self, integral_const_mul,
        integral_Ioi_one_div_sq hm_ub, hmax_eq]; ring
    change (∫ u in Set.Ioi a, ∫ v in Set.Ioi b, L.indicator Ψ (u, v)) = _
    rw [h_inner]; dsimp only [g]
    rw [← integral_Ioi_lam_pow_sub_div_sq ν hh hn ha (le_max_left a b)]
    have hsub_fn : (fun u : ℝ ↦
        ((imhLambda ν πDens pDens u) ^ n - (imhLambda ν πDens pDens a) ^ n) / u ^ 2) =
        fun u : ℝ ↦ (1 : ℝ) * (imhLambda ν πDens pDens u) ^ n / u ^ 2 -
          (imhLambda ν πDens pDens a) ^ n * (1 / u ^ 2) := by ext u; ring
    rw [hsub_fn, integral_sub hi_1 ((integrableOn_Ioi_one_div_sq hm).const_mul _),
      integral_const_mul, integral_Ioi_one_div_sq hm, smithTierneyCoeff_one ν πDens pDens hm]
  have hLc_part : (∫ p in Lᶜ, Ψ p ∂(μa.prod μb)) =
      (∫ u in Set.Ioi m, (n : ℝ) * (imhLambda ν πDens pDens u) ^ n / u ^ 2) -
        imhLambda ν πDens pDens b * smithTierneyCoeff ν πDens pDens n m := by
    rw [← integral_indicator hLm.compl, integral_prod _ (hΨ_int.indicator hLm.compl)]
    have h_inner : (∫ u in Set.Ioi a, ∫ v in Set.Ioi b, Lᶜ.indicator Ψ (u, v)) =
        ∫ u in Set.Ioi m, (n : ℝ) * (imhLambda ν πDens pDens u) ^ (n - 1) / u ^ 2 *
          (imhLambda ν πDens pDens u - imhLambda ν πDens pDens b) := by
      have hcongr_u : EqOn (fun u ↦ ∫ v in Set.Ioi b, Lᶜ.indicator Ψ (u, v))
          ((Set.Ioi m).indicator (fun u ↦
            (n : ℝ) * (imhLambda ν πDens pDens u) ^ (n - 1) / u ^ 2 *
              (imhLambda ν πDens pDens u - imhLambda ν πDens pDens b))) (Set.Ioi a) := by
        intro u hu; simp only [Set.mem_Ioi] at hu; dsimp only
        by_cases hbu : b < u
        · rw [Set.indicator_of_mem (by simp [m, hu, hbu])]
          have hcongr_v : EqOn (fun v ↦ Lᶜ.indicator Ψ (u, v))
              ((Set.Ioc b u).indicator (fun v ↦
                ((n : ℝ) * (imhLambda ν πDens pDens u) ^ (n - 1) / u ^ 2) * g v)) (Set.Ioi b) := by
            intro v hv; simp only [L, Ψ, g, Set.indicator_apply, Set.mem_compl_iff,
              Set.mem_ofPred_eq, not_lt, Set.mem_Ioc, Set.mem_Ioi] at hv ⊢
            by_cases hvu : v ≤ u
            · rw [min_eq_right hvu]; simp only [hv, hvu, and_true, ↓reduceIte]; ring
            · simp [hvu]
          rw [setIntegral_congr_fun measurableSet_Ioi hcongr_v,
            setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, integral_const_mul,
            integral_Ioc_eq_integral_Ioo, integral_Ioo_imhLtTargetCdf_div_sq ν hh hb hbu.le]
        · rw [Set.indicator_of_notMem (by simp [m, hbu])]
          refine setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦ ?_
          have hvu : ¬ (v ≤ u) := not_le.mpr (lt_of_le_of_lt (not_lt.mp hbu) hv)
          simp [L, hvu]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_u,
        setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, ← max_assoc, max_self]
    change (∫ u in Set.Ioi a, ∫ v in Set.Ioi b, Lᶜ.indicator Ψ (u, v)) = _
    rw [h_inner]
    have hi_n := (integrableOn_smithTierney_integrand ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn
      hh.hsupp n hm).const_mul (imhLambda ν πDens pDens b)
    have hsub_fn : (fun u : ℝ ↦ (n : ℝ) * (imhLambda ν πDens pDens u) ^ (n - 1) / u ^ 2 *
        (imhLambda ν πDens pDens u - imhLambda ν πDens pDens b)) =
        fun u : ℝ ↦ (n : ℝ) * (imhLambda ν πDens pDens u) ^ n / u ^ 2 -
          imhLambda ν πDens pDens b *
            ((n : ℝ) * (imhLambda ν πDens pDens u) ^ (n - 1) / u ^ 2) := by
      ext u
      have hpow : (imhLambda ν πDens pDens u) ^ (n - 1) * imhLambda ν πDens pDens u =
          (imhLambda ν πDens pDens u) ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
      linear_combination (n : ℝ) / u ^ 2 * hpow
    rw [hsub_fn, integral_sub hi_n1 hi_n, integral_const_mul, smithTierneyCoeff_apply]
  have h_tot : (∫ z, smithTierneyCoeff ν πDens pDens n (max a (imhWeight πDens pDens z)) *
      smithTierneyCoeff ν πDens pDens 1 (max (imhWeight πDens pDens z) b) ∂π) =
      ((∫ u in Set.Ioi m, (1 : ℝ) * (imhLambda ν πDens pDens u) ^ n / u ^ 2) -
        (imhLambda ν πDens pDens a) ^ n * smithTierneyCoeff ν πDens pDens 1 m) +
      ((∫ u in Set.Ioi m, (n : ℝ) * (imhLambda ν πDens pDens u) ^ n / u ^ 2) -
        imhLambda ν πDens pDens b * smithTierneyCoeff ν πDens pDens n m) := by
    rw [← h_z_side, ← hswap, h_p_side]; change ∫ p, Ψ p ∂(μa.prod μb) = _
    rw [← integral_add_compl hLm hΨ_int, hL_part, hLc_part]
  have hsum_top : (∫ u in Set.Ioi m, (1 : ℝ) * (imhLambda ν πDens pDens u) ^ n / u ^ 2) +
      (∫ u in Set.Ioi m, (n : ℝ) * (imhLambda ν πDens pDens u) ^ n / u ^ 2) =
      smithTierneyCoeff ν πDens pDens (n + 1) m := by
    rw [← integral_add hi_1 hi_n1, smithTierneyCoeff_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [Nat.add_sub_cancel]; push_cast; ring
  change smithTierneyCoeff ν πDens pDens (n + 1) m =
    (imhLambda ν πDens pDens a) ^ n * smithTierneyCoeff ν πDens pDens 1 m +
      imhLambda ν πDens pDens b * smithTierneyCoeff ν πDens pDens n m +
      ∫ z, smithTierneyCoeff ν πDens pDens n (max a (imhWeight πDens pDens z)) *
        smithTierneyCoeff ν πDens pDens 1 (max (imhWeight πDens pDens z) b) ∂π
  linarith

/-- Fubini / integration-by-parts recurrence for `smithTierneyCoeff` when $0 < a \le b$ and
$1 \le n$. -/
theorem smithTierneyCoeff_succ_of_le (ν : Measure E) {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_pos : ∀ y, 0 < πDens y) (hp_pos : ∀ y, 0 < pDens y)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    smithTierneyCoeff ν πDens pDens (n + 1) b =
      (imhLambda ν πDens pDens a) ^ n * smithTierneyCoeff ν πDens pDens 1 b +
        imhLambda ν πDens pDens b * smithTierneyCoeff ν πDens pDens n b +
        ∫ z, smithTierneyCoeff ν πDens pDens n (max a (imhWeight πDens pDens z)) *
          smithTierneyCoeff ν πDens pDens 1 (max (imhWeight πDens pDens z) b)
          ∂(imhTarget ν πDens) := by
  simpa [max_eq_right hab] using
    smithTierneyCoeff_succ_max ν hπ hp hπ_int hp_int hπ_pos hp_pos hn ha (ha.trans_le hab)
end FubiniRecurrence
end SmithTierneyCoeff

/-! ### 3. Smith–Tierney $n$-step transition kernel (`\label{thm: Smith Tierney}`, Eq. 3.20) -/

section SmithTierneyKernel

variable {E : Type*} [MeasurableSpace E]

private lemma antitoneOn_smithTierneyCoeff (ν : Measure E) {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) (n : ℕ) :
    AntitoneOn (smithTierneyCoeff ν πDens pDens n) (Set.Ioi 0) := by
  intro w₁ hw₁ _ _ hle
  rw [smithTierneyCoeff_apply, smithTierneyCoeff_apply]
  refine setIntegral_mono_set
    (integrableOn_smithTierney_integrand ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn
      h.hsupp n hw₁) ?_ (Eventually.of_forall (Set.Ioi_subset_Ioi hle))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
  have := imhLambda_nonneg ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn h.hsupp v; positivity

private lemma smithTierneyCoeff_max_le_div (ν : Measure E) {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) (n : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    smithTierneyCoeff ν πDens pDens n (max a b) ≤ (n : ℝ) / a :=
  (antitoneOn_smithTierneyCoeff ν h n ha (lt_of_lt_of_le ha (le_max_left a b))
    (le_max_left a b)).trans
    (smithTierneyCoeff_le_div ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn h.hsupp n ha)

private lemma measurable_smithTierneyCoeff_max (ν : Measure E) {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) (n : ℕ) (x : E) :
    Measurable (fun y : E ↦
      smithTierneyCoeff ν πDens pDens n
        (max (imhWeight πDens pDens x) (imhWeight πDens pDens y))) := by
  have hant : Antitone (fun t : Set.Ioi (0 : ℝ) ↦ smithTierneyCoeff ν πDens pDens n t.1) :=
    fun t₁ t₂ hle ↦ antitoneOn_smithTierneyCoeff ν h n t₁.2 t₂.2 hle
  have hmax_meas :
      Measurable (fun y : E ↦ max (imhWeight πDens pDens x) (imhWeight πDens pDens y)) :=
    measurable_const.max (h.hπ.div h.hp)
  exact hant.measurable.comp (hmax_meas.codRestrict fun y ↦
    Set.mem_Ioi.mpr (lt_of_lt_of_le (h.hw_pos x) (le_max_left _ _)))

private lemma integrableOn_smithTierneyCoeff_max (ν : Measure E) {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) (n : ℕ) (x : E) (s : Set E) :
    IntegrableOn (fun y : E ↦
      smithTierneyCoeff ν πDens pDens n (max (imhWeight πDens pDens x) (imhWeight πDens pDens y)))
      s (imhTarget ν πDens) := by
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one h.hπ_int
  refine (integrable_const ((n : ℝ) / imhWeight πDens pDens x)).integrableOn.mono'
    (measurable_smithTierneyCoeff_max ν h n x).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (smithTierneyCoeff_nonneg ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn h.hp_nn h.hsupp n _)]
  exact smithTierneyCoeff_max_le_div ν h n (h.hw_pos x) _

private lemma smithTierney_kernel_one (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) (x : E) :
    imhKernel ν πDens pDens x =
      (imhTarget ν πDens).withDensity (fun y ↦
        ENNReal.ofReal (smithTierneyCoeff ν πDens pDens 1
          (max (imhWeight πDens pDens x) (imhWeight πDens pDens y)))) +
        ENNReal.ofReal (imhRejProb ν πDens pDens x) • Measure.dirac x := by
  rw [imhKernel_apply_of_lintegral_eq_one ν h.hπ h.hp h.hp_int x]
  congr 1; ext s hs
  have hα_meas := (measurable_uncurry_mhAcceptProb (ENNReal.measurable_ofReal.comp h.hπ)
    (show Measurable (Function.uncurry fun (_ : E) (y : E) ↦ ENNReal.ofReal (pDens y)) from
      (ENNReal.measurable_ofReal.comp h.hp).comp measurable_snd)).of_uncurry_left (x := x)
  have hT_meas : Measurable (fun y : E ↦
      ENNReal.ofReal (smithTierneyCoeff ν πDens pDens 1
        (max (imhWeight πDens pDens x) (imhWeight πDens pDens y)))) :=
    ENNReal.measurable_ofReal.comp (measurable_smithTierneyCoeff_max ν h 1 x)
  rw [withDensity_apply _ hs, imhTarget_eq_withDensity h.hπ_int, withDensity_apply _ hs]
  change (∫⁻ y in s, mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y)) x y
      ∂ν.withDensity (ENNReal.ofReal ∘ pDens)) =
    ∫⁻ y in s, ENNReal.ofReal (smithTierneyCoeff ν πDens pDens 1
      (max (imhWeight πDens pDens x) (imhWeight πDens pDens y)))
      ∂ν.withDensity (ENNReal.ofReal ∘ πDens)
  rw [setLIntegral_withDensity_eq_setLIntegral_mul ν
    (ENNReal.measurable_ofReal.comp h.hp) hα_meas hs,
    setLIntegral_withDensity_eq_setLIntegral_mul ν (ENNReal.measurable_ofReal.comp h.hπ) hT_meas hs]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  have hm_pos : 0 < max (imhWeight πDens pDens x) (imhWeight πDens pDens y) :=
    lt_of_lt_of_le (h.hw_pos x) (le_max_left _ _)
  have hmul_ne : (ENNReal.ofReal ∘ πDens) x * ENNReal.ofReal (pDens y) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (h.hπ_pos x)).ne' (ENNReal.ofReal_pos.mpr (h.hp_pos y)).ne'
  rw [Pi.mul_apply, Pi.mul_apply, mhAcceptProb_of_mul_ne_zero hmul_ne]
  simp only [Function.comp_apply]
  rw [← ENNReal.ofReal_mul (h.hπ_nn y), ← ENNReal.ofReal_mul (h.hπ_nn x),
    ← ENNReal.ofReal_div_of_pos (mul_pos (h.hπ_pos x) (h.hp_pos y)),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    ← ENNReal.ofReal_mul (h.hp_nn y), smithTierneyCoeff_one ν πDens pDens hm_pos,
    ← ENNReal.ofReal_mul (h.hπ_nn y)]
  congr 1
  rcases le_total (imhWeight πDens pDens x) (imhWeight πDens pDens y) with hxy | hyx
  · have hratio : 1 ≤ (πDens y * pDens x) / (πDens x * pDens y) := by
      rw [one_le_div (mul_pos (h.hπ_pos x) (h.hp_pos y))]
      linarith [(div_le_div_iff₀ (h.hp_pos x) (h.hp_pos y)).mp hxy]
    rw [min_eq_left hratio, max_eq_right hxy, imhWeight_apply]
    field_simp [(h.hπ_pos y).ne', (h.hp_pos y).ne']
  · have hratio : (πDens y * pDens x) / (πDens x * pDens y) ≤ 1 := by
      rw [div_le_one (mul_pos (h.hπ_pos x) (h.hp_pos y))]
      linarith [(div_le_div_iff₀ (h.hp_pos y) (h.hp_pos x)).mp hyx]
    rw [min_eq_right hratio, max_eq_left hyx, imhWeight_apply]
    field_simp [(h.hπ_pos x).ne', (h.hp_pos x).ne', (h.hp_pos y).ne']

/-- Smith–Tierney exact $n$-step transition kernel formula (`\label{thm: Smith Tierney}`,
Eq. 3.20): for $n \ge 1$,
$P^n(x, \mathrm{d}y) = T_n(\max\{w(x), w(y)\})\,\pi(\mathrm{d}y) + R(x)^n \delta_x(\mathrm{d}y)$. -/
theorem smithTierney_kernel_pow (ν : Measure E) [SigmaFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_pos : ∀ y, 0 < πDens y) (hp_pos : ∀ y, 0 < pDens y)
    {n : ℕ} (hn : 1 ≤ n) (x : E) :
    (imhKernel ν πDens pDens ^ n) x =
      (imhTarget ν πDens).withDensity (fun y ↦
        ENNReal.ofReal (smithTierneyCoeff ν πDens pDens n
          (max (imhWeight πDens pDens x) (imhWeight πDens pDens y)))) +
        ENNReal.ofReal ((imhRejProb ν πDens pDens x) ^ n) • Measure.dirac x := by
  classical
  have hh : PosIMHHyp ν πDens pDens := ⟨hπ, hp, hπ_int, hp_int, hπ_pos, hp_pos⟩
  let P : Kernel E E := imhKernel ν πDens pDens
  let π : Measure E := imhTarget ν πDens
  have : IsMarkovKernel P := isMarkovKernel_imhKernel ν hπ hp hp_int
  have hprobπ : IsProbabilityMeasure π := isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simpa using smithTierney_kernel_one ν hh x
    · have hpow_succ : (P ^ (n + 1)) x = P ∘ₘ ((P ^ n) x) := by
        rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, Kernel.comp_apply]
      have hT_meas (k : ℕ) (z : E) : Measurable (fun y : E ↦
          ENNReal.ofReal (smithTierneyCoeff ν πDens pDens k
            (max (imhWeight πDens pDens z) (imhWeight πDens pDens y)))) :=
        ENNReal.measurable_ofReal.comp (measurable_smithTierneyCoeff_max ν hh k z)
      ext A hA
      rw [hpow_succ, ih hn_pos, Measure.comp_add, Measure.comp_smul,
        Measure.dirac_bind P.measurable x, add_apply, smul_apply, add_apply, smul_apply,
        smul_eq_mul, withDensity_apply _ hA, Measure.bind_apply hA P.measurable.aemeasurable,
        lintegral_withDensity_eq_lintegral_mul π (hT_meas n x) (P.measurable_coe hA)]
      simp only [Pi.mul_apply]
      have hP_eval (z : E) : P z A =
          (∫⁻ y in A, ENNReal.ofReal (smithTierneyCoeff ν πDens pDens 1
            (max (imhWeight πDens pDens z) (imhWeight πDens pDens y))) ∂π) +
          ENNReal.ofReal (imhRejProb ν πDens pDens z) * Measure.dirac z A := by
        rw [smithTierney_kernel_one ν hh z, add_apply, smul_apply, smul_eq_mul,
          withDensity_apply _ hA]
      simp_rw [hP_eval]
      have hant1 : Antitone (fun t : Set.Ioi (0 : ℝ) ↦ smithTierneyCoeff ν πDens pDens 1 t.1) :=
        fun t₁ t₂ hle ↦ antitoneOn_smithTierneyCoeff ν hh 1 t₁.2 t₂.2 hle
      have hmax_prod : Measurable (fun q : E × E ↦
          max (imhWeight πDens pDens q.1) (imhWeight πDens pDens q.2)) :=
        ((hπ.div hp).comp measurable_fst).max ((hπ.div hp).comp measurable_snd)
      have hmeas_prod : Measurable (fun q : E × E ↦ ENNReal.ofReal
          (smithTierneyCoeff ν πDens pDens n
            (max (imhWeight πDens pDens x) (imhWeight πDens pDens q.1)) *
            smithTierneyCoeff ν πDens pDens 1
            (max (imhWeight πDens pDens q.1) (imhWeight πDens pDens q.2)))) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_smithTierneyCoeff_max ν hh n x).comp measurable_fst |>.mul
            (hant1.measurable.comp
              (hmax_prod.codRestrict fun q : E × E ↦
                Set.mem_Ioi.mpr (lt_of_lt_of_le (hh.hw_pos q.1) (le_max_left _ _)))))
      have h_term1 :
          (∫⁻ z, ENNReal.ofReal (smithTierneyCoeff ν πDens pDens n
              (max (imhWeight πDens pDens x) (imhWeight πDens pDens z))) *
            ((∫⁻ y in A, ENNReal.ofReal (smithTierneyCoeff ν πDens pDens 1
              (max (imhWeight πDens pDens z) (imhWeight πDens pDens y))) ∂π) +
            ENNReal.ofReal (imhRejProb ν πDens pDens z) * Measure.dirac z A) ∂π) =
          (∫⁻ y in A, ENNReal.ofReal (∫ z, smithTierneyCoeff ν πDens pDens n
              (max (imhWeight πDens pDens x) (imhWeight πDens pDens z)) *
            smithTierneyCoeff ν πDens pDens 1
              (max (imhWeight πDens pDens z) (imhWeight πDens pDens y)) ∂π) ∂π) +
          (∫⁻ y in A, ENNReal.ofReal (imhLambda ν πDens pDens (imhWeight πDens pDens y) *
            smithTierneyCoeff ν πDens pDens n
              (max (imhWeight πDens pDens x) (imhWeight πDens pDens y))) ∂π) := by
        have h_distrib : ∀ z : E, ENNReal.ofReal (smithTierneyCoeff ν πDens pDens n
              (max (imhWeight πDens pDens x) (imhWeight πDens pDens z))) *
            ((∫⁻ y in A, ENNReal.ofReal (smithTierneyCoeff ν πDens pDens 1
              (max (imhWeight πDens pDens z) (imhWeight πDens pDens y))) ∂π) +
            ENNReal.ofReal (imhRejProb ν πDens pDens z) * Measure.dirac z A) =
            (∫⁻ y in A, ENNReal.ofReal (smithTierneyCoeff ν πDens pDens n
              (max (imhWeight πDens pDens x) (imhWeight πDens pDens z)) *
              smithTierneyCoeff ν πDens pDens 1
              (max (imhWeight πDens pDens z) (imhWeight πDens pDens y))) ∂π) +
            A.indicator (fun z ↦ ENNReal.ofReal (imhLambda ν πDens pDens (imhWeight πDens pDens z) *
              smithTierneyCoeff ν πDens pDens n
                (max (imhWeight πDens pDens x) (imhWeight πDens pDens z)))) z := by
          intro z
          rw [mul_add, ← lintegral_const_mul _ (hT_meas 1 z)]
          congr 1
          · refine setLIntegral_congr_fun hA fun y _ ↦ ?_
            rw [← ENNReal.ofReal_mul
              (smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp n _)]
          · rw [Measure.dirac_apply' z hA, Set.indicator_apply, Set.indicator_apply]
            split_ifs with hz
            · rw [Pi.one_apply, mul_one,
                ← imhLambda_imhWeight_eq_imhRejProb ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn
                  hh.hsupp z, ← ENNReal.ofReal_mul
                  (smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp n _),
                mul_comm]
            · rw [mul_zero, mul_zero]
        simp_rw [h_distrib]
        rw [lintegral_add_left hmeas_prod.lintegral_prod_right', lintegral_indicator hA,
          lintegral_lintegral_swap hmeas_prod.aemeasurable]
        congr 1
        refine setLIntegral_congr_fun hA fun y _ ↦ ?_
        have hm_y : Measurable (fun z : E ↦
            smithTierneyCoeff ν πDens pDens 1
              (max (imhWeight πDens pDens z) (imhWeight πDens pDens y))) := by
          simpa only [max_comm] using measurable_smithTierneyCoeff_max ν hh 1 y
        have hint_z : Integrable (fun z ↦
            smithTierneyCoeff ν πDens pDens n
              (max (imhWeight πDens pDens x) (imhWeight πDens pDens z)) *
              smithTierneyCoeff ν πDens pDens 1
              (max (imhWeight πDens pDens z) (imhWeight πDens pDens y))) π := by
          refine (integrable_const (((n : ℝ) / imhWeight πDens pDens x) *
              (1 / imhWeight πDens pDens y))).mono'
            ((measurable_smithTierneyCoeff_max ν hh n x).mul hm_y).aestronglyMeasurable
            (Eventually.of_forall fun z ↦ ?_)
          have hnn1 := smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp n
            (max (imhWeight πDens pDens x) (imhWeight πDens pDens z))
          have hnn2 := smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp 1
            (max (imhWeight πDens pDens z) (imhWeight πDens pDens y))
          have hle1 := smithTierneyCoeff_max_le_div ν hh n (hh.hw_pos x) (imhWeight πDens pDens z)
          have hle2 : smithTierneyCoeff ν πDens pDens 1
              (max (imhWeight πDens pDens z) (imhWeight πDens pDens y)) ≤
              1 / imhWeight πDens pDens y := by
            rw [max_comm]; simpa using smithTierneyCoeff_max_le_div ν hh 1 (hh.hw_pos y)
              (imhWeight πDens pDens z)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hnn2)]
          exact mul_le_mul hle1 hle2 hnn2 (div_nonneg (Nat.cast_nonneg n) (hh.hw_pos x).le)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_z (Eventually.of_forall fun z ↦
          mul_nonneg
            (smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp n _)
            (smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp 1 _))]
      have h_term2 : ENNReal.ofReal (imhRejProb ν πDens pDens x ^ n) *
            ((∫⁻ y in A, ENNReal.ofReal (smithTierneyCoeff ν πDens pDens 1
              (max (imhWeight πDens pDens x) (imhWeight πDens pDens y))) ∂π) +
            ENNReal.ofReal (imhRejProb ν πDens pDens x) * Measure.dirac x A) =
          (∫⁻ y in A, ENNReal.ofReal ((imhLambda ν πDens pDens (imhWeight πDens pDens x)) ^ n *
            smithTierneyCoeff ν πDens pDens 1
              (max (imhWeight πDens pDens x) (imhWeight πDens pDens y))) ∂π) +
          ENNReal.ofReal (imhRejProb ν πDens pDens x ^ (n + 1)) * Measure.dirac x A := by
        rw [mul_add, ← lintegral_const_mul _ (hT_meas 1 x), ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg (imhRejProb_nonneg ν πDens pDens x) n), ← pow_succ]
        congr 1
        refine setLIntegral_congr_fun hA fun y _ ↦ ?_
        rw [← imhLambda_imhWeight_eq_imhRejProb ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp x,
          ← ENNReal.ofReal_mul (pow_nonneg
            (imhLambda_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp _) n)]
      rw [h_term1, h_term2, show ∀ a b c d : ℝ≥0∞, (a + b) + (c + d) = (c + b + a) + d from
        fun _ _ _ _ ↦ by ac_rfl]
      congr 1
      have hm1 : Measurable (fun y : E ↦ ENNReal.ofReal
          ((imhLambda ν πDens pDens (imhWeight πDens pDens x)) ^ n *
            smithTierneyCoeff ν πDens pDens 1
              (max (imhWeight πDens pDens x) (imhWeight πDens pDens y)))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul
          (measurable_smithTierneyCoeff_max ν hh 1 x))
      have hm2 : Measurable (fun y : E ↦ ENNReal.ofReal
          (imhLambda ν πDens pDens (imhWeight πDens pDens y) *
            smithTierneyCoeff ν πDens pDens n
              (max (imhWeight πDens pDens x) (imhWeight πDens pDens y)))) :=
        ENNReal.measurable_ofReal.comp (((measurable_imhLambda ν hπ hp hπ_int hp_int hh.hπ_nn
          hh.hp_nn hh.hsupp).comp (hπ.div hp)).mul (measurable_smithTierneyCoeff_max ν hh n x))
      have hrhs_rew : (∫⁻ y in A, ENNReal.ofReal (smithTierneyCoeff ν πDens pDens (n + 1)
            (max (imhWeight πDens pDens x) (imhWeight πDens pDens y))) ∂π) =
          ∫⁻ y in A, (ENNReal.ofReal ((imhLambda ν πDens pDens (imhWeight πDens pDens x)) ^ n *
              smithTierneyCoeff ν πDens pDens 1
                (max (imhWeight πDens pDens x) (imhWeight πDens pDens y))) +
            (ENNReal.ofReal (imhLambda ν πDens pDens (imhWeight πDens pDens y) *
              smithTierneyCoeff ν πDens pDens n
                (max (imhWeight πDens pDens x) (imhWeight πDens pDens y))) +
            ENNReal.ofReal (∫ z, smithTierneyCoeff ν πDens pDens n
                (max (imhWeight πDens pDens x) (imhWeight πDens pDens z)) *
              smithTierneyCoeff ν πDens pDens 1
                (max (imhWeight πDens pDens z) (imhWeight πDens pDens y)) ∂π))) ∂π := by
        refine setLIntegral_congr_fun hA fun y _ ↦ ?_
        have hlam_x_nn := imhLambda_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp
          (imhWeight πDens pDens x)
        have hlam_y_nn := imhLambda_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp
          (imhWeight πDens pDens y)
        have hT1_nn := smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp 1
          (max (imhWeight πDens pDens x) (imhWeight πDens pDens y))
        have hTn_nn := smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp n
          (max (imhWeight πDens pDens x) (imhWeight πDens pDens y))
        rw [smithTierneyCoeff_succ_max ν hπ hp hπ_int hp_int hπ_pos hp_pos hn_pos
            (hh.hw_pos x) (hh.hw_pos y),
          ENNReal.ofReal_add (add_nonneg (mul_nonneg (pow_nonneg hlam_x_nn n) hT1_nn)
            (mul_nonneg hlam_y_nn hTn_nn))
            (integral_nonneg fun z ↦ mul_nonneg
              (smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp n _)
              (smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp 1 _)),
          ENNReal.ofReal_add (mul_nonneg (pow_nonneg hlam_x_nn n) hT1_nn)
            (mul_nonneg hlam_y_nn hTn_nn), add_assoc]
      rw [hrhs_rew, lintegral_add_left hm1, lintegral_add_left hm2, ← add_assoc]
end SmithTierneyKernel
end Papers.arxiv_2008_02455
