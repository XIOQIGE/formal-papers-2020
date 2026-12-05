module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideto Nakashima, Piotr Graczyk, "Analysis
   on Lambert-Tsallis functions", arXiv:2011.06199 (v1), https://arxiv.org/abs/2011.06199. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06199.PolarDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary Trigonometric and Rational Variation Tables

Derivatives, boundary limits, critical values, sign determinations, and strict monotonicity tables
for $H_\alpha(x) = \sin(\alpha x) - \alpha \sin x$, $F_\kappa(x) = \tan x \cot(\kappa x)$, and
$J_\kappa(x) = \frac{2x - 2\kappa - 1}{4\kappa x - 2\kappa - 1}$ in Hideto Nakashima and Piotr
Graczyk, *Analysis on Lambert-Tsallis functions* (`arXiv:2011.06199v1`), formalized under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06199.hasDerivAt_funcH`, `Papers.arxiv_2011_06199.deriv_funcH_eq`,
  `Papers.arxiv_2011_06199.lemma_table_H_caseA`..`caseD`, `Papers.arxiv_2011_06199.funcHZero`,
  `Papers.arxiv_2011_06199.funcH_pos_of_le_half`, `Papers.arxiv_2011_06199.funcH_neg_of_two_le`,
  `Papers.arxiv_2011_06199.lemma_funcH_between_half_and_one`,
  `Papers.arxiv_2011_06199.lemma_funcH_between_one_and_two`: variation and sign of $H_\alpha$.
* `Papers.arxiv_2011_06199.funcFCritPt`, `Papers.arxiv_2011_06199.hasDerivAt_funcF`,
  `Papers.arxiv_2011_06199.tendsto_funcF_nhdsGT_zero`, `Papers.arxiv_2011_06199.funcF_one`,
  `Papers.arxiv_2011_06199.tendsto_funcF_of_lt_one`,
  `Papers.arxiv_2011_06199.tendsto_funcF_of_one_lt_of_lt_two`,
  `Papers.arxiv_2011_06199.tendsto_funcF_nhdsLT_pi_div_of_two_le`,
  `Papers.arxiv_2011_06199.funcF_funcFCritPt_pos_and_lt_one`,
  `Papers.arxiv_2011_06199.one_lt_funcF_funcFCritPt`,
  `Papers.arxiv_2011_06199.lemma_table_F_caseA`..`caseD`: critical values and tables of
  $F_\kappa$.
* `Papers.arxiv_2011_06199.funcJ_zero`, `Papers.arxiv_2011_06199.funcJ_one`,
  `Papers.arxiv_2011_06199.funcJ_half`, `Papers.arxiv_2011_06199.tendsto_funcJ_atTop`,
  `Papers.arxiv_2011_06199.tendsto_funcJ_atBot`, `Papers.arxiv_2011_06199.hasDerivAt_funcJ`,
  `Papers.arxiv_2011_06199.lemma_funcJ_strictAntiOn`,
  `Papers.arxiv_2011_06199.lemma_funcJ_strictMonoOn`,
  `Papers.arxiv_2011_06199.inv_add_funcJ_eq`: special values, limits, raywise strict
  monotonicity of $J_\kappa$, and bridge to $G(\kappa)$.

## Source correspondence

* Section 1.3 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 450–642, 845–852): Lemmas 1.4–1.7
  and equation (13). Section 6 Appendix (lines 2615–2659): Lemma 6.1.

## Formalization notes

* Lemma 6.1 (line 2625 of `arXiv:2011.06199v1`): row (A) prints `0 | + | 0 | +` for $H'_\alpha$,
  whereas line 2626 ($\searrow$) and the proof of Lemma 1.4(1) (line 481) require $H'_\alpha < 0$
  on $(2\pi/(\alpha+1), 2\pi)$ (`lemma_table_H_caseA_deriv_counterexample`, `lemma_table_H_caseA`).
* Lemma 1.7 (lines 640–641 of `arXiv:2011.06199v1`): $J_\kappa$ jumps across its pole
  $x = \frac{1}{2} + \frac{1}{4\kappa}$ and is strictly monotone on each open ray rather than
  globally on its domain (`lemma_func_J_global_monotone_counterexample`,
  `lemma_funcJ_strictAntiOn`, `lemma_funcJ_strictMonoOn`).
-/

@[expose] public section

namespace Papers.arxiv_2011_06199

open Filter Set
open scoped Topology

private lemma mul_sinc (t : ℝ) : t * Real.sinc t = Real.sin t := by
  rcases eq_or_ne t 0 with rfl | ht; · simp
  rw [Real.sinc_of_ne_zero ht, mul_div_cancel₀ _ ht]

private lemma sin_neg_of_mem_Ioo_pi_two_pi {u : ℝ} (hu : u ∈ Ioo Real.pi (2 * Real.pi)) :
    Real.sin u < 0 := by
  simpa [Real.sin_sub_two_pi] using
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hu.2] : u - 2 * Real.pi < 0) (by linarith [hu.1])

private lemma continuous_funcH (α : ℝ) : Continuous (funcH α) := by
  rw [show funcH α = fun x ↦ Real.sin (α * x) - α * Real.sin x from funext (funcH_def α)]; fun_prop

/-! ### Variation and Sign of $H_\alpha(x) = \sin(\alpha x) - \alpha \sin x$ -/

/-- The auxiliary function $H_\alpha(x)$ vanishes at $x = 0$. -/
@[simp] theorem funcH_zero_right (α : ℝ) : funcH α 0 = 0 := by simp [funcH_def]

/-- For $\alpha = 1$, $H_1(x) = 0$ identically. -/
@[simp] theorem funcH_one (x : ℝ) : funcH 1 x = 0 := by simp [funcH_def]

/-- Pointwise derivative $H'_\alpha(x) = \alpha \cos(\alpha x) - \alpha \cos x$. -/
theorem hasDerivAt_funcH (α x : ℝ) :
    HasDerivAt (funcH α) (α * Real.cos (α * x) - α * Real.cos x) x := by
  rw [show funcH α = fun t ↦ Real.sin (α * t) - α * Real.sin t from funext (funcH_def α)]
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
  exact (((Real.hasDerivAt_sin (α * x)).comp x hlin).sub
    ((Real.hasDerivAt_sin x).const_mul α)).congr_deriv (by ring)

/-- Explicit formula for `deriv (funcH α) x`. -/
theorem deriv_funcH (α x : ℝ) : deriv (funcH α) x = α * Real.cos (α * x) - α * Real.cos x :=
  (hasDerivAt_funcH α x).deriv

/-- Product-to-sum form
$H'_\alpha(x) = -2\alpha\sin(\frac{\alpha+1}{2}x)\sin(\frac{\alpha-1}{2}x)$. -/
theorem deriv_funcH_eq (α x : ℝ) :
    deriv (funcH α) x = -2 * α * Real.sin ((α + 1) / 2 * x) * Real.sin ((α - 1) / 2 * x) := by
  rw [deriv_funcH, show Real.cos (α * x) = Real.cos ((α + 1) / 2 * x + (α - 1) / 2 * x) from
    congrArg Real.cos (by ring), show Real.cos x = Real.cos ((α + 1) / 2 * x - (α - 1) / 2 * x) from
    congrArg Real.cos (by ring), Real.cos_add, Real.cos_sub]; ring

private lemma deriv_funcH_crit {α : ℝ} (hα : α + 1 ≠ 0) :
    deriv (funcH α) (2 * Real.pi / (α + 1)) = 0 := by
  rw [deriv_funcH_eq, show (α + 1) / 2 * (2 * Real.pi / (α + 1)) = Real.pi by field_simp [hα],
    Real.sin_pi]; ring

private lemma funcH_var_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ x ∈ Ioo 0 (2 * Real.pi / (α + 1)), 0 < deriv (funcH α) x) ∧
      (∀ x ∈ Ioo (2 * Real.pi / (α + 1)) (2 * Real.pi), deriv (funcH α) x < 0) ∧
      StrictMonoOn (funcH α) (Icc 0 (2 * Real.pi / (α + 1))) ∧
      StrictAntiOn (funcH α) (Icc (2 * Real.pi / (α + 1)) (2 * Real.pi)) := by
  have hd1 : ∀ x ∈ Ioo 0 (2 * Real.pi / (α + 1)), 0 < deriv (funcH α) x := fun x hx ↦ by
    have h2pi : x < 2 * Real.pi :=
      hx.2.trans ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))
    have hs1 := Real.sin_pos_of_mem_Ioo (x := (α + 1) / 2 * x) ⟨mul_pos (by linarith) hx.1,
      by have := (lt_div_iff₀ (by linarith : 0 < α + 1)).mp hx.2; nlinarith⟩
    have hs2 := Real.sin_neg_of_neg_of_neg_pi_lt (x := (α - 1) / 2 * x)
      (mul_neg_of_neg_of_pos (by linarith) hx.1) (by nlinarith [hx.1, h2pi, Real.pi_pos])
    rw [deriv_funcH_eq]; nlinarith [mul_neg_of_pos_of_neg hs1 hs2]
  have hd2 : ∀ x ∈ Ioo (2 * Real.pi / (α + 1)) (2 * Real.pi), deriv (funcH α) x < 0 := fun x hx ↦ by
    have hx0 : 0 < x := (div_pos (by positivity) (by linarith)).trans hx.1
    have hs1 := sin_neg_of_mem_Ioo_pi_two_pi (u := (α + 1) / 2 * x)
      ⟨by have := (div_lt_iff₀ (by linarith : 0 < α + 1)).mp hx.1; nlinarith,
       by nlinarith [hx.2, Real.pi_pos]⟩
    have hs2 := Real.sin_neg_of_neg_of_neg_pi_lt (x := (α - 1) / 2 * x)
      (mul_neg_of_neg_of_pos (by linarith) hx0) (by nlinarith [hx0, hx.2, Real.pi_pos])
    rw [deriv_funcH_eq]; nlinarith [mul_pos_of_neg_of_neg hs1 hs2]
  exact ⟨hd1, hd2, strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_funcH α).continuousOn
    (by rw [interior_Icc]; exact hd1), strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_funcH α).continuousOn (by rw [interior_Icc]; exact hd2)⟩

private lemma funcH_var_of_one_lt {α : ℝ} (hα : 1 < α) :
    (∀ x ∈ Ioo 0 (2 * Real.pi / (α + 1)), deriv (funcH α) x < 0) ∧
      (∀ x ∈ Ioo (2 * Real.pi / (α + 1)) (2 * Real.pi / α), 0 < deriv (funcH α) x) ∧
      StrictAntiOn (funcH α) (Icc 0 (2 * Real.pi / (α + 1))) ∧
      StrictMonoOn (funcH α) (Icc (2 * Real.pi / (α + 1)) (2 * Real.pi / α)) := by
  have hd1 : ∀ x ∈ Ioo 0 (2 * Real.pi / (α + 1)), deriv (funcH α) x < 0 := fun x hx ↦ by
    have hu : (α + 1) / 2 * x < Real.pi := by
      have := (lt_div_iff₀ (by linarith : 0 < α + 1)).mp hx.2; nlinarith
    have hs1 := Real.sin_pos_of_mem_Ioo ⟨mul_pos (by linarith) hx.1, hu⟩
    have hs2 := Real.sin_pos_of_mem_Ioo (x := (α - 1) / 2 * x)
      ⟨mul_pos (by linarith) hx.1, by nlinarith [hx.1, hu]⟩
    rw [deriv_funcH_eq]; nlinarith [mul_pos hs1 hs2]
  have hd2 : ∀ x ∈ Ioo (2 * Real.pi / (α + 1)) (2 * Real.pi / α), 0 < deriv (funcH α) x :=
    fun x hx ↦ by
      have hx0 : 0 < x := (div_pos (by positivity) (by linarith)).trans hx.1
      have hαx : α * x < 2 * Real.pi := mul_comm x α ▸ (lt_div_iff₀ (by linarith)).mp hx.2
      have hs1 := sin_neg_of_mem_Ioo_pi_two_pi (u := (α + 1) / 2 * x)
        ⟨by have := (div_lt_iff₀ (by linarith : 0 < α + 1)).mp hx.1; nlinarith,
         by nlinarith [hx0, hαx, Real.pi_pos]⟩
      have hs2 := Real.sin_pos_of_mem_Ioo (x := (α - 1) / 2 * x)
        ⟨mul_pos (by linarith) hx0, by nlinarith [hx0, hαx, Real.pi_pos]⟩
      rw [deriv_funcH_eq]; nlinarith [mul_neg_of_neg_of_pos hs1 hs2]
  exact ⟨hd1, hd2, strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_funcH α).continuousOn
    (by rw [interior_Icc]; exact hd1), strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_funcH α).continuousOn (by rw [interior_Icc]; exact hd2)⟩

/-- Variation of $H_\alpha$ on $[0, 2\pi]$ for $0 < \alpha \le 1/2$, with $H'_\alpha < 0$ on
$(2\pi/(\alpha+1), 2\pi)$ and $H_\alpha(2\pi) \ge 0$. -/
theorem lemma_table_H_caseA {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    (∀ x ∈ Ioo 0 (2 * Real.pi / (α + 1)), 0 < deriv (funcH α) x) ∧
      deriv (funcH α) (2 * Real.pi / (α + 1)) = 0 ∧
      (∀ x ∈ Ioo (2 * Real.pi / (α + 1)) (2 * Real.pi), deriv (funcH α) x < 0) ∧
      StrictMonoOn (funcH α) (Icc 0 (2 * Real.pi / (α + 1))) ∧
      StrictAntiOn (funcH α) (Icc (2 * Real.pi / (α + 1)) (2 * Real.pi)) ∧
      0 ≤ funcH α (2 * Real.pi) := by
  obtain ⟨hd1, hd2, hm, ha⟩ := funcH_var_of_lt_one hα0 (by linarith)
  refine ⟨hd1, deriv_funcH_crit (by linarith), hd2, hm, ha, ?_⟩
  rw [funcH_def, Real.sin_two_pi, mul_zero, sub_zero]
  exact Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith [Real.pi_pos]⟩

/-- Counterexample at $\alpha = 1/2$, $x = 3\pi/2 \in (2\pi/(\alpha+1), 2\pi)$ showing
$H'_\alpha(x) < 0$. -/
theorem lemma_table_H_caseA_deriv_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧
      3 * Real.pi / 2 ∈ Ioo (2 * Real.pi / ((1 / 2 : ℝ) + 1)) (2 * Real.pi) ∧
      deriv (funcH (1 / 2)) (3 * Real.pi / 2) < 0 := by
  have hmem : 3 * Real.pi / 2 ∈ Ioo (2 * Real.pi / ((1 / 2 : ℝ) + 1)) (2 * Real.pi) := by
    rw [show 2 * Real.pi / ((1 / 2 : ℝ) + 1) = 4 * Real.pi / 3 by ring]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨by norm_num, le_rfl, hmem, (lemma_table_H_caseA (by norm_num) le_rfl).2.2.1 _ hmem⟩

/-- Variation of $H_\alpha$ on $[0, 2\pi]$ for $1/2 < \alpha < 1$, with $H_\alpha(2\pi) < 0$. -/
theorem lemma_table_H_caseB {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) :
    (∀ x ∈ Ioo 0 (2 * Real.pi / (α + 1)), 0 < deriv (funcH α) x) ∧
      deriv (funcH α) (2 * Real.pi / (α + 1)) = 0 ∧
      (∀ x ∈ Ioo (2 * Real.pi / (α + 1)) (2 * Real.pi), deriv (funcH α) x < 0) ∧
      StrictMonoOn (funcH α) (Icc 0 (2 * Real.pi / (α + 1))) ∧
      StrictAntiOn (funcH α) (Icc (2 * Real.pi / (α + 1)) (2 * Real.pi)) ∧
      funcH α (2 * Real.pi) < 0 := by
  obtain ⟨hd1, hd2, hm, ha⟩ := funcH_var_of_lt_one (by linarith) hα2
  refine ⟨hd1, deriv_funcH_crit (by linarith), hd2, hm, ha, ?_⟩
  rw [funcH_def, Real.sin_two_pi, mul_zero, sub_zero]
  exact sin_neg_of_mem_Ioo_pi_two_pi ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- Variation of $H_\alpha$ on $[0, 2\pi/\alpha]$ for $1 < \alpha < 2$, with
$H_\alpha(2\pi/\alpha) > 0$. -/
theorem lemma_table_H_caseC {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    (∀ x ∈ Ioo 0 (2 * Real.pi / (α + 1)), deriv (funcH α) x < 0) ∧
      deriv (funcH α) (2 * Real.pi / (α + 1)) = 0 ∧
      (∀ x ∈ Ioo (2 * Real.pi / (α + 1)) (2 * Real.pi / α), 0 < deriv (funcH α) x) ∧
      StrictAntiOn (funcH α) (Icc 0 (2 * Real.pi / (α + 1))) ∧
      StrictMonoOn (funcH α) (Icc (2 * Real.pi / (α + 1)) (2 * Real.pi / α)) ∧
      0 < funcH α (2 * Real.pi / α) := by
  obtain ⟨hd1, hd2, ha, hm⟩ := funcH_var_of_one_lt hα1
  refine ⟨hd1, deriv_funcH_crit (by linarith), hd2, ha, hm, ?_⟩
  rw [funcH_def, mul_div_cancel₀ _ (by linarith), Real.sin_two_pi, zero_sub, neg_pos]
  exact mul_neg_of_pos_of_neg (by linarith) (sin_neg_of_mem_Ioo_pi_two_pi
    ⟨(lt_div_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]),
     (div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos])⟩)

/-- Variation of $H_\alpha$ on $[0, 2\pi/\alpha]$ for $\alpha \ge 2$, with
$H_\alpha(2\pi/\alpha) \le 0$. -/
theorem lemma_table_H_caseD {α : ℝ} (hα : 2 ≤ α) :
    (∀ x ∈ Ioo 0 (2 * Real.pi / (α + 1)), deriv (funcH α) x < 0) ∧
      deriv (funcH α) (2 * Real.pi / (α + 1)) = 0 ∧
      (∀ x ∈ Ioo (2 * Real.pi / (α + 1)) (2 * Real.pi / α), 0 < deriv (funcH α) x) ∧
      StrictAntiOn (funcH α) (Icc 0 (2 * Real.pi / (α + 1))) ∧
      StrictMonoOn (funcH α) (Icc (2 * Real.pi / (α + 1)) (2 * Real.pi / α)) ∧
      funcH α (2 * Real.pi / α) ≤ 0 := by
  obtain ⟨hd1, hd2, ha, hm⟩ := funcH_var_of_one_lt (by linarith)
  refine ⟨hd1, deriv_funcH_crit (by linarith), hd2, ha, hm, ?_⟩
  rw [funcH_def, mul_div_cancel₀ _ (by linarith), Real.sin_two_pi, zero_sub, neg_nonpos]
  exact mul_nonneg (by linarith) (Real.sin_nonneg_of_mem_Icc
    ⟨by positivity, (div_le_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos])⟩)

/-- For $0 < \alpha \le 1/2$, $H_\alpha(x) > 0$ for all $x \in (0, \min(2\pi/\alpha, 2\pi))$. -/
theorem funcH_pos_of_le_half {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) :
    ∀ x ∈ Ioo 0 (min (2 * Real.pi / α) (2 * Real.pi)), 0 < funcH α x := by
  obtain ⟨_, _, _, hm, ha, h2pi⟩ := lemma_table_H_caseA hα0 hα
  intro x hx; have hx2 : x < 2 * Real.pi := hx.2.trans_le (min_le_right _ _)
  rcases le_or_gt x (2 * Real.pi / (α + 1)) with hxc | hcx
  · exact funcH_zero_right α ▸ hm ⟨le_rfl, by positivity⟩ ⟨hx.1.le, hxc⟩ hx.1
  · exact h2pi.trans_lt (ha ⟨hcx.le, hx2.le⟩
      ⟨(div_le_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]), le_rfl⟩ hx2)

/-- For $\alpha \ge 2$, $H_\alpha(x) < 0$ for all $x \in (0, \min(2\pi/\alpha, 2\pi))$. -/
theorem funcH_neg_of_two_le {α : ℝ} (hα : 2 ≤ α) :
    ∀ x ∈ Ioo 0 (min (2 * Real.pi / α) (2 * Real.pi)), funcH α x < 0 := by
  obtain ⟨_, _, _, ha, hm, hend⟩ := lemma_table_H_caseD hα
  intro x hx; have hx2 : x < 2 * Real.pi / α := hx.2.trans_le (min_le_left _ _)
  rcases le_or_gt x (2 * Real.pi / (α + 1)) with hxc | hcx
  · exact (ha ⟨le_rfl, by positivity⟩ ⟨hx.1.le, hxc⟩ hx.1).trans_eq (funcH_zero_right α)
  · exact (hm ⟨hcx.le, hx2.le⟩ ⟨div_le_div_of_nonneg_left (by positivity) (by linarith)
      (by linarith), le_rfl⟩ hx2).trans_le hend

/-- Unique interior zero $y_*$ of $H_\alpha$ on $(0, \min(2\pi/\alpha, 2\pi))$. -/
noncomputable def funcHZero (α : ℝ) : ℝ :=
  sInf {y : ℝ | y ∈ Ioo 0 (min (2 * Real.pi / α) (2 * Real.pi)) ∧ funcH α y = 0}

/-- Unfolding identity for `funcHZero`. -/
theorem funcHZero_def (α : ℝ) :
    funcHZero α = sInf {y : ℝ | y ∈ Ioo 0 (min (2 * Real.pi / α) (2 * Real.pi)) ∧ funcH α y = 0} :=
  rfl

private lemma funcHZero_eq_of_unique {α y : ℝ}
    (hy : y ∈ Ioo 0 (min (2 * Real.pi / α) (2 * Real.pi))) (h0 : funcH α y = 0)
    (hu : ∀ z ∈ Ioo 0 (min (2 * Real.pi / α) (2 * Real.pi)), funcH α z = 0 → z = y) :
    funcHZero α = y := by
  rw [funcHZero_def, show {z | z ∈ Ioo 0 (min (2 * Real.pi / α) (2 * Real.pi)) ∧ funcH α z = 0} =
    {y} from Set.ext fun z ↦ ⟨fun ⟨hz, hfz⟩ ↦ hu z hz hfz, fun hz ↦ hz ▸ ⟨hy, h0⟩⟩, csInf_singleton]

/-- Unique zero $y_* \in (\pi, 2\pi)$ and sign of $H_\alpha$ for $1/2 < \alpha < 1$. -/
theorem lemma_funcH_between_half_and_one {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) :
    (∃! y, y ∈ Ioo 0 (2 * Real.pi) ∧ funcH α y = 0) ∧ funcHZero α ∈ Ioo Real.pi (2 * Real.pi) ∧
      funcH α (funcHZero α) = 0 ∧ (∀ x ∈ Ioo 0 (funcHZero α), 0 < funcH α x) ∧
      (∀ x ∈ Ioo (funcHZero α) (2 * Real.pi), funcH α x < 0) := by
  have hmin : min (2 * Real.pi / α) (2 * Real.pi) = 2 * Real.pi :=
    min_eq_right ((le_div_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))
  obtain ⟨_, _, _, hm, ha, h2pi⟩ := lemma_table_H_caseB hα1 hα2
  set c := 2 * Real.pi / (α + 1)
  have hc_gt : Real.pi < c := (lt_div_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos])
  have hc0 : 0 < c := Real.pi_pos.trans hc_gt
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo'
    ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]) : c < 2 * Real.pi).le
    (continuous_funcH α).continuousOn
    ⟨h2pi, funcH_zero_right α ▸ hm ⟨le_rfl, hc0.le⟩ ⟨hc0.le, le_rfl⟩ hc0⟩
  have hpos_c : ∀ x ∈ Ioo 0 c, 0 < funcH α x := fun x hx ↦
    funcH_zero_right α ▸ hm ⟨le_rfl, hc0.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  have hu : ∀ z ∈ Ioo 0 (2 * Real.pi), funcH α z = 0 → z = y := fun z hz hfz ↦
    ha.injOn ⟨le_of_not_gt fun hlt ↦ (hpos_c z ⟨hz.1, hlt⟩).ne' hfz, hz.2.le⟩
      ⟨hy.1.le, hy.2.le⟩ (hfz.trans hy0.symm)
  rw [funcHZero_eq_of_unique (by rw [hmin]; exact ⟨hc0.trans hy.1, hy.2⟩) hy0 (by rwa [hmin])]
  refine ⟨⟨y, ⟨⟨hc0.trans hy.1, hy.2⟩, hy0⟩, fun z ⟨hz, hfz⟩ ↦ hu z hz hfz⟩,
    ⟨hc_gt.trans hy.1, hy.2⟩, hy0, fun x hx ↦ ?_,
    fun x hx ↦ (ha ⟨hy.1.le, hy.2.le⟩ ⟨(hy.1.trans hx.1).le, hx.2.le⟩ hx.1).trans_eq hy0⟩
  rcases lt_or_ge x c with hlt | hge
  · exact hpos_c x ⟨hx.1, hlt⟩
  · exact hy0 ▸ ha ⟨hge, (hx.2.trans hy.2).le⟩ ⟨hy.1.le, hy.2.le⟩ hx.2

/-- Unique zero $y_* \in (\pi, 2\pi/\alpha)$ and sign of $H_\alpha$ for $1 < \alpha < 2$. -/
theorem lemma_funcH_between_one_and_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    (∃! y, y ∈ Ioo 0 (2 * Real.pi / α) ∧ funcH α y = 0) ∧
      funcHZero α ∈ Ioo Real.pi (2 * Real.pi / α) ∧ funcH α (funcHZero α) = 0 ∧
      (∀ x ∈ Ioo 0 (funcHZero α), funcH α x < 0) ∧
      (∀ x ∈ Ioo (funcHZero α) (2 * Real.pi / α), 0 < funcH α x) := by
  have hmin : min (2 * Real.pi / α) (2 * Real.pi) = 2 * Real.pi / α :=
    min_eq_left ((div_le_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))
  obtain ⟨_, _, _, ha, hm, hend⟩ := lemma_table_H_caseC hα1 hα2
  set c := 2 * Real.pi / (α + 1)
  have hc0 : 0 < c := div_pos (by positivity) (by linarith)
  have hfpi : funcH α Real.pi < 0 := by
    rw [funcH_def, Real.sin_pi, mul_zero, sub_zero]
    exact sin_neg_of_mem_Ioo_pi_two_pi ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo
    ((lt_div_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]) : Real.pi < 2 * Real.pi / α).le
    (continuous_funcH α).continuousOn ⟨hfpi, hend⟩
  have hcy : c < y :=
    ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]) : c < Real.pi).trans hy.1
  have hneg_c : ∀ x ∈ Ioo 0 c, funcH α x < 0 := fun x hx ↦
    (ha ⟨le_rfl, hc0.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1).trans_eq (funcH_zero_right α)
  have hu : ∀ z ∈ Ioo 0 (2 * Real.pi / α), funcH α z = 0 → z = y := fun z hz hfz ↦
    hm.injOn ⟨le_of_not_gt fun hlt ↦ (hneg_c z ⟨hz.1, hlt⟩).ne hfz, hz.2.le⟩
      ⟨hcy.le, hy.2.le⟩ (hfz.trans hy0.symm)
  rw [funcHZero_eq_of_unique (by rw [hmin]; exact ⟨hc0.trans hcy, hy.2⟩) hy0 (by rwa [hmin])]
  refine ⟨⟨y, ⟨⟨hc0.trans hcy, hy.2⟩, hy0⟩, fun z ⟨hz, hfz⟩ ↦ hu z hz hfz⟩, hy, hy0,
    fun x hx ↦ ?_, fun x hx ↦ hy0 ▸ hm ⟨hcy.le, hy.2.le⟩ ⟨(hcy.trans hx.1).le, hx.2.le⟩ hx.1⟩
  rcases lt_or_ge x c with hlt | hge
  · exact hneg_c x ⟨hx.1, hlt⟩
  · exact (hm ⟨hge, (hx.2.trans hy.2).le⟩ ⟨hcy.le, hy.2.le⟩ hx.2).trans_eq hy0

/-- Defining specification of `funcHZero α` on $\alpha \in (1/2, 1) \cup (1, 2)$. -/
theorem funcHZero_spec {α : ℝ} (hα : (1 / 2 < α ∧ α < 1) ∨ (1 < α ∧ α < 2)) :
    funcHZero α ∈ Ioo Real.pi (min (2 * Real.pi / α) (2 * Real.pi)) ∧ funcH α (funcHZero α) = 0 ∧
      ∀ y ∈ Ioo 0 (min (2 * Real.pi / α) (2 * Real.pi)), funcH α y = 0 → y = funcHZero α := by
  rcases hα with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [min_eq_right ((le_div_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))]
    obtain ⟨⟨_, _, hu⟩, hm, h0, _, _⟩ := lemma_funcH_between_half_and_one h1 h2
    exact ⟨hm, h0, fun y hy hfy ↦
      (hu y ⟨hy, hfy⟩).trans (hu _ ⟨⟨Real.pi_pos.trans hm.1, hm.2⟩, h0⟩).symm⟩
  · rw [min_eq_left ((div_le_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))]
    obtain ⟨⟨_, _, hu⟩, hm, h0, _, _⟩ := lemma_funcH_between_one_and_two h1 h2
    exact ⟨hm, h0, fun y hy hfy ↦
      (hu y ⟨hy, hfy⟩).trans (hu _ ⟨⟨Real.pi_pos.trans hm.1, hm.2⟩, h0⟩).symm⟩

/-! ### Critical Point, Limits, Critical Values, and Variation of $F_\kappa(x)$ -/

/-- Unique critical point $x_* = y_* / 2 \in (\pi/2, \min(\pi/\kappa, \pi))$ of $F_\kappa$. -/
noncomputable def funcFCritPt (k : ℝ) : ℝ := funcHZero k / 2

/-- Unfolding identity for `funcFCritPt`. -/
theorem funcFCritPt_def (k : ℝ) : funcFCritPt k = funcHZero k / 2 := rfl

private lemma funcF_eq_div (k x : ℝ) :
    funcF k x = (Real.sin x * Real.cos (k * x)) / (Real.cos x * Real.sin (k * x)) := by
  rw [funcF_def, Real.tan_eq_sin_div_cos, div_mul_div_comm]

/-- At $\kappa = 1$, $F_1(x) = 1$ away from the poles $\cos x = 0$ and $\sin x = 0$. -/
theorem funcF_one {x : ℝ} (hcos : Real.cos x ≠ 0) (hsin : Real.sin x ≠ 0) : funcF 1 x = 1 := by
  rw [funcF_eq_div, one_mul]; field_simp [hcos, hsin]

/-- Value $F_\kappa(\pi) = 0$ for all $\kappa \in \mathbb{R}$. -/
@[simp] theorem funcF_pi (k : ℝ) : funcF k Real.pi = 0 := by simp [funcF_def, Real.tan_pi]

/-- Derivative $F'_\kappa(x) = \frac{H_\kappa(2x)}{2 (\cos x \sin(\kappa x))^2}$ away from poles. -/
theorem hasDerivAt_funcF {k x : ℝ} (hcos : Real.cos x ≠ 0) (hsin : Real.sin (k * x) ≠ 0) :
    HasDerivAt (funcF k) (funcH k (2 * x) / (2 * (Real.cos x * Real.sin (k * x)) ^ 2)) x := by
  rw [show funcF k = fun t ↦ Real.tan t * (Real.cos (k * t) / Real.sin (k * t)) from
    funext (funcF_def k)]
  have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k x := by simpa using (hasDerivAt_id x).const_mul k
  have hdc : HasDerivAt (fun t : ℝ ↦ Real.cos (k * t)) (-Real.sin (k * x) * k) x :=
    (Real.hasDerivAt_cos (k * x)).comp x hlin
  have hds : HasDerivAt (fun t : ℝ ↦ Real.sin (k * t)) (Real.cos (k * x) * k) x :=
    (Real.hasDerivAt_sin (k * x)).comp x hlin
  refine ((Real.hasDerivAt_tan hcos).mul (hdc.div hds hsin)).congr_deriv ?_
  rw [Pi.div_apply, Real.tan_eq_sin_div_cos, funcH_def, show k * (2 * x) = 2 * (k * x) by ring,
    Real.sin_two_mul, Real.sin_two_mul]; field_simp [hcos, hsin]
  linear_combination -k * Real.sin x * Real.cos x * Real.cos_sq_add_sin_sq (k * x)

/-- Explicit value of `deriv (funcF k) x` away from poles. -/
theorem deriv_funcF {k x : ℝ} (hcos : Real.cos x ≠ 0) (hsin : Real.sin (k * x) ≠ 0) :
    deriv (funcF k) x = funcH k (2 * x) / (2 * (Real.cos x * Real.sin (k * x)) ^ 2) :=
  (hasDerivAt_funcF hcos hsin).deriv

/-- Location and critical-point properties of `funcFCritPt k`. -/
theorem funcFCritPt_spec {k : ℝ} (hk : (1 / 2 < k ∧ k < 1) ∨ (1 < k ∧ k < 2)) :
    funcFCritPt k ∈ Ioo (Real.pi / 2) (min (Real.pi / k) Real.pi) ∧
      funcH k (2 * funcFCritPt k) = 0 ∧ Real.cos (funcFCritPt k) < 0 ∧
      0 < Real.sin (k * funcFCritPt k) ∧ deriv (funcF k) (funcFCritPt k) = 0 := by
  obtain ⟨hmem, hzero, _⟩ := funcHZero_spec hk
  have hk0 : 0 < k := by rcases hk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have h2x : 2 * funcFCritPt k = funcHZero k := by rw [funcFCritPt_def]; ring
  have hmin : min (2 * Real.pi / k) (2 * Real.pi) = 2 * min (Real.pi / k) Real.pi := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
  have hx : funcFCritPt k ∈ Ioo (Real.pi / 2) (min (Real.pi / k) Real.pi) :=
    ⟨by rw [funcFCritPt_def]; linarith [hmem.1], by rw [funcFCritPt_def]; linarith [hmem.2, hmin]⟩
  have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt hx.1
    (by linarith [hx.2.trans_le (min_le_right _ _), Real.pi_pos])
  have hsin := Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 (by linarith [Real.pi_pos, hx.1]),
    mul_comm (funcFCritPt k) k ▸ (lt_div_iff₀ hk0).mp (hx.2.trans_le (min_le_left _ _))⟩
  exact ⟨hx, h2x ▸ hzero, hcos, hsin, by rw [deriv_funcF hcos.ne hsin.ne', h2x, hzero, zero_div]⟩

/-- Right-hand limit $\lim_{x \to 0^+} F_\kappa(x) = 1/\kappa$ for $\kappa > 0$. -/
theorem tendsto_funcF_nhdsGT_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (funcF k) (𝓝[>] 0) (𝓝 (1 / k)) := by
  let G : ℝ → ℝ := fun x ↦ (Real.sinc x * Real.cos (k * x)) / (Real.cos x * (k * Real.sinc (k * x)))
  have hG : ContinuousAt G 0 :=
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.sinc x * Real.cos (k * x)).continuousAt).div
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos x * (k * Real.sinc (k * x))).continuousAt)
      (by simp [hk.ne'])
  refine ((by simp [G] : G 0 = 1 / k) ▸ hG.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min Real.pi_div_two_pos (div_pos Real.pi_pos hk))] with x hx
  have hkx_pi := mul_comm x k ▸ (lt_div_iff₀ hk).mp (hx.2.trans_le (min_le_right _ _))
  have hcos := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hx.1], hx.2.trans_le (min_le_left _ _)⟩).ne'
  have hsinc := (Real.sinc_pos (abs_lt.mpr
    ⟨by linarith [Real.pi_pos, mul_pos hk hx.1], hkx_pi⟩)).ne'
  rw [funcF_eq_div, ← mul_sinc x, ← mul_sinc (k * x)]
  dsimp only [G]; field_simp [hx.1.ne', hk.ne', hcos, hsinc]

private lemma tendsto_tan_nhdsGT_pi_div_two : Tendsto Real.tan (𝓝[>] (Real.pi / 2)) atBot := by
  have hmap : Tendsto (fun x : ℝ ↦ Real.pi - x) (𝓝[>] (Real.pi / 2)) (𝓝[<] (Real.pi / 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.pi - x).tendsto
          (Real.pi / 2)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x (hx : Real.pi / 2 < x) ↦ by
        change Real.pi - x < Real.pi / 2; linarith)
  exact (tendsto_neg_atTop_atBot.comp (Real.tendsto_tan_pi_div_two.comp hmap)).congr
    fun x ↦ by simp [Real.tan_pi_sub]

private lemma cot_pi_div_two_tendsto {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2) (l : Filter ℝ)
    (hl : l ≤ 𝓝 (Real.pi / 2)) :
    Tendsto (fun x ↦ Real.cos (k * x) / Real.sin (k * x)) l
      (𝓝 (Real.cos (k * (Real.pi / 2)) / Real.sin (k * (Real.pi / 2)))) :=
  (((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (k * x)).continuousAt).div
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (k * x)).continuousAt)
    (Real.sin_pos_of_mem_Ioo ⟨by positivity, by nlinarith [Real.pi_pos]⟩).ne').tendsto.mono_left hl

/-- Pole and endpoint limits of $F_\kappa$ on $(0, \pi]$ for $0 < \kappa < 1$. -/
theorem tendsto_funcF_of_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Tendsto (funcF k) (𝓝[<] (Real.pi / 2)) atTop ∧ Tendsto (funcF k) (𝓝[>] (Real.pi / 2)) atBot ∧
      funcF k Real.pi = 0 ∧ Tendsto (funcF k) (𝓝[<] Real.pi) (𝓝 0) := by
  have hc : 0 < Real.cos (k * (Real.pi / 2)) / Real.sin (k * (Real.pi / 2)) :=
    div_pos (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
      (Real.sin_pos_of_mem_Ioo ⟨by positivity, by nlinarith [Real.pi_pos]⟩)
  have hcont : ContinuousAt (funcF k) Real.pi := by
    rw [show funcF k = _ from funext (funcF_eq_div k)]
    exact ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin x * Real.cos (k * x)).continuousAt).div
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos x * Real.sin (k * x)).continuousAt)
      (mul_ne_zero (by simp)
        (Real.sin_pos_of_mem_Ioo ⟨by positivity, by nlinarith [Real.pi_pos]⟩).ne')
  exact ⟨(Real.tendsto_tan_pi_div_two.atTop_mul_pos hc (cot_pi_div_two_tendsto hk0 (by linarith) _
      nhdsWithin_le_nhds)).congr fun x ↦ (funcF_def k x).symm,
    (tendsto_tan_nhdsGT_pi_div_two.atBot_mul_pos hc (cot_pi_div_two_tendsto hk0 (by linarith) _
      nhdsWithin_le_nhds)).congr fun x ↦ (funcF_def k x).symm,
    funcF_pi k, by simpa [funcF_pi] using hcont.tendsto.mono_left nhdsWithin_le_nhds⟩

private lemma tendsto_pi_div_num_den {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun x ↦ Real.sin x * Real.cos (k * x)) (𝓝[<] (Real.pi / k))
      (𝓝 (-Real.sin (Real.pi / k))) ∧
    Tendsto (fun x ↦ Real.cos x * Real.sin (k * x)) (𝓝[<] (Real.pi / k)) (𝓝 0) :=
  ⟨by simpa [mul_div_cancel₀ _ hk] using ((by fun_prop : Continuous fun x : ℝ ↦
      Real.sin x * Real.cos (k * x)).tendsto (Real.pi / k)).mono_left nhdsWithin_le_nhds,
   by simpa [mul_div_cancel₀ _ hk] using ((by fun_prop : Continuous fun x : ℝ ↦
      Real.cos x * Real.sin (k * x)).tendsto (Real.pi / k)).mono_left nhdsWithin_le_nhds⟩

/-- Pole limits of $F_\kappa$ at $\pi/2$ and $(\pi/\kappa)^-$ for $1 < \kappa < 2$. -/
theorem tendsto_funcF_of_one_lt_of_lt_two {k : ℝ} (hk1 : 1 < k) (hk2 : k < 2) :
    Tendsto (funcF k) (𝓝[<] (Real.pi / 2)) atBot ∧ Tendsto (funcF k) (𝓝[>] (Real.pi / 2)) atTop ∧
      Tendsto (funcF k) (𝓝[<] (Real.pi / k)) atTop := by
  have hk0 : 0 < k := by linarith
  have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  obtain ⟨hnum, hden0⟩ := tendsto_pi_div_num_den hk0.ne'
  have hc : Real.cos (k * (Real.pi / 2)) / Real.sin (k * (Real.pi / 2)) < 0 :=
    div_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])) (Real.sin_pos_of_mem_Ioo ⟨by positivity,
      by nlinarith [Real.pi_pos]⟩)
  have hden := Filter.Tendsto.inv_tendsto_nhdsLT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0
      (by filter_upwards [Ioo_mem_nhdsLT (div_lt_div_of_pos_left Real.pi_pos hk0 hk2)] with x hx
          exact mul_neg_of_neg_of_pos
            (Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2, hpi, Real.pi_pos]))
            (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 (by linarith [hx.1, Real.pi_pos]),
              mul_comm x k ▸ (lt_div_iff₀ hk0).mp hx.2⟩)))
  exact ⟨(Real.tendsto_tan_pi_div_two.atTop_mul_neg hc
      (cot_pi_div_two_tendsto hk0 hk2 _ nhdsWithin_le_nhds)).congr fun x ↦ (funcF_def k x).symm,
    (tendsto_tan_nhdsGT_pi_div_two.atBot_mul_neg hc
      (cot_pi_div_two_tendsto hk0 hk2 _ nhdsWithin_le_nhds)).congr fun x ↦ (funcF_def k x).symm,
    (hden.atBot_mul_neg (neg_neg_of_pos (Real.sin_pos_of_mem_Ioo ⟨div_pos Real.pi_pos hk0, hpi⟩))
      hnum).congr fun x ↦ by rw [Pi.inv_apply, funcF_eq_div, div_eq_inv_mul]⟩

/-- For $\kappa \ge 2$, $\lim_{x \to (\pi/\kappa)^-} F_\kappa(x) = -\infty$. -/
theorem tendsto_funcF_nhdsLT_pi_div_of_two_le {k : ℝ} (hk : 2 ≤ k) :
    Tendsto (funcF k) (𝓝[<] (Real.pi / k)) atBot := by
  have hk0 : 0 < k := by linarith
  have hpi2 : Real.pi / k ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk
  obtain ⟨hnum, hden0⟩ := tendsto_pi_div_num_den hk0.ne'
  have hden := Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0
      (by filter_upwards [Ioo_mem_nhdsLT (div_pos Real.pi_pos hk0)] with x hx
          exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1],
              hx.2.trans_le hpi2⟩)
            (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hx.1,
              mul_comm x k ▸ (lt_div_iff₀ hk0).mp hx.2⟩)))
  exact (hden.atTop_mul_neg (neg_neg_of_pos (Real.sin_pos_of_mem_Ioo
      ⟨div_pos Real.pi_pos hk0, by linarith [hpi2, Real.pi_pos]⟩)) hnum).congr fun x ↦ by
    rw [Pi.inv_apply, funcF_eq_div, div_eq_inv_mul]

private lemma funcF_sub_one {k x : ℝ} (hc : Real.cos x ≠ 0) (hs : Real.sin (k * x) ≠ 0) :
    funcF k x - 1 = Real.sin ((1 - k) * x) / (Real.cos x * Real.sin (k * x)) := by
  rw [funcF_eq_div, show (1 - k) * x = x - k * x by ring, Real.sin_sub]; field_simp [hc, hs]

/-- Critical-value bounds $0 < F_\kappa(x_*) < 1$ when $1/2 < \kappa < 1$. -/
theorem funcF_funcFCritPt_pos_and_lt_one {k : ℝ} (hk1 : 1 / 2 < k) (hk2 : k < 1) :
    0 < funcF k (funcFCritPt k) ∧ funcF k (funcFCritPt k) < 1 := by
  obtain ⟨hx_mem, hH0, hcos, hsin_k, _⟩ := funcFCritPt_spec (Or.inl ⟨hk1, hk2⟩)
  have hx_pi : funcFCritPt k < Real.pi := hx_mem.2.trans_le (min_le_right _ _)
  have hsin_x := Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx_mem.1], hx_pi⟩
  have h2kx_neg : Real.sin (k * (2 * funcFCritPt k)) < 0 := by
    have := sin_neg_of_mem_Ioo_pi_two_pi (u := 2 * funcFCritPt k)
      ⟨by linarith [hx_mem.1], by linarith [hx_pi]⟩
    rw [funcH_def] at hH0; nlinarith
  have hkx_gt : Real.pi / 2 < k * funcFCritPt k := by
    by_contra hle; push Not at hle
    linarith [Real.sin_nonneg_of_mem_Icc (x := k * (2 * funcFCritPt k))
      ⟨by nlinarith [hx_mem.1, Real.pi_pos], by linarith⟩]
  have hcos_k := Real.cos_neg_of_pi_div_two_lt_of_lt hkx_gt (by nlinarith [hx_pi, Real.pi_pos])
  have hs_pos := Real.sin_pos_of_mem_Ioo (x := (1 - k) * funcFCritPt k)
    ⟨mul_pos (by linarith) (by linarith [Real.pi_pos, hx_mem.1]), by nlinarith [hx_pi, Real.pi_pos]⟩
  exact ⟨funcF_eq_div k _ ▸ div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hsin_x hcos_k)
      (mul_neg_of_neg_of_pos hcos hsin_k),
    by linarith [funcF_sub_one hcos.ne hsin_k.ne' ▸
      div_neg_of_pos_of_neg hs_pos (mul_neg_of_neg_of_pos hcos hsin_k)]⟩

/-- Critical-value bound $F_\kappa(x_*) > 1$ when $1 < \kappa < 2$. -/
theorem one_lt_funcF_funcFCritPt {k : ℝ} (hk1 : 1 < k) (hk2 : k < 2) :
    1 < funcF k (funcFCritPt k) := by
  obtain ⟨hx_mem, _, hcos, hsin_k, _⟩ := funcFCritPt_spec (Or.inr ⟨hk1, hk2⟩)
  have hx_pi : funcFCritPt k < Real.pi := hx_mem.2.trans_le (min_le_right _ _)
  have hs_neg := Real.sin_neg_of_neg_of_neg_pi_lt (x := (1 - k) * funcFCritPt k)
    (mul_neg_of_neg_of_pos (by linarith) (by linarith [Real.pi_pos, hx_mem.1]))
    (by nlinarith [hx_pi, Real.pi_pos])
  linarith [funcF_sub_one hcos.ne hsin_k.ne' ▸
    div_pos_of_neg_of_neg hs_neg (mul_neg_of_neg_of_pos hcos hsin_k)]

private lemma no_pole_lt_one {k x : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hx : x ∈ Ioc 0 Real.pi)
    (hne : x ≠ Real.pi / 2) : Real.cos x ≠ 0 ∧ Real.sin (k * x) ≠ 0 := by
  refine ⟨?_, (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hx.1, by nlinarith [hx.1, hx.2]⟩).ne'⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hlt⟩).ne'
  · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hx.2, Real.pi_pos])).ne

private lemma no_pole_one_lt {k x : ℝ} (hk1 : 1 < k) (hx : x ∈ Ioo 0 (Real.pi / k))
    (hne : x ≠ Real.pi / 2) : Real.cos x ≠ 0 ∧ Real.sin (k * x) ≠ 0 := by
  have hk0 : 0 < k := by linarith
  have hkx : k * x < Real.pi := mul_comm x k ▸ (lt_div_iff₀ hk0).mp hx.2
  refine ⟨?_, (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hx.1, hkx⟩).ne'⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hlt⟩).ne'
  · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by nlinarith [hx.1, hkx, Real.pi_pos])).ne

private lemma funcF_mono_aux {k a b : ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hi : interior D = Ioo a b)
    (hp : ∀ x ∈ D, Real.cos x ≠ 0 ∧ Real.sin (k * x) ≠ 0)
    (hH : ∀ x ∈ Ioo a b, 0 < funcH k (2 * x)) :
    (∀ x ∈ Ioo a b, 0 < deriv (funcF k) x) ∧ StrictMonoOn (funcF k) D := by
  have hd : ∀ x ∈ Ioo a b, 0 < deriv (funcF k) x := fun x hx ↦ by
    obtain ⟨hc, hs⟩ := hp x (interior_subset (hi.symm ▸ hx)); rw [deriv_funcF hc hs]
    exact div_pos (hH x hx) (mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hc hs)))
  exact ⟨hd, strictMonoOn_of_deriv_pos hD (fun x hx ↦
    (hasDerivAt_funcF (hp x hx).1 (hp x hx).2).continuousAt.continuousWithinAt) (hi.symm ▸ hd)⟩

private lemma funcF_anti_aux {k a b : ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hi : interior D = Ioo a b)
    (hp : ∀ x ∈ D, Real.cos x ≠ 0 ∧ Real.sin (k * x) ≠ 0)
    (hH : ∀ x ∈ Ioo a b, funcH k (2 * x) < 0) :
    (∀ x ∈ Ioo a b, deriv (funcF k) x < 0) ∧ StrictAntiOn (funcF k) D := by
  have hd : ∀ x ∈ Ioo a b, deriv (funcF k) x < 0 := fun x hx ↦ by
    obtain ⟨hc, hs⟩ := hp x (interior_subset (hi.symm ▸ hx)); rw [deriv_funcF hc hs]
    exact div_neg_of_neg_of_pos (hH x hx)
      (mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hc hs)))
  exact ⟨hd, strictAntiOn_of_deriv_neg hD (fun x hx ↦
    (hasDerivAt_funcF (hp x hx).1 (hp x hx).2).continuousAt.continuousWithinAt) (hi.symm ▸ hd)⟩

/-- Variation of $F_\kappa$ on $(0, \pi)$ for $0 < \kappa \le 1/2$. -/
theorem lemma_table_F_caseA {k : ℝ} (hk0 : 0 < k) (hk : k ≤ 1 / 2) :
    (∀ x ∈ Ioo 0 (Real.pi / 2), 0 < deriv (funcF k) x) ∧
      (∀ x ∈ Ioo (Real.pi / 2) Real.pi, 0 < deriv (funcF k) x) ∧
      StrictMonoOn (funcF k) (Ioo 0 (Real.pi / 2)) ∧
      StrictMonoOn (funcF k) (Ioc (Real.pi / 2) Real.pi) := by
  have hmin2 : min (2 * Real.pi / k) (2 * Real.pi) = 2 * Real.pi :=
    min_eq_right ((le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos]))
  obtain ⟨hd1, hm1⟩ := funcF_mono_aux (convex_Ioo 0 (Real.pi / 2)) interior_Ioo
    (fun x hx ↦ no_pole_lt_one hk0 (by linarith) ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩ hx.2.ne)
    (fun x hx ↦ funcH_pos_of_le_half hk0 hk (2 * x)
      (hmin2.symm ▸ ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩))
  obtain ⟨hd2, hm2⟩ := funcF_mono_aux (convex_Ioc (Real.pi / 2) Real.pi) interior_Ioc
    (fun x hx ↦ no_pole_lt_one hk0 (by linarith) ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩ hx.1.ne')
    (fun x hx ↦ funcH_pos_of_le_half hk0 hk (2 * x)
      (hmin2.symm ▸ ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩))
  exact ⟨hd1, hd2, hm1, hm2⟩

/-- Variation of $F_\kappa$ on $(0, \pi)$ for $1/2 < \kappa < 1$. -/
theorem lemma_table_F_caseB {k : ℝ} (hk1 : 1 / 2 < k) (hk2 : k < 1) :
    (∀ x ∈ Ioo 0 (Real.pi / 2), 0 < deriv (funcF k) x) ∧
      (∀ x ∈ Ioo (Real.pi / 2) (funcFCritPt k), 0 < deriv (funcF k) x) ∧
      deriv (funcF k) (funcFCritPt k) = 0 ∧
      (∀ x ∈ Ioo (funcFCritPt k) Real.pi, deriv (funcF k) x < 0) ∧
      StrictMonoOn (funcF k) (Ioo 0 (Real.pi / 2)) ∧
      StrictMonoOn (funcF k) (Ioc (Real.pi / 2) (funcFCritPt k)) ∧
      StrictAntiOn (funcF k) (Icc (funcFCritPt k) Real.pi) := by
  have hk0 : 0 < k := by linarith
  obtain ⟨_, _, _, hH_pos, hH_neg⟩ := lemma_funcH_between_half_and_one hk1 hk2
  obtain ⟨hx_mem, _, _, _, hd_crit⟩ := funcFCritPt_spec (Or.inl ⟨hk1, hk2⟩)
  have hx_pi : funcFCritPt k < Real.pi := hx_mem.2.trans_le (min_le_right _ _)
  obtain ⟨hd1, hm1⟩ := funcF_mono_aux (convex_Ioo 0 (Real.pi / 2)) interior_Ioo
    (fun x hx ↦ no_pole_lt_one hk0 hk2 ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩ hx.2.ne)
    (fun x hx ↦ hH_pos (2 * x) ⟨by linarith [hx.1],
      by rw [funcFCritPt_def] at hx_mem; linarith [hx.2, hx_mem.1]⟩)
  obtain ⟨hd2, hm2⟩ := funcF_mono_aux (convex_Ioc (Real.pi / 2) (funcFCritPt k)) interior_Ioc
    (fun x hx ↦ no_pole_lt_one hk0 hk2
      ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans hx_pi.le⟩ hx.1.ne')
    (fun x hx ↦ hH_pos (2 * x) ⟨by linarith [hx.1, Real.pi_pos],
      by rw [funcFCritPt_def] at hx; linarith [hx.2]⟩)
  obtain ⟨hd3, ha3⟩ := funcF_anti_aux (convex_Icc (funcFCritPt k) Real.pi) interior_Icc
    (fun x hx ↦ no_pole_lt_one hk0 hk2
      ⟨by linarith [hx.1, hx_mem.1, Real.pi_pos], hx.2⟩ (hx_mem.1.trans_le hx.1).ne')
    (fun x hx ↦ hH_neg (2 * x) ⟨by rw [funcFCritPt_def] at hx; linarith [hx.1], by linarith [hx.2]⟩)
  exact ⟨hd1, hd2, hd_crit, hd3, hm1, hm2, ha3⟩

/-- Variation of $F_\kappa$ on $(0, \pi/\kappa)$ for $1 < \kappa < 2$. -/
theorem lemma_table_F_caseC {k : ℝ} (hk1 : 1 < k) (hk2 : k < 2) :
    (∀ x ∈ Ioo 0 (Real.pi / 2), deriv (funcF k) x < 0) ∧
      (∀ x ∈ Ioo (Real.pi / 2) (funcFCritPt k), deriv (funcF k) x < 0) ∧
      deriv (funcF k) (funcFCritPt k) = 0 ∧
      (∀ x ∈ Ioo (funcFCritPt k) (Real.pi / k), 0 < deriv (funcF k) x) ∧
      StrictAntiOn (funcF k) (Ioo 0 (Real.pi / 2)) ∧
      StrictAntiOn (funcF k) (Ioc (Real.pi / 2) (funcFCritPt k)) ∧
      StrictMonoOn (funcF k) (Ico (funcFCritPt k) (Real.pi / k)) := by
  have hpi2 : Real.pi / 2 < Real.pi / k := div_lt_div_of_pos_left Real.pi_pos (by linarith) hk2
  obtain ⟨_, _, _, hH_neg, hH_pos⟩ := lemma_funcH_between_one_and_two hk1 hk2
  obtain ⟨hx_mem, _, _, _, hd_crit⟩ := funcFCritPt_spec (Or.inr ⟨hk1, hk2⟩)
  have hx_div : funcFCritPt k < Real.pi / k := hx_mem.2.trans_le (min_le_left _ _)
  obtain ⟨hd1, ha1⟩ := funcF_anti_aux (convex_Ioo 0 (Real.pi / 2)) interior_Ioo
    (fun x hx ↦ no_pole_one_lt hk1 ⟨hx.1, hx.2.trans hpi2⟩ hx.2.ne)
    (fun x hx ↦ hH_neg (2 * x) ⟨by linarith [hx.1],
      by rw [funcFCritPt_def] at hx_mem; linarith [hx.2, hx_mem.1]⟩)
  obtain ⟨hd2, ha2⟩ := funcF_anti_aux (convex_Ioc (Real.pi / 2) (funcFCritPt k)) interior_Ioc
    (fun x hx ↦ no_pole_one_lt hk1
      ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans_lt hx_div⟩ hx.1.ne')
    (fun x hx ↦ hH_neg (2 * x) ⟨by linarith [hx.1, Real.pi_pos],
      by rw [funcFCritPt_def] at hx; linarith [hx.2]⟩)
  obtain ⟨hd3, hm3⟩ := funcF_mono_aux (convex_Ico (funcFCritPt k) (Real.pi / k)) interior_Ico
    (fun x hx ↦ no_pole_one_lt hk1
      ⟨by linarith [hx.1, hx_mem.1, Real.pi_pos], hx.2⟩ (hx_mem.1.trans_le hx.1).ne')
    (fun x hx ↦ hH_pos (2 * x) ⟨by rw [funcFCritPt_def] at hx; linarith [hx.1],
      by rw [show 2 * Real.pi / k = 2 * (Real.pi / k) by ring]; linarith [hx.2]⟩)
  exact ⟨hd1, hd2, hd_crit, hd3, ha1, ha2, hm3⟩

/-- Variation of $F_\kappa$ on $(0, \pi/\kappa)$ for $\kappa \ge 2$. -/
theorem lemma_table_F_caseD {k : ℝ} (hk : 2 ≤ k) :
    (∀ x ∈ Ioo 0 (Real.pi / k), deriv (funcF k) x < 0) ∧
      StrictAntiOn (funcF k) (Ioo 0 (Real.pi / k)) := by
  have hk0 : 0 < k := by linarith
  have hpi2 : Real.pi / k ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk
  have hmin2 : min (2 * Real.pi / k) (2 * Real.pi) = 2 * (Real.pi / k) := by
    rw [show 2 * (Real.pi / k) = 2 * Real.pi / k by ring]
    exact min_eq_left ((div_le_iff₀ hk0).mpr (by nlinarith [Real.pi_pos]))
  exact funcF_anti_aux (convex_Ioo 0 (Real.pi / k)) interior_Ioo
    (fun x hx ↦ no_pole_one_lt (by linarith) hx (hx.2.trans_le hpi2).ne)
    (fun x hx ↦ funcH_neg_of_two_le hk (2 * x)
      (hmin2.symm ▸ ⟨by linarith [hx.1], by linarith [hx.2]⟩))

/-! ### Möbius Function $J_\kappa(x)$, Pole Monotonicity, and Bridge to $G(\kappa)$ -/

/-- Pole characterization $4\kappa x - 2\kappa - 1 = 0 \iff x = \frac{1}{2} + \frac{1}{4\kappa}$
for $\kappa \neq 0$. -/
theorem funcJ_denom_eq_zero_iff {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    4 * k * x - 2 * k - 1 = 0 ↔ x = 1 / 2 + 1 / (4 * k) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hk]; ring⟩
  have h4k : 4 * k ≠ 0 := mul_ne_zero (by norm_num) hk; field_simp [h4k]; linarith

/-- Special value $J_\kappa(0) = 1$ whenever $2\kappa + 1 \neq 0$. -/
theorem funcJ_zero {k : ℝ} (hk : 2 * k + 1 ≠ 0) : funcJ k 0 = 1 := by
  rw [funcJ_def, mul_zero, mul_zero]; exact div_self (fun h ↦ hk (by linarith))

/-- Special value $J_\kappa(1) = -1$ whenever $\kappa \neq 1/2$. -/
theorem funcJ_one {k : ℝ} (hk : k ≠ 1 / 2) : funcJ k 1 = -1 := by
  rw [funcJ_def, show 2 * 1 - 2 * k - 1 = -(4 * k * 1 - 2 * k - 1) by ring, neg_div,
    div_self (fun h ↦ hk (by linarith))]

/-- Degenerate value $J_{1/2}(x) = 1$ for $x \neq 1$. -/
theorem funcJ_half {x : ℝ} (hx : x ≠ 1) : funcJ (1 / 2) x = 1 := by
  rw [funcJ_def, show 4 * (1 / 2 : ℝ) * x - 2 * (1 / 2) - 1 = 2 * x - 2 by ring,
    show 2 * x - 2 * (1 / 2 : ℝ) - 1 = 2 * x - 2 by ring, div_self (fun h ↦ hx (by linarith))]

/-- Partial-fraction form $J_\kappa(x) = \frac{1}{2\kappa} -
\frac{4\kappa^2 - 1}{8\kappa^2}(x - (\frac{1}{2} + \frac{1}{4\kappa}))^{-1}$ away from the pole. -/
theorem funcJ_eq_sub_inv {k x : ℝ} (hk : k ≠ 0) (hx : x ≠ 1 / 2 + 1 / (4 * k)) :
    funcJ k x = 1 / (2 * k) - (4 * k ^ 2 - 1) / (8 * k ^ 2) * (x - (1 / 2 + 1 / (4 * k)))⁻¹ := by
  have hden : 4 * k * x - 2 * k - 1 ≠ 0 := mt (funcJ_denom_eq_zero_iff hk x).mp hx
  rw [funcJ_def, show x - (1 / 2 + 1 / (4 * k)) = (4 * k * x - 2 * k - 1) / (4 * k) by
    field_simp [hk]; ring]
  set d := 4 * k * x - 2 * k - 1; field_simp [hk, hden]; dsimp only [d]; ring

private lemma tendsto_funcJ_aux {k : ℝ} (hk : k ≠ 0) {l : Filter ℝ}
    (hinv : Tendsto (fun x : ℝ ↦ (x - (1 / 2 + 1 / (4 * k)))⁻¹) l (𝓝 0))
    (hev : ∀ᶠ x in l, x ≠ 1 / 2 + 1 / (4 * k)) : Tendsto (funcJ k) l (𝓝 (1 / (2 * k))) := by
  have hlim : Tendsto (fun x : ℝ ↦ 1 / (2 * k) -
      (4 * k ^ 2 - 1) / (8 * k ^ 2) * (x - (1 / 2 + 1 / (4 * k)))⁻¹) l (𝓝 (1 / (2 * k))) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul _)
  exact hlim.congr' (hev.mono fun x hx ↦ (funcJ_eq_sub_inv hk hx).symm)

/-- Asymptotic limit $\lim_{x \to +\infty} J_\kappa(x) = \frac{1}{2\kappa}$ for $\kappa \neq 0$. -/
theorem tendsto_funcJ_atTop {k : ℝ} (hk : k ≠ 0) : Tendsto (funcJ k) atTop (𝓝 (1 / (2 * k))) :=
  tendsto_funcJ_aux hk ((tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (-(1 / 2 + 1 / (4 * k))) tendsto_id)).congr
    fun _ ↦ by simp [sub_eq_add_neg]) ((eventually_gt_atTop _).mono fun _ hx ↦ hx.ne')

/-- Asymptotic limit $\lim_{x \to -\infty} J_\kappa(x) = \frac{1}{2\kappa}$ for $\kappa \neq 0$. -/
theorem tendsto_funcJ_atBot {k : ℝ} (hk : k ≠ 0) : Tendsto (funcJ k) atBot (𝓝 (1 / (2 * k))) :=
  tendsto_funcJ_aux hk ((tendsto_inv_atBot_zero.comp
    (tendsto_atBot_add_const_right atBot (-(1 / 2 + 1 / (4 * k))) tendsto_id)).congr
    fun _ ↦ by simp [sub_eq_add_neg]) ((eventually_lt_atBot _).mono fun _ hx ↦ hx.ne)

/-- Derivative $J'_\kappa(x) = \frac{2(4\kappa^2 - 1)}{(4\kappa x - 2\kappa - 1)^2}$ away from the
pole. -/
theorem hasDerivAt_funcJ {k x : ℝ} (hden : 4 * k * x - 2 * k - 1 ≠ 0) :
    HasDerivAt (funcJ k) (2 * (4 * k ^ 2 - 1) / (4 * k * x - 2 * k - 1) ^ 2) x := by
  rw [show funcJ k = fun t ↦ (2 * t - 2 * k - 1) / (4 * k * t - 2 * k - 1) from
    funext (funcJ_def k)]
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - 2 * k - 1) 2 x := by
    simpa using (((hasDerivAt_id x).const_mul 2).sub_const (2 * k)).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ ↦ 4 * k * t - 2 * k - 1) (4 * k) x := by
    simpa using (((hasDerivAt_id x).const_mul (4 * k)).sub_const (2 * k)).sub_const 1
  exact (h1.div h2 hden).congr_deriv (by field_simp [hden]; ring)

/-- Explicit value of `deriv (funcJ k) x` away from the pole. -/
theorem deriv_funcJ {k x : ℝ} (hden : 4 * k * x - 2 * k - 1 ≠ 0) :
    deriv (funcJ k) x = 2 * (4 * k ^ 2 - 1) / (4 * k * x - 2 * k - 1) ^ 2 :=
  (hasDerivAt_funcJ hden).deriv

private lemma continuousOn_funcJ {k : ℝ} (hk : k ≠ 0) {s : Set ℝ}
    (hs : ∀ x ∈ s, x ≠ 1 / 2 + 1 / (4 * k)) : ContinuousOn (funcJ k) s :=
  fun x hx ↦ (hasDerivAt_funcJ
    (mt (funcJ_denom_eq_zero_iff hk x).mp (hs x hx))).continuousAt.continuousWithinAt

/-- For $0 < \kappa < 1/2$, $J_\kappa$ is strictly decreasing on each open ray off its pole. -/
theorem lemma_funcJ_strictAntiOn {k : ℝ} (hk0 : 0 < k) (hk : k < 1 / 2) :
    StrictAntiOn (funcJ k) (Iio (1 / 2 + 1 / (4 * k))) ∧
      StrictAntiOn (funcJ k) (Ioi (1 / 2 + 1 / (4 * k))) := by
  have hd : ∀ x : ℝ, x ≠ 1 / 2 + 1 / (4 * k) → deriv (funcJ k) x < 0 := fun x hx ↦ by
    have hden := mt (funcJ_denom_eq_zero_iff hk0.ne' x).mp hx
    rw [deriv_funcJ hden]; exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_ne_zero hden)
  exact ⟨strictAntiOn_of_deriv_neg (convex_Iio _)
      (continuousOn_funcJ hk0.ne' fun _ hx ↦ ne_of_lt hx)
      (by rw [interior_Iio]; exact fun x hx ↦ hd x (ne_of_lt hx)),
    strictAntiOn_of_deriv_neg (convex_Ioi _) (continuousOn_funcJ hk0.ne' fun _ hx ↦ ne_of_gt hx)
      (by rw [interior_Ioi]; exact fun x hx ↦ hd x (ne_of_gt hx))⟩

/-- For $\kappa > 1/2$, $J_\kappa$ is strictly increasing on each open ray off its pole. -/
theorem lemma_funcJ_strictMonoOn {k : ℝ} (hk : 1 / 2 < k) :
    StrictMonoOn (funcJ k) (Iio (1 / 2 + 1 / (4 * k))) ∧
      StrictMonoOn (funcJ k) (Ioi (1 / 2 + 1 / (4 * k))) := by
  have hk0 : k ≠ 0 := by linarith
  have hd : ∀ x : ℝ, x ≠ 1 / 2 + 1 / (4 * k) → 0 < deriv (funcJ k) x := fun x hx ↦ by
    have hden := mt (funcJ_denom_eq_zero_iff hk0 x).mp hx
    rw [deriv_funcJ hden]; exact div_pos (by nlinarith) (sq_pos_of_ne_zero hden)
  exact ⟨strictMonoOn_of_deriv_pos (convex_Iio _) (continuousOn_funcJ hk0 fun _ hx ↦ ne_of_lt hx)
      (by rw [interior_Iio]; exact fun x hx ↦ hd x (ne_of_lt hx)),
    strictMonoOn_of_deriv_pos (convex_Ioi _) (continuousOn_funcJ hk0 fun _ hx ↦ ne_of_gt hx)
      (by rw [interior_Ioi]; exact fun x hx ↦ hd x (ne_of_gt hx))⟩

/-- Counterexample at $\kappa = 1 > 1/2$ showing $J_1(1) = -1 < 1 = J_1(0)$ across the pole. -/
theorem lemma_func_J_global_monotone_counterexample :
    (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≠ 1 / 2 ∧ (0 : ℝ) < 1 ∧
      4 * (1 : ℝ) * 0 - 2 * 1 - 1 ≠ 0 ∧ 4 * (1 : ℝ) * 1 - 2 * 1 - 1 ≠ 0 ∧ funcJ 1 1 < funcJ 1 0 ∧
      ¬ MonotoneOn (funcJ 1) {x : ℝ | 4 * 1 * x - 2 * 1 - 1 ≠ 0} ∧ ¬ Monotone (funcJ 1) := by
  have hj : funcJ 1 1 < funcJ 1 0 := by norm_num [funcJ_def]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hj,
    fun h ↦ hj.not_ge (h (by norm_num : (4 : ℝ) * 1 * 0 - 2 * 1 - 1 ≠ 0)
      (by norm_num : (4 : ℝ) * 1 * 1 - 2 * 1 - 1 ≠ 0) zero_le_one),
    fun h ↦ hj.not_ge (h zero_le_one)⟩

/-- Algebraic bridge $\frac{1}{\kappa} + J_\kappa(a) = \frac{6(a - G(\kappa))}{\ell(\kappa, a)}$
when $\kappa \neq 0$ and $\ell(\kappa, a) \neq 0$. -/
theorem inv_add_funcJ_eq {k a : ℝ} (hk : k ≠ 0) (hell : ellParam k a ≠ 0) :
    1 / k + funcJ k a = 6 * (a - funcG k) / ellParam k a := by
  have hcomm : 4 * a * k - 2 * k - 1 = 4 * k * a - 2 * k - 1 := by ring
  have hden : 4 * k * a - 2 * k - 1 ≠ 0 := by rwa [ellParam_def, hcomm] at hell
  have h6k : 6 * k ≠ 0 := mul_ne_zero (by norm_num) hk
  rw [funcJ_def, funcG_def, ellParam_def, hcomm]
  set d := 4 * k * a - 2 * k - 1; field_simp [hk, h6k, hden]; dsimp only [d]; ring

end Papers.arxiv_2011_06199
