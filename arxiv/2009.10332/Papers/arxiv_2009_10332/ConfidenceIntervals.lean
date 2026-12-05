module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell Cairns, Luke Prendergast, "On ratio
   measures of population heterogeneity for meta-analyses", arXiv:2009.10332 (v1),
   https://arxiv.org/abs/2009.10332. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2009_10332.Measures
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Confidence Intervals for Meta-Analysis Population Heterogeneity Measures

Formalizes Section 4 of Cairns and Prendergast (`arXiv:2009.10332v1`), constructing and analyzing
confidence intervals for $\mathrm{CV}_B = \tau / |\beta|$, $M_1 = \tau / (\tau + |\beta|)$, and
$M_2 = \tau^2 / (\tau^2 + \beta^2)$.

## Main declarations

* `Papers.arxiv_2009_10332.waldLogitInterval`, `Papers.arxiv_2009_10332.waldMeasureInterval`,
  `Papers.arxiv_2009_10332.waldCvBInterval`: Wald-type intervals on the logit/log scale and
  their back-transformations to $(0, 1)$ and $(0, \infty)$.
* `Papers.arxiv_2009_10332.absIntervalBounds`, `Papers.arxiv_2009_10332.absInterval`:
  sign-aware interval transformation for $|\beta|$ and $\beta^2$.
* `Papers.arxiv_2009_10332.combinedM1Interval`, `Papers.arxiv_2009_10332.combinedM2Interval`,
  `Papers.arxiv_2009_10332.combinedCvBInterval`: monotonicity-based combined intervals,
  fixed-parameter specializations, reciprocal inversion, and Bonferroni coverage bounds.
* `Papers.arxiv_2009_10332.propImpLower`, `Papers.arxiv_2009_10332.propImpUpper`,
  `Papers.arxiv_2009_10332.propImpInterval`: Newcombe's Propagating Imprecision (PropImp)
  intervals, containing the $\alpha$-adjusted ($\theta = \pi/4$), fixed-$\widehat{\beta}$
  ($\theta = \pi/2$), and fixed-$\widehat{\tau}$ ($\theta = 0$) intervals.
* `Papers.arxiv_2009_10332.moverR_denominator_zero_of_straddle`: vanishing of the $|\beta|$
  lower bound when the $\beta$ interval straddles zero, obstructing MOVER-R.

## Source correspondence

* `main.tex` Section 4.1 (lines 295-308, Equation (13)): `waldLogitBounds`, `waldLogitInterval`,
  `waldMeasureInterval`, `waldCvBInterval`.
* `main.tex` Section 4.2 (lines 311-323): `absIntervalBounds`, `absInterval`, three-case sign
  formulas, and exact image characterization.
* `main.tex` Sections 4.2.1-4.2.3 (lines 324-359, Equations (14)-(17)):
  `hasDerivAt_measureM1_fst`, monotonicity, `mem_Icc_one_add_div_iff_inv_mem_Icc`,
  `combinedM1Interval`, and `prob_measureM1_mem_combinedM1Interval_ge`.
* `main.tex` Section 4.2.4 (lines 360-396, Equations (18)-(19)): `propImpLower`, `propImpUpper`,
  `propImpInterval`, `z_sin_sq_add_z_cos_sq`, and special-case containment and width dominance
  theorems.
* `main.tex` Section 4.2.5 (lines 397-400): `moverR_denominator_zero_of_straddle`.

## Formalization notes

* In `main.tex` line 303, the back-transformation is printed as
  $\exp(\rho_i)/[1 + \exp(\rho_i)] = \rho_i$ instead of $\mathrm{logit}^{-1}(\rho_i)$;
  `waldMeasureInterval` uses `invLogit`, proved equal to $\exp(v)/(1 + \exp(v))$ in
  `invLogit_eq_exp_div`.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_10332

open Real Set MeasureTheory

section WaldIntervals

/-- Lower and upper bounds `(est - z * se, est + z * se)` of a Wald-type logit/log interval. -/
def waldLogitBounds (est se z : ℝ) : ℝ × ℝ := (est - z * se, est + z * se)

lemma waldLogitBounds_def (est se z : ℝ) :
    waldLogitBounds est se z = (est - z * se, est + z * se) := by unfold waldLogitBounds; rfl

/-- Wald-type confidence interval `[est - z * se, est + z * se]` on the logit or log scale. -/
def waldLogitInterval (est se z : ℝ) : Set ℝ := Set.Icc (est - z * se) (est + z * se)

lemma waldLogitInterval_def (est se z : ℝ) :
    waldLogitInterval est se z = Set.Icc (est - z * se) (est + z * se) := by
  unfold waldLogitInterval; rfl

@[simp]
theorem mem_waldLogitInterval_iff (est se z x : ℝ) :
    x ∈ waldLogitInterval est se z ↔ est - z * se ≤ x ∧ x ≤ est + z * se := by
  rw [waldLogitInterval_def, Set.mem_Icc]

/-- Back-transformed Wald-type confidence interval for $M_1$ or $M_2$ on $(0, 1)$. -/
def waldMeasureInterval (est se z : ℝ) : Set ℝ :=
  Set.Icc (invLogit (est - z * se)) (invLogit (est + z * se))

lemma waldMeasureInterval_def (est se z : ℝ) :
    waldMeasureInterval est se z =
      Set.Icc (invLogit (est - z * se)) (invLogit (est + z * se)) := by
  unfold waldMeasureInterval; rfl

/-- Back-transformed Wald-type confidence interval for $\mathrm{CV}_B$ on $(0, \infty)$. -/
def waldCvBInterval (est se z : ℝ) : Set ℝ :=
  Set.Icc (Real.exp (est - z * se)) (Real.exp (est + z * se))

lemma waldCvBInterval_def (est se z : ℝ) :
    waldCvBInterval est se z = Set.Icc (Real.exp (est - z * se)) (Real.exp (est + z * se)) := by
  unfold waldCvBInterval; rfl

/-- For every $v \in \mathbb{R}$, $\mathrm{logit}^{-1}(v) \in (0, 1)$. -/
theorem invLogit_mem_Ioo (v : ℝ) : invLogit v ∈ Set.Ioo 0 1 := by
  rw [invLogit_eq_exp_div]
  have hexp : 0 < Real.exp v := Real.exp_pos v
  have hden : 0 < 1 + Real.exp v := by linarith
  exact ⟨div_pos hexp hden, (div_lt_one hden).mpr (by linarith)⟩

/-- The inverse logit function $\mathrm{logit}^{-1}$ is strictly increasing on $\mathbb{R}$. -/
theorem invLogit_strictMono : StrictMono invLogit := by
  intro a b hab
  simp only [invLogit_eq_exp_div]
  have ha : 0 < 1 + Real.exp a := by positivity
  have hb : 0 < 1 + Real.exp b := by positivity
  rw [div_lt_div_iff₀ ha hb]
  have hexp : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  nlinarith

/-- The back-transformed Wald interval for $M_1$ or $M_2$ is nonempty when `se ≥ 0`, `z ≥ 0`. -/
theorem waldMeasureInterval_nonempty {est se z : ℝ} (hse : 0 ≤ se) (hz : 0 ≤ z) :
    (waldMeasureInterval est se z).Nonempty := by
  rw [waldMeasureInterval_def]
  exact Set.nonempty_Icc.mpr (invLogit_strictMono.monotone (by nlinarith))

/-- Every point in `waldMeasureInterval` lies strictly inside $(0, 1)$ (and hence $[0, 1]$). -/
theorem waldMeasureInterval_subset_Ioo (est se z : ℝ) :
    waldMeasureInterval est se z ⊆ Set.Ioo 0 1 := by
  intro u hu
  rw [waldMeasureInterval_def, Set.mem_Icc] at hu
  exact ⟨lt_of_lt_of_le (invLogit_mem_Ioo _).1 hu.1,
    lt_of_le_of_lt hu.2 (invLogit_mem_Ioo _).2⟩

/-- Membership in `waldMeasureInterval` is equivalent to membership of $\mathrm{logit}(u)$ in
`waldLogitInterval` for $u \in (0, 1)$. -/
theorem mem_waldMeasureInterval_iff {est se z u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    u ∈ waldMeasureInterval est se z ↔ logit u ∈ waldLogitInterval est se z := by
  rw [waldMeasureInterval_def, waldLogitInterval_def, Set.mem_Icc, Set.mem_Icc]
  conv_lhs => rw [← invLogit_logit h0 h1]
  simp only [invLogit_strictMono.le_iff_le]

/-- Membership in `waldCvBInterval` is equivalent to membership of $\log(c)$ in
`waldLogitInterval` for $c > 0$. -/
theorem mem_waldCvBInterval_iff {est se z c : ℝ} (hc : 0 < c) :
    c ∈ waldCvBInterval est se z ↔ Real.log c ∈ waldLogitInterval est se z := by
  rw [waldCvBInterval_def, waldLogitInterval_def, Set.mem_Icc, Set.mem_Icc]
  conv_lhs => rw [← Real.exp_log hc]
  simp only [Real.exp_le_exp]

/-- Because $\mathrm{logit}(M_1) = \log(\mathrm{CV}_B)$, a single logit-scale Wald interval
equivalently tests $M_1$ in `waldMeasureInterval` and $\mathrm{CV}_B$ in `waldCvBInterval`. -/
theorem measureM1_mem_waldMeasureInterval_iff_cvB {est se z tau beta : ℝ}
    (htau : 0 < tau) (hbeta : beta ≠ 0) :
    measureM1 tau beta ∈ waldMeasureInterval est se z ↔
      cvB tau beta ∈ waldCvBInterval est se z := by
  have hm := measureM1_mem_Ioo htau hbeta
  have hcv : 0 < cvB tau beta := by rw [cvB_def]; exact div_pos htau (abs_pos.mpr hbeta)
  rw [mem_waldMeasureInterval_iff hm.1 hm.2, mem_waldCvBInterval_iff hcv,
    logit_measureM1_eq htau hbeta]

end WaldIntervals

section AbsIntervalTransform

/-- Sign-aware lower and upper interval endpoints for $|\beta|$ derived from $[L, U]$. -/
def absIntervalBounds (L U : ℝ) : ℝ × ℝ :=
  if 0 < L then (L, U) else if U < 0 then (-U, -L) else (0, max |L| |U|)

lemma absIntervalBounds_def (L U : ℝ) :
    absIntervalBounds L U =
      if 0 < L then (L, U) else if U < 0 then (-U, -L) else (0, max |L| |U|) := by
  unfold absIntervalBounds; rfl

/-- Conservative interval `[L_{|\beta|}, U_{|\beta|}]` for $|\beta|$ constructed from `[L, U]`. -/
def absInterval (L U : ℝ) : Set ℝ :=
  Set.Icc (absIntervalBounds L U).1 (absIntervalBounds L U).2

lemma absInterval_def (L U : ℝ) :
    absInterval L U = Set.Icc (absIntervalBounds L U).1 (absIntervalBounds L U).2 := by
  unfold absInterval; rfl

/-- When $L > 0$, `absIntervalBounds L U = (L, U)`. -/
theorem absIntervalBounds_of_pos {L U : ℝ} (hL : 0 < L) : absIntervalBounds L U = (L, U) := by
  rw [absIntervalBounds_def]; split_ifs; rfl

/-- When $L < 0$ and $U < 0$, `absIntervalBounds L U = (-U, -L)`. -/
theorem absIntervalBounds_of_neg {L U : ℝ} (hL : L < 0) (hU : U < 0) :
    absIntervalBounds L U = (-U, -L) := by
  rw [absIntervalBounds_def]; split_ifs <;> first | rfl | linarith

/-- When $L < 0$ and $U > 0$, `absIntervalBounds L U = (0, max |L| |U|)`. -/
theorem absIntervalBounds_of_straddle {L U : ℝ} (hL : L < 0) (hU : 0 < U) :
    absIntervalBounds L U = (0, max |L| |U|) := by
  rw [absIntervalBounds_def]; split_ifs <;> first | rfl | linarith

@[simp]
theorem absIntervalBounds_diag (b : ℝ) : absIntervalBounds b b = (|b|, |b|) := by
  rw [absIntervalBounds_def]
  split_ifs with h1 h2
  · rw [abs_of_pos h1]
  · rw [abs_of_neg h2]
  · have hb : b = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2); simp [hb]

/-- Whenever $L \le U$, the transformed bounds satisfy $0 \le L_{|\beta|} \le U_{|\beta|}$. -/
theorem absIntervalBounds_nonneg_le {L U : ℝ} (hLU : L ≤ U) :
    0 ≤ (absIntervalBounds L U).1 ∧ (absIntervalBounds L U).1 ≤ (absIntervalBounds L U).2 := by
  rw [absIntervalBounds_def]
  split_ifs with h1 h2
  · exact ⟨h1.le, hLU⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, le_max_of_le_left (abs_nonneg L)⟩

/-- If $\beta \in [L, U]$, then $|\beta|$ lies in `absInterval L U`. -/
theorem abs_mem_absInterval {L U beta : ℝ} (hL : L ≤ beta) (hU : beta ≤ U) :
    |beta| ∈ absInterval L U := by
  rw [absInterval_def, absIntervalBounds_def, Set.mem_Icc]
  split_ifs with h1 h2
  · rw [abs_of_pos (lt_of_lt_of_le h1 hL)]; exact ⟨hL, hU⟩
  · rw [abs_of_neg (lt_of_le_of_lt hU h2)]; exact ⟨by linarith, by linarith⟩
  · refine ⟨abs_nonneg beta, ?_⟩
    rcases le_total 0 beta with hb | hb
    · rw [abs_of_nonneg hb]; exact le_max_of_le_right (le_trans hU (le_abs_self U))
    · rw [abs_of_nonpos hb]; exact le_max_of_le_left (by linarith [neg_le_abs L])

/-- If $\beta \in [L, U]$, then $\beta^2$ lies in $[L_{|\beta|}^2, U_{|\beta|}^2]$. -/
theorem sq_mem_sqInterval {L U beta : ℝ} (hL : L ≤ beta) (hU : beta ≤ U) :
    beta ^ 2 ∈ Set.Icc ((absIntervalBounds L U).1 ^ 2) ((absIntervalBounds L U).2 ^ 2) := by
  have habs := abs_mem_absInterval hL hU
  rw [absInterval_def, Set.mem_Icc] at habs
  have hnonneg := (absIntervalBounds_nonneg_le (le_trans hL hU)).1
  rw [← sq_abs beta, Set.mem_Icc]
  exact ⟨pow_le_pow_left₀ hnonneg habs.1 2, pow_le_pow_left₀ (abs_nonneg beta) habs.2 2⟩

/-- Exact image characterization: `absInterval L U` equals $\{|x| : x \in [L, U]\}$. -/
theorem mem_absInterval_iff_exists (L U y : ℝ) :
    y ∈ absInterval L U ↔ ∃ x ∈ Set.Icc L U, |x| = y := by
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ hxy ▸ abs_mem_absInterval hx.1 hx.2⟩
  rw [absInterval_def, absIntervalBounds_def, Set.mem_Icc] at hy
  split_ifs at hy with h1 h2
  · exact ⟨y, ⟨hy.1, hy.2⟩, abs_of_pos (lt_of_lt_of_le h1 hy.1)⟩
  · exact ⟨-y, ⟨by linarith, by linarith⟩, by rw [abs_neg, abs_of_nonneg (by linarith)]⟩
  · have hL0 : L ≤ 0 := not_lt.mp h1
    have hU0 : 0 ≤ U := not_lt.mp h2
    rcases le_max_iff.mp hy.2 with hyL | hyU
    · rw [abs_of_nonpos hL0] at hyL
      exact ⟨-y, ⟨by linarith, by linarith⟩, by rw [abs_neg, abs_of_nonneg hy.1]⟩
    · rw [abs_of_nonneg hU0] at hyU
      exact ⟨y, ⟨le_trans hL0 hy.1, hyU⟩, abs_of_nonneg hy.1⟩

end AbsIntervalTransform

section CombinedIntervals

/-- Partial derivative formula $\partial M_1(a, b)/\partial a = b / (a + b)^2$ for
$a > 0, b > 0$. -/
theorem hasDerivAt_measureM1_fst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x ↦ measureM1 x b) (b / (a + b) ^ 2) a := by
  have habs : |b| = b := abs_of_pos hb
  have hd : HasDerivAt (fun x ↦ x / (x + b)) ((1 * (a + b) - a * 1) / (a + b) ^ 2) a :=
    (hasDerivAt_id a).div ((hasDerivAt_id a).add_const b) (add_pos ha hb).ne'
  have hfn : (fun x ↦ measureM1 x b) = (fun x ↦ x / (x + b)) := by
    ext x; simp [measureM1_def, habs]
  rw [hfn]; convert hd using 1; ring

/-- $M_1(a, b)$ is monotonically increasing in $a \ge 0$. -/
theorem measureM1_mono_left {a₁ a₂ b : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) :
    measureM1 a₁ b ≤ measureM1 a₂ b := by
  simp only [measureM1_def]
  have ha₂ : 0 ≤ a₂ := le_trans ha₁ ha
  by_cases hzero : a₁ + |b| = 0
  · have ha1z : a₁ = 0 := by linarith [abs_nonneg b]
    rw [ha1z, zero_div]; exact div_nonneg ha₂ (add_nonneg ha₂ (abs_nonneg b))
  · have hd1 : 0 < a₁ + |b| := lt_of_le_of_ne (add_nonneg ha₁ (abs_nonneg b)) (Ne.symm hzero)
    have hd2 : 0 < a₂ + |b| := by linarith
    rw [div_le_div_iff₀ hd1 hd2]; nlinarith [abs_nonneg b]

private lemma measureM1_anti_abs_right {a b₁ b₂ : ℝ} (ha : 0 ≤ a) (hb : |b₁| ≤ |b₂|) :
    measureM1 a b₂ ≤ measureM1 a b₁ := by
  simp only [measureM1_def]
  by_cases hzero : a + |b₁| = 0
  · have haz : a = 0 := by linarith [abs_nonneg b₁]
    simp [haz]
  · have hd1 : 0 < a + |b₁| := lt_of_le_of_ne (add_nonneg ha (abs_nonneg b₁)) (Ne.symm hzero)
    have hd2 : 0 < a + |b₂| := by linarith
    rw [div_le_div_iff₀ hd2 hd1]; nlinarith

/-- $M_1(a, b)$ is monotonically decreasing in $b \ge 0$ for $a \ge 0$. -/
theorem measureM1_anti_right {a b₁ b₂ : ℝ} (ha : 0 ≤ a) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    measureM1 a b₂ ≤ measureM1 a b₁ :=
  measureM1_anti_abs_right ha (by rwa [abs_of_nonneg hb₁, abs_of_nonneg (le_trans hb₁ hb)])

/-- $M_2(a, b)$ is monotonically increasing in $a \ge 0$. -/
theorem measureM2_mono_left {a₁ a₂ b : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) :
    measureM2 a₁ b ≤ measureM2 a₂ b := by
  simp only [measureM2_def]
  have hsq : a₁ ^ 2 ≤ a₂ ^ 2 := pow_le_pow_left₀ ha₁ ha 2
  by_cases hzero : a₁ ^ 2 + b ^ 2 = 0
  · have ha1z : a₁ ^ 2 = 0 := by linarith [sq_nonneg a₁, sq_nonneg b]
    rw [ha1z, zero_div]; exact div_nonneg (sq_nonneg a₂) (add_nonneg (sq_nonneg a₂) (sq_nonneg b))
  · have hd1 : 0 < a₁ ^ 2 + b ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg a₁) (sq_nonneg b)) (Ne.symm hzero)
    have hd2 : 0 < a₂ ^ 2 + b ^ 2 := by linarith
    rw [div_le_div_iff₀ hd1 hd2]; nlinarith [sq_nonneg b]

private lemma measureM2_anti_abs_right {a b₁ b₂ : ℝ} (hb : |b₁| ≤ |b₂|) :
    measureM2 a b₂ ≤ measureM2 a b₁ := by
  simp only [measureM2_def]
  have hsq : b₁ ^ 2 ≤ b₂ ^ 2 := by
    rw [← sq_abs b₁, ← sq_abs b₂]; exact pow_le_pow_left₀ (abs_nonneg b₁) hb 2
  by_cases hzero : a ^ 2 + b₁ ^ 2 = 0
  · have haz : a ^ 2 = 0 := by linarith [sq_nonneg a, sq_nonneg b₁]
    simp [haz]
  · have hd1 : 0 < a ^ 2 + b₁ ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg a) (sq_nonneg b₁)) (Ne.symm hzero)
    have hd2 : 0 < a ^ 2 + b₂ ^ 2 := by linarith
    rw [div_le_div_iff₀ hd2 hd1]; nlinarith [sq_nonneg a]

/-- $M_2(a, b)$ is monotonically decreasing in $b \ge 0$. -/
theorem measureM2_anti_right {a b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    measureM2 a b₂ ≤ measureM2 a b₁ :=
  measureM2_anti_abs_right (by rwa [abs_of_nonneg hb₁, abs_of_nonneg (le_trans hb₁ hb)])

/-- $\mathrm{CV}_B(a, b)$ is monotonically increasing in $a$. -/
theorem cvB_mono_left {a₁ a₂ b : ℝ} (ha : a₁ ≤ a₂) : cvB a₁ b ≤ cvB a₂ b := by
  simp only [cvB_def]; exact div_le_div_of_nonneg_right ha (abs_nonneg b)

/-- $\mathrm{CV}_B(a, b)$ is monotonically decreasing in $b > 0$ for $a \ge 0$. -/
theorem cvB_anti_right {a b₁ b₂ : ℝ} (ha : 0 ≤ a) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) :
    cvB a b₂ ≤ cvB a b₁ := by
  simp only [cvB_def]
  rw [abs_of_pos hb₁, abs_of_pos (lt_of_lt_of_le hb₁ hb)]
  exact div_le_div_of_nonneg_left ha hb₁ hb

/-- Reciprocal inversion identity: $y \in [1 + b_1 / a_2, 1 + b_2 / a_1]$ iff
$y^{-1} \in [a_1 / (a_1 + b_2), a_2 / (a_2 + b_1)]$. -/
theorem mem_Icc_one_add_div_iff_inv_mem_Icc {a₁ a₂ b₁ b₂ y : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    y ∈ Set.Icc (1 + b₁ / a₂) (1 + b₂ / a₁) ↔
      y⁻¹ ∈ Set.Icc (a₁ / (a₁ + b₂)) (a₂ / (a₂ + b₁)) := by
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ ha
  have hb₂ : 0 ≤ b₂ := le_trans hb₁ hb
  have hd₁ : 0 < a₁ + b₂ := by linarith
  have hd₂ : 0 < a₂ + b₁ := by linarith
  have hinvL : (1 + b₁ / a₂)⁻¹ = a₂ / (a₂ + b₁) := by field_simp [ha₂.ne', hd₂.ne']
  have hinvU : (1 + b₂ / a₁)⁻¹ = a₁ / (a₁ + b₂) := by field_simp [ha₁.ne', hd₁.ne']
  have hposL : 0 < 1 + b₁ / a₂ := by positivity
  have hposR : 0 < a₁ / (a₁ + b₂) := div_pos ha₁ hd₁
  rw [Set.mem_Icc, Set.mem_Icc]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hypos : 0 < y := lt_of_lt_of_le hposL hy.1
    exact ⟨hinvU ▸ inv_anti₀ hypos hy.2, hinvL ▸ inv_anti₀ hposL hy.1⟩
  · have hyinvpos : 0 < y⁻¹ := lt_of_lt_of_le hposR hy.1
    have h1 := inv_anti₀ hyinvpos hy.2
    have h2 := inv_anti₀ hposR hy.1
    rw [← hinvL, inv_inv, inv_inv] at h1
    rw [← hinvU, inv_inv, inv_inv] at h2
    exact ⟨h1, h2⟩

/-- Combined lower and upper interval bounds for $M_1$ from $[L_\tau, U_\tau]$ and
$[L_\beta, U_\beta]$. -/
def combinedM1Bounds (Ltau Utau Lbeta Ubeta : ℝ) : ℝ × ℝ :=
  let p := absIntervalBounds Lbeta Ubeta; (measureM1 Ltau p.2, measureM1 Utau p.1)

lemma combinedM1Bounds_def (Ltau Utau Lbeta Ubeta : ℝ) :
    combinedM1Bounds Ltau Utau Lbeta Ubeta =
      let p := absIntervalBounds Lbeta Ubeta; (measureM1 Ltau p.2, measureM1 Utau p.1) := by
  unfold combinedM1Bounds; rfl

/-- Monotonicity-based combined confidence interval for $M_1$ from $[L_\tau, U_\tau]$ and
$[L_\beta, U_\beta]$. -/
def combinedM1Interval (Ltau Utau Lbeta Ubeta : ℝ) : Set ℝ :=
  Set.Icc (combinedM1Bounds Ltau Utau Lbeta Ubeta).1 (combinedM1Bounds Ltau Utau Lbeta Ubeta).2

lemma combinedM1Interval_def (Ltau Utau Lbeta Ubeta : ℝ) :
    combinedM1Interval Ltau Utau Lbeta Ubeta =
      Set.Icc (combinedM1Bounds Ltau Utau Lbeta Ubeta).1
        (combinedM1Bounds Ltau Utau Lbeta Ubeta).2 := by unfold combinedM1Interval; rfl

/-- Combined lower and upper interval bounds for $M_2$ from $[L_\tau, U_\tau]$ and
$[L_\beta, U_\beta]$. -/
def combinedM2Bounds (Ltau Utau Lbeta Ubeta : ℝ) : ℝ × ℝ :=
  let p := absIntervalBounds Lbeta Ubeta; (measureM2 Ltau p.2, measureM2 Utau p.1)

lemma combinedM2Bounds_def (Ltau Utau Lbeta Ubeta : ℝ) :
    combinedM2Bounds Ltau Utau Lbeta Ubeta =
      let p := absIntervalBounds Lbeta Ubeta; (measureM2 Ltau p.2, measureM2 Utau p.1) := by
  unfold combinedM2Bounds; rfl

/-- Monotonicity-based combined confidence interval for $M_2$ from $[L_\tau, U_\tau]$ and
$[L_\beta, U_\beta]$. -/
def combinedM2Interval (Ltau Utau Lbeta Ubeta : ℝ) : Set ℝ :=
  Set.Icc (combinedM2Bounds Ltau Utau Lbeta Ubeta).1 (combinedM2Bounds Ltau Utau Lbeta Ubeta).2

lemma combinedM2Interval_def (Ltau Utau Lbeta Ubeta : ℝ) :
    combinedM2Interval Ltau Utau Lbeta Ubeta =
      Set.Icc (combinedM2Bounds Ltau Utau Lbeta Ubeta).1
        (combinedM2Bounds Ltau Utau Lbeta Ubeta).2 := by unfold combinedM2Interval; rfl

/-- Combined lower and upper interval bounds for $\mathrm{CV}_B$ from $[L_\tau, U_\tau]$ and
$[L_\beta, U_\beta]$. -/
def combinedCvBBounds (Ltau Utau Lbeta Ubeta : ℝ) : ℝ × ℝ :=
  let p := absIntervalBounds Lbeta Ubeta; (cvB Ltau p.2, cvB Utau p.1)

lemma combinedCvBBounds_def (Ltau Utau Lbeta Ubeta : ℝ) :
    combinedCvBBounds Ltau Utau Lbeta Ubeta =
      let p := absIntervalBounds Lbeta Ubeta; (cvB Ltau p.2, cvB Utau p.1) := by
  unfold combinedCvBBounds; rfl

/-- Monotonicity-based combined confidence interval for $\mathrm{CV}_B$ from $[L_\tau, U_\tau]$ and
$[L_\beta, U_\beta]$. -/
def combinedCvBInterval (Ltau Utau Lbeta Ubeta : ℝ) : Set ℝ :=
  Set.Icc (combinedCvBBounds Ltau Utau Lbeta Ubeta).1 (combinedCvBBounds Ltau Utau Lbeta Ubeta).2

lemma combinedCvBInterval_def (Ltau Utau Lbeta Ubeta : ℝ) :
    combinedCvBInterval Ltau Utau Lbeta Ubeta =
      Set.Icc (combinedCvBBounds Ltau Utau Lbeta Ubeta).1
        (combinedCvBBounds Ltau Utau Lbeta Ubeta).2 := by unfold combinedCvBInterval; rfl

/-- Specialization of `combinedM1Interval` to fixed $\widehat{\beta}$. -/
theorem combinedM1Interval_fixed_beta (Ltau Utau hatBeta : ℝ) :
    combinedM1Interval Ltau Utau hatBeta hatBeta =
      Set.Icc (Ltau / (Ltau + |hatBeta|)) (Utau / (Utau + |hatBeta|)) := by
  simp [combinedM1Interval_def, combinedM1Bounds_def, measureM1_def]

/-- Specialization of `combinedM1Interval` to fixed $\widehat{\tau}$. -/
theorem combinedM1Interval_fixed_tau (hatTau : ℝ) {Lbeta Ubeta : ℝ} (hLU : Lbeta ≤ Ubeta) :
    combinedM1Interval hatTau hatTau Lbeta Ubeta =
      Set.Icc (hatTau / (hatTau + (absIntervalBounds Lbeta Ubeta).2))
        (hatTau / (hatTau + (absIntervalBounds Lbeta Ubeta).1)) := by
  have hp := absIntervalBounds_nonneg_le hLU
  simp [combinedM1Interval_def, combinedM1Bounds_def, measureM1_def,
    abs_of_nonneg hp.1, abs_of_nonneg (le_trans hp.1 hp.2)]

/-- Deterministic joint coverage for $M_1$. -/
theorem measureM1_mem_combinedM1Interval {Ltau Utau Lbeta Ubeta tau beta : ℝ}
    (hLtau : 0 ≤ Ltau) (htau : tau ∈ Set.Icc Ltau Utau) (hbeta : beta ∈ Set.Icc Lbeta Ubeta) :
    measureM1 tau beta ∈ combinedM1Interval Ltau Utau Lbeta Ubeta := by
  have habs := abs_mem_absInterval hbeta.1 hbeta.2
  rw [absInterval_def, Set.mem_Icc] at habs
  have hp := absIntervalBounds_nonneg_le (le_trans hbeta.1 hbeta.2)
  rw [combinedM1Interval_def, combinedM1Bounds_def, Set.mem_Icc]
  exact ⟨le_trans (measureM1_mono_left hLtau htau.1)
      (measureM1_anti_abs_right (le_trans hLtau htau.1)
        (by rw [abs_of_nonneg (le_trans hp.1 hp.2)]; exact habs.2)),
    le_trans (measureM1_anti_abs_right (le_trans hLtau htau.1)
        (by rw [abs_of_nonneg hp.1]; exact habs.1))
      (measureM1_mono_left (le_trans hLtau htau.1) htau.2)⟩

/-- Deterministic joint coverage for $M_2$. -/
theorem measureM2_mem_combinedM2Interval {Ltau Utau Lbeta Ubeta tau beta : ℝ}
    (hLtau : 0 ≤ Ltau) (htau : tau ∈ Set.Icc Ltau Utau) (hbeta : beta ∈ Set.Icc Lbeta Ubeta) :
    measureM2 tau beta ∈ combinedM2Interval Ltau Utau Lbeta Ubeta := by
  have habs := abs_mem_absInterval hbeta.1 hbeta.2
  rw [absInterval_def, Set.mem_Icc] at habs
  have hp := absIntervalBounds_nonneg_le (le_trans hbeta.1 hbeta.2)
  rw [combinedM2Interval_def, combinedM2Bounds_def, Set.mem_Icc]
  exact ⟨le_trans (measureM2_mono_left hLtau htau.1)
      (measureM2_anti_abs_right (by rw [abs_of_nonneg (le_trans hp.1 hp.2)]; exact habs.2)),
    le_trans (measureM2_anti_abs_right (by rw [abs_of_nonneg hp.1]; exact habs.1))
      (measureM2_mono_left (le_trans hLtau htau.1) htau.2)⟩

/-- Deterministic joint coverage for $\mathrm{CV}_B$ when $0 < L_{|\beta|}$. -/
theorem cvB_mem_combinedCvBInterval {Ltau Utau Lbeta Ubeta tau beta : ℝ}
    (hLtau : 0 ≤ Ltau) (hp1_pos : 0 < (absIntervalBounds Lbeta Ubeta).1)
    (htau : tau ∈ Set.Icc Ltau Utau) (hbeta : beta ∈ Set.Icc Lbeta Ubeta) :
    cvB tau beta ∈ combinedCvBInterval Ltau Utau Lbeta Ubeta := by
  have habs := abs_mem_absInterval hbeta.1 hbeta.2
  rw [absInterval_def, Set.mem_Icc] at habs
  have hbeta_pos : 0 < |beta| := lt_of_lt_of_le hp1_pos habs.1
  have hcv_eq : ∀ a x, cvB a x = cvB a |x| := fun a x ↦ by simp [cvB_def]
  rw [combinedCvBInterval_def, combinedCvBBounds_def, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rw [hcv_eq tau beta]
    exact le_trans (cvB_mono_left htau.1) (cvB_anti_right (le_trans hLtau htau.1) hbeta_pos habs.2)
  · rw [hcv_eq tau beta]
    exact le_trans (cvB_anti_right (le_trans hLtau htau.1) hp1_pos habs.1) (cvB_mono_left htau.2)

/-- Probabilistic Bonferroni coverage bound for `combinedM1Interval`. -/
theorem prob_measureM1_mem_combinedM1Interval_ge
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Ltau Utau Lbeta Ubeta : Ω → ℝ} {tau beta alphaTau alphaBeta : ℝ}
    (hLtau : ∀ ω, 0 ≤ Ltau ω)
    (hmeas_tau : MeasurableSet {ω | tau ∈ Set.Icc (Ltau ω) (Utau ω)})
    (hmeas_beta : MeasurableSet {ω | beta ∈ Set.Icc (Lbeta ω) (Ubeta ω)})
    (hcov_tau : ENNReal.ofReal (1 - alphaTau) ≤ μ {ω | tau ∈ Set.Icc (Ltau ω) (Utau ω)})
    (hcov_beta : ENNReal.ofReal (1 - alphaBeta) ≤ μ {ω | beta ∈ Set.Icc (Lbeta ω) (Ubeta ω)}) :
    ENNReal.ofReal (1 - alphaTau - alphaBeta) ≤
      μ {ω | measureM1 tau beta ∈ combinedM1Interval (Ltau ω) (Utau ω) (Lbeta ω) (Ubeta ω)} := by
  let A := {ω | tau ∈ Set.Icc (Ltau ω) (Utau ω)}
  let B := {ω | beta ∈ Set.Icc (Lbeta ω) (Ubeta ω)}
  by_cases hpos : 1 - alphaTau - alphaBeta ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hpos]; exact bot_le
  · push Not at hpos
    have haTau : 0 ≤ alphaTau := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (le_trans hcov_tau prob_le_one)
        (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    have haBeta : 0 ≤ alphaBeta := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (le_trans hcov_beta prob_le_one)
        (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    have hsum1 : ENNReal.ofReal (1 - alphaTau) + ENNReal.ofReal alphaTau = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) haTau]; norm_num
    have hsum2 : ENNReal.ofReal (1 - alphaBeta) + ENNReal.ofReal alphaBeta = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) haBeta]; norm_num
    have hsum3 : ENNReal.ofReal (1 - alphaTau - alphaBeta) +
        ENNReal.ofReal (alphaTau + alphaBeta) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) (add_nonneg haTau haBeta)]; norm_num
    have hAc : μ Aᶜ ≤ ENNReal.ofReal alphaTau := by
      rw [prob_compl_eq_one_sub hmeas_tau, ← hsum1]
      exact tsub_le_iff_left.mpr (add_le_add_left hcov_tau _)
    have hBc : μ Bᶜ ≤ ENNReal.ofReal alphaBeta := by
      rw [prob_compl_eq_one_sub hmeas_beta, ← hsum2]
      exact tsub_le_iff_left.mpr (add_le_add_left hcov_beta _)
    have hABc : μ (A ∩ B)ᶜ ≤ ENNReal.ofReal (alphaTau + alphaBeta) := by
      calc μ (A ∩ B)ᶜ = μ (Aᶜ ∪ Bᶜ) := by rw [Set.compl_inter]
        _ ≤ μ Aᶜ + μ Bᶜ := measure_union_le Aᶜ Bᶜ
        _ ≤ ENNReal.ofReal alphaTau + ENNReal.ofReal alphaBeta := add_le_add hAc hBc
        _ = ENNReal.ofReal (alphaTau + alphaBeta) := (ENNReal.ofReal_add haTau haBeta).symm
    have hAB_ge : ENNReal.ofReal (1 - alphaTau - alphaBeta) ≤ μ (A ∩ B) := by
      have hcompl : μ (A ∩ B) = 1 - μ (A ∩ B)ᶜ := by
        have h1 := prob_compl_eq_one_sub (μ := μ) (hmeas_tau.inter hmeas_beta).compl
        rwa [compl_compl] at h1
      rw [hcompl]
      refine ENNReal.le_sub_of_add_le_right (measure_ne_top μ (A ∩ B)ᶜ) ?_
      calc ENNReal.ofReal (1 - alphaTau - alphaBeta) + μ (A ∩ B)ᶜ
          ≤ ENNReal.ofReal (1 - alphaTau - alphaBeta) + ENNReal.ofReal (alphaTau + alphaBeta) :=
            add_le_add_right hABc _
        _ = 1 := hsum3
    exact le_trans hAB_ge (measure_mono fun ω ⟨hA, hB⟩ ↦
      measureM1_mem_combinedM1Interval (hLtau ω) hA hB)

end CombinedIntervals

section PropImpIntervals

/-- Lower endpoint of Newcombe's Propagating Imprecision (PropImp) interval. -/
def propImpLower (f : ℝ → ℝ → ℝ) (xL yU : ℝ → ℝ) (z : ℝ) : ℝ :=
  sInf ((fun theta ↦ f (xL (z * Real.sin theta)) (yU (z * Real.cos theta))) ''
    Set.Icc 0 (Real.pi / 2))

lemma propImpLower_def (f : ℝ → ℝ → ℝ) (xL yU : ℝ → ℝ) (z : ℝ) :
    propImpLower f xL yU z =
      sInf ((fun theta ↦ f (xL (z * Real.sin theta)) (yU (z * Real.cos theta))) ''
        Set.Icc 0 (Real.pi / 2)) := by unfold propImpLower; rfl

/-- Upper endpoint of Newcombe's Propagating Imprecision (PropImp) interval. -/
def propImpUpper (f : ℝ → ℝ → ℝ) (xU yL : ℝ → ℝ) (z : ℝ) : ℝ :=
  sSup ((fun theta ↦ f (xU (z * Real.sin theta)) (yL (z * Real.cos theta))) ''
    Set.Icc 0 (Real.pi / 2))

lemma propImpUpper_def (f : ℝ → ℝ → ℝ) (xU yL : ℝ → ℝ) (z : ℝ) :
    propImpUpper f xU yL z =
      sSup ((fun theta ↦ f (xU (z * Real.sin theta)) (yL (z * Real.cos theta))) ''
        Set.Icc 0 (Real.pi / 2)) := by unfold propImpUpper; rfl

/-- Newcombe's Propagating Imprecision (PropImp) confidence interval `[L, U]`. -/
def propImpInterval (f : ℝ → ℝ → ℝ) (xL xU yL yU : ℝ → ℝ) (z : ℝ) : Set ℝ :=
  Set.Icc (propImpLower f xL yU z) (propImpUpper f xU yL z)

lemma propImpInterval_def (f : ℝ → ℝ → ℝ) (xL xU yL yU : ℝ → ℝ) (z : ℝ) :
    propImpInterval f xL xU yL yU z =
      Set.Icc (propImpLower f xL yU z) (propImpUpper f xU yL z) := by unfold propImpInterval; rfl

/-- Critical-value circle identity $(z \sin \theta)^2 + (z \cos \theta)^2 = z^2$. -/
theorem z_sin_sq_add_z_cos_sq (z theta : ℝ) :
    (z * Real.sin theta) ^ 2 + (z * Real.cos theta) ^ 2 = z ^ 2 := by
  calc (z * Real.sin theta) ^ 2 + (z * Real.cos theta) ^ 2
      = z ^ 2 * (Real.sin theta ^ 2 + Real.cos theta ^ 2) := by ring
    _ = z ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
    _ = z ^ 2 := mul_one _

section PropImpProperties

variable {f : ℝ → ℝ → ℝ} {xL xU yL yU : ℝ → ℝ} {z : ℝ}

/-- For any $\theta \in [0, \pi/2]$, `propImpInterval` contains the interval at
$(z \sin \theta, z \cos \theta)$. -/
theorem propImpInterval_contains_at {theta : ℝ} (htheta : theta ∈ Set.Icc 0 (Real.pi / 2))
    (hbddL : BddBelow ((fun t ↦ f (xL (z * Real.sin t)) (yU (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2)))
    (hbddU : BddAbove ((fun t ↦ f (xU (z * Real.sin t)) (yL (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2))) :
    Set.Icc (f (xL (z * Real.sin theta)) (yU (z * Real.cos theta)))
      (f (xU (z * Real.sin theta)) (yL (z * Real.cos theta))) ⊆
      propImpInterval f xL xU yL yU z := by
  rw [propImpInterval_def, propImpLower_def, propImpUpper_def]
  exact Set.Icc_subset_Icc
    (csInf_le hbddL ⟨theta, htheta, rfl⟩) (le_csSup hbddU ⟨theta, htheta, rfl⟩)

/-- Ordering of PropImp endpoints: `propImpLower ≤ propImpUpper`. -/
theorem propImpLower_le_propImpUpper
    (hf₁ : ∀ a₁ a₂ b, a₁ ≤ a₂ → f a₁ b ≤ f a₂ b)
    (hf₂ : ∀ a b₁ b₂, b₁ ≤ b₂ → f a b₂ ≤ f a b₁)
    (hx : ∀ c, xL c ≤ xU c) (hy : ∀ c, yL c ≤ yU c)
    (hbddL : BddBelow ((fun t ↦ f (xL (z * Real.sin t)) (yU (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2)))
    (hbddU : BddAbove ((fun t ↦ f (xU (z * Real.sin t)) (yL (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2))) :
    propImpLower f xL yU z ≤ propImpUpper f xU yL z := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hsub := propImpInterval_contains_at h0 hbddL hbddU
  have hmid : f (xL (z * Real.sin 0)) (yU (z * Real.cos 0)) ≤
      f (xU (z * Real.sin 0)) (yL (z * Real.cos 0)) :=
    le_trans (hf₁ _ _ _ (hx _)) (hf₂ _ _ _ (hy _))
  have hmem := hsub (Set.left_mem_Icc.mpr hmid)
  rw [propImpInterval_def, Set.mem_Icc] at hmem
  exact le_trans hmem.1 hmem.2

/-- At $\theta = \pi / 4$, PropImp contains the $\alpha$-adjusted interval evaluated at critical
value $z / \sqrt{2}$. -/
theorem propImpInterval_contains_alphaAdj
    (hbddL : BddBelow ((fun t ↦ f (xL (z * Real.sin t)) (yU (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2)))
    (hbddU : BddAbove ((fun t ↦ f (xU (z * Real.sin t)) (yL (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2))) :
    Set.Icc (f (xL (z / Real.sqrt 2)) (yU (z / Real.sqrt 2)))
      (f (xU (z / Real.sqrt 2)) (yL (z / Real.sqrt 2))) ⊆
      propImpInterval f xL xU yL yU z := by
  have hpi4 : Real.pi / 4 ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hz : z * Real.sin (Real.pi / 4) = z / Real.sqrt 2 := by
    rw [Real.sin_pi_div_four, eq_div_iff hne]
    calc z * (Real.sqrt 2 / 2) * Real.sqrt 2
        = z * ((Real.sqrt 2 * Real.sqrt 2) / 2) := by ring
      _ = z := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hzc : z * Real.cos (Real.pi / 4) = z / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four, ← Real.sin_pi_div_four]; exact hz
  have hsub := propImpInterval_contains_at hpi4 hbddL hbddU
  rwa [hz, hzc] at hsub

/-- At $\theta = \pi / 2$, PropImp contains the fixed-$\widehat{\beta}$ interval evaluated at
$(z, 0)$. -/
theorem propImpInterval_contains_fixedBeta
    (hbddL : BddBelow ((fun t ↦ f (xL (z * Real.sin t)) (yU (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2)))
    (hbddU : BddAbove ((fun t ↦ f (xU (z * Real.sin t)) (yL (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2))) :
    Set.Icc (f (xL z) (yU 0)) (f (xU z) (yL 0)) ⊆ propImpInterval f xL xU yL yU z := by
  have hpi2 : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  simpa [Real.sin_pi_div_two, Real.cos_pi_div_two] using
    propImpInterval_contains_at hpi2 hbddL hbddU

/-- At $\theta = 0$, PropImp contains the fixed-$\widehat{\tau}$ interval evaluated at $(0, z)$. -/
theorem propImpInterval_contains_fixedTau
    (hbddL : BddBelow ((fun t ↦ f (xL (z * Real.sin t)) (yU (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2)))
    (hbddU : BddAbove ((fun t ↦ f (xU (z * Real.sin t)) (yL (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2))) :
    Set.Icc (f (xL 0) (yU z)) (f (xU 0) (yL z)) ⊆ propImpInterval f xL xU yL yU z := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  simpa [Real.sin_zero, Real.cos_zero] using propImpInterval_contains_at h0 hbddL hbddU

/-- Width dominance over the $\alpha$-adjusted, fixed-$\widehat{\beta}$, and
fixed-$\widehat{\tau}$ intervals. -/
theorem propImp_width_ge_alphaAdj
    (hnonempty : f (xL (z / Real.sqrt 2)) (yU (z / Real.sqrt 2)) ≤
      f (xU (z / Real.sqrt 2)) (yL (z / Real.sqrt 2)))
    (hbddL : BddBelow ((fun t ↦ f (xL (z * Real.sin t)) (yU (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2)))
    (hbddU : BddAbove ((fun t ↦ f (xU (z * Real.sin t)) (yL (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2))) :
    f (xU (z / Real.sqrt 2)) (yL (z / Real.sqrt 2)) -
        f (xL (z / Real.sqrt 2)) (yU (z / Real.sqrt 2)) ≤
      propImpUpper f xU yL z - propImpLower f xL yU z := by
  have hsub := propImpInterval_contains_alphaAdj hbddL hbddU
  rw [propImpInterval_def, Set.Icc_subset_Icc_iff hnonempty] at hsub; linarith

theorem propImp_width_ge_fixedBeta
    (hnonempty : f (xL z) (yU 0) ≤ f (xU z) (yL 0))
    (hbddL : BddBelow ((fun t ↦ f (xL (z * Real.sin t)) (yU (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2)))
    (hbddU : BddAbove ((fun t ↦ f (xU (z * Real.sin t)) (yL (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2))) :
    f (xU z) (yL 0) - f (xL z) (yU 0) ≤
      propImpUpper f xU yL z - propImpLower f xL yU z := by
  have hsub := propImpInterval_contains_fixedBeta hbddL hbddU
  rw [propImpInterval_def, Set.Icc_subset_Icc_iff hnonempty] at hsub; linarith

theorem propImp_width_ge_fixedTau
    (hnonempty : f (xL 0) (yU z) ≤ f (xU 0) (yL z))
    (hbddL : BddBelow ((fun t ↦ f (xL (z * Real.sin t)) (yU (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2)))
    (hbddU : BddAbove ((fun t ↦ f (xU (z * Real.sin t)) (yL (z * Real.cos t))) ''
      Set.Icc 0 (Real.pi / 2))) :
    f (xU 0) (yL z) - f (xL 0) (yU z) ≤
      propImpUpper f xU yL z - propImpLower f xL yU z := by
  have hsub := propImpInterval_contains_fixedTau hbddL hbddU
  rw [propImpInterval_def, Set.Icc_subset_Icc_iff hnonempty] at hsub; linarith

end PropImpProperties

end PropImpIntervals

section MoverRObstruction

/-- Whenever $[L_\beta, U_\beta]$ has endpoints of opposite sign ($L_\beta < 0 < U_\beta$), the
lower bound of the $|\beta|$ interval is $0$, obstructing ratio-based MOVER-R denominator
inversion. -/
theorem moverR_denominator_zero_of_straddle {Lbeta Ubeta : ℝ} (hL : Lbeta < 0) (hU : 0 < Ubeta) :
    (absIntervalBounds Lbeta Ubeta).1 = 0 := by
  rw [absIntervalBounds_def]; split_ifs <;> first | rfl | linarith

end MoverRObstruction

end Papers.arxiv_2009_10332
