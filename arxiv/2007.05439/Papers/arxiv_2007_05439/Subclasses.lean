module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Murugusundaramoorthy and Saurabh Porwal,
   "Univalent functions with positive coefficients involving Touchard polynomials",
   arXiv:2007.05439 (v1), https://arxiv.org/abs/2007.05439. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_05439.Basic

import PaperLib.Analysis.UnivalentFunctions.CloseToConvex

/-!
# Upper-Bounded Starlike and Convex Subclasses and Sharp Coefficient Criteria

Formalization of the Uralegaddi–Ganigi–Sarangi upper-bounded starlike and convex subclasses
$\mathcal{M}(\alpha)$, $\mathcal{N}(\alpha)$, $\mathcal{M}^*(\alpha)$, $\mathcal{N}^*(\alpha)$
and the generalized mixed subclasses $\mathcal{M}(\lambda, \alpha)$, $\mathcal{N}(\lambda, \alpha)$,
$\mathcal{M}^*(\lambda, \alpha)$, $\mathcal{N}^*(\lambda, \alpha)$ on `Metric.ball (0 : ℂ) 1`,
together with Alexander duality, $\lambda = 0$ specializations, the positive-coefficient
univalence criterion, and the sharp repaired necessary and sufficient coefficient inequalities.

## Main declarations

- `Papers.arxiv_2007_05439.IsUpperStarlike`, `Papers.arxiv_2007_05439.IsUpperConvex`,
  `Papers.arxiv_2007_05439.IsUpperStarlikePos`, `Papers.arxiv_2007_05439.IsUpperConvexPos`:
  upper-bounded starlike and convex classes $\mathcal{M}(\alpha)$, $\mathcal{N}(\alpha)$,
  $\mathcal{M}^*(\alpha)$, $\mathcal{N}^*(\alpha)$, Alexander duality
  `Papers.arxiv_2007_05439.isUpperConvex_iff_isUpperStarlike_mul_deriv`, and full predicate APIs.
- `Papers.arxiv_2007_05439.IsUpperStarlikeMixed`, `Papers.arxiv_2007_05439.IsUpperConvexMixed`,
  `Papers.arxiv_2007_05439.IsUpperStarlikeMixedPos`,
  `Papers.arxiv_2007_05439.IsUpperConvexMixedPos`: mixed univalent classes
  $\mathcal{M}(\lambda, \alpha)$, $\mathcal{N}(\lambda, \alpha)$,
  $\mathcal{M}^*(\lambda, \alpha)$, $\mathcal{N}^*(\lambda, \alpha)$, punctured-disc ratio
  characterization `Papers.arxiv_2007_05439.isUpperStarlikeMixed_iff_ne_zero`, and $\lambda = 0$
  specializations.
- `Papers.arxiv_2007_05439.IsPositiveCoeffAnalytic.isSchlicht_of_tsum_le_one`:
  positive-coefficient univalence criterion from $\sum_{n=2}^\infty n a_n \le 1$.
- `Papers.arxiv_2007_05439.IsUpperStarlikeMixedPos.tsum_le_of_le`,
  `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_iff_tsum_le`,
  `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_iff_tsum_norm_le`,
  `Papers.arxiv_2007_05439.isUpperStarlikePos_iff_tsum_le`: sharp coefficient characterization for
  $\mathcal{M}^*(\lambda, \alpha)$ on $1 < \alpha \le 4 / (3 + \lambda)$ and $\mathcal{M}^*(\alpha)$
  on $1 < \alpha \le 4 / 3$.
- `Papers.arxiv_2007_05439.IsUpperConvexMixedPos.tsum_le_of_le`,
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_iff_tsum_le`,
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_iff_tsum_norm_le`,
  `Papers.arxiv_2007_05439.isUpperConvexPos_iff_tsum_le`: sharp coefficient characterization for
  $\mathcal{N}^*(\lambda, \alpha)$ on $1 < \alpha \le (3 + \lambda) / (2(1 + \lambda))$ and
  $\mathcal{N}^*(\alpha)$ on $1 < \alpha \le 4 / 3$.

## Source correspondence

In `main.tex` (`arXiv:2007.05439v1`, Sections 1–2):

- Section 1, definitions of $\mathcal{M}(\alpha)$, $\mathcal{N}(\alpha)$, $\mathcal{M}^*(\alpha)$,
  $\mathcal{N}^*(\alpha)$: `Papers.arxiv_2007_05439.IsUpperStarlike`,
  `Papers.arxiv_2007_05439.IsUpperConvex`,
  `Papers.arxiv_2007_05439.isUpperConvex_iff_isUpperStarlike_mul_deriv`,
  `Papers.arxiv_2007_05439.IsUpperStarlikePos`, `Papers.arxiv_2007_05439.IsUpperConvexPos`.
- Section 1, Equations (1.7)–(1.8): `Papers.arxiv_2007_05439.IsUpperStarlikeMixed`,
  `Papers.arxiv_2007_05439.IsUpperConvexMixed`, `Papers.arxiv_2007_05439.IsUpperStarlikeMixedPos`,
  `Papers.arxiv_2007_05439.IsUpperConvexMixedPos`,
  `Papers.arxiv_2007_05439.isUpperStarlikeMixed_zero_iff`,
  `Papers.arxiv_2007_05439.isUpperConvexMixed_zero_iff`.
- Section 2, Lemma 2.1, Equation (2.9):
  `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_iff_tsum_le`,
  `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_iff_tsum_norm_le`,
  `Papers.arxiv_2007_05439.isUpperStarlikePos_iff_tsum_le`.
- Section 2, Lemma 2.2, Equation (2.10):
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_iff_tsum_le`,
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_iff_tsum_norm_le`,
  `Papers.arxiv_2007_05439.isUpperConvexPos_iff_tsum_le`.

## Formalization notes

In `arXiv:2007.05439v1`, Lemmas 2.1 and 2.2 state sufficiency of Equations (2.9) and (2.10) over
the entire range $1 < \alpha \le 4 / 3$ for all $0 \le \lambda < 1$. For $\lambda > 0$, the sharp
sufficiency threshold is $\alpha \le 4 / (3 + \lambda)$ for $\mathcal{M}^*(\lambda, \alpha)$ and
$\alpha \le (3 + \lambda) / (2(1 + \lambda))$ for $\mathcal{N}^*(\lambda, \alpha)$ (both of which
still cover $1 < \alpha \le 4 / 3$ at $\lambda = 0$). Above these thresholds (e.g., $\lambda = 1/3$,
$\alpha = 4/3$), quadratic polynomials $f(z) = z + a_2 z^2$ satisfying equality in the coefficient
inequality can fail univalence or have vanishing denominators in the defining quotient. The theorems
here formalize the sharp repaired thresholds alongside the valid $\lambda = 0$ specializations.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2007_05439

private lemma deriv_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

private lemma dslope_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, dslope_same, deriv_eqOn_of_eqOn_ball heq h0]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]

private lemma logDerivNormalized_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (logDerivNormalized f₁) (logDerivNormalized f₂) (Metric.ball 0 1) := fun z hz ↦ by
  have hd := dslope_eqOn_of_eqOn_ball heq
  rw [logDerivNormalized_def, logDerivNormalized_def, hd hz, deriv_eqOn_of_eqOn_ball hd hz]

private lemma dslope_id_eq : dslope (id : ℂ → ℂ) 0 = fun _ ↦ 1 := by
  ext z; by_cases hz : z = 0
  · subst hz; simp [dslope_same]
  · simp [dslope_of_ne, hz, slope_def_field]

/-! ### Uralegaddi–Ganigi–Sarangi classes $\mathcal{M}(\alpha)$, $\mathcal{N}(\alpha)$,
$\mathcal{M}^*(\alpha)$, $\mathcal{N}^*(\alpha)$ -/

section UralegaddiClasses

/-- The Uralegaddi–Ganigi–Sarangi class $\mathcal{M}(\alpha)$ of normalized analytic functions on
`Metric.ball (0 : ℂ) 1` with `dslope f 0 z ≠ 0` and `(logDerivNormalized f z).re < alpha`
throughout `Metric.ball (0 : ℂ) 1`. -/
def IsUpperStarlike (alpha : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < alpha

theorem isUpperStarlike_def {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlike alpha f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < alpha := Iff.rfl

@[simp, grind =]
theorem isUpperStarlike_iff {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlike alpha f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < alpha := Iff.rfl

/-- Projection to `Complex.IsNormalizedAnalytic`. -/
theorem IsUpperStarlike.isNormalizedAnalytic {alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlike alpha f) : IsNormalizedAnalytic f := hf.1
/-- Nonvanishing of `dslope f 0` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperStarlike.dslope_ne_zero {alpha : ℝ} {f : ℂ → ℂ} (hf : IsUpperStarlike alpha f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := hf.2.1 z hz
/-- Real-part upper bound `(logDerivNormalized f z).re < alpha` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperStarlike.re_logDerivNormalized_lt {alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlike alpha f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (logDerivNormalized f z).re < alpha := hf.2.2 z hz
/-- Membership in `Complex.IsUpperStarlike alpha` forces `1 < alpha` via evaluation at `0`. -/
theorem IsUpperStarlike.one_lt {alpha : ℝ} {f : ℂ → ℂ} (hf : IsUpperStarlike alpha f) :
    1 < alpha := by
  simpa [logDerivNormalized_zero] using hf.re_logDerivNormalized_lt (mem_ball_self one_pos)

/-- Punctured-disc quotient characterization of `Complex.IsUpperStarlike`. -/
theorem isUpperStarlike_iff_div {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlike alpha f ↔
      IsNormalizedAnalytic f ∧ 1 < alpha ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → (z * deriv f z / f z).re < alpha := by
  constructor
  · intro hf
    have hfne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 := fun z hz hz0 hfz ↦ by
      have hd := hf.dslope_ne_zero hz
      rw [hf.1.dslope_eq_div hz0, hfz, zero_div] at hd; exact hd rfl
    refine ⟨hf.1, hf.one_lt, hfne, fun z hz hz0 ↦ ?_⟩
    rw [← logDerivNormalized_eq_mul_deriv_div
      (hf.1.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hf.1.map_zero hz0
      (hfne z hz hz0)]
    exact hf.re_logDerivNormalized_lt hz
  · rintro ⟨hfA, halpha, hfne, hlt⟩
    have hdne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [hfA.dslope_zero]; exact one_ne_zero
      · rw [hfA.dslope_eq_div hz0]; exact div_ne_zero (hfne z hz hz0) hz0
    refine ⟨hfA, hdne, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simpa [logDerivNormalized_zero] using halpha
    · rw [logDerivNormalized_eq_mul_deriv_div
        (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hfA.map_zero hz0
        (hfne z hz hz0)]
      exact hlt z hz hz0

/-- Congruence of `Complex.IsUpperStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperStarlike.congr {alpha : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsUpperStarlike alpha f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUpperStarlike alpha f₂ :=
  ⟨hf.1.congr heq, fun z hz ↦ dslope_eqOn_of_eqOn_ball heq hz ▸ hf.2.1 z hz,
    fun z hz ↦ logDerivNormalized_eqOn_of_eqOn_ball heq hz ▸ hf.2.2 z hz⟩
/-- For `1 < alpha`, the identity map belongs to `Complex.IsUpperStarlike alpha`. -/
theorem isUpperStarlike_id {alpha : ℝ} (halpha : 1 < alpha) : IsUpperStarlike alpha id :=
  ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [dslope_id_eq]; exact one_ne_zero,
    fun _ _ ↦ by simpa [logDerivNormalized_def, dslope_id_eq] using halpha⟩
/-- Positive non-vacuity witness for `Complex.IsUpperStarlike alpha` when `1 < alpha`. -/
theorem exists_isUpperStarlike {alpha : ℝ} (halpha : 1 < alpha) :
    ∃ f : ℂ → ℂ, IsUpperStarlike alpha f := ⟨id, isUpperStarlike_id halpha⟩
/-- Negative witness: no constant function belongs to `Complex.IsUpperStarlike alpha`. -/
theorem not_isUpperStarlike_const (alpha : ℝ) (c : ℂ) : ¬ IsUpperStarlike alpha (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.1

/-- The Uralegaddi–Ganigi–Sarangi class $\mathcal{N}(\alpha)$ of normalized analytic functions on
`Metric.ball (0 : ℂ) 1` with nonvanishing derivative satisfying
`(1 + z * deriv (deriv f) z / deriv f z).re < alpha` on `Metric.ball (0 : ℂ) 1`. -/
def IsUpperConvex (alpha : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < alpha

theorem isUpperConvex_def {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperConvex alpha f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < alpha := Iff.rfl

@[simp, grind =]
theorem isUpperConvex_iff {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperConvex alpha f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < alpha := Iff.rfl

/-- Projection to `Complex.IsNormalizedAnalytic`. -/
theorem IsUpperConvex.isNormalizedAnalytic {alpha : ℝ} {f : ℂ → ℂ} (hf : IsUpperConvex alpha f) :
    IsNormalizedAnalytic f := hf.1
/-- Nonvanishing of `deriv f` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperConvex.deriv_ne_zero {alpha : ℝ} {f : ℂ → ℂ} (hf : IsUpperConvex alpha f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2.1 z hz
/-- Real-part upper bound `(1 + z * f''(z) / f'(z)).re < alpha` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperConvex.re_one_add_mul_deriv_div_lt {alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvex alpha f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z * deriv (deriv f) z / deriv f z).re < alpha := hf.2.2 z hz
/-- Membership in `Complex.IsUpperConvex alpha` forces `1 < alpha` via evaluation at `0`. -/
theorem IsUpperConvex.one_lt {alpha : ℝ} {f : ℂ → ℂ} (hf : IsUpperConvex alpha f) : 1 < alpha := by
  simpa using hf.re_one_add_mul_deriv_div_lt (mem_ball_self one_pos)
/-- Congruence of `Complex.IsUpperConvex` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperConvex.congr {alpha : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsUpperConvex alpha f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUpperConvex alpha f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq
  have hd2 := deriv_eqOn_of_eqOn_ball hd1
  exact ⟨hf.1.congr heq, fun z hz ↦ by rw [← hd1 hz]; exact hf.2.1 z hz,
    fun z hz ↦ by rw [← hd1 hz, ← hd2 hz]; exact hf.2.2 z hz⟩
/-- For `1 < alpha`, the identity map belongs to `Complex.IsUpperConvex alpha`. -/
theorem isUpperConvex_id {alpha : ℝ} (halpha : 1 < alpha) : IsUpperConvex alpha id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd]; exact one_ne_zero,
    fun _ _ ↦ by rw [hd, deriv_const]; simpa using halpha⟩
/-- Positive non-vacuity witness for `Complex.IsUpperConvex alpha` when `1 < alpha`. -/
theorem exists_isUpperConvex {alpha : ℝ} (halpha : 1 < alpha) :
    ∃ f : ℂ → ℂ, IsUpperConvex alpha f := ⟨id, isUpperConvex_id halpha⟩
/-- Negative witness: no constant function belongs to `Complex.IsUpperConvex alpha`. -/
theorem not_isUpperConvex_const (alpha : ℝ) (c : ℂ) : ¬ IsUpperConvex alpha (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.1

private lemma mul_deriv_isNormalizedAnalytic_and_logDeriv {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (fun z ↦ z * deriv f z) ∧
      (∀ z : ℂ, dslope (fun w ↦ w * deriv f w) 0 z = deriv f z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized (fun w ↦ w * deriv f w) z = 1 + z * deriv (deriv f) z / deriv f z := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_at0 : HasDerivAt g (deriv f 0) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul
      (hf1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hg_norm : IsNormalizedAnalytic g :=
    isNormalizedAnalytic_iff.mpr
      ⟨differentiableOn_id.mul hf1, by simp [g], hg_at0.deriv.trans hf.deriv_zero⟩
  have hdslope : ∀ z : ℂ, dslope g 0 z = deriv f z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hg_at0.deriv]
    · rw [dslope_of_ne _ hz0, slope_def_field, show g 0 = 0 by simp [g], sub_zero, sub_zero,
        mul_div_cancel_left₀ _ hz0]
  exact ⟨hg_norm, hdslope, fun z _ ↦ by
    rw [logDerivNormalized_def, show dslope g 0 = deriv f from funext hdslope]⟩

/-- **Alexander duality for upper-bounded subclasses.** A function `f` belongs to
`Complex.IsUpperConvex alpha` if and only if `f ∈ Complex.IsNormalizedAnalytic` and
`z ↦ z * deriv f z` belongs to `Complex.IsUpperStarlike alpha`. -/
theorem isUpperConvex_iff_isUpperStarlike_mul_deriv {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperConvex alpha f ↔
      IsNormalizedAnalytic f ∧ IsUpperStarlike alpha (fun z ↦ z * deriv f z) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hfA, hg⟩ ↦ ?_⟩
  · obtain ⟨hg_norm, hdslope, hlog⟩ := mul_deriv_isNormalizedAnalytic_and_logDeriv hf.1
    exact ⟨hf.1, hg_norm, fun z hz ↦ by rw [hdslope z]; exact hf.deriv_ne_zero hz,
      fun z hz ↦ by rw [hlog z hz]; exact hf.re_one_add_mul_deriv_div_lt hz⟩
  · obtain ⟨_, hdslope, hlog⟩ := mul_deriv_isNormalizedAnalytic_and_logDeriv hfA
    exact ⟨hfA, fun z hz ↦ by rw [← hdslope z]; exact hg.dslope_ne_zero hz,
      fun z hz ↦ by rw [← hlog z hz]; exact hg.re_logDerivNormalized_lt hz⟩

/-- The positive-coefficient subclass $\mathcal{M}^*(\alpha) = \mathcal{M}(\alpha) \cap
\mathcal{V}$. -/
def IsUpperStarlikePos (alpha : ℝ) (f : ℂ → ℂ) : Prop :=
  IsUpperStarlike alpha f ∧ IsPositiveCoeffAnalytic f

theorem isUpperStarlikePos_def {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikePos alpha f ↔ IsUpperStarlike alpha f ∧ IsPositiveCoeffAnalytic f := Iff.rfl

@[simp, grind =]
theorem isUpperStarlikePos_iff {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikePos alpha f ↔ IsUpperStarlike alpha f ∧ IsPositiveCoeffAnalytic f := Iff.rfl

/-- Projection to `Complex.IsUpperStarlike`. -/
theorem IsUpperStarlikePos.isUpperStarlike {alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikePos alpha f) : IsUpperStarlike alpha f := hf.1
/-- Projection to `Complex.IsPositiveCoeffAnalytic`. -/
theorem IsUpperStarlikePos.isPositiveCoeffAnalytic {alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikePos alpha f) : IsPositiveCoeffAnalytic f := hf.2
/-- Membership in `Complex.IsUpperStarlikePos alpha` forces `1 < alpha`. -/
theorem IsUpperStarlikePos.one_lt {alpha : ℝ} {f : ℂ → ℂ} (hf : IsUpperStarlikePos alpha f) :
    1 < alpha := hf.1.one_lt
/-- Congruence of `Complex.IsUpperStarlikePos` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperStarlikePos.congr {alpha : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsUpperStarlikePos alpha f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUpperStarlikePos alpha f₂ :=
  ⟨hf.1.congr heq, hf.2.congr heq⟩
/-- For `1 < alpha`, the identity map belongs to `Complex.IsUpperStarlikePos alpha`. -/
theorem isUpperStarlikePos_id {alpha : ℝ} (halpha : 1 < alpha) : IsUpperStarlikePos alpha id :=
  ⟨isUpperStarlike_id halpha, isPositiveCoeffAnalytic_id⟩

/-- The positive-coefficient subclass $\mathcal{N}^*(\alpha) = \mathcal{N}(\alpha) \cap
\mathcal{V}$. -/
def IsUpperConvexPos (alpha : ℝ) (f : ℂ → ℂ) : Prop :=
  IsUpperConvex alpha f ∧ IsPositiveCoeffAnalytic f

theorem isUpperConvexPos_def {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexPos alpha f ↔ IsUpperConvex alpha f ∧ IsPositiveCoeffAnalytic f := Iff.rfl

@[simp, grind =]
theorem isUpperConvexPos_iff {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexPos alpha f ↔ IsUpperConvex alpha f ∧ IsPositiveCoeffAnalytic f := Iff.rfl

/-- Projection to `Complex.IsUpperConvex`. -/
theorem IsUpperConvexPos.isUpperConvex {alpha : ℝ} {f : ℂ → ℂ} (hf : IsUpperConvexPos alpha f) :
    IsUpperConvex alpha f := hf.1
/-- Projection to `Complex.IsPositiveCoeffAnalytic`. -/
theorem IsUpperConvexPos.isPositiveCoeffAnalytic {alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexPos alpha f) : IsPositiveCoeffAnalytic f := hf.2
/-- Membership in `Complex.IsUpperConvexPos alpha` forces `1 < alpha`. -/
theorem IsUpperConvexPos.one_lt {alpha : ℝ} {f : ℂ → ℂ} (hf : IsUpperConvexPos alpha f) :
    1 < alpha := hf.1.one_lt
/-- Congruence of `Complex.IsUpperConvexPos` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperConvexPos.congr {alpha : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsUpperConvexPos alpha f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUpperConvexPos alpha f₂ :=
  ⟨hf.1.congr heq, hf.2.congr heq⟩
/-- For `1 < alpha`, the identity map belongs to `Complex.IsUpperConvexPos alpha`. -/
theorem isUpperConvexPos_id {alpha : ℝ} (halpha : 1 < alpha) : IsUpperConvexPos alpha id :=
  ⟨isUpperConvex_id halpha, isPositiveCoeffAnalytic_id⟩

end UralegaddiClasses

/-! ### Mixed univalent subclasses $\mathcal{M}(\lambda, \alpha)$, $\mathcal{N}(\lambda, \alpha)$,
$\mathcal{M}^*(\lambda, \alpha)$, $\mathcal{N}^*(\lambda, \alpha)$ -/

section MixedSubclasses

/-- The mixed upper-bounded starlike univalent class $\mathcal{M}(\lambda, \alpha)$:
functions `f ∈ Complex.IsSchlicht` such that `(1 - λ) * dslope f 0 z + λ * deriv f z ≠ 0` and
`Re(deriv f z / ((1 - λ) * dslope f 0 z + λ * deriv f z)) < alpha` throughout
`Metric.ball (0 : ℂ) 1`. Using `dslope f 0 z` removes the trivial common factor `z` at `0` so the
quotient evaluates cleanly to `1` at `0` and equals
`z * deriv f z / ((1 - λ) * f z + λ * z * deriv f z)` on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
def IsUpperStarlikeMixed (lam alpha : ℝ) (f : ℂ → ℂ) : Prop :=
  IsSchlicht f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (deriv f z / (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z)).re < alpha

theorem isUpperStarlikeMixed_def {lam alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikeMixed lam alpha f ↔
      IsSchlicht f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          ((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (deriv f z / (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z)).re <
            alpha := Iff.rfl

@[simp, grind =]
theorem isUpperStarlikeMixed_iff {lam alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikeMixed lam alpha f ↔
      IsSchlicht f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          ((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (deriv f z / (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z)).re <
            alpha := Iff.rfl

/-- Projection to `Complex.IsSchlicht`. -/
theorem IsUpperStarlikeMixed.isSchlicht {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeMixed lam alpha f) : IsSchlicht f := hf.1
/-- Nonvanishing of the mixed denominator on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperStarlikeMixed.denom_ne_zero {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeMixed lam alpha f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z ≠ 0 := hf.2.1 z hz
/-- Real-part upper bound on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperStarlikeMixed.re_div_lt {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeMixed lam alpha f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (deriv f z / (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z)).re < alpha :=
  hf.2.2 z hz
/-- Membership in `Complex.IsUpperStarlikeMixed lam alpha` forces `1 < alpha`. -/
theorem IsUpperStarlikeMixed.one_lt {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeMixed lam alpha f) : 1 < alpha := by
  have h0 := hf.re_div_lt (mem_ball_self one_pos)
  have hd : ((1 - lam : ℝ) : ℂ) * dslope f 0 0 + (lam : ℂ) * deriv f 0 = 1 := by
    rw [hf.1.isNormalizedAnalytic.dslope_zero, hf.1.deriv_zero]; push_cast; ring
  rw [hd, hf.1.deriv_zero, div_one, one_re] at h0; exact h0

/-- Punctured-disc equivalence for `Complex.IsUpperStarlikeMixed`. -/
theorem isUpperStarlikeMixed_iff_ne_zero {lam alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikeMixed lam alpha f ↔
      IsSchlicht f ∧ 1 < alpha ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
          ((1 - lam : ℝ) : ℂ) * f z + (lam : ℂ) * z * deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
          (z * deriv f z / (((1 - lam : ℝ) : ℂ) * f z + (lam : ℂ) * z * deriv f z)).re <
            alpha := by
  have hden_mul : ∀ {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ},
      ((1 - lam : ℝ) : ℂ) * f z + (lam : ℂ) * z * deriv f z =
        z * (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z) := fun hf z ↦ by
    rw [hf.isNormalizedAnalytic.eq_mul_dslope z]; ring
  constructor
  · intro hf
    refine ⟨hf.1, hf.one_lt, fun z hz hz0 ↦ ?_, fun z hz hz0 ↦ ?_⟩
    · rw [hden_mul hf.1]; exact mul_ne_zero hz0 (hf.denom_ne_zero hz)
    · rw [hden_mul hf.1, mul_div_mul_left _ _ hz0]; exact hf.re_div_lt hz
  · rintro ⟨hfS, halpha, hne, hlt⟩
    have h1 : ((1 - lam : ℝ) : ℂ) * 1 + (lam : ℂ) * 1 = 1 := by push_cast; ring
    refine ⟨hfS, fun z hz h0 ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases hz0 : z = 0
      · subst hz0; rw [hfS.isNormalizedAnalytic.dslope_zero, hfS.deriv_zero, h1] at h0
        exact one_ne_zero h0
      · exact hne z hz hz0 (by rw [hden_mul hfS, h0, mul_zero])
    · by_cases hz0 : z = 0
      · subst hz0; rw [hfS.isNormalizedAnalytic.dslope_zero, hfS.deriv_zero, h1, div_one, one_re]
        exact halpha
      · rw [← mul_div_mul_left _ _ hz0, ← hden_mul hfS]; exact hlt z hz hz0

/-- Congruence of `Complex.IsUpperStarlikeMixed` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperStarlikeMixed.congr {lam alpha : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsUpperStarlikeMixed lam alpha f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsUpperStarlikeMixed lam alpha f₂ := by
  have hd := deriv_eqOn_of_eqOn_ball heq
  have hds := dslope_eqOn_of_eqOn_ball heq
  exact ⟨hf.1.congr heq, fun z hz ↦ by rw [← hds hz, ← hd hz]; exact hf.2.1 z hz,
    fun z hz ↦ by rw [← hds hz, ← hd hz]; exact hf.2.2 z hz⟩
/-- For `1 < alpha`, the identity map belongs to `Complex.IsUpperStarlikeMixed lam alpha`. -/
theorem isUpperStarlikeMixed_id (lam : ℝ) {alpha : ℝ} (halpha : 1 < alpha) :
    IsUpperStarlikeMixed lam alpha id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  have h1 : ((1 - lam : ℝ) : ℂ) * 1 + (lam : ℂ) * 1 = 1 := by push_cast; ring
  exact ⟨isSchlicht_id, fun _ _ ↦ by rw [hd, dslope_id_eq, h1]; exact one_ne_zero,
    fun _ _ ↦ by rw [hd, dslope_id_eq, h1, div_one, one_re]; exact halpha⟩
/-- Positive non-vacuity witness for `Complex.IsUpperStarlikeMixed lam alpha` when `1 < alpha`. -/
theorem exists_isUpperStarlikeMixed (lam : ℝ) {alpha : ℝ} (halpha : 1 < alpha) :
    ∃ f : ℂ → ℂ, IsUpperStarlikeMixed lam alpha f := ⟨id, isUpperStarlikeMixed_id lam halpha⟩
/-- Negative witness: no constant function belongs to `Complex.IsUpperStarlikeMixed lam alpha`. -/
theorem not_isUpperStarlikeMixed_const (lam alpha : ℝ) (c : ℂ) :
    ¬ IsUpperStarlikeMixed lam alpha (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.1.isNormalizedAnalytic

/-- Specialization at `λ = 0`: `IsUpperStarlikeMixed 0 alpha f` holds if and only if
`IsSchlicht f ∧ IsUpperStarlike alpha f`. -/
theorem isUpperStarlikeMixed_zero_iff {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikeMixed 0 alpha f ↔ IsSchlicht f ∧ IsUpperStarlike alpha f := by
  constructor
  · intro hf
    have hfA := hf.1.isNormalizedAnalytic
    have hdne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
      simpa [ofReal_zero, zero_mul, sub_zero, one_mul, add_zero] using hf.denom_ne_zero hz
    refine ⟨hf.1, hfA, hdne, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simpa [logDerivNormalized_zero] using hf.one_lt
    · have hfz : f z ≠ 0 := fun h0 ↦ by
        have hd := hdne z hz; rw [hfA.dslope_eq_div hz0, h0, zero_div] at hd; exact hd rfl
      rw [logDerivNormalized_eq_mul_deriv_div
        (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hfA.map_zero hz0 hfz,
        hfA.eq_mul_dslope z, mul_div_mul_left _ _ hz0]
      simpa using hf.re_div_lt hz
  · rintro ⟨hfS, hfU⟩
    have hfA := hfS.isNormalizedAnalytic
    refine ⟨hfS, fun z hz ↦ by simpa using hfU.dslope_ne_zero hz, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0; simpa [hfA.dslope_zero, hfS.deriv_zero] using hfU.one_lt
    · have hfz : f z ≠ 0 := fun h0 ↦ by
        have hd := hfU.dslope_ne_zero hz
        rw [hfA.dslope_eq_div hz0, h0, zero_div] at hd; exact hd rfl
      have hlog := hfU.re_logDerivNormalized_lt hz
      rw [logDerivNormalized_eq_mul_deriv_div
        (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)) hfA.map_zero hz0 hfz,
        hfA.eq_mul_dslope z, mul_div_mul_left _ _ hz0] at hlog
      simpa using hlog

/-- The mixed upper-bounded convex univalent class $\mathcal{N}(\lambda, \alpha)$:
functions `f ∈ Complex.IsSchlicht` such that `deriv f z + λ * z * deriv (deriv f) z ≠ 0` and
`Re((deriv f z + z * deriv (deriv f) z) / (deriv f z + λ * z * deriv (deriv f) z)) < alpha`
throughout `Metric.ball (0 : ℂ) 1`. -/
def IsUpperConvexMixed (lam alpha : ℝ) (f : ℂ → ℂ) : Prop :=
  IsSchlicht f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + (lam : ℂ) * z * deriv (deriv f) z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((deriv f z + z * deriv (deriv f) z) /
        (deriv f z + (lam : ℂ) * z * deriv (deriv f) z)).re < alpha

theorem isUpperConvexMixed_def {lam alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexMixed lam alpha f ↔
      IsSchlicht f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + (lam : ℂ) * z * deriv (deriv f) z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ((deriv f z + z * deriv (deriv f) z) /
            (deriv f z + (lam : ℂ) * z * deriv (deriv f) z)).re < alpha := Iff.rfl

@[simp, grind =]
theorem isUpperConvexMixed_iff {lam alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexMixed lam alpha f ↔
      IsSchlicht f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + (lam : ℂ) * z * deriv (deriv f) z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ((deriv f z + z * deriv (deriv f) z) /
            (deriv f z + (lam : ℂ) * z * deriv (deriv f) z)).re < alpha := Iff.rfl

/-- Projection to `Complex.IsSchlicht`. -/
theorem IsUpperConvexMixed.isSchlicht {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexMixed lam alpha f) : IsSchlicht f := hf.1
/-- Nonvanishing of the mixed denominator on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperConvexMixed.denom_ne_zero {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexMixed lam alpha f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z + (lam : ℂ) * z * deriv (deriv f) z ≠ 0 := hf.2.1 z hz
/-- Mixed second-order real-part upper bound on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperConvexMixed.re_div_lt {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexMixed lam alpha f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((deriv f z + z * deriv (deriv f) z) /
      (deriv f z + (lam : ℂ) * z * deriv (deriv f) z)).re < alpha := hf.2.2 z hz
/-- Membership in `Complex.IsUpperConvexMixed lam alpha` forces `1 < alpha`. -/
theorem IsUpperConvexMixed.one_lt {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexMixed lam alpha f) : 1 < alpha := by
  simpa [hf.1.deriv_zero] using hf.re_div_lt (mem_ball_self one_pos)
/-- Congruence of `Complex.IsUpperConvexMixed` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperConvexMixed.congr {lam alpha : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsUpperConvexMixed lam alpha f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsUpperConvexMixed lam alpha f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq
  have hd2 := deriv_eqOn_of_eqOn_ball hd1
  exact ⟨hf.1.congr heq, fun z hz ↦ by rw [← hd1 hz, ← hd2 hz]; exact hf.2.1 z hz,
    fun z hz ↦ by rw [← hd1 hz, ← hd2 hz]; exact hf.2.2 z hz⟩
/-- For `1 < alpha`, the identity map belongs to `Complex.IsUpperConvexMixed lam alpha`. -/
theorem isUpperConvexMixed_id (lam : ℝ) {alpha : ℝ} (halpha : 1 < alpha) :
    IsUpperConvexMixed lam alpha id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨isSchlicht_id, fun _ _ ↦ by rw [hd, deriv_const]; norm_num,
    fun _ _ ↦ by rw [hd, deriv_const]; simpa using halpha⟩
/-- Positive non-vacuity witness for `Complex.IsUpperConvexMixed lam alpha` when `1 < alpha`. -/
theorem exists_isUpperConvexMixed (lam : ℝ) {alpha : ℝ} (halpha : 1 < alpha) :
    ∃ f : ℂ → ℂ, IsUpperConvexMixed lam alpha f := ⟨id, isUpperConvexMixed_id lam halpha⟩
/-- Negative witness: no constant function belongs to `Complex.IsUpperConvexMixed lam alpha`. -/
theorem not_isUpperConvexMixed_const (lam alpha : ℝ) (c : ℂ) :
    ¬ IsUpperConvexMixed lam alpha (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.1.isNormalizedAnalytic

/-- Specialization at `λ = 0`: `IsUpperConvexMixed 0 alpha f` holds if and only if
`IsSchlicht f ∧ IsUpperConvex alpha f`. -/
theorem isUpperConvexMixed_zero_iff {alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexMixed 0 alpha f ↔ IsSchlicht f ∧ IsUpperConvex alpha f := by
  constructor
  · intro hf
    refine ⟨hf.1, hf.1.isNormalizedAnalytic, fun z hz ↦ by simpa using hf.denom_ne_zero hz,
      fun z hz ↦ ?_⟩
    have hne : deriv f z ≠ 0 := by simpa using hf.denom_ne_zero hz
    have hlt := hf.re_div_lt hz
    simp only [ofReal_zero, zero_mul, add_zero] at hlt
    rw [add_div, div_self hne] at hlt
    exact hlt
  · rintro ⟨hfS, hfC⟩
    refine ⟨hfS, fun z hz ↦ by simpa using hfC.deriv_ne_zero hz, fun z hz ↦ ?_⟩
    have hne := hfC.deriv_ne_zero hz
    have hlt := hfC.re_one_add_mul_deriv_div_lt hz
    simp only [ofReal_zero, zero_mul, add_zero]
    rw [add_div, div_self hne]
    exact hlt

/-- The positive-coefficient mixed starlike subclass
$\mathcal{M}^*(\lambda, \alpha) = \mathcal{M}(\lambda, \alpha) \cap \mathcal{V}$. -/
def IsUpperStarlikeMixedPos (lam alpha : ℝ) (f : ℂ → ℂ) : Prop :=
  IsUpperStarlikeMixed lam alpha f ∧ IsPositiveCoeffAnalytic f

theorem isUpperStarlikeMixedPos_def {lam alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikeMixedPos lam alpha f ↔
      IsUpperStarlikeMixed lam alpha f ∧ IsPositiveCoeffAnalytic f := Iff.rfl

@[simp, grind =]
theorem isUpperStarlikeMixedPos_iff {lam alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikeMixedPos lam alpha f ↔
      IsUpperStarlikeMixed lam alpha f ∧ IsPositiveCoeffAnalytic f := Iff.rfl

/-- Projection to `Complex.IsUpperStarlikeMixed`. -/
theorem IsUpperStarlikeMixedPos.isUpperStarlikeMixed {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeMixedPos lam alpha f) : IsUpperStarlikeMixed lam alpha f := hf.1
/-- Projection to `Complex.IsPositiveCoeffAnalytic`. -/
theorem IsUpperStarlikeMixedPos.isPositiveCoeffAnalytic {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeMixedPos lam alpha f) : IsPositiveCoeffAnalytic f := hf.2
/-- Every `f ∈ Complex.IsUpperStarlikeMixedPos lam alpha` belongs to `Complex.IsSchlicht`. -/
theorem IsUpperStarlikeMixedPos.isSchlicht {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeMixedPos lam alpha f) : IsSchlicht f := hf.1.isSchlicht
/-- Membership in `Complex.IsUpperStarlikeMixedPos lam alpha` forces `1 < alpha`. -/
theorem IsUpperStarlikeMixedPos.one_lt {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeMixedPos lam alpha f) : 1 < alpha := hf.1.one_lt
/-- Congruence of `Complex.IsUpperStarlikeMixedPos` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperStarlikeMixedPos.congr {lam alpha : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsUpperStarlikeMixedPos lam alpha f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsUpperStarlikeMixedPos lam alpha f₂ := ⟨hf.1.congr heq, hf.2.congr heq⟩
/-- For `1 < alpha`, the identity map belongs to `Complex.IsUpperStarlikeMixedPos lam alpha`. -/
theorem isUpperStarlikeMixedPos_id (lam : ℝ) {alpha : ℝ} (halpha : 1 < alpha) :
    IsUpperStarlikeMixedPos lam alpha id :=
  ⟨isUpperStarlikeMixed_id lam halpha, isPositiveCoeffAnalytic_id⟩

/-- The positive-coefficient mixed convex subclass
$\mathcal{N}^*(\lambda, \alpha) = \mathcal{N}(\lambda, \alpha) \cap \mathcal{V}$. -/
def IsUpperConvexMixedPos (lam alpha : ℝ) (f : ℂ → ℂ) : Prop :=
  IsUpperConvexMixed lam alpha f ∧ IsPositiveCoeffAnalytic f

theorem isUpperConvexMixedPos_def {lam alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexMixedPos lam alpha f ↔
      IsUpperConvexMixed lam alpha f ∧ IsPositiveCoeffAnalytic f := Iff.rfl

@[simp, grind =]
theorem isUpperConvexMixedPos_iff {lam alpha : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexMixedPos lam alpha f ↔
      IsUpperConvexMixed lam alpha f ∧ IsPositiveCoeffAnalytic f := Iff.rfl

/-- Projection to `Complex.IsUpperConvexMixed`. -/
theorem IsUpperConvexMixedPos.isUpperConvexMixed {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexMixedPos lam alpha f) : IsUpperConvexMixed lam alpha f := hf.1
/-- Projection to `Complex.IsPositiveCoeffAnalytic`. -/
theorem IsUpperConvexMixedPos.isPositiveCoeffAnalytic {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexMixedPos lam alpha f) : IsPositiveCoeffAnalytic f := hf.2
/-- Every `f ∈ Complex.IsUpperConvexMixedPos lam alpha` belongs to `Complex.IsSchlicht`. -/
theorem IsUpperConvexMixedPos.isSchlicht {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexMixedPos lam alpha f) : IsSchlicht f := hf.1.isSchlicht
/-- Membership in `Complex.IsUpperConvexMixedPos lam alpha` forces `1 < alpha`. -/
theorem IsUpperConvexMixedPos.one_lt {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexMixedPos lam alpha f) : 1 < alpha := hf.1.one_lt
/-- Congruence of `Complex.IsUpperConvexMixedPos` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsUpperConvexMixedPos.congr {lam alpha : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsUpperConvexMixedPos lam alpha f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsUpperConvexMixedPos lam alpha f₂ := ⟨hf.1.congr heq, hf.2.congr heq⟩
/-- For `1 < alpha`, the identity map belongs to `Complex.IsUpperConvexMixedPos lam alpha`. -/
theorem isUpperConvexMixedPos_id (lam : ℝ) {alpha : ℝ} (halpha : 1 < alpha) :
    IsUpperConvexMixedPos lam alpha id :=
  ⟨isUpperConvexMixed_id lam halpha, isPositiveCoeffAnalytic_id⟩

end MixedSubclasses

/-! ### Power-series expansions and positive-coefficient univalence criterion -/

section PositiveCoeffSeries

/-- For `f ∈ Complex.IsPositiveCoeffAnalytic` and `2 ≤ n`, the norm of `taylorCoeffZero f n`
equals `(taylorCoeffZero f n).re`. -/
theorem IsPositiveCoeffAnalytic.norm_taylorCoeffZero_eq_re {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero f n‖ = (taylorCoeffZero f n).re := by
  nth_rw 1 [hf.taylorCoeffZero_eq_ofReal hn]
  rw [Complex.norm_real, Real.norm_of_nonneg (hf.taylorCoeffZero_re_nonneg hn)]

private lemma taylorCoeffZero_deriv_eq (f : ℂ → ℂ) (k : ℕ) :
    taylorCoeffZero (deriv f) k = ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  field_simp [show ((k + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]

private lemma taylorCoeffZero_deriv_deriv_eq (f : ℂ → ℂ) (k : ℕ) :
    taylorCoeffZero (deriv (deriv f)) k =
      ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * taylorCoeffZero f (k + 2) := by
  rw [taylorCoeffZero_deriv_eq (deriv f) k, taylorCoeffZero_deriv_eq f (k + 1)]; ring

private lemma IsPositiveCoeffAnalytic.hasSum_dslope_sub {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1))
      (dslope f 0 z - 1) := by
  by_cases hz0 : z = 0
  · subst hz0; rw [hf.isNormalizedAnalytic.dslope_zero, sub_self]; simp
  · have hsub := (hf.hasSum_sub hz).div_const z
    rw [sub_div, div_self hz0, ← hf.isNormalizedAnalytic.dslope_eq_div hz0] at hsub
    exact hsub.congr_fun fun k ↦ by field_simp [hz0]; ring

private lemma IsPositiveCoeffAnalytic.hasSum_deriv_sub {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℂ) * ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1))
      (deriv f z - 1) := by
  have hsum := hasSum_taylorCoeffZero_mul_pow
    (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball) hz
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  have hprefix : ∑ i ∈ Finset.range 1, taylorCoeffZero (deriv f) i * z ^ i = 1 := by
    simp [hf.isNormalizedAnalytic.deriv_zero]
  rw [hprefix] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  rw [taylorCoeffZero_deriv_eq f (k + 1), hf.taylorCoeffZero_eq_ofReal (by omega), ofReal_re]

private lemma IsPositiveCoeffAnalytic.hasSum_mul_deriv_deriv {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) *
      ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1)) (z * deriv (deriv f) z) := by
  have hdiff1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hsum := (hasSum_taylorCoeffZero_mul_pow (hdiff1.deriv isOpen_ball) hz).mul_left z
  refine hsum.congr_fun fun k ↦ ?_
  rw [taylorCoeffZero_deriv_deriv_eq f k, hf.taylorCoeffZero_eq_ofReal (by omega), ofReal_re,
    pow_succ']
  ring

private lemma IsPositiveCoeffAnalytic.eq_id_of_taylorCoeffZero_eq_zero {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) (hzero : ∀ k : ℕ, (taylorCoeffZero f (k + 2)).re = 0) :
    Set.EqOn f id (Metric.ball 0 1) := fun z hz ↦ by
  have h0 : HasSum (fun k : ℕ ↦ ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 2)) 0 := by
    simp [hzero]
  exact sub_eq_zero.mp ((hf.hasSum_sub hz).unique h0)

/-- **Positive-coefficient univalence criterion.** If `f ∈ Complex.IsPositiveCoeffAnalytic`
satisfies `Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (taylorCoeffZero f (k + 2)).re)` and
`∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (taylorCoeffZero f (k + 2)).re ≤ 1`, then `f` belongs to
`Complex.IsSchlicht`. -/
theorem IsPositiveCoeffAnalytic.isSchlicht_of_tsum_le_one {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f)
    (hsumm : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (taylorCoeffZero f (k + 2)).re))
    (hle : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (taylorCoeffZero f (k + 2)).re ≤ 1) :
    IsSchlicht f := by
  by_cases hall : ∀ k : ℕ, (taylorCoeffZero f (k + 2)).re = 0
  · exact isSchlicht_id.congr (hf.eq_id_of_taylorCoeffZero_eq_zero hall).symm
  push Not at hall
  obtain ⟨k₀, hk₀⟩ := hall
  have ha_nn : ∀ k : ℕ, 0 ≤ (taylorCoeffZero f (k + 2)).re :=
    fun k ↦ hf.taylorCoeffZero_re_nonneg (Nat.le_add_left 2 k)
  refine isSchlicht_of_norm_deriv_sub_one_lt_one hf.isNormalizedAnalytic fun z hz ↦ ?_
  by_cases hz0 : z = 0
  · subst hz0; simp [hf.isNormalizedAnalytic.deriv_zero]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsum_z := hf.hasSum_deriv_sub hz
  have hterm_norm : ∀ k : ℕ,
      ‖((k + 2 : ℕ) : ℂ) * ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1)‖ =
        ((k + 2 : ℕ) : ℝ) * (taylorCoeffZero f (k + 2)).re * ‖z‖ ^ (k + 1) := fun k ↦ by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (ha_nn k), norm_pow]
  have hsumm_norm : Summable (fun k : ℕ ↦
      ‖((k + 2 : ℕ) : ℂ) * ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [hterm_norm k]; exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (ha_nn k))
        (pow_le_one₀ (norm_nonneg z) hz1.le)) hsumm
  have hnorm_le : ‖deriv f z - 1‖ ≤
      ∑' k : ℕ, ‖((k + 2 : ℕ) : ℂ) * ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1)‖ := by
    rw [← hsum_z.tsum_eq]; exact norm_tsum_le_tsum_norm hsumm_norm
  have hlt_tsum :
      (∑' k : ℕ, ‖((k + 2 : ℕ) : ℂ) * ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1)‖) <
        ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (taylorCoeffZero f (k + 2)).re := by
    refine hsumm_norm.tsum_lt_tsum (i := k₀) (fun k ↦ ?_) ?_ hsumm
    · rw [hterm_norm k]; exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (ha_nn k))
        (pow_le_one₀ (norm_nonneg z) hz1.le)
    · rw [hterm_norm k₀]
      have hk₀_pos : 0 < ((k₀ + 2 : ℕ) : ℝ) * (taylorCoeffZero f (k₀ + 2)).re :=
        mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (lt_of_le_of_ne (ha_nn k₀) (Ne.symm hk₀))
      exact mul_lt_of_lt_one_right hk₀_pos (pow_lt_one₀ (norm_nonneg z) hz1 (Nat.succ_ne_zero k₀))
  exact hnorm_le.trans_lt (hlt_tsum.trans_le hle)

end PositiveCoeffSeries

/-! ### Abstract half-plane and positive-series criteria for Lemmas 2.1 and 2.2 -/

section AbstractCriteria

private lemma re_lt_iff_norm_sub_one_lt_norm_sub {w : ℂ} {alpha : ℝ} (halpha : 1 < alpha) :
    w.re < alpha ↔ ‖w - 1‖ < ‖w - ((2 * alpha - 1 : ℝ) : ℂ)‖ := by
  have hsq : ‖w - 1‖ < ‖w - ((2 * alpha - 1 : ℝ) : ℂ)‖ ↔
      normSq (w - 1) < normSq (w - ((2 * alpha - 1 : ℝ) : ℂ)) := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  rw [hsq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im, sub_zero]
  constructor <;> intro h <;> nlinarith

private lemma tsum_of_real_hasSum_eq (c : ℕ → ℝ) {w : ℂ} {r : ℝ}
    (hs : HasSum (fun k : ℕ ↦ (c k : ℂ) * ((r : ℂ) ^ (k + 1))) w) :
    Summable (fun k : ℕ ↦ c k * r ^ (k + 1)) ∧ w = ((∑' k : ℕ, c k * r ^ (k + 1) : ℝ) : ℂ) := by
  have hs_real : HasSum (fun k : ℕ ↦ ((c k * r ^ (k + 1) : ℝ) : ℂ)) w :=
    hs.congr_fun fun k ↦ by push_cast; ring
  have hre := Complex.reCLM.hasSum hs_real
  have him := Complex.imCLM.hasSum hs_real
  simp only [reCLM_apply, imCLM_apply, ofReal_re, ofReal_im] at hre him
  have h0 := him.unique (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0)
  exact ⟨hre.summable, Complex.ext hre.tsum_eq.symm (by simp [h0])⟩

private lemma radial_pos_series_le_of_hasSum {a u v : ℕ → ℝ} {alpha : ℝ}
    (ha : ∀ k : ℕ, 0 ≤ a k) (hv_nn : ∀ k : ℕ, 0 ≤ v k)
    (hcoeff_nn : ∀ k : ℕ, 0 ≤ u k - v k * alpha)
    (N D : ℂ → ℂ)
    (hN_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun k : ℕ ↦ (u k : ℂ) * (a k : ℂ) * (r : ℂ) ^ (k + 1)) (N (r : ℂ) - 1))
    (hD_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun k : ℕ ↦ (v k : ℂ) * (a k : ℂ) * (r : ℂ) ^ (k + 1)) (D (r : ℂ) - 1))
    (hlt : ∀ r ∈ Set.Ioo (0 : ℝ) 1, (N (r : ℂ) / D (r : ℂ)).re < alpha) :
    Summable (fun k : ℕ ↦ (u k - v k * alpha) * a k) ∧
      ∑' k : ℕ, (u k - v k * alpha) * a k ≤ alpha - 1 := by
  have hpartial_r : ∀ (M : ℕ) {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
      ∑ k ∈ Finset.range M, (u k - v k * alpha) * a k * r ^ (k + 1) ≤ alpha - 1 := by
    intro M r hr
    obtain ⟨hu, hNu⟩ := tsum_of_real_hasSum_eq (fun k ↦ u k * a k)
      ((hN_sum r hr).congr_fun fun k ↦ by push_cast; ring)
    obtain ⟨hv, hDv⟩ := tsum_of_real_hasSum_eq (fun k ↦ v k * a k)
      ((hD_sum r hr).congr_fun fun k ↦ by push_cast; ring)
    have hdv_nn : 0 ≤ ∑' k : ℕ, v k * a k * r ^ (k + 1) :=
      tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (hv_nn k) (ha k)) (pow_nonneg hr.1.le _)
    have hden_pos : 0 < 1 + ∑' k : ℕ, v k * a k * r ^ (k + 1) := by linarith
    have hN_eq : N (r : ℂ) = ((1 + ∑' k : ℕ, u k * a k * r ^ (k + 1) : ℝ) : ℂ) := by
      rw [ofReal_add, ofReal_one, ← hNu, add_sub_cancel]
    have hD_eq : D (r : ℂ) = ((1 + ∑' k : ℕ, v k * a k * r ^ (k + 1) : ℝ) : ℂ) := by
      rw [ofReal_add, ofReal_one, ← hDv, add_sub_cancel]
    have hfrac := hlt r hr
    rw [hN_eq, hD_eq, ← ofReal_div, ofReal_re] at hfrac
    have hmul : 1 + ∑' k : ℕ, u k * a k * r ^ (k + 1) <
        alpha * (1 + ∑' k : ℕ, v k * a k * r ^ (k + 1)) := (div_lt_iff₀ hden_pos).mp hfrac
    have hsub : ∑' k : ℕ, (u k - v k * alpha) * a k * r ^ (k + 1) < alpha - 1 := by
      have hcong : (fun k : ℕ ↦ (u k - v k * alpha) * a k * r ^ (k + 1)) =
          fun k : ℕ ↦ u k * a k * r ^ (k + 1) - alpha * (v k * a k * r ^ (k + 1)) := by
        ext k; ring
      rw [hcong, hu.tsum_sub (hv.mul_left alpha), tsum_mul_left]
      linarith
    have hsumm_diff : Summable (fun k : ℕ ↦ (u k - v k * alpha) * a k * r ^ (k + 1)) :=
      (hu.sub (hv.mul_left alpha)).congr fun k ↦ by ring
    exact (hsumm_diff.sum_le_tsum (Finset.range M) fun k _ ↦
      mul_nonneg (mul_nonneg (hcoeff_nn k) (ha k)) (pow_nonneg hr.1.le _)).trans hsub.le
  have hpartial : ∀ M : ℕ, ∑ k ∈ Finset.range M, (u k - v k * alpha) * a k ≤ alpha - 1 := by
    intro M
    have hcont : ContinuousAt
        (fun r : ℝ ↦ ∑ k ∈ Finset.range M, (u k - v k * alpha) * a k * r ^ (k + 1)) 1 := by
      fun_prop
    have hlim : Tendsto
        (fun r : ℝ ↦ ∑ k ∈ Finset.range M, (u k - v k * alpha) * a k * r ^ (k + 1))
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ Finset.range M, (u k - v k * alpha) * a k)) := by
      simpa using hcont.continuousWithinAt.tendsto (s := Set.Iio (1 : ℝ))
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
        ∑ k ∈ Finset.range M, (u k - v k * alpha) * a k * r ^ (k + 1) ≤ alpha - 1 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hpartial_r M hr
    exact le_of_tendsto hlim hev
  have hsumm : Summable (fun k : ℕ ↦ (u k - v k * alpha) * a k) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg (hcoeff_nn k) (ha k)) hpartial
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpartial⟩

private lemma tsum_div_le_one_of_le {c d : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ k : ℕ, 0 ≤ c k) (hd : Summable d) (hds : ∑' k : ℕ, d k ≤ δ)
    (hle : ∀ k : ℕ, δ * c k ≤ d k) : Summable c ∧ ∑' k : ℕ, c k ≤ 1 := by
  have hle' : ∀ k : ℕ, c k ≤ d k / δ := fun k ↦ (le_div_iff₀ hδ).mpr (by linarith [hle k])
  have hsc : Summable c := .of_nonneg_of_le hc hle' (hd.div_const δ)
  have hts := hsc.tsum_le_tsum hle' (hd.div_const δ)
  rw [tsum_div_const] at hts
  exact ⟨hsc, hts.trans ((div_le_one hδ).mpr hds)⟩

private lemma norm_sub_lt_of_pos_series {a u v : ℕ → ℝ} {alpha : ℝ} (halpha : 1 < alpha)
    (ha : ∀ k : ℕ, 0 ≤ a k)
    (hcoeff_pos : ∀ k : ℕ, 0 < u k - v k * alpha)
    (hv_nn : ∀ k : ℕ, 0 ≤ v k)
    (huv_nn : ∀ k : ℕ, 0 ≤ u k - v k)
    (hu2v_nn : ∀ k : ℕ, 0 ≤ u k - (2 * alpha - 1) * v k)
    (hsumm : Summable (fun k : ℕ ↦ (u k - v k * alpha) * a k))
    (hts_le : ∑' k : ℕ, (u k - v k * alpha) * a k ≤ alpha - 1)
    {N D : ℂ → ℂ}
    (hN_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (u k : ℂ) * (a k : ℂ) * z ^ (k + 1)) (N z - 1))
    (hD_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (v k : ℂ) * (a k : ℂ) * z ^ (k + 1)) (D z - 1))
    (hD_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, D z ≠ 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (N z / D z).re < alpha := by
  have hsumm_v : Summable (fun k : ℕ ↦ v k * a k) :=
    (tsum_div_le_one_of_le (sub_pos.mpr halpha) (fun k ↦ mul_nonneg (hv_nn k) (ha k)) hsumm
      hts_le fun k ↦ by
        have hk : (alpha - 1) * v k ≤ u k - v k * alpha := by linarith [hu2v_nn k]
        linarith [mul_le_mul_of_nonneg_right hk (ha k)]).1
  have hsumm_u : Summable (fun k : ℕ ↦ u k * a k) :=
    (hsumm.add (hsumm_v.mul_left alpha)).congr fun k ↦ by ring
  have hsumm_uv : Summable (fun k : ℕ ↦ (u k - v k) * a k) :=
    (hsumm_u.sub hsumm_v).congr fun k ↦ by ring
  have hsumm_u2v : Summable (fun k : ℕ ↦ (u k - (2 * alpha - 1) * v k) * a k) :=
    (hsumm_u.sub (hsumm_v.mul_left (2 * alpha - 1))).congr fun k ↦ by ring
  intro z hz
  by_cases hall : ∀ k : ℕ, a k = 0
  · have hN1 : N z = 1 := sub_eq_zero.mp ((hN_sum z hz).unique (by simp [hall]))
    have hD1 : D z = 1 := sub_eq_zero.mp ((hD_sum z hz).unique (by simp [hall]))
    rw [hN1, hD1, div_one, one_re]; exact halpha
  push Not at hall
  obtain ⟨k₀, hk₀⟩ := hall
  have hak₀ : 0 < a k₀ := lt_of_le_of_ne (ha k₀) (Ne.symm hk₀)
  by_cases hz0 : z = 0
  · subst hz0
    have hN1 : N 0 = 1 := sub_eq_zero.mp ((hN_sum 0 hz).unique (by simp))
    have hD1 : D 0 = 1 := sub_eq_zero.mp ((hD_sum 0 hz).unique (by simp))
    rw [hN1, hD1, div_one, one_re]; exact halpha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hNz_Dz : HasSum (fun k : ℕ ↦ ((u k - v k : ℝ) : ℂ) * (a k : ℂ) * z ^ (k + 1))
      (N z - D z) := by
    have hs := (hN_sum z hz).sub (hD_sum z hz)
    rw [show (N z - 1) - (D z - 1) = N z - D z by ring] at hs
    exact hs.congr_fun fun k ↦ by push_cast; ring
  have hNz_2Dz : HasSum
      (fun k : ℕ ↦ ((u k - (2 * alpha - 1) * v k : ℝ) : ℂ) * (a k : ℂ) * z ^ (k + 1))
      (N z - ((2 * alpha - 1 : ℝ) : ℂ) * D z + ((2 * alpha - 2 : ℝ) : ℂ)) := by
    have hs := (hN_sum z hz).sub ((hD_sum z hz).mul_left ((2 * alpha - 1 : ℝ) : ℂ))
    have hrhs : (N z - 1) - ((2 * alpha - 1 : ℝ) : ℂ) * (D z - 1) =
        N z - ((2 * alpha - 1 : ℝ) : ℂ) * D z + ((2 * alpha - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hrhs] at hs
    exact hs.congr_fun fun k ↦ by push_cast; ring
  have hnorm_L : ∀ k : ℕ, ‖((u k - v k : ℝ) : ℂ) * (a k : ℂ) * z ^ (k + 1)‖ =
      (u k - v k) * a k * ‖z‖ ^ (k + 1) := fun k ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (huv_nn k), Real.norm_of_nonneg (ha k), norm_pow]
  have hnorm_R : ∀ k : ℕ,
      ‖((u k - (2 * alpha - 1) * v k : ℝ) : ℂ) * (a k : ℂ) * z ^ (k + 1)‖ =
        (u k - (2 * alpha - 1) * v k) * a k * ‖z‖ ^ (k + 1) := fun k ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hu2v_nn k), Real.norm_of_nonneg (ha k), norm_pow]
  have hsumm_N : Summable (fun k : ℕ ↦ ‖((u k - v k : ℝ) : ℂ) * (a k : ℂ) * z ^ (k + 1)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [hnorm_L k]; exact mul_le_of_le_one_right (mul_nonneg (huv_nn k) (ha k))
        (pow_le_one₀ (norm_nonneg z) hz1.le)) hsumm_uv
  have hsumm_R : Summable (fun k : ℕ ↦
      ‖((u k - (2 * alpha - 1) * v k : ℝ) : ℂ) * (a k : ℂ) * z ^ (k + 1)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [hnorm_R k]; exact mul_le_of_le_one_right (mul_nonneg (hu2v_nn k) (ha k))
        (pow_le_one₀ (norm_nonneg z) hz1.le)) hsumm_u2v
  have hL_le : ‖N z - D z‖ ≤ ∑' k : ℕ, (u k - v k) * a k * ‖z‖ ^ (k + 1) := by
    rw [← hNz_Dz.tsum_eq]; exact (norm_tsum_le_tsum_norm hsumm_N).trans_eq (tsum_congr hnorm_L)
  have hR_tri : 2 * (alpha - 1) - ∑' k : ℕ, (u k - (2 * alpha - 1) * v k) * a k * ‖z‖ ^ (k + 1) ≤
      ‖N z - ((2 * alpha - 1 : ℝ) : ℂ) * D z‖ := by
    have htail : ‖N z - ((2 * alpha - 1 : ℝ) : ℂ) * D z + ((2 * alpha - 2 : ℝ) : ℂ)‖ ≤
        ∑' k : ℕ, (u k - (2 * alpha - 1) * v k) * a k * ‖z‖ ^ (k + 1) := by
      rw [← hNz_2Dz.tsum_eq]; exact (norm_tsum_le_tsum_norm hsumm_R).trans_eq (tsum_congr hnorm_R)
    have h2a : ‖((2 * alpha - 2 : ℝ) : ℂ)‖ = 2 * (alpha - 1) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; ring
    have hsub_rev := norm_sub_le (N z - ((2 * alpha - 1 : ℝ) : ℂ) * D z + ((2 * alpha - 2 : ℝ) : ℂ))
      (N z - ((2 * alpha - 1 : ℝ) : ℂ) * D z)
    rw [add_sub_cancel_left, h2a] at hsub_rev
    linarith
  have hsumm_L : Summable (fun k : ℕ ↦ (u k - v k) * a k * ‖z‖ ^ (k + 1)) :=
    hsumm_N.congr hnorm_L
  have hsumm_R' : Summable (fun k : ℕ ↦ (u k - (2 * alpha - 1) * v k) * a k * ‖z‖ ^ (k + 1)) :=
    hsumm_R.congr hnorm_R
  have hstrict :
      (∑' k : ℕ, 2 * ((u k - v k * alpha) * a k) * ‖z‖ ^ (k + 1)) <
        ∑' k : ℕ, 2 * ((u k - v k * alpha) * a k) := by
    refine (hsumm_L.add hsumm_R' |>.congr fun k ↦ by ring).tsum_lt_tsum (i := k₀)
      (fun k ↦ mul_le_of_le_one_right
        (mul_nonneg zero_le_two (mul_nonneg (hcoeff_pos k).le (ha k)))
        (pow_le_one₀ (norm_nonneg z) hz1.le))
      (mul_lt_of_lt_one_right (mul_pos two_pos (mul_pos (hcoeff_pos k₀) hak₀))
        (pow_lt_one₀ (norm_nonneg z) hz1 (Nat.succ_ne_zero k₀)))
      (hsumm.mul_left 2)
  have hsum_add :
      (∑' k : ℕ, (u k - v k) * a k * ‖z‖ ^ (k + 1)) +
        (∑' k : ℕ, (u k - (2 * alpha - 1) * v k) * a k * ‖z‖ ^ (k + 1)) < 2 * (alpha - 1) := by
    rw [← hsumm_L.tsum_add hsumm_R']
    have hcong : (fun k : ℕ ↦ (u k - v k) * a k * ‖z‖ ^ (k + 1) +
        (u k - (2 * alpha - 1) * v k) * a k * ‖z‖ ^ (k + 1)) =
        fun k : ℕ ↦ 2 * ((u k - v k * alpha) * a k) * ‖z‖ ^ (k + 1) := by ext k; ring
    rw [hcong]
    have hts2 : ∑' k : ℕ, 2 * ((u k - v k * alpha) * a k) ≤ 2 * (alpha - 1) := by
      rw [tsum_mul_left]; linarith
    exact hstrict.trans_le hts2
  have hnorm_lt : ‖N z - D z‖ < ‖N z - ((2 * alpha - 1 : ℝ) : ℂ) * D z‖ := by linarith
  have hDz : D z ≠ 0 := hD_ne z hz
  rw [re_lt_iff_norm_sub_one_lt_norm_sub halpha]
  have h1 : N z / D z - 1 = (N z - D z) / D z := by field_simp [hDz]
  have h2 : N z / D z - ((2 * alpha - 1 : ℝ) : ℂ) =
      (N z - ((2 * alpha - 1 : ℝ) : ℂ) * D z) / D z := by field_simp [hDz]
  rw [h1, h2, norm_div, norm_div]
  exact div_lt_div_of_pos_right hnorm_lt (norm_pos_iff.mpr hDz)

private lemma IsPositiveCoeffAnalytic.denom_ne_zero_of_tsum_le_one {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) {v : ℕ → ℝ} (hv_nn : ∀ k : ℕ, 0 ≤ v k)
    (hsumm_v : Summable (fun k : ℕ ↦ v k * (taylorCoeffZero f (k + 2)).re))
    (hle_v : ∑' k : ℕ, v k * (taylorCoeffZero f (k + 2)).re ≤ 1)
    {D : ℂ → ℂ}
    (hD_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (v k : ℂ) * ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1))
        (D z - 1)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, D z ≠ 0 := by
  intro z hz hD0
  have ha_nn : ∀ k : ℕ, 0 ≤ (taylorCoeffZero f (k + 2)).re :=
    fun k ↦ hf.taylorCoeffZero_re_nonneg (Nat.le_add_left 2 k)
  by_cases hall : ∀ k : ℕ, v k * (taylorCoeffZero f (k + 2)).re = 0
  · have h0 : HasSum (fun k : ℕ ↦ (v k : ℂ) * ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1))
        0 := by
      refine hasSum_zero.congr_fun fun k ↦ ?_
      rw [← ofReal_mul, hall k, ofReal_zero, zero_mul]
    exact one_ne_zero ((sub_eq_zero.mp ((hD_sum z hz).unique h0)).symm.trans hD0)
  push Not at hall
  obtain ⟨k₀, hk₀⟩ := hall
  have hk₀_pos : 0 < v k₀ * (taylorCoeffZero f (k₀ + 2)).re :=
    lt_of_le_of_ne (mul_nonneg (hv_nn k₀) (ha_nn k₀)) (Ne.symm hk₀)
  by_cases hz0 : z = 0
  · subst hz0
    have hD1 : D 0 = 1 := sub_eq_zero.mp ((hD_sum 0 hz).unique (by simp))
    exact one_ne_zero (hD1.symm.trans hD0)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnorm_eq : ∀ k : ℕ, ‖(v k : ℂ) * ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1)‖ =
      v k * (taylorCoeffZero f (k + 2)).re * ‖z‖ ^ (k + 1) := fun k ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hv_nn k), Real.norm_of_nonneg (ha_nn k), norm_pow]
  have hsumm_norm : Summable (fun k : ℕ ↦
      ‖(v k : ℂ) * ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [hnorm_eq k]; exact mul_le_of_le_one_right (mul_nonneg (hv_nn k) (ha_nn k))
        (pow_le_one₀ (norm_nonneg z) hz1.le)) hsumm_v
  have hle_norm : ‖D z - 1‖ ≤ ∑' k : ℕ, v k * (taylorCoeffZero f (k + 2)).re * ‖z‖ ^ (k + 1) := by
    rw [← (hD_sum z hz).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsumm_norm).trans_eq (tsum_congr hnorm_eq)
  have hlt_one : (∑' k : ℕ, v k * (taylorCoeffZero f (k + 2)).re * ‖z‖ ^ (k + 1)) < 1 := by
    have hlt := hsumm_norm.tsum_lt_tsum (i := k₀) (fun k ↦ by
      rw [hnorm_eq k]; exact mul_le_of_le_one_right (mul_nonneg (hv_nn k) (ha_nn k))
        (pow_le_one₀ (norm_nonneg z) hz1.le)) (by
      rw [hnorm_eq k₀]; exact mul_lt_of_lt_one_right hk₀_pos
        (pow_lt_one₀ (norm_nonneg z) hz1 (Nat.succ_ne_zero k₀))) hsumm_v
    rw [tsum_congr hnorm_eq] at hlt
    exact hlt.trans_le hle_v
  rw [hD0, zero_sub, norm_neg, norm_one] at hle_norm
  linarith

private lemma IsPositiveCoeffAnalytic.hasSum_starlikeMixedDenom {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) (lam : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      ((1 + ((k + 2 : ℕ) : ℝ) * lam - lam : ℝ) : ℂ) *
        ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1))
      ((((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z) - 1) := by
  have hs := ((hf.hasSum_dslope_sub hz).mul_left ((1 - lam : ℝ) : ℂ)).add
    ((hf.hasSum_deriv_sub hz).mul_left (lam : ℂ))
  have hrhs : ((1 - lam : ℝ) : ℂ) * (dslope f 0 z - 1) + (lam : ℂ) * (deriv f z - 1) =
      (((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z) - 1 := by
    push_cast; ring
  rw [hrhs] at hs
  exact hs.congr_fun fun k ↦ by push_cast; ring

private lemma IsPositiveCoeffAnalytic.hasSum_convexMixedNum {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      ((((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) *
        ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1))
      ((deriv f z + z * deriv (deriv f) z) - 1) := by
  have hs := (hf.hasSum_deriv_sub hz).add (hf.hasSum_mul_deriv_deriv hz)
  rw [show (deriv f z - 1) + z * deriv (deriv f) z =
      (deriv f z + z * deriv (deriv f) z) - 1 by ring] at hs
  exact hs.congr_fun fun k ↦ by push_cast; ring

private lemma IsPositiveCoeffAnalytic.hasSum_convexMixedDenom {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) (lam : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      ((((k + 2 : ℕ) : ℝ) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) : ℝ) : ℂ) *
        ((taylorCoeffZero f (k + 2)).re : ℂ) * z ^ (k + 1))
      ((deriv f z + (lam : ℂ) * z * deriv (deriv f) z) - 1) := by
  have hs := (hf.hasSum_deriv_sub hz).add ((hf.hasSum_mul_deriv_deriv hz).mul_left (lam : ℂ))
  have hrhs : (deriv f z - 1) + (lam : ℂ) * (z * deriv (deriv f) z) =
      (deriv f z + (lam : ℂ) * z * deriv (deriv f) z) - 1 := by ring
  rw [hrhs] at hs
  exact hs.congr_fun fun k ↦ by push_cast; ring

private lemma starlikeMixed_coeff_nonneg {lam alpha : ℝ}
    (h1lam_alpha : (1 + lam) * alpha ≤ 2) (hlam_alpha : lam * alpha ≤ 1) (k : ℕ) :
    0 ≤ ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hid : ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha =
      (k : ℝ) * (1 - lam * alpha) + (2 - (1 + lam) * alpha) := by push_cast; ring
  rw [hid]; nlinarith

private lemma starlikeMixed_coeff_pos {lam alpha : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (halpha2 : alpha ≤ 4 / (3 + lam)) (k : ℕ) :
    0 < ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha := by
  have h3l : 0 < 3 + lam := by linarith
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hc2 : 0 < 2 - (1 + lam) * alpha := by
    have hmul := mul_le_mul_of_nonneg_left halpha2 (by linarith : 0 ≤ 1 + lam)
    have hlt : (1 + lam) * (4 / (3 + lam)) < 2 := by rw [mul_div_assoc', div_lt_iff₀ h3l]; linarith
    linarith
  have hslope : 0 < 1 - lam * alpha := by
    have hmul := mul_le_mul_of_nonneg_left halpha2 hlam0
    have hlt : lam * (4 / (3 + lam)) < 1 := by rw [mul_div_assoc', div_lt_iff₀ h3l]; linarith
    linarith
  have hid : ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha =
      (k : ℝ) * (1 - lam * alpha) + (2 - (1 + lam) * alpha) := by push_cast; ring
  rw [hid]; nlinarith

private lemma starlikeMixed_coeff_u2v_nn {lam alpha : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (halpha2 : alpha ≤ 4 / (3 + lam)) (k : ℕ) :
    0 ≤ ((k + 2 : ℕ) : ℝ) - (2 * alpha - 1) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) := by
  have h3l : 0 < 3 + lam := by linarith
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h2a : 2 * alpha - 1 ≤ (5 - lam) / (3 + lam) := by
    have h : 2 * alpha - 1 ≤ 2 * (4 / (3 + lam)) - 1 := by linarith
    exact h.trans_eq (by field_simp [h3l.ne']; ring)
  have hc2 : 0 ≤ 2 - (2 * alpha - 1) * (1 + lam) := by
    have hmul := mul_le_mul_of_nonneg_right h2a (by linarith : 0 ≤ 1 + lam)
    have hle2 : ((5 - lam) / (3 + lam)) * (1 + lam) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h3l]; nlinarith
    linarith
  have hslope : 0 ≤ 1 - (2 * alpha - 1) * lam := by
    have hmul := mul_le_mul_of_nonneg_right h2a hlam0
    have hle1 : ((5 - lam) / (3 + lam)) * lam ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h3l]; nlinarith
    linarith
  have hid : ((k + 2 : ℕ) : ℝ) - (2 * alpha - 1) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) =
      (k : ℝ) * (1 - (2 * alpha - 1) * lam) + (2 - (2 * alpha - 1) * (1 + lam)) := by
    push_cast; ring
  rw [hid]; nlinarith

private lemma convexMixed_coeff_pos {lam alpha : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (halpha2 : alpha ≤ (3 + lam) / (2 * (1 + lam))) (k : ℕ) :
    0 < ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha := by
  have h1l : 0 < 1 + lam := by linarith
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hc2 : 0 < 2 - (1 + lam) * alpha := by
    have hmul := mul_le_mul_of_nonneg_left halpha2 h1l.le
    have hlt : (1 + lam) * ((3 + lam) / (2 * (1 + lam))) < 2 := by
      field_simp [h1l.ne']; linarith
    linarith
  have hslope : 0 < 1 - lam * alpha := by
    have hmul := mul_le_mul_of_nonneg_left halpha2 hlam0
    have hlt : lam * ((3 + lam) / (2 * (1 + lam))) < 1 := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  have hid : ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha =
      (k : ℝ) * (1 - lam * alpha) + (2 - (1 + lam) * alpha) := by push_cast; ring
  rw [hid]; nlinarith

private lemma convexMixed_coeff_u2v_nn {lam alpha : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (halpha2 : alpha ≤ (3 + lam) / (2 * (1 + lam))) (k : ℕ) :
    0 ≤ ((k + 2 : ℕ) : ℝ) - (2 * alpha - 1) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) := by
  have h1l : 0 < 1 + lam := by linarith
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h2a : 2 * alpha - 1 ≤ 2 / (1 + lam) := by
    have h : 2 * alpha - 1 ≤ 2 * ((3 + lam) / (2 * (1 + lam))) - 1 := by linarith
    exact h.trans_eq (by field_simp [h1l.ne']; ring)
  have hc2 : 0 ≤ 2 - (2 * alpha - 1) * (1 + lam) := by
    have hmul := mul_le_mul_of_nonneg_right h2a h1l.le
    rw [div_mul_cancel₀ _ h1l.ne'] at hmul; linarith
  have hslope : 0 ≤ 1 - (2 * alpha - 1) * lam := by
    have hmul := mul_le_mul_of_nonneg_right h2a hlam0
    have hle1 : (2 / (1 + lam)) * lam ≤ 1 := by rw [div_mul_eq_mul_div, div_le_iff₀ h1l]; linarith
    linarith
  have hid : ((k + 2 : ℕ) : ℝ) - (2 * alpha - 1) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) =
      (k : ℝ) * (1 - (2 * alpha - 1) * lam) + (2 - (2 * alpha - 1) * (1 + lam)) := by
    push_cast; ring
  rw [hid]; nlinarith

private lemma real_mem_ball_of_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2

private lemma mixedDenomFactor_nonneg {lam : ℝ} (hlam0 : 0 ≤ lam) (k : ℕ) :
    0 ≤ 1 + ((k + 2 : ℕ) : ℝ) * lam - lam := by
  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hid : 1 + ((k + 2 : ℕ) : ℝ) * lam - lam = 1 + ((k : ℝ) + 1) * lam := by push_cast; ring
  rw [hid]; nlinarith

end AbstractCriteria

/-! ### Lemma 2.1: Coefficient characterization of $\mathcal{M}^*(\lambda, \alpha)$ and
$\mathcal{M}^*(\alpha)$ -/

section Lemma21

/-- **Necessity of the coefficient inequality for $\mathcal{M}^*(\lambda, \alpha)$.**
If `0 ≤ lam`, `(1 + lam) * alpha ≤ 2`, `lam * alpha ≤ 1`, and `IsUpperStarlikeMixedPos lam alpha f`,
then the nonnegative series
`fun k ↦ ((k + 2 : ℕ) - (1 + (k + 2 : ℕ) * lam - lam) * alpha) * (taylorCoeffZero f (k + 2)).re`
is summable with sum at most `alpha - 1`. -/
theorem IsUpperStarlikeMixedPos.tsum_le_of_le {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeMixedPos lam alpha f) (hlam0 : 0 ≤ lam)
    (h1lam_alpha : (1 + lam) * alpha ≤ 2) (hlam_alpha : lam * alpha ≤ 1) :
    Summable (fun k : ℕ ↦
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero f (k + 2)).re) ∧
      ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero f (k + 2)).re ≤ alpha - 1 :=
  radial_pos_series_le_of_hasSum
    (fun k ↦ hf.2.taylorCoeffZero_re_nonneg (Nat.le_add_left 2 k))
    (mixedDenomFactor_nonneg hlam0)
    (starlikeMixed_coeff_nonneg h1lam_alpha hlam_alpha)
    (deriv f) (fun z ↦ ((1 - lam : ℝ) : ℂ) * dslope f 0 z + (lam : ℂ) * deriv f z)
    (fun r hr ↦ (hf.2.hasSum_deriv_sub (real_mem_ball_of_Ioo hr)).congr_fun fun _ ↦ by
      push_cast; ring)
    (fun r hr ↦ hf.2.hasSum_starlikeMixedDenom lam (real_mem_ball_of_Ioo hr))
    (fun r hr ↦ hf.1.re_div_lt (real_mem_ball_of_Ioo hr))

/-- **Lemma 2.1 (repaired sharp coefficient characterization of $\mathcal{M}^*(\lambda, \alpha)$).**
For `0 ≤ lam < 1`, `1 < alpha ≤ 4 / (3 + lam)`, and `f ∈ Complex.IsPositiveCoeffAnalytic`,
`IsUpperStarlikeMixedPos lam alpha f` holds if and only if
`fun k ↦ ((k + 2 : ℕ) - (1 + (k + 2 : ℕ) * lam - lam) * alpha) * (taylorCoeffZero f (k + 2)).re`
is summable with sum at most `alpha - 1`. -/
theorem isUpperStarlikeMixedPos_iff_tsum_le {lam alpha : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ 4 / (3 + lam)) {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) :
    IsUpperStarlikeMixedPos lam alpha f ↔
      Summable (fun k : ℕ ↦
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
          (taylorCoeffZero f (k + 2)).re) ∧
      ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero f (k + 2)).re ≤ alpha - 1 := by
  have h3l : 0 < 3 + lam := by linarith
  have h1lam_alpha : (1 + lam) * alpha ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left halpha2 (by linarith : 0 ≤ 1 + lam)
    have hle : (1 + lam) * (4 / (3 + lam)) ≤ 2 := by rw [mul_div_assoc', div_le_iff₀ h3l]; linarith
    exact hmul.trans hle
  have hlam_alpha : lam * alpha ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left halpha2 hlam0
    have hle : lam * (4 / (3 + lam)) ≤ 1 := by rw [mul_div_assoc', div_le_iff₀ h3l]; linarith
    exact hmul.trans hle
  refine ⟨fun hM ↦ hM.tsum_le_of_le hlam0 h1lam_alpha hlam_alpha, fun ⟨hsumm, hts_le⟩ ↦ ?_⟩
  have ha_nn : ∀ k : ℕ, 0 ≤ (taylorCoeffZero f (k + 2)).re :=
    fun k ↦ hf.taylorCoeffZero_re_nonneg (Nat.le_add_left 2 k)
  have hu2v_nn := starlikeMixed_coeff_u2v_nn hlam0 hlam1 halpha2
  have hv_nn := mixedDenomFactor_nonneg hlam0
  obtain ⟨hsumm_v, hle_v⟩ := tsum_div_le_one_of_le (sub_pos.mpr halpha1)
    (fun k ↦ mul_nonneg (hv_nn k) (ha_nn k)) hsumm hts_le fun k ↦ by
      have hk : (alpha - 1) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) ≤
          ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha := by
        linarith [hu2v_nn k]
      linarith [mul_le_mul_of_nonneg_right hk (ha_nn k)]
  obtain ⟨hsumm_n, hle_n⟩ := tsum_div_le_one_of_le (sub_pos.mpr halpha1)
    (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (ha_nn k)) hsumm hts_le fun k ↦ by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hcoef : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * (1 + lam) + (1 - lam) := by push_cast; nlinarith
      have hkey := mul_le_mul_of_nonneg_left halpha2 hcoef
      have hlin : (((k + 2 : ℕ) : ℝ) * (1 + lam) + (1 - lam)) * (4 / (3 + lam)) ≤
          2 * ((k + 2 : ℕ) : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ h3l]
        have : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
        rw [this]; nlinarith
      have hk : ((k + 2 : ℕ) : ℝ) * (alpha - 1) ≤
          ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha := by linarith
      linarith [mul_le_mul_of_nonneg_right hk (ha_nn k)]
  have hD_ne := hf.denom_ne_zero_of_tsum_le_one hv_nn hsumm_v hle_v
    (fun _ hz ↦ hf.hasSum_starlikeMixedDenom lam hz)
  have hre_lt := norm_sub_lt_of_pos_series halpha1 ha_nn
    (starlikeMixed_coeff_pos hlam0 hlam1 halpha2) hv_nn
    (fun k ↦ by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hid : ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) =
          ((k : ℝ) + 1) * (1 - lam) := by push_cast; ring
      rw [hid]; nlinarith)
    hu2v_nn hsumm hts_le
    (fun _ hz ↦ (hf.hasSum_deriv_sub hz).congr_fun fun _ ↦ by push_cast; ring)
    (fun _ hz ↦ hf.hasSum_starlikeMixedDenom lam hz) hD_ne
  exact ⟨⟨hf.isSchlicht_of_tsum_le_one hsumm_n hle_n, hD_ne, hre_lt⟩, hf⟩

/-- Norm-coefficient formulation of Lemma 2.1 matching Equation (2.9) in `main.tex`. -/
theorem isUpperStarlikeMixedPos_iff_tsum_norm_le {lam alpha : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ 4 / (3 + lam)) {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) :
    IsUpperStarlikeMixedPos lam alpha f ↔
      Summable (fun k : ℕ ↦
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
          ‖taylorCoeffZero f (k + 2)‖) ∧
      ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        ‖taylorCoeffZero f (k + 2)‖ ≤ alpha - 1 := by
  rw [show (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
      ‖taylorCoeffZero f (k + 2)‖) = fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) -
        (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) * (taylorCoeffZero f (k + 2)).re from
    funext fun k ↦ by rw [hf.norm_taylorCoeffZero_eq_re (Nat.le_add_left 2 k)]]
  exact isUpperStarlikeMixedPos_iff_tsum_le hlam0 hlam1 halpha1 halpha2 hf

/-- Specialization of Lemma 2.1 at `λ = 0` (`1 < alpha ≤ 4 / 3`):
`IsUpperStarlikeMixedPos 0 alpha f ↔ IsUpperStarlikePos alpha f`. -/
theorem isUpperStarlikeMixedPos_zero_iff {alpha : ℝ} (halpha2 : alpha ≤ 4 / 3) {f : ℂ → ℂ} :
    IsUpperStarlikeMixedPos 0 alpha f ↔ IsUpperStarlikePos alpha f := by
  refine ⟨fun hf ↦ ⟨(isUpperStarlikeMixed_zero_iff.mp hf.1).2, hf.2⟩, fun hf ↦ ?_⟩
  have halpha1 : 1 < alpha := hf.one_lt
  have hsum := radial_pos_series_le_of_hasSum (u := fun k ↦ ((k + 2 : ℕ) : ℝ)) (v := fun _ ↦ 1)
    (fun k ↦ hf.2.taylorCoeffZero_re_nonneg (Nat.le_add_left 2 k)) (fun _ ↦ zero_le_one)
    (fun k ↦ by
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      linarith)
    (deriv f) (dslope f 0)
    (fun r hr ↦ (hf.2.hasSum_deriv_sub (real_mem_ball_of_Ioo hr)).congr_fun fun _ ↦ by
      push_cast; ring)
    (fun r hr ↦ (hf.2.hasSum_dslope_sub (real_mem_ball_of_Ioo hr)).congr_fun fun _ ↦ by
      push_cast; ring)
    (fun r hr ↦ by
      have hz := real_mem_ball_of_Ioo hr
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
      have hlt := (isUpperStarlike_iff_div.mp hf.1).2.2.2 (r : ℂ) hz hr0
      rwa [hf.2.isNormalizedAnalytic.eq_mul_dslope (r : ℂ), mul_div_mul_left _ _ hr0] at hlt)
  exact (isUpperStarlikeMixedPos_iff_tsum_le le_rfl zero_lt_one halpha1
    (by linarith : alpha ≤ 4 / (3 + 0)) hf.2).mpr (by simpa using hsum)

/-- **Coefficient characterization of $\mathcal{M}^*(\alpha)$** for `1 < alpha ≤ 4 / 3`. -/
theorem isUpperStarlikePos_iff_tsum_le {alpha : ℝ} (halpha1 : 1 < alpha) (halpha2 : alpha ≤ 4 / 3)
    {f : ℂ → ℂ} (hf : IsPositiveCoeffAnalytic f) :
    IsUpperStarlikePos alpha f ↔
      Summable (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) - alpha) * (taylorCoeffZero f (k + 2)).re) ∧
      ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) - alpha) * (taylorCoeffZero f (k + 2)).re ≤ alpha - 1 := by
  rw [← isUpperStarlikeMixedPos_zero_iff halpha2]
  simpa using isUpperStarlikeMixedPos_iff_tsum_le le_rfl zero_lt_one halpha1
    (by linarith : alpha ≤ 4 / (3 + 0)) hf

end Lemma21

/-! ### Lemma 2.2: Coefficient characterization of $\mathcal{N}^*(\lambda, \alpha)$ and
$\mathcal{N}^*(\alpha)$ -/

section Lemma22

/-- **Necessity of the coefficient inequality for $\mathcal{N}^*(\lambda, \alpha)$.**
If `0 ≤ lam`, `(1 + lam) * alpha ≤ 2`, `lam * alpha ≤ 1`, and `IsUpperConvexMixedPos lam alpha f`,
then the nonnegative series
`fun k ↦ (k + 2 : ℝ) * ((k + 2 : ℝ) - (1 + (k + 2 : ℝ) * lam - lam) * alpha) * a_{k+2}`
is summable with sum at most `alpha - 1`. -/
theorem IsUpperConvexMixedPos.tsum_le_of_le {lam alpha : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexMixedPos lam alpha f) (hlam0 : 0 ≤ lam)
    (h1lam_alpha : (1 + lam) * alpha ≤ 2) (hlam_alpha : lam * alpha ≤ 1) :
    Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero f (k + 2)).re) ∧
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero f (k + 2)).re ≤ alpha - 1 := by
  have hres := radial_pos_series_le_of_hasSum
    (u := fun k ↦ ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))
    (v := fun k ↦ ((k + 2 : ℕ) : ℝ) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam))
    (fun k ↦ hf.2.taylorCoeffZero_re_nonneg (Nat.le_add_left 2 k))
    (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (mixedDenomFactor_nonneg hlam0 k))
    (fun k ↦ by
      have hid : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) -
          ((k + 2 : ℕ) : ℝ) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha =
          ((k + 2 : ℕ) : ℝ) *
            (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) := by ring
      rw [hid]; exact mul_nonneg (Nat.cast_nonneg _)
        (starlikeMixed_coeff_nonneg h1lam_alpha hlam_alpha k))
    (fun z ↦ deriv f z + z * deriv (deriv f) z)
    (fun z ↦ deriv f z + (lam : ℂ) * z * deriv (deriv f) z)
    (fun r hr ↦ hf.2.hasSum_convexMixedNum (real_mem_ball_of_Ioo hr))
    (fun r hr ↦ hf.2.hasSum_convexMixedDenom lam (real_mem_ball_of_Ioo hr))
    (fun r hr ↦ hf.1.re_div_lt (real_mem_ball_of_Ioo hr))
  have hcongr : (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) -
      ((k + 2 : ℕ) : ℝ) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
      (taylorCoeffZero f (k + 2)).re) =
      fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero f (k + 2)).re := by ext k; ring
  rwa [hcongr] at hres

/-- **Lemma 2.2 (repaired sharp coefficient characterization of $\mathcal{N}^*(\lambda, \alpha)$).**
For `0 ≤ lam < 1`, `1 < alpha ≤ (3 + lam) / (2 * (1 + lam))`, and
`f ∈ Complex.IsPositiveCoeffAnalytic`, `IsUpperConvexMixedPos lam alpha f` holds if and only if
`fun k ↦ (k + 2 : ℝ) * ((k + 2 : ℝ) - (1 + (k + 2 : ℝ) * lam - lam) * alpha) * a_{k+2}`
is summable with sum at most `alpha - 1`. -/
theorem isUpperConvexMixedPos_iff_tsum_le {lam alpha : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ (3 + lam) / (2 * (1 + lam))) {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) :
    IsUpperConvexMixedPos lam alpha f ↔
      Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
          (taylorCoeffZero f (k + 2)).re) ∧
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
          (taylorCoeffZero f (k + 2)).re ≤ alpha - 1 := by
  have h1l : 0 < 1 + lam := by linarith
  have h1lam_alpha : (1 + lam) * alpha ≤ 2 :=
    (mul_le_mul_of_nonneg_left halpha2 h1l.le).trans
      (le_of_eq_of_le (by field_simp [h1l.ne']) (by linarith : (3 + lam) / 2 ≤ 2))
  have hlam_alpha : lam * alpha ≤ 1 :=
    (mul_le_mul_of_nonneg_left halpha2 hlam0).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith)
  refine ⟨fun hN ↦ hN.tsum_le_of_le hlam0 h1lam_alpha hlam_alpha, fun ⟨hsumm, hts_le⟩ ↦ ?_⟩
  have ha_nn : ∀ k : ℕ, 0 ≤ (taylorCoeffZero f (k + 2)).re :=
    fun k ↦ hf.taylorCoeffZero_re_nonneg (Nat.le_add_left 2 k)
  have hu2v_nn := convexMixed_coeff_u2v_nn hlam0 hlam1 halpha2
  have hv_nn : ∀ k : ℕ, 0 ≤ ((k + 2 : ℕ) : ℝ) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) :=
    fun k ↦ mul_nonneg (Nat.cast_nonneg _) (mixedDenomFactor_nonneg hlam0 k)
  obtain ⟨hsumm_v, hle_v⟩ := tsum_div_le_one_of_le (sub_pos.mpr halpha1)
    (fun k ↦ mul_nonneg (hv_nn k) (ha_nn k)) hsumm hts_le fun k ↦ by
      have hk : (alpha - 1) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) ≤
          ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha := by
        linarith [hu2v_nn k]
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (k + 2))) (ha_nn k)]
  have hle_n_term : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) * (taylorCoeffZero f (k + 2)).re ≤
      ((k + 2 : ℕ) : ℝ) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) *
        (taylorCoeffZero f (k + 2)).re := fun k ↦ by
    have h1 : 1 ≤ 1 + ((k + 2 : ℕ) : ℝ) * lam - lam := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hid : 1 + ((k + 2 : ℕ) : ℝ) * lam - lam = 1 + ((k : ℝ) + 1) * lam := by
        push_cast; ring
      rw [hid]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k + 2))
    rw [mul_one] at hmul; exact mul_le_mul_of_nonneg_right hmul (ha_nn k)
  have hsumm_n : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (taylorCoeffZero f (k + 2)).re) :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (ha_nn k)) hle_n_term hsumm_v
  have hle_n : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (taylorCoeffZero f (k + 2)).re ≤ 1 :=
    (hsumm_n.tsum_le_tsum hle_n_term hsumm_v).trans hle_v
  have hD_ne := hf.denom_ne_zero_of_tsum_le_one hv_nn hsumm_v hle_v
    (fun _ hz ↦ hf.hasSum_convexMixedDenom lam hz)
  have hre_lt := norm_sub_lt_of_pos_series
    (u := fun k ↦ ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))
    (v := fun k ↦ ((k + 2 : ℕ) : ℝ) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam))
    halpha1 ha_nn
    (fun k ↦ by
      have hid : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) -
          ((k + 2 : ℕ) : ℝ) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha =
          ((k + 2 : ℕ) : ℝ) *
            (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) := by ring
      rw [hid]; exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _))
        (convexMixed_coeff_pos hlam0 hlam1 halpha2 k))
    hv_nn
    (fun k ↦ by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hid : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) -
          ((k + 2 : ℕ) : ℝ) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) =
          ((k + 2 : ℕ) : ℝ) * (((k : ℝ) + 1) * (1 - lam)) := by push_cast; ring
      rw [hid]; exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith))
    (fun k ↦ by
      have hid : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) -
          (2 * alpha - 1) * (((k + 2 : ℕ) : ℝ) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam)) =
          ((k + 2 : ℕ) : ℝ) *
            (((k + 2 : ℕ) : ℝ) - (2 * alpha - 1) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam)) := by
        ring
      rw [hid]; exact mul_nonneg (Nat.cast_nonneg _) (hu2v_nn k))
    (hsumm.congr fun k ↦ by ring)
    (le_of_eq_of_le (tsum_congr fun k ↦ by ring) hts_le)
    (fun _ hz ↦ hf.hasSum_convexMixedNum hz)
    (fun _ hz ↦ hf.hasSum_convexMixedDenom lam hz) hD_ne
  exact ⟨⟨hf.isSchlicht_of_tsum_le_one hsumm_n hle_n, hD_ne, hre_lt⟩, hf⟩

/-- Norm-coefficient formulation of Lemma 2.2 matching Equation (2.10) in `main.tex`. -/
theorem isUpperConvexMixedPos_iff_tsum_norm_le {lam alpha : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ (3 + lam) / (2 * (1 + lam))) {f : ℂ → ℂ}
    (hf : IsPositiveCoeffAnalytic f) :
    IsUpperConvexMixedPos lam alpha f ↔
      Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
          ‖taylorCoeffZero f (k + 2)‖) ∧
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
          ‖taylorCoeffZero f (k + 2)‖ ≤ alpha - 1 := by
  rw [show (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        ‖taylorCoeffZero f (k + 2)‖) = fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero f (k + 2)).re from
    funext fun k ↦ by rw [hf.norm_taylorCoeffZero_eq_re (Nat.le_add_left 2 k)]]
  exact isUpperConvexMixedPos_iff_tsum_le hlam0 hlam1 halpha1 halpha2 hf

/-- Specialization of Lemma 2.2 at `λ = 0` (`alpha ≤ 3 / 2`, covering `1 < alpha ≤ 4 / 3`):
`IsUpperConvexMixedPos 0 alpha f ↔ IsUpperConvexPos alpha f`. -/
theorem isUpperConvexMixedPos_zero_iff {alpha : ℝ} (halpha2 : alpha ≤ 3 / 2) {f : ℂ → ℂ} :
    IsUpperConvexMixedPos 0 alpha f ↔ IsUpperConvexPos alpha f := by
  refine ⟨fun hf ↦ ⟨(isUpperConvexMixed_zero_iff.mp hf.1).2, hf.2⟩, fun hf ↦ ?_⟩
  have halpha1 : 1 < alpha := hf.one_lt
  have hsum := radial_pos_series_le_of_hasSum
    (u := fun k ↦ ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))
    (v := fun k ↦ ((k + 2 : ℕ) : ℝ))
    (fun k ↦ hf.2.taylorCoeffZero_re_nonneg (Nat.le_add_left 2 k))
    (fun k ↦ Nat.cast_nonneg _)
    (fun k ↦ by
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      have hid : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) * alpha =
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - alpha) := by ring
      rw [hid]; exact mul_nonneg (Nat.cast_nonneg _) (by linarith))
    (fun z ↦ deriv f z + z * deriv (deriv f) z) (deriv f)
    (fun r hr ↦ hf.2.hasSum_convexMixedNum (real_mem_ball_of_Ioo hr))
    (fun r hr ↦ (hf.2.hasSum_deriv_sub (real_mem_ball_of_Ioo hr)).congr_fun fun _ ↦ by
      push_cast; ring)
    (fun r hr ↦ by
      have hz := real_mem_ball_of_Ioo hr
      have hlt := hf.1.re_one_add_mul_deriv_div_lt hz
      have hne := hf.1.deriv_ne_zero hz
      rw [← div_self hne, ← add_div] at hlt
      exact hlt)
  have hcongr : (fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) -
      ((k + 2 : ℕ) : ℝ) * alpha) * (taylorCoeffZero f (k + 2)).re) =
      fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * 0 - 0) * alpha) *
        (taylorCoeffZero f (k + 2)).re := by ext k; ring
  rw [hcongr] at hsum
  exact (isUpperConvexMixedPos_iff_tsum_le le_rfl zero_lt_one halpha1
    (by linarith : alpha ≤ (3 + 0) / (2 * (1 + 0))) hf.2).mpr hsum

/-- **Coefficient characterization of $\mathcal{N}^*(\alpha)$** for `1 < alpha ≤ 4 / 3`. -/
theorem isUpperConvexPos_iff_tsum_le {alpha : ℝ} (halpha1 : 1 < alpha) (halpha2 : alpha ≤ 4 / 3)
    {f : ℂ → ℂ} (hf : IsPositiveCoeffAnalytic f) :
    IsUpperConvexPos alpha f ↔
      Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - alpha) *
        (taylorCoeffZero f (k + 2)).re) ∧
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - alpha) *
        (taylorCoeffZero f (k + 2)).re ≤ alpha - 1 := by
  rw [← isUpperConvexMixedPos_zero_iff (by linarith : alpha ≤ 3 / 2)]
  simpa using isUpperConvexMixedPos_iff_tsum_le le_rfl zero_lt_one halpha1
    (by linarith : alpha ≤ (3 + 0) / (2 * (1 + 0))) hf

end Lemma22

end Papers.arxiv_2007_05439
