module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananth Goyal, "Constructing Segmented
   Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial
   Functions", arXiv:2012.01420 (v1), https://arxiv.org/abs/2012.01420v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Multivariable Additive Separability, Segment Integral Means, and Asymptotic Invariance

This module formalizes the multivariable runtime decomposition, integral-mean quadratic equation,
and asymptotic scaling-translation invariance from Ananth Goyal, *Constructing Segmented
Differentiable Quadratics to Determine Algorithmic Run Times and Model Non-Polynomial Functions*
(`arXiv:2012.01420v1`):

* **Additive separability and translation invariance**: A bivariate function $G : \mathbb{R} \to
  \mathbb{R} \to \mathbb{R}$ is additively separable on $X \times B$ (`IsAdditivelySeparableOn`)
  if and only if every $x_1, x_2 \in X$ and $b_1, b_2 \in B$ satisfy the translation condition
  $G(x_1, b_1) - G(x_1, b_2) = G(x_2, b_1) - G(x_2, b_2)$
  (`theorem_2_1_separable_iff_translation`). Additively separable functions admit exact slice
  reconstruction (`additive_slice_reconstruction`) and additive error propagation for piecewise
  approximations (`additive_piecewise_error_bound`).
* **Composite versus non-composite runtime models**: The non-composite runtime `log2AddRuntime`
  ($\log_2 x + b$) is globally additively separable (`log2AddRuntime_separable`), whereas the
  composite runtime `log2DivRuntime` ($\log_2 x / b$) fails the translation criterion on
  $(0, \infty) \times (0, \infty)$ (`log2DivRuntime_not_separable_pos`) and diverges from
  $\log_2 x$ at $b = 0$ (`log2DivRuntime_zero_ne`).
* **Segment integral-mean quadratic equation**: On any non-degenerate interval $[x_1, x_2]$ with
  $x_1 < x_2$, a quadratic $a t^2 + b t + c$ attains its integral mean
  $\mu = \frac{1}{x_2 - x_1} \int_{x_1}^{x_2} (a t^2 + b t + c)\,dt$ at some interior or
  endpoint point $\delta \in [x_1, x_2]$ (`exists_quadratic_eq_segmentMean`), ensuring nonnegativity
  of the shifted discriminant $b^2 - 4a(c - \mu)$ (`discriminant_segmentMean_nonneg`) and
  characterizing $\delta$ via the quadratic formula (`quadratic_eq_iff_formula`,
  `quadratic_eq_segmentMean_iff_formula`).
* **Big-Theta scaling and translation invariance**: For any nonzero scale factor $k \neq 0$ and
  additive constant $C$, $k \cdot T(x) = \Theta(T(x))$ (`isTheta_const_mul_atTop`), and whenever
  $|T(x)| \to \infty$ (in particular when $T(x) \to \infty$), $k \cdot T(x) + C = \Theta(T(x))$
  (`isTheta_const_mul_add_of_tendsto_norm`, `isTheta_const_mul_add_of_tendsto`).

## Main declarations

* `Papers.arxiv_2012_01420.IsAdditivelySeparableOn`,
  `Papers.arxiv_2012_01420.IsAdditivelySeparable`,
  `Papers.arxiv_2012_01420.isAdditivelySeparableOn_def`,
  `Papers.arxiv_2012_01420.isAdditivelySeparable_def`,
  `Papers.arxiv_2012_01420.isAdditivelySeparable_iff_on_univ`
* `Papers.arxiv_2012_01420.theorem_2_1_separable_iff_translation`,
  `Papers.arxiv_2012_01420.theorem_2_1_non_translation_not_separable`,
  `Papers.arxiv_2012_01420.additive_slice_reconstruction`,
  `Papers.arxiv_2012_01420.additive_slice_reconstruction_zero`,
  `Papers.arxiv_2012_01420.additive_piecewise_error_bound`
* `Papers.arxiv_2012_01420.log2AddRuntime`,
  `Papers.arxiv_2012_01420.log2DivRuntime`,
  `Papers.arxiv_2012_01420.log2AddRuntime_separable`,
  `Papers.arxiv_2012_01420.log2DivRuntime_not_separable_pos`,
  `Papers.arxiv_2012_01420.log2DivRuntime_zero_ne`
* `Papers.arxiv_2012_01420.exists_quadratic_eq_segmentMean`,
  `Papers.arxiv_2012_01420.discriminant_segmentMean_nonneg`,
  `Papers.arxiv_2012_01420.quadratic_eq_iff_formula`,
  `Papers.arxiv_2012_01420.quadratic_eq_segmentMean_iff_formula`
* `Papers.arxiv_2012_01420.isTheta_const_mul_atTop`,
  `Papers.arxiv_2012_01420.isTheta_const_mul_add_of_tendsto_norm`,
  `Papers.arxiv_2012_01420.isTheta_const_mul_add_of_tendsto`

## Source correspondence

* `Template.tex` (`arXiv:2012.01420v1`):
  * Section 2, inline display (line 108, $E(foo(args)) = k \mathcal{O}(T(n))$) and Section 4.1,
    line 470 ($k \mathcal{O}(T(n)) + C$): `isTheta_const_mul_atTop`,
    `isTheta_const_mul_add_of_tendsto_norm`, `isTheta_const_mul_add_of_tendsto`.
  * Section 2.3.1, Eqs. (2.11)–(2.20) (lines 163–212): `IsAdditivelySeparableOn`,
    `IsAdditivelySeparable`, `additive_slice_reconstruction`,
    `additive_slice_reconstruction_zero`, `additive_piecewise_error_bound`.
  * Section 2.3.2, Theorem 2.1 and Eqs. (2.25)–(2.29) (lines 230–245):
    `theorem_2_1_separable_iff_translation`, `theorem_2_1_non_translation_not_separable`,
    `log2AddRuntime`, `log2DivRuntime`, `log2AddRuntime_separable`,
    `log2DivRuntime_not_separable_pos`, `log2DivRuntime_zero_ne`.
  * Section 2.3.2, Eqs. (2.30)–(2.31) (lines 248–254): `exists_quadratic_eq_segmentMean`,
    `discriminant_segmentMean_nonneg`, `quadratic_eq_iff_formula`,
    `quadratic_eq_segmentMean_iff_formula`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_01420

open Filter MeasureTheory Set

/-! ### Multivariable Additive Separability and Translation Characterization -/

/-- A bivariate real function `G` is additively separable on `X × B` if there exist univariate
functions `f` and `g` such that `G x b = f x + g b` for all `x ∈ X` and `b ∈ B`. -/
def IsAdditivelySeparableOn (G : ℝ → ℝ → ℝ) (X B : Set ℝ) : Prop :=
  ∃ f g : ℝ → ℝ, ∀ x ∈ X, ∀ b ∈ B, G x b = f x + g b

/-- Defining equation for `IsAdditivelySeparableOn`. -/
theorem isAdditivelySeparableOn_def (G : ℝ → ℝ → ℝ) (X B : Set ℝ) :
    IsAdditivelySeparableOn G X B =
      (∃ f g : ℝ → ℝ, ∀ x ∈ X, ∀ b ∈ B, G x b = f x + g b) :=
  rfl

@[simp, grind =]
theorem isAdditivelySeparableOn_empty_left (G : ℝ → ℝ → ℝ) (B : Set ℝ) :
    IsAdditivelySeparableOn G ∅ B ↔ True := by
  refine iff_true_intro ⟨fun _ ↦ 0, fun _ ↦ 0, fun x hx ↦ False.elim hx⟩

@[simp, grind =]
theorem isAdditivelySeparableOn_empty_right (G : ℝ → ℝ → ℝ) (X : Set ℝ) :
    IsAdditivelySeparableOn G X ∅ ↔ True := by
  refine iff_true_intro ⟨fun _ ↦ 0, fun _ ↦ 0, fun x _ b hb ↦ False.elim hb⟩

@[simp, grind =]
theorem isAdditivelySeparableOn_singleton_left (G : ℝ → ℝ → ℝ) (x₀ : ℝ) (B : Set ℝ) :
    IsAdditivelySeparableOn G {x₀} B ↔ True := by
  refine iff_true_intro ⟨fun _ ↦ 0, fun b ↦ G x₀ b, fun x hx b _ ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hx, zero_add]

@[simp, grind =]
theorem isAdditivelySeparableOn_singleton_right (G : ℝ → ℝ → ℝ) (X : Set ℝ) (b₀ : ℝ) :
    IsAdditivelySeparableOn G X {b₀} ↔ True := by
  refine iff_true_intro ⟨fun x ↦ G x b₀, fun _ ↦ 0, fun x _ b hb ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hb, add_zero]

/-- Monotonicity of additive separability under shrinking the coordinate domains. -/
theorem IsAdditivelySeparableOn.mono {G : ℝ → ℝ → ℝ} {X₁ X₂ B₁ B₂ : Set ℝ}
    (hG : IsAdditivelySeparableOn G X₂ B₂) (hX : X₁ ⊆ X₂) (hB : B₁ ⊆ B₂) :
    IsAdditivelySeparableOn G X₁ B₁ := by
  obtain ⟨f, g, hfg⟩ := hG
  exact ⟨f, g, fun x hx b hb ↦ hfg x (hX hx) b (hB hb)⟩

/-- A bivariate real function `G` is globally additively separable if there exist univariate
functions `f` and `g` such that `G x b = f x + g b` for all `x, b : ℝ`. -/
def IsAdditivelySeparable (G : ℝ → ℝ → ℝ) : Prop :=
  ∃ f g : ℝ → ℝ, ∀ x b, G x b = f x + g b

/-- Defining equation for `IsAdditivelySeparable`. -/
theorem isAdditivelySeparable_def (G : ℝ → ℝ → ℝ) :
    IsAdditivelySeparable G = (∃ f g : ℝ → ℝ, ∀ x b, G x b = f x + g b) :=
  rfl

@[simp, grind =]
theorem isAdditivelySeparable_iff_on_univ (G : ℝ → ℝ → ℝ) :
    IsAdditivelySeparable G ↔ IsAdditivelySeparableOn G Set.univ Set.univ := by
  constructor
  · rintro ⟨f, g, h⟩
    exact ⟨f, g, fun x _ b _ ↦ h x b⟩
  · rintro ⟨f, g, h⟩
    exact ⟨f, g, fun x b ↦ h x (Set.mem_univ x) b (Set.mem_univ b)⟩

/-- A globally additively separable function is additively separable on every product domain
`X × B`. -/
theorem IsAdditivelySeparable.on {G : ℝ → ℝ → ℝ} (hG : IsAdditivelySeparable G)
    (X B : Set ℝ) : IsAdditivelySeparableOn G X B :=
  (isAdditivelySeparable_iff_on_univ G).mp hG |>.mono (Set.subset_univ X) (Set.subset_univ B)

/-- A bivariate function `G` is additively separable on `X × B` if and only if its vertical
slices `b ↦ G x b` differ across any `x₁, x₂ ∈ X` only by an additive constant independent of
`b ∈ B`. -/
theorem theorem_2_1_separable_iff_translation (G : ℝ → ℝ → ℝ) (X B : Set ℝ) :
    IsAdditivelySeparableOn G X B ↔
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
        G x₁ b₁ - G x₁ b₂ = G x₂ b₁ - G x₂ b₂ := by
  constructor
  · rintro ⟨f, g, hfg⟩ x₁ hx₁ x₂ hx₂ b₁ hb₁ b₂ hb₂
    rw [hfg x₁ hx₁ b₁ hb₁, hfg x₁ hx₁ b₂ hb₂, hfg x₂ hx₂ b₁ hb₁, hfg x₂ hx₂ b₂ hb₂]
    ring
  · intro htrans
    by_cases hX : X.Nonempty
    · by_cases hB : B.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hX
        obtain ⟨b₀, hb₀⟩ := hB
        refine ⟨fun x ↦ G x b₀, fun b ↦ G x₀ b - G x₀ b₀, fun x hx b hb ↦ ?_⟩
        have hdiff := htrans x₀ hx₀ x hx b hb b₀ hb₀
        linarith
      · rw [Set.not_nonempty_iff_eq_empty.mp hB]
        simp
    · rw [Set.not_nonempty_iff_eq_empty.mp hX]
      simp

/-- Rectangular sum characterization of additive separability on `X × B`. -/
theorem isAdditivelySeparableOn_iff_rect (G : ℝ → ℝ → ℝ) (X B : Set ℝ) :
    IsAdditivelySeparableOn G X B ↔
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
        G x₁ b₁ + G x₂ b₂ = G x₁ b₂ + G x₂ b₁ := by
  rw [theorem_2_1_separable_iff_translation]
  simp only [sub_eq_sub_iff_add_eq_add, add_comm]

/-- If two points `x₁, x₂ ∈ X` and `b₁, b₂ ∈ B` witness a non-constant vertical difference
`G x₁ b₁ - G x₁ b₂ ≠ G x₂ b₁ - G x₂ b₂`, then `G` is not additively separable on `X × B`. -/
theorem theorem_2_1_non_translation_not_separable {G : ℝ → ℝ → ℝ} {X B : Set ℝ}
    {x₁ x₂ b₁ b₂ : ℝ} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (hne : G x₁ b₁ - G x₁ b₂ ≠ G x₂ b₁ - G x₂ b₂) :
    ¬ IsAdditivelySeparableOn G X B := by
  intro hsep
  exact hne ((theorem_2_1_separable_iff_translation G X B).mp hsep x₁ hx₁ x₂ hx₂ b₁ hb₁ b₂ hb₂)

/-- Slice reconstruction for a globally additively separable function `G x b = f x + g b` around
any base point `(x₀, b₀)`. -/
theorem additive_slice_reconstruction {G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hG : ∀ x b, G x b = f x + g b) (x₀ b₀ x b : ℝ) :
    G x b = G x b₀ + G x₀ b - G x₀ b₀ := by
  rw [hG x b, hG x b₀, hG x₀ b, hG x₀ b₀]
  ring

/-- Slice reconstruction for `G x b = f x + g b` normalized at `b₀ = 0` when `g 0 = 0`. -/
theorem additive_slice_reconstruction_zero {G : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hG : ∀ x b, G x b = f x + g b) (hg0 : g 0 = 0) (x₀ x b : ℝ) :
    G x b = G x 0 + (G x₀ b - G x₀ 0) := by
  have hfx : f x = G x 0 := by rw [hG, hg0, add_zero]
  have hgb : g b = G x₀ b - G x₀ 0 := by rw [hG, hG, hg0]; ring
  rw [hG, hfx, hgb]

/-- Domain-restricted slice reconstruction for any function additively separable on `X × B`. -/
theorem additive_slice_reconstructionOn {G : ℝ → ℝ → ℝ} {X B : Set ℝ}
    (hG : IsAdditivelySeparableOn G X B) {x₀ b₀ x b : ℝ}
    (hx₀ : x₀ ∈ X) (hb₀ : b₀ ∈ B) (hx : x ∈ X) (hb : b ∈ B) :
    G x b = G x b₀ + G x₀ b - G x₀ b₀ := by
  obtain ⟨f, g, hfg⟩ := hG
  rw [hfg x hx b hb, hfg x hx b₀ hb₀, hfg x₀ hx₀ b hb, hfg x₀ hx₀ b₀ hb₀]
  ring

/-- If `F_x` approximates the slice `G (·) 0` within `ε_x` and `F_b` approximates the shifted
slice `G x₀ (·) - G x₀ 0` within `ε_b` for an additively separable function `G x b = f x + g b`
with `g 0 = 0`, then `F_x x + F_b b` approximates `G x b` within `ε_x + ε_b`. -/
theorem additive_piecewise_error_bound {G : ℝ → ℝ → ℝ} {f g F_x F_b : ℝ → ℝ}
    (hG : ∀ x b, G x b = f x + g b) (hg0 : g 0 = 0) {x₀ x b ε_x ε_b : ℝ}
    (hx : |F_x x - G x 0| ≤ ε_x) (hb : |F_b b - (G x₀ b - G x₀ 0)| ≤ ε_b) :
    |(F_x x + F_b b) - G x b| ≤ ε_x + ε_b := by
  have hrecon : G x b = G x 0 + (G x₀ b - G x₀ 0) :=
    additive_slice_reconstruction_zero hG hg0 x₀ x b
  have hdiff :
      (F_x x + F_b b) - G x b = (F_x x - G x 0) + (F_b b - (G x₀ b - G x₀ 0)) := by
    rw [hrecon]
    ring
  rw [hdiff]
  exact (abs_add_le _ _).trans (add_le_add hx hb)

/-- General reference-point error bound for slice approximations on a product domain `X × B`. -/
theorem additive_slice_error_boundOn {G : ℝ → ℝ → ℝ} {X B : Set ℝ} {F_x F_b : ℝ → ℝ}
    (hG : IsAdditivelySeparableOn G X B) {x₀ b₀ x b ε_x ε_b : ℝ}
    (hx₀ : x₀ ∈ X) (hb₀ : b₀ ∈ B) (hx : x ∈ X) (hb : b ∈ B)
    (hFx : |F_x x - G x b₀| ≤ ε_x) (hFb : |F_b b - (G x₀ b - G x₀ b₀)| ≤ ε_b) :
    |(F_x x + F_b b) - G x b| ≤ ε_x + ε_b := by
  have hrecon := additive_slice_reconstructionOn hG hx₀ hb₀ hx hb
  have hdiff :
      (F_x x + F_b b) - G x b = (F_x x - G x b₀) + (F_b b - (G x₀ b - G x₀ b₀)) := by
    rw [hrecon]
    ring
  rw [hdiff]
  exact (abs_add_le _ _).trans (add_le_add hFx hFb)

/-! ### Concrete Non-Composite and Composite Runtime Examples -/

/-- Non-composite two-variable runtime function `G(x, b) = log₂ x + b`. -/
noncomputable def log2AddRuntime (x b : ℝ) : ℝ :=
  Real.logb 2 x + b

/-- Defining equation for `log2AddRuntime`. -/
theorem log2AddRuntime_def (x b : ℝ) :
    log2AddRuntime x b = Real.logb 2 x + b :=
  rfl

@[simp, grind =]
theorem log2AddRuntime_apply (x b : ℝ) :
    log2AddRuntime x b = Real.logb 2 x + b :=
  rfl

/-- Composite two-variable runtime function `M(x, b) = log₂ x / b`. -/
noncomputable def log2DivRuntime (x b : ℝ) : ℝ :=
  Real.logb 2 x / b

/-- Defining equation for `log2DivRuntime`. -/
theorem log2DivRuntime_def (x b : ℝ) :
    log2DivRuntime x b = Real.logb 2 x / b :=
  rfl

@[simp, grind =]
theorem log2DivRuntime_apply (x b : ℝ) :
    log2DivRuntime x b = Real.logb 2 x / b :=
  rfl

/-- The non-composite runtime `log2AddRuntime` is globally additively separable and restricts at
`b = 0` to `x ↦ Real.logb 2 x`. -/
theorem log2AddRuntime_separable :
    IsAdditivelySeparable log2AddRuntime ∧ ∀ x, log2AddRuntime x 0 = Real.logb 2 x := by
  refine ⟨⟨fun x ↦ Real.logb 2 x, fun b ↦ b, fun x b ↦ rfl⟩, fun x ↦ ?_⟩
  simp

/-- The composite runtime `log2DivRuntime` fails the translation condition on `(0, ∞) × (0, ∞)`
and is therefore not additively separable on `(0, ∞) × (0, ∞)`. -/
theorem log2DivRuntime_not_separable_pos :
    ¬ IsAdditivelySeparableOn log2DivRuntime (Set.Ioi 0) (Set.Ioi 0) := by
  have hx₁ : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hx₂ : (4 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hb₁ : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hb₂ : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  refine theorem_2_1_non_translation_not_separable hx₁ hx₂ hb₁ hb₂ ?_
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have hlog4 : Real.logb 2 4 = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.logb_pow, hlog2]
    norm_num
  rw [log2DivRuntime_apply, log2DivRuntime_apply, log2DivRuntime_apply,
    log2DivRuntime_apply, hlog2, hlog4]
  norm_num

/-- Setting `b = 0` in `log2DivRuntime` does not recover `Real.logb 2 x` whenever `0 < x` and
`x ≠ 1`. -/
theorem log2DivRuntime_zero_ne_of_pos_of_ne_one {x : ℝ} (hx_pos : 0 < x) (hx_ne : x ≠ 1) :
    log2DivRuntime x 0 ≠ Real.logb 2 x := by
  rw [log2DivRuntime_apply, div_zero, ne_comm]
  exact Real.logb_ne_zero_of_pos_of_ne_one one_lt_two hx_pos hx_ne

/-- At `x = 2` and `b = 0`, `log2DivRuntime 2 0` differs from `Real.logb 2 2`. -/
theorem log2DivRuntime_zero_ne : log2DivRuntime 2 0 ≠ Real.logb 2 2 :=
  log2DivRuntime_zero_ne_of_pos_of_ne_one (by norm_num) (by norm_num)

/-! ### Segment Integral-Mean Quadratic Equation -/

/-- Closed-form evaluation of the interval integral of a quadratic polynomial
`a * t ^ 2 + b * t + c` over `x₁..x₂`. -/
theorem intervalIntegral_quadratic (a b c x₁ x₂ : ℝ) :
    ∫ t in x₁..x₂, (a * t ^ 2 + b * t + c) =
      (a / 3 * x₂ ^ 3 + b / 2 * x₂ ^ 2 + c * x₂) -
        (a / 3 * x₁ ^ 3 + b / 2 * x₁ ^ 2 + c * x₁) := by
  let F : ℝ → ℝ := fun t ↦ a / 3 * t ^ 3 + b / 2 * t ^ 2 + c * t
  have hderiv : ∀ t ∈ Set.uIcc x₁ x₂, HasDerivAt F (a * t ^ 2 + b * t + c) t := by
    intro t _
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      convert hid.mul hid using 1
      · ext u; dsimp; ring
      · ring
    have hcube : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * t ^ 2) t := by
      convert hsq.mul hid using 1
      · ext u; dsimp; ring
      · ring
    have h1 : HasDerivAt (fun u : ℝ ↦ a / 3 * u ^ 3) (a * t ^ 2) t := by
      convert hcube.const_mul (a / 3) using 1
      ring
    have h2 : HasDerivAt (fun u : ℝ ↦ b / 2 * u ^ 2) (b * t) t := by
      convert hsq.const_mul (b / 2) using 1
      ring
    have h3 : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
      simpa using hid.const_mul c
    exact (h1.add h2).add h3
  have hint : IntervalIntegrable (fun t : ℝ ↦ a * t ^ 2 + b * t + c) volume x₁ x₂ :=
    (by fun_prop : Continuous fun t : ℝ ↦ a * t ^ 2 + b * t + c).intervalIntegrable x₁ x₂
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- By the integral mean value theorem, on any non-degenerate interval `[x₁, x₂]` (`x₁ < x₂`), a
quadratic `a * t ^ 2 + b * t + c` attains its segment integral mean at some `δ ∈ Set.Icc x₁ x₂`. -/
theorem exists_quadratic_eq_segmentMean (a b c x₁ x₂ : ℝ) (hx : x₁ < x₂) :
    ∃ δ ∈ Set.Icc x₁ x₂,
      a * δ ^ 2 + b * δ + c =
        (∫ t in x₁..x₂, (a * t ^ 2 + b * t + c)) / (x₂ - x₁) := by
  let f : ℝ → ℝ := fun t ↦ a * t ^ 2 + b * t + c
  let F : ℝ → ℝ := fun x ↦ ∫ t in x₁..x, f t
  have hf_cont : Continuous f := by fun_prop
  have hderiv : ∀ x : ℝ, HasDerivAt F (f x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable x₁ x)
      (hf_cont.stronglyMeasurableAtFilter volume (nhds x))
      hf_cont.continuousAt
  have hF_cont : ContinuousOn F (Set.Icc x₁ x₂) :=
    fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ_mem, hδ_slope⟩ :=
    exists_hasDerivAt_eq_slope F f hx hF_cont (fun x _ ↦ hderiv x)
  refine ⟨δ, Set.Ioo_subset_Icc_self hδ_mem, ?_⟩
  have hF_x₁ : F x₁ = 0 := intervalIntegral.integral_same
  rw [hF_x₁, sub_zero] at hδ_slope
  exact hδ_slope

/-- When `0 < x₁ < x₂`, the point `δ ∈ Set.Icc x₁ x₂` attaining the segment integral mean is
strictly positive. -/
theorem exists_pos_quadratic_eq_segmentMean (a b c x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx : x₁ < x₂) :
    ∃ δ ∈ Set.Icc x₁ x₂, 0 < δ ∧
      a * δ ^ 2 + b * δ + c =
        (∫ t in x₁..x₂, (a * t ^ 2 + b * t + c)) / (x₂ - x₁) := by
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := exists_quadratic_eq_segmentMean a b c x₁ x₂ hx
  exact ⟨δ, hδ_mem, hx₁.trans_le hδ_mem.1, hδ_eq⟩

/-- For any non-degenerate segment `[x₁, x₂]` (`x₁ < x₂`), the shifted quadratic discriminant
`b ^ 2 - 4 * a * (c - μ)` at the segment integral mean
`μ = (∫ t in x₁..x₂, (a * t ^ 2 + b * t + c)) / (x₂ - x₁)` is nonnegative. -/
theorem discriminant_segmentMean_nonneg (a b c x₁ x₂ : ℝ) (hx : x₁ < x₂) :
    0 ≤ b ^ 2 - 4 * a * (c - (∫ t in x₁..x₂, (a * t ^ 2 + b * t + c)) / (x₂ - x₁)) := by
  obtain ⟨δ, -, hδ⟩ := exists_quadratic_eq_segmentMean a b c x₁ x₂ hx
  have hdisc :
      b ^ 2 - 4 * a * (c - (∫ t in x₁..x₂, (a * t ^ 2 + b * t + c)) / (x₂ - x₁)) =
        (2 * a * δ + b) ^ 2 := by
    rw [← hδ]
    ring
  rw [hdisc]
  exact sq_nonneg _

/-- Quadratic formula characterization of `a * δ ^ 2 + b * δ + c = μ` when `a ≠ 0` and the
shifted discriminant `b ^ 2 - 4 * a * (c - μ)` is nonnegative. -/
theorem quadratic_eq_iff_formula {a b c δ μ : ℝ} (ha : a ≠ 0)
    (hdisc : 0 ≤ b ^ 2 - 4 * a * (c - μ)) :
    a * δ ^ 2 + b * δ + c = μ ↔
      δ = (-b + Real.sqrt (b ^ 2 - 4 * a * (c - μ))) / (2 * a) ∨
        δ = (-b - Real.sqrt (b ^ 2 - 4 * a * (c - μ))) / (2 * a) := by
  have hquad : a * δ ^ 2 + b * δ + c = μ ↔ a * (δ * δ) + b * δ + (c - μ) = 0 := by
    rw [sq, ← sub_eq_zero]
    ring_nf
  have hsqrt :
      discrim a b (c - μ) =
        Real.sqrt (b ^ 2 - 4 * a * (c - μ)) * Real.sqrt (b ^ 2 - 4 * a * (c - μ)) := by
    rw [discrim, Real.mul_self_sqrt hdisc]
  rw [hquad, quadratic_eq_zero_iff ha hsqrt δ]

/-- Quadratic formula characterization for the segment integral-mean equation on any
non-degenerate interval `[x₁, x₂]` (`x₁ < x₂`) when `a ≠ 0`. -/
theorem quadratic_eq_segmentMean_iff_formula {a b c x₁ x₂ δ : ℝ} (ha : a ≠ 0) (hx : x₁ < x₂) :
    a * δ ^ 2 + b * δ + c = (∫ t in x₁..x₂, (a * t ^ 2 + b * t + c)) / (x₂ - x₁) ↔
      δ = (-b + Real.sqrt (b ^ 2 - 4 * a *
            (c - (∫ t in x₁..x₂, (a * t ^ 2 + b * t + c)) / (x₂ - x₁)))) / (2 * a) ∨
        δ = (-b - Real.sqrt (b ^ 2 - 4 * a *
            (c - (∫ t in x₁..x₂, (a * t ^ 2 + b * t + c)) / (x₂ - x₁)))) / (2 * a) :=
  quadratic_eq_iff_formula ha (discriminant_segmentMean_nonneg a b c x₁ x₂ hx)

/-! ### Big-Theta Scaling and Translation Invariance -/

/-- Multiplying a real-valued function by a nonzero constant `k` preserves its `Θ`-asymptotic
class along `Filter.atTop`. -/
theorem isTheta_const_mul_atTop {k : ℝ} (hk : k ≠ 0) (T : ℝ → ℝ) :
    (fun x ↦ k * T x) =Θ[Filter.atTop] T := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound |k| (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  · refine Asymptotics.IsBigO.of_bound |k|⁻¹ (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, ← mul_assoc,
      inv_mul_cancel₀ (abs_ne_zero.mpr hk), one_mul]

/-- Affine transformation `x ↦ k * T x + C` preserves the `Θ`-asymptotic class of `T` along
`Filter.atTop` whenever `k ≠ 0` and `‖T x‖ → ∞`. -/
theorem isTheta_const_mul_add_of_tendsto_norm {k C : ℝ} {T : ℝ → ℝ} (hk : k ≠ 0)
    (hT : Filter.Tendsto (fun x ↦ ‖T x‖) Filter.atTop Filter.atTop) :
    (fun x ↦ k * T x + C) =Θ[Filter.atTop] T := by
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (|k| + |C|) ?_
    filter_upwards [hT.eventually_ge_atTop 1] with x hx
    calc
      ‖k * T x + C‖ ≤ ‖k * T x‖ + ‖C‖ := norm_add_le _ _
      _ = |k| * ‖T x‖ + |C| := by simp only [Real.norm_eq_abs, abs_mul]
      _ ≤ |k| * ‖T x‖ + |C| * ‖T x‖ := by
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg C) hx
      _ = (|k| + |C|) * ‖T x‖ := by ring
  · refine Asymptotics.IsBigO.of_bound (2 / |k|) ?_
    filter_upwards [hT.eventually_ge_atTop (2 * |C| / |k|)] with x hx
    have hmul : 2 * |C| ≤ ‖T x‖ * |k| := (div_le_iff₀ hk_pos).mp hx
    have hC_le : |C| ≤ (|k| / 2) * ‖T x‖ := by linarith
    have hlow : (|k| / 2) * ‖T x‖ ≤ ‖k * T x + C‖ := by
      have hrev : ‖k * T x‖ - ‖C‖ ≤ ‖k * T x + C‖ := by
        simpa [sub_eq_add_neg] using norm_sub_norm_le (k * T x) (-C)
      simp only [Real.norm_eq_abs, abs_mul] at hC_le hrev ⊢
      linarith
    calc
      ‖T x‖ = (2 / |k|) * ((|k| / 2) * ‖T x‖) := by
        field_simp [hk_pos.ne']
      _ ≤ (2 / |k|) * ‖k * T x + C‖ := by
        gcongr

/-- Affine transformation `x ↦ k * T x + C` preserves the `Θ`-asymptotic class of `T` along
`Filter.atTop` whenever `k ≠ 0` and `T x → ∞`. -/
theorem isTheta_const_mul_add_of_tendsto {k C : ℝ} {T : ℝ → ℝ} (hk : k ≠ 0)
    (hT : Filter.Tendsto T Filter.atTop Filter.atTop) :
    (fun x ↦ k * T x + C) =Θ[Filter.atTop] T :=
  isTheta_const_mul_add_of_tendsto_norm hk (tendsto_abs_atTop_atTop.comp hT)

end Papers.arxiv_2012_01420
