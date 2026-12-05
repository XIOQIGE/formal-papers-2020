module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, "Semi-discrete
Grüss-Voronovskaya-type and Grüss-type estimates for Bernstein-Kantorovich polynomials",
arXiv:2010.02697 (v1), https://arxiv.org/abs/2010.02697v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/
public import Papers.arxiv_2010_02697.SemiDiscreteVoronovskaya

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Semi-Discrete Grüss–Voronovskaya-Type and Perturbed Grüss-Type Estimates

This module formalizes in Lean with standard Lean axioms the main results of Section 2 of
Sorin G. Gal, *Semi-discrete Grüss-Voronovskaya-type and Grüss-type estimates for
Bernstein-Kantorovich polynomials* (`arXiv:2010.02697v1`):
- Divided differences $[x, y; f] = (f(x) - f(y)) / (x - y)$ and their product decomposition.
- The algebraic decomposition identity and the main semi-discrete quantitative
  Grüss–Voronovskaya-type estimate for $f, g \in C^2([0, 1])$, $n \in \mathbb{N}$, and distinct
  $x, y \in [0, 1]$.
- The diagonal ($y \to x$) quantitative Grüss–Voronovskaya estimate on $C^2([0, 1])$ and the
  uniform $\mathcal{O}(1 / \sqrt{n})$ Grüss–Voronovskaya asymptotic bound for $f, g \in C^3([0, 1])$
  recapturing Theorem 5.1 of Acu–Gonska (2019).
- The perturbed (discrete) Grüss-type estimate for distinct $x, y \in [0, 1]$ and the uniform
  $\mathcal{O}(1 / n)$ Grüss-type bound for $f, g \in C^2([0, 1])$ matching Theorem 4.2 of
  Acu–Gonska (2019).
- Non-vacuity specialization on concrete smooth test functions on $[0, 1]$.

## Main declarations
- `Papers.arxiv_2010_02697.dividedDiff`, `Papers.arxiv_2010_02697.dividedDiff_def`,
  `Papers.arxiv_2010_02697.dividedDiff_mul`: first-order divided difference $[x, y; f]$ and its
  Leibniz product rule.
- `Papers.arxiv_2010_02697.semiDiscrete_gruss_voronovskaya_identity`: exact algebraic
  decomposition in the proof of the main theorem.
- `Papers.arxiv_2010_02697.abs_semiDiscrete_gruss_voronovskaya`: main semi-discrete
  Grüss–Voronovskaya-type inequality on $C^2([0, 1])$.
- `Papers.arxiv_2010_02697.abs_gruss_voronovskaya_c2`,
  `Papers.arxiv_2010_02697.isBigO_sSup_gruss_voronovskaya_c3`: diagonal ($y \to x$) quantitative
  estimate and uniform $\mathcal{O}(1 / \sqrt{n})$ Grüss–Voronovskaya estimate on $C^3([0, 1])$.
- `Papers.arxiv_2010_02697.abs_perturbed_gruss_estimate`,
  `Papers.arxiv_2010_02697.isBigO_sSup_gruss_c2`: perturbed discrete Grüss-type inequality and
  uniform $\mathcal{O}(1 / n)$ Grüss-type bound on $C^2([0, 1])$.
- `Papers.arxiv_2010_02697.abs_semiDiscrete_gruss_voronovskaya_linear_quadratic`: non-vacuity
  specialization to $f(t) = t$ and $g(t) = t^2$ at $x = 1/3$, $y = 2/3$.

## Source correspondence
- `main.tex`, Section 2, lines 143–174: main
  semi-discrete Grüss–Voronovskaya-type theorem and algebraic decomposition proof.
- `main.tex`, Section 2, lines 175–183 (Remark 2.2): limit
  $y \to x$, Acu–Gonska $C^2$ bound, and uniform $\mathcal{O}(1 / \sqrt{n})$ estimate for
  $f, g \in C^3([0, 1])$.
- `main.tex`, Section 2, lines 184–211 (Remark 2.3): perturbed
  (discrete) Grüss-type inequality and uniform $\mathcal{O}(1 / n)$ estimate for
  $f, g \in C^2([0, 1])$.

## Formalization Notes
- `main.tex`, line 133: `p_{n, k}(x){n\choose k}x^{k}(1-x)^{n-k}`
  omits the `=` sign.
- `main.tex`, line 177 (Remark 2.2): states the Acu–Gonska bound
  with $1 / (2 n)$ for $n \in \mathbb{N}$ where $1 \le n$ is intended (`1 ≤ n` is assumed in the
  uniform $\mathcal{O}(1 / \sqrt{n})$ asymptotic step).
- `main.tex`, line 192 (Remark 2.3): cites `Theorem 2.1` while the
  theorem environment at line 143 carries .
-/

@[expose] public section

open Filter _root_.Polynomial PaperLib.Polynomial Set
open scoped Topology unitInterval

namespace Papers.arxiv_2010_02697

section DividedDifferences

/-- First-order divided difference $[x, y; f] = \frac{f(x) - f(y)}{x - y}$ from Section 2 of
`arXiv:2010.02697v1`. -/
noncomputable def dividedDiff (x y : ℝ) (f : ℝ → ℝ) : ℝ :=
  (f x - f y) / (x - y)

/-- Definitional equation for `Papers.arxiv_2010_02697.dividedDiff`. -/
lemma dividedDiff_def (x y : ℝ) (f : ℝ → ℝ) :
    dividedDiff x y f = (f x - f y) / (x - y) :=
  rfl

/-- Leibniz product identity for divided differences: for $x \ne y$,
$[x, y; f g] - g(x) [x, y; f] - f(x) [x, y; g] = -(x - y) [x, y; f] [x, y; g]$. -/
theorem dividedDiff_mul {x y : ℝ} (hxy : x ≠ y) (f g : ℝ → ℝ) :
    dividedDiff x y (f * g) - g x * dividedDiff x y f - f x * dividedDiff x y g =
      -(x - y) * (dividedDiff x y f * dividedDiff x y g) := by
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  simp only [dividedDiff_def, Pi.mul_apply]
  field_simp [hne]
  ring

end DividedDifferences

section MainTheorem

/-- Exact algebraic decomposition of the semi-discrete Grüss–Voronovskaya remainder for
$f, g \in C^2([0, 1])$ and $x \ne y$, matching the identity in the proof of the main theorem of
Section 2 of `arXiv:2010.02697v1`. -/
theorem semiDiscrete_gruss_voronovskaya_identity {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1))
    (n : ℕ) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≠ y) :
    (bernsteinKantorovich n (f * g)).eval x -
        (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x +
        (x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) *
          (dividedDiff x y f * dividedDiff x y g -
            derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x) -
        bernsteinKantorovichF n x *
          derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x =
      (((bernsteinKantorovich n (f * g)).eval x - (f * g) x -
          (1 - 2 * x) / (2 * ((n : ℝ) + 1)) * dividedDiff x y (f * g)) -
        bernsteinKantorovichE n x y *
          (iteratedDerivWithin 2 (f * g) (Set.Icc (0 : ℝ) 1) x / 2)) -
      g x * (((bernsteinKantorovich n f).eval x - f x -
          (1 - 2 * x) / (2 * ((n : ℝ) + 1)) * dividedDiff x y f) -
        bernsteinKantorovichE n x y *
          (iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) x / 2)) -
      f x * (((bernsteinKantorovich n g).eval x - g x -
          (1 - 2 * x) / (2 * ((n : ℝ) + 1)) * dividedDiff x y g) -
        bernsteinKantorovichE n x y *
          (iteratedDerivWithin 2 g (Set.Icc (0 : ℝ) 1) x / 2)) +
      ((bernsteinKantorovich n f).eval x - f x) *
        (g x - (bernsteinKantorovich n g).eval x) := by
  have hdd : dividedDiff x y (f * g) =
      g x * dividedDiff x y f + f x * dividedDiff x y g -
        (x - y) * (dividedDiff x y f * dividedDiff x y g) := by
    linarith [dividedDiff_mul hxy f g]
  rw [hdd, iteratedDerivWithin_two_mul_Icc hf hg hx, bernsteinKantorovichE_eq_add_F, Pi.mul_apply]
  ring

/-- **Semi-discrete Grüss–Voronovskaya-type estimate for Bernstein–Kantorovich polynomials**
(Sorin G. Gal, `arXiv:2010.02697v1`, Section 2, ): for all $f, g \in C^2([0, 1])$,
$n \in \mathbb{N}$, and distinct $x, y \in [0, 1]$, the Chebyshev functional discrepancy
$K_n(f g)(x) - K_n(f)(x) K_n(g)(x)$ corrected by the divided-difference drift and second-moment
diagonal terms is quantitatively bounded by the moduli of continuity of $(f g)''$, $f''$, and
$g''$ at scale $|x - y| + 2 \sqrt{6} / \sqrt{n + 1}$ plus $|K_n(f)(x) - f(x)| |K_n(g)(x) - g(x)|$.
-/
theorem abs_semiDiscrete_gruss_voronovskaya {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1))
    (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≠ y) :
    |(bernsteinKantorovich n (f * g)).eval x -
        (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x +
        (x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) *
          (dividedDiff x y f * dividedDiff x y g -
            derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x) -
        bernsteinKantorovichF n x *
          derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x| ≤
      ((1 / ((n : ℝ) + 1) ^ 2) * (x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) +
        |x - y| * (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1)))) *
      (Metric.modulusOfContinuityOn
          (iteratedDerivWithin 2 (f * g) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
          (|x - y| + 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)) +
        unitSupNorm g * Metric.modulusOfContinuityOn
          (iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
          (|x - y| + 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)) +
        unitSupNorm f * Metric.modulusOfContinuityOn
          (iteratedDerivWithin 2 g (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
          (|x - y| + 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1))) +
      |(bernsteinKantorovich n f).eval x - f x| *
        |(bernsteinKantorovich n g).eval x - g x| := by
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  let δ : ℝ := |x - y| + 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)
  let c : ℝ := (1 / ((n : ℝ) + 1) ^ 2) * (x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) +
    |x - y| * (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1)))
  have hc_nonneg : 0 ≤ c := by
    have hF : 0 ≤ (1 / ((n : ℝ) + 1) ^ 2) * (x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) := by
      simpa only [bernsteinKantorovichF_def] using bernsteinKantorovichF_nonneg (n := n) hx
    have h2 : 0 ≤ |x - y| * (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1))) := by positivity
    dsimp [c]
    linarith
  let D_fg : ℝ := ((bernsteinKantorovich n (f * g)).eval x - (f * g) x -
      (1 - 2 * x) / (2 * ((n : ℝ) + 1)) * dividedDiff x y (f * g)) -
    bernsteinKantorovichE n x y * (iteratedDerivWithin 2 (f * g) S x / 2)
  let D_f : ℝ := ((bernsteinKantorovich n f).eval x - f x -
      (1 - 2 * x) / (2 * ((n : ℝ) + 1)) * dividedDiff x y f) -
    bernsteinKantorovichE n x y * (iteratedDerivWithin 2 f S x / 2)
  let D_g : ℝ := ((bernsteinKantorovich n g).eval x - g x -
      (1 - 2 * x) / (2 * ((n : ℝ) + 1)) * dividedDiff x y g) -
    bernsteinKantorovichE n x y * (iteratedDerivWithin 2 g S x / 2)
  have hD_fg : |D_fg| ≤ c * Metric.modulusOfContinuityOn (iteratedDerivWithin 2 (f * g) S) S δ := by
    simpa only [D_fg, dividedDiff_def, S, c, δ] using
      abs_eval_bernsteinKantorovich_semiDiscrete_voronovskaya
        (contDiffOn_two_mul_Icc hf hg) n hx hy hxy
  have hD_f : |D_f| ≤ c * Metric.modulusOfContinuityOn (iteratedDerivWithin 2 f S) S δ := by
    simpa only [D_f, dividedDiff_def, S, c, δ] using
      abs_eval_bernsteinKantorovich_semiDiscrete_voronovskaya hf n hx hy hxy
  have hD_g : |D_g| ≤ c * Metric.modulusOfContinuityOn (iteratedDerivWithin 2 g S) S δ := by
    simpa only [D_g, dividedDiff_def, S, c, δ] using
      abs_eval_bernsteinKantorovich_semiDiscrete_voronovskaya hg n hx hy hxy
  have hgx_le : |g x| ≤ unitSupNorm g := abs_le_unitSupNorm hg.continuousOn hx
  have hfx_le : |f x| ≤ unitSupNorm f := abs_le_unitSupNorm hf.continuousOn hx
  rw [semiDiscrete_gruss_voronovskaya_identity hf hg n hx hxy]
  have htri :
      |D_fg - g x * D_f - f x * D_g +
          ((bernsteinKantorovich n f).eval x - f x) * (g x - (bernsteinKantorovich n g).eval x)| ≤
        |D_fg| + |g x| * |D_f| + |f x| * |D_g| +
          |(bernsteinKantorovich n f).eval x - f x| *
            |(bernsteinKantorovich n g).eval x - g x| := by
    calc
      |D_fg - g x * D_f - f x * D_g +
          ((bernsteinKantorovich n f).eval x - f x) * (g x - (bernsteinKantorovich n g).eval x)|
        ≤ |D_fg - g x * D_f - f x * D_g| +
            |((bernsteinKantorovich n f).eval x - f x) *
              (g x - (bernsteinKantorovich n g).eval x)| := abs_add_le _ _
      _ ≤ (|D_fg - g x * D_f| + |f x * D_g|) +
            |((bernsteinKantorovich n f).eval x - f x) *
              (g x - (bernsteinKantorovich n g).eval x)| := by
            gcongr; exact abs_sub _ _
      _ ≤ ((|D_fg| + |g x * D_f|) + |f x * D_g|) +
            |((bernsteinKantorovich n f).eval x - f x) *
              (g x - (bernsteinKantorovich n g).eval x)| := by
            gcongr; exact abs_sub _ _
      _ = |D_fg| + |g x| * |D_f| + |f x| * |D_g| +
            |(bernsteinKantorovich n f).eval x - f x| *
              |(bernsteinKantorovich n g).eval x - g x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_sub_comm (g x)]
  have hg_term : |g x| * |D_f| ≤
      unitSupNorm g * (c * Metric.modulusOfContinuityOn (iteratedDerivWithin 2 f S) S δ) :=
    mul_le_mul hgx_le hD_f (abs_nonneg _) (unitSupNorm_nonneg g)
  have hf_term : |f x| * |D_g| ≤
      unitSupNorm f * (c * Metric.modulusOfContinuityOn (iteratedDerivWithin 2 g S) S δ) :=
    mul_le_mul hfx_le hD_g (abs_nonneg _) (unitSupNorm_nonneg f)
  refine htri.trans
    ((add_le_add (add_le_add (add_le_add hD_fg hg_term) hf_term) le_rfl).trans_eq ?_)
  dsimp [c, S, δ]
  ring

end MainTheorem

section PerturbedAndAsymptoticGruss

/-- **Perturbed (discrete) Grüss-type estimate for Bernstein–Kantorovich polynomials**
(Sorin G. Gal, `arXiv:2010.02697v1`, Section 2, Remark 2.3): for all $f, g \in C^2([0, 1])$,
$n \in \mathbb{N}$, and distinct $x, y \in [0, 1]$, adding $|F_n(x)| |f'(x) g'(x)|$ to the
semi-discrete Grüss–Voronovskaya upper bound controls the perturbed Chebyshev functional
$|K_n(f g)(x) - K_n(f)(x) K_n(g)(x) + (x - y) \frac{1 - 2x}{2(n + 1)} ([x, y; f][x, y; g] -
f'(x) g'(x))|$. -/
theorem abs_perturbed_gruss_estimate {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1))
    (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : x ≠ y) :
    |(bernsteinKantorovich n (f * g)).eval x -
        (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x +
        (x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) *
          (dividedDiff x y f * dividedDiff x y g -
            derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x)| ≤
      ((1 / ((n : ℝ) + 1) ^ 2) * (x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) +
        |x - y| * (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1)))) *
      (Metric.modulusOfContinuityOn
          (iteratedDerivWithin 2 (f * g) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
          (|x - y| + 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)) +
        unitSupNorm g * Metric.modulusOfContinuityOn
          (iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
          (|x - y| + 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)) +
        unitSupNorm f * Metric.modulusOfContinuityOn
          (iteratedDerivWithin 2 g (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
          (|x - y| + 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1))) +
      |(bernsteinKantorovich n f).eval x - f x| *
        |(bernsteinKantorovich n g).eval x - g x| +
      |bernsteinKantorovichF n x| *
        |derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x| := by
  let A : ℝ := (bernsteinKantorovich n (f * g)).eval x -
      (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x +
      (x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) *
        (dividedDiff x y f * dividedDiff x y g -
          derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x)
  let B : ℝ := bernsteinKantorovichF n x *
      derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x
  have htri : |A| ≤ |A - B| + |B| := by
    simpa [sub_add_cancel] using abs_add_le (A - B) B
  have hB : |B| = |bernsteinKantorovichF n x| *
      |derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x| := by
    dsimp [B]
    rw [mul_assoc, abs_mul]
  linarith [abs_semiDiscrete_gruss_voronovskaya hf hg n hx hy hxy, htri, hB]

private lemma tendsto_dividedDiff_nhdsWithin {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun y : ℝ ↦ dividedDiff x y h)
      (𝓝[Set.Icc (0 : ℝ) 1 \ {x}] x)
      (𝓝 (derivWithin h (Set.Icc (0 : ℝ) 1) x)) := by
  have hd : HasDerivWithinAt h (derivWithin h (Set.Icc (0 : ℝ) 1) x) (Set.Icc (0 : ℝ) 1) x :=
    ((hh.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hy.2
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy.2)
  rw [slope_def_field, dividedDiff_def]
  field_simp [hyx, hxy]
  ring

private lemma tendsto_modulusOfContinuityOn_abs_sub_add {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (0 : ℝ) 1)) {x : ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    Tendsto
      (fun y : ℝ ↦ Metric.modulusOfContinuityOn φ (Set.Icc (0 : ℝ) 1) (|x - y| + δ₀))
      (𝓝[Set.Icc (0 : ℝ) 1 \ {x}] x)
      (𝓝 (Metric.modulusOfContinuityOn φ (Set.Icc (0 : ℝ) 1) δ₀)) := by
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  have hbdd : Bornology.IsBounded (φ '' S) :=
    (isCompact_Icc.image_of_continuousOn hφ).isBounded
  have habs_tendsto : Tendsto (fun y : ℝ ↦ |x - y|) (𝓝[S \ {x}] x) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun y : ℝ ↦ |x - y|) (𝓝 x) (𝓝 |x - x|) :=
        (continuous_const.sub continuous_id).abs.tendsto x
      rw [sub_self, abs_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hy.2))
  have hmod0 :
      Tendsto (fun y : ℝ ↦ Metric.modulusOfContinuityOn φ S |x - y|) (𝓝[S \ {x}] x) (𝓝 0) :=
    (Metric.tendsto_modulusOfContinuityOn_of_isCompact isCompact_Icc hφ).comp habs_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using hmod0.add tendsto_const_nhds) ?_ ?_
  · filter_upwards with y
    exact Metric.modulusOfContinuityOn_mono hbdd (le_add_of_nonneg_left (abs_nonneg _))
  · filter_upwards with y
    exact Metric.modulusOfContinuityOn_scale_add_le (convex_Icc (0 : ℝ) 1) hbdd
      (abs_nonneg _) hδ₀.le

private lemma neBot_nhdsWithin_Icc_diff_singleton {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (𝓝[Set.Icc (0 : ℝ) 1 \ {x}] x).NeBot := by
  have hinv : Tendsto (fun k : ℕ ↦ 1 / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine (by simpa using h1.const_mul (1 / 2 : ℝ) :
      Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0)).congr fun k ↦ ?_
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk1]
  rcases le_or_gt x (1 / 2 : ℝ) with hle | hgt
  · let u : ℕ → ℝ := fun k ↦ x + 1 / (2 * ((k : ℝ) + 1))
    have hu_lim : Tendsto u atTop (𝓝 x) := by
      simpa [u] using tendsto_const_nhds.add hinv
    have hu_mem : ∀ k : ℕ, u k ∈ Set.Icc (0 : ℝ) 1 \ {x} := fun k ↦ by
      have hk_pos : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
      have hk_le : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨⟨by dsimp [u]; linarith [hx.1], by dsimp [u]; linarith⟩, ?_⟩
      intro hyx
      rw [Set.mem_singleton_iff] at hyx
      dsimp [u] at hyx
      linarith
    exact (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Filter.Eventually.of_forall hu_mem⟩).neBot
  · let u : ℕ → ℝ := fun k ↦ x - 1 / (2 * ((k : ℝ) + 1))
    have hu_lim : Tendsto u atTop (𝓝 x) := by
      simpa [u] using tendsto_const_nhds.sub hinv
    have hu_mem : ∀ k : ℕ, u k ∈ Set.Icc (0 : ℝ) 1 \ {x} := fun k ↦ by
      have hk_pos : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) := by positivity
      have hk_le : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨⟨by dsimp [u]; linarith, by dsimp [u]; linarith [hx.2]⟩, ?_⟩
      intro hyx
      rw [Set.mem_singleton_iff] at hyx
      dsimp [u] at hyx
      linarith
    exact (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Filter.Eventually.of_forall hu_mem⟩).neBot

/-- **Diagonal ($y \to x$) quantitative Grüss–Voronovskaya-type estimate on $C^2([0, 1])$**
(Sorin G. Gal, `arXiv:2010.02697v1`, Section 2, Remarks 2.2 and 2.3): passing to the limit
$y \to x$ ($y \in [0, 1] \setminus \{x\}$) in the semi-discrete Grüss–Voronovskaya inequality
eliminates the divided-difference drift term and yields the diagonal bound with leading kernel
$F_n(x)$. -/
theorem abs_gruss_voronovskaya_c2 {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1))
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinKantorovich n (f * g)).eval x -
        (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x -
        bernsteinKantorovichF n x *
          derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x| ≤
      bernsteinKantorovichF n x *
        (Metric.modulusOfContinuityOn
            (iteratedDerivWithin 2 (f * g) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
            (2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)) +
          unitSupNorm g * Metric.modulusOfContinuityOn
            (iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
            (2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)) +
          unitSupNorm f * Metric.modulusOfContinuityOn
            (iteratedDerivWithin 2 g (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
            (2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1))) +
      |(bernsteinKantorovich n f).eval x - f x| *
        |(bernsteinKantorovich n g).eval x - g x| := by
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  let l : Filter ℝ := 𝓝[S \ {x}] x
  have hl : l.NeBot := neBot_nhdsWithin_Icc_diff_singleton hx
  have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  let δ₀ : ℝ := 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)
  have hδ₀ : 0 < δ₀ := by positivity
  have hsub_tendsto : Tendsto (fun y : ℝ ↦ x - y) l (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ x - y) (𝓝 x) (𝓝 (x - x)) :=
      (continuous_const.sub continuous_id).tendsto x
    rw [sub_self] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have habs_tendsto : Tendsto (fun y : ℝ ↦ |x - y|) l (𝓝 0) := by
    simpa using hsub_tendsto.abs
  have hdd_prod :
      Tendsto (fun y : ℝ ↦ dividedDiff x y f * dividedDiff x y g -
          derivWithin f S x * derivWithin g S x) l (𝓝 0) := by
    have hmul := (tendsto_dividedDiff_nhdsWithin hf hx).mul
      (tendsto_dividedDiff_nhdsWithin hg hx)
    have hsub := hmul.sub (tendsto_const_nhds (x := derivWithin f S x * derivWithin g S x))
    rwa [sub_self] at hsub
  have hdrift_tendsto :
      Tendsto (fun y : ℝ ↦ (x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) *
          (dividedDiff x y f * dividedDiff x y g - derivWithin f S x * derivWithin g S x))
        l (𝓝 0) := by
    simpa using ((hsub_tendsto.mul tendsto_const_nhds).mul hdd_prod)
  let L₀ : ℝ := (bernsteinKantorovich n (f * g)).eval x -
      (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x -
      bernsteinKantorovichF n x * derivWithin f S x * derivWithin g S x
  have hlhs_tendsto :
      Tendsto (fun y : ℝ ↦ |(bernsteinKantorovich n (f * g)).eval x -
          (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x +
          (x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) *
            (dividedDiff x y f * dividedDiff x y g - derivWithin f S x * derivWithin g S x) -
          bernsteinKantorovichF n x * derivWithin f S x * derivWithin g S x|)
        l (𝓝 |L₀|) := by
    have hinner :
        Tendsto (fun y : ℝ ↦ L₀ +
            (x - y) * ((1 - 2 * x) / (2 * ((n : ℝ) + 1))) *
              (dividedDiff x y f * dividedDiff x y g - derivWithin f S x * derivWithin g S x))
          l (𝓝 L₀) := by
      simpa using tendsto_const_nhds.add hdrift_tendsto
    refine hinner.abs.congr fun y ↦ ?_
    dsimp [L₀]
    ring_nf
  have hcoeff_tendsto :
      Tendsto (fun y : ℝ ↦ (1 / ((n : ℝ) + 1) ^ 2) * (x * (1 - x) * ((n : ℝ) - 1) + 1 / 3) +
          |x - y| * (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1))))
        l (𝓝 (bernsteinKantorovichF n x)) := by
    have h0 :
        Tendsto (fun y : ℝ ↦ bernsteinKantorovichF n x +
            |x - y| * (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1))))
          l (𝓝 (bernsteinKantorovichF n x)) := by
      simpa using tendsto_const_nhds.add (habs_tendsto.mul tendsto_const_nhds)
    simpa only [bernsteinKantorovichF_def] using h0
  have hfg2 : ContinuousOn (iteratedDerivWithin 2 (f * g) S) S :=
    (contDiffOn_two_mul_Icc hf hg).continuousOn_iteratedDerivWithin le_rfl huniq
  have hf2 : ContinuousOn (iteratedDerivWithin 2 f S) S :=
    hf.continuousOn_iteratedDerivWithin le_rfl huniq
  have hg2 : ContinuousOn (iteratedDerivWithin 2 g S) S :=
    hg.continuousOn_iteratedDerivWithin le_rfl huniq
  have hmod_sum :
      Tendsto (fun y : ℝ ↦
          Metric.modulusOfContinuityOn (iteratedDerivWithin 2 (f * g) S) S (|x - y| + δ₀) +
            unitSupNorm g *
              Metric.modulusOfContinuityOn (iteratedDerivWithin 2 f S) S (|x - y| + δ₀) +
            unitSupNorm f *
              Metric.modulusOfContinuityOn (iteratedDerivWithin 2 g S) S (|x - y| + δ₀))
        l (𝓝 (Metric.modulusOfContinuityOn (iteratedDerivWithin 2 (f * g) S) S δ₀ +
            unitSupNorm g * Metric.modulusOfContinuityOn (iteratedDerivWithin 2 f S) S δ₀ +
            unitSupNorm f * Metric.modulusOfContinuityOn (iteratedDerivWithin 2 g S) S δ₀)) :=
    ((tendsto_modulusOfContinuityOn_abs_sub_add hfg2 hδ₀).add
      (tendsto_const_nhds.mul (tendsto_modulusOfContinuityOn_abs_sub_add hf2 hδ₀))).add
      (tendsto_const_nhds.mul (tendsto_modulusOfContinuityOn_abs_sub_add hg2 hδ₀))
  have hrhs_tendsto := (hcoeff_tendsto.mul hmod_sum).add
    (tendsto_const_nhds (x := |(bernsteinKantorovich n f).eval x - f x| *
      |(bernsteinKantorovich n g).eval x - g x|))
  refine le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact abs_semiDiscrete_gruss_voronovskaya hf hg n hx hy.1 (Ne.symm hy.2)

private lemma modulusOfContinuityOn_iteratedDerivWithin_two_le_of_contDiffOn_three {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 3 h (Set.Icc (0 : ℝ) 1)) {δ : ℝ} (hδ : 0 ≤ δ) :
    Metric.modulusOfContinuityOn (iteratedDerivWithin 2 h (Set.Icc (0 : ℝ) 1))
        (Set.Icc (0 : ℝ) 1) δ ≤
      unitSupNorm (iteratedDerivWithin 3 h (Set.Icc (0 : ℝ) 1)) * δ := by
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  let h2 : ℝ → ℝ := iteratedDerivWithin 2 h S
  let h3 : ℝ → ℝ := iteratedDerivWithin 3 h S
  have hh3_cont : ContinuousOn h3 S := hh.continuousOn_iteratedDerivWithin le_rfl huniq
  have hh2_diff : DifferentiableOn ℝ h2 S :=
    hh.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) huniq
  have hderiv : ∀ u ∈ S, HasDerivWithinAt (iteratedDerivWithin 2 h S)
      (iteratedDerivWithin (2 + 1) h S u) S u := fun u hu ↦ by
    have hd := (hh2_diff u hu).hasDerivWithinAt
    have heq : iteratedDerivWithin (2 + 1) h S u = derivWithin (iteratedDerivWithin 2 h S) S u :=
      congrFun iteratedDerivWithin_succ u
    rwa [← heq] at hd
  have hlip1 : ∀ u ∈ S, ∀ v ∈ S, ‖iteratedDerivWithin 2 h S u - iteratedDerivWithin 2 h S v‖ ≤
      unitSupNorm h3 * dist u v ^ (1 : ℝ) := fun u hu v hv ↦ by
    have hbound : ∀ w ∈ S, ‖iteratedDerivWithin (2 + 1) h S w‖ ≤ unitSupNorm h3 := fun w hw ↦ by
      simpa only [Real.norm_eq_abs, h3] using abs_le_unitSupNorm hh3_cont hw
    rw [dist_eq_norm, Real.rpow_one]
    exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hv hu
  simpa only [Real.rpow_one] using
    Metric.modulusOfContinuityOn_le_of_holder_nonneg (unitSupNorm_nonneg h3) zero_le_one
      hlip1 hδ

private lemma abs_nat_mul_bernsteinKantorovichF_sub_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(n : ℝ) * bernsteinKantorovichF n x - x * (1 - x)| ≤ 4 / (3 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hid :
      (n : ℝ) * bernsteinKantorovichF n x - x * (1 - x) =
        ((-3 * (n : ℝ) - 1) * (x * (1 - x)) + (n : ℝ) / 3) / ((n : ℝ) + 1) ^ 2 := by
    rw [bernsteinKantorovichF_def]
    field_simp [hn1_pos.ne']
    ring
  rw [hid, abs_div, abs_of_pos (sq_pos_of_pos hn1_pos),
    div_le_div_iff₀ (sq_pos_of_pos hn1_pos) (by positivity)]
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have hxx_le : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * x - 1)]
  have habs_num :
      |(-3 * (n : ℝ) - 1) * (x * (1 - x)) + (n : ℝ) / 3| ≤
        (13 / 12 : ℝ) * (n : ℝ) + 1 / 4 := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith
  have hnum_mul :
      |(-3 * (n : ℝ) - 1) * (x * (1 - x)) + (n : ℝ) / 3| * (3 * (n : ℝ)) ≤
        ((13 / 12 : ℝ) * (n : ℝ) + 1 / 4) * (3 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right habs_num (by positivity)
  nlinarith [sq_nonneg (n : ℝ)]

/-- **Uniform $\mathcal{O}(1 / \sqrt{n})$ Grüss–Voronovskaya-type asymptotic bound on
$C^3([0, 1])$** (Sorin G. Gal, `arXiv:2010.02697v1`, Section 2, Remark 2.2): for $f, g \in
C^3([0, 1])$, combining the diagonal ($y \to x$) Grüss–Voronovskaya bound with the Acu–Gonska
$C^2([0, 1])$ rate $\mathcal{O}(1 / n)$ and Lipschitz continuity of $(f g)''$, $f''$, and $g''$
yields $\sup_{x \in [0, 1]} |n (K_n(f g)(x) - K_n(f)(x) K_n(g)(x)) - x (1 - x) f'(x) g'(x)| =
\mathcal{O}(1 / \sqrt{n})$, recapturing Theorem 5.1 of Acu–Gonska (2019). -/
theorem isBigO_sSup_gruss_voronovskaya_c3 {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 3 g (Set.Icc (0 : ℝ) 1)) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ unitSupNorm (fun x ↦
        (n : ℝ) * ((bernsteinKantorovich n (f * g)).eval x -
            (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x) -
          x * (1 - x) *
            derivWithin f (Set.Icc (0 : ℝ) 1) x * derivWithin g (Set.Icc (0 : ℝ) 1) x))
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  have hf2 : ContDiffOn ℝ 2 f S := hf.of_le (by norm_num)
  have hg2 : ContDiffOn ℝ 2 g S := hg.of_le (by norm_num)
  have hfg3 : ContDiffOn ℝ 3 (f * g) S := hf.mul hg
  let f1 : ℝ → ℝ := derivWithin f S
  let g1 : ℝ → ℝ := derivWithin g S
  let f2 : ℝ → ℝ := iteratedDerivWithin 2 f S
  let g2 : ℝ → ℝ := iteratedDerivWithin 2 g S
  have hf1_cont : ContinuousOn f1 S := by
    simpa only [f1, S, iteratedDerivWithin_one] using
      hf.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) huniq
  have hg1_cont : ContinuousOn g1 S := by
    simpa only [g1, S, iteratedDerivWithin_one] using
      hg.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) huniq
  let L : ℝ := unitSupNorm (iteratedDerivWithin 3 (f * g) S) +
    unitSupNorm g * unitSupNorm (iteratedDerivWithin 3 f S) +
    unitSupNorm f * unitSupNorm (iteratedDerivWithin 3 g S)
  let Bf : ℝ := (1 / 2 : ℝ) * unitSupNorm f1 + (8 / 9 : ℝ) * unitSupNorm f2
  let Bg : ℝ := (1 / 2 : ℝ) * unitSupNorm g1 + (8 / 9 : ℝ) * unitSupNorm g2
  let D : ℝ := unitSupNorm f1 * unitSupNorm g1
  let C : ℝ := (1 / 3 : ℝ) * (2 * Real.sqrt 6 * L) + Bf * Bg + (4 / 3 : ℝ) * D
  have hL_nn : 0 ≤ L := by
    dsimp [L]
    have h1 := unitSupNorm_nonneg (iteratedDerivWithin 3 (f * g) S)
    have h2 := unitSupNorm_nonneg g
    have h3 := unitSupNorm_nonneg (iteratedDerivWithin 3 f S)
    have h4 := unitSupNorm_nonneg f
    have h5 := unitSupNorm_nonneg (iteratedDerivWithin 3 g S)
    positivity
  have hBf_nn : 0 ≤ Bf := by
    dsimp [Bf]; linarith [unitSupNorm_nonneg f1, unitSupNorm_nonneg f2]
  have hBg_nn : 0 ≤ Bg := by
    dsimp [Bg]; linarith [unitSupNorm_nonneg g1, unitSupNorm_nonneg g2]
  have hD_nn : 0 ≤ D := mul_nonneg (unitSupNorm_nonneg f1) (unitSupNorm_nonneg g1)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc
      Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
  have hinv_le_inv_sqrt : 1 / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) hsqrt_le
  have hsup_nonneg : 0 ≤ unitSupNorm (fun x ↦
      (n : ℝ) * ((bernsteinKantorovich n (f * g)).eval x -
          (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x) -
        x * (1 - x) * f1 x * g1 x) :=
    unitSupNorm_nonneg _
  rw [Real.norm_of_nonneg hsup_nonneg, Real.norm_of_nonneg (by positivity)]
  rw [unitSupNorm_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  let δ₀ : ℝ := 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 2 * Real.sqrt 6 * (1 / Real.sqrt (n : ℝ)) := by
    dsimp [δ₀]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hn_pos)
      (Real.sqrt_le_sqrt (by linarith))
  have hmod_sum :
      Metric.modulusOfContinuityOn (iteratedDerivWithin 2 (f * g) S) S δ₀ +
        unitSupNorm g * Metric.modulusOfContinuityOn f2 S δ₀ +
        unitSupNorm f * Metric.modulusOfContinuityOn g2 S δ₀ ≤
      2 * Real.sqrt 6 * L * (1 / Real.sqrt (n : ℝ)) := by
    have hm1 := modulusOfContinuityOn_iteratedDerivWithin_two_le_of_contDiffOn_three hfg3 hδ₀_pos.le
    have hm2 := modulusOfContinuityOn_iteratedDerivWithin_two_le_of_contDiffOn_three hf hδ₀_pos.le
    have hm3 := modulusOfContinuityOn_iteratedDerivWithin_two_le_of_contDiffOn_three hg hδ₀_pos.le
    calc
      Metric.modulusOfContinuityOn (iteratedDerivWithin 2 (f * g) S) S δ₀ +
          unitSupNorm g * Metric.modulusOfContinuityOn f2 S δ₀ +
          unitSupNorm f * Metric.modulusOfContinuityOn g2 S δ₀
        ≤ unitSupNorm (iteratedDerivWithin 3 (f * g) S) * δ₀ +
            unitSupNorm g * (unitSupNorm (iteratedDerivWithin 3 f S) * δ₀) +
            unitSupNorm f * (unitSupNorm (iteratedDerivWithin 3 g S) * δ₀) := by
          gcongr
          · exact unitSupNorm_nonneg g
          · exact unitSupNorm_nonneg f
      _ = L * δ₀ := by dsimp [L]; ring
      _ ≤ L * (2 * Real.sqrt 6 * (1 / Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hδ₀_le hL_nn
      _ = 2 * Real.sqrt 6 * L * (1 / Real.sqrt (n : ℝ)) := by ring
  have hnF_le : (n : ℝ) * bernsteinKantorovichF n x ≤ 1 / 3 := by
    have hF1 := abs_bernsteinKantorovichF_le_div_nat hn hx
    rw [abs_of_nonneg (bernsteinKantorovichF_nonneg hx)] at hF1
    calc
      (n : ℝ) * bernsteinKantorovichF n x ≤ (n : ℝ) * ((1 / 3 : ℝ) * (1 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hF1 hn_pos.le
      _ = 1 / 3 := by field_simp [hn_pos.ne']
  have hKf_le : |(bernsteinKantorovich n f).eval x - f x| ≤ Bf * (1 / (n : ℝ)) := by
    simpa only [Bf, f1, f2, S, unitSupNorm_def, mul_comm, mul_left_comm, mul_assoc] using
      (abs_eval_bernsteinKantorovich_sub_le_acu_gonska hf2 hn hx).trans_eq (by ring)
  have hKg_le : |(bernsteinKantorovich n g).eval x - g x| ≤ Bg * (1 / (n : ℝ)) := by
    simpa only [Bg, g1, g2, S, unitSupNorm_def, mul_comm, mul_left_comm, mul_assoc] using
      (abs_eval_bernsteinKantorovich_sub_le_acu_gonska hg2 hn hx).trans_eq (by ring)
  have hprod_K :
      (n : ℝ) * (|(bernsteinKantorovich n f).eval x - f x| *
        |(bernsteinKantorovich n g).eval x - g x|) ≤ Bf * Bg * (1 / Real.sqrt (n : ℝ)) := by
    calc
      (n : ℝ) * (|(bernsteinKantorovich n f).eval x - f x| *
          |(bernsteinKantorovich n g).eval x - g x|)
        ≤ (n : ℝ) * ((Bf * (1 / (n : ℝ))) * (Bg * (1 / (n : ℝ)))) := by
          gcongr
      _ = Bf * Bg * (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
      _ ≤ Bf * Bg * (1 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_le_inv_sqrt (mul_nonneg hBf_nn hBg_nn)
  have hdiag := abs_gruss_voronovskaya_c2 hf2 hg2 n hx
  have hdiag_mul :
      |(n : ℝ) * ((bernsteinKantorovich n (f * g)).eval x -
          (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x) -
        ((n : ℝ) * bernsteinKantorovichF n x) * f1 x * g1 x| ≤
      ((1 / 3 : ℝ) * (2 * Real.sqrt 6 * L) + Bf * Bg) * (1 / Real.sqrt (n : ℝ)) := by
    have heq :
        (n : ℝ) * ((bernsteinKantorovich n (f * g)).eval x -
            (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x) -
          ((n : ℝ) * bernsteinKantorovichF n x) * f1 x * g1 x =
        (n : ℝ) * ((bernsteinKantorovich n (f * g)).eval x -
            (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x -
            bernsteinKantorovichF n x * f1 x * g1 x) := by ring
    rw [heq, abs_mul, abs_of_nonneg hn_pos.le]
    have h1 := mul_le_mul_of_nonneg_left hdiag hn_pos.le
    have h2 :
        (n : ℝ) * (bernsteinKantorovichF n x *
          (Metric.modulusOfContinuityOn (iteratedDerivWithin 2 (f * g) S) S δ₀ +
            unitSupNorm g * Metric.modulusOfContinuityOn f2 S δ₀ +
            unitSupNorm f * Metric.modulusOfContinuityOn g2 S δ₀)) ≤
        (1 / 3 : ℝ) * (2 * Real.sqrt 6 * L * (1 / Real.sqrt (n : ℝ))) := by
      rw [← mul_assoc]
      exact mul_le_mul hnF_le hmod_sum
        (by
          have := Metric.modulusOfContinuityOn_nonneg (iteratedDerivWithin 2 (f * g) S) S δ₀
          have := Metric.modulusOfContinuityOn_nonneg f2 S δ₀
          have := Metric.modulusOfContinuityOn_nonneg g2 S δ₀
          have := unitSupNorm_nonneg g
          have := unitSupNorm_nonneg f
          positivity)
        (by norm_num)
    nlinarith
  have hdrift_F :
      |((n : ℝ) * bernsteinKantorovichF n x - x * (1 - x)) * f1 x * g1 x| ≤
        (4 / 3 : ℝ) * D * (1 / Real.sqrt (n : ℝ)) := by
    have hcoeff := abs_nat_mul_bernsteinKantorovichF_sub_le hn hx
    have hf1_le : |f1 x| ≤ unitSupNorm f1 := abs_le_unitSupNorm hf1_cont hx
    have hg1_le : |g1 x| ≤ unitSupNorm g1 := abs_le_unitSupNorm hg1_cont hx
    have hf1_nn := unitSupNorm_nonneg f1
    calc
      |((n : ℝ) * bernsteinKantorovichF n x - x * (1 - x)) * f1 x * g1 x|
        = |(n : ℝ) * bernsteinKantorovichF n x - x * (1 - x)| * |f1 x| * |g1 x| := by
            rw [abs_mul, abs_mul]
      _ ≤ (4 / (3 * (n : ℝ))) * unitSupNorm f1 * unitSupNorm g1 := by
            gcongr
      _ = (4 / 3 : ℝ) * D * (1 / (n : ℝ)) := by dsimp [D]; ring
      _ ≤ (4 / 3 : ℝ) * D * (1 / Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_le_inv_sqrt (mul_nonneg (by norm_num) hD_nn)
  have hsplit :
      (n : ℝ) * ((bernsteinKantorovich n (f * g)).eval x -
          (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x) -
        x * (1 - x) * f1 x * g1 x =
      ((n : ℝ) * ((bernsteinKantorovich n (f * g)).eval x -
          (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x) -
        ((n : ℝ) * bernsteinKantorovichF n x) * f1 x * g1 x) +
      ((n : ℝ) * bernsteinKantorovichF n x - x * (1 - x)) * f1 x * g1 x := by ring
  rw [hsplit]
  refine ((abs_add_le _ _).trans (add_le_add hdiag_mul hdrift_F)).trans_eq ?_
  dsimp [C]
  ring

/-- **Uniform $\mathcal{O}(1 / n)$ Grüss-type asymptotic bound on $C^2([0, 1])$**
(Sorin G. Gal, `arXiv:2010.02697v1`, Section 2, Remark 2.3): for all $f, g \in C^2([0, 1])$,
$\sup_{x \in [0, 1]} |K_n(f g)(x) - K_n(f)(x) K_n(g)(x)| = \mathcal{O}(1 / n)$, matching the
approximation order of Theorem 4.2 in Acu–Gonska (2019). -/
theorem isBigO_sSup_gruss_c2 {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1)) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ unitSupNorm (fun x ↦
        (bernsteinKantorovich n (f * g)).eval x -
          (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x))
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_Icc zero_lt_one
  have hfg2 : ContDiffOn ℝ 2 (f * g) S := contDiffOn_two_mul_Icc hf hg
  let f1 : ℝ → ℝ := derivWithin f S
  let g1 : ℝ → ℝ := derivWithin g S
  let f2 : ℝ → ℝ := iteratedDerivWithin 2 f S
  let g2 : ℝ → ℝ := iteratedDerivWithin 2 g S
  let fg2 : ℝ → ℝ := iteratedDerivWithin 2 (f * g) S
  have hf1_cont : ContinuousOn f1 S := by
    simpa only [f1, S, iteratedDerivWithin_one] using
      hf.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) huniq
  have hg1_cont : ContinuousOn g1 S := by
    simpa only [g1, S, iteratedDerivWithin_one] using
      hg.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) huniq
  have hf2_cont : ContinuousOn f2 S := hf.continuousOn_iteratedDerivWithin le_rfl huniq
  have hg2_cont : ContinuousOn g2 S := hg.continuousOn_iteratedDerivWithin le_rfl huniq
  have hfg2_cont : ContinuousOn fg2 S := hfg2.continuousOn_iteratedDerivWithin le_rfl huniq
  let M : ℝ := 2 * unitSupNorm fg2 + unitSupNorm g * (2 * unitSupNorm f2) +
    unitSupNorm f * (2 * unitSupNorm g2)
  let Bf : ℝ := (1 / 2 : ℝ) * unitSupNorm f1 + (8 / 9 : ℝ) * unitSupNorm f2
  let Bg : ℝ := (1 / 2 : ℝ) * unitSupNorm g1 + (8 / 9 : ℝ) * unitSupNorm g2
  let D : ℝ := unitSupNorm f1 * unitSupNorm g1
  let C : ℝ := (1 / 3 : ℝ) * M + Bf * Bg + (1 / 3 : ℝ) * D
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    have := unitSupNorm_nonneg fg2
    have := unitSupNorm_nonneg g
    have := unitSupNorm_nonneg f2
    have := unitSupNorm_nonneg f
    have := unitSupNorm_nonneg g2
    positivity
  have hBf_nn : 0 ≤ Bf := by
    dsimp [Bf]; linarith [unitSupNorm_nonneg f1, unitSupNorm_nonneg f2]
  have hBg_nn : 0 ≤ Bg := by
    dsimp [Bg]; linarith [unitSupNorm_nonneg g1, unitSupNorm_nonneg g2]
  have hD_nn : 0 ≤ D := mul_nonneg (unitSupNorm_nonneg f1) (unitSupNorm_nonneg g1)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsup_nonneg : 0 ≤ unitSupNorm (fun x ↦
      (bernsteinKantorovich n (f * g)).eval x -
        (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x) :=
    unitSupNorm_nonneg _
  rw [Real.norm_of_nonneg hsup_nonneg, Real.norm_of_nonneg (by positivity)]
  rw [unitSupNorm_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  let δ₀ : ℝ := 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)
  have hmod_le : ∀ {φ : ℝ → ℝ}, ContinuousOn φ S →
      Metric.modulusOfContinuityOn φ S δ₀ ≤ 2 * unitSupNorm φ := fun {φ} hφ ↦ by
    have hbdd : Bornology.IsBounded (φ '' S) := (isCompact_Icc.image_of_continuousOn hφ).isBounded
    rw [Metric.modulusOfContinuityOn_le_iff hbdd (by linarith [unitSupNorm_nonneg φ])]
    intro u hu v hv _
    rw [Real.norm_eq_abs]
    calc
      |φ u - φ v| ≤ |φ u| + |φ v| := abs_sub _ _
      _ ≤ unitSupNorm φ + unitSupNorm φ :=
          add_le_add (abs_le_unitSupNorm hφ hu) (abs_le_unitSupNorm hφ hv)
      _ = 2 * unitSupNorm φ := by ring
  have hmod_sum :
      Metric.modulusOfContinuityOn fg2 S δ₀ +
        unitSupNorm g * Metric.modulusOfContinuityOn f2 S δ₀ +
        unitSupNorm f * Metric.modulusOfContinuityOn g2 S δ₀ ≤ M := by
    have hm1 := hmod_le hfg2_cont
    have hm2 := hmod_le hf2_cont
    have hm3 := hmod_le hg2_cont
    dsimp [M]
    gcongr
    · exact unitSupNorm_nonneg g
    · exact unitSupNorm_nonneg f
  have hF_le : bernsteinKantorovichF n x ≤ (1 / 3 : ℝ) * (1 / (n : ℝ)) := by
    simpa only [abs_of_nonneg (bernsteinKantorovichF_nonneg hx)] using
      abs_bernsteinKantorovichF_le_div_nat hn hx
  have hKf_le : |(bernsteinKantorovich n f).eval x - f x| ≤ Bf * (1 / (n : ℝ)) := by
    simpa only [Bf, f1, f2, S, unitSupNorm_def, mul_comm, mul_left_comm, mul_assoc] using
      (abs_eval_bernsteinKantorovich_sub_le_acu_gonska hf hn hx).trans_eq (by ring)
  have hKg_le : |(bernsteinKantorovich n g).eval x - g x| ≤ Bg * (1 / (n : ℝ)) := by
    simpa only [Bg, g1, g2, S, unitSupNorm_def, mul_comm, mul_left_comm, mul_assoc] using
      (abs_eval_bernsteinKantorovich_sub_le_acu_gonska hg hn hx).trans_eq (by ring)
  have hprod_K :
      |(bernsteinKantorovich n f).eval x - f x| *
        |(bernsteinKantorovich n g).eval x - g x| ≤ Bf * Bg * (1 / (n : ℝ)) := by
    calc
      |(bernsteinKantorovich n f).eval x - f x| *
          |(bernsteinKantorovich n g).eval x - g x|
        ≤ (Bf * (1 / (n : ℝ))) * (Bg * (1 / (n : ℝ))) := by gcongr
      _ = Bf * Bg * ((1 / (n : ℝ)) * (1 / (n : ℝ))) := by ring
      _ ≤ Bf * Bg * (1 / (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hBf_nn hBg_nn)
          have h1n_le1 : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge1
          nlinarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  have hF_deriv :
      |bernsteinKantorovichF n x * f1 x * g1 x| ≤ (1 / 3 : ℝ) * D * (1 / (n : ℝ)) := by
    have hf1_le : |f1 x| ≤ unitSupNorm f1 := abs_le_unitSupNorm hf1_cont hx
    have hg1_le : |g1 x| ≤ unitSupNorm g1 := abs_le_unitSupNorm hg1_cont hx
    have hf1_nn := unitSupNorm_nonneg f1
    rw [abs_mul, abs_mul, abs_of_nonneg (bernsteinKantorovichF_nonneg hx)]
    calc
      bernsteinKantorovichF n x * |f1 x| * |g1 x|
        ≤ ((1 / 3 : ℝ) * (1 / (n : ℝ))) * unitSupNorm f1 * unitSupNorm g1 := by gcongr
      _ = (1 / 3 : ℝ) * D * (1 / (n : ℝ)) := by dsimp [D]; ring
  let A : ℝ := (bernsteinKantorovich n (f * g)).eval x -
      (bernsteinKantorovich n f).eval x * (bernsteinKantorovich n g).eval x
  let B : ℝ := bernsteinKantorovichF n x * f1 x * g1 x
  have htri : |A| ≤ |A - B| + |B| := by
    simpa [sub_add_cancel] using abs_add_le (A - B) B
  have hdiag := abs_gruss_voronovskaya_c2 hf hg n hx
  have hAB : |A - B| ≤ ((1 / 3 : ℝ) * M + Bf * Bg) * (1 / (n : ℝ)) := by
    have h1 :
        bernsteinKantorovichF n x *
          (Metric.modulusOfContinuityOn fg2 S δ₀ +
            unitSupNorm g * Metric.modulusOfContinuityOn f2 S δ₀ +
            unitSupNorm f * Metric.modulusOfContinuityOn g2 S δ₀) ≤
        ((1 / 3 : ℝ) * (1 / (n : ℝ))) * M := by
      refine mul_le_mul hF_le hmod_sum ?_ (by positivity)
      have := Metric.modulusOfContinuityOn_nonneg fg2 S δ₀
      have := Metric.modulusOfContinuityOn_nonneg f2 S δ₀
      have := Metric.modulusOfContinuityOn_nonneg g2 S δ₀
      have := unitSupNorm_nonneg g
      have := unitSupNorm_nonneg f
      positivity
    dsimp [A, B]
    nlinarith [hdiag, h1, hprod_K]
  calc
    |A| ≤ |A - B| + |B| := htri
    _ ≤ ((1 / 3 : ℝ) * M + Bf * Bg) * (1 / (n : ℝ)) + (1 / 3 : ℝ) * D * (1 / (n : ℝ)) :=
        add_le_add hAB hF_deriv
    _ = C * (1 / (n : ℝ)) := by dsimp [C]; ring

/-- Non-vacuity specialization of `abs_semiDiscrete_gruss_voronovskaya` to the non-constant
smooth functions $f(t) = t$ and $g(t) = t^2$ at the distinct interior points $x = 1/3$ and
$y = 2/3$ in $[0, 1]$. -/
theorem abs_semiDiscrete_gruss_voronovskaya_linear_quadratic (n : ℕ) :
    let f : ℝ → ℝ := fun t ↦ t
    let g : ℝ → ℝ := fun t ↦ t ^ 2
    |(bernsteinKantorovich n (f * g)).eval (1 / 3) -
        (bernsteinKantorovich n f).eval (1 / 3) * (bernsteinKantorovich n g).eval (1 / 3) +
        ((1 / 3 : ℝ) - 2 / 3) * ((1 - 2 * (1 / 3 : ℝ)) / (2 * ((n : ℝ) + 1))) *
          (dividedDiff (1 / 3) (2 / 3) f * dividedDiff (1 / 3) (2 / 3) g -
            derivWithin f (Set.Icc (0 : ℝ) 1) (1 / 3) *
              derivWithin g (Set.Icc (0 : ℝ) 1) (1 / 3)) -
        bernsteinKantorovichF n (1 / 3) *
          derivWithin f (Set.Icc (0 : ℝ) 1) (1 / 3) *
          derivWithin g (Set.Icc (0 : ℝ) 1) (1 / 3)| ≤
      ((1 / ((n : ℝ) + 1) ^ 2) * ((1 / 3 : ℝ) * (1 - 1 / 3) * ((n : ℝ) - 1) + 1 / 3) +
        |(1 / 3 : ℝ) - 2 / 3| * (1 / (Real.sqrt 3 * Real.sqrt ((n : ℝ) + 1)))) *
      (Metric.modulusOfContinuityOn
          (iteratedDerivWithin 2 (f * g) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
          (|(1 / 3 : ℝ) - 2 / 3| + 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)) +
        unitSupNorm g * Metric.modulusOfContinuityOn
          (iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
          (|(1 / 3 : ℝ) - 2 / 3| + 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1)) +
        unitSupNorm f * Metric.modulusOfContinuityOn
          (iteratedDerivWithin 2 g (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
          (|(1 / 3 : ℝ) - 2 / 3| + 2 * Real.sqrt 6 / Real.sqrt ((n : ℝ) + 1))) +
      |(bernsteinKantorovich n f).eval (1 / 3) - f (1 / 3)| *
        |(bernsteinKantorovich n g).eval (1 / 3) - g (1 / 3)| := by
  intro f g
  have hf : ContDiffOn ℝ 2 f (Set.Icc (0 : ℝ) 1) := contDiffOn_id
  have hg : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1) := by
    have h := contDiffOn_two_mul_Icc (contDiffOn_id : ContDiffOn ℝ 2 id (Set.Icc (0 : ℝ) 1))
      (contDiffOn_id : ContDiffOn ℝ 2 id (Set.Icc (0 : ℝ) 1))
    convert h using 1
    ext t
    simp [g, sq]
  exact abs_semiDiscrete_gruss_voronovskaya hf hg n (by norm_num) (by norm_num) (by norm_num)

end PerturbedAndAsymptoticGruss

end Papers.arxiv_2010_02697
