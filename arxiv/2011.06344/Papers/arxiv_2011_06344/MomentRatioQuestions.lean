module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Markowsky and Dylan Phung,
   "Remarks on results by Müger and Tuset on the moments of polynomials",
   arXiv:2011.06344 (v1), https://arxiv.org/abs/2011.06344. Original paper copyright (c) 2020
   Greg Markowsky and Dylan Phung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06344.ContourCounterexample

import PaperLib.Analysis.Polynomial.Moments.MugerTuset

/-!
# Normalized Moment Ratio and Open Questions on Polynomial Moments

Formalization under standard Lean axioms of the normalized moment-to-supremum ratio
$\kappa(g) = \frac{L_{-1, 1}(g)}{\sup_{x \in [-1, 1]} |g(x)|}$, the four open questions posed at
the end of Greg Markowsky and Dylan Phung, *Remarks on results by Müger and Tuset on the moments
of polynomials*, `arXiv:2011.06344v1`, and the unconditional bounds, equivalences, low-degree
evaluations, and eliminated polynomial families established or cited there.

For a nonzero complex polynomial $g \in \mathbb{C}[X]$ on $[-1, 1]$, the Müger–Tuset positivity
theorem and the uniform moment estimate place $\kappa(g)$ in $(0, 1]$, with $\kappa(g) = 1$
whenever $g$ has real coefficients or $\deg g \le 1$, whereas Markowsky and Phung's complex
quadratic $f(z) = 1 - (z + i/2)^2$ satisfies $\kappa(f) \le \sqrt{17}/5 < 1$. Introducing the
nonempty, bounded-below ratio sets $\{\kappa(g) : g \ne 0\}$ and
$\{\kappa(g) : g \ne 0,\, \deg g = n\}$ yields the optimal infimal constants $\kappa_*$ and
$\kappa_*(n)$, characterizes the universal and degree-wise lower-bound questions by
$\kappa_* > 0$ and $\kappa_*(n) > 0$, resolves $\kappa_*(0) = \kappa_*(1) = 1$, and establishes
$0 \le \kappa_* \le \kappa_*(2) \le \sqrt{17}/5 < 1$. Finally, the sub-endpoint moment-growth
question $L_{a, b}(f) < \max(|f(a)|, |f(b)|)$ is shown to be invariant under affine interval
reparametrizations, ruled out for polynomials of degree at most $1$, polynomials real-valued on
$[a, b]$, polynomials with real coefficients, and scalar multiples thereof, and benchmarked
against the fixed-endpoint modulus $\max(|f(-1)|, |f(1)|) = \sqrt{17}/4$ of Markowsky and Phung's
quadratic example.

## Main declarations

- **Normalized moment ratio $\kappa(g)$ on $[-1, 1]$**:
  `Papers.arxiv_2011_06344.intervalSupNorm_neg_one_one_pos`,
  `Papers.arxiv_2011_06344.momentSupRatio`,
  `Papers.arxiv_2011_06344.momentSupRatio_nonneg`, `Papers.arxiv_2011_06344.momentSupRatio_le_one`,
  `Papers.arxiv_2011_06344.momentSupRatio_pos`, `Papers.arxiv_2011_06344.momentSupRatio_smul`,
  `Papers.arxiv_2011_06344.momentSupRatio_comp_affineIntervalPoly`,
  `Papers.arxiv_2011_06344.momentSupRatio_eq_one_of_coeff_im_eq_zero`,
  `Papers.arxiv_2011_06344.momentSupRatio_eq_one_of_natDegree_le_one`,
  `Papers.arxiv_2011_06344.momentSupRatio_X_pow`,
  `Papers.arxiv_2011_06344.momentSupRatio_markowskyPhungComplexPoly_le`,
  `Papers.arxiv_2011_06344.momentSupRatio_markowskyPhungComplexPoly_lt_one`.
- **Universal and degree-wise lower-bound questions and optimal constants**:
  `Papers.arxiv_2011_06344.UniversalKappaLowerBoundQuestion`,
  `Papers.arxiv_2011_06344.DegreeKappaLowerBoundQuestion`,
  `Papers.arxiv_2011_06344.momentSupRatioSet`, `Papers.arxiv_2011_06344.degreeMomentSupRatioSet`,
  `Papers.arxiv_2011_06344.momentSupRatioSet_nonempty`,
  `Papers.arxiv_2011_06344.bddBelow_momentSupRatioSet`,
  `Papers.arxiv_2011_06344.degreeMomentSupRatioSet_nonempty`,
  `Papers.arxiv_2011_06344.bddBelow_degreeMomentSupRatioSet`,
  `Papers.arxiv_2011_06344.optimalUniversalKappa`, `Papers.arxiv_2011_06344.optimalDegreeKappa`,
  `Papers.arxiv_2011_06344.isGLB_optimalUniversalKappa`,
  `Papers.arxiv_2011_06344.isGLB_optimalDegreeKappa`,
  `Papers.arxiv_2011_06344.universalKappaLowerBoundQuestion_imp_degree`,
  `Papers.arxiv_2011_06344.universalKappaLowerBoundQuestion_iff_optimalUniversalKappa_pos`,
  `Papers.arxiv_2011_06344.degreeKappaLowerBoundQuestion_iff_optimalDegreeKappa_pos`,
  `Papers.arxiv_2011_06344.optimalUniversalKappa_nonneg`,
  `Papers.arxiv_2011_06344.optimalUniversalKappa_le_sqrt_seventeen_div_five`,
  `Papers.arxiv_2011_06344.optimalUniversalKappa_lt_one`,
  `Papers.arxiv_2011_06344.optimalUniversalKappa_le_optimalDegreeKappa`,
  `Papers.arxiv_2011_06344.optimalDegreeKappa_zero`,
  `Papers.arxiv_2011_06344.optimalDegreeKappa_one`,
  `Papers.arxiv_2011_06344.degreeKappaLowerBoundQuestion_zero`,
  `Papers.arxiv_2011_06344.degreeKappaLowerBoundQuestion_one`,
  `Papers.arxiv_2011_06344.optimalDegreeKappa_two_nonneg`,
  `Papers.arxiv_2011_06344.optimalDegreeKappa_two_le_sqrt_seventeen_div_five`,
  `Papers.arxiv_2011_06344.optimalDegreeKappa_two_lt_one`.
- **Sub-endpoint moment-growth question, affine invariance, and eliminated families**:
  `Papers.arxiv_2011_06344.SubEndpointMomentGrowthQuestion`,
  `Papers.arxiv_2011_06344.subEndpointMomentGrowthQuestion_iff_of_lt`,
  `Papers.arxiv_2011_06344.max_norm_endpoints_le_asympMomentGrowth_of_natDegree_le_one`,
  `Papers.arxiv_2011_06344.max_norm_endpoints_le_asympMomentGrowth_of_im_eval_eq_zero`,
  `Papers.arxiv_2011_06344.max_norm_endpoints_le_asympMomentGrowth_of_coeff_im_eq_zero`,
  `Papers.arxiv_2011_06344.max_norm_endpoints_le_asympMomentGrowth_smul_of_coeff_im_eq_zero`,
  `Papers.arxiv_2011_06344.norm_eval_neg_one_markowskyPhungComplexPoly`,
  `Papers.arxiv_2011_06344.norm_eval_one_markowskyPhungComplexPoly`,
  `Papers.arxiv_2011_06344.max_norm_endpoints_markowskyPhungComplexPoly`,
  `Papers.arxiv_2011_06344.asympMomentGrowth_markowskyPhungComplexPoly_le_max_norm_endpoints`.

## Source correspondence

- `main.tex` (`arXiv:2011.06344v1`, lines 140–160):
  - Line 140 (definition of $\kappa(g) = L(g) / \sup_{x \in [-1, 1]} |g(x)|$, upper bound
    $\kappa(g) \le 1$, and complex quadratic example bound $\kappa(f) \le \sqrt{17}/5$):
    `Papers.arxiv_2011_06344.intervalSupNorm_neg_one_one_pos`,
    `Papers.arxiv_2011_06344.momentSupRatio`,
    `Papers.arxiv_2011_06344.momentSupRatio_nonneg`,
    `Papers.arxiv_2011_06344.momentSupRatio_le_one`,
    `Papers.arxiv_2011_06344.momentSupRatio_pos`, `Papers.arxiv_2011_06344.momentSupRatio_smul`,
    `Papers.arxiv_2011_06344.momentSupRatio_eq_one_of_coeff_im_eq_zero`,
    `Papers.arxiv_2011_06344.momentSupRatio_eq_one_of_natDegree_le_one`,
    `Papers.arxiv_2011_06344.momentSupRatio_markowskyPhungComplexPoly_le`,
    `Papers.arxiv_2011_06344.momentSupRatio_markowskyPhungComplexPoly_lt_one`.
  - Line 144 (Question 1: universal lower bound $\kappa(g) > \delta > 0$ for all nonzero $g$):
    `Papers.arxiv_2011_06344.UniversalKappaLowerBoundQuestion`,
    `Papers.arxiv_2011_06344.universalKappaLowerBoundQuestion_iff`.
  - Line 148 (Question 2: degree-dependent lower bound $\kappa(g) > \delta(n) > 0$ for all nonzero
    $g$ of degree $n$):
    `Papers.arxiv_2011_06344.DegreeKappaLowerBoundQuestion`,
    `Papers.arxiv_2011_06344.degreeKappaLowerBoundQuestion_iff`,
    `Papers.arxiv_2011_06344.universalKappaLowerBoundQuestion_imp_degree`,
    `Papers.arxiv_2011_06344.degreeKappaLowerBoundQuestion_zero`,
    `Papers.arxiv_2011_06344.degreeKappaLowerBoundQuestion_one`.
  - Line 152 (Question 3: optimal constants in Questions 1 and 2):
    `Papers.arxiv_2011_06344.momentSupRatioSet`, `Papers.arxiv_2011_06344.degreeMomentSupRatioSet`,
    `Papers.arxiv_2011_06344.optimalUniversalKappa`, `Papers.arxiv_2011_06344.optimalDegreeKappa`,
    `Papers.arxiv_2011_06344.isGLB_optimalUniversalKappa`,
    `Papers.arxiv_2011_06344.isGLB_optimalDegreeKappa`,
    `Papers.arxiv_2011_06344.universalKappaLowerBoundQuestion_iff_optimalUniversalKappa_pos`,
    `Papers.arxiv_2011_06344.degreeKappaLowerBoundQuestion_iff_optimalDegreeKappa_pos`,
    `Papers.arxiv_2011_06344.optimalUniversalKappa_le_sqrt_seventeen_div_five`,
    `Papers.arxiv_2011_06344.optimalUniversalKappa_le_optimalDegreeKappa`,
    `Papers.arxiv_2011_06344.optimalDegreeKappa_zero`,
    `Papers.arxiv_2011_06344.optimalDegreeKappa_one`,
    `Papers.arxiv_2011_06344.optimalDegreeKappa_two_le_sqrt_seventeen_div_five`.
  - Line 156 (Question 4: existence of $f$ with $L(f) < \max\{|f(a)|, |f(b)|\}$ on $[a, b]$):
    `Papers.arxiv_2011_06344.SubEndpointMomentGrowthQuestion`,
    `Papers.arxiv_2011_06344.subEndpointMomentGrowthQuestion_iff`,
    `Papers.arxiv_2011_06344.subEndpointMomentGrowthQuestion_iff_of_lt`.
  - Line 160 (fixed-endpoint obstruction for contour deformation and families eliminated by
    Müger–Tuset):
    `Papers.arxiv_2011_06344.max_norm_endpoints_le_asympMomentGrowth_of_natDegree_le_one`,
    `Papers.arxiv_2011_06344.max_norm_endpoints_le_asympMomentGrowth_of_im_eval_eq_zero`,
    `Papers.arxiv_2011_06344.max_norm_endpoints_le_asympMomentGrowth_of_coeff_im_eq_zero`,
    `Papers.arxiv_2011_06344.max_norm_endpoints_le_asympMomentGrowth_smul_of_coeff_im_eq_zero`,
    `Papers.arxiv_2011_06344.max_norm_endpoints_markowskyPhungComplexPoly`,
    `Papers.arxiv_2011_06344.asympMomentGrowth_markowskyPhungComplexPoly_le_max_norm_endpoints`.

-/

public section
noncomputable section

namespace Papers.arxiv_2011_06344

open Polynomial PaperLib.Polynomial
open scoped Polynomial

/-! ### 1. Normalized Moment Ratio $\kappa(g)$ on $[-1, 1]$ -/

/-- Strict positivity guard on the denominator $\sup_{x \in [-1, 1]} |g(x)|$ for every nonzero
complex polynomial $g \in \mathbb{C}[X]$. -/
theorem intervalSupNorm_neg_one_one_pos {g : ℂ[X]} (hg : g ≠ 0) :
    0 < intervalSupNorm g (-1) 1 :=
  intervalSupNorm_pos (by norm_num) hg

/-- The normalized moment-to-supremum ratio
$\kappa(g) = \frac{L_{-1, 1}(g)}{\sup_{x \in [-1, 1]} |g(x)|}$ of a complex polynomial
$g \in \mathbb{C}[X]$ on $[-1, 1]$. -/
@[expose] def momentSupRatio (g : ℂ[X]) : ℝ :=
  asympMomentGrowth g (-1) 1 / intervalSupNorm g (-1) 1

/-- Definitional expansion of `Papers.arxiv_2011_06344.momentSupRatio`. -/
theorem momentSupRatio_def (g : ℂ[X]) :
    momentSupRatio g = asympMomentGrowth g (-1) 1 / intervalSupNorm g (-1) 1 := rfl

@[simp, grind =] theorem momentSupRatio_zero : momentSupRatio (0 : ℂ[X]) = 0 := by
  simp [momentSupRatio_def]

/-- For every complex polynomial $g \in \mathbb{C}[X]$, $\kappa(g) \ge 0$. -/
theorem momentSupRatio_nonneg (g : ℂ[X]) : 0 ≤ momentSupRatio g :=
  div_nonneg (asympMomentGrowth_nonneg g (-1) 1) (intervalSupNorm_nonneg g (by norm_num))

/-- For every complex polynomial $g \in \mathbb{C}[X]$, $\kappa(g) \le 1$. -/
theorem momentSupRatio_le_one (g : ℂ[X]) : momentSupRatio g ≤ 1 := by
  rw [momentSupRatio_def]
  exact asympMomentGrowth_div_intervalSupNorm_le_one g (by norm_num)

/-- By the Müger–Tuset positivity theorem, $\kappa(g) > 0$ for every nonzero complex polynomial
$g \in \mathbb{C}[X]$. -/
theorem momentSupRatio_pos {g : ℂ[X]} (hg : g ≠ 0) : 0 < momentSupRatio g := by
  rw [momentSupRatio_def]
  exact asympMomentGrowth_div_intervalSupNorm_pos (by norm_num) hg

/-- For every nonzero complex polynomial $g \in \mathbb{C}[X]$, $\kappa(g) \in (0, 1]$. -/
theorem momentSupRatio_mem_Ioc {g : ℂ[X]} (hg : g ≠ 0) :
    momentSupRatio g ∈ Set.Ioc 0 1 :=
  ⟨momentSupRatio_pos hg, momentSupRatio_le_one g⟩

/-- Nonzero complex scalar multiplication leaves $\kappa(g)$ invariant:
$\kappa(c \cdot g) = \kappa(g)$ for every $c \in \mathbb{C} \setminus \{0\}$. -/
theorem momentSupRatio_smul {c : ℂ} (hc : c ≠ 0) (g : ℂ[X]) :
    momentSupRatio (c • g) = momentSupRatio g := by
  have hc_norm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  rw [momentSupRatio_def, momentSupRatio_def, asympMomentGrowth_smul,
    intervalSupNorm_smul c g (by norm_num), mul_div_mul_left _ _ hc_norm]

/-- Pulling back a polynomial `P` from a nondegenerate compact interval $[a, b]$ ($a < b$) to
$[-1, 1]$ via `affineIntervalPoly a b (-1) 1` identifies `momentSupRatio` with the normalized
asymptotic moment ratio on $[a, b]$. -/
theorem momentSupRatio_comp_affineIntervalPoly (P : ℂ[X]) {a b : ℝ} (hab : a < b) :
    momentSupRatio (P.comp (affineIntervalPoly a b (-1) 1)) =
      asympMomentGrowth P a b / intervalSupNorm P a b := by
  rw [momentSupRatio_def, asympMomentGrowth_comp_affineIntervalPoly P hab (by norm_num),
    intervalSupNorm_comp_affineIntervalPoly P hab (by norm_num)]

/-- Every nonzero complex polynomial whose coefficients all have zero imaginary part satisfies
$\kappa(g) = 1$. -/
theorem momentSupRatio_eq_one_of_coeff_im_eq_zero {g : ℂ[X]} (hg : g ≠ 0)
    (hreal : ∀ n : ℕ, (g.coeff n).im = 0) : momentSupRatio g = 1 := by
  rw [momentSupRatio_def]
  exact asympMomentGrowth_div_intervalSupNorm_eq_one_of_coeff_im_eq_zero (by norm_num) hg hreal

/-- Every nonzero complex polynomial of degree at most $1$ satisfies $\kappa(g) = 1$. -/
theorem momentSupRatio_eq_one_of_natDegree_le_one {g : ℂ[X]} (hg : g ≠ 0)
    (hdeg : g.natDegree ≤ 1) : momentSupRatio g = 1 := by
  rw [momentSupRatio_def]
  exact asympMomentGrowth_div_intervalSupNorm_eq_one_of_natDegree_le_one (by norm_num) hg hdeg

/-- For every $n \in \mathbb{N}$, the monomial $X^n \in \mathbb{C}[X]$ satisfies
$\kappa(X^n) = 1$. -/
theorem momentSupRatio_X_pow (n : ℕ) : momentSupRatio ((X : ℂ[X]) ^ n) = 1 := by
  refine momentSupRatio_eq_one_of_coeff_im_eq_zero (pow_ne_zero n X_ne_zero) fun k ↦ ?_
  rw [coeff_X_pow]
  split_ifs <;> simp

/-- For Markowsky and Phung's complex quadratic $f(z) = 1 - (z + i/2)^2$, the normalized moment
ratio satisfies $\kappa(f) \le \sqrt{17}/5$. -/
theorem momentSupRatio_markowskyPhungComplexPoly_le :
    momentSupRatio markowskyPhungComplexPoly ≤ Real.sqrt 17 / 5 := by
  rw [momentSupRatio_def]
  exact asympMomentGrowth_div_intervalSupNorm_markowskyPhungComplexPoly_le

private lemma sqrt_seventeen_div_five_lt_one : Real.sqrt 17 / 5 < 1 := by
  rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
  norm_num

/-- Strict inequality $\kappa(f) < 1$ for Markowsky and Phung's complex quadratic
$f(z) = 1 - (z + i/2)^2$. -/
theorem momentSupRatio_markowskyPhungComplexPoly_lt_one :
    momentSupRatio markowskyPhungComplexPoly < 1 :=
  momentSupRatio_markowskyPhungComplexPoly_le.trans_lt sqrt_seventeen_div_five_lt_one

/-! ### 2. Open Questions 1–3 and Optimal Lower-Bound Constants -/

/-- Universal positive lower-bound question on $\kappa(g)$: whether there exists a universal
constant $\delta > 0$ such that $\kappa(g) > \delta$ for every nonzero complex polynomial
$g \in \mathbb{C}[X]$. -/
@[expose] def UniversalKappaLowerBoundQuestion : Prop :=
  ∃ δ > 0, ∀ g : ℂ[X], g ≠ 0 → δ < momentSupRatio g

/-- Definitional equality for `Papers.arxiv_2011_06344.UniversalKappaLowerBoundQuestion`. -/
theorem universalKappaLowerBoundQuestion_def :
    UniversalKappaLowerBoundQuestion =
      (∃ δ > 0, ∀ g : ℂ[X], g ≠ 0 → δ < momentSupRatio g) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2011_06344.UniversalKappaLowerBoundQuestion`. -/
@[simp, grind =] theorem universalKappaLowerBoundQuestion_iff :
    UniversalKappaLowerBoundQuestion ↔
      ∃ δ > 0, ∀ g : ℂ[X], g ≠ 0 → δ < momentSupRatio g := Iff.rfl

/-- Degree-$n$ positive lower-bound question on $\kappa(g)$: whether for a given $n \in \mathbb{N}$
there exists a constant $\delta > 0$ such that $\kappa(g) > \delta$ for every nonzero complex
polynomial $g \in \mathbb{C}[X]$ of degree $n$. -/
@[expose] def DegreeKappaLowerBoundQuestion (n : ℕ) : Prop :=
  ∃ δ > 0, ∀ g : ℂ[X], g ≠ 0 → g.natDegree = n → δ < momentSupRatio g

/-- Definitional equality for `Papers.arxiv_2011_06344.DegreeKappaLowerBoundQuestion`. -/
theorem degreeKappaLowerBoundQuestion_def (n : ℕ) :
    DegreeKappaLowerBoundQuestion n =
      (∃ δ > 0, ∀ g : ℂ[X], g ≠ 0 → g.natDegree = n → δ < momentSupRatio g) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2011_06344.DegreeKappaLowerBoundQuestion n`. -/
@[simp, grind =] theorem degreeKappaLowerBoundQuestion_iff (n : ℕ) :
    DegreeKappaLowerBoundQuestion n ↔
      ∃ δ > 0, ∀ g : ℂ[X], g ≠ 0 → g.natDegree = n → δ < momentSupRatio g := Iff.rfl

/-- The set $\{\kappa(g) : g \in \mathbb{C}[X],\, g \ne 0\}$ of normalized moment ratios over all
nonzero complex polynomials. -/
@[expose] def momentSupRatioSet : Set ℝ :=
  {r : ℝ | ∃ g : ℂ[X], g ≠ 0 ∧ r = momentSupRatio g}

/-- Definitional expansion of `Papers.arxiv_2011_06344.momentSupRatioSet`. -/
theorem momentSupRatioSet_def :
    momentSupRatioSet = {r : ℝ | ∃ g : ℂ[X], g ≠ 0 ∧ r = momentSupRatio g} := rfl

@[simp, grind =] theorem mem_momentSupRatioSet {r : ℝ} :
    r ∈ momentSupRatioSet ↔ ∃ g : ℂ[X], g ≠ 0 ∧ r = momentSupRatio g := Iff.rfl

/-- The set $\{\kappa(g) : g \in \mathbb{C}[X],\, g \ne 0,\, \deg g = n\}$ of normalized moment
ratios over all nonzero complex polynomials of degree $n$. -/
@[expose] def degreeMomentSupRatioSet (n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ g : ℂ[X], g ≠ 0 ∧ g.natDegree = n ∧ r = momentSupRatio g}

/-- Definitional expansion of `Papers.arxiv_2011_06344.degreeMomentSupRatioSet`. -/
theorem degreeMomentSupRatioSet_def (n : ℕ) :
    degreeMomentSupRatioSet n =
      {r : ℝ | ∃ g : ℂ[X], g ≠ 0 ∧ g.natDegree = n ∧ r = momentSupRatio g} := rfl

@[simp, grind =] theorem mem_degreeMomentSupRatioSet {n : ℕ} {r : ℝ} :
    r ∈ degreeMomentSupRatioSet n ↔
      ∃ g : ℂ[X], g ≠ 0 ∧ g.natDegree = n ∧ r = momentSupRatio g := Iff.rfl

/-- Every degree-$n$ ratio set `degreeMomentSupRatioSet n` is contained in `momentSupRatioSet`. -/
theorem degreeMomentSupRatioSet_subset_momentSupRatioSet (n : ℕ) :
    degreeMomentSupRatioSet n ⊆ momentSupRatioSet := by
  rintro r ⟨g, hg, -, rfl⟩
  exact ⟨g, hg, rfl⟩

/-- For every degree $n \in \mathbb{N}$, $1 \in \mathrm{degreeMomentSupRatioSet}(n)$, witnessed by
$X^n \in \mathbb{C}[X]$. -/
theorem one_mem_degreeMomentSupRatioSet (n : ℕ) :
    (1 : ℝ) ∈ degreeMomentSupRatioSet n :=
  ⟨(X : ℂ[X]) ^ n, pow_ne_zero n X_ne_zero, natDegree_X_pow n, (momentSupRatio_X_pow n).symm⟩

/-- Nonemptiness guard for `degreeMomentSupRatioSet n` (`sInf` totalization guard). -/
theorem degreeMomentSupRatioSet_nonempty (n : ℕ) :
    (degreeMomentSupRatioSet n).Nonempty :=
  ⟨1, one_mem_degreeMomentSupRatioSet n⟩

/-- The value $1$ belongs to `momentSupRatioSet`. -/
theorem one_mem_momentSupRatioSet : (1 : ℝ) ∈ momentSupRatioSet :=
  degreeMomentSupRatioSet_subset_momentSupRatioSet 0 (one_mem_degreeMomentSupRatioSet 0)

/-- Nonemptiness guard for `momentSupRatioSet` (`sInf` totalization guard). -/
theorem momentSupRatioSet_nonempty : momentSupRatioSet.Nonempty :=
  ⟨1, one_mem_momentSupRatioSet⟩

/-- Lower-boundedness guard for `momentSupRatioSet` (`sInf` totalization guard). -/
theorem bddBelow_momentSupRatioSet : BddBelow momentSupRatioSet := by
  refine ⟨0, ?_⟩
  rintro r ⟨g, -, rfl⟩
  exact momentSupRatio_nonneg g

/-- Lower-boundedness guard for `degreeMomentSupRatioSet n` (`sInf` totalization guard). -/
theorem bddBelow_degreeMomentSupRatioSet (n : ℕ) : BddBelow (degreeMomentSupRatioSet n) :=
  bddBelow_momentSupRatioSet.mono (degreeMomentSupRatioSet_subset_momentSupRatioSet n)

/-- The optimal universal lower-bound constant $\kappa_* = \inf_{g \ne 0} \kappa(g)$. -/
@[expose] def optimalUniversalKappa : ℝ := sInf momentSupRatioSet

/-- Definitional expansion of `Papers.arxiv_2011_06344.optimalUniversalKappa`. -/
theorem optimalUniversalKappa_def : optimalUniversalKappa = sInf momentSupRatioSet := rfl

/-- The optimal degree-$n$ lower-bound constant
$\kappa_*(n) = \inf_{g \ne 0,\, \deg g = n} \kappa(g)$. -/
@[expose] def optimalDegreeKappa (n : ℕ) : ℝ := sInf (degreeMomentSupRatioSet n)

/-- Definitional expansion of `Papers.arxiv_2011_06344.optimalDegreeKappa`. -/
theorem optimalDegreeKappa_def (n : ℕ) :
    optimalDegreeKappa n = sInf (degreeMomentSupRatioSet n) := rfl

/-- `optimalUniversalKappa` is the greatest lower bound of `momentSupRatioSet`. -/
theorem isGLB_optimalUniversalKappa : IsGLB momentSupRatioSet optimalUniversalKappa :=
  isGLB_csInf momentSupRatioSet_nonempty bddBelow_momentSupRatioSet

/-- `optimalDegreeKappa n` is the greatest lower bound of `degreeMomentSupRatioSet n`. -/
theorem isGLB_optimalDegreeKappa (n : ℕ) :
    IsGLB (degreeMomentSupRatioSet n) (optimalDegreeKappa n) :=
  isGLB_csInf (degreeMomentSupRatioSet_nonempty n) (bddBelow_degreeMomentSupRatioSet n)

/-- For every nonzero complex polynomial $g \in \mathbb{C}[X]$,
$\kappa_* \le \kappa(g)$. -/
theorem optimalUniversalKappa_le_momentSupRatio {g : ℂ[X]} (hg : g ≠ 0) :
    optimalUniversalKappa ≤ momentSupRatio g :=
  csInf_le bddBelow_momentSupRatioSet ⟨g, hg, rfl⟩

/-- For every nonzero complex polynomial $g \in \mathbb{C}[X]$ of degree $n$,
$\kappa_*(n) \le \kappa(g)$. -/
theorem optimalDegreeKappa_le_of_natDegree_eq {g : ℂ[X]} {n : ℕ} (hg : g ≠ 0)
    (hn : g.natDegree = n) : optimalDegreeKappa n ≤ momentSupRatio g :=
  csInf_le (bddBelow_degreeMomentSupRatioSet n) ⟨g, hg, hn, rfl⟩

/-- Monotonicity between the universal and degree-$n$ optimal constants:
$\kappa_* \le \kappa_*(n)$ for every $n \in \mathbb{N}$. -/
theorem optimalUniversalKappa_le_optimalDegreeKappa (n : ℕ) :
    optimalUniversalKappa ≤ optimalDegreeKappa n :=
  csInf_le_csInf bddBelow_momentSupRatioSet (degreeMomentSupRatioSet_nonempty n)
    (degreeMomentSupRatioSet_subset_momentSupRatioSet n)

/-- Equivalence between `UniversalKappaLowerBoundQuestion` and strict positivity of the optimal
universal constant `optimalUniversalKappa`. -/
theorem universalKappaLowerBoundQuestion_iff_optimalUniversalKappa_pos :
    UniversalKappaLowerBoundQuestion ↔ 0 < optimalUniversalKappa := by
  constructor
  · rintro ⟨δ, hδ_pos, hδ⟩
    refine hδ_pos.trans_le (le_csInf momentSupRatioSet_nonempty ?_)
    rintro r ⟨g, hg, rfl⟩
    exact (hδ g hg).le
  · intro hpos
    refine ⟨optimalUniversalKappa / 2, half_pos hpos, fun g hg ↦ ?_⟩
    exact (half_lt_self hpos).trans_le (optimalUniversalKappa_le_momentSupRatio hg)

/-- Equivalence between `DegreeKappaLowerBoundQuestion n` and strict positivity of the optimal
degree-$n$ constant `optimalDegreeKappa n`. -/
theorem degreeKappaLowerBoundQuestion_iff_optimalDegreeKappa_pos (n : ℕ) :
    DegreeKappaLowerBoundQuestion n ↔ 0 < optimalDegreeKappa n := by
  constructor
  · rintro ⟨δ, hδ_pos, hδ⟩
    refine hδ_pos.trans_le (le_csInf (degreeMomentSupRatioSet_nonempty n) ?_)
    rintro r ⟨g, hg, hn, rfl⟩
    exact (hδ g hg hn).le
  · intro hpos
    refine ⟨optimalDegreeKappa n / 2, half_pos hpos, fun g hg hn ↦ ?_⟩
    exact (half_lt_self hpos).trans_le (optimalDegreeKappa_le_of_natDegree_eq hg hn)

/-- An affirmative answer to the universal lower-bound question implies an affirmative answer to
the degree-$n$ lower-bound question for every $n \in \mathbb{N}$. -/
theorem universalKappaLowerBoundQuestion_imp_degree :
    UniversalKappaLowerBoundQuestion → ∀ n : ℕ, DegreeKappaLowerBoundQuestion n := by
  intro h n
  rw [degreeKappaLowerBoundQuestion_iff_optimalDegreeKappa_pos]
  exact (universalKappaLowerBoundQuestion_iff_optimalUniversalKappa_pos.mp h).trans_le
    (optimalUniversalKappa_le_optimalDegreeKappa n)

/-- The optimal universal constant $\kappa_*$ is nonnegative. -/
theorem optimalUniversalKappa_nonneg : 0 ≤ optimalUniversalKappa :=
  le_csInf momentSupRatioSet_nonempty (by rintro r ⟨g, -, rfl⟩; exact momentSupRatio_nonneg g)

/-- Upper bound $\kappa_* \le \sqrt{17}/5$ on the optimal universal constant from Markowsky and
Phung's complex quadratic example. -/
theorem optimalUniversalKappa_le_sqrt_seventeen_div_five :
    optimalUniversalKappa ≤ Real.sqrt 17 / 5 :=
  (optimalUniversalKappa_le_momentSupRatio markowskyPhungComplexPoly_ne_zero).trans
    momentSupRatio_markowskyPhungComplexPoly_le

/-- The optimal universal constant satisfies $\kappa_* < 1$. -/
theorem optimalUniversalKappa_lt_one : optimalUniversalKappa < 1 :=
  (optimalUniversalKappa_le_momentSupRatio markowskyPhungComplexPoly_ne_zero).trans_lt
    momentSupRatio_markowskyPhungComplexPoly_lt_one

/-- For every $n \in \mathbb{N}$, $\kappa_*(n) \ge 0$. -/
theorem optimalDegreeKappa_nonneg (n : ℕ) : 0 ≤ optimalDegreeKappa n :=
  optimalUniversalKappa_nonneg.trans (optimalUniversalKappa_le_optimalDegreeKappa n)

/-- For every $n \in \mathbb{N}$, $\kappa_*(n) \le 1$. -/
theorem optimalDegreeKappa_le_one (n : ℕ) : optimalDegreeKappa n ≤ 1 :=
  csInf_le (bddBelow_degreeMomentSupRatioSet n) (one_mem_degreeMomentSupRatioSet n)

private lemma optimalDegreeKappa_eq_one_of_le_one {n : ℕ} (hn : n ≤ 1) :
    optimalDegreeKappa n = 1 := by
  refine le_antisymm (optimalDegreeKappa_le_one n)
    (le_csInf (degreeMomentSupRatioSet_nonempty n) ?_)
  rintro r ⟨g, hg, hdeg, rfl⟩
  exact (momentSupRatio_eq_one_of_natDegree_le_one hg (hdeg.trans_le hn)).symm.le

/-- In degree $0$, the optimal constant equals $1$. -/
theorem optimalDegreeKappa_zero : optimalDegreeKappa 0 = 1 :=
  optimalDegreeKappa_eq_one_of_le_one zero_le_one

/-- In degree $1$, the optimal constant equals $1$. -/
theorem optimalDegreeKappa_one : optimalDegreeKappa 1 = 1 :=
  optimalDegreeKappa_eq_one_of_le_one le_rfl

/-- Unconditional affirmative resolution of `DegreeKappaLowerBoundQuestion 0`. -/
theorem degreeKappaLowerBoundQuestion_zero : DegreeKappaLowerBoundQuestion 0 := by
  rw [degreeKappaLowerBoundQuestion_iff_optimalDegreeKappa_pos, optimalDegreeKappa_zero]
  exact zero_lt_one

/-- Unconditional affirmative resolution of `DegreeKappaLowerBoundQuestion 1`. -/
theorem degreeKappaLowerBoundQuestion_one : DegreeKappaLowerBoundQuestion 1 := by
  rw [degreeKappaLowerBoundQuestion_iff_optimalDegreeKappa_pos, optimalDegreeKappa_one]
  exact zero_lt_one

/-- In degree $2$, the optimal constant satisfies $\kappa_*(2) \ge 0$. -/
theorem optimalDegreeKappa_two_nonneg : 0 ≤ optimalDegreeKappa 2 :=
  optimalDegreeKappa_nonneg 2

/-- In degree $2$, Markowsky and Phung's complex quadratic yields $\kappa_*(2) \le \sqrt{17}/5$. -/
theorem optimalDegreeKappa_two_le_sqrt_seventeen_div_five :
    optimalDegreeKappa 2 ≤ Real.sqrt 17 / 5 :=
  (optimalDegreeKappa_le_of_natDegree_eq markowskyPhungComplexPoly_ne_zero
    natDegree_markowskyPhungComplexPoly).trans momentSupRatio_markowskyPhungComplexPoly_le

/-- In degree $2$, the optimal constant satisfies $\kappa_*(2) < 1$. -/
theorem optimalDegreeKappa_two_lt_one : optimalDegreeKappa 2 < 1 :=
  (optimalDegreeKappa_le_of_natDegree_eq markowskyPhungComplexPoly_ne_zero
    natDegree_markowskyPhungComplexPoly).trans_lt momentSupRatio_markowskyPhungComplexPoly_lt_one

/-! ### 3. Open Question 4, Affine Invariance, and Eliminated Polynomial Families -/

/-- Sub-endpoint moment-growth question on $[a, b]$: whether there exists a complex polynomial
$f \in \mathbb{C}[X]$ satisfying $L_{a, b}(f) < \max(|f(a)|, |f(b)|)$. -/
@[expose] def SubEndpointMomentGrowthQuestion (a b : ℝ) : Prop :=
  ∃ f : ℂ[X], asympMomentGrowth f a b < max ‖f.eval (a : ℂ)‖ ‖f.eval (b : ℂ)‖

/-- Definitional equality for `Papers.arxiv_2011_06344.SubEndpointMomentGrowthQuestion`. -/
theorem subEndpointMomentGrowthQuestion_def (a b : ℝ) :
    SubEndpointMomentGrowthQuestion a b =
      (∃ f : ℂ[X], asympMomentGrowth f a b < max ‖f.eval (a : ℂ)‖ ‖f.eval (b : ℂ)‖) := rfl

/-- Unfolding equivalence for `Papers.arxiv_2011_06344.SubEndpointMomentGrowthQuestion a b`. -/
@[simp, grind =] theorem subEndpointMomentGrowthQuestion_iff (a b : ℝ) :
    SubEndpointMomentGrowthQuestion a b ↔
      ∃ f : ℂ[X], asympMomentGrowth f a b < max ‖f.eval (a : ℂ)‖ ‖f.eval (b : ℂ)‖ := Iff.rfl

private lemma subEndpointMomentGrowthQuestion_of_lt {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (h : SubEndpointMomentGrowthQuestion a b) : SubEndpointMomentGrowthQuestion c d := by
  rcases h with ⟨f, hf⟩
  refine ⟨f.comp (affineIntervalPoly a b c d), ?_⟩
  have heval_c : (f.comp (affineIntervalPoly a b c d)).eval (c : ℂ) = f.eval (a : ℂ) := by
    rw [eval_comp, eval_affineIntervalPoly, sub_self, mul_zero, add_zero]
  have heval_d : (f.comp (affineIntervalPoly a b c d)).eval (d : ℂ) = f.eval (b : ℂ) := by
    have hdc : (d : ℂ) - (c : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hcd.ne')
    rw [eval_comp, eval_affineIntervalPoly]
    congr 1
    push_cast
    field_simp [hdc]
    ring
  rw [asympMomentGrowth_comp_affineIntervalPoly f hab hcd, heval_c, heval_d]
  exact hf

/-- Affine interval invariance of `SubEndpointMomentGrowthQuestion`: the existence of a complex
polynomial $f$ with $L_{a, b}(f) < \max(|f(a)|, |f(b)|)$ is equivalent across all nondegenerate
compact intervals $[a, b]$ ($a < b$) and $[c, d]$ ($c < d$). -/
theorem subEndpointMomentGrowthQuestion_iff_of_lt {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    SubEndpointMomentGrowthQuestion a b ↔ SubEndpointMomentGrowthQuestion c d :=
  ⟨subEndpointMomentGrowthQuestion_of_lt hab hcd, subEndpointMomentGrowthQuestion_of_lt hcd hab⟩

/-- Polynomials of degree at most $1$ are eliminated from `SubEndpointMomentGrowthQuestion` on
every nondegenerate interval $[a, b]$ ($a < b$): $\max(|f(a)|, |f(b)|) \le L_{a, b}(f)$. -/
theorem max_norm_endpoints_le_asympMomentGrowth_of_natDegree_le_one {f : ℂ[X]} {a b : ℝ}
    (hab : a < b) (hdeg : f.natDegree ≤ 1) :
    max ‖f.eval (a : ℂ)‖ ‖f.eval (b : ℂ)‖ ≤ asympMomentGrowth f a b :=
  (asympMomentGrowth_eq_max_of_natDegree_le_one hab hdeg).symm.le

/-- Polynomials taking real values throughout $[a, b]$ ($a < b$) satisfy
$\max(|f(a)|, |f(b)|) \le L_{a, b}(f)$. -/
theorem max_norm_endpoints_le_asympMomentGrowth_of_im_eval_eq_zero {f : ℂ[X]} {a b : ℝ}
    (hab : a < b) (hreal : ∀ x ∈ Set.Icc a b, (f.eval (x : ℂ)).im = 0) :
    max ‖f.eval (a : ℂ)‖ ‖f.eval (b : ℂ)‖ ≤ asympMomentGrowth f a b := by
  rw [asympMomentGrowth_eq_intervalSupNorm_of_im_eval_eq_zero hab hreal]
  exact max_le (norm_eval_le_intervalSupNorm f (Set.left_mem_Icc.mpr hab.le))
    (norm_eval_le_intervalSupNorm f (Set.right_mem_Icc.mpr hab.le))

/-- Polynomials with real coefficients are eliminated from `SubEndpointMomentGrowthQuestion` on
every nondegenerate interval $[a, b]$ ($a < b$): $\max(|f(a)|, |f(b)|) \le L_{a, b}(f)$. -/
theorem max_norm_endpoints_le_asympMomentGrowth_of_coeff_im_eq_zero {f : ℂ[X]} {a b : ℝ}
    (hab : a < b) (hreal : ∀ n : ℕ, (f.coeff n).im = 0) :
    max ‖f.eval (a : ℂ)‖ ‖f.eval (b : ℂ)‖ ≤ asympMomentGrowth f a b := by
  rw [asympMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero hab hreal]
  exact max_le (norm_eval_le_intervalSupNorm f (Set.left_mem_Icc.mpr hab.le))
    (norm_eval_le_intervalSupNorm f (Set.right_mem_Icc.mpr hab.le))

/-- Complex scalar multiples $c \cdot f$ of real-coefficient polynomials are likewise eliminated
from `SubEndpointMomentGrowthQuestion` on every nondegenerate interval $[a, b]$ ($a < b$). -/
theorem max_norm_endpoints_le_asympMomentGrowth_smul_of_coeff_im_eq_zero {c : ℂ} {f : ℂ[X]}
    {a b : ℝ} (hab : a < b) (hreal : ∀ n : ℕ, (f.coeff n).im = 0) :
    max ‖(c • f).eval (a : ℂ)‖ ‖(c • f).eval (b : ℂ)‖ ≤ asympMomentGrowth (c • f) a b := by
  simp only [eval_smul, smul_eq_mul, norm_mul, asympMomentGrowth_smul]
  rw [← mul_max_of_nonneg _ _ (norm_nonneg c)]
  exact mul_le_mul_of_nonneg_left
    (max_norm_endpoints_le_asympMomentGrowth_of_coeff_im_eq_zero hab hreal) (norm_nonneg c)

/-- Left-endpoint modulus $|f(-1)| = |1/4 + i| = \sqrt{17}/4$ for Markowsky and Phung's complex
quadratic $f(z) = 1 - (z + i/2)^2$. -/
theorem norm_eval_neg_one_markowskyPhungComplexPoly :
    ‖markowskyPhungComplexPoly.eval (-1)‖ = Real.sqrt 17 / 4 := by
  rw [eval_neg_one_markowskyPhungComplexPoly, ← circularArcContour_neg_angle,
    norm_circularArcContour]

/-- Right-endpoint modulus $|f(1)| = |1/4 - i| = \sqrt{17}/4$ for Markowsky and Phung's complex
quadratic $f(z) = 1 - (z + i/2)^2$. -/
theorem norm_eval_one_markowskyPhungComplexPoly :
    ‖markowskyPhungComplexPoly.eval 1‖ = Real.sqrt 17 / 4 := by
  rw [eval_one_markowskyPhungComplexPoly, ← circularArcContour_angle,
    norm_circularArcContour]

/-- Endpoint maximum modulus $\max(|f(-1)|, |f(1)|) = \sqrt{17}/4$ for Markowsky and Phung's
complex quadratic $f(z) = 1 - (z + i/2)^2$ on $[-1, 1]$. -/
theorem max_norm_endpoints_markowskyPhungComplexPoly :
    max ‖markowskyPhungComplexPoly.eval (-1)‖ ‖markowskyPhungComplexPoly.eval 1‖ =
      Real.sqrt 17 / 4 := by
  rw [norm_eval_neg_one_markowskyPhungComplexPoly, norm_eval_one_markowskyPhungComplexPoly,
    max_self]

/-- Markowsky and Phung's contour-deformation bound $L_{-1, 1}(f) \le \sqrt{17}/4$ matches the
fixed-endpoint benchmark $\max(|f(-1)|, |f(1)|)$ on $[-1, 1]$. -/
theorem asympMomentGrowth_markowskyPhungComplexPoly_le_max_norm_endpoints :
    asympMomentGrowth markowskyPhungComplexPoly (-1) 1 ≤
      max ‖markowskyPhungComplexPoly.eval (-1)‖ ‖markowskyPhungComplexPoly.eval 1‖ := by
  rw [max_norm_endpoints_markowskyPhungComplexPoly]
  exact asympMomentGrowth_markowskyPhungComplexPoly_le

end Papers.arxiv_2011_06344
