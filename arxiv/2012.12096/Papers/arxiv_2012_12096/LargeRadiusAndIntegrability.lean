module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, Pavel Sasorov, "Persistent
   fluctuations of the swarm size of Brownian bees", arXiv:2012.12096 (v1),
   https://arxiv.org/abs/2012.12096v1, DOI: https://doi.org/10.1103/PhysRevE.103.032140. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12096.Defs
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Convex.Function

/-!
# Large-Radius Homoclinic Limit, 1D Integrability, and Translation Symmetry

Formalization of the one-dimensional conservation laws, the large-$\ell$ homoclinic boundary-layer
solution ($\ell \gg \ell_0$) in $d = 1$ and $d > 1$, the exact integrability of the $d = 1$
system via the cubic potential discriminant and linear integrating factor, and translation
invariance of the non-symmetric one-dimensional swarm problem.

## Main declarations

* `deriv_cubicPotential`, `cubicPotential_critical_points`, `deriv_oneDim_cross_invariant`,
  `deriv_oneDim_energy_invariant`: The two $d = 1$ Hamiltonian conservation laws ($W$ and $E$)
  and the cubic potential $V(P, \lambda)$.
* `cubicDiscriminant`, `cubicPotential_three_real_roots`, `cubicPotential_one_real_root`:
  Cubic discriminant separating three real roots from one real root for $V(P, \lambda) = E$.
* `nonbranching_upper_bound_gt_one_third`, `oneDim_large_radius_constants`,
  `oneDim_zero_cross_invariant_ode`, `oneDim_limiting_normalization_const`:
  Boundary-value determination $W = 0$, $E = 0$, $\lambda = 1/3$, and $k = 1$ for $\ell \gg \ell_0$.
* `largeRadiusLimitingQ_eq_deriv_P`, `exp_largeRadiusLimitingMomentum`,
  `largeRadiusLimitingDensity_eq`, `largeRadiusLimitingP_ode`, `largeRadiusLimitingQ_ode`,
  `largeRadiusLimiting_energy_zero`, `largeRadiusLimiting_cross_zero`,
  `tendsto_largeRadiusLimitingP_atBot`, `tendsto_largeRadiusLimitingMomentum_outward_drift`,
  `integral_largeRadiusLimitingDensity_Iic`:
  Exact identities, ODE verification, boundary values, $-\infty$ asymptotics, and half-line mass
  normalization of the explicit $\mathrm{sech}^2$/$\tanh$ boundary-layer profiles.
* `radialLaplacian_shift`, `tendstoUniformlyOn_boundaryLayer_drift`,
  `tendstoUniformlyOn_radialLaplacian_boundaryLayer`:
  Uniform vanishing of the curvature drift $(d - 1)/r \cdot \partial_r$ in the $d > 1$ boundary
  layer $r = \ell + \xi$ as $\ell \to \infty$.
* `oneDimIntegratingFactorQ`, `oneDimIntegratingFactorQ_solves_ode`,
  `IsNonSymmetricOneDimColeHopfSolution`, `isNonSymmetricOneDimColeHopfSolution_shift_iff`,
  `not_convexOn_rate_of_tendsto_one_third`:
  Linear first-order ODE integrating factor for $Q(x)$, translation invariance on
  $(-\ell_1, \ell_2)$, and non-convexity of rate functions approaching $1/3$.

## Source correspondence

* `BrownianBees_revision_3.tex`, Sec. II,
  Eqs. (`\ref{conslawlambda}`)--(`\ref{V}`).
* `BrownianBees_revision_3.tex`, Sec. III.C,
  Eqs. (`\ref{bound}`)--(`\ref{qsimple}`).
* `BrownianBees_revision_3.tex`, Sec. IV,
  Eqs. (`\ref{Econstlambda}`)--(`\ref{firstorderode}`).
* `BrownianBees_revision_3.tex`, Sec. V, Fig. (`\ref{1dfull}`),
  non-symmetric 1D swarm and non-convexity.
-/

public section

namespace Papers.arxiv_2012_12096

open Real Filter Topology MeasureTheory intervalIntegral

/-! ### 1D Conservation Laws and Cubic Potential Classification -/

/-- The derivative of the effective cubic potential $V(P, \lambda)$ with respect to $P$ is
$(P + 1)(P + \lambda)$ (Eq. `V`). -/
theorem hasDerivAt_cubicPotential (P lam : ℝ) :
    HasDerivAt (fun s ↦ cubicPotential s lam) ((P + 1) * (P + lam)) P := by
  simp only [cubicPotential_def]
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 3) ((1 / 3 : ℝ) * (3 * P ^ 2)) P := by
    simpa using ((hasDerivAt_pow 3 P).const_mul (1 / 3 : ℝ))
  have h2 : HasDerivAt (fun s : ℝ ↦ ((1 + lam) / 2) * s ^ 2)
      (((1 + lam) / 2) * (2 * P)) P := by
    simpa using ((hasDerivAt_pow 2 P).const_mul ((1 + lam) / 2))
  have h3 : HasDerivAt (fun s : ℝ ↦ lam * s) lam P := by
    simpa using ((hasDerivAt_id P).const_mul lam)
  convert (h1.add h2).add h3 using 1
  ring

/-- Derivative formula $\partial_P V(P, \lambda) = (P + 1)(P + \lambda)$ (Eq. `V`). -/
theorem deriv_cubicPotential (P lam : ℝ) :
    deriv (fun s ↦ cubicPotential s lam) P = (P + 1) * (P + lam) :=
  (hasDerivAt_cubicPotential P lam).deriv

/-- The critical points of $V(P, \lambda)$ are $P = -1$ and $P = -\lambda$ (Eq. `V`). -/
theorem cubicPotential_critical_points (P lam : ℝ) :
    deriv (fun s ↦ cubicPotential s lam) P = 0 ↔ P = -1 ∨ P = -lam := by
  rw [deriv_cubicPotential, mul_eq_zero]
  constructor
  · rintro (h | h); · left; linarith
    · right; linarith
  · rintro (rfl | rfl); · left; ring
    · right; ring

/-- First $d = 1$ conservation law: $Q' P' + Q (P + 1)(P + \lambda)$ has zero derivative along
solutions of the stationary 1D Cole--Hopf equations (Eq. `conslawlambda`). -/
theorem deriv_oneDim_cross_invariant {Q P : ℝ → ℝ} {lam x : ℝ}
    (hQdiff : DifferentiableAt ℝ Q x) (hdQdiff : DifferentiableAt ℝ (deriv Q) x)
    (hPdiff : DifferentiableAt ℝ P x) (hdPdiff : DifferentiableAt ℝ (deriv P) x)
    (hQode : deriv (deriv Q) x + (2 * P x + 1 + lam) * Q x = 0)
    (hPode : deriv (deriv P) x + (P x + 1) * (P x + lam) = 0) :
    deriv (fun s ↦ deriv Q s * deriv P s + Q s * (P s + 1) * (P s + lam)) x = 0 := by
  have hd1 : HasDerivAt (fun s ↦ deriv Q s * deriv P s)
      (deriv (deriv Q) x * deriv P x + deriv Q x * deriv (deriv P) x) x :=
    hdQdiff.hasDerivAt.mul hdPdiff.hasDerivAt
  have hd2 : HasDerivAt (fun s ↦ Q s * (P s + 1) * (P s + lam))
      ((deriv Q x * (P x + 1) + Q x * deriv P x) * (P x + lam) +
        Q x * (P x + 1) * deriv P x) x :=
    ((hQdiff.hasDerivAt.mul (hPdiff.hasDerivAt.add_const 1)).mul
      (hPdiff.hasDerivAt.add_const lam))
  have hd : HasDerivAt (fun s ↦ deriv Q s * deriv P s + Q s * (P s + 1) * (P s + lam))
      ((deriv (deriv Q) x * deriv P x + deriv Q x * deriv (deriv P) x) +
        ((deriv Q x * (P x + 1) + Q x * deriv P x) * (P x + lam) +
          Q x * (P x + 1) * deriv P x)) x := hd1.add hd2
  rw [hd.deriv]
  have hQ' : deriv (deriv Q) x = -(2 * P x + 1 + lam) * Q x := by linarith
  have hP' : deriv (deriv P) x = -(P x + 1) * (P x + lam) := by linarith
  rw [hQ', hP']; ring

/-- Second $d = 1$ conservation law: the mechanical energy $\frac{1}{2}(P')^2 + V(P, \lambda)$ has
zero derivative along solutions of the 1D $P$-equation (Eq. `Econstlambda`). -/
theorem deriv_oneDim_energy_invariant {P : ℝ → ℝ} {lam x : ℝ}
    (hPdiff : DifferentiableAt ℝ P x) (hdPdiff : DifferentiableAt ℝ (deriv P) x)
    (hPode : deriv (deriv P) x + (P x + 1) * (P x + lam) = 0) :
    deriv (fun s ↦ (1 / 2 : ℝ) * (deriv P s) ^ 2 + cubicPotential (P s) lam) x = 0 := by
  have hd1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (deriv P s) ^ 2)
      ((1 / 2 : ℝ) * (2 * deriv P x ^ 1 * deriv (deriv P) x)) x :=
    ((hdPdiff.hasDerivAt.pow 2).const_mul (1 / 2 : ℝ))
  have hd2 : HasDerivAt (fun s ↦ cubicPotential (P s) lam)
      ((P x + 1) * (P x + lam) * deriv P x) x :=
    (hasDerivAt_cubicPotential (P x) lam).comp x hPdiff.hasDerivAt
  have hd : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (deriv P s) ^ 2 + cubicPotential (P s) lam)
      ((1 / 2 : ℝ) * (2 * deriv P x ^ 1 * deriv (deriv P) x) +
        (P x + 1) * (P x + lam) * deriv P x) x := hd1.add hd2
  rw [hd.deriv]
  have hP' : deriv (deriv P) x = -(P x + 1) * (P x + lam) := by linarith
  rw [hP']; ring

/-- Depressed cubic discriminant separating three real roots ($\Delta > 0$) from one real root
($\Delta < 0$) for the energy level equation $V(P, \lambda) = E$ (Sec. `1dcase`). -/
noncomputable def cubicDiscriminant (E lam : ℝ) : ℝ :=
  (1 - lam) ^ 6 / 432 - (E - (1 + lam) * (1 - 4 * lam + lam ^ 2) / 12) ^ 2 / 3

theorem cubicDiscriminant_def (E lam : ℝ) :
    cubicDiscriminant E lam =
      (1 - lam) ^ 6 / 432 - (E - (1 + lam) * (1 - 4 * lam + lam ^ 2) / 12) ^ 2 / 3 := by
  unfold cubicDiscriminant; rfl

/-- Factorization of the cubic discriminant in terms of the critical energy values
$V(-1, \lambda)$ and $V(-\lambda, \lambda)$. -/
theorem cubicDiscriminant_eq (E lam : ℝ) :
    cubicDiscriminant E lam =
      (cubicPotential (-1) lam - E) * (E - cubicPotential (-lam) lam) / 3 := by
  unfold cubicDiscriminant; simp only [cubicPotential_def]; ring

private lemma continuous_cubicPotential (lam : ℝ) :
    Continuous (fun P ↦ cubicPotential P lam) := by
  simp only [cubicPotential_def]; fun_prop

private lemma exists_cubicPotential_bounds (E lam : ℝ) :
    ∃ a b : ℝ, a < -1 ∧ a < -lam ∧ -1 < b ∧ -lam < b ∧
      cubicPotential a lam < E ∧ E < cubicPotential b lam := by
  let M : ℝ := |1 + lam| + |lam| + |E| + 4
  have hM : 4 ≤ M := by
    simp only [M]
    have : 0 ≤ |1 + lam| + |lam| + |E| := by positivity
    linarith
  have h1lam : -M ≤ 1 + lam ∧ 1 + lam ≤ M := by
    simp only [M]
    exact ⟨by linarith [neg_abs_le (1 + lam), abs_nonneg lam, abs_nonneg E],
      by linarith [le_abs_self (1 + lam), abs_nonneg lam, abs_nonneg E]⟩
  have hlam : -M ≤ lam ∧ lam ≤ M := by
    simp only [M]
    exact ⟨by linarith [neg_abs_le lam, abs_nonneg (1 + lam), abs_nonneg E],
      by linarith [le_abs_self lam, abs_nonneg (1 + lam), abs_nonneg E]⟩
  have hE : -M ≤ E ∧ E ≤ M := by
    simp only [M]
    exact ⟨by linarith [neg_abs_le E, abs_nonneg (1 + lam), abs_nonneg lam],
      by linarith [le_abs_self E, abs_nonneg (1 + lam), abs_nonneg lam]⟩
  refine ⟨-3 * M, 3 * M, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · simp only [cubicPotential_def]
    have hM2 : 16 ≤ M ^ 2 := by nlinarith
    have hM3 : 16 * M ≤ M ^ 3 := by nlinarith
    have hquad : ((1 + lam) / 2) * (-3 * M) ^ 2 ≤ (9 / 2 : ℝ) * M ^ 3 := by
      have : (1 + lam) / 2 ≤ M / 2 := by linarith
      nlinarith [sq_nonneg (-3 * M)]
    have hlin : lam * (-3 * M) ≤ 3 * M ^ 2 := by nlinarith
    nlinarith
  · simp only [cubicPotential_def]
    have hM2 : 16 ≤ M ^ 2 := by nlinarith
    have hM3 : 16 * M ≤ M ^ 3 := by nlinarith
    have hquad : -(9 / 2 : ℝ) * M ^ 3 ≤ ((1 + lam) / 2) * (3 * M) ^ 2 := by
      have : -M / 2 ≤ (1 + lam) / 2 := by linarith
      nlinarith [sq_nonneg (3 * M)]
    have hlin : -3 * M ^ 2 ≤ lam * (3 * M) := by nlinarith
    nlinarith

private lemma cubicPotential_root_in_Ioo {E lam x y : ℝ} (hxy : x < y)
    (hx : cubicPotential x lam < E) (hy : E < cubicPotential y lam) :
    ∃ r ∈ Set.Ioo x y, cubicPotential r lam = E := by
  rcases intermediate_value_Icc hxy.le (continuous_cubicPotential lam).continuousOn
    ⟨hx.le, hy.le⟩ with ⟨r, hr, hrE⟩
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hrE⟩ <;> (rintro rfl; linarith)

private lemma cubicPotential_root_in_Ioo_anti {E lam x y : ℝ} (hxy : x < y)
    (hx : E < cubicPotential x lam) (hy : cubicPotential y lam < E) :
    ∃ r ∈ Set.Ioo x y, cubicPotential r lam = E := by
  rcases intermediate_value_Icc' hxy.le (continuous_cubicPotential lam).continuousOn
    ⟨hy.le, hx.le⟩ with ⟨r, hr, hrE⟩
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hrE⟩ <;> (rintro rfl; linarith)

/-- When $\lambda \ne 1$ and the cubic discriminant is positive, $V(P, \lambda) = E$ possesses
three distinct real roots (Sec. `1dcase`). -/
theorem cubicPotential_three_real_roots {E lam : ℝ} (hlam : lam ≠ 1)
    (hdisc : 0 < cubicDiscriminant E lam) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      cubicPotential r₁ lam = E ∧ cubicPotential r₂ lam = E ∧ cubicPotential r₃ lam = E := by
  rw [cubicDiscriminant_eq] at hdisc
  have hprod : 0 < (cubicPotential (-1) lam - E) * (E - cubicPotential (-lam) lam) := by linarith
  obtain ⟨a, b, ha1, halam, hb1, hblam, hVa, hVb⟩ := exists_cubicPotential_bounds E lam
  rcases lt_or_gt_of_ne hlam with hlt | hgt
  · have hVdiff : 0 < cubicPotential (-1) lam - cubicPotential (-lam) lam := by
      simp only [cubicPotential_def]
      have : (1 / 3 : ℝ) * (-1) ^ 3 + (1 + lam) / 2 * (-1) ^ 2 + lam * -1 -
          ((1 / 3 : ℝ) * (-lam) ^ 3 + (1 + lam) / 2 * (-lam) ^ 2 + lam * -lam) =
          (1 - lam) ^ 3 / 6 := by ring
      rw [this]; exact div_pos (pow_pos (by linarith) 3) (by norm_num)
    have hE1 : E < cubicPotential (-1) lam := by
      by_contra hle
      have h1 : cubicPotential (-1) lam - E ≤ 0 := by linarith
      have h2 : 0 ≤ E - cubicPotential (-lam) lam := by linarith
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 h2]
    have hE2 : cubicPotential (-lam) lam < E := by nlinarith
    obtain ⟨r₁, hr₁, h1⟩ := cubicPotential_root_in_Ioo ha1 hVa hE1
    obtain ⟨r₂, hr₂, h2⟩ := cubicPotential_root_in_Ioo_anti (by linarith : (-1 : ℝ) < -lam) hE1 hE2
    obtain ⟨r₃, hr₃, h3⟩ := cubicPotential_root_in_Ioo hblam hE2 hVb
    exact ⟨r₁, r₂, r₃, hr₁.2.trans hr₂.1, hr₂.2.trans hr₃.1, h1, h2, h3⟩
  · have hVdiff : 0 < cubicPotential (-lam) lam - cubicPotential (-1) lam := by
      simp only [cubicPotential_def]
      have : (1 / 3 : ℝ) * (-lam) ^ 3 + (1 + lam) / 2 * (-lam) ^ 2 + lam * -lam -
          ((1 / 3 : ℝ) * (-1) ^ 3 + (1 + lam) / 2 * (-1) ^ 2 + lam * -1) =
          (lam - 1) ^ 3 / 6 := by ring
      rw [this]; exact div_pos (pow_pos (by linarith) 3) (by norm_num)
    have hE1 : cubicPotential (-1) lam < E := by
      by_contra hle
      have h1 : 0 ≤ cubicPotential (-1) lam - E := by linarith
      have h2 : E - cubicPotential (-lam) lam ≤ 0 := by linarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h1 h2]
    have hE2 : E < cubicPotential (-lam) lam := by nlinarith
    obtain ⟨r₁, hr₁, h1⟩ := cubicPotential_root_in_Ioo halam hVa hE2
    obtain ⟨r₂, hr₂, h2⟩ := cubicPotential_root_in_Ioo_anti (by linarith : -lam < (-1 : ℝ)) hE2 hE1
    obtain ⟨r₃, hr₃, h3⟩ := cubicPotential_root_in_Ioo hb1 hE1 hVb
    exact ⟨r₁, r₂, r₃, hr₁.2.trans hr₂.1, hr₂.2.trans hr₃.1, h1, h2, h3⟩

private lemma cubicPotential_sub_eq (x y lam : ℝ) :
    cubicPotential y lam - cubicPotential x lam =
      (y - x) * ((y ^ 2 + x * y + x ^ 2) / 3 + ((1 + lam) / 2) * (y + x) + lam) := by
  simp only [cubicPotential_def]; ring

private lemma cubicPotential_strictMono_outside {x y lam : ℝ}
    (hxy : x < y) (hcase : y ≤ min (-1) (-lam) ∨ max (-1) (-lam) ≤ x) :
    cubicPotential x lam < cubicPotential y lam := by
  rw [← sub_pos, cubicPotential_sub_eq]
  refine mul_pos (sub_pos.mpr hxy) ?_
  have hfac : (y ^ 2 + x * y + x ^ 2) / 3 + ((1 + lam) / 2) * (y + x) + lam =
      ((x + 1) * (x + lam) + (y + 1) * (y + lam) +
        ((x + 1) * (y + lam) + (y + 1) * (x + lam)) / 2) / 3 := by ring
  rw [hfac]
  rcases hcase with hy | hx
  · have hy1 : y ≤ -1 := hy.trans (min_le_left _ _)
    have hylam : y ≤ -lam := hy.trans (min_le_right _ _)
    have h1 : 0 < (x + 1) * (x + lam) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have h2 : 0 ≤ (y + 1) * (y + lam) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have h3 : 0 ≤ (x + 1) * (y + lam) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have h4 : 0 ≤ (y + 1) * (x + lam) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  · have hx1 : -1 ≤ x := (le_max_left _ _).trans hx
    have hxlam : -lam ≤ x := (le_max_right _ _).trans hx
    have h1 : 0 ≤ (x + 1) * (x + lam) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 < (y + 1) * (y + lam) := mul_pos (by linarith) (by linarith)
    have h3 : 0 ≤ (x + 1) * (y + lam) := mul_nonneg (by linarith) (by linarith)
    have h4 : 0 ≤ (y + 1) * (x + lam) := mul_nonneg (by linarith) (by linarith)
    linarith

private lemma cubicPotential_anti_between {x y lam : ℝ}
    (hx : min (-1) (-lam) ≤ x) (hxy : x ≤ y) (hy : y ≤ max (-1) (-lam)) :
    cubicPotential y lam ≤ cubicPotential x lam := by
  rw [← sub_nonpos, cubicPotential_sub_eq]
  refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) ?_
  have hfac : (y ^ 2 + x * y + x ^ 2) / 3 + ((1 + lam) / 2) * (y + x) + lam =
      ((x + 1) * (x + lam) + (y + 1) * (y + lam) - (y - x) ^ 2 / 3) / 2 := by ring
  rw [hfac]
  have hprod_le : ∀ z, min (-1) (-lam) ≤ z → z ≤ max (-1) (-lam) → (z + 1) * (z + lam) ≤ 0 := by
    intro z hz1 hz2
    rcases le_total (-1 : ℝ) (-lam) with h | h
    · rw [min_eq_left h] at hz1; rw [max_eq_right h] at hz2
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · rw [min_eq_right h] at hz1; rw [max_eq_left h] at hz2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hsq : 0 ≤ (y - x) ^ 2 / 3 := div_nonneg (sq_nonneg _) (by norm_num)
  linarith [hprod_le x hx (hxy.trans hy), hprod_le y (hx.trans hxy) hy]

private lemma cubicPotential_no_two_roots {E lam y r : ℝ} (hlam : lam ≠ 1)
    (hdisc : cubicDiscriminant E lam < 0)
    (hyE : cubicPotential y lam = E) (hrE : cubicPotential r lam = E) (hlt : y < r) : False := by
  rw [cubicDiscriminant_eq] at hdisc
  have hprod : (cubicPotential (-1) lam - E) * (E - cubicPotential (-lam) lam) < 0 := by linarith
  let c₁ := min (-1) (-lam)
  let c₂ := max (-1) (-lam)
  have hout : E < cubicPotential c₂ lam ∨ cubicPotential c₁ lam < E := by
    rcases lt_or_gt_of_ne hlam with h1 | h1
    · have hc1 : c₁ = -1 := min_eq_left (by linarith)
      have hc2 : c₂ = -lam := max_eq_right (by linarith)
      rw [hc1, hc2]; by_contra hno
      have h1' : cubicPotential (-lam) lam ≤ E := not_lt.mp (fun h ↦ hno (Or.inl h))
      have h2' : E ≤ cubicPotential (-1) lam := not_lt.mp (fun h ↦ hno (Or.inr h))
      nlinarith [mul_nonneg (sub_nonneg.mpr h2') (sub_nonneg.mpr h1')]
    · have hc1 : c₁ = -lam := min_eq_right (by linarith)
      have hc2 : c₂ = -1 := max_eq_left (by linarith)
      rw [hc1, hc2]; by_contra hno
      have h1' : cubicPotential (-1) lam ≤ E := not_lt.mp (fun h ↦ hno (Or.inl h))
      have h2' : E ≤ cubicPotential (-lam) lam := not_lt.mp (fun h ↦ hno (Or.inr h))
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2') (sub_nonneg.mpr h1')]
  have hge_c2 : ∀ x, c₁ ≤ x → cubicPotential c₂ lam ≤ cubicPotential x lam := by
    intro x hx
    simp only [c₁, c₂] at hx ⊢
    rcases le_total x (max (-1) (-lam)) with hxc | hcx
    · exact cubicPotential_anti_between hx hxc le_rfl
    · rcases eq_or_lt_of_le hcx with rfl | hlt'
      · exact le_rfl
      · exact (cubicPotential_strictMono_outside hlt' (Or.inr le_rfl)).le
  have hle_c1 : ∀ x, x ≤ c₂ → cubicPotential x lam ≤ cubicPotential c₁ lam := by
    intro x hx
    simp only [c₁, c₂] at hx ⊢
    rcases le_total (min (-1) (-lam)) x with hcx | hxc
    · exact cubicPotential_anti_between le_rfl hcx hx
    · rcases eq_or_lt_of_le hxc with rfl | hlt'
      · exact le_rfl
      · exact (cubicPotential_strictMono_outside hlt' (Or.inl le_rfl)).le
  rcases hout with hlt2 | hgt1
  · have hy1 : y < c₁ := lt_of_not_ge fun h ↦ by linarith [hge_c2 y h]
    have hr1 : r < c₁ := lt_of_not_ge fun h ↦ by linarith [hge_c2 r h]
    simp only [c₁] at hr1
    linarith [cubicPotential_strictMono_outside hlt (Or.inl hr1.le)]
  · have hr2 : c₂ < r := lt_of_not_ge fun h ↦ by linarith [hle_c1 r h]
    have hy2 : c₂ < y := lt_of_not_ge fun h ↦ by linarith [hle_c1 y h]
    simp only [c₂] at hy2
    linarith [cubicPotential_strictMono_outside hlt (Or.inr hy2.le)]

/-- When $\lambda \ne 1$ and the cubic discriminant is negative, $V(P, \lambda) = E$ possesses
a unique real root (Sec. `1dcase`). -/
theorem cubicPotential_one_real_root {E lam : ℝ} (hlam : lam ≠ 1)
    (hdisc : cubicDiscriminant E lam < 0) :
    ∃! r : ℝ, cubicPotential r lam = E := by
  obtain ⟨a, b, ha1, _, hb1, _, hVa, hVb⟩ := exists_cubicPotential_bounds E lam
  obtain ⟨r, -, hrE⟩ := cubicPotential_root_in_Ioo (ha1.trans hb1) hVa hVb
  refine ⟨r, hrE, fun y hyE ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact cubicPotential_no_two_roots hlam hdisc hyE hrE hlt
  · exact cubicPotential_no_two_roots hlam hdisc hrE hyE hgt

/-! ### Large-$\ell$ Boundary Values: $W = 0$, $E = 0$, $\lambda = 1/3$, and $k = 1$ -/

/-- Comparison of the large-radius asymptotic rate $R_1(\ell \gg \ell_0) \simeq 1/3$ with the
non-branching upper bound $R_d^{\text{upper bound}} = 1$ (Eqs. `bound` and `r1`). -/
theorem nonbranching_upper_bound_gt_one_third : (1 / 3 : ℝ) < 1 := by norm_num

/-- Boundary-value determination of the integration constants $W = 0$, $P'(\ell) = 0$, $E = 0$,
and $\lambda = 1/3$ for the $d = 1$ large-$\ell$ limiting solution (Sec. `largeell`, Eq. `r1`). -/
theorem oneDim_large_radius_constants {Q P : ℝ → ℝ} {lam ell W E : ℝ}
    (hW0 : deriv Q 0 * deriv P 0 + Q 0 * (P 0 + 1) * (P 0 + lam) = W)
    (hdP0 : deriv P 0 = 0) (hP0 : P 0 = -1)
    (hWell : deriv Q ell * deriv P ell + Q ell * (P ell + 1) * (P ell + lam) = W)
    (hQell : Q ell = 0) (hdQell : deriv Q ell ≠ 0)
    (hEell : (1 / 2 : ℝ) * (deriv P ell) ^ 2 + cubicPotential (P ell) lam = E)
    (hPell : P ell = 0)
    (hE0 : (1 / 2 : ℝ) * (deriv P 0) ^ 2 + cubicPotential (P 0) lam = E) :
    W = 0 ∧ deriv P ell = 0 ∧ E = 0 ∧ lam = 1 / 3 := by
  have hW : W = 0 := by rw [hdP0, hP0] at hW0; linarith
  have hdPell : deriv P ell = 0 := by
    rw [hQell, hW] at hWell
    have hmul : deriv Q ell * deriv P ell = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hdQell
  have hE : E = 0 := by rw [hdPell, hPell, cubicPotential_def] at hEell; linarith
  have hlam : lam = 1 / 3 := by rw [hdP0, hP0, hE, cubicPotential_def] at hE0; linarith
  exact ⟨hW, hdPell, hE, hlam⟩

/-- Reduction of the first conservation law at $W = 0$ to the homogeneous linear ODE
$Q' P' - Q P'' = 0$ (Eq. `conlawlambda2`). -/
theorem oneDim_zero_cross_invariant_ode {Q P : ℝ → ℝ} {lam x : ℝ}
    (hW : deriv Q x * deriv P x + Q x * (P x + 1) * (P x + lam) = 0)
    (hPode : deriv (deriv P) x + (P x + 1) * (P x + lam) = 0) :
    deriv Q x * deriv P x - Q x * deriv (deriv P) x = 0 := by
  have hP'' : deriv (deriv P) x = -(P x + 1) * (P x + lam) := by linarith
  rw [hP'']; linarith

/-- Algebraic determination of the proportionality constant $k = 1$ from the half-line boundary
values $P(0) = 0$ and $P(-\infty) = -1$ (Eq. `findingk`). -/
theorem oneDim_limiting_normalization_const {P : ℝ → ℝ} {k : ℝ}
    (hk : k * ((1 + P 0) ^ 2 - (1 + (-1)) ^ 2) / 2 = 1 / 2)
    (hP0 : P 0 = 0) : k = 1 := by
  rw [hP0] at hk; linarith

/-- Integral determination of $k = 1$ from $\int_{-\infty}^0 k(1 + P(\xi))P'(\xi)\,d\xi = 1/2$
with $P(-\infty) = -1$ and $P(0) = 0$ (Eq. `findingk`). -/
theorem oneDim_limiting_halfline_normalization {P : ℝ → ℝ} {k : ℝ}
    (hPdiff : ∀ xi ∈ Set.Iic (0 : ℝ), DifferentiableAt ℝ P xi)
    (hint : IntegrableOn (fun xi ↦ k * (1 + P xi) * deriv P xi) (Set.Iic (0 : ℝ)))
    (hbot : Tendsto P atBot (nhds (-1))) (hP0 : P 0 = 0)
    (hnorm : ∫ xi in Set.Iic (0 : ℝ), k * (1 + P xi) * deriv P xi = 1 / 2) :
    k = 1 := by
  let F : ℝ → ℝ := fun xi ↦ k * (1 + P xi) ^ 2 / 2
  have hFderiv : ∀ xi ∈ Set.Iic (0 : ℝ),
      HasDerivAt F (k * (1 + P xi) * deriv P xi) xi := by
    intro xi hxi
    convert ((((hPdiff xi hxi).hasDerivAt.const_add 1).pow 2).const_mul k).div_const 2 using 1
    ring
  have hFbot : Tendsto F atBot (nhds 0) := by
    simpa [F] using
      ((((tendsto_const_nhds (x := (1 : ℝ))).add hbot).pow 2).const_mul k).div_const 2
  have hint_eq := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hFderiv hint hFbot
  rw [hnorm] at hint_eq; dsimp [F] at hint_eq; rw [hP0] at hint_eq; linarith

/-! ### Explicit $d = 1$ Homoclinic $\mathrm{sech}^2$/$\tanh$ Solution -/

private lemma sqrt_six_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_two_thirds_mul_sqrt_six : Real.sqrt (2 / 3) * Real.sqrt 6 = 2 := by
  rw [← Real.sqrt_mul (by norm_num)]
  have h4 : (2 / 3 : ℝ) * 6 = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]

private lemma two_div_sqrt_six : 2 / Real.sqrt 6 = Real.sqrt (2 / 3) := by
  rw [div_eq_iff sqrt_six_pos.ne', sqrt_two_thirds_mul_sqrt_six]

private lemma sech_sq_add_tanh_sq (u : ℝ) : (Real.cosh u)⁻¹ ^ 2 + Real.tanh u ^ 2 = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hid := Real.cosh_sq_sub_sinh_sq u
  field_simp [hcosh]; linarith

/-- Derivative relation $P'(\xi) = Q(\xi)$ for the explicit $d = 1$ homoclinic profile
(Eqs. `Psimple`, `Qsimple`). -/
theorem hasDerivAt_largeRadiusLimitingP (xi : ℝ) :
    HasDerivAt largeRadiusLimitingP (largeRadiusLimitingQ xi) xi := by
  have hu : HasDerivAt (fun s ↦ s / Real.sqrt 6) (1 / Real.sqrt 6) xi := by
    simpa using ((hasDerivAt_id xi).div_const (Real.sqrt 6))
  have hcosh : HasDerivAt (fun s ↦ Real.cosh (s / Real.sqrt 6))
      (Real.sinh (xi / Real.sqrt 6) * (1 / Real.sqrt 6)) xi :=
    HasDerivAt.comp (h := fun s ↦ s / Real.sqrt 6) (h₂ := Real.cosh) xi
      (Real.hasDerivAt_cosh (xi / Real.sqrt 6)) hu
  have hinv := hcosh.inv (Real.cosh_pos _).ne'
  have hsq : HasDerivAt (fun s ↦ -1 + (Real.cosh (s / Real.sqrt 6))⁻¹ ^ 2)
      (2 * (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 1 *
        (-(Real.sinh (xi / Real.sqrt 6) * (1 / Real.sqrt 6)) /
          Real.cosh (xi / Real.sqrt 6) ^ 2)) xi :=
    (hinv.pow 2).const_add (-1)
  rw [funext largeRadiusLimitingP_def]
  convert hsq using 1
  rw [largeRadiusLimitingQ_def, Real.tanh_eq_sinh_div_cosh, ← two_div_sqrt_six]; ring

/-- Equality $Q(\xi) = P'(\xi)$ for the limiting profiles (Eqs. `Psimple`, `Qsimple`). -/
theorem largeRadiusLimitingQ_eq_deriv_P (xi : ℝ) :
    largeRadiusLimitingQ xi = deriv largeRadiusLimitingP xi :=
  (hasDerivAt_largeRadiusLimitingP xi).deriv.symm

/-- Cole--Hopf momentum relation $e^{p(\xi)} = P(\xi) + 1$ for the limiting profiles
(Eqs. `Psimple`, `psimple`). -/
theorem exp_largeRadiusLimitingMomentum (xi : ℝ) :
    Real.exp (largeRadiusLimitingMomentum xi) = largeRadiusLimitingP xi + 1 := by
  rw [largeRadiusLimitingMomentum_def, largeRadiusLimitingP_def]
  have hpos : 0 < (Real.cosh (xi / Real.sqrt 6))⁻¹ := inv_pos.mpr (Real.cosh_pos _)
  have h2 : 2 * Real.log (Real.cosh (xi / Real.sqrt 6))⁻¹ =
      Real.log ((Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2) := by rw [Real.log_pow]; ring
  rw [h2, Real.exp_log (sq_pos_of_pos hpos)]; ring

/-- Cole--Hopf density relation $q(\xi) = (1 + P(\xi)) Q(\xi)$ for the limiting profiles
(Eqs. `Psimple`, `Qsimple`, `qsimple`). -/
theorem largeRadiusLimitingDensity_eq (xi : ℝ) :
    largeRadiusLimitingDensity xi = (1 + largeRadiusLimitingP xi) * largeRadiusLimitingQ xi := by
  rw [largeRadiusLimitingDensity_def, largeRadiusLimitingP_def, largeRadiusLimitingQ_def]; ring

/-- First derivative $Q'(\xi) = -(P(\xi) + 1)(P(\xi) + 1/3)$ of the limiting density profile
(Eqs. `eqP2`, `Psimple`, `Qsimple`). -/
theorem hasDerivAt_largeRadiusLimitingQ (xi : ℝ) :
    HasDerivAt largeRadiusLimitingQ
      (-(largeRadiusLimitingP xi + 1) * (largeRadiusLimitingP xi + 1 / 3)) xi := by
  have hu : HasDerivAt (fun s ↦ s / Real.sqrt 6) (1 / Real.sqrt 6) xi := by
    simpa using ((hasDerivAt_id xi).div_const (Real.sqrt 6))
  have htanh : HasDerivAt (fun s ↦ Real.tanh (s / Real.sqrt 6))
      (1 / Real.cosh (xi / Real.sqrt 6) ^ 2 * (1 / Real.sqrt 6)) xi :=
    HasDerivAt.comp (h := fun s ↦ s / Real.sqrt 6) (h₂ := Real.tanh) xi
      (Real.hasDerivAt_tanh (xi / Real.sqrt 6)) hu
  have hsech2 : HasDerivAt (fun s ↦ (Real.cosh (s / Real.sqrt 6))⁻¹ ^ 2)
      (largeRadiusLimitingQ xi) xi := by
    simpa [largeRadiusLimitingP_def] using (hasDerivAt_largeRadiusLimitingP xi).const_add 1
  have hprod : HasDerivAt
      (fun s ↦ -Real.sqrt (2 / 3) * Real.tanh (s / Real.sqrt 6) *
        (Real.cosh (s / Real.sqrt 6))⁻¹ ^ 2)
      ((-Real.sqrt (2 / 3) * (1 / Real.cosh (xi / Real.sqrt 6) ^ 2 * (1 / Real.sqrt 6))) *
          (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2 +
        (-Real.sqrt (2 / 3) * Real.tanh (xi / Real.sqrt 6)) * largeRadiusLimitingQ xi) xi :=
    (htanh.const_mul (-Real.sqrt (2 / 3))).mul hsech2
  rw [funext largeRadiusLimitingQ_def]
  convert hprod using 1
  rw [largeRadiusLimitingP_def, largeRadiusLimitingQ_def]
  have hs : Real.sqrt (2 / 3) * (1 / Real.sqrt 6) = 1 / 3 := by
    rw [← two_div_sqrt_six]
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    field_simp [sqrt_six_pos.ne']; linarith
  have htsq : Real.tanh (xi / Real.sqrt 6) ^ 2 = 1 - (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2 := by
    linarith [sech_sq_add_tanh_sq (xi / Real.sqrt 6)]
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hinv4 : (1 / Real.cosh (xi / Real.sqrt 6) ^ 2) *
      (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2 = (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 4 := by ring
  have hrhs : (-Real.sqrt (2 / 3) * (1 / Real.cosh (xi / Real.sqrt 6) ^ 2 * (1 / Real.sqrt 6))) *
        (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2 +
      (-Real.sqrt (2 / 3) * Real.tanh (xi / Real.sqrt 6)) *
        (-Real.sqrt (2 / 3) * Real.tanh (xi / Real.sqrt 6) *
          (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2) =
      -(Real.sqrt (2 / 3) * (1 / Real.sqrt 6)) *
        ((1 / Real.cosh (xi / Real.sqrt 6) ^ 2) * (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2) +
      Real.sqrt (2 / 3) ^ 2 * Real.tanh (xi / Real.sqrt 6) ^ 2 *
        (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2 := by ring
  rw [hrhs, hinv4, htsq, hs, h23]; ring

/-- The explicit profile $P(\xi)$ solves $P'' + (P + 1)(P + 1/3) = 0$ (Eqs. `eqP2`, `Psimple`). -/
theorem largeRadiusLimitingP_ode (xi : ℝ) :
    deriv (deriv largeRadiusLimitingP) xi +
      (largeRadiusLimitingP xi + 1) * (largeRadiusLimitingP xi + 1 / 3) = 0 := by
  have heq : deriv largeRadiusLimitingP = largeRadiusLimitingQ :=
    funext fun s ↦ (largeRadiusLimitingQ_eq_deriv_P s).symm
  rw [heq, (hasDerivAt_largeRadiusLimitingQ xi).deriv]; ring

/-- The explicit profile $Q(\xi)$ solves $Q'' + (2P + 1 + 1/3) Q = 0$ (Eqs. `eqQ2`, `Qsimple`). -/
theorem largeRadiusLimitingQ_ode (xi : ℝ) :
    deriv (deriv largeRadiusLimitingQ) xi +
      (2 * largeRadiusLimitingP xi + 1 + 1 / 3) * largeRadiusLimitingQ xi = 0 := by
  have heq : deriv largeRadiusLimitingQ =
      fun s ↦ -(largeRadiusLimitingP s + 1) * (largeRadiusLimitingP s + 1 / 3) :=
    funext fun s ↦ (hasDerivAt_largeRadiusLimitingQ s).deriv
  have hprod : HasDerivAt
      (fun s ↦ -(largeRadiusLimitingP s + 1) * (largeRadiusLimitingP s + 1 / 3))
      ((-largeRadiusLimitingQ xi) * (largeRadiusLimitingP xi + 1 / 3) +
        -(largeRadiusLimitingP xi + 1) * largeRadiusLimitingQ xi) xi :=
    (((hasDerivAt_largeRadiusLimitingP xi).add_const 1).neg).mul
      ((hasDerivAt_largeRadiusLimitingP xi).add_const (1 / 3))
  rw [heq, hprod.deriv]; ring

/-- Zero mechanical energy $\frac{1}{2}(P')^2 + V(P, 1/3) = 0$ along the homoclinic trajectory
(Eqs. `Econstlambda`, `Psimple`). -/
theorem largeRadiusLimiting_energy_zero (xi : ℝ) :
    (1 / 2 : ℝ) * (deriv largeRadiusLimitingP xi) ^ 2 +
      cubicPotential (largeRadiusLimitingP xi) (1 / 3) = 0 := by
  rw [← largeRadiusLimitingQ_eq_deriv_P, largeRadiusLimitingQ_def,
    largeRadiusLimitingP_def, cubicPotential_def]
  have h23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have htsq : Real.tanh (xi / Real.sqrt 6) ^ 2 = 1 - (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2 := by
    linarith [sech_sq_add_tanh_sq (xi / Real.sqrt 6)]
  calc
    (1 / 2 : ℝ) * (-Real.sqrt (2 / 3) * Real.tanh (xi / Real.sqrt 6) *
        (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2) ^ 2 +
      ((1 / 3 : ℝ) * (-1 + (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2) ^ 3 +
        (1 + 1 / 3) / 2 * (-1 + (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2) ^ 2 +
        (1 / 3) * (-1 + (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2))
      = (1 / 2 : ℝ) * Real.sqrt (2 / 3) ^ 2 * Real.tanh (xi / Real.sqrt 6) ^ 2 *
          (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 4 +
        (1 / 3 : ℝ) * (-1 + (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2) *
          (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 4 := by ring
    _ = (1 / 2 : ℝ) * (2 / 3) * (1 - (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2) *
          (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 4 +
        (1 / 3 : ℝ) * (-1 + (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2) *
          (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 4 := by rw [h23, htsq]
    _ = 0 := by ring

/-- Zero cross-invariant $Q' P' + Q (P + 1)(P + 1/3) = 0$ along the limiting solution
(Eq. `conslawlambda`). -/
theorem largeRadiusLimiting_cross_zero (xi : ℝ) :
    deriv largeRadiusLimitingQ xi * deriv largeRadiusLimitingP xi +
      largeRadiusLimitingQ xi * (largeRadiusLimitingP xi + 1) *
        (largeRadiusLimitingP xi + 1 / 3) = 0 := by
  rw [(hasDerivAt_largeRadiusLimitingQ xi).deriv, ← largeRadiusLimitingQ_eq_deriv_P]; ring

/-- Boundary value $P(0) = 0$ at the absorbing wall $\xi = 0$ (Eq. `Psimple`). -/
theorem largeRadiusLimitingP_zero : largeRadiusLimitingP 0 = 0 := by
  simp [largeRadiusLimitingP_def]

/-- Boundary value $P'(0) = 0$ at $\xi = 0$ (Eq. `Psimple`). -/
theorem deriv_largeRadiusLimitingP_zero : deriv largeRadiusLimitingP 0 = 0 := by
  rw [← largeRadiusLimitingQ_eq_deriv_P]; simp [largeRadiusLimitingQ_def]

/-- Boundary value $Q(0) = 0$ at the absorbing wall $\xi = 0$ (Eq. `Qsimple`). -/
theorem largeRadiusLimitingQ_zero : largeRadiusLimitingQ 0 = 0 := by
  simp [largeRadiusLimitingQ_def]

/-- Boundary value $p(0) = 0$ at the absorbing wall $\xi = 0$ (Eq. `psimple`). -/
theorem largeRadiusLimitingMomentum_zero : largeRadiusLimitingMomentum 0 = 0 := by
  simp [largeRadiusLimitingMomentum_def]

/-- Boundary value $q(0) = 0$ at the absorbing wall $\xi = 0$ (Eq. `qsimple`). -/
theorem largeRadiusLimitingDensity_zero : largeRadiusLimitingDensity 0 = 0 := by
  simp [largeRadiusLimitingDensity_def]

private lemma tendsto_div_sqrt_six_atBot : Tendsto (fun xi : ℝ ↦ xi / Real.sqrt 6) atBot atBot :=
  Filter.Tendsto.atBot_div_const sqrt_six_pos tendsto_id

private lemma tendsto_sech_sq_atBot :
    Tendsto (fun xi : ℝ ↦ (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2) atBot (nhds 0) := by
  have hinv : Tendsto (fun xi : ℝ ↦ (Real.cosh (xi / Real.sqrt 6))⁻¹) atBot (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_cosh_atBot.comp tendsto_div_sqrt_six_atBot)
  simpa using hinv.pow 2

/-- Bulk suppression asymptotic $\lim_{\xi \to -\infty} P(\xi) = -1$ (Eq. `Psimple`). -/
theorem tendsto_largeRadiusLimitingP_atBot : Tendsto largeRadiusLimitingP atBot (nhds (-1)) := by
  rw [funext largeRadiusLimitingP_def]
  simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add tendsto_sech_sq_atBot

/-- Bulk suppression asymptotic $\lim_{\xi \to -\infty} Q(\xi) = 0$ (Eq. `Qsimple`). -/
theorem tendsto_largeRadiusLimitingQ_atBot : Tendsto largeRadiusLimitingQ atBot (nhds 0) := by
  rw [funext largeRadiusLimitingQ_def]
  have htanh : Tendsto (fun xi : ℝ ↦ Real.tanh (xi / Real.sqrt 6)) atBot (nhds (-1)) :=
    Real.tendsto_tanh_atBot.comp tendsto_div_sqrt_six_atBot
  simpa using (htanh.const_mul (-Real.sqrt (2 / 3))).mul tendsto_sech_sq_atBot

/-- Bulk suppression asymptotic $\lim_{\xi \to -\infty} q(\xi) = 0$ (Eq. `qsimple`). -/
theorem tendsto_largeRadiusLimitingDensity_atBot :
    Tendsto largeRadiusLimitingDensity atBot (nhds 0) := by
  have heq : largeRadiusLimitingDensity =
      fun xi ↦ (1 + largeRadiusLimitingP xi) * largeRadiusLimitingQ xi :=
    funext largeRadiusLimitingDensity_eq
  rw [heq]
  have hP1 : Tendsto (fun xi ↦ 1 + largeRadiusLimitingP xi) atBot (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_largeRadiusLimitingP_atBot
  simpa using hP1.mul tendsto_largeRadiusLimitingQ_atBot

/-- Outward drift asymptotic $p(\xi) - \frac{2}{\sqrt{6}} \xi \to 2 \ln 2$ as $\xi \to -\infty$
(Sec. `largeell`, Eq. `psimple`). -/
theorem tendsto_largeRadiusLimitingMomentum_outward_drift :
    Tendsto (fun xi ↦ largeRadiusLimitingMomentum xi - (2 / Real.sqrt 6) * xi)
      atBot (nhds (2 * Real.log 2)) := by
  have heq : (fun xi ↦ largeRadiusLimitingMomentum xi - (2 / Real.sqrt 6) * xi) =
      fun xi ↦ -2 * Real.log ((1 + Real.exp (2 * (xi / Real.sqrt 6))) / 2) := by
    ext xi
    set u := xi / Real.sqrt 6
    have hcosh_eq : Real.cosh u = Real.exp (-u) * ((1 + Real.exp (2 * u)) / 2) := by
      rw [Real.cosh_eq]
      have hexp : Real.exp u = Real.exp (-u) * Real.exp (2 * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hpos1 : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hpos2 : 0 < (1 + Real.exp (2 * u)) / 2 := by positivity
    rw [largeRadiusLimitingMomentum_def, Real.log_inv, hcosh_eq,
      Real.log_mul hpos1.ne' hpos2.ne', Real.log_exp]
    have hu : (2 / Real.sqrt 6) * xi = 2 * u := by simp [u]; ring
    rw [hu]; ring
  rw [heq]
  have hexp : Tendsto (fun xi : ℝ ↦ Real.exp (2 * (xi / Real.sqrt 6))) atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 2) tendsto_div_sqrt_six_atBot)
  have harg : Tendsto (fun xi : ℝ ↦ (1 + Real.exp (2 * (xi / Real.sqrt 6))) / 2)
      atBot (nhds (1 / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hexp).div_const 2
  have hlog : Tendsto (fun xi : ℝ ↦ Real.log ((1 + Real.exp (2 * (xi / Real.sqrt 6))) / 2))
      atBot (nhds (Real.log (1 / 2))) := harg.log (by norm_num)
  have hlim : -2 * Real.log (1 / 2) = 2 * Real.log 2 := by rw [one_div, Real.log_inv]; ring
  rw [← hlim]; exact hlog.const_mul (-2)

private lemma continuous_largeRadiusLimitingDensity : Continuous largeRadiusLimitingDensity := by
  rw [funext largeRadiusLimitingDensity_def]
  have h1 : Continuous (fun xi : ℝ ↦ -Real.sqrt (2 / 3) * Real.tanh (xi / Real.sqrt 6)) :=
    continuous_const.mul (Real.continuous_tanh.comp (continuous_id.div_const _))
  have h2 : Continuous (fun xi : ℝ ↦ (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 4) :=
    ((Real.continuous_cosh.comp (continuous_id.div_const _)).inv₀
      (fun xi ↦ (Real.cosh_pos _).ne')).pow 4
  exact h1.mul h2

private lemma nonneg_largeRadiusLimitingDensity_of_nonpos {xi : ℝ} (hxi : xi ≤ 0) :
    0 ≤ largeRadiusLimitingDensity xi := by
  rw [largeRadiusLimitingDensity_def]
  have hu : xi / Real.sqrt 6 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hxi sqrt_six_pos.le
  have htanh : Real.tanh (xi / Real.sqrt 6) ≤ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr hu) (Real.cosh_pos _).le
  have h1 : 0 ≤ -Real.sqrt (2 / 3) * Real.tanh (xi / Real.sqrt 6) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _)) htanh
  exact mul_nonneg h1 (pow_nonneg (by positivity) 4)

private lemma hasDerivAt_half_sq_one_add_P (xi : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (1 + largeRadiusLimitingP s) ^ 2)
      (largeRadiusLimitingDensity xi) xi := by
  convert ((((hasDerivAt_largeRadiusLimitingP xi).const_add 1).pow 2).const_mul (1 / 2 : ℝ))
    using 1
  rw [largeRadiusLimitingDensity_eq]; ring

private lemma integrableOn_largeRadiusLimitingDensity_Iic :
    IntegrableOn largeRadiusLimitingDensity (Set.Iic (0 : ℝ)) := by
  have hneg : Tendsto (fun ell : ℝ ↦ -ell) atTop atBot := Filter.tendsto_neg_atTop_atBot
  have hnorm_tendsto :
      Tendsto (fun ell : ℝ ↦ ∫ xi in (-ell)..(0 : ℝ), ‖largeRadiusLimitingDensity xi‖)
        atTop (nhds (1 / 2 : ℝ)) := by
    have hev : (fun ell : ℝ ↦ ∫ xi in (-ell)..(0 : ℝ), ‖largeRadiusLimitingDensity xi‖) =ᶠ[atTop]
        fun ell : ℝ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 + largeRadiusLimitingP (-ell)) ^ 2 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with ell hell
      have hcongr : ∫ xi in (-ell)..(0 : ℝ), ‖largeRadiusLimitingDensity xi‖ =
          ∫ xi in (-ell)..(0 : ℝ), largeRadiusLimitingDensity xi := by
        refine intervalIntegral.integral_congr fun xi hxi ↦ ?_
        rw [Set.uIcc_of_le (by linarith : -ell ≤ 0)] at hxi
        exact Real.norm_of_nonneg (nonneg_largeRadiusLimitingDensity_of_nonpos hxi.2)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun xi _ ↦ hasDerivAt_half_sq_one_add_P xi)
        (continuous_largeRadiusLimitingDensity.intervalIntegrable _ _)]
      simp [largeRadiusLimitingP_zero]
    rw [tendsto_congr' hev]
    have hlimF : Tendsto (fun ell : ℝ ↦ (1 / 2 : ℝ) * (1 + largeRadiusLimitingP (-ell)) ^ 2)
        atTop (nhds 0) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_largeRadiusLimitingP_atBot.comp hneg)).pow 2).const_mul (1 / 2 : ℝ)
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hlimF
  exact MeasureTheory.integrableOn_Iic_of_intervalIntegral_norm_tendsto (1 / 2 : ℝ) 0
    (fun ell ↦ continuous_largeRadiusLimitingDensity.integrableOn_Ioc) hneg hnorm_tendsto

/-- Half-line mass normalization $\int_{-\infty}^0 q(\xi)\,d\xi = 1/2$ for the limiting gas
density (Eqs. `findingk`, `qsimple`). -/
theorem integral_largeRadiusLimitingDensity_Iic :
    ∫ xi in Set.Iic (0 : ℝ), largeRadiusLimitingDensity xi = 1 / 2 := by
  have hbot : Tendsto (fun xi ↦ (1 / 2 : ℝ) * (1 + largeRadiusLimitingP xi) ^ 2)
      atBot (nhds 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_largeRadiusLimitingP_atBot).pow 2).const_mul (1 / 2 : ℝ)
  rw [MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    (fun xi _ ↦ hasDerivAt_half_sq_one_add_P xi)
    integrableOn_largeRadiusLimitingDensity_Iic hbot]
  simp [largeRadiusLimitingP_zero]

/-- Truncated half-line mass integral $\int_{-\ell}^0 q(\xi)\,d\xi \to 1/2$ as $\ell \to \infty$
(Eqs. `findingk`, `qsimple`). -/
theorem tendsto_integral_largeRadiusLimitingDensity :
    Tendsto (fun ell ↦ ∫ xi in (-ell)..(0 : ℝ), largeRadiusLimitingDensity xi)
      atTop (nhds (1 / 2)) := by
  rw [← integral_largeRadiusLimitingDensity_Iic]
  exact MeasureTheory.intervalIntegral_tendsto_integral_Iic 0
    integrableOn_largeRadiusLimitingDensity_Iic Filter.tendsto_neg_atTop_atBot

/-! ### Higher-Dimensional Boundary-Layer Convergence ($d > 1$) -/

/-- Exact decomposition of the $d$-dimensional radial Laplacian of a boundary-layer profile
$r \mapsto f(r - \ell)$ evaluated at $r = \ell + \xi$ (Sec. `largeell`). -/
theorem radialLaplacian_shift (d : ℕ) (f : ℝ → ℝ) (ell xi : ℝ) :
    radialLaplacian d (fun r ↦ f (r - ell)) (ell + xi) =
      deriv (deriv f) xi + ((d : ℝ) - 1) / (ell + xi) * deriv f xi := by
  rw [radialLaplacian_def]
  have hd1 : deriv (fun r ↦ f (r - ell)) = fun r ↦ deriv f (r - ell) :=
    funext (deriv_comp_sub_const f ell)
  have hd1_val : deriv (fun r ↦ f (r - ell)) (ell + xi) = deriv f xi := by rw [hd1]; simp
  have hd2_val : deriv (deriv (fun r ↦ f (r - ell))) (ell + xi) = deriv (deriv f) xi := by
    rw [hd1, deriv_comp_sub_const (deriv f) ell (ell + xi)]; simp
  rw [hd1_val, hd2_val]

/-- Uniform convergence to zero of the curvature drift $\frac{d - 1}{\ell + \xi} f'(\xi)$ on any
compact boundary-layer slab $\xi \in [-M, 0]$ as $\ell \to \infty$ (Sec. `largeell`). -/
theorem tendstoUniformlyOn_boundaryLayer_drift (d : ℕ) {M : ℝ} (_hM : 0 < M)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    TendstoUniformlyOn (fun ell xi ↦ ((d : ℝ) - 1) / (ell + xi) * deriv f xi)
      (fun _ ↦ (0 : ℝ)) atTop (Set.Icc (-M) 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_bound : ∀ xi ∈ Set.Icc (-M) 0, ‖deriv f xi‖ ≤ C :=
    fun xi hxi ↦ (hC₀ xi hxi).trans (le_max_left _ _)
  filter_upwards [eventually_gt_atTop (M + |(d : ℝ) - 1| * C / ε)] with ell hell xi hxi
  have hdenom_pos : 0 < ell + xi := by
    have : 0 ≤ |(d : ℝ) - 1| * C / ε := div_nonneg (mul_nonneg (abs_nonneg _) hC_pos.le) hε.le
    linarith [hxi.1]
  have hdenom_gt : |(d : ℝ) - 1| * C / ε < ell + xi := by linarith [hxi.1]
  rw [Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_div, abs_of_pos hdenom_pos]
  calc
    |(d : ℝ) - 1| / (ell + xi) * |deriv f xi|
      ≤ |(d : ℝ) - 1| / (ell + xi) * C :=
        mul_le_mul_of_nonneg_left (hC_bound xi hxi) (div_nonneg (abs_nonneg _) hdenom_pos.le)
    _ = |(d : ℝ) - 1| * C / (ell + xi) := by ring
    _ < ε := by
        rw [div_lt_iff₀ hdenom_pos]
        linarith [(div_lt_iff₀ hε).mp hdenom_gt]

/-- Uniform convergence of the $d$-dimensional radial Laplacian $\nabla_r^2 [f(r - \ell)]$ at
$r = \ell + \xi$ to the 1D second derivative $f''(\xi)$ on $[-M, 0]$ as $\ell \to \infty$
(Sec. `largeell`). -/
theorem tendstoUniformlyOn_radialLaplacian_boundaryLayer (d : ℕ) {M : ℝ} (hM : 0 < M)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    TendstoUniformlyOn (fun ell xi ↦ radialLaplacian d (fun r ↦ f (r - ell)) (ell + xi))
      (fun xi ↦ deriv (deriv f) xi) atTop (Set.Icc (-M) 0) := by
  have hdrift := tendstoUniformlyOn_boundaryLayer_drift d hM hf
  rw [Metric.tendstoUniformlyOn_iff] at hdrift ⊢
  intro ε hε
  filter_upwards [hdrift ε hε] with ell hell xi hxi
  have hdist : dist (deriv (deriv f) xi) (radialLaplacian d (fun r ↦ f (r - ell)) (ell + xi)) =
      dist 0 (((d : ℝ) - 1) / (ell + xi) * deriv f xi) := by
    rw [radialLaplacian_shift, Real.dist_eq, Real.dist_eq]; ring_nf
  rw [hdist]; exact hell xi hxi

/-! ### 1D Integrating Factor and Non-Symmetric Swarm Translation Invariance -/

/-- General integrating-factor solution $Q(x) = C P'(x) + W P'(x) \int_{x_0}^x P'(s)^{-2}\,ds$
of the first-order linear ODE $Q' P' - Q P'' = W$ (Eq. `firstorderode`). -/
noncomputable def oneDimIntegratingFactorQ (P : ℝ → ℝ) (x₀ C W x : ℝ) : ℝ :=
  C * deriv P x + W * deriv P x * ∫ s in x₀..x, (deriv P s)⁻¹ ^ 2

theorem oneDimIntegratingFactorQ_def (P : ℝ → ℝ) (x₀ C W x : ℝ) :
    oneDimIntegratingFactorQ P x₀ C W x =
      C * deriv P x + W * deriv P x * ∫ s in x₀..x, (deriv P s)⁻¹ ^ 2 := by
  unfold oneDimIntegratingFactorQ; rfl

/-- When $P$ is $C^2$ with nonvanishing derivative on $[x_0, x]$, the integrating-factor profile
`oneDimIntegratingFactorQ` satisfies $Q'(x) P'(x) - Q(x) P''(x) = W$ (Eq. `firstorderode`). -/
theorem oneDimIntegratingFactorQ_solves_ode {P : ℝ → ℝ} {x₀ x C W : ℝ}
    (hP : ContDiff ℝ 2 P) (hP' : ∀ s ∈ Set.uIcc x₀ x, deriv P s ≠ 0) :
    deriv (oneDimIntegratingFactorQ P x₀ C W) x * deriv P x -
      oneDimIntegratingFactorQ P x₀ C W x * deriv (deriv P) x = W := by
  have hdP_cont : Continuous (deriv P) := hP.continuous_deriv (by norm_num)
  have hdP_diff : DifferentiableAt ℝ (deriv P) x := hP.differentiable_deriv_two.differentiableAt
  have hinv_contOn : ContinuousOn (fun s ↦ (deriv P s)⁻¹ ^ 2) (Set.uIcc x₀ x) :=
    (hdP_cont.continuousOn.inv₀ hP').pow 2
  have hinv_contAt : ContinuousAt (fun s ↦ (deriv P s)⁻¹ ^ 2) x :=
    (hdP_cont.continuousAt.inv₀ (hP' x Set.right_mem_uIcc)).pow 2
  have hinv_meas : StronglyMeasurableAtFilter (fun s ↦ (deriv P s)⁻¹ ^ 2) (𝓝 x) :=
    (hdP_cont.measurable.inv.pow_const 2).stronglyMeasurable.stronglyMeasurableAtFilter
  have hint_deriv : HasDerivAt (fun u ↦ ∫ s in x₀..u, (deriv P s)⁻¹ ^ 2)
      ((deriv P x)⁻¹ ^ 2) x :=
    intervalIntegral.integral_hasDerivAt_right hinv_contOn.intervalIntegrable hinv_meas hinv_contAt
  have hQ_deriv : HasDerivAt (oneDimIntegratingFactorQ P x₀ C W)
      (C * deriv (deriv P) x +
        (W * deriv (deriv P) x * (∫ s in x₀..x, (deriv P s)⁻¹ ^ 2) +
          W * deriv P x * (deriv P x)⁻¹ ^ 2)) x := by
    unfold oneDimIntegratingFactorQ
    exact (hdP_diff.hasDerivAt.const_mul C).add
      ((hdP_diff.hasDerivAt.const_mul W).mul hint_deriv)
  rw [hQ_deriv.deriv, oneDimIntegratingFactorQ_def]
  have hx_ne : deriv P x ≠ 0 := hP' x Set.right_mem_uIcc
  calc
    (C * deriv (deriv P) x +
        (W * deriv (deriv P) x * (∫ s in x₀..x, (deriv P s)⁻¹ ^ 2) +
          W * deriv P x * (deriv P x)⁻¹ ^ 2)) * deriv P x -
      (C * deriv P x + W * deriv P x * ∫ s in x₀..x, (deriv P s)⁻¹ ^ 2) * deriv (deriv P) x
      = W * (deriv P x * (deriv P x)⁻¹) ^ 2 := by ring
    _ = W := by rw [mul_inv_cancel₀ hx_ne]; ring

/-- Non-symmetric 1D stationary Cole--Hopf boundary-value problem on $(x_1, x_2)$ with absorbing
boundary conditions $Q(x_2) = P(x_2) = 0$ at the right wall and zero-density / suppressed-branching
boundary conditions $Q(x_1) = 0$, $P(x_1) = -1$ at the left wall (Sec. `summary`). -/
def IsNonSymmetricOneDimColeHopfSolution (Q P : ℝ → ℝ) (lam x₁ x₂ : ℝ) : Prop :=
  x₁ < x₂ ∧
  (∀ x ∈ Set.Ioo x₁ x₂, deriv (deriv Q) x + (2 * P x + 1 + lam) * Q x = 0) ∧
  (∀ x ∈ Set.Ioo x₁ x₂, deriv (deriv P) x + (P x + 1) * (P x + lam) = 0) ∧
  Q x₂ = 0 ∧ P x₂ = 0 ∧
  Q x₁ = 0 ∧ P x₁ = -1 ∧
  ∫ x in x₁..x₂, Q x * (P x + 1) = 1

theorem isNonSymmetricOneDimColeHopfSolution_def (Q P : ℝ → ℝ) (lam x₁ x₂ : ℝ) :
    IsNonSymmetricOneDimColeHopfSolution Q P lam x₁ x₂ ↔
      x₁ < x₂ ∧
      (∀ x ∈ Set.Ioo x₁ x₂, deriv (deriv Q) x + (2 * P x + 1 + lam) * Q x = 0) ∧
      (∀ x ∈ Set.Ioo x₁ x₂, deriv (deriv P) x + (P x + 1) * (P x + lam) = 0) ∧
      Q x₂ = 0 ∧ P x₂ = 0 ∧
      Q x₁ = 0 ∧ P x₁ = -1 ∧
      ∫ x in x₁..x₂, Q x * (P x + 1) = 1 := by
  unfold IsNonSymmetricOneDimColeHopfSolution; rfl

/-- Exact spatial translation invariance of the non-symmetric 1D stationary Cole--Hopf system on
$(-\ell_1, \ell_2)$ under $x \mapsto x - a$ (Sec. `summary`). -/
theorem isNonSymmetricOneDimColeHopfSolution_shift_iff
    (Q P : ℝ → ℝ) (lam ell₁ ell₂ a : ℝ) :
    IsNonSymmetricOneDimColeHopfSolution (fun x ↦ Q (x - a)) (fun x ↦ P (x - a))
        lam (-ell₁ + a) (ell₂ + a) ↔
      IsNonSymmetricOneDimColeHopfSolution Q P lam (-ell₁) ell₂ := by
  have hd2Q : deriv (deriv (fun x ↦ Q (x - a))) = fun x ↦ deriv (deriv Q) (x - a) := by
    have hd1 : deriv (fun x ↦ Q (x - a)) = fun x ↦ deriv Q (x - a) :=
      funext (deriv_comp_sub_const Q a)
    rw [hd1]; exact funext (deriv_comp_sub_const (deriv Q) a)
  have hd2P : deriv (deriv (fun x ↦ P (x - a))) = fun x ↦ deriv (deriv P) (x - a) := by
    have hd1 : deriv (fun x ↦ P (x - a)) = fun x ↦ deriv P (x - a) :=
      funext (deriv_comp_sub_const P a)
    rw [hd1]; exact funext (deriv_comp_sub_const (deriv P) a)
  have hint :
      (∫ x in (-ell₁ + a)..(ell₂ + a), Q (x - a) * (P (x - a) + 1)) =
        ∫ x in (-ell₁)..ell₂, Q x * (P x + 1) := by
    simpa [add_sub_cancel_right] using
      (intervalIntegral.integral_comp_sub_right (fun x ↦ Q x * (P x + 1)) a
        (a := -ell₁ + a) (b := ell₂ + a))
  simp only [isNonSymmetricOneDimColeHopfSolution_def, hd2Q, hd2P, hint, add_sub_cancel_right]
  refine ⟨fun h ↦ ⟨by linarith [h.1], fun x hx ↦ ?_, fun x hx ↦ ?_, h.2.2.2⟩,
    fun h ↦ ⟨by linarith [h.1], fun x hx ↦ ?_, fun x hx ↦ ?_, h.2.2.2⟩⟩
  · simpa [add_sub_cancel_right] using
      h.2.1 (x + a) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simpa [add_sub_cancel_right] using
      h.2.2.1 (x + a) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · exact h.2.1 (x - a) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · exact h.2.2.1 (x - a) ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Because of translation invariance, solvability of the non-symmetric 1D swarm problem at a
given Lagrange multiplier $\lambda$ depends only on the total interval length $\ell_1 + \ell_2$
(Sec. `summary`). -/
theorem nonSymmetricOneDim_exists_iff_of_sum_eq
    {lam ell₁ ell₂ ell₁' ell₂' : ℝ} (hsum : ell₁ + ell₂ = ell₁' + ell₂') :
    (∃ Q P, IsNonSymmetricOneDimColeHopfSolution Q P lam (-ell₁) ell₂) ↔
      (∃ Q' P', IsNonSymmetricOneDimColeHopfSolution Q' P' lam (-ell₁') ell₂') := by
  constructor
  · rintro ⟨Q, P, h⟩
    refine ⟨fun x ↦ Q (x - (ell₂' - ell₂)), fun x ↦ P (x - (ell₂' - ell₂)), ?_⟩
    convert (isNonSymmetricOneDimColeHopfSolution_shift_iff Q P lam ell₁ ell₂ (ell₂' - ell₂)).mpr h
      using 2 <;> linarith
  · rintro ⟨Q', P', h⟩
    refine ⟨fun x ↦ Q' (x - (ell₂ - ell₂')), fun x ↦ P' (x - (ell₂ - ell₂')), ?_⟩
    convert (isNonSymmetricOneDimColeHopfSolution_shift_iff
      Q' P' lam ell₁' ell₂' (ell₂ - ell₂')).mpr h using 2 <;> linarith

/-- Non-convexity of any rate function $R(\ell)$ on $[\ell_0, \infty)$ that vanishes at $\ell_0$,
takes a strictly positive value at some $\ell_a > \ell_0$, and approaches the finite large-$\ell$
asymptote $1/3$ as $\ell \to \infty$ (Sec. `summary`, Fig. `\ref{1dfull}`). -/
theorem not_convexOn_rate_of_tendsto_one_third {R : ℝ → ℝ} {ℓ₀ ℓ_a : ℝ}
    (hR₀ : R ℓ₀ = 0) (hℓ_a : ℓ₀ < ℓ_a) (hRa : 0 < R ℓ_a)
    (htend : Tendsto R atTop (nhds (1 / 3 : ℝ))) :
    ¬ConvexOn ℝ (Set.Ici ℓ₀) R := by
  intro hconv
  have hev_ub : ∀ᶠ ell : ℝ in atTop, R ell < 4 / 3 :=
    htend.eventually (gt_mem_nhds (by norm_num : (1 / 3 : ℝ) < 4 / 3))
  have hev_gt : ∀ᶠ ell : ℝ in atTop,
      max ℓ_a ((4 / 3 : ℝ) * (ℓ_a - ℓ₀) / R ℓ_a + ℓ₀ + 1) < ell :=
    eventually_gt_atTop _
  obtain ⟨ell, hR_lt, hell_gt⟩ := (hev_ub.and hev_gt).exists
  have hell_a : ℓ_a < ell := (le_max_left _ _).trans_lt hell_gt
  have hell_B : (4 / 3 : ℝ) * (ℓ_a - ℓ₀) / R ℓ_a + ℓ₀ + 1 < ell :=
    (le_max_right _ _).trans_lt hell_gt
  have hden_pos : 0 < ell - ℓ₀ := by linarith
  have hnum_pos : 0 < ℓ_a - ℓ₀ := by linarith
  set t : ℝ := (ℓ_a - ℓ₀) / (ell - ℓ₀)
  have ht_nonneg : 0 ≤ t := div_nonneg hnum_pos.le hden_pos.le
  have ht_le_one : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
  have hcomb : (1 - t) * ℓ₀ + t * ell = ℓ_a := by
    dsimp only [t]; field_simp [hden_pos.ne']; ring
  have hconv_ineq := hconv.2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith : ℓ₀ ≤ ell))
    h1t_nonneg ht_nonneg (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconv_ineq
  rw [hcomb, hR₀, mul_zero, zero_add] at hconv_ineq
  have hmul : R ℓ_a * (ell - ℓ₀) ≤ (ℓ_a - ℓ₀) * R ell := by
    have h1 := mul_le_mul_of_nonneg_right hconv_ineq hden_pos.le
    have ht_mul : t * R ell * (ell - ℓ₀) = (ℓ_a - ℓ₀) * R ell := by
      dsimp only [t]; field_simp [hden_pos.ne']
    linarith
  have hbound : (ℓ_a - ℓ₀) * R ell ≤ (ℓ_a - ℓ₀) * (4 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left hR_lt.le hnum_pos.le
  have hdiv : (4 / 3 : ℝ) * (ℓ_a - ℓ₀) / R ℓ_a < ell - ℓ₀ := by linarith
  have hmul2 := (div_lt_iff₀ hRa).mp hdiv
  rw [mul_comm (ell - ℓ₀)] at hmul2
  linarith

end Papers.arxiv_2012_12096

end
