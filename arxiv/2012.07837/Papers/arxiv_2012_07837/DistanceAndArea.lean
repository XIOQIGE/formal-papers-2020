module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Improved Bohr inequalities for certain class of harmonic univalent
   functions", arXiv:2012.07837, https://arxiv.org/abs/2012.07837v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07837.HarmonicEstimates
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.Complex.BohrInequality.Basic
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Boundary Distance Bound and Harmonic Subdisk Area Estimate on $P_H^0(M)$

This module establishes the Euclidean boundary distance `distFromOriginToFrontier`
$d(0, \partial f(\mathbb{D}))$ for harmonic mappings in $P_H^0(M)$, proves the sharp boundary
distance lower bound $1 + 2M(1 - 2\ln 2) \le d(0, \partial f(\mathbb{D}))$ unconditionally for
all $M > 0$ (together with equality on `extremalFunction M` for all
$0 < M \le 1 / (2 \ln 2)$, and strict improvement above the univalence threshold
$M > 1 / (2 \ln 2)$), and proves the exact Parseval series formula and sharp upper bound for
the harmonic subdisk area functional $S_r(f) = \iint_{D_r} J_f(z) \, \mathrm{d}A(z)$.

## Main declarations

* `Papers.arxiv_2012_07837.radialLowerFn`,
  `Papers.arxiv_2012_07837.radialLowerFn_nonneg_of_le_exp_sub_one`,
  `Papers.arxiv_2012_07837.norm_extremalFunction_neg_ofReal`,
  `Papers.arxiv_2012_07837.norm_extremalFunction_neg_ofReal_of_le_univalent`: lower radial
  growth profile $\phi_M(r)$ and lower-bound sharpness on `extremalFunction M` along the negative
  real radius.
* `Papers.arxiv_2012_07837.distFromOriginToFrontier`: Euclidean distance
  $\inf_{w \in \partial f(\mathbb{D})} \|w - f(0)\|$ from `f 0` to `frontier (f '' ball 0 1)`.
* `IsInHarmonicClassP0.frontier_image_ball_nonempty`,
  `IsInHarmonicClassP0.one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier`,
  `IsInHarmonicClassP0.radialLowerFn_exp_sub_one_le_distFromOriginToFrontier`,
  `IsInHarmonicClassP0.one_add_two_mul_one_sub_two_log_two_lt_distFromOriginToFrontier`:
  boundary distance lower bound $1 + 2M(1 - 2\ln 2) \le d(0, \partial f(\mathbb{D}))$ for all
  $M > 0$, uniform subdisk covering bound $\phi_M(e^{1/(2M)} - 1) \le d(0, \partial f(\mathbb{D}))$,
  and strict inequality $1 + 2M(1 - 2\ln 2) < d(0, \partial f(\mathbb{D}))$ for every
  $f \in P_H^0(M)$ whenever $M > 1 / (2 \ln 2)$.
* `Papers.arxiv_2012_07837.distFromOriginToFrontier_extremalFunction`: equality
  $d(0, \partial f_M(\mathbb{D})) = 1 + 2M(1 - 2\ln 2)$ for all $0 < M \le 1 / (2 \ln 2)$.
* `Papers.arxiv_2012_07837.harmonicSubdiskArea`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.harmonicSubdiskArea_div_pi_eq_tsum`,
  `Papers.arxiv_2012_07837.realPolylogTwo`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.harmonicSubdiskArea_div_pi_le`: the subdisk area
  integral $S_r(f) = \int_{|z| < r} J_f(z) \, \mathrm{d}A(z)$, its exact Parseval formula
  $S_r(f)/\pi = r^2 + \sum_{n=2}^\infty n (|a_n|^2 - |b_n|^2) r^{2n}$, and its sharp upper
  bound $r^2 + 4 M^2 G_1(r)$ where $G_1(r) = r^2 (\mathrm{Li}_2(r^2) - 1) + (r^2 - 1)\ln(1 - r^2)
  = \sum_{n=2}^\infty r^{2n} / (n(n - 1)^2)$.

## Source correspondence

In `Ahamed-Allu-Halder-P2.tex` (`arXiv:2012.07837v1`):
* Lemma 1.5 and  (lines 320–327, lower-bound sharpness):
  `radialLowerFn`, `radialLowerFn_nonneg_of_le_exp_sub_one`, `norm_extremalFunction_neg_ofReal`,
  `norm_extremalFunction_neg_ofReal_of_le_univalent`.
* – (lines 554–561) and  (line 593):
  `distFromOriginToFrontier`, `one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier`,
  `IsInHarmonicClassP0.radialLowerFn_exp_sub_one_le_distFromOriginToFrontier`,
  `IsInHarmonicClassP0.one_add_two_mul_one_sub_two_log_two_lt_distFromOriginToFrontier`,
  `distFromOriginToFrontier_extremalFunction`.
* – and line 670 (`S_r / \pi`),  (lines 665–675):
  `harmonicSubdiskArea`, `IsInHarmonicClassP0.harmonicSubdiskArea_div_pi_eq_tsum`,
  `realPolylogTwo`, `IsInHarmonicClassP0.harmonicSubdiskArea_div_pi_le`.

## Formalization Notes

* For $M > 1 / (2 \ln 2)$, the identity $d(f_M(0), \partial f_M(\mathbb{D})) = 1 + 2M(1 - 2\ln 2)$
  claimed at  fails (indeed every $f \in P_H^0(M)$ satisfies
  $d(0, \partial f(\mathbb{D})) \ge \phi_M(e^{1/(2M)} - 1) > 1 + 2M(1 - 2\ln 2)$).
* In –line 670, the proof writes $n(|a_n|+|b_n|)(|a_n|-|b_n|) \le
  \frac{4M^2}{n^2(n-1)^2}$, missing the cancellation of a factor $n$; the sharp bound is
  $\frac{4M^2}{n(n-1)^2}$, whose sum is $r^2(\mathrm{Li}_2(r^2)-1)+(r^2-1)\ln(1-r^2)$.
  Moreover, in Theorem 3.4 (, line 495), $G(r)$ is miswritten
  with $+(1-r^2)\ln(1-r^2)$ instead of $+(r^2-1)\ln(1-r^2)$.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2012_07837

/-- The Euclidean distance `⨅ w : frontier (f '' Metric.ball (0 : ℂ) 1), ‖(w : ℂ) - f 0‖` from
`f 0` to the boundary $\partial f(\mathbb{D})$. -/
noncomputable def distFromOriginToFrontier (f : ℂ → ℂ) : ℝ :=
  ⨅ w : frontier (f '' ball (0 : ℂ) 1), ‖(w : ℂ) - f 0‖

theorem distFromOriginToFrontier_def (f : ℂ → ℂ) :
    distFromOriginToFrontier f = ⨅ w : frontier (f '' ball (0 : ℂ) 1), ‖(w : ℂ) - f 0‖ := rfl

private lemma distFromOriginToFrontier_le_norm_sub {f : ℂ → ℂ} {w : ℂ}
    (hw : w ∈ frontier (f '' ball (0 : ℂ) 1)) :
    distFromOriginToFrontier f ≤ ‖w - f 0‖ := by
  rw [distFromOriginToFrontier_def]
  exact ciInf_le ⟨0, fun _ ⟨_, hx⟩ ↦ hx ▸ norm_nonneg _⟩
    (⟨w, hw⟩ : frontier (f '' ball (0 : ℂ) 1))

private lemma le_distFromOriginToFrontier_of_nonempty {f : ℂ → ℂ} {c : ℝ}
    (hne : (frontier (f '' ball (0 : ℂ) 1)).Nonempty)
    (h : ∀ w ∈ frontier (f '' ball (0 : ℂ) 1), c ≤ ‖w - f 0‖) :
    c ≤ distFromOriginToFrontier f := by
  rw [distFromOriginToFrontier_def]
  have : Nonempty (frontier (f '' ball (0 : ℂ) 1)) := hne.to_subtype
  exact le_ciInf fun w ↦ h w.1 w.2

private lemma frontier_nonempty_of_isBounded_of_nonempty {S : Set ℂ} (hne : S.Nonempty)
    (hbd : Bornology.IsBounded S) : (frontier S).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hemp
  rcases hemp with rfl | rfl
  · exact hne.ne_empty rfl
  · obtain ⟨R, hR⟩ := hbd.subset_ball (0 : ℂ)
    have hmem : ((R + 1 : ℝ) : ℂ) ∈ (Set.univ : Set ℂ) := Set.mem_univ _
    have hlt := mem_ball_zero_iff.mp (hR hmem)
    rw [Complex.norm_real, Real.norm_eq_abs] at hlt
    linarith [le_abs_self (R + 1)]

/-- Every `f ∈ P_H^0(M)` maps `Metric.ball (0 : ℂ) 1` into `Metric.ball (0 : ℂ) (1 + 2 * M)`. -/
theorem IsInHarmonicClassP0.mapsTo_ball {M : ℝ} {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) :
    MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) (1 + 2 * M)) := by
  intro z hz
  rw [mem_ball_zero_iff]
  have hle := hf.norm_le hz
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
  have hlog : Real.log (1 - ‖z‖) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h1 : (1 - ‖z‖) * Real.log (1 - ‖z‖) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog
  have hM : 0 < M := hf.pos
  nlinarith

/-- For every `f ∈ P_H^0(M)`, the frontier `frontier (f '' Metric.ball (0 : ℂ) 1)` is nonempty. -/
theorem IsInHarmonicClassP0.frontier_image_ball_nonempty {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) :
    (frontier (f '' ball (0 : ℂ) 1)).Nonempty :=
  frontier_nonempty_of_isBounded_of_nonempty ⟨f 0, 0, mem_ball_self zero_lt_one, rfl⟩
    (isBounded_ball.subset hf.mapsTo_ball.image_subset)

/-- Radial lower growth profile $\phi_M(r) = r + 2 M (r - (1 + r)\ln(1 + r))$. -/
noncomputable def radialLowerFn (M r : ℝ) : ℝ :=
  r + 2 * M * (r - (1 + r) * Real.log (1 + r))

theorem radialLowerFn_def (M r : ℝ) :
    radialLowerFn M r = r + 2 * M * (r - (1 + r) * Real.log (1 + r)) := rfl

private lemma hasDerivAt_radialLowerFn (M : ℝ) {t : ℝ} (ht_pos : 0 < 1 + t) :
    HasDerivAt (radialLowerFn M) (1 - 2 * M * Real.log (1 + t)) t := by
  have h1s : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log ht_pos.ne').comp t h1s
  have hmul : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s))
      (1 * Real.log (1 + t) + (1 + t) * (1 + t)⁻¹) t := h1s.mul hlog
  have hmul' : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s))
      (Real.log (1 + t) + 1) t :=
    hmul.congr_deriv (by rw [one_mul, mul_inv_cancel₀ ht_pos.ne'])
  have hsub := ((hasDerivAt_id t).sub hmul').const_mul (2 * M)
  exact ((hasDerivAt_id t).add hsub).congr_deriv (by ring)

/-- Nonnegativity of the lower radial profile $\phi_M(r)$ on $[0, e^{1/(2M)} - 1]$. -/
theorem radialLowerFn_nonneg_of_le_exp_sub_one {M r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r)
    (hr_exp : r ≤ Real.exp (1 / (2 * M)) - 1) :
    0 ≤ radialLowerFn M r := by
  have hderiv : ∀ t ∈ Icc 0 r,
      HasDerivAt (radialLowerFn M) (1 - 2 * M * Real.log (1 + t)) t :=
    fun _ ht ↦ hasDerivAt_radialLowerFn M (by linarith [ht.1])
  have hcont : ContinuousOn (radialLowerFn M) (Icc 0 r) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (radialLowerFn M) (Icc 0 r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have ht_icc : t ∈ Icc 0 r := interior_subset ht
    have ht_pos : 0 < 1 + t := by linarith [ht_icc.1]
    have ht_exp : 1 + t ≤ Real.exp (1 / (2 * M)) := by linarith [ht_icc.2, hr_exp]
    have hlog_le : Real.log (1 + t) ≤ 1 / (2 * M) := by
      simpa [Real.log_exp] using Real.log_le_log ht_pos ht_exp
    have h2M : 0 < 2 * M := mul_pos two_pos hM
    have hmul_le : 2 * M * Real.log (1 + t) ≤ 1 := by rwa [← le_div_iff₀' h2M]
    linarith
  have h0 : radialLowerFn M 0 = 0 := by simp [radialLowerFn]
  rw [← h0]
  exact hmono ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩ hr0

/-- Sharpness of the lower growth bound along the negative real radius: for `0 < M` and
`0 ≤ r ≤ Real.exp (1 / (2 * M)) - 1`, `‖extremalFunction M (-(r : ℂ))‖ = radialLowerFn M r`. -/
theorem norm_extremalFunction_neg_ofReal {M r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r)
    (hr_exp : r ≤ Real.exp (1 / (2 * M)) - 1) :
    ‖extremalFunction M (-(r : ℂ))‖ = radialLowerFn M r := by
  rw [extremalFunction_neg_ofReal hr0, ← radialLowerFn_def, norm_neg,
    Complex.norm_of_nonneg (radialLowerFn_nonneg_of_le_exp_sub_one hM hr0 hr_exp)]

/-- Univalent-regime lower-bound sharpness along the negative real radius: when
`0 < M ≤ 1 / (2 * Real.log 2)`, `‖extremalFunction M (-(r : ℂ))‖ = radialLowerFn M r` for all
`0 ≤ r ≤ 1`. -/
theorem norm_extremalFunction_neg_ofReal_of_le_univalent {M r : ℝ} (hM : 0 < M)
    (hM_le : M ≤ 1 / (2 * Real.log 2)) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖extremalFunction M (-(r : ℂ))‖ = radialLowerFn M r := by
  refine norm_extremalFunction_neg_ofReal hM hr0 (hr1.trans ?_)
  have h2M : 0 < 2 * M := mul_pos two_pos hM
  have hlog2 : Real.log 2 ≤ 1 / (2 * M) := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hM_le
    rw [le_div_iff₀ h2M]
    linarith
  have hexp : (2 : ℝ) ≤ Real.exp (1 / (2 * M)) := by
    simpa [Real.exp_log two_pos] using Real.exp_le_exp.mpr hlog2
  linarith

private lemma radialLowerFn_ge_one {M r : ℝ} (hM : 0 < M)
    (hr_exp : Real.exp (1 / (2 * M)) - 1 ≤ r) (hr1 : r ≤ 1) :
    1 + 2 * M * (1 - 2 * Real.log 2) ≤ radialLowerFn M r := by
  rcases eq_or_lt_of_le hr1 with rfl | _
  · dsimp [radialLowerFn]; ring_nf; rfl
  · have hanti : ∀ t ∈ Icc r 1,
        HasDerivAt (radialLowerFn M) (1 - 2 * M * Real.log (1 + t)) t := by
      intro t ht
      have ht_ge : Real.exp (1 / (2 * M)) - 1 ≤ t := hr_exp.trans ht.1
      exact hasDerivAt_radialLowerFn M (by linarith [Real.exp_pos (1 / (2 * M))])
    have hderiv_nonpos : ∀ t ∈ Ico r 1, 1 - 2 * M * Real.log (1 + t) ≤ 0 := by
      intro t ht
      have ht_exp : Real.exp (1 / (2 * M)) ≤ 1 + t := by linarith [ht.1]
      have hlog_ge : 1 / (2 * M) ≤ Real.log (1 + t) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ht_exp
      have h2M : 0 < 2 * M := mul_pos two_pos hM
      have hmul : 1 ≤ 2 * M * Real.log (1 + t) := by rwa [← div_le_iff₀' h2M]
      linarith
    have hcont : ContinuousOn (radialLowerFn M) (Icc r 1) := fun t ht ↦
      (hanti t ht).continuousAt.continuousWithinAt
    have hmvt := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r 1) hcont
      (fun t ht ↦ (hanti t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact hderiv_nonpos t ⟨ht.1.le, ht.2⟩)
    have hle := hmvt ⟨le_rfl, hr1⟩ ⟨hr1, le_rfl⟩ hr1
    simpa [radialLowerFn, one_add_one_eq_two] using hle

/-- Above the threshold `1 / (2 * Real.log 2) < M`, the radial lower profile `radialLowerFn M`
strictly exceeds its value `1 + 2 * M * (1 - 2 * Real.log 2)` at `r = 1` when evaluated at the
critical radius `Real.exp (1 / (2 * M)) - 1`. -/
lemma radialLowerFn_one_lt_of_gt {M : ℝ} (hM : 1 / (2 * Real.log 2) < M) :
    1 + 2 * M * (1 - 2 * Real.log 2) < radialLowerFn M (Real.exp (1 / (2 * M)) - 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_pos : 0 < M := lt_trans (div_pos one_pos (by positivity)) hM
  let r₀ : ℝ := Real.exp (1 / (2 * M)) - 1
  have hr₀_pos : 0 < r₀ := by
    have : 1 < Real.exp (1 / (2 * M)) :=
      Real.one_lt_exp_iff.mpr (div_pos one_pos (mul_pos two_pos hM_pos))
    dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by
    have hlt : 1 / (2 * M) < Real.log 2 := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hM
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M)]
      linarith
    have hexp : Real.exp (1 / (2 * M)) < 2 := by
      simpa [Real.exp_log two_pos] using Real.exp_strictMono hlt
    dsimp [r₀]; linarith
  have hderiv : ∀ t ∈ Icc r₀ 1,
      HasDerivAt (radialLowerFn M) (1 - 2 * M * Real.log (1 + t)) t :=
    fun _ ht ↦ hasDerivAt_radialLowerFn M (by linarith [hr₀_pos, ht.1])
  have hcont : ContinuousOn (radialLowerFn M) (Icc r₀ 1) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hstrict : StrictAntiOn (radialLowerFn M) (Icc r₀ 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc r₀ 1) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_exp : Real.exp (1 / (2 * M)) < 1 + t := by dsimp [r₀] at ht; linarith [ht.1]
    have hlog_gt : 1 / (2 * M) < Real.log (1 + t) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) ht_exp
    have h2M : 0 < 2 * M := mul_pos two_pos hM_pos
    have hmul : 1 < 2 * M * Real.log (1 + t) := by rwa [← div_lt_iff₀' h2M]
    linarith
  have hlt : radialLowerFn M 1 < radialLowerFn M r₀ :=
    hstrict ⟨le_rfl, hr₀_lt.le⟩ ⟨hr₀_lt.le, le_rfl⟩ hr₀_lt
  have h1 : radialLowerFn M 1 = 1 + 2 * M * (1 - 2 * Real.log 2) := by
    dsimp [radialLowerFn]; ring_nf
  rw [← h1]
  exact hlt

/-- Boundary distance lower bound: for every `f ∈ P_H^0(M)` (`M > 0`),
`1 + 2 * M * (1 - 2 * Real.log 2) ≤ distFromOriginToFrontier f`. -/
theorem IsInHarmonicClassP0.one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier
    {M : ℝ} {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) :
    1 + 2 * M * (1 - 2 * Real.log 2) ≤ distFromOriginToFrontier f := by
  refine le_distFromOriginToFrontier_of_nonempty hf.frontier_image_ball_nonempty ?_
  intro w hw
  rw [hf.isNormalizedHarmonicZero.1.2.1, sub_zero]
  let r₀ : ℝ := min 1 (Real.exp (1 / (2 * M)) - 1)
  have hr₀_pos : 0 < r₀ := by
    refine lt_min one_pos ?_
    have hexp : 1 < Real.exp (1 / (2 * M)) :=
      Real.one_lt_exp_iff.mpr (div_pos one_pos (mul_pos two_pos hf.pos))
    linarith
  have hopen : IsOpen (f '' ball (0 : ℂ) r₀) := by
    have hinj : Set.InjOn f (ball (0 : ℂ) r₀) :=
      hf.injOn_ball_of_le_exp_sub_one (min_le_left _ _) (min_le_right _ _)
    have hcont : ContinuousOn f (ball (0 : ℂ) r₀) :=
      hf.isNormalizedHarmonicZero.1.1.continuousOn.mono (ball_subset_ball (min_le_left _ _))
    exact isOpen_ball.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hcont hinj rfl
  have hsub_int : f '' ball (0 : ℂ) r₀ ⊆ interior (f '' ball (0 : ℂ) 1) :=
    interior_maximal (image_mono (ball_subset_ball (min_le_left _ _))) hopen
  have hw_not_in_r0 : w ∉ f '' ball (0 : ℂ) r₀ := fun hmem ↦ hw.2 (hsub_int hmem)
  have hw_cl : w ∈ closure (f '' ball (0 : ℂ) 1) := frontier_subset_closure hw
  rw [mem_closure_iff_seq_limit] at hw_cl
  obtain ⟨y, hy_mem, hy_lim⟩ := hw_cl
  let z : ℕ → ℂ := fun n ↦ (hy_mem n).choose
  have hz_ball : ∀ n : ℕ, z n ∈ ball (0 : ℂ) 1 := fun n ↦ (hy_mem n).choose_spec.1
  have hz_eq : ∀ n : ℕ, f (z n) = y n := fun n ↦ (hy_mem n).choose_spec.2
  have hz_bdd : ∀ n : ℕ, z n ∈ closedBall (0 : ℂ) 1 := fun n ↦ ball_subset_closedBall (hz_ball n)
  obtain ⟨zlim, hzlim_cb, φ, hφ_strict, hzφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hz_bdd
  have hzlim_ge : r₀ ≤ ‖zlim‖ := by
    by_contra hlt
    push Not at hlt
    have hzlim_ball : zlim ∈ ball (0 : ℂ) r₀ := mem_ball_zero_iff.mpr hlt
    have hf_cont : ContinuousAt f zlim :=
      hf.isNormalizedHarmonicZero.1.1.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (ball_subset_ball (min_le_left _ _) hzlim_ball))
    have hfy_lim : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 (f zlim)) :=
      (hf_cont.tendsto.comp hzφ_lim).congr fun k ↦ hz_eq (φ k)
    have hweq : w = f zlim := tendsto_nhds_unique (hy_lim.comp hφ_strict.tendsto_atTop) hfy_lim
    exact hw_not_in_r0 ⟨zlim, hzlim_ball, hweq.symm⟩
  have hzlim_le : ‖zlim‖ ≤ 1 := mem_closedBall_zero_iff.mp hzlim_cb
  have hr₀_ge_exp : Real.exp (1 / (2 * M)) - 1 ≤ ‖zlim‖ ∨ ‖zlim‖ = 1 := by
    rcases le_total 1 (Real.exp (1 / (2 * M)) - 1) with h1 | h1
    · have : r₀ = 1 := min_eq_left h1; right; linarith
    · have : r₀ = Real.exp (1 / (2 * M)) - 1 := min_eq_right h1; left; linarith
  have hlim_low : Tendsto (fun k ↦ radialLowerFn M ‖z (φ k)‖) atTop
      (𝓝 (radialLowerFn M ‖zlim‖)) := by
    have hnorm_lim : Tendsto (fun k ↦ ‖z (φ k)‖) atTop (𝓝 ‖zlim‖) := hzφ_lim.norm
    have h1 : 0 < 1 + ‖zlim‖ := by linarith [norm_nonneg zlim]
    have hcont_at : ContinuousAt (radialLowerFn M) ‖zlim‖ := by
      have hc1 : ContinuousAt (fun s : ℝ ↦ 1 + s) ‖zlim‖ := continuousAt_const.add continuousAt_id
      have hc2 : ContinuousAt (fun s : ℝ ↦ Real.log (1 + s)) ‖zlim‖ :=
        (Real.continuousAt_log h1.ne').comp hc1
      exact continuousAt_id.add (continuousAt_const.mul (continuousAt_id.sub (hc1.mul hc2)))
    exact hcont_at.tendsto.comp hnorm_lim
  have h_le_norm : ∀ k : ℕ, radialLowerFn M ‖z (φ k)‖ ≤ ‖y (φ k)‖ := fun k ↦ by
    rw [← hz_eq (φ k)]
    exact hf.norm_ge (hz_ball (φ k))
  have hlim_y : Tendsto (fun k ↦ ‖y (φ k)‖) atTop (𝓝 ‖w‖) :=
    (hy_lim.comp hφ_strict.tendsto_atTop).norm
  have hw_ge_r : radialLowerFn M ‖zlim‖ ≤ ‖w‖ := le_of_tendsto_of_tendsto hlim_low hlim_y
    (Eventually.of_forall h_le_norm)
  rcases hr₀_ge_exp with hge | h1
  · exact (radialLowerFn_ge_one hf.pos hge hzlim_le).trans hw_ge_r
  · rw [h1] at hw_ge_r
    simpa [radialLowerFn, one_add_one_eq_two] using hw_ge_r

/-- Uniform boundary-distance lower bound above the univalence threshold: whenever
`1 / (2 * Real.log 2) < M`, every `f ∈ P_H^0(M)` covers the open disk of radius
`radialLowerFn M (Real.exp (1 / (2 * M)) - 1)`, so
`radialLowerFn M (Real.exp (1 / (2 * M)) - 1) ≤ distFromOriginToFrontier f`. -/
theorem IsInHarmonicClassP0.radialLowerFn_exp_sub_one_le_distFromOriginToFrontier
    {M : ℝ} {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) (hM : 1 / (2 * Real.log 2) < M) :
    radialLowerFn M (Real.exp (1 / (2 * M)) - 1) ≤ distFromOriginToFrontier f := by
  let r₀ : ℝ := Real.exp (1 / (2 * M)) - 1
  have hr₀_pos : 0 < r₀ := by
    have : 1 < Real.exp (1 / (2 * M)) :=
      Real.one_lt_exp_iff.mpr (div_pos one_pos (mul_pos two_pos hf.pos))
    dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h2M_pos : 0 < 2 * M := mul_pos two_pos hf.pos
    have hlt : 1 / (2 * M) < Real.log 2 := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hM
      rw [div_lt_iff₀ h2M_pos]
      linarith
    have hexp : Real.exp (1 / (2 * M)) < 2 := by
      simpa [Real.exp_log two_pos] using Real.exp_strictMono hlt
    dsimp [r₀]; linarith
  have hcont : ContinuousOn f (closedBall (0 : ℂ) r₀) :=
    hf.isNormalizedHarmonicZero.1.1.continuousOn.mono (closedBall_subset_ball hr₀_lt)
  have hinj : Set.InjOn f (ball (0 : ℂ) r₀) :=
    hf.injOn_ball_of_le_exp_sub_one hr₀_lt.le le_rfl
  have hsphere : ∀ z ∈ sphere (0 : ℂ) r₀, radialLowerFn M r₀ ≤ ‖f z - f 0‖ := by
    intro z hz
    rw [hf.isNormalizedHarmonicZero.1.2.1, sub_zero]
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hr₀_lt
    simpa [radialLowerFn, mem_sphere_zero_iff_norm.mp hz] using hf.norm_ge hz_ball
  have hball_sub : ball (0 : ℂ) (radialLowerFn M r₀) ⊆ f '' ball (0 : ℂ) 1 := by
    have h := Complex.ball_subset_image_ball_of_continuousOn_of_injOn hr₀_pos hcont hinj hsphere
    rw [hf.isNormalizedHarmonicZero.1.2.1] at h
    exact h.trans (image_mono (ball_subset_ball hr₀_lt.le))
  refine le_distFromOriginToFrontier_of_nonempty hf.frontier_image_ball_nonempty ?_
  intro w hw
  rw [hf.isNormalizedHarmonicZero.1.2.1, sub_zero]
  by_contra hlt
  push Not at hlt
  have hw_int : w ∈ interior (f '' ball (0 : ℂ) 1) :=
    interior_maximal hball_sub isOpen_ball (mem_ball_zero_iff.mpr hlt)
  exact hw.2 hw_int

/-- Strict boundary-distance improvement above the univalence threshold: whenever
`1 / (2 * Real.log 2) < M`, every `f ∈ P_H^0(M)` satisfies the strict inequality
`1 + 2 * M * (1 - 2 * Real.log 2) < distFromOriginToFrontier f`. -/
theorem IsInHarmonicClassP0.one_add_two_mul_one_sub_two_log_two_lt_distFromOriginToFrontier
    {M : ℝ} {f : ℂ → ℂ} (hf : IsInHarmonicClassP0 M f) (hM : 1 / (2 * Real.log 2) < M) :
    1 + 2 * M * (1 - 2 * Real.log 2) < distFromOriginToFrontier f :=
  (radialLowerFn_one_lt_of_gt hM).trans_le
    (hf.radialLowerFn_exp_sub_one_le_distFromOriginToFrontier hM)

/-- Boundary distance equality on `extremalFunction M`: for `0 < M ≤ 1 / (2 * Real.log 2)`,
`distFromOriginToFrontier (extremalFunction M) = 1 + 2 * M * (1 - 2 * Real.log 2)`. -/
theorem distFromOriginToFrontier_extremalFunction {M : ℝ} (hM : 0 < M)
    (hM_le : M ≤ 1 / (2 * Real.log 2)) :
    distFromOriginToFrontier (extremalFunction M) = 1 + 2 * M * (1 - 2 * Real.log 2) := by
  apply le_antisymm
  · have hmem_fr : extremalFunction M (-1) ∈ frontier (extremalFunction M '' ball (0 : ℂ) 1) := by
      have h1neg : 1 - (-1 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
      have hcl : extremalFunction M (-1) ∈ closure (extremalFunction M '' ball (0 : ℂ) 1) := by
        have hcont_at : ContinuousAt (extremalFunction M) (-1) :=
          (hasDerivAt_extremalFunction h1neg).continuousAt
        have hmem_cl : (-1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
          rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff, norm_neg, norm_one]
        exact hcont_at.continuousWithinAt.mem_closure_image hmem_cl
      have hnot_mem : extremalFunction M (-1) ∉ extremalFunction M '' ball (0 : ℂ) 1 := by
        rintro ⟨z, hz, heq⟩
        have hseg : ∀ t ∈ Ico (0 : ℝ) 1, z + (t : ℂ) * (-1 - z) ∈ ball (0 : ℂ) 1 := by
          intro t ht
          have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          rw [mem_ball_zero_iff]
          have hrew : z + (t : ℂ) * (-1 - z) = ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * (-1) := by
            push_cast; ring
          rw [hrew]
          calc
            ‖((1 - t : ℝ) : ℂ) * z + (t : ℂ) * (-1)‖
              ≤ ‖((1 - t : ℝ) : ℂ) * z‖ + ‖(t : ℂ) * (-1)‖ := norm_add_le _ _
            _ = (1 - t) * ‖z‖ + t := by
                rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht.2.le),
                  norm_mul, Complex.norm_of_nonneg ht.1, norm_neg, norm_one, mul_one]
            _ < (1 - t) * 1 + t := by
                have hpos : 0 < 1 - t := sub_pos.mpr ht.2
                nlinarith
            _ = 1 := by ring
        let δ : ℂ := -1 - z
        have hδ : δ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
          have : ‖(-1 : ℂ)‖ < 1 := h ▸ mem_ball_zero_iff.mp hz
          norm_num at this
        have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
        let v : ℂ := δ / (‖δ‖ : ℂ)
        have hv : ‖v‖ = 1 := by
          dsimp [v]; rw [norm_div, Complex.norm_of_nonneg hδ_pos.le, div_self hδ_pos.ne']
        let φ : ℝ → ℂ := fun t ↦ conj v * extremalFunction M (z + (t : ℂ) * δ)
        have hderiv : ∀ t ∈ Ico (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ (φ s).re)
              (‖δ‖ * (deriv (extremalFunction M) (z + (t : ℂ) * δ)).re) t := by
          intro t ht
          have hwt : z + (t : ℂ) * δ ∈ ball (0 : ℂ) 1 := hseg t ht
          have hline : HasDerivAt (fun s : ℝ ↦ z + (s : ℂ) * δ) δ t := by
            simpa using ((hasDerivAt_id t).ofReal_comp.mul_const δ).const_add z
          have hdf : HasDerivAt (fun s : ℝ ↦ extremalFunction M (z + (s : ℂ) * δ))
              (deriv (extremalFunction M) (z + (t : ℂ) * δ) * δ) t := by
            have h1 := (hasDerivAt_extremalFunction
              (M := M) (one_sub_mem_slitPlane_of_mem_ball hwt)).scomp t hline
            rw [smul_eq_mul, mul_comm,
              ← deriv_extremalFunction (one_sub_mem_slitPlane_of_mem_ball hwt)] at h1
            exact h1
          have hφ : HasDerivAt φ
              (conj v * (deriv (extremalFunction M) (z + (t : ℂ) * δ) * δ)) t :=
            hdf.const_mul (conj v)
          have hδv : δ = (‖δ‖ : ℂ) * v := by
            have hne' : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
            dsimp [v]; field_simp [hne']
          have hcvv : conj v * v = 1 := by rw [Complex.conj_mul', hv]; norm_num
          have hderiv_eq : (conj v * (deriv (extremalFunction M) (z + (t : ℂ) * δ) * δ)).re =
              ‖δ‖ * (deriv (extremalFunction M) (z + (t : ℂ) * δ)).re := by
            have halg : conj v * (deriv (extremalFunction M) (z + (t : ℂ) * δ) * δ) =
                (‖δ‖ : ℂ) * (deriv (extremalFunction M) (z + (t : ℂ) * δ) * (conj v * v)) := by
              conv_lhs =>
                arg 2; arg 2; rw [hδv]
              ring
            rw [halg, hcvv, mul_one, Complex.re_ofReal_mul]
          exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hφ).congr_deriv hderiv_eq
        have hcont : ContinuousOn (fun s : ℝ ↦ (φ s).re) (Icc 0 1) := by
          intro t ht
          have hslit : 1 - (z + (t : ℂ) * δ) ∈ Complex.slitPlane := by
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · simp only [δ, Complex.ofReal_one, one_mul, add_sub_cancel]; exact h1neg
            · exact one_sub_mem_slitPlane_of_mem_ball (hseg t ⟨ht.1, hlt⟩)
          have hc : ContinuousAt (fun s : ℝ ↦ extremalFunction M (z + (s : ℂ) * δ)) t :=
            ContinuousAt.comp (g := extremalFunction M) (f := fun s : ℝ ↦ z + (s : ℂ) * δ)
              (hasDerivAt_extremalFunction (M := M) hslit).continuousAt (by fun_prop)
          exact (Complex.continuous_re.continuousAt.comp
            (continuousAt_const.mul hc)).continuousWithinAt
        have hpos_d : ∀ t ∈ Ioo (0 : ℝ) 1,
            0 < ‖δ‖ * (deriv (extremalFunction M) (z + (t : ℂ) * δ)).re := by
          intro t ht
          have hwt : z + (t : ℂ) * δ ∈ ball (0 : ℂ) 1 := hseg t ⟨ht.1.le, ht.2⟩
          rw [deriv_extremalFunction (one_sub_mem_slitPlane_of_mem_ball hwt),
            Complex.sub_re, Complex.one_re,
            show (2 * (M : ℂ) * Complex.log (1 - (z + (t : ℂ) * δ))) =
              ((2 * M : ℝ) : ℂ) * Complex.log (1 - (z + (t : ℂ) * δ)) by push_cast; rfl,
            Complex.re_ofReal_mul, Complex.log_re]
          have hnorm_lt : ‖1 - (z + (t : ℂ) * δ)‖ < 2 := by
            have := mem_ball_zero_iff.mp hwt
            calc
              ‖1 - (z + (t : ℂ) * δ)‖ ≤ ‖(1 : ℂ)‖ + ‖z + (t : ℂ) * δ‖ := norm_sub_le _ _
              _ < 1 + 1 := by rw [norm_one]; linarith
              _ = 2 := by norm_num
          have hnorm_pos : 0 < ‖1 - (z + (t : ℂ) * δ)‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
              have : ‖(1 : ℂ)‖ < 1 := h ▸ mem_ball_zero_iff.mp hwt
              norm_num at this)
          have hlog_lt : Real.log ‖1 - (z + (t : ℂ) * δ)‖ < Real.log 2 :=
            Real.log_lt_log hnorm_pos hnorm_lt
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hM_mul : 2 * M * Real.log 2 ≤ 1 := by
            have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hM_le
            linarith
          have hstrict : 0 < 1 - 2 * M * Real.log ‖1 - (z + (t : ℂ) * δ)‖ := by nlinarith
          exact mul_pos hδ_pos hstrict
        have hstrict_mono : StrictMonoOn (fun s : ℝ ↦ (φ s).re) (Icc 0 1) :=
          strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hcont
            (fun t ht ↦ by
              rw [interior_Icc] at ht
              exact (hderiv t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
            (fun t ht ↦ by rw [interior_Icc] at ht; exact hpos_d t ht)
        have hlt := hstrict_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
        have h01 : (φ 0).re = (φ 1).re := by
          dsimp [φ, δ]
          simp [heq]
        linarith
      exact ⟨hcl, fun hint ↦ hnot_mem (interior_subset hint)⟩
    have hle := distFromOriginToFrontier_le_norm_sub hmem_fr
    have hf0 : extremalFunction M 0 = 0 := extremalFunction_zero M
    have hfneg1 : extremalFunction M (-1) = -((1 + 2 * M * (1 - 2 * Real.log 2) : ℝ) : ℂ) := by
      rw [extremalFunction_of_ne_one M (by norm_num)]
      have h12 : (1 - (-1 : ℂ)) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h12, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; ring
    have hnonneg : 0 ≤ 1 + 2 * M * (1 - 2 * Real.log 2) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1 : 2 * M * Real.log 2 ≤ 1 := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hM_le
        linarith
      have h2 : 0 ≤ 2 * M * (1 : ℝ) := by positivity
      have h3 : 1 + 2 * M * (1 - 2 * Real.log 2) =
          (1 - 2 * M * Real.log 2) + 2 * M * (1 - Real.log 2) := by ring
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith
    rw [hf0, sub_zero, hfneg1, norm_neg, Complex.norm_of_nonneg hnonneg] at hle
    exact hle
  · exact (isInHarmonicClassP0_extremalFunction hM
      ).one_add_two_mul_one_sub_two_log_two_le_distFromOriginToFrontier

/-- The harmonic subdisk area functional $S_r(f) = \int_{|z| < r} J_f(z) \, \mathrm{d}A(z)$
defined as the planar Lebesgue integral of the complex Jacobian. -/
noncomputable def harmonicSubdiskArea (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ z in ball (0 : ℂ) r, Complex.complexJacobian f z

theorem harmonicSubdiskArea_def (f : ℂ → ℂ) (r : ℝ) :
    harmonicSubdiskArea f r = ∫ z in ball (0 : ℂ) r, Complex.complexJacobian f z := rfl

private lemma harmonicSubdiskArea_eq_discSubdiskArea_sub (f : ℂ → ℂ)
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) {r : ℝ} (hr1 : r < 1) :
    harmonicSubdiskArea f r =
      Complex.discSubdiskArea (analyticPart f) r -
        Complex.discSubdiskArea (coanalyticPart f) r := by
  rw [harmonicSubdiskArea_def, Complex.discSubdiskArea_def, Complex.discSubdiskArea_def]
  have heq : EqOn (Complex.complexJacobian f)
      (fun z ↦ ‖deriv (analyticPart f) z‖ ^ 2 - ‖deriv (coanalyticPart f) z‖ ^ 2)
      (ball (0 : ℂ) r) :=
    fun z hz ↦ complexJacobian_eq_analyticPart_coanalyticPart hf (ball_subset_ball hr1.le hz)
  rw [setIntegral_congr_fun isOpen_ball.measurableSet heq]
  have hi1 : IntegrableOn (fun z ↦ ‖deriv (analyticPart f) z‖ ^ 2) (ball (0 : ℂ) r) :=
    Complex.integrableOn_norm_deriv_sq_ball (analyticOnNhd_analyticPart f).differentiableOn hr1
  have hi2 : IntegrableOn (fun z ↦ ‖deriv (coanalyticPart f) z‖ ^ 2) (ball (0 : ℂ) r) :=
    Complex.integrableOn_norm_deriv_sq_ball (analyticOnNhd_coanalyticPart f).differentiableOn hr1
  exact integral_sub hi1 hi2

/-- Exact Parseval series formula for `harmonicSubdiskArea`: for `IsInHarmonicClassP0 M f` and
`0 ≤ r < 1`,
`harmonicSubdiskArea f r / Real.pi =`
`r ^ 2 + ∑' n, (n + 2) * (‖a_{n+2}‖ ^ 2 - ‖b_{n+2}‖ ^ 2) * r ^ (2 * (n + 2))`. -/
theorem IsInHarmonicClassP0.harmonicSubdiskArea_div_pi_eq_tsum {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicSubdiskArea f r / Real.pi =
      r ^ 2 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) *
        (‖analyticCoeff f (n + 2)‖ ^ 2 - ‖coanalyticCoeff f (n + 2)‖ ^ 2) *
        r ^ (2 * (n + 2)) := by
  have hharm := hf.isNormalizedHarmonicZero.1.1
  rw [harmonicSubdiskArea_eq_discSubdiskArea_sub f hharm hr1, sub_div,
    Complex.discSubdiskArea_div_pi_eq_tsum_succ (analyticOnNhd_analyticPart f).differentiableOn
      hr0 hr1,
    Complex.discSubdiskArea_div_pi_eq_tsum_succ (analyticOnNhd_coanalyticPart f).differentiableOn
      hr0 hr1]
  have hsa : Summable fun k : ℕ ↦
      (k + 1 : ℝ) * ‖Complex.taylorCoeffAtZero (analyticPart f) (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) :=
    Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow
      (analyticOnNhd_analyticPart f).differentiableOn (by rwa [abs_of_nonneg hr0])
  have hsb : Summable fun k : ℕ ↦
      (k + 1 : ℝ) * ‖Complex.taylorCoeffAtZero (coanalyticPart f) (k + 1)‖ ^ 2 *
        r ^ (2 * (k + 1)) :=
    Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow
      (analyticOnNhd_coanalyticPart f).differentiableOn (by rwa [abs_of_nonneg hr0])
  rw [hsa.tsum_eq_zero_add, hsb.tsum_eq_zero_add]
  have ha1 : Complex.taylorCoeffAtZero (analyticPart f) 1 = 1 :=
    hf.isNormalizedHarmonicZero.analyticCoeff_one
  have hb1 : Complex.taylorCoeffAtZero (coanalyticPart f) 1 = 0 :=
    hf.isNormalizedHarmonicZero.coanalyticCoeff_one
  have hterm_a : ((0 : ℝ) + 1) * ‖Complex.taylorCoeffAtZero (analyticPart f) (0 + 1)‖ ^ 2 *
      r ^ (2 * (0 + 1)) = r ^ 2 := by
    rw [zero_add, ha1]; norm_num
  have hterm_b : ((0 : ℝ) + 1) * ‖Complex.taylorCoeffAtZero (coanalyticPart f) (0 + 1)‖ ^ 2 *
      r ^ (2 * (0 + 1)) = 0 := by
    rw [zero_add, hb1]; norm_num
  have hshift_a : (∑' b : ℕ, (↑(b + 1) + 1 : ℝ) *
      ‖Complex.taylorCoeffAtZero (analyticPart f) (b + 1 + 1)‖ ^ 2 * r ^ (2 * (b + 1 + 1))) =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖analyticCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) := by
    refine tsum_congr fun n ↦ ?_
    rw [analyticCoeff_def, show (n + 1 + 1 : ℕ) = n + 2 by omega,
      show (↑(n + 1) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
  have hshift_b : (∑' b : ℕ, (↑(b + 1) + 1 : ℝ) *
      ‖Complex.taylorCoeffAtZero (coanalyticPart f) (b + 1 + 1)‖ ^ 2 * r ^ (2 * (b + 1 + 1))) =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖coanalyticCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) := by
    refine tsum_congr fun n ↦ ?_
    rw [coanalyticCoeff_def, show (n + 1 + 1 : ℕ) = n + 2 by omega,
      show (↑(n + 1) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
  simp only [Nat.cast_zero]
  rw [hterm_a, hterm_b, zero_add, hshift_a, hshift_b, add_sub_assoc]
  congr 1
  have hsa' : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ‖analyticCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) := by
    refine ((summable_nat_add_iff 1).mpr hsa).congr fun n ↦ ?_
    rw [analyticCoeff_def, show (n + 1 + 1 : ℕ) = n + 2 by omega,
      show (↑(n + 1) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
  have hsb' : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ‖coanalyticCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) := by
    refine ((summable_nat_add_iff 1).mpr hsb).congr fun n ↦ ?_
    rw [coanalyticCoeff_def, show (n + 1 + 1 : ℕ) = n + 2 by omega,
      show (↑(n + 1) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
  rw [← hsa'.tsum_sub hsb']
  exact tsum_congr fun n ↦ by ring

/-- Real dilogarithm $\mathrm{Li}_2(x) = \mathrm{Re}\,\mathrm{Li}_2(x)$ for $x \in \mathbb{R}$. -/
noncomputable def realPolylogTwo (x : ℝ) : ℝ :=
  (TauCeti.Polylog.polylog 2 (x : ℂ)).re

theorem realPolylogTwo_def (x : ℝ) :
    realPolylogTwo x = (TauCeti.Polylog.polylog 2 (x : ℂ)).re := rfl

/-- Power series representation of the real dilogarithm:
`HasSum (fun n : ℕ ↦ x ^ (n + 1) / (n + 1) ^ 2) (realPolylogTwo x)` for all `|x| ≤ 1`. -/
theorem hasSum_realPolylogTwo {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) (realPolylogTwo x) := by
  have hx_c : ‖(x : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.reCLM.hasSum (TauCeti.Polylog.hasSum_polylog_two hx_c)
  refine h.congr_fun fun n ↦ ?_
  dsimp [Function.comp_def]
  rw [← Complex.ofReal_pow, show ((n + 1 : ℂ) ^ 2) = (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Exact closed-form series identity for the harmonic area remainder function:
`∑' n : ℕ, x ^ (n + 2) / ((n + 2) * (n + 1)^2) =`
`x * (realPolylogTwo x - 1) + (x - 1) * Real.log (1 - x)` for all `|x| < 1`. -/
theorem hasSum_pow_div_nat_mul_pred_sq {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2))
      (x * (realPolylogTwo x - 1) + (x - 1) * Real.log (1 - x)) := by
  have hs1 : HasSum (fun n : ℕ ↦ x ^ (n + 2) / ((n + 1 : ℕ) : ℝ) ^ 2) (x * realPolylogTwo x) := by
    have h := (hasSum_realPolylogTwo hx.le).mul_left x
    refine h.congr_fun fun n ↦ ?_
    push_cast; rw [pow_succ', mul_div_assoc']
  have hs2 : HasSum (fun n : ℕ ↦ x ^ (n + 2) / ((n + 1 : ℕ) : ℝ)) (-x * Real.log (1 - x)) := by
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one hx).mul_left x
    rw [show x * -Real.log (1 - x) = -x * Real.log (1 - x) by ring] at h
    refine h.congr_fun fun n ↦ ?_
    push_cast; rw [pow_succ', mul_div_assoc']
  have hs3 : HasSum (fun n : ℕ ↦ x ^ (n + 2) / ((n + 2 : ℕ) : ℝ)) (-Real.log (1 - x) - x) := by
    have h : HasSum (fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (1 - x)) :=
      (Real.hasSum_pow_div_log_of_abs_lt_one hx).congr_fun fun k ↦ by push_cast; rfl
    have hshift : HasSum (fun n : ℕ ↦ x ^ (n + 1 + 1) / ((n + 1 + 1 : ℕ) : ℝ))
        (-Real.log (1 - x) - ∑ i ∈ Finset.range 1, x ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) :=
      (hasSum_nat_add_iff' 1).mpr h
    rw [Finset.sum_range_one] at hshift
    norm_num at hshift
    exact hshift.congr_fun fun n ↦ by rw [show n + 1 + 1 = n + 2 by omega]; push_cast; ring
  have hcomb := (hs1.sub hs2).add hs3
  rw [show x * realPolylogTwo x - -x * Real.log (1 - x) + (-Real.log (1 - x) - x) =
    x * (realPolylogTwo x - 1) + (x - 1) * Real.log (1 - x) by ring] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hn1, hn2]
  push_cast; ring

/-- Harmonic subdisk area upper bound: for `IsInHarmonicClassP0 M f` and `0 ≤ r < 1`,
`harmonicSubdiskArea f r / Real.pi ≤`
`r ^ 2 + 4 * M ^ 2 * (r ^ 2 * (realPolylogTwo (r ^ 2) - 1) + (r ^ 2 - 1) * Real.log (1 - r ^ 2))`.
-/
theorem IsInHarmonicClassP0.harmonicSubdiskArea_div_pi_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicSubdiskArea f r / Real.pi ≤
      r ^ 2 + 4 * M ^ 2 * (r ^ 2 * (realPolylogTwo (r ^ 2) - 1) +
        (r ^ 2 - 1) * Real.log (1 - r ^ 2)) := by
  rw [hf.harmonicSubdiskArea_div_pi_eq_tsum hr0 hr1]
  have hr2_abs : |r ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg r)]
    exact pow_lt_one₀ hr0 hr1 two_ne_zero
  have hsum_rhs := (hasSum_pow_div_nat_mul_pred_sq hr2_abs).mul_left (4 * M ^ 2)
  rw [← hsum_rhs.tsum_eq]
  have hsa : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ‖analyticCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) := by
    have h := (summable_nat_add_iff 1).mpr
      (Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow
        (analyticOnNhd_analyticPart f).differentiableOn (by rwa [abs_of_nonneg hr0]))
    exact h.congr fun n ↦ by
      rw [analyticCoeff_def, show (n + 1 + 1 : ℕ) = n + 2 by omega,
        show (↑(n + 1) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
  have hsb : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ‖coanalyticCoeff f (n + 2)‖ ^ 2 * r ^ (2 * (n + 2)) := by
    have h := (summable_nat_add_iff 1).mpr
      (Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow
        (analyticOnNhd_coanalyticPart f).differentiableOn (by rwa [abs_of_nonneg hr0]))
    exact h.congr fun n ↦ by
      rw [coanalyticCoeff_def, show (n + 1 + 1 : ℕ) = n + 2 by omega,
        show (↑(n + 1) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
  have hs_lhs : Summable fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * (‖analyticCoeff f (n + 2)‖ ^ 2 - ‖coanalyticCoeff f (n + 2)‖ ^ 2) *
        r ^ (2 * (n + 2)) :=
    (hsa.sub hsb).congr fun n ↦ by ring
  refine add_le_add le_rfl (hs_lhs.tsum_le_tsum (fun n ↦ ?_) hsum_rhs.summable)
  have hadd := hf.norm_analyticCoeff_add_norm_coanalyticCoeff_le (n := n + 2) (by omega)
  have hsub := hf.abs_norm_sub_norm_le (n := n + 2) (by omega)
  have hsq_diff : ‖analyticCoeff f (n + 2)‖ ^ 2 - ‖coanalyticCoeff f (n + 2)‖ ^ 2 ≤
      4 * M ^ 2 / (((n + 2 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : ‖analyticCoeff f (n + 2)‖ - ‖coanalyticCoeff f (n + 2)‖ ≤
        |‖analyticCoeff f (n + 2)‖ - ‖coanalyticCoeff f (n + 2)‖| := le_abs_self _
    have hprod' : (‖analyticCoeff f (n + 2)‖ + ‖coanalyticCoeff f (n + 2)‖) *
        (‖analyticCoeff f (n + 2)‖ - ‖coanalyticCoeff f (n + 2)‖) ≤
        (2 * M / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))) *
          (2 * M / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))) := by
      have hpos_sum : 0 ≤ ‖analyticCoeff f (n + 2)‖ + ‖coanalyticCoeff f (n + 2)‖ := by positivity
      have hle_diff : ‖analyticCoeff f (n + 2)‖ - ‖coanalyticCoeff f (n + 2)‖ ≤
          2 * M / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) := h1.trans hsub
      have hnonneg_rhs : 0 ≤ 2 * M / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) := by
        have : 0 ≤ ((n + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
        exact div_nonneg (mul_nonneg two_pos.le hf.pos.le) (mul_nonneg (Nat.cast_nonneg _) this)
      calc
        (‖analyticCoeff f (n + 2)‖ + ‖coanalyticCoeff f (n + 2)‖) *
            (‖analyticCoeff f (n + 2)‖ - ‖coanalyticCoeff f (n + 2)‖)
          ≤ (‖analyticCoeff f (n + 2)‖ + ‖coanalyticCoeff f (n + 2)‖) *
              (2 * M / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hle_diff hpos_sum
        _ ≤ (2 * M / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))) *
              (2 * M / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right hadd hnonneg_rhs
    refine (sq_sub_sq _ _).le.trans (hprod'.trans_eq ?_)
    have hcast : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    ring
  have hterm : ((n + 2 : ℕ) : ℝ) *
      (‖analyticCoeff f (n + 2)‖ ^ 2 - ‖coanalyticCoeff f (n + 2)‖ ^ 2) ≤
      4 * M ^ 2 / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    refine (mul_le_mul_of_nonneg_left hsq_diff hn2_pos.le).trans_eq ?_
    field_simp [hn2_pos.ne']
  have hrpow : (r ^ 2) ^ (n + 2) = r ^ (2 * (n + 2)) := by rw [← pow_mul]
  rw [hrpow]
  calc
    ((n + 2 : ℕ) : ℝ) * (‖analyticCoeff f (n + 2)‖ ^ 2 - ‖coanalyticCoeff f (n + 2)‖ ^ 2) *
        r ^ (2 * (n + 2))
      ≤ (4 * M ^ 2 / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) * r ^ (2 * (n + 2)) :=
        mul_le_mul_of_nonneg_right hterm (pow_nonneg hr0 _)
    _ = 4 * M ^ 2 * (r ^ (2 * (n + 2)) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
        ring

end Papers.arxiv_2012_07837
