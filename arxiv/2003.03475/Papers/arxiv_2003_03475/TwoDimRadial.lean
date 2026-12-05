module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Beta Critical for the
   Schrodinger Operator with Delta Potential", arXiv:2003.03475 (v1),
   https://arxiv.org/abs/2003.03475. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_03475.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# 2D Radial Bessel Eigenprofiles and Strong Exterior PDE

Construction and local PDE verification for the radial modified Bessel eigenprofile in Section 3
of `arXiv:2003.03475v1` for `-Δ u - β δ_{1 + a} u = λ u` on `EuclideanSpace ℝ (Fin 2)` with
Dirichlet boundary `u = 0` on `‖x‖ = 1` and delta potential supported on `‖x‖ = 1 + a` (`a > 0`):

1. Construction and strict positivity of `circleRadialDet a k` and `trueCircleCoupling a k`.
2. Radial profiles `radialCircleInner`, `radialCircleOuter`, `radialCircleProfile`, and the lifted
   2D function `twoDimCircleEigen`.
3. Exact radial derivatives, radial derivative jump `trueCircleCoupling a k` across `r = 1 + a`,
   `C²` regularity on `twoDimInnerAnnulus a` and `twoDimOuterRegion a`, and strong interior PDEs
   `-(Δ u) = -(k ^ 2) * u`.

## Main declarations

* `Papers.arxiv_2003_03475.circleRadialDet`,
  `Papers.arxiv_2003_03475.circleRadialDet_pos`,
  `Papers.arxiv_2003_03475.trueCircleCoupling_pos`:
  radial Bessel determinant and positivity of the exact radial coupling.
* `Papers.arxiv_2003_03475.radialCircleInner`,
  `Papers.arxiv_2003_03475.radialCircleOuter`,
  `Papers.arxiv_2003_03475.radialCircleProfile`,
  `Papers.arxiv_2003_03475.twoDimCircleEigen`:
  inner/outer radial Bessel profiles and 2D eigenfunction.
* `Papers.arxiv_2003_03475.hasDerivAt_radialCircleInner`,
  `Papers.arxiv_2003_03475.hasDerivAt_radialCircleOuter`,
  `Papers.arxiv_2003_03475.deriv_radialCircleProfile_inner_sub_outer`:
  radial derivatives and derivative jump across `r = 1 + a`.
* `Papers.arxiv_2003_03475.contDiffOn_twoDimCircleEigen_inner`,
  `Papers.arxiv_2003_03475.contDiffOn_twoDimCircleEigen_outer`,
  `Papers.arxiv_2003_03475.laplacian_twoDimCircleEigen_inner`,
  `Papers.arxiv_2003_03475.laplacian_twoDimCircleEigen_outer`:
  `C²` regularity and strong PDE `-(Δ u) = -(k ^ 2) * u` away from `‖x‖ = 1 + a`.

## Source correspondence

Corresponds to `beta_critical.tex` (`arXiv:2003.03475v1`),
Section 3. See
`README.md#formalization-notes` for the replacement of the paper's `J₀, Y₀` ansatz with the
modified Bessel profiles `I₀, K₀`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Gradient InnerProductSpace Laplacian Topology ContDiff

namespace Papers.arxiv_2003_03475

/-! ### Section 1: Radial Bessel Profiles and Positivity -/

/-- Wronskian-type denominator `K₀(k) I₀(k(1 + a)) - I₀(k) K₀(k(1 + a))` normalizing the
inner radial Dirichlet Bessel mode on `[1, 1 + a]`. -/
def circleRadialDet (a k : ℝ) : ℝ :=
  Real.besselK 0 k * Real.besselI 0 (k * (1 + a)) -
    Real.besselI 0 k * Real.besselK 0 (k * (1 + a))

/-- Unfolds `circleRadialDet`. -/
theorem circleRadialDet_def (a k : ℝ) :
    circleRadialDet a k =
      Real.besselK 0 k * Real.besselI 0 (k * (1 + a)) -
        Real.besselI 0 k * Real.besselK 0 (k * (1 + a)) := by
  rfl

private lemma hasDerivAt_besselI_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselI 0) (Real.besselI 1 x) x := by
  simpa using Real.hasDerivAt_besselI 0 hx.ne'

private lemma hasDerivAt_besselK_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.besselK 0) (-Real.besselK 1 x) x := by
  have h := Real.hasDerivAt_besselK 0 hx
  rw [show (0 : ℝ) - 1 = -1 by ring, Real.besselK_neg_left 1 x, zero_add] at h
  refine h.congr_deriv ?_
  ring

private lemma strictMonoOn_besselI_zero : StrictMonoOn (Real.besselI 0) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (by simpa using (Real.continuous_besselI_natCast 0).continuousOn) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_besselI_zero hx).deriv]
  exact Real.besselI_pos (by norm_num) hx

private lemma strictAntiOn_besselK_zero : StrictAntiOn (Real.besselK 0) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (Real.contDiffOn_besselK_Ioi 0).continuousOn ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_besselK_zero hx).deriv]
  exact neg_lt_zero.mpr (Real.besselK_pos 1 hx)

/-- Strict positivity `0 < circleRadialDet a k` for `a > 0` and `k > 0`. -/
theorem circleRadialDet_pos {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    0 < circleRadialDet a k := by
  have hka : k < k * (1 + a) := by nlinarith
  have hka_pos : 0 < k * (1 + a) := hk.trans hka
  have hI_lt : Real.besselI 0 k < Real.besselI 0 (k * (1 + a)) :=
    strictMonoOn_besselI_zero hk hka_pos hka
  have hK_lt : Real.besselK 0 (k * (1 + a)) < Real.besselK 0 k :=
    strictAntiOn_besselK_zero hk hka_pos hka
  have hI0 : 0 < Real.besselI 0 k := Real.besselI_zero_left_pos k
  have hK0 : 0 < Real.besselK 0 (k * (1 + a)) := Real.besselK_pos 0 hka_pos
  rw [circleRadialDet_def]
  nlinarith

/-- Strict positivity `0 < trueCircleCoupling a k` for `a > 0` and `k > 0`. -/
theorem trueCircleCoupling_pos {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    0 < trueCircleCoupling a k := by
  rw [trueCircleCoupling_def]
  have hK0 : 0 < Real.besselK 0 k := Real.besselK_pos 0 hk
  have hKa : 0 < Real.besselK 0 (k * (1 + a)) := Real.besselK_pos 0 (by positivity)
  have hdet : 0 < circleRadialDet a k := circleRadialDet_pos ha hk
  rw [circleRadialDet_def] at hdet
  positivity

/-- Inner radial profile on `[1, 1 + a]` vanishing at `r = 1` and normalized to `1` at
`r = 1 + a`. -/
def radialCircleInner (a k r : ℝ) : ℝ :=
  (Real.besselK 0 k * Real.besselI 0 (k * r) -
    Real.besselI 0 k * Real.besselK 0 (k * r)) / circleRadialDet a k

/-- Unfolds `radialCircleInner`. -/
theorem radialCircleInner_def (a k : ℝ) :
    radialCircleInner a k = fun r ↦
      (Real.besselK 0 k * Real.besselI 0 (k * r) -
        Real.besselI 0 k * Real.besselK 0 (k * r)) / circleRadialDet a k := by
  rfl

/-- Evaluates `radialCircleInner`. -/
@[simp, grind =]
theorem radialCircleInner_apply (a k r : ℝ) :
    radialCircleInner a k r =
      (Real.besselK 0 k * Real.besselI 0 (k * r) -
        Real.besselI 0 k * Real.besselK 0 (k * r)) / circleRadialDet a k := by
  rfl

/-- Outer radial profile on `[1 + a, ∞)` decaying at infinity and normalized to `1` at
`r = 1 + a`. -/
def radialCircleOuter (a k r : ℝ) : ℝ :=
  Real.besselK 0 (k * r) / Real.besselK 0 (k * (1 + a))

/-- Unfolds `radialCircleOuter`. -/
theorem radialCircleOuter_def (a k : ℝ) :
    radialCircleOuter a k = fun r ↦
      Real.besselK 0 (k * r) / Real.besselK 0 (k * (1 + a)) := by
  rfl

/-- Evaluates `radialCircleOuter`. -/
@[simp, grind =]
theorem radialCircleOuter_apply (a k r : ℝ) :
    radialCircleOuter a k r = Real.besselK 0 (k * r) / Real.besselK 0 (k * (1 + a)) := by
  rfl

/-- Piecewise radial eigenprofile `y(r)` solving the radial Schrödinger equation with `λ = -k²`,
Dirichlet condition `y(1) = 0`, and normalization `y(1 + a) = 1`. -/
def radialCircleProfile (a k r : ℝ) : ℝ :=
  if r ≤ 1 + a then radialCircleInner a k r else radialCircleOuter a k r

/-- Unfolds `radialCircleProfile`. -/
theorem radialCircleProfile_def (a k r : ℝ) :
    radialCircleProfile a k r =
      if r ≤ 1 + a then
        (Real.besselK 0 k * Real.besselI 0 (k * r) -
          Real.besselI 0 k * Real.besselK 0 (k * r)) / circleRadialDet a k
      else Real.besselK 0 (k * r) / Real.besselK 0 (k * (1 + a)) := by
  rfl

/-- Inner branch of `radialCircleProfile` for `r ≤ 1 + a`. -/
theorem radialCircleProfile_inner {a k r : ℝ} (hr : r ≤ 1 + a) :
    radialCircleProfile a k r = radialCircleInner a k r := by
  rw [radialCircleProfile_def, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
  rfl

/-- Outer branch of `radialCircleProfile` for `1 + a < r`. -/
theorem radialCircleProfile_outer {a k r : ℝ} (hr : 1 + a < r) :
    radialCircleProfile a k r = radialCircleOuter a k r := by
  rw [radialCircleProfile_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hr))]
  rfl

/-- Inner Dirichlet boundary value `radialCircleProfile a k 1 = 0` for `0 ≤ a`. -/
theorem radialCircleProfile_one {a : ℝ} (ha : 0 ≤ a) (k : ℝ) :
    radialCircleProfile a k 1 = 0 := by
  rw [radialCircleProfile_inner (by linarith), radialCircleInner_apply]
  ring_nf

/-- Normalization `radialCircleProfile a k (1 + a) = 1` on the delta circle for `a > 0, k > 0`. -/
theorem radialCircleProfile_one_add {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    radialCircleProfile a k (1 + a) = 1 := by
  rw [radialCircleProfile_inner le_rfl, radialCircleInner_apply, ← circleRadialDet_def]
  exact div_self (circleRadialDet_pos ha hk).ne'

/-- The 2D radial Bessel eigenfunction `x ↦ radialCircleProfile a k ‖x‖` on
`EuclideanSpace ℝ (Fin 2)`. -/
def twoDimCircleEigen (a k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  radialCircleProfile a k ‖x‖

/-- Unapplied form of `twoDimCircleEigen`. -/
theorem twoDimCircleEigen_def (a k : ℝ) :
    twoDimCircleEigen a k = fun x ↦ radialCircleProfile a k ‖x‖ := by
  rfl

/-- Evaluates `twoDimCircleEigen`. -/
@[simp, grind =]
theorem twoDimCircleEigen_apply (a k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoDimCircleEigen a k x = radialCircleProfile a k ‖x‖ := by
  rfl

/-! ### Section 2: Radial Calculus, Derivative Jump, and Strong Exterior Laplacian -/

/-- Gradient of the Euclidean norm on `EuclideanSpace ℝ (Fin 2)` away from the origin. -/
theorem hasGradientAt_norm_euclid {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasGradientAt (norm : EuclideanSpace ℝ (Fin 2) → ℝ) (‖x‖⁻¹ • x) x := by
  have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) x
  have hsqrt : HasDerivAt Real.sqrt ((2 * √(‖x‖ ^ 2))⁻¹) (‖x‖ ^ 2) := by
    simpa only [one_div] using Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hcomp := hsqrt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) hsq
  have heq : (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = norm := by
    ext y
    exact Real.sqrt_sq (norm_nonneg y)
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hvec : (2 * √(‖x‖ ^ 2))⁻¹ • (2 : ℝ) • x = ‖x‖⁻¹ • x := by
    rw [Real.sqrt_sq (norm_nonneg x), smul_smul]
    congr 1
    field_simp [hnx]
  rw [heq, hvec] at hcomp
  exact hcomp

private lemma norm_gradient_norm_euclid {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖∇ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ = 1 := by
  rw [(hasGradientAt_norm_euclid hx).gradient, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

private lemma laplacian_norm_euclid {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Δ (norm : EuclideanSpace ℝ (Fin 2) → ℝ) x = ‖x‖⁻¹ := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt : ContDiffAt ℝ 2 Real.sqrt (‖x‖ ^ 2) := contDiffAt_id.sqrt (pow_ne_zero 2 hnx)
  have hcomp := hsqrt.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
    (contDiff_norm_sq ℝ).contDiffAt
  have heq : (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = norm := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  have hd1 : deriv Real.sqrt (‖x‖ ^ 2) = (2 * ‖x‖)⁻¹ := by
    have hs := Real.hasDerivAt_sqrt (pow_ne_zero 2 hnx)
    simpa only [one_div, Real.sqrt_sq (norm_nonneg x)] using hs.deriv
  have hd2 : deriv (deriv Real.sqrt) (‖x‖ ^ 2) = -(4 * ‖x‖ ^ 3)⁻¹ := by
    have hev : (fun t : ℝ ↦ (2 * √t)⁻¹) =ᶠ[𝓝 (‖x‖ ^ 2)] deriv Real.sqrt := by
      filter_upwards [Ioi_mem_nhds (pow_pos hnx_pos 2)] with t (ht : 0 < t)
      simpa only [one_div] using (Real.hasDerivAt_sqrt ht.ne').deriv.symm
    have hinv_d := (((Real.hasDerivAt_sqrt (pow_ne_zero 2 hnx)).const_mul 2).inv
      (by positivity)).congr_of_eventuallyEq hev.symm
    rw [hinv_d.deriv, Real.sqrt_sq (norm_nonneg x)]
    field_simp [hnx]; ring
  have hgrad_q : ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hg : ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
      simpa using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) x
    rw [hg, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]; ring
  have hlap_q : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = 4 := by
    rw [TauCeti.laplacian_norm_sq x, finrank_euclideanSpace_fin]; norm_num
  change Δ (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = _ at hcomp
  rw [heq, hd1, hd2, hgrad_q, hlap_q] at hcomp
  rw [hcomp]; field_simp [hnx]; ring

/-- Polar Laplacian formula `Δ (fun y ↦ F ‖y‖) x = F'' ‖x‖ + ‖x‖⁻¹ F' ‖x‖` in `ℝ²` away from
the origin. -/
theorem laplacian_comp_norm_euclid {F : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) (hF : ContDiffAt ℝ 2 F ‖x‖) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ F ‖y‖) x =
      deriv (deriv F) ‖x‖ + ‖x‖⁻¹ * deriv F ‖x‖ := by
  have hcomp := hF.laplacian_comp (contDiffAt_norm ℝ hx)
  change Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ F ‖y‖) x = _ at hcomp
  rw [hcomp, norm_gradient_norm_euclid hx, one_pow, mul_one, laplacian_norm_euclid hx,
    mul_comm (deriv F ‖x‖) ‖x‖⁻¹]

private lemma contDiffAt_besselI_zero_mul (k r : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.besselI 0 (k * t)) r := by
  have hI : ContDiff ℝ ∞ (Real.besselI 0) := by simpa using Real.contDiff_besselI_int 0
  exact ((hI.of_le (by norm_cast)).comp (contDiff_const.mul contDiff_id)).contDiffAt

private lemma contDiffAt_besselK_zero_mul {k r : ℝ} (hkr : 0 < k * r) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.besselK 0 (k * t)) r :=
  (((Real.contDiffOn_besselK_Ioi 0).of_le (by norm_cast)).contDiffAt
    (isOpen_Ioi.mem_nhds hkr)).comp r (contDiff_const.mul contDiff_id).contDiffAt

/-- Explicit derivative of the inner radial Bessel profile `radialCircleInner a k` at `r > 0`. -/
theorem hasDerivAt_radialCircleInner {a k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (radialCircleInner a k)
      (k * (Real.besselK 0 k * Real.besselI 1 (k * r) +
        Real.besselI 0 k * Real.besselK 1 (k * r)) / circleRadialDet a k) r := by
  have hkr : 0 < k * r := mul_pos hk hr
  have hmul : HasDerivAt (fun t : ℝ ↦ k * t) k r := by
    simpa using (hasDerivAt_id r).const_mul k
  have hI := (hasDerivAt_besselI_zero hkr).comp r hmul
  have hK := (hasDerivAt_besselK_zero hkr).comp r hmul
  refine (((hI.const_mul (Real.besselK 0 k)).sub
    (hK.const_mul (Real.besselI 0 k))).div_const (circleRadialDet a k)).congr_deriv ?_
  ring

/-- Explicit derivative of the outer radial Bessel profile `radialCircleOuter a k` at `r > 0`. -/
theorem hasDerivAt_radialCircleOuter {a k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (radialCircleOuter a k)
      (-k * Real.besselK 1 (k * r) / Real.besselK 0 (k * (1 + a))) r := by
  have hmul : HasDerivAt (fun t : ℝ ↦ k * t) k r := by
    simpa using (hasDerivAt_id r).const_mul k
  have hK := (hasDerivAt_besselK_zero (mul_pos hk hr)).comp r hmul
  refine (hK.div_const (Real.besselK 0 (k * (1 + a)))).congr_deriv ?_
  ring

/-- Exact radial derivative jump at `r = 1 + a`:
`y₁'(1 + a) - y₂'(1 + a) = trueCircleCoupling a k`. -/
theorem deriv_radialCircleProfile_inner_sub_outer {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    deriv (radialCircleInner a k) (1 + a) - deriv (radialCircleOuter a k) (1 + a) =
      trueCircleCoupling a k := by
  have hr : 0 < 1 + a := by linarith
  have hka : 0 < k * (1 + a) := mul_pos hk hr
  rw [(hasDerivAt_radialCircleInner hk hr).deriv,
    (hasDerivAt_radialCircleOuter hk hr).deriv, trueCircleCoupling_def, ← circleRadialDet_def]
  have hKa : Real.besselK 0 (k * (1 + a)) ≠ 0 := (Real.besselK_pos 0 hka).ne'
  have hdet : circleRadialDet a k ≠ 0 := (circleRadialDet_pos ha hk).ne'
  have hlom : Real.besselI 0 (k * (1 + a)) * Real.besselK 1 (k * (1 + a)) +
      Real.besselI 1 (k * (1 + a)) * Real.besselK 0 (k * (1 + a)) = 1 / (k * (1 + a)) := by
    simpa using Real.besselI_mul_besselK_add_one_add 0 hka
  have hlom' : k * (1 + a) *
      (Real.besselI 0 (k * (1 + a)) * Real.besselK 1 (k * (1 + a)) +
        Real.besselI 1 (k * (1 + a)) * Real.besselK 0 (k * (1 + a))) - 1 = 0 := by
    rw [hlom]; field_simp [hk.ne', hr.ne']; ring
  have hdet_eq := circleRadialDet_def a k
  field_simp [hKa, hdet, hr.ne']
  rw [hdet_eq]
  linear_combination Real.besselK 0 k * hlom'

/-- `C²` regularity of `radialCircleInner a k` at every `r > 0` (`k > 0`). -/
theorem contDiffAt_radialCircleInner {a k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ContDiffAt ℝ 2 (radialCircleInner a k) r :=
  ((contDiffAt_const.mul (contDiffAt_besselI_zero_mul k r)).sub
    (contDiffAt_const.mul (contDiffAt_besselK_zero_mul (mul_pos hk hr)))).div_const
    (circleRadialDet a k)

/-- `C²` regularity of `radialCircleOuter a k` at every `r > 0` (`k > 0`). -/
theorem contDiffAt_radialCircleOuter {a k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ContDiffAt ℝ 2 (radialCircleOuter a k) r :=
  (contDiffAt_besselK_zero_mul (mul_pos hk hr)).div_const (Real.besselK 0 (k * (1 + a)))

/-- Openness of the exterior domain `twoDimExterior`. -/
theorem isOpen_twoDimExterior : IsOpen twoDimExterior := by
  have heq : twoDimExterior = {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖} := by
    ext x; exact mem_twoDimExterior_iff
  rw [heq]; exact isOpen_lt continuous_const continuous_norm

/-- Openness of the inner annulus `twoDimInnerAnnulus a`. -/
theorem isOpen_twoDimInnerAnnulus (a : ℝ) : IsOpen (twoDimInnerAnnulus a) := by
  have heq : twoDimInnerAnnulus a =
      {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖} ∩
        {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < 1 + a} := by
    ext x; exact mem_twoDimInnerAnnulus_iff
  rw [heq]
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

/-- Openness of the outer exterior region `twoDimOuterRegion a`. -/
theorem isOpen_twoDimOuterRegion (a : ℝ) : IsOpen (twoDimOuterRegion a) := by
  have heq : twoDimOuterRegion a = {x : EuclideanSpace ℝ (Fin 2) | 1 + a < ‖x‖} := by
    ext x; exact mem_twoDimOuterRegion_iff
  rw [heq]; exact isOpen_lt continuous_const continuous_norm

/-- Closedness of the closed exterior domain `twoDimClosedExterior`. -/
theorem isClosed_twoDimClosedExterior : IsClosed twoDimClosedExterior := by
  have heq : twoDimClosedExterior = {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖x‖} := by
    ext x; exact mem_twoDimClosedExterior_iff
  rw [heq]; exact isClosed_le continuous_const continuous_norm

/-- Local agreement of `twoDimCircleEigen a k` with `radialCircleInner a k ‖·‖` on
`twoDimInnerAnnulus a`. -/
theorem twoDimCircleEigen_eventuallyEq_inner {a k : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ twoDimInnerAnnulus a) :
    twoDimCircleEigen a k =ᶠ[𝓝 x] fun y ↦ radialCircleInner a k ‖y‖ := by
  filter_upwards [(isOpen_twoDimInnerAnnulus a).mem_nhds hx] with y hy
  rw [mem_twoDimInnerAnnulus_iff] at hy
  rw [twoDimCircleEigen_apply, radialCircleProfile_inner hy.2.le]

/-- Local agreement of `twoDimCircleEigen a k` with `radialCircleOuter a k ‖·‖` on
`twoDimOuterRegion a`. -/
theorem twoDimCircleEigen_eventuallyEq_outer {a k : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ twoDimOuterRegion a) :
    twoDimCircleEigen a k =ᶠ[𝓝 x] fun y ↦ radialCircleOuter a k ‖y‖ := by
  filter_upwards [(isOpen_twoDimOuterRegion a).mem_nhds hx] with y hy
  rw [twoDimCircleEigen_apply, radialCircleProfile_outer (mem_twoDimOuterRegion_iff.mp hy)]

/-- Smoothness (`C²`) of `twoDimCircleEigen a k` on the open inner annulus
`twoDimInnerAnnulus a`. -/
theorem contDiffOn_twoDimCircleEigen_inner {a k : ℝ} (hk : 0 < k) :
    ContDiffOn ℝ 2 (twoDimCircleEigen a k) (twoDimInnerAnnulus a) := fun x hx ↦ by
  have hx' := mem_twoDimInnerAnnulus_iff.mp hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [hx'.1])
  have hcomp : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialCircleInner a k ‖y‖) x :=
    (contDiffAt_radialCircleInner hk (zero_lt_one.trans hx'.1)).comp x (contDiffAt_norm ℝ hx0)
  exact (hcomp.congr_of_eventuallyEq (twoDimCircleEigen_eventuallyEq_inner hx)).contDiffWithinAt

/-- Smoothness (`C²`) of `twoDimCircleEigen a k` on the open outer region
`twoDimOuterRegion a`. -/
theorem contDiffOn_twoDimCircleEigen_outer {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    ContDiffOn ℝ 2 (twoDimCircleEigen a k) (twoDimOuterRegion a) := fun x hx ↦ by
  have hx' := mem_twoDimOuterRegion_iff.mp hx
  have hx_pos : 0 < ‖x‖ := by linarith
  have hcomp : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ radialCircleOuter a k ‖y‖) x :=
    (contDiffAt_radialCircleOuter hk hx_pos).comp x
      (contDiffAt_norm ℝ (norm_ne_zero_iff.mp hx_pos.ne'))
  exact (hcomp.congr_of_eventuallyEq (twoDimCircleEigen_eventuallyEq_outer hx)).contDiffWithinAt

private lemma radial_ode_scale {f : ℝ → ℝ} {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hd1 : deriv (fun s : ℝ ↦ f (k * s)) r = k * deriv f (k * r))
    (hd2 : deriv (deriv (fun s : ℝ ↦ f (k * s))) r = k ^ 2 * deriv (deriv f) (k * r))
    (hode : (k * r) ^ 2 * deriv (deriv f) (k * r) + (k * r) * deriv f (k * r) -
      ((k * r) ^ 2 + (0 : ℝ) ^ 2) * f (k * r) = 0) :
    deriv (deriv (fun t : ℝ ↦ f (k * t))) r +
        r⁻¹ * deriv (fun t : ℝ ↦ f (k * t)) r = k ^ 2 * f (k * r) := by
  have hkr : 0 < k * r := mul_pos hk hr
  rw [zero_pow two_ne_zero, add_zero] at hode
  have hmul0 : k * r * (k * r * deriv (deriv f) (k * r) +
      deriv f (k * r) - k * r * f (k * r)) = 0 := by linear_combination hode
  have hlin := eq_zero_of_ne_zero_of_mul_left_eq_zero hkr.ne' hmul0
  have hode' : deriv (deriv f) (k * r) + (k * r)⁻¹ * deriv f (k * r) = f (k * r) := by
    field_simp [hkr.ne']; linarith
  have hscale := congrArg (k ^ 2 * ·) hode'
  have hmul : k ^ 2 * (k * r)⁻¹ * deriv f (k * r) = r⁻¹ * (k * deriv f (k * r)) := by
    field_simp [hk.ne', hr.ne']
  rw [hd1, hd2]; linarith

private lemma radial_ode_besselI_zero {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    deriv (deriv (fun t : ℝ ↦ Real.besselI 0 (k * t))) r +
        r⁻¹ * deriv (fun t : ℝ ↦ Real.besselI 0 (k * t)) r =
      k ^ 2 * Real.besselI 0 (k * r) := by
  have hI : ContDiff ℝ ∞ (Real.besselI 0) := by simpa using Real.contDiff_besselI_int 0
  have hI_diff := hI.differentiable (by simp)
  have hd1_eq : deriv (fun s : ℝ ↦ Real.besselI 0 (k * s)) =
      fun t : ℝ ↦ k * deriv (Real.besselI 0) (k * t) := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.besselI 0 (k * s))
        (deriv (Real.besselI 0) (k * t) * k) t :=
      (hI_diff (k * t)).hasDerivAt.comp t (by simpa using (hasDerivAt_id t).const_mul k)
    rw [h1.deriv, mul_comm]
  have hd_eq1 : deriv (Real.besselI 0) = Real.besselI 1 := by
    ext z
    have h := (Real.hasDerivAt_besselI_int 0 z).deriv
    have hm1 : Real.besselI (-1 : ℝ) z = Real.besselI 1 z := by
      simpa using Real.besselI_neg_int 1 z
    norm_num [hm1] at h; linarith
  have hI_diff2 : Differentiable ℝ (deriv (Real.besselI 0)) := by
    rw [hd_eq1]
    have hI1 : ContDiff ℝ ∞ (Real.besselI 1) := by simpa using Real.contDiff_besselI_int 1
    exact hI1.differentiable (by simp)
  have hI_d2 : HasDerivAt (fun t : ℝ ↦ k * deriv (Real.besselI 0) (k * t))
      (k ^ 2 * deriv (deriv (Real.besselI 0)) (k * r)) r :=
    (((hI_diff2 (k * r)).hasDerivAt.comp r
      (by simpa using (hasDerivAt_id r).const_mul k)).const_mul k).congr_deriv (by ring)
  exact radial_ode_scale hk hr (congrFun hd1_eq r) (by rw [hd1_eq, hI_d2.deriv])
    (Real.sq_mul_deriv_deriv_besselI_sub 0 (mul_pos hk hr).ne')

private lemma radial_ode_besselK_zero {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    deriv (deriv (fun t : ℝ ↦ Real.besselK 0 (k * t))) r +
        r⁻¹ * deriv (fun t : ℝ ↦ Real.besselK 0 (k * t)) r =
      k ^ 2 * Real.besselK 0 (k * r) := by
  have hkr : 0 < k * r := mul_pos hk hr
  have hd1_ev : deriv (fun s : ℝ ↦ Real.besselK 0 (k * s)) =ᶠ[𝓝 r]
      fun t : ℝ ↦ k * deriv (Real.besselK 0) (k * t) := by
    filter_upwards [Ioi_mem_nhds hr] with t (ht : 0 < t)
    have hkt : 0 < k * t := mul_pos hk ht
    have hd : HasDerivAt (fun s : ℝ ↦ Real.besselK 0 (k * s))
        (-Real.besselK 1 (k * t) * k) t :=
      (hasDerivAt_besselK_zero hkt).comp t (by simpa using (hasDerivAt_id t).const_mul k)
    rw [hd.deriv, (hasDerivAt_besselK_zero hkt).deriv]; ring
  have hd_at : DifferentiableAt ℝ (deriv (Real.besselK 0)) (k * r) := by
    have hev : deriv (Real.besselK 0) =ᶠ[𝓝 (k * r)] fun z : ℝ ↦ -Real.besselK 1 z := by
      filter_upwards [Ioi_mem_nhds hkr] with z hz; exact (hasDerivAt_besselK_zero hz).deriv
    exact ((Real.hasDerivAt_besselK 1 hkr).neg.congr_of_eventuallyEq hev).differentiableAt
  have hK_d2 : HasDerivAt (fun t : ℝ ↦ k * deriv (Real.besselK 0) (k * t))
      (k ^ 2 * deriv (deriv (Real.besselK 0)) (k * r)) r :=
    ((hd_at.hasDerivAt.comp r
      (by simpa using (hasDerivAt_id r).const_mul k)).const_mul k).congr_deriv (by ring)
  exact radial_ode_scale hk hr hd1_ev.eq_of_nhds (hK_d2.congr_of_eventuallyEq hd1_ev).deriv
    (Real.sq_mul_deriv_deriv_besselK_sub 0 hkr)

private lemma differentiableAt_deriv_besselI_zero_mul {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (fun t : ℝ ↦ Real.besselI 0 (k * t))) r := by
  have hev : deriv (fun t : ℝ ↦ Real.besselI 0 (k * t)) =ᶠ[𝓝 r]
      fun t : ℝ ↦ k * Real.besselI 1 (k * t) := by
    filter_upwards [Ioi_mem_nhds hr] with t (ht : 0 < t)
    have hd : HasDerivAt (fun s : ℝ ↦ Real.besselI 0 (k * s)) (Real.besselI 1 (k * t) * k) t :=
      (hasDerivAt_besselI_zero (mul_pos hk ht)).comp t
        (by simpa using (hasDerivAt_id t).const_mul k)
    rw [hd.deriv]; ring
  have hd1 := ((Real.hasDerivAt_besselI 1 (mul_pos hk hr).ne').comp r
    (by simpa using (hasDerivAt_id r).const_mul k)).const_mul k
  exact (hd1.congr_of_eventuallyEq hev).differentiableAt

private lemma differentiableAt_deriv_besselK_zero_mul {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (fun t : ℝ ↦ Real.besselK 0 (k * t))) r := by
  have hev : deriv (fun t : ℝ ↦ Real.besselK 0 (k * t)) =ᶠ[𝓝 r]
      fun t : ℝ ↦ -(k * Real.besselK 1 (k * t)) := by
    filter_upwards [Ioi_mem_nhds hr] with t (ht : 0 < t)
    have hd : HasDerivAt (fun s : ℝ ↦ Real.besselK 0 (k * s)) (-Real.besselK 1 (k * t) * k) t :=
      (hasDerivAt_besselK_zero (mul_pos hk ht)).comp t
        (by simpa using (hasDerivAt_id t).const_mul k)
    rw [hd.deriv]; ring
  have hd1 := (((Real.hasDerivAt_besselK 1 (mul_pos hk hr)).comp r
    (by simpa using (hasDerivAt_id r).const_mul k)).const_mul k).neg
  exact (hd1.congr_of_eventuallyEq hev).differentiableAt

/-- Radial modified Bessel ODE `y₁''(r) + r⁻¹ y₁'(r) = k² y₁(r)` for `radialCircleInner a k`. -/
theorem radial_ode_radialCircleInner {a k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    deriv (deriv (radialCircleInner a k)) r + r⁻¹ * deriv (radialCircleInner a k) r =
      k ^ 2 * radialCircleInner a k r := by
  set cI : ℝ := Real.besselK 0 k / circleRadialDet a k
  set cK : ℝ := Real.besselI 0 k / circleRadialDet a k
  have heq : radialCircleInner a k =
      fun t : ℝ ↦ cI * Real.besselI 0 (k * t) - cK * Real.besselK 0 (k * t) := by
    ext t; rw [radialCircleInner_apply]; dsimp [cI, cK]; ring
  have hd_ev : deriv (radialCircleInner a k) =ᶠ[𝓝 r]
      fun t : ℝ ↦ cI * deriv (fun s ↦ Real.besselI 0 (k * s)) t -
        cK * deriv (fun s ↦ Real.besselK 0 (k * s)) t := by
    filter_upwards [Ioi_mem_nhds hr] with t (ht : 0 < t)
    have htI := (contDiffAt_besselI_zero_mul k t).differentiableAt (by norm_num)
    have htK := (contDiffAt_besselK_zero_mul (mul_pos hk ht)).differentiableAt (by norm_num)
    rw [heq]
    have hd := ((htI.hasDerivAt.const_mul cI).sub (htK.hasDerivAt.const_mul cK)).deriv
    change deriv (fun y ↦ cI * Real.besselI 0 (k * y) - cK * Real.besselK 0 (k * y)) t = _ at hd
    rw [hd, htI.hasDerivAt.deriv, htK.hasDerivAt.deriv]
  have hd2 := (((differentiableAt_deriv_besselI_zero_mul hk hr).hasDerivAt.const_mul cI).sub
    ((differentiableAt_deriv_besselK_zero_mul hk hr).hasDerivAt.const_mul
      cK)).congr_of_eventuallyEq hd_ev
  rw [hd2.deriv, hd_ev.eq_of_nhds, heq]
  linear_combination cI * radial_ode_besselI_zero hk hr - cK * radial_ode_besselK_zero hk hr

/-- Radial modified Bessel ODE `y₂''(r) + r⁻¹ y₂'(r) = k² y₂(r)` for `radialCircleOuter a k`. -/
theorem radial_ode_radialCircleOuter {a k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    deriv (deriv (radialCircleOuter a k)) r + r⁻¹ * deriv (radialCircleOuter a k) r =
      k ^ 2 * radialCircleOuter a k r := by
  set c : ℝ := (Real.besselK 0 (k * (1 + a)))⁻¹
  have heq : radialCircleOuter a k = fun t : ℝ ↦ c * Real.besselK 0 (k * t) := by
    ext t; rw [radialCircleOuter_apply, div_eq_inv_mul]
  have hd_ev : deriv (radialCircleOuter a k) =ᶠ[𝓝 r]
      fun t : ℝ ↦ c * deriv (fun s ↦ Real.besselK 0 (k * s)) t := by
    filter_upwards [Ioi_mem_nhds hr] with t (ht : 0 < t)
    have htK := (contDiffAt_besselK_zero_mul (mul_pos hk ht)).differentiableAt (by norm_num)
    rw [heq, (htK.hasDerivAt.const_mul c).deriv, htK.hasDerivAt.deriv]
  have hd2 := ((differentiableAt_deriv_besselK_zero_mul hk hr).hasDerivAt.const_mul
    c).congr_of_eventuallyEq hd_ev
  rw [hd2.deriv, hd_ev.eq_of_nhds, heq]
  linear_combination c * radial_ode_besselK_zero hk hr

/-- Eigenfunction PDE `-(Δ u x) = -(k ^ 2) * u x` on the inner annulus `twoDimInnerAnnulus a`. -/
theorem laplacian_twoDimCircleEigen_inner {a k : ℝ} (hk : 0 < k)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ twoDimInnerAnnulus a) :
    -(Δ (twoDimCircleEigen a k) x) = -(k ^ 2) * twoDimCircleEigen a k x := by
  have hx' := mem_twoDimInnerAnnulus_iff.mp hx
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx'.1
  rw [(InnerProductSpace.laplacian_congr_nhds
        (twoDimCircleEigen_eventuallyEq_inner hx)).eq_of_nhds,
    laplacian_comp_norm_euclid (norm_ne_zero_iff.mp hx_pos.ne')
      (contDiffAt_radialCircleInner hk hx_pos),
    radial_ode_radialCircleInner hk hx_pos, twoDimCircleEigen_apply,
    radialCircleProfile_inner hx'.2.le]
  ring

/-- Eigenfunction PDE `-(Δ u x) = -(k ^ 2) * u x` on the outer region `twoDimOuterRegion a`. -/
theorem laplacian_twoDimCircleEigen_outer {a k : ℝ} (ha : 0 < a) (hk : 0 < k)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ twoDimOuterRegion a) :
    -(Δ (twoDimCircleEigen a k) x) = -(k ^ 2) * twoDimCircleEigen a k x := by
  have hx' := mem_twoDimOuterRegion_iff.mp hx
  have hx_pos : 0 < ‖x‖ := by linarith
  rw [(InnerProductSpace.laplacian_congr_nhds
        (twoDimCircleEigen_eventuallyEq_outer hx)).eq_of_nhds,
    laplacian_comp_norm_euclid (norm_ne_zero_iff.mp hx_pos.ne')
      (contDiffAt_radialCircleOuter hk hx_pos),
    radial_ode_radialCircleOuter hk hx_pos, twoDimCircleEigen_apply,
    radialCircleProfile_outer hx']
  ring

private lemma continuousOn_radialCircleProfile {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    ContinuousOn (radialCircleProfile a k) (Set.Ici 1) := by
  have hKa : 0 < Real.besselK 0 (k * (1 + a)) := Real.besselK_pos 0 (by positivity)
  have h1 : ContinuousOn (radialCircleProfile a k) (Set.Icc 1 (1 + a)) :=
    ContinuousOn.congr (f := radialCircleInner a k) (fun _ hr ↦ (contDiffAt_radialCircleInner hk
      (by linarith [hr.1])).continuousAt.continuousWithinAt)
      fun _ hr ↦ radialCircleProfile_inner hr.2
  have h2 : ContinuousOn (radialCircleProfile a k) (Set.Ici (1 + a)) := by
    refine ContinuousOn.congr (f := radialCircleOuter a k)
      (fun r hr ↦ (contDiffAt_radialCircleOuter hk
        (by linarith [mem_Ici.mp hr])).continuousAt.continuousWithinAt) fun r hr ↦ ?_
    rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hgt
    · exact (radialCircleProfile_one_add ha hk).trans (div_self hKa.ne').symm
    · exact radialCircleProfile_outer hgt
  refine (h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici).mono fun r hr ↦ ?_
  rcases le_or_gt r (1 + a) with hle | hgt
  · exact Or.inl ⟨hr, hle⟩
  · exact Or.inr hgt.le

/-- Continuity of `twoDimCircleEigen a k` on the closed exterior domain `twoDimClosedExterior`. -/
theorem continuousOn_twoDimCircleEigen_closed {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    ContinuousOn (twoDimCircleEigen a k) twoDimClosedExterior :=
  (continuousOn_radialCircleProfile ha hk).comp continuous_norm.continuousOn fun _ hx ↦
    mem_twoDimClosedExterior_iff.mp hx

end Papers.arxiv_2003_03475
