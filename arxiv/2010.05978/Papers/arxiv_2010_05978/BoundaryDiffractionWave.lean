module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex H. Barnett, "Efficient high-order
   accurate Fresnel diffraction via areal quadrature and the nonuniform FFT", arXiv:2010.05978
   (v2), https://arxiv.org/abs/2010.05978. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05978.EdgeIntegrals

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Miyamoto–Wolf Boundary Diffraction Wave (BDW) Formulation and Small-Angle Reduction

This module formalizes the Miyamoto–Wolf boundary diffraction wave (BDW) section of Appendix A.1
of `arXiv:2010.05978v2` (`paper_resub.tex`, lines 1427–1462), proving its exact relation to Cash's
line integral (`EdgeIntegrals.lean`), quantitative integrated asymptotic error bounds in the
Fresnel regime $r \ll z$, and the formal witness for the line-1452 sign discrepancy:

- Exact 3D cross-product geometry: `vec3Dot`, `vec3Cross`, `targetToSourceUnit`,
  `incidentDirVec`, `tangentVec3`, and `vec3Dot_vec3Cross_targetToSourceUnit`.
- Miyamoto–Wolf BDW integrand and line integral (Eq. `(20)`): `bdwIntegrand`,
  `bdwLineIntegral`, `bdwGeometricFactor_eq`, `bdwIntegrand_eq_factor_mul_cash`,
  `norm_bdwIntegrand_sub_cashBoundaryIntegrand_le`,
  `norm_bdwLineIntegral_sub_cashLineIntegral_le`, and `norm_bdwPotential_sub_fresnelPotential_le`.
- Sign discrepancy witness at `paper_resub.tex:1452`: `bdwPrintedSmallAngleIntegrand` and
  `bdwPrintedSmallAngleIntegrand_witness`.

## Main declarations

- `Papers.arxiv_2010_05978.vec3Dot`, `Papers.arxiv_2010_05978.vec3Cross`,
  `Papers.arxiv_2010_05978.targetToSourceUnit`, `Papers.arxiv_2010_05978.incidentDirVec`,
  `Papers.arxiv_2010_05978.tangentVec3`
- `Papers.arxiv_2010_05978.bdwIntegrand`, `Papers.arxiv_2010_05978.bdwLineIntegral`,
  `Papers.arxiv_2010_05978.vec3Dot_vec3Cross_targetToSourceUnit`,
  `Papers.arxiv_2010_05978.bdwGeometricFactor_eq`,
  `Papers.arxiv_2010_05978.bdwIntegrand_eq_factor_mul_cash`,
  `Papers.arxiv_2010_05978.norm_bdwIntegrand_sub_cashBoundaryIntegrand_le`,
  `Papers.arxiv_2010_05978.norm_bdwLineIntegral_sub_cashLineIntegral_le`,
  `Papers.arxiv_2010_05978.norm_bdwPotential_sub_fresnelPotential_le`
- `Papers.arxiv_2010_05978.bdwPrintedSmallAngleIntegrand`,
  `Papers.arxiv_2010_05978.bdwPrintedSmallAngleIntegrand_witness`

## Source correspondence

In `paper_resub.tex` (`arXiv:2010.05978v2`):
- Appendix A.1, Eq. `(20)` (lines 1427–1462): `bdwIntegrand`, `bdwLineIntegral`,
  `vec3Dot_vec3Cross_targetToSourceUnit`, `bdwGeometricFactor_eq`,
  `bdwIntegrand_eq_factor_mul_cash`, `norm_bdwIntegrand_sub_cashBoundaryIntegrand_le`,
  `norm_bdwLineIntegral_sub_cashLineIntegral_le`, `norm_bdwPotential_sub_fresnelPotential_le`,
  `bdwPrintedSmallAngleIntegrand`, `bdwPrintedSmallAngleIntegrand_witness`.

## Formalization notes

- Appendix A.1, `paper_resub.tex:1452` (`arXiv:2010.05978v2`): the small-angle approximation for
  the target-to-source unit vector $\hat{\bm{\rho}} = (\mathbf{r}, -z)/\rho$
  (`paper_resub.tex:1444`) with incident direction $\mathbf{p} = (0, 0, 1)$
  (`paper_resub.tex:1448`) is written as
  $\hat{\bm{\rho}} \times \mathbf{p} \cdot d\mathbf{s} \approx (\mathbf{r} \times d\mathbf{s})/z$
  without a leading minus sign; the exact identity is
  $\hat{\bm{\rho}} \times \mathbf{p} \cdot d\mathbf{s} = -(\mathbf{r} \times d\mathbf{s})/\rho
  \approx -(\mathbf{r} \times d\mathbf{s})/z$ (`vec3Dot_vec3Cross_targetToSourceUnit`).
  Substituting the printed positive expression into Eq. `(20)` negates Cash's boundary integrand
  in Eq. `(19)`, producing boundary integral `-1` instead of `+1` on the unit circle
  `circleMap 0 1` at `w = 0`, as witnessed by `bdwPrintedSmallAngleIntegrand_witness` (see
  `README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter Metric
open scoped Topology Real

namespace Papers.arxiv_2010_05978

/-- Standard Euclidean dot product on $\mathbb{R}^3$. -/
def vec3Dot (a b : ℝ × ℝ × ℝ) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

theorem vec3Dot_def (a b : ℝ × ℝ × ℝ) :
    vec3Dot a b = a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 := by rfl

@[simp, grind =] theorem vec3Dot_apply (a b : ℝ × ℝ × ℝ) :
    vec3Dot a b = a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 := by rfl

/-- Standard right-handed 3D cross product on $\mathbb{R}^3$. -/
def vec3Cross (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

theorem vec3Cross_def (a b : ℝ × ℝ × ℝ) :
    vec3Cross a b =
      (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1) :=
  by rfl

@[simp, grind =] theorem vec3Cross_apply (a b : ℝ × ℝ × ℝ) :
    vec3Cross a b =
      (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1) :=
  by rfl

/-- Unit vector $\hat{\bm{\rho}} = (r_x, r_y, -z)/\rho$ pointing from target $(\xi, \eta, z)$ to
aperture source $(x, y, 0)$, where $\rho = \sqrt{r^2 + z^2}$ (Appendix A.1, lines 1443–1446). -/
def targetToSourceUnit (r : ℂ) (z : ℝ) : ℝ × ℝ × ℝ :=
  let ρ := Real.sqrt (Complex.normSq r + z ^ 2)
  (r.re / ρ, r.im / ρ, -z / ρ)

theorem targetToSourceUnit_def (r : ℂ) (z : ℝ) :
    targetToSourceUnit r z =
      let ρ := Real.sqrt (Complex.normSq r + z ^ 2); (r.re / ρ, r.im / ρ, -z / ρ) := by rfl

@[simp, grind =] theorem targetToSourceUnit_apply (r : ℂ) (z : ℝ) :
    targetToSourceUnit r z =
      let ρ := Real.sqrt (Complex.normSq r + z ^ 2); (r.re / ρ, r.im / ρ, -z / ρ) := by rfl

/-- Planar normal incident wave direction $\mathbf{p} = (0, 0, 1)$ (line 1448). -/
def incidentDirVec : ℝ × ℝ × ℝ := (0, 0, 1)

theorem incidentDirVec_def : incidentDirVec = (0, 0, 1) := by rfl
@[simp, grind =] theorem incidentDirVec_apply : incidentDirVec = (0, 0, 1) := by rfl

/-- Planar aperture tangent vector $d\mathbf{s} = (ds_x, ds_y, 0)$ embedded in $\mathbb{R}^3$. -/
def tangentVec3 (ds : ℂ) : ℝ × ℝ × ℝ := (ds.re, ds.im, 0)

theorem tangentVec3_def (ds : ℂ) : tangentVec3 ds = (ds.re, ds.im, 0) := by rfl
@[simp, grind =] theorem tangentVec3_apply (ds : ℂ) : tangentVec3 ds = (ds.re, ds.im, 0) := by rfl

/-- Miyamoto–Wolf boundary diffraction wave (BDW) edge integrand for normal planar unit incidence
$u \equiv 1$, $\mathbf{p} = (0, 0, 1)$, after factoring out $e^{2\pi i z/\lambda}$ (Appendix A.1,
Eq. `(20)`):
$\frac{1}{4\pi} e^{\frac{2\pi i}{\lambda}(\rho - z)} \frac{1}{\rho}
\frac{\hat{\bm{\rho}}\times \mathbf{p} \cdot d\mathbf{s}}{1 + \hat{\bm{\rho}}\cdot \mathbf{p}}$. -/
def bdwIntegrand (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) : ℂ :=
  let r := γ t - w
  let ρ := Real.sqrt (Complex.normSq r + z ^ 2)
  let ρHat := targetToSourceUnit r z
  let ds := tangentVec3 (deriv γ t)
  (1 / (4 * Real.pi : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * ((ρ - z : ℝ) : ℂ) / (lam : ℂ)) *
    (((vec3Dot (vec3Cross ρHat incidentDirVec) ds /
      (ρ * (1 + vec3Dot ρHat incidentDirVec)) : ℝ) : ℂ))

theorem bdwIntegrand_def (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    bdwIntegrand lam z w γ t =
      let r := γ t - w
      let ρ := Real.sqrt (Complex.normSq r + z ^ 2)
      let ρHat := targetToSourceUnit r z
      let ds := tangentVec3 (deriv γ t)
      (1 / (4 * Real.pi : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((ρ - z : ℝ) : ℂ) / (lam : ℂ)) *
        (((vec3Dot (vec3Cross ρHat incidentDirVec) ds /
          (ρ * (1 + vec3Dot ρHat incidentDirVec)) : ℝ) : ℂ)) := by rfl

@[simp, grind =] theorem bdwIntegrand_apply (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    bdwIntegrand lam z w γ t =
      let r := γ t - w
      let ρ := Real.sqrt (Complex.normSq r + z ^ 2)
      let ρHat := targetToSourceUnit r z
      let ds := tangentVec3 (deriv γ t)
      (1 / (4 * Real.pi : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((ρ - z : ℝ) : ℂ) / (lam : ℂ)) *
        (((vec3Dot (vec3Cross ρHat incidentDirVec) ds /
          (ρ * (1 + vec3Dot ρHat incidentDirVec)) : ℝ) : ℂ)) := by rfl

/-- Miyamoto–Wolf boundary diffraction wave (BDW) line integral along $\gamma$ over $[a, b]$. -/
def bdwLineIntegral (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) : ℂ :=
  ∫ t in a..b, bdwIntegrand lam z w γ t

theorem bdwLineIntegral_def (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    bdwLineIntegral lam z γ a b w = ∫ t in a..b, bdwIntegrand lam z w γ t := by rfl

@[simp, grind =] theorem bdwLineIntegral_apply (lam z : ℝ) (γ : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    bdwLineIntegral lam z γ a b w = ∫ t in a..b, bdwIntegrand lam z w γ t := by rfl

/-- Exact 3D vector triple-product identity for target-to-source unit vector
$\hat{\bm{\rho}} = (\mathbf{r}, -z)/\rho$ and $\mathbf{p} = (0, 0, 1)$:
$\hat{\bm{\rho}} \times \mathbf{p} \cdot d\mathbf{s} = -(\mathbf{r} \times d\mathbf{s}) / \rho$. -/
theorem vec3Dot_vec3Cross_targetToSourceUnit (r ds : ℂ) (z : ℝ) :
    let ρ := Real.sqrt (Complex.normSq r + z ^ 2)
    vec3Dot (vec3Cross (targetToSourceUnit r z) incidentDirVec) (tangentVec3 ds) =
      -((r.re * ds.im - r.im * ds.re) / ρ) := by
  simp only [vec3Dot_apply, vec3Cross_apply, targetToSourceUnit_apply, incidentDirVec_apply,
    tangentVec3_apply]
  ring

/-- **Exact BDW geometric factor identity** (Appendix A.1, Eq. `(20)`): for $z > 0$ and $r \ne 0$,
$\frac{1}{4\pi}\frac{\hat{\bm{\rho}} \times \mathbf{p} \cdot d\mathbf{s}}
{\rho(1 + \hat{\bm{\rho}}\cdot \mathbf{p})} =
\frac{-1}{4\pi}\left(1 + \frac{z}{\rho}\right)\frac{\mathbf{r}\times d\mathbf{s}}{r^2}$. -/
theorem bdwGeometricFactor_eq {z : ℝ} (hz : 0 < z) {r : ℂ} (hr : r ≠ 0) (ds : ℂ) :
    let ρ := Real.sqrt (Complex.normSq r + z ^ 2)
    let ρHat := targetToSourceUnit r z
    (1 / (4 * Real.pi)) *
        (vec3Dot (vec3Cross ρHat incidentDirVec) (tangentVec3 ds) /
          (ρ * (1 + vec3Dot ρHat incidentDirVec))) =
      (-1 / (4 * Real.pi)) * (1 + z / ρ) *
        ((r.re * ds.im - r.im * ds.re) / Complex.normSq r) := by
  intro ρ ρHat
  have hr2_pos : 0 < Complex.normSq r := Complex.normSq_pos.mpr hr
  have hρsq : ρ ^ 2 = Complex.normSq r + z ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρz : z < ρ := by
    have : z ^ 2 < ρ ^ 2 := by linarith
    nlinarith
  have hsub_pos : 0 < ρ - z := by linarith
  have hdot : vec3Dot ρHat incidentDirVec = -z / ρ := by
    dsimp [ρHat, ρ]
    simp [targetToSourceUnit_apply, incidentDirVec_apply]
  have hcross : vec3Dot (vec3Cross ρHat incidentDirVec) (tangentVec3 ds) =
      -((r.re * ds.im - r.im * ds.re) / ρ) :=
    vec3Dot_vec3Cross_targetToSourceUnit r ds z
  rw [hcross, hdot]
  have hden : ρ * (1 + -z / ρ) = ρ - z := by
    field_simp [hρ_pos.ne']; ring
  rw [hden]
  have hdiff_mul : (ρ - z) * (ρ + z) = Complex.normSq r := by linarith [hρsq]
  field_simp [hρ_pos.ne', hsub_pos.ne', hr2_pos.ne']
  calc -((r.re * ds.im - r.im * ds.re) * Complex.normSq r)
      = -((r.re * ds.im - r.im * ds.re) * ((ρ - z) * (ρ + z))) := by rw [hdiff_mul]
    _ = -((r.re * ds.im - r.im * ds.re) * (ρ - z) * (ρ + z)) := by ring

/-- Exact multiplicative relationship between `bdwIntegrand` and `cashBoundaryIntegrand` for
$z > 0$ and $\gamma(t) \ne w$. -/
theorem bdwIntegrand_eq_factor_mul_cash {lam z : ℝ} (hz : 0 < z) {w : ℂ} {γ : ℝ → ℂ} {t : ℝ}
    (ht : γ t ≠ w) :
    let r := γ t - w
    let ρ := Real.sqrt (Complex.normSq r + z ^ 2)
    bdwIntegrand lam z w γ t =
      (((1 + z / ρ) / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          (((2 * Real.pi / lam * (ρ - z) -
            Real.pi * Complex.normSq r / (lam * z) : ℝ) : ℂ))) *
        cashBoundaryIntegrand lam z w γ t := by
  intro r ρ
  have hr : r ≠ 0 := sub_ne_zero.mpr ht
  have hgeom := bdwGeometricFactor_eq hz hr (deriv γ t)
  simp only [bdwIntegrand_apply, cashBoundaryIntegrand_apply, fresnelKernel_def]
  have hgeomC : (((1 / (4 * Real.pi)) *
      (vec3Dot (vec3Cross (targetToSourceUnit r z) incidentDirVec) (tangentVec3 (deriv γ t)) /
        (ρ * (1 + vec3Dot (targetToSourceUnit r z) incidentDirVec))) : ℝ) : ℂ) =
      (((1 + z / ρ) / 2 : ℝ) : ℂ) * ((-1 / (2 * Real.pi : ℂ)) *
        ((((r.re * (deriv γ t).im - r.im * (deriv γ t).re : ℝ) : ℂ) /
          (Complex.normSq r : ℂ)))) := by
    have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hgeom
    push_cast at hcast ⊢
    rw [hcast]
    ring
  have hnsq_rev : (Complex.normSq (w - γ t) : ℂ) = (Complex.normSq r : ℂ) := by
    rw [Complex.normSq_eq_norm_sq, norm_sub_rev, ← Complex.normSq_eq_norm_sq]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((ρ - z : ℝ) : ℂ) / (lam : ℂ)) =
      Complex.exp (Complex.I *
        (((2 * Real.pi / lam * (ρ - z) - Real.pi * Complex.normSq r / (lam * z) : ℝ) : ℂ))) *
      Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (Complex.normSq r : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change (1 / (4 * Real.pi : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((ρ - z : ℝ) : ℂ) / (lam : ℂ)) *
        (((vec3Dot (vec3Cross (targetToSourceUnit r z) incidentDirVec) (tangentVec3 (deriv γ t)) /
          (ρ * (1 + vec3Dot (targetToSourceUnit r z) incidentDirVec)) : ℝ) : ℂ)) = _
  calc (1 / (4 * Real.pi : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((ρ - z : ℝ) : ℂ) / (lam : ℂ)) *
        (((vec3Dot (vec3Cross (targetToSourceUnit r z) incidentDirVec) (tangentVec3 (deriv γ t)) /
          (ρ * (1 + vec3Dot (targetToSourceUnit r z) incidentDirVec)) : ℝ) : ℂ))
      = Complex.exp (2 * Real.pi * Complex.I * ((ρ - z : ℝ) : ℂ) / (lam : ℂ)) *
          (((1 / (4 * Real.pi)) *
            (vec3Dot (vec3Cross (targetToSourceUnit r z) incidentDirVec) (tangentVec3 (deriv γ t)) /
              (ρ * (1 + vec3Dot (targetToSourceUnit r z) incidentDirVec))) : ℝ) : ℂ) := by
        push_cast; ring
    _ = (Complex.exp (Complex.I *
          (((2 * Real.pi / lam * (ρ - z) - Real.pi * Complex.normSq r / (lam * z) : ℝ) : ℂ))) *
        Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (Complex.normSq r : ℂ))) *
        ((((1 + z / ρ) / 2 : ℝ) : ℂ) * ((-1 / (2 * Real.pi : ℂ)) *
          ((((r.re * (deriv γ t).im - r.im * (deriv γ t).re : ℝ) : ℂ) /
            (Complex.normSq r : ℂ))))) := by rw [hexp, hgeomC]
    _ = (((1 + z / ρ) / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (((2 * Real.pi / lam * (ρ - z) -
              Real.pi * Complex.normSq r / (lam * z) : ℝ) : ℂ))) *
          ((-1 / (2 * Real.pi : ℂ)) *
            Complex.exp (Complex.I * Real.pi / ((lam : ℂ) * z) * (Complex.normSq (w - γ t) : ℂ)) *
            ((((r.re * (deriv γ t).im - r.im * (deriv γ t).re : ℝ) : ℂ) /
              (Complex.normSq r : ℂ)))) := by
        rw [hnsq_rev]; ring

private lemma norm_cexp_real_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) (1 * Complex.I) t :=
      ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
    simpa using h1.cexp
  have hcont : Continuous (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I) * Complex.I) := by
    fun_prop
  have hftc : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ∫ s in (0 : ℝ)..θ, Complex.exp ((s : ℂ) * Complex.I) * Complex.I := by
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)).symm
  rw [hftc]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) θ,
      ‖Complex.exp ((s : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := by
    intro s _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- **Quantitative BDW-to-Cash Fresnel asymptotic bound** (Appendix A.1, lines 1449–1457): for
$\lambda > 0$, $z > 0$, and $r = \|\gamma(t) - w\| > 0$,
$\|\mathrm{bdwIntegrand}(t) - \mathrm{cashBoundaryIntegrand}(t)\| \le
\left(\frac{\pi r^4}{4\lambda z^3} + \frac{r^2}{4z^2}\right)
\|\mathrm{cashBoundaryIntegrand}(t)\|$. -/
theorem norm_bdwIntegrand_sub_cashBoundaryIntegrand_le {lam z : ℝ} (hlam : 0 < lam) (hz : 0 < z)
    {w : ℂ} {γ : ℝ → ℂ} {t : ℝ} (ht : γ t ≠ w) :
    let r := ‖γ t - w‖
    ‖bdwIntegrand lam z w γ t - cashBoundaryIntegrand lam z w γ t‖ ≤
      (Real.pi * r ^ 4 / (4 * lam * z ^ 3) + r ^ 2 / (4 * z ^ 2)) *
        ‖cashBoundaryIntegrand lam z w γ t‖ := by
  intro r
  have hnsq : Complex.normSq (γ t - w) = r ^ 2 := Complex.normSq_eq_norm_sq (γ t - w)
  set ρ := Real.sqrt (Complex.normSq (γ t - w) + z ^ 2)
  have hρ_def : ρ = Real.sqrt (r ^ 2 + z ^ 2) := by simp [ρ, hnsq]
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by rw [hnsq]; positivity)
  have hρsq : ρ ^ 2 = r ^ 2 + z ^ 2 := by rw [hρ_def]; exact Real.sq_sqrt (by positivity)
  have hρz : z ≤ ρ := by
    have : z ^ 2 ≤ ρ ^ 2 := by linarith [sq_nonneg r]
    nlinarith
  set α : ℝ := (1 + z / ρ) / 2
  set Δφ : ℝ := 2 * Real.pi / lam * (ρ - z) - Real.pi * Complex.normSq (γ t - w) / (lam * z)
  have hfac := bdwIntegrand_eq_factor_mul_cash (lam := lam) hz (γ := γ) (t := t) ht
  have hdiff : bdwIntegrand lam z w γ t - cashBoundaryIntegrand lam z w γ t =
      ((α : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ)) - 1) * cashBoundaryIntegrand lam z w γ t := by
    rw [hfac]; ring
  rw [hdiff, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hsplit : (α : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ)) - 1 =
      (α : ℂ) * (Complex.exp (Complex.I * (Δφ : ℂ)) - 1) + ((α - 1 : ℝ) : ℂ) := by
    push_cast; ring
  have hα_nonneg : 0 ≤ α := by dsimp [α]; positivity
  have hα_le_one : α ≤ 1 := by
    dsimp [α]
    have : z / ρ ≤ 1 := (div_le_one hρ_pos).mpr hρz
    linarith
  have hα_sub : |α - 1| ≤ r ^ 2 / (4 * z ^ 2) := by
    have hneg : α - 1 = -(r ^ 2 / (2 * ρ * (ρ + z))) := by
      have h1 : α - 1 = -(ρ - z) / (2 * ρ) := by
        dsimp [α]; field_simp [hρ_pos.ne']; ring
      have h2 : (ρ - z) * (ρ + z) = r ^ 2 := by linarith [hρsq]
      rw [h1]
      field_simp [hρ_pos.ne', (by linarith : ρ + z ≠ 0)]
      linarith
    rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
    have hden : 4 * z ^ 2 ≤ 2 * ρ * (ρ + z) := by nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) hden
  have hexp_sub : ‖Complex.exp (Complex.I * (Δφ : ℂ)) - 1‖ ≤ |Δφ| := by
    rw [mul_comm Complex.I]
    exact norm_cexp_real_mul_I_sub_one_le Δφ
  have hΔφ_le : |Δφ| ≤ Real.pi * r ^ 4 / (4 * lam * z ^ 3) := by
    have hb := (fresnelPhaseError_bound hlam hz (r := r)).2
    simpa [Δφ, hρ_def, hnsq] using hb
  calc ‖(α : ℂ) * Complex.exp (Complex.I * (Δφ : ℂ)) - 1‖
      = ‖(α : ℂ) * (Complex.exp (Complex.I * (Δφ : ℂ)) - 1) + ((α - 1 : ℝ) : ℂ)‖ := by rw [hsplit]
    _ ≤ ‖(α : ℂ) * (Complex.exp (Complex.I * (Δφ : ℂ)) - 1)‖ + ‖((α - 1 : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = |α| * ‖Complex.exp (Complex.I * (Δφ : ℂ)) - 1‖ + |α - 1| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 * |Δφ| + r ^ 2 / (4 * z ^ 2) := by
        rw [abs_of_nonneg hα_nonneg]
        gcongr
    _ ≤ Real.pi * r ^ 4 / (4 * lam * z ^ 3) + r ^ 2 / (4 * z ^ 2) := by linarith

private lemma intervalIntegrable_cashBoundaryIntegrand (lam z : ℝ) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) {w : ℂ} (hw : w ∉ γ '' Set.uIcc a b) :
    IntervalIntegrable (cashBoundaryIntegrand lam z w γ) volume a b := by
  have hoff : ∀ t ∈ Set.uIcc a b, γ t ≠ w := fun t ht htw ↦ hw ⟨t, ht, htw⟩
  have hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hre_d : IntervalIntegrable (fun t ↦ (deriv γ t).re) volume a b :=
    ⟨Complex.reCLM.integrable_comp hderiv_int.1, Complex.reCLM.integrable_comp hderiv_int.2⟩
  have him_d : IntervalIntegrable (fun t ↦ (deriv γ t).im) volume a b :=
    ⟨Complex.imCLM.integrable_comp hderiv_int.1, Complex.imCLM.integrable_comp hderiv_int.2⟩
  have hcr1 : ContinuousOn (fun t ↦ (γ t - w).re) (Set.uIcc a b) :=
    Complex.continuous_re.comp_continuousOn (hγ.continuousOn.sub continuousOn_const)
  have hcr2 : ContinuousOn (fun t ↦ (γ t - w).im) (Set.uIcc a b) :=
    Complex.continuous_im.comp_continuousOn (hγ.continuousOn.sub continuousOn_const)
  have hcross_real : IntervalIntegrable
      (fun t ↦ (γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re) volume a b :=
    (him_d.continuousOn_mul hcr1).sub (hre_d.continuousOn_mul hcr2)
  have hcross_int : IntervalIntegrable
      (fun t ↦ (((γ t - w).re * (deriv γ t).im - (γ t - w).im * (deriv γ t).re : ℝ) : ℂ))
      volume a b :=
    ⟨Complex.ofRealCLM.integrable_comp hcross_real.1,
      Complex.ofRealCLM.integrable_comp hcross_real.2⟩
  have hpref_cont : ContinuousOn (fun t ↦ (-1 / (2 * Real.pi : ℂ)) * fresnelKernel lam z w (γ t) /
      (Complex.normSq (γ t - w) : ℂ)) (Set.uIcc a b) := by
    have hk_cont : ContinuousOn (fun t ↦ fresnelKernel lam z w (γ t)) (Set.uIcc a b) :=
      ((continuous_fresnelKernel lam z).comp
        (continuous_const.prodMk continuous_id)).comp_continuousOn hγ.continuousOn
    have hnsq_cont : ContinuousOn (fun t ↦ (Complex.normSq (γ t - w) : ℂ)) (Set.uIcc a b) :=
      (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp
        (continuous_id.sub continuous_const))).comp_continuousOn hγ.continuousOn
    refine (continuousOn_const.mul hk_cont).div hnsq_cont fun t ht ↦ ?_
    exact Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (sub_ne_zero.mpr (hoff t ht))).ne'
  have hmul := hcross_int.continuousOn_mul hpref_cont
  exact ⟨hmul.1.congr_fun (fun t _ ↦ by simp only [cashBoundaryIntegrand_apply]; ring)
      measurableSet_Ioc,
    hmul.2.congr_fun (fun t _ ↦ by simp only [cashBoundaryIntegrand_apply]; ring)
      measurableSet_Ioc⟩

private lemma intervalIntegrable_bdwIntegrand {lam z : ℝ} (hz : 0 < z) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) {w : ℂ} (hw : w ∉ γ '' Set.uIcc a b) :
    IntervalIntegrable (bdwIntegrand lam z w γ) volume a b := by
  have hoff : ∀ t ∈ Set.uIcc a b, γ t ≠ w := fun t ht htw ↦ hw ⟨t, ht, htw⟩
  have hcash := intervalIntegrable_cashBoundaryIntegrand lam z hγ hw
  let factor : ℂ → ℂ := fun u ↦
    let r := u - w
    let ρ := Real.sqrt (Complex.normSq r + z ^ 2)
    (((1 + z / ρ) / 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        (((2 * Real.pi / lam * (ρ - z) - Real.pi * Complex.normSq r / (lam * z) : ℝ) : ℂ)))
  have hρ_cont : Continuous (fun u : ℂ ↦ Real.sqrt (Complex.normSq (u - w) + z ^ 2)) :=
    (Complex.continuous_normSq.comp (continuous_id.sub continuous_const) |>.add
      continuous_const).sqrt
  have hρ_ne : ∀ u : ℂ, Real.sqrt (Complex.normSq (u - w) + z ^ 2) ≠ 0 := fun u ↦
    (Real.sqrt_pos.mpr (by linarith [Complex.normSq_nonneg (u - w), sq_pos_of_pos hz])).ne'
  have hfac_cont : Continuous factor := by
    have h1 : Continuous (fun u : ℂ ↦
        (((1 + z / Real.sqrt (Complex.normSq (u - w) + z ^ 2)) / 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_const.div hρ_cont hρ_ne)).div_const 2)
    have h2 : Continuous (fun u : ℂ ↦ Complex.exp (Complex.I *
        (((2 * Real.pi / lam * (Real.sqrt (Complex.normSq (u - w) + z ^ 2) - z) -
          Real.pi * Complex.normSq (u - w) / (lam * z) : ℝ) : ℂ)))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul (hρ_cont.sub continuous_const)).sub
          ((continuous_const.mul
            (Complex.continuous_normSq.comp (continuous_id.sub continuous_const))).div_const
            (lam * z)))))
    exact h1.mul h2
  have hfac_on : ContinuousOn (fun t ↦ factor (γ t)) (Set.uIcc a b) :=
    hfac_cont.comp_continuousOn hγ.continuousOn
  have hmul := hcash.continuousOn_mul hfac_on
  refine ⟨hmul.1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc,
    hmul.2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc⟩
  · exact (bdwIntegrand_eq_factor_mul_cash hz
      (hoff t (Set.mem_uIcc.mpr (Or.inl ⟨ht.1.le, ht.2⟩)))).symm
  · exact (bdwIntegrand_eq_factor_mul_cash hz
      (hoff t (Set.mem_uIcc.mpr (Or.inr ⟨ht.1.le, ht.2⟩)))).symm

/-- **Integrated BDW-to-Cash asymptotic bound** (Appendix A.1, lines 1449–1457): along any
absolutely continuous curve $\gamma$ on $[a, b]$ avoiding target $w$ with
$\|\gamma(t) - w\| \le R$,
$\|\mathrm{bdwLineIntegral} - \mathrm{cashLineIntegral}\| \le
\left(\frac{\pi R^4}{4\lambda z^3} + \frac{R^2}{4z^2}\right)
\int_a^b \|\mathrm{cashBoundaryIntegrand}(t)\|\,dt$. -/
theorem norm_bdwLineIntegral_sub_cashLineIntegral_le {lam z R : ℝ} (hlam : 0 < lam) (hz : 0 < z)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    {w : ℂ} (hw : w ∉ γ '' Set.uIcc a b) (hR : ∀ t ∈ Set.uIcc a b, ‖γ t - w‖ ≤ R) :
    ‖bdwLineIntegral lam z γ a b w - cashLineIntegral lam z γ a b w‖ ≤
      (Real.pi * R ^ 4 / (4 * lam * z ^ 3) + R ^ 2 / (4 * z ^ 2)) *
        ∫ t in a..b, ‖cashBoundaryIntegrand lam z w γ t‖ := by
  have hoff : ∀ t ∈ Set.uIcc a b, γ t ≠ w := fun t ht htw ↦ hw ⟨t, ht, htw⟩
  have hbdw_int := intervalIntegrable_bdwIntegrand (lam := lam) hz hγ hw
  have hcash_int := intervalIntegrable_cashBoundaryIntegrand lam z hγ hw
  have hdiff_int := hbdw_int.sub hcash_int
  have hnorm_sub : bdwLineIntegral lam z γ a b w - cashLineIntegral lam z γ a b w =
      ∫ t in a..b, (bdwIntegrand lam z w γ t - cashBoundaryIntegrand lam z w γ t) := by
    rw [bdwLineIntegral_apply, cashLineIntegral_apply,
      ← intervalIntegral.integral_sub hbdw_int hcash_int]
  rw [hnorm_sub]
  have hle1 : ‖∫ t in a..b, (bdwIntegrand lam z w γ t - cashBoundaryIntegrand lam z w γ t)‖ ≤
      ∫ t in a..b, ‖bdwIntegrand lam z w γ t - cashBoundaryIntegrand lam z w γ t‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have hle2 : (∫ t in a..b, ‖bdwIntegrand lam z w γ t - cashBoundaryIntegrand lam z w γ t‖) ≤
      ∫ t in a..b, (Real.pi * R ^ 4 / (4 * lam * z ^ 3) + R ^ 2 / (4 * z ^ 2)) *
        ‖cashBoundaryIntegrand lam z w γ t‖ := by
    refine intervalIntegral.integral_mono_on hab hdiff_int.norm (hcash_int.norm.const_mul _) ?_
    intro t ht
    have ht_uicc : t ∈ Set.uIcc a b := Set.uIcc_of_le hab ▸ ht
    have hpt := norm_bdwIntegrand_sub_cashBoundaryIntegrand_le hlam hz (hoff t ht_uicc)
    dsimp only at hpt
    have hrt_le : ‖γ t - w‖ ≤ R := hR t ht_uicc
    have hcoeff : Real.pi * ‖γ t - w‖ ^ 4 / (4 * lam * z ^ 3) + ‖γ t - w‖ ^ 2 / (4 * z ^ 2) ≤
        Real.pi * R ^ 4 / (4 * lam * z ^ 3) + R ^ 2 / (4 * z ^ 2) := by
      gcongr
    calc ‖bdwIntegrand lam z w γ t - cashBoundaryIntegrand lam z w γ t‖
        ≤ (Real.pi * ‖γ t - w‖ ^ 4 / (4 * lam * z ^ 3) + ‖γ t - w‖ ^ 2 / (4 * z ^ 2)) *
            ‖cashBoundaryIntegrand lam z w γ t‖ := hpt
      _ ≤ (Real.pi * R ^ 4 / (4 * lam * z ^ 3) + R ^ 2 / (4 * z ^ 2)) *
            ‖cashBoundaryIntegrand lam z w γ t‖ := by
          exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hle2
  exact hle1.trans hle2

/-- **BDW approximation bound for the full Fresnel diffraction potential** (Appendix A.1,
Eqs. `(19)`–`(20)`): for a positively oriented closed AC Jordan curve $\gamma$ on $[a, b]$ with
$\|\gamma(t) - w\| \le R$, adding `geometricShadow` to `bdwLineIntegral` matches
`fresnelPotential` up to the small-angle error `(π R^4 / (4 λ z^3) + R^2 / (4 z^2))` times
`∫_a^b ‖cashBoundaryIntegrand‖`. -/
theorem norm_bdwPotential_sub_fresnelPotential_le {lam z R : ℝ} (hlam : 0 < lam) (hz : 0 < z)
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Set.Ico a b))
    (hsign : TauCeti.Contour.jordanSign γ a b = 1) {w : ℂ} (hw : w ∉ γ '' Set.uIcc a b)
    (hR : ∀ t ∈ Set.uIcc a b, ‖γ t - w‖ ≤ R) :
    let Ω := TauCeti.filledHull (γ '' Set.uIcc a b) \ (γ '' Set.uIcc a b)
    ‖(bdwLineIntegral lam z γ a b w + geometricShadow Ω w) - fresnelPotential lam z Ω w‖ ≤
      (Real.pi * R ^ 4 / (4 * lam * z ^ 3) + R ^ 2 / (4 * z ^ 2)) *
        ∫ t in a..b, ‖cashBoundaryIntegrand lam z w γ t‖ := by
  intro Ω
  have hcash := fresnelPotential_eq_cashLineIntegral hlam.ne' hz.ne' hab hγ hclosed hinj hsign hw
  dsimp only at hcash
  rw [hcash, add_sub_add_right_eq_sub]
  exact norm_bdwLineIntegral_sub_cashLineIntegral_le hlam hz hab.le hγ hw hR

/-- The small-angle BDW integrand obtained by substituting the printed `paper_resub.tex:1452`
approximation $\hat{\bm{\rho}} \times \mathbf{p} \cdot d\mathbf{s} \approx
+(\mathbf{r} \times d\mathbf{s}) / z$ (with the missing minus sign) into Eq. `(20)`. -/
def bdwPrintedSmallAngleIntegrand (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) : ℂ :=
  let r := γ t - w
  let cross := r.re * (deriv γ t).im - r.im * (deriv γ t).re
  (1 / (4 * Real.pi : ℂ)) * fresnelKernel lam z w (γ t) *
    (((cross / z) / (z * (Complex.normSq r / (2 * z ^ 2))) : ℝ) : ℂ)

theorem bdwPrintedSmallAngleIntegrand_def (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    bdwPrintedSmallAngleIntegrand lam z w γ t =
      let r := γ t - w
      let cross := r.re * (deriv γ t).im - r.im * (deriv γ t).re
      (1 / (4 * Real.pi : ℂ)) * fresnelKernel lam z w (γ t) *
        (((cross / z) / (z * (Complex.normSq r / (2 * z ^ 2))) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem bdwPrintedSmallAngleIntegrand_apply (lam z : ℝ) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ) :
    bdwPrintedSmallAngleIntegrand lam z w γ t =
      let r := γ t - w
      let cross := r.re * (deriv γ t).im - r.im * (deriv γ t).re
      (1 / (4 * Real.pi : ℂ)) * fresnelKernel lam z w (γ t) *
        (((cross / z) / (z * (Complex.normSq r / (2 * z ^ 2))) : ℝ) : ℂ) := by rfl

/-- **Discrepancy counterexample witness for Appendix A.1, `paper_resub.tex:1452`**: using the
printed positive approximation $(\mathbf{r} \times d\mathbf{s})/z$ inside Eq. `(20)` negates Cash's
integrand (`bdwPrintedSmallAngleIntegrand = -cashBoundaryIntegrand`), so on the unit circle
`circleMap 0 1` at $w = 0$ with $\lambda = z = 1$ it yields boundary integral $-1$ instead of $+1$
(failing to match $\uap_{B_1(0)}(0) - \uap_{\mathrm{geom}}(0) = 2 - 1 = 1$). -/
theorem bdwPrintedSmallAngleIntegrand_witness :
    (∀ (lam : ℝ) {z : ℝ} (_ : z ≠ 0) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ),
      bdwPrintedSmallAngleIntegrand lam z w γ t = -cashBoundaryIntegrand lam z w γ t) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), bdwPrintedSmallAngleIntegrand 1 1 0 (circleMap 0 1) t) = -1 ∧
    cashLineIntegral 1 1 (circleMap 0 1) 0 (2 * Real.pi) 0 = 1 := by
  have hneg : ∀ (lam : ℝ) {z : ℝ} (_ : z ≠ 0) (w : ℂ) (γ : ℝ → ℂ) (t : ℝ),
      bdwPrintedSmallAngleIntegrand lam z w γ t = -cashBoundaryIntegrand lam z w γ t := by
    intro lam z hz w γ t
    simp only [bdwPrintedSmallAngleIntegrand_apply, cashBoundaryIntegrand_apply]
    set r := γ t - w
    set cross := r.re * (deriv γ t).im - r.im * (deriv γ t).re
    rw [show ((cross / z) / (z * (Complex.normSq r / (2 * z ^ 2))) : ℝ) =
      2 * (cross / Complex.normSq r) by field_simp [hz]]
    push_cast; ring
  have hcash : cashLineIntegral 1 1 (circleMap 0 1) 0 (2 * Real.pi) 0 = 1 := by
    rw [cashLineIntegral_apply, cashBoundaryIntegrand_circleMap_integral 1 1 0 zero_lt_one]
    simp only [Complex.ofReal_one, mul_one, one_pow]
    rw [show Complex.I * Real.pi / 1 = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
    norm_num
  have hbdw : (∫ t in (0 : ℝ)..(2 * Real.pi),
      bdwPrintedSmallAngleIntegrand 1 1 0 (circleMap 0 1) t) = -1 := by
    simp_rw [hneg 1 one_ne_zero]
    rw [intervalIntegral.integral_neg, ← cashLineIntegral_apply, hcash]
  exact ⟨hneg, hbdw, hcash⟩

end Papers.arxiv_2010_05978
