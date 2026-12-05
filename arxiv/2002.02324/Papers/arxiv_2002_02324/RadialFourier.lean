module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Gilad Reti, "Poisson summation
   formulas involving the sum-of-squares function", arXiv:2002.02324 (v2),
   https://arxiv.org/abs/2002.02324. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2002_02324.Defs
public import Papers.arxiv_2002_02324.HadamardRadial

import PaperLib.Analysis.Fourier.RadialBessel
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Radial Schwartz and Sphere-Surface Fourier Transforms in Odd Dimensions

This module formalizes Section 4 (and the radial Fourier corollaries entering Section 5) of
Nir Lev and Gilad Reti, *Poisson summation formulas involving the sum-of-squares function*
(`arXiv:2002.02324v2`, `main.tex`):

1. **Sphere surface measure $\mu_k$, Fourier transform $\widehat{\mu}_k$, radial profile $s_k$, and
   two-step recurrence**: orthogonal invariance of $\widehat{\mu}_k$, Bessel representation
   $\widehat{\mu}_k(\xi) = 2\pi |\xi|^{-(k-2)/2} J_{(k-2)/2}(2\pi |\xi|)$ for $k \ge 1$ and
   $\xi \ne 0$, concrete evaluations at $k = 1$ and $k = 3$, origin evaluation for odd $k$, and the
   dimension-shift recurrence
   $s_k(t) = (2\pi t^2)^{-1} ((k - 4) s_{k - 2}(t) - 2\pi s_{k - 4}(t))$ for all $k \ge 5$ and
   $t \ne 0$.
2. **Closed-form odd-dimensional sphere surface Fourier transform and Bessel polynomials**:
   imaginary-part representation via `Papers.arxiv_2002_02324.besselTheta` and explicit finite
   trigonometric sum
   $\widehat{\mu}_k(\xi) = \frac{2}{|\xi|^{k-2}} \sum_{j=0}^{(k-3)/2} \beta_{j,k} (2\pi |\xi|)^j
   \sin(2\pi |\xi| + \frac{\pi}{2} j)$ for odd $k \ge 3$ and $\xi \ne 0$.
3. **Fourier transform of radial Schwartz functions in odd dimensions**: polar spherical
   integration, the operators $A_k$ (`Papers.arxiv_2002_02324.radialFourierOpA`) and $B_k$
   (`Papers.arxiv_2002_02324.radialFourierOpB`), the $t^2$-multiplication map
   `Papers.arxiv_2002_02324.sqMulEvenSchwartz`, matching two-step recurrences and base cases
   $k = 1, 3$, and the explicit derivative expansion of $\widehat{F}_k(\xi)$ for odd $k \ge 3$ and
   $\xi \ne 0$.
4. **Origin value formula, Meyer's three-dimensional formula, and odd-part radial corollaries**:
   evaluation $\widehat{F}_k(0) = -\frac{\alpha_k}{2\pi} \widehat{f}^{(k-1)}(0)$ for odd $k \ge 3$,
   Meyer's $k = 3$ radial Fourier identity $\widehat{G}(\xi) = i \widehat{f}(|\xi|) / |\xi|$ for odd
   $f \in \mathcal{S}(\mathbb{R})$, and the explicit away-from-zero, origin, and compact-support
   formulas for `𝓕 (Papers.arxiv_2002_02324.oddPartRadialCLM k f)`.

## Main declarations

* **Sphere surface Fourier transform and radial profile**:
  `Papers.arxiv_2002_02324.sphereSurfaceMeasure`, `Papers.arxiv_2002_02324.sphereSurfaceFourier`,
  `Papers.arxiv_2002_02324.sphereSurfaceProfile`,
  `Papers.arxiv_2002_02324.sphereSurfaceFourier_eq_besselJ`,
  `Papers.arxiv_2002_02324.sphereSurfaceFourier_one`,
  `Papers.arxiv_2002_02324.sphereSurfaceProfile_one`,
  `Papers.arxiv_2002_02324.sphereSurfaceProfile_three`,
  `Papers.arxiv_2002_02324.sphereSurfaceProfile_even`,
  `Papers.arxiv_2002_02324.sphereSurfaceFourier_eq_profile`,
  `Papers.arxiv_2002_02324.sphereSurfaceProfile_eq_besselJ`,
  `Papers.arxiv_2002_02324.sphereSurfaceProfile_recurrence`,
  `Papers.arxiv_2002_02324.sphereSurfaceFourier_zero_odd`.
* **Closed-form odd-dimensional sphere surface Fourier transform**:
  `Papers.arxiv_2002_02324.sphereSurfaceFourier_eq_besselTheta_im`,
  `Papers.arxiv_2002_02324.sphereSurfaceProfile_odd_eq_sum`,
  `Papers.arxiv_2002_02324.sphereSurfaceFourier_odd_eq_sum`.
* **Radial Schwartz Fourier transform in odd dimensions**:
  `Papers.arxiv_2002_02324.fourier_radialSchwartzCLM_eq_integral_Ioi`,
  `Papers.arxiv_2002_02324.radialFourierOpA`, `Papers.arxiv_2002_02324.radialFourierOpB`,
  `Papers.arxiv_2002_02324.sqMulEvenSchwartz`,
  `Papers.arxiv_2002_02324.fourier_sqMulEvenSchwartz_apply`,
  `Papers.arxiv_2002_02324.radialFourierOpA_recurrence`,
  `Papers.arxiv_2002_02324.radialFourierOpB_recurrence`,
  `Papers.arxiv_2002_02324.radialFourierOpA_eq_radialFourierOpB`,
  `Papers.arxiv_2002_02324.fourier_radialSchwartzCLM_of_ne_zero`.
* **Origin value, Meyer's formula, and Section 5 odd-part corollaries**:
  `Papers.arxiv_2002_02324.fourier_radialSchwartzCLM_zero`,
  `Papers.arxiv_2002_02324.fourier_radialSchwartzCLM_three_of_odd`,
  `Papers.arxiv_2002_02324.fourier_oddPartRadialCLM_of_ne_zero`,
  `Papers.arxiv_2002_02324.fourier_oddPartRadialCLM_zero`,
  `Papers.arxiv_2002_02324.hasCompactSupport_fourier_oddPartRadialCLM`.

## Source correspondence

* `main.tex` (`arXiv:2002.02324v2`):
  * Lemma 4.2, Eq. (4.2): `Papers.arxiv_2002_02324.sphereSurfaceMeasure`,
    `Papers.arxiv_2002_02324.sphereSurfaceFourier`, `Papers.arxiv_2002_02324.sphereSurfaceProfile`,
    `Papers.arxiv_2002_02324.sphereSurfaceFourier_eq_besselJ`,
    `Papers.arxiv_2002_02324.sphereSurfaceFourier_one`,
    `Papers.arxiv_2002_02324.sphereSurfaceProfile_one`,
    `Papers.arxiv_2002_02324.sphereSurfaceProfile_three`,
    `Papers.arxiv_2002_02324.sphereSurfaceProfile_even`,
    `Papers.arxiv_2002_02324.sphereSurfaceFourier_eq_profile`,
    `Papers.arxiv_2002_02324.sphereSurfaceProfile_eq_besselJ`,
    `Papers.arxiv_2002_02324.sphereSurfaceProfile_recurrence`.
  * Theorem 4.1, Eqs. (4.1), (4.3)–(4.7):
    `Papers.arxiv_2002_02324.fourier_radialSchwartzCLM_eq_integral_Ioi`,
    `Papers.arxiv_2002_02324.radialFourierOpA`, `Papers.arxiv_2002_02324.radialFourierOpB`,
    `Papers.arxiv_2002_02324.sqMulEvenSchwartz`,
    `Papers.arxiv_2002_02324.fourier_sqMulEvenSchwartz_apply`,
    `Papers.arxiv_2002_02324.radialFourierOpA_recurrence`,
    `Papers.arxiv_2002_02324.radialFourierOpB_recurrence`,
    `Papers.arxiv_2002_02324.radialFourierOpA_eq_radialFourierOpB`,
    `Papers.arxiv_2002_02324.fourier_radialSchwartzCLM_of_ne_zero`.
  * Remark 4.3, Eq. (4.8):
    `Papers.arxiv_2002_02324.sphereSurfaceFourier_zero_odd`,
    `Papers.arxiv_2002_02324.fourier_radialSchwartzCLM_zero`.
  * Theorem 4.4, Eq. (4.9), Remark 4.6, Eq. (4.12):
    `Papers.arxiv_2002_02324.sphereSurfaceFourier_eq_besselTheta_im`,
    `Papers.arxiv_2002_02324.sphereSurfaceProfile_odd_eq_sum`,
    `Papers.arxiv_2002_02324.sphereSurfaceFourier_odd_eq_sum`.
  * Section 5.1 & 5.3 (Eqs. (5.3)–(5.4)):
    `Papers.arxiv_2002_02324.fourier_radialSchwartzCLM_three_of_odd`,
    `Papers.arxiv_2002_02324.fourier_oddPartRadialCLM_of_ne_zero`,
    `Papers.arxiv_2002_02324.fourier_oddPartRadialCLM_zero`,
    `Papers.arxiv_2002_02324.hasCompactSupport_fourier_oddPartRadialCLM`.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped FourierTransform InnerProductSpace Nat SchwartzMap Topology

namespace Papers.arxiv_2002_02324

/-! ### 1. Sphere Surface Measure, Fourier Transform, Radial Profile, and Recurrence -/

section SphereSurface

/-- The normalized $(k - 1)$-dimensional surface measure $\mu_k$ on the unit sphere in
$\mathbb{R}^k$, realized via `MeasureTheory.Measure.toSphere`. -/
def sphereSurfaceMeasure (k : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere

/-- Definitional unfolding of `sphereSurfaceMeasure`. -/
theorem sphereSurfaceMeasure_def (k : ℕ) :
    sphereSurfaceMeasure k = (volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere := by
  rw [sphereSurfaceMeasure]

/-- The $k$-dimensional Fourier transform
$\widehat{\mu}_k(\xi) = \int_{S^{k-1}} e^{-2\pi i \langle \xi, \omega \rangle} \, d\mu_k(\omega)$
of the unit-sphere surface measure $\mu_k$. -/
def sphereSurfaceFourier (k : ℕ) (ξ : EuclideanSpace ℝ (Fin k)) : ℂ :=
  ∫ ω, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
    (⟪ξ, (ω : EuclideanSpace ℝ (Fin k))⟫_ℝ : ℂ)) ∂(sphereSurfaceMeasure k)

/-- Definitional unfolding of `sphereSurfaceFourier`. -/
theorem sphereSurfaceFourier_def (k : ℕ) (ξ : EuclideanSpace ℝ (Fin k)) :
    sphereSurfaceFourier k ξ =
      ∫ ω, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (⟪ξ, (ω : EuclideanSpace ℝ (Fin k))⟫_ℝ : ℂ)) ∂(sphereSurfaceMeasure k) := by
  rw [sphereSurfaceFourier]

/-- The even one-dimensional radial profile $s_k : \mathbb{R} \to \mathbb{C}$ satisfying
$\widehat{\mu}_k(\xi) = s_k(|\xi|)$ for $k \ge 1$ (and identically $0$ when $k = 0$). -/
def sphereSurfaceProfile (k : ℕ) (t : ℝ) : ℂ :=
  if hk : 0 < k then sphereSurfaceFourier k (EuclideanSpace.single ⟨0, hk⟩ t) else 0

/-- Definitional unfolding of `sphereSurfaceProfile`. -/
theorem sphereSurfaceProfile_def (k : ℕ) (t : ℝ) :
    sphereSurfaceProfile k t =
      if hk : 0 < k then sphereSurfaceFourier k (EuclideanSpace.single ⟨0, hk⟩ t) else 0 := by
  rw [sphereSurfaceProfile]

/-- Full orthogonal invariance of `sphereSurfaceFourier k` under every linear isometric equivalence
of `EuclideanSpace ℝ (Fin k)`. -/
theorem sphereSurfaceFourier_linearIsometryEquiv {k : ℕ}
    (U : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (ξ : EuclideanSpace ℝ (Fin k)) :
    sphereSurfaceFourier k (U ξ) = sphereSurfaceFourier k ξ := by
  let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    Subtype.map U fun u hu ↦ by simpa using hu
  have hg_meas : Measurable g := U.continuous.measurable.subtype_map _
  have hmap : (sphereSurfaceMeasure k).map g = sphereSurfaceMeasure k := by
    rw [sphereSurfaceMeasure_def]
    have h1 := U.map_toSphere (volume : Measure (EuclideanSpace ℝ (Fin k)))
    simpa only [g, U.measurePreserving.map_eq] using h1
  rw [sphereSurfaceFourier_def, sphereSurfaceFourier_def]
  conv_lhs => rw [← hmap]
  rw [integral_map hg_meas.aemeasurable (by fun_prop)]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only [g, Subtype.map]; rw [U.inner_map_map])

@[simp]
theorem sphereSurfaceFourier_neg (k : ℕ) (ξ : EuclideanSpace ℝ (Fin k)) :
    sphereSurfaceFourier k (-ξ) = sphereSurfaceFourier k ξ :=
  sphereSurfaceFourier_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ) ξ

/-- The radial profile $s_k$ (`sphereSurfaceProfile k`) is an even function on $\mathbb{R}$. -/
theorem sphereSurfaceProfile_even (k : ℕ) : Function.Even (sphereSurfaceProfile k) := fun t ↦ by
  rw [sphereSurfaceProfile_def, sphereSurfaceProfile_def]
  split_ifs with hk
  · have hneg : EuclideanSpace.single ⟨0, hk⟩ (-t) =
        -(EuclideanSpace.single ⟨0, hk⟩ t : EuclideanSpace ℝ (Fin k)) := by
      ext i; by_cases hi : i = ⟨0, hk⟩ <;> simp [hi]
    rw [hneg, sphereSurfaceFourier_neg]
  · rfl

@[simp, grind =]
theorem sphereSurfaceProfile_neg (k : ℕ) (t : ℝ) :
    sphereSurfaceProfile k (-t) = sphereSurfaceProfile k t :=
  sphereSurfaceProfile_even k t

@[simp, grind =]
theorem sphereSurfaceProfile_abs (k : ℕ) (t : ℝ) :
    sphereSurfaceProfile k |t| = sphereSurfaceProfile k t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, sphereSurfaceProfile_neg]

/-- For every dimension $k$ and frequency $\xi \in \mathbb{R}^k$,
$\widehat{\mu}_k(\xi) = s_k(|\xi|)$. -/
theorem sphereSurfaceFourier_eq_profile (k : ℕ) (ξ : EuclideanSpace ℝ (Fin k)) :
    sphereSurfaceFourier k ξ = sphereSurfaceProfile k ‖ξ‖ := by
  rw [sphereSurfaceProfile_def]
  split_ifs with hk
  · let v : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk⟩ ‖ξ‖
    have hv_norm : ‖v‖ = ‖ξ‖ := by simp [v, PiLp.norm_single]
    let U : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
      Submodule.reflection (ℝ ∙ (v - ξ))ᗮ
    have hUv : U v = ξ := Submodule.reflection_sub hv_norm
    conv_lhs => rw [← hUv]
    exact sphereSurfaceFourier_linearIsometryEquiv U v
  · have hk0 : k = 0 := by omega
    subst hk0
    have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun x ↦ by simpa [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0] using x.2⟩
    rw [sphereSurfaceFourier_def, integral_of_isEmpty]

/-- Continuity of `sphereSurfaceFourier k` on `EuclideanSpace ℝ (Fin k)`. -/
theorem continuous_sphereSurfaceFourier (k : ℕ) : Continuous (sphereSurfaceFourier k) := by
  have : IsFiniteMeasure (sphereSurfaceMeasure k) := by
    rw [sphereSurfaceMeasure_def]; infer_instance
  have hfun : sphereSurfaceFourier k = fun ξ ↦
      ∫ ω, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (⟪ξ, (ω : EuclideanSpace ℝ (Fin k))⟫_ℝ : ℂ)) ∂(sphereSurfaceMeasure k) :=
    funext (sphereSurfaceFourier_def k)
  rw [hfun]
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) (fun ξ ↦ by fun_prop)
    (fun ξ ↦ Eventually.of_forall fun ω ↦ ?_) (integrable_const 1)
    (Eventually.of_forall fun ω ↦ by fun_prop)
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, (ω : EuclideanSpace ℝ (Fin k))⟫_ℝ : ℂ) =
      ((-2 * Real.pi * ⟪ξ, (ω : EuclideanSpace ℝ (Fin k))⟫_ℝ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Continuity of `sphereSurfaceProfile k` on `ℝ`. -/
theorem continuous_sphereSurfaceProfile (k : ℕ) : Continuous (sphereSurfaceProfile k) := by
  have hfun : sphereSurfaceProfile k = fun t ↦
      if hk : 0 < k then sphereSurfaceFourier k (EuclideanSpace.single ⟨0, hk⟩ t) else 0 :=
    funext (sphereSurfaceProfile_def k)
  rw [hfun]
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceDIte]
    have hcont : Continuous fun t : ℝ ↦
        (EuclideanSpace.single ⟨0, hk⟩ t : EuclideanSpace ℝ (Fin k)) := by
      have heq : (fun t : ℝ ↦ (EuclideanSpace.single ⟨0, hk⟩ t : EuclideanSpace ℝ (Fin k))) =
          fun t : ℝ ↦ t • (EuclideanSpace.single ⟨0, hk⟩ (1 : ℝ)) := by
        ext t i; by_cases hi : i = ⟨0, hk⟩ <;> simp [hi]
      rw [heq]
      exact continuous_id.smul continuous_const
    exact (continuous_sphereSurfaceFourier k).comp hcont
  · simp only [hk, ↓reduceDIte]
    exact continuous_const

/-- Uniform bound $|\widehat{\mu}_k(\xi)| \le \mu_k(S^{k-1})$ for all $\xi \in \mathbb{R}^k$. -/
theorem norm_sphereSurfaceFourier_le (k : ℕ) (ξ : EuclideanSpace ℝ (Fin k)) :
    ‖sphereSurfaceFourier k ξ‖ ≤ (sphereSurfaceMeasure k Set.univ).toReal := by
  have : IsFiniteMeasure (sphereSurfaceMeasure k) := by
    rw [sphereSurfaceMeasure_def]; infer_instance
  rw [sphereSurfaceFourier_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  have h1 : (∫ ω, ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (⟪ξ, (ω : EuclideanSpace ℝ (Fin k))⟫_ℝ : ℂ))‖ ∂(sphereSurfaceMeasure k)) =
      ∫ _, (1 : ℝ) ∂(sphereSurfaceMeasure k) :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, (ω : EuclideanSpace ℝ (Fin k))⟫_ℝ : ℂ) =
          ((-2 * Real.pi * ⟪ξ, (ω : EuclideanSpace ℝ (Fin k))⟫_ℝ : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  rw [h1]
  simp [Measure.real]

/-- Uniform bound $|s_k(t)| \le \mu_k(S^{k-1})$ for all $t \in \mathbb{R}$. -/
theorem norm_sphereSurfaceProfile_le (k : ℕ) (t : ℝ) :
    ‖sphereSurfaceProfile k t‖ ≤ (sphereSurfaceMeasure k Set.univ).toReal := by
  rw [sphereSurfaceProfile_def]
  split_ifs with hk
  · exact norm_sphereSurfaceFourier_le k _
  · rw [norm_zero]; exact ENNReal.toReal_nonneg

/-- At the origin, `sphereSurfaceFourier k 0` equals the total surface area of the unit sphere in
$\mathbb{R}^k$. -/
theorem sphereSurfaceFourier_zero_eq_toReal_univ (k : ℕ) :
    sphereSurfaceFourier k 0 = ((sphereSurfaceMeasure k Set.univ).toReal : ℂ) := by
  have : IsFiniteMeasure (sphereSurfaceMeasure k) := by
    rw [sphereSurfaceMeasure_def]; infer_instance
  rw [sphereSurfaceFourier_def]
  simp [Measure.real]

/-- For every odd dimension $k$, the origin value $\widehat{\mu}_k(0)$ equals the unit-sphere
surface area $\frac{2(2\pi)^{(k-1)/2}}{(k-2)!!}$. -/
theorem sphereSurfaceFourier_zero_odd {k : ℕ} (hk_odd : Odd k) :
    sphereSurfaceFourier k 0 =
      ((2 * (2 * Real.pi) ^ ((k - 1) / 2) / ((k - 2)‼ : ℝ) : ℝ) : ℂ) := by
  have hk_pos : 0 < k := hk_odd.pos
  rw [sphereSurfaceFourier_zero_eq_toReal_univ, sphereSurfaceMeasure_def,
    TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  have hgam_pos : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨m, rfl⟩ := hk_odd
  congr 1
  have hdiv : (((2 * m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 / 2 := by push_cast; ring
  have hpi_pow : Real.pi ^ ((m : ℝ) + 1 / 2) = Real.pi ^ m * Real.sqrt Real.pi := by
    rw [Real.rpow_add Real.pi_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hfac : (2 * m).factorial = 2 ^ m * m.factorial * (2 * m - 1)‼ := by
    rcases m with _ | n
    · simp
    · have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
      rw [show (2 * n + 1) + 1 = 2 * (n + 1) by omega, Nat.doubleFactorial_two_mul] at h1
      simpa [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] using h1
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hgam : Real.Gamma ((m : ℝ) + 1 / 2) =
      ((2 * m - 1)‼ : ℝ) * Real.sqrt Real.pi / (2 : ℝ) ^ m := by
    rw [Real.Gamma_nat_add_half_eq_factorial m, hfac]
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
      rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
    push_cast; rw [h4]; field_simp [hmf, h2m]
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hdf : ((2 * m - 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  rw [hdiv, hpi_pow, hgam, show (2 * m + 1 - 1) / 2 = m by omega,
    show 2 * m + 1 - 2 = 2 * m - 1 by omega]
  field_simp [hsqrt_pi, hdf, h2m]
  rw [mul_pow]; ring

private lemma integral_sphereSurfaceMeasure_one
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → ℂ) (hh : Continuous h) :
    ∫ ω, h ω ∂(sphereSurfaceMeasure 1) =
      h ⟨EuclideanSpace.single 0 1, by simp⟩ + h ⟨-EuclideanSpace.single 0 1, by simp⟩ := by
  let uPos : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let uNeg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hne : uPos ≠ uNeg := fun heq ↦ by
    have h0 := congrArg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ u.1 0) heq
    simp [uPos, uNeg] at h0
    linarith
  have huniv : (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)) =
      {uPos} ∪ {uNeg} := by
    ext ω
    simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]
    have hnorm : |(ω : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
      have h1 : ‖(ω : EuclideanSpace ℝ (Fin 1))‖ = 1 := norm_eq_of_mem_sphere ω
      have h2 : ‖(ω : EuclideanSpace ℝ (Fin 1))‖ = |(ω : EuclideanSpace ℝ (Fin 1)) 0| := by
        simpa [Real.norm_eq_abs] using
          (EuclideanSpace.finOneEquivReal.norm_map (ω : EuclideanSpace ℝ (Fin 1))).symm
      exact h2.symm.trans h1
    rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with hpos | hneg
    · left; ext i; fin_cases i; simpa [uPos] using hpos
    · right; ext i; fin_cases i; simpa [uNeg] using hneg
  have hdisj : Disjoint ({uPos} : Set _) {uNeg} := Set.disjoint_singleton.mpr hne
  have : IsFiniteMeasure (sphereSurfaceMeasure 1) := by
    rw [sphereSurfaceMeasure_def]; infer_instance
  have htot : (sphereSurfaceMeasure 1).real Set.univ = 2 := by
    have h0 := (sphereSurfaceFourier_zero_eq_toReal_univ 1).symm.trans
      (sphereSurfaceFourier_zero_odd (by decide : Odd 1))
    have h1 : (((sphereSurfaceMeasure 1 Set.univ).toReal : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
      simpa using h0
    simpa [Measure.real] using Complex.ofReal_injective h1
  have hsym : (sphereSurfaceMeasure 1).real {uPos} = (sphereSurfaceMeasure 1).real {uNeg} := by
    let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      Subtype.map (LinearIsometryEquiv.neg ℝ) fun u hu ↦ by simpa using hu
    have hg : Measurable g := (LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _
    have hmap : (sphereSurfaceMeasure 1).map g = sphereSurfaceMeasure 1 := by
      rw [sphereSurfaceMeasure_def]
      have h1 := (LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)).map_toSphere volume
      simpa only [g, (LinearIsometryEquiv.neg ℝ).measurePreserving.map_eq] using h1
    have hpre : g ⁻¹' {uPos} = {uNeg} := by
      ext ω; simp [g, Subtype.ext_iff, Subtype.map, uPos, uNeg, neg_eq_iff_eq_neg]
    simp only [Measure.real, ← hpre, ← Measure.map_apply hg (measurableSet_singleton uPos), hmap]
  have hsum_meas : (sphereSurfaceMeasure 1).real {uPos} +
      (sphereSurfaceMeasure 1).real {uNeg} = 2 := by
    rw [← measureReal_union hdisj (measurableSet_singleton uNeg), ← huniv, htot]
  have hmPos : (sphereSurfaceMeasure 1).real {uPos} = 1 := by linarith
  have hmNeg : (sphereSurfaceMeasure 1).real {uNeg} = 1 := by linarith
  have hint_all : Integrable h (sphereSurfaceMeasure 1) :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
  rw [← Measure.restrict_univ (μ := sphereSurfaceMeasure 1), huniv,
    setIntegral_union hdisj (measurableSet_singleton uNeg) hint_all.integrableOn
      hint_all.integrableOn,
    integral_singleton, integral_singleton, hmPos, hmNeg]
  simp [uPos, uNeg]

/-- In dimension $k = 1$, $\widehat{\mu}_1(\xi) = 2 \cos(2\pi |\xi|)$ for all
$\xi \in \mathbb{R}^1$. -/
theorem sphereSurfaceFourier_one (ξ : EuclideanSpace ℝ (Fin 1)) :
    sphereSurfaceFourier 1 ξ = 2 * Complex.cos (2 * Real.pi * ‖ξ‖) := by
  rw [sphereSurfaceFourier_def, integral_sphereSurfaceMeasure_one _ (by fun_prop)]
  simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, inner_neg_right, one_mul,
    Complex.ofReal_neg]
  have hnorm : ‖ξ‖ = |ξ 0| := by
    simpa [Real.norm_eq_abs] using (EuclideanSpace.finOneEquivReal.norm_map ξ).symm
  have hcos_abs : Complex.cos (2 * (Real.pi : ℂ) * ((|ξ 0| : ℝ) : ℂ)) =
      Complex.cos (2 * (Real.pi : ℂ) * (ξ 0 : ℂ)) := by
    rcases le_total 0 (ξ 0) with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, Complex.ofReal_neg, mul_neg, Complex.cos_neg]
  rw [hnorm, hcos_abs, Complex.cos,
    show -2 * (Real.pi : ℂ) * Complex.I * (ξ 0 : ℂ) =
      -(2 * (Real.pi : ℂ) * (ξ 0 : ℂ)) * Complex.I by ring,
    show -2 * (Real.pi : ℂ) * Complex.I * -(ξ 0 : ℂ) =
      2 * (Real.pi : ℂ) * (ξ 0 : ℂ) * Complex.I by ring]
  ring

/-- In dimension $k = 1$, $s_1(t) = 2 \cos(2\pi t)$ for all $t \in \mathbb{R}$. -/
theorem sphereSurfaceProfile_one (t : ℝ) :
    sphereSurfaceProfile 1 t = 2 * Complex.cos (2 * Real.pi * t) := by
  rw [sphereSurfaceProfile_def]
  simp only [zero_lt_one, ↓reduceDIte, sphereSurfaceFourier_one]
  have hnorm : ‖(EuclideanSpace.single ⟨0, zero_lt_one⟩ t : EuclideanSpace ℝ (Fin 1))‖ = |t| := by
    simp [PiLp.norm_single]
  rw [hnorm]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, Complex.ofReal_neg, mul_neg, Complex.cos_neg]

/-- Bessel representation of the sphere surface Fourier transform: for every $k \ge 1$ and nonzero
$\xi \in \mathbb{R}^k$,
$\widehat{\mu}_k(\xi) = 2\pi |\xi|^{-(k-2)/2} J_{(k-2)/2}(2\pi |\xi|)$. -/
theorem sphereSurfaceFourier_eq_besselJ {k : ℕ} (hk : 1 ≤ k)
    {ξ : EuclideanSpace ℝ (Fin k)} (hξ : ξ ≠ 0) :
    sphereSurfaceFourier k ξ =
      ((2 * Real.pi * ‖ξ‖ ^ (-(((k : ℝ) - 2) / 2)) *
        Real.besselJ (((k : ℝ) - 2) / 2) (2 * Real.pi * ‖ξ‖) : ℝ) : ℂ) := by
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [sphereSurfaceFourier_one]
    have hord : (((1 : ℕ) : ℝ) - 2) / 2 = -1 / 2 := by norm_num
    rw [hord, show -(-1 / 2 : ℝ) = (1 : ℝ) / 2 by ring,
      Real.besselJ_neg_one_half (mul_pos h2pi_pos hξ_pos), ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt ‖ξ‖ * Real.sqrt (2 / (Real.pi * (2 * Real.pi * ‖ξ‖))) = Real.pi⁻¹ := by
      rw [← Real.sqrt_mul hξ_pos.le,
        show ‖ξ‖ * (2 / (Real.pi * (2 * Real.pi * ‖ξ‖))) = (Real.pi⁻¹) ^ 2 by
          field_simp [hξ_pos.ne', Real.pi_ne_zero],
        Real.sqrt_sq (inv_nonneg.mpr Real.pi_pos.le)]
    have hval : 2 * Real.pi * Real.sqrt ‖ξ‖ *
        (Real.sqrt (2 / (Real.pi * (2 * Real.pi * ‖ξ‖))) * Real.cos (2 * Real.pi * ‖ξ‖)) =
        2 * Real.cos (2 * Real.pi * ‖ξ‖) := by
      rw [show 2 * Real.pi * Real.sqrt ‖ξ‖ *
            (Real.sqrt (2 / (Real.pi * (2 * Real.pi * ‖ξ‖))) * Real.cos (2 * Real.pi * ‖ξ‖)) =
          2 * Real.pi * (Real.sqrt ‖ξ‖ * Real.sqrt (2 / (Real.pi * (2 * Real.pi * ‖ξ‖)))) *
            Real.cos (2 * Real.pi * ‖ξ‖) by ring, hsq]
      field_simp [Real.pi_ne_zero]
    rw [hval]; push_cast; rfl
  · have hk2' : 2 ≤ k := hk2
    have h2piξ : (2 * Real.pi) • ξ ≠ 0 := smul_ne_zero h2pi_pos.ne' hξ
    have hnorm : ‖(2 * Real.pi) • ξ‖ = 2 * Real.pi * ‖ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le]
    have hrew : sphereSurfaceFourier k ξ =
        ∫ ω, Complex.exp (-Complex.I * (⟪(2 * Real.pi) • ξ, (ω : EuclideanSpace ℝ (Fin k))⟫_ℝ : ℂ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere := by
      rw [sphereSurfaceFourier_def, sphereSurfaceMeasure_def]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [inner_smul_left]; congr 1
      simp only [RCLike.conj_to_real]; push_cast; ring
    rw [hrew, MeasureTheory.integral_toSphere_cexp_neg_inner hk2' h2piξ, hnorm]
    congr 1
    rw [Real.mul_rpow h2pi_pos.le hξ_pos.le, ← mul_assoc, ← Real.rpow_add h2pi_pos,
      show (k : ℝ) / 2 + -(((k : ℝ) - 2) / 2) = 1 by ring, Real.rpow_one]

/-- Bessel representation of the radial profile $s_k(t)$: for $k \ge 1$ and $t \ne 0$,
$s_k(t) = 2\pi |t|^{-(k-2)/2} J_{(k-2)/2}(2\pi |t|)$. -/
theorem sphereSurfaceProfile_eq_besselJ {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ≠ 0) :
    sphereSurfaceProfile k t =
      ((2 * Real.pi * |t| ^ (-(((k : ℝ) - 2) / 2)) *
        Real.besselJ (((k : ℝ) - 2) / 2) (2 * Real.pi * |t|) : ℝ) : ℂ) := by
  have hk0 : 0 < k := hk
  let ξ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk0⟩ t
  have hnorm : ‖ξ‖ = |t| := by simp [ξ, PiLp.norm_single]
  have hξ : ξ ≠ 0 := fun h0 ↦ ht (abs_eq_zero.mp (by simpa [h0] using hnorm.symm))
  rw [sphereSurfaceProfile_def]
  simp only [hk0, ↓reduceDIte]
  rw [sphereSurfaceFourier_eq_besselJ hk hξ, hnorm]

/-- In dimension $k = 3$, $s_3(t) = \frac{2 \sin(2\pi t)}{t}$ for every nonzero
$t \in \mathbb{R}$. -/
theorem sphereSurfaceProfile_three {t : ℝ} (ht : t ≠ 0) :
    sphereSurfaceProfile 3 t = 2 * Complex.sin (2 * Real.pi * t) / (t : ℂ) := by
  have ht_abs : 0 < |t| := abs_pos.mpr ht
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [sphereSurfaceProfile_eq_besselJ (by omega) ht]
  have hord : (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 := by norm_num
  rw [hord, Real.besselJ_one_half (mul_pos h2pi_pos ht_abs), Real.rpow_neg ht_abs.le,
    ← Real.sqrt_eq_rpow]
  have hsq : (Real.sqrt |t|)⁻¹ * Real.sqrt (2 / (Real.pi * (2 * Real.pi * |t|))) =
      (Real.pi * |t|)⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr ht_abs.le),
      show |t|⁻¹ * (2 / (Real.pi * (2 * Real.pi * |t|))) = ((Real.pi * |t|)⁻¹) ^ 2 by
        field_simp [ht_abs.ne', Real.pi_ne_zero],
      Real.sqrt_sq (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le ht_abs.le))]
  have hval : 2 * Real.pi * (Real.sqrt |t|)⁻¹ *
      (Real.sqrt (2 / (Real.pi * (2 * Real.pi * |t|))) * Real.sin (2 * Real.pi * |t|)) =
      2 * Real.sin (2 * Real.pi * t) / t := by
    rw [show 2 * Real.pi * (Real.sqrt |t|)⁻¹ *
          (Real.sqrt (2 / (Real.pi * (2 * Real.pi * |t|))) * Real.sin (2 * Real.pi * |t|)) =
        2 * Real.pi * ((Real.sqrt |t|)⁻¹ * Real.sqrt (2 / (Real.pi * (2 * Real.pi * |t|)))) *
          Real.sin (2 * Real.pi * |t|) by ring, hsq,
      show 2 * Real.pi * (Real.pi * |t|)⁻¹ * Real.sin (2 * Real.pi * |t|) =
        2 * Real.sin (2 * Real.pi * |t|) / |t| by field_simp [Real.pi_ne_zero, ht_abs.ne']]
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · rw [abs_of_neg hneg, mul_neg, Real.sin_neg]; field_simp [ht, neg_ne_zero.mpr ht]
    · rw [abs_of_pos hpos]
  rw [hval]; push_cast; rfl

/-- Two-step recurrence for the radial profile $s_k$ of the unit-sphere surface Fourier transform:
for every (even or odd) integer $k \ge 5$ and every $t \ne 0$,
$s_k(t) = (2\pi t^2)^{-1} ((k - 4) s_{k - 2}(t) - 2\pi s_{k - 4}(t))$. -/
theorem sphereSurfaceProfile_recurrence {k : ℕ} (hk : 5 ≤ k) {t : ℝ} (ht : t ≠ 0) :
    sphereSurfaceProfile k t =
      (2 * (Real.pi : ℂ) * (t : ℂ) ^ 2)⁻¹ *
        (((k : ℂ) - 4) * sphereSurfaceProfile (k - 2) t -
          2 * (Real.pi : ℂ) * sphereSurfaceProfile (k - 4) t) := by
  set r : ℝ := |t|
  have hr : 0 < r := abs_pos.mpr ht
  set z : ℝ := 2 * Real.pi * r
  set ν : ℝ := ((k : ℝ) - 4) / 2
  rw [sphereSurfaceProfile_eq_besselJ (by omega) ht,
    sphereSurfaceProfile_eq_besselJ (by omega) ht,
    sphereSurfaceProfile_eq_besselJ (by omega) ht]
  have hord0 : ((k : ℝ) - 2) / 2 = ν + 1 := by dsimp [ν]; ring
  have hord2 : (((k - 2 : ℕ) : ℝ) - 2) / 2 = ν := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; dsimp [ν]; ring
  have hord4 : (((k - 4 : ℕ) : ℝ) - 2) / 2 = ν - 1 := by
    rw [Nat.cast_sub (by omega : 4 ≤ k)]; dsimp [ν]; ring
  have hrec := Real.two_mul_self_mul_besselJ ν z
  rw [show 2 * ν = (k : ℝ) - 4 by dsimp [ν]; ring] at hrec
  have hp0 : r ^ (-(ν + 1)) = r ^ (-ν) * r⁻¹ := by
    rw [show -(ν + 1) = -ν + (-1 : ℝ) by ring, Real.rpow_add hr, Real.rpow_neg_one]
  have hp4 : r ^ (-(ν - 1)) = r ^ (-ν) * r := by
    rw [show -(ν - 1) = -ν + (1 : ℝ) by ring, Real.rpow_add hr, Real.rpow_one]
  have hreal : 2 * Real.pi * r ^ (-(ν + 1)) * Real.besselJ (ν + 1) z =
      (2 * Real.pi * t ^ 2)⁻¹ *
        (((k : ℝ) - 4) * (2 * Real.pi * r ^ (-ν) * Real.besselJ ν z) -
          2 * Real.pi * (2 * Real.pi * r ^ (-(ν - 1)) * Real.besselJ (ν - 1) z)) := by
    rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (pow_ne_zero 2 ht)), ← sq_abs t, hp0, hp4]
    have hrr : r ^ 2 * (r ^ (-ν) * r⁻¹) = r * r ^ (-ν) := by field_simp [hr.ne']
    calc 2 * Real.pi * r ^ 2 * (2 * Real.pi * (r ^ (-ν) * r⁻¹) * Real.besselJ (ν + 1) z)
        = 2 * Real.pi * r ^ (-ν) * (2 * Real.pi * r * Real.besselJ (ν + 1) z) := by
            linear_combination 4 * Real.pi ^ 2 * Real.besselJ (ν + 1) z * hrr
      _ = 2 * Real.pi * r ^ (-ν) *
            (((k : ℝ) - 4) * Real.besselJ ν z - 2 * Real.pi * r * Real.besselJ (ν - 1) z) := by
            congr 1; dsimp only [z] at hrec; linarith
      _ = ((k : ℝ) - 4) * (2 * Real.pi * r ^ (-ν) * Real.besselJ ν z) -
            2 * Real.pi * (2 * Real.pi * (r ^ (-ν) * r) * Real.besselJ (ν - 1) z) := by ring
  change ((2 * Real.pi * r ^ (-(((k : ℝ) - 2) / 2)) * Real.besselJ (((k : ℝ) - 2) / 2) z : ℝ) : ℂ) =
    (2 * (Real.pi : ℂ) * (t : ℂ) ^ 2)⁻¹ *
      (((k : ℂ) - 4) *
          ((2 * Real.pi * r ^ (-((((k - 2 : ℕ) : ℝ) - 2) / 2)) *
            Real.besselJ ((((k - 2 : ℕ) : ℝ) - 2) / 2) z : ℝ) : ℂ) -
        2 * (Real.pi : ℂ) *
          ((2 * Real.pi * r ^ (-((((k - 4 : ℕ) : ℝ) - 2) / 2)) *
            Real.besselJ ((((k - 4 : ℕ) : ℝ) - 2) / 2) z : ℝ) : ℂ))
  rw [hord0, hord2, hord4, hreal]; push_cast; rfl

end SphereSurface

/-! ### 2. Closed-Form Sphere Surface Fourier Transform and Bessel Polynomials -/

section OddSphereClosedForm

private def besselThetaEnv (n : ℕ) (t : ℝ) : ℂ :=
  ((besselTheta n).eval (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) / (2 * (Real.pi : ℂ)) ^ n) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

private def besselSurfaceRHS (n : ℕ) (t : ℝ) : ℝ :=
  (2 / t ^ (2 * n + 1)) * (besselThetaEnv n t).im

private lemma besselSurfaceRHS_zero {t : ℝ} :
    besselSurfaceRHS 0 t = 2 * Real.sin (2 * Real.pi * t) / t := by
  dsimp only [besselSurfaceRHS, besselThetaEnv]
  rw [besselTheta_zero, Polynomial.eval_one, pow_zero, div_one, one_mul, pow_one,
    show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I_im]
  ring

private lemma besselSurfaceRHS_one {t : ℝ} (ht : t ≠ 0) :
    (besselSurfaceRHS 1 t : ℂ) = sphereSurfaceProfile 5 t := by
  rw [sphereSurfaceProfile_recurrence (by omega) ht,
    show 5 - 2 = 3 by omega, show 5 - 4 = 1 by omega,
    sphereSurfaceProfile_three ht, sphereSurfaceProfile_one t]
  dsimp only [besselSurfaceRHS, besselThetaEnv]
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [besselTheta_one, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, pow_one,
    show -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) + 1 =
      1 - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I by ring,
    show (1 - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I) / (2 * (Real.pi : ℂ)) =
      (((1 / (2 * Real.pi) : ℝ) : ℂ) - ((t : ℝ) : ℂ) * Complex.I) by
        push_cast; field_simp [hpi_c],
    show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  set c : ℝ := Real.cos (2 * Real.pi * t)
  set s : ℝ := Real.sin (2 * Real.pi * t)
  have halg : (((1 / (2 * Real.pi) : ℝ) : ℂ) - (t : ℂ) * Complex.I) *
      ((c : ℂ) + (s : ℂ) * Complex.I) =
      (((1 / (2 * Real.pi)) * c + t * s : ℝ) : ℂ) +
      (((1 / (2 * Real.pi)) * s - t * c : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination ((t : ℂ) * (s : ℂ)) * (-Complex.I_sq)
  rw [halg, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  dsimp only [c, s]; push_cast; field_simp [hpi_c, ht_c]; ring

private lemma besselSurfaceRHS_add_two (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    besselSurfaceRHS (n + 2) t =
      (2 * Real.pi * t ^ 2)⁻¹ *
        ((2 * (n : ℝ) + 3) * besselSurfaceRHS (n + 1) t - 2 * Real.pi * besselSurfaceRHS n t) := by
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have henv : besselThetaEnv (n + 2) t =
      (((2 * (n : ℝ) + 3) / (2 * Real.pi) : ℝ) : ℂ) * besselThetaEnv (n + 1) t -
        ((t ^ 2 : ℝ) : ℂ) * besselThetaEnv n t := by
    dsimp only [besselThetaEnv]
    rw [besselTheta_add_two, Polynomial.smul_eq_C_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      pow_add (2 * (Real.pi : ℂ)) n 2, pow_succ (2 * (Real.pi : ℂ)) n,
      show (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ 2 =
        -(2 * (Real.pi : ℂ)) ^ 2 * (t : ℂ) ^ 2 by
        linear_combination (4 * (Real.pi : ℂ) ^ 2 * (t : ℂ) ^ 2) * Complex.I_sq]
    push_cast; field_simp [hpi_c]; ring
  dsimp only [besselSurfaceRHS]
  rw [henv, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    show 2 * (n + 2) + 1 = (2 * n + 1) + 4 by omega,
    show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]
  field_simp [Real.pi_ne_zero, ht]; ring

private lemma sphereSurfaceProfile_eq_besselSurfaceRHS :
    ∀ (n : ℕ) {t : ℝ}, t ≠ 0 →
      sphereSurfaceProfile (2 * n + 3) t = (besselSurfaceRHS n t : ℂ) ∧
        sphereSurfaceProfile (2 * (n + 1) + 3) t = (besselSurfaceRHS (n + 1) t : ℂ)
  | 0, t, ht => ⟨by rw [besselSurfaceRHS_zero, sphereSurfaceProfile_three ht]; push_cast; rfl,
      (besselSurfaceRHS_one ht).symm⟩
  | n + 1, t, ht => by
      obtain ⟨ih0, ih1⟩ := sphereSurfaceProfile_eq_besselSurfaceRHS n ht
      refine ⟨ih1, ?_⟩
      rw [show 2 * (n + 1 + 1) + 3 = 2 * n + 7 by omega,
        sphereSurfaceProfile_recurrence (by omega) ht,
        show 2 * n + 7 - 2 = 2 * (n + 1) + 3 by omega,
        show 2 * n + 7 - 4 = 2 * n + 3 by omega, ih1, ih0,
        show n + 1 + 1 = n + 2 by omega, besselSurfaceRHS_add_two n ht]
      push_cast; rw [show ((2 * (n : ℂ) + 7 : ℂ) - 4) = 2 * (n : ℂ) + 3 by ring]

/-- Imaginary-part Bessel-polynomial formula for the Fourier transform of the unit-sphere surface
measure in odd dimensions $k \ge 3$: for $\xi \in \mathbb{R}^k \setminus \{0\}$ and
$n = (k - 3) / 2$,
$\widehat{\mu}_k(\xi) = \frac{2}{|\xi|^{k-2}} \mathrm{Im}\!\left(\frac{\theta_n(-2\pi i |\xi|)}
{(2\pi)^n} e^{2\pi i |\xi|}\right)$. -/
theorem sphereSurfaceFourier_eq_besselTheta_im {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    {ξ : EuclideanSpace ℝ (Fin k)} (hξ : ξ ≠ 0) :
    sphereSurfaceFourier k ξ =
      ((2 / ‖ξ‖ ^ (k - 2) *
        (((besselTheta ((k - 3) / 2)).eval (-2 * (Real.pi : ℂ) * Complex.I * (‖ξ‖ : ℂ)) /
          (2 * (Real.pi : ℂ)) ^ ((k - 3) / 2)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (‖ξ‖ : ℂ))).im : ℝ) : ℂ) := by
  set r : ℝ := ‖ξ‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [sphereSurfaceFourier_eq_profile]
  change sphereSurfaceProfile k r =
    ((2 / r ^ (k - 2) *
      (((besselTheta ((k - 3) / 2)).eval (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) /
        (2 * (Real.pi : ℂ)) ^ ((k - 3) / 2)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))).im : ℝ) : ℂ)
  obtain ⟨m, rfl⟩ := hk_odd
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
    (sphereSurfaceProfile_eq_besselSurfaceRHS n hr).1]
  simp only [besselSurfaceRHS, besselThetaEnv,
    show 2 * n + 3 - 2 = 2 * n + 1 by omega, show (2 * n + 3 - 3) / 2 = n by omega]

private lemma besselThetaEnv_im_eq_sum (n : ℕ) (t : ℝ) :
    (besselThetaEnv n t).im =
      ∑ j ∈ Finset.range (n + 1),
        betaCoeff j (2 * n + 3) * (2 * Real.pi * t) ^ j *
          Real.sin (2 * Real.pi * t + (Real.pi / 2) * (j : ℝ)) := by
  have hpi_c : (2 * (Real.pi : ℂ)) ^ n ≠ 0 :=
    pow_ne_zero n (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  dsimp only [besselThetaEnv]
  rw [eval_besselTheta, mul_div_cancel_left₀ _ hpi_c, Finset.sum_mul, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hI_pow : Complex.I ^ j = Complex.exp ((j : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
    have hI_exp : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
    conv_lhs => rw [hI_exp]
    rw [← Complex.exp_nat_mul]
  have hnegz : (-(-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) ^ j =
      (((2 * Real.pi * t : ℝ) : ℂ) ^ j) * Complex.I ^ j := by
    rw [show -(-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_pow]
  have hexp_mul : Complex.I ^ j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
      Complex.exp (((2 * Real.pi * t + (Real.pi / 2) * (j : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [hI_pow, ← Complex.exp_add]; congr 1; push_cast; ring
  have hterm : (betaCoeff j (2 * n + 3) : ℂ) *
      (-(-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) ^ j *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
      ((betaCoeff j (2 * n + 3) * (2 * Real.pi * t) ^ j : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * t + (Real.pi / 2) * (j : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [hnegz, mul_assoc, mul_assoc, hexp_mul]; push_cast; ring
  rw [hterm, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Closed-form finite trigonometric sum for the radial profile $s_k(t)$ in odd dimensions
$k \ge 3$ at every nonzero $t \in \mathbb{R}$ (positive or negative):
$s_k(t) = \frac{2}{t^{k-2}} \sum_{j=0}^{(k-3)/2} \beta_{j,k} (2\pi t)^j
\sin(2\pi t + \frac{\pi}{2} j)$. -/
theorem sphereSurfaceProfile_odd_eq_sum {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    {t : ℝ} (ht : t ≠ 0) :
    sphereSurfaceProfile k t =
      (2 / (t : ℂ) ^ (k - 2)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (2 * (Real.pi : ℂ) * (t : ℂ)) ^ j *
            Complex.sin (2 * (Real.pi : ℂ) * (t : ℂ) + ((Real.pi : ℂ) / 2) * (j : ℂ)) := by
  obtain ⟨m, rfl⟩ := hk_odd
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
    show 2 * n + 3 - 2 = 2 * n + 1 by omega, show (2 * n + 3 - 3) / 2 = n by omega,
    (sphereSurfaceProfile_eq_besselSurfaceRHS n ht).1]
  simp only [besselSurfaceRHS, besselThetaEnv_im_eq_sum]
  push_cast; rfl

/-- Closed-form finite trigonometric sum for the Fourier transform of the unit-sphere surface
measure $\mu_k$ in odd dimensions $k \ge 3$ away from the origin:
$\widehat{\mu}_k(\xi) = \frac{2}{|\xi|^{k-2}} \sum_{j=0}^{(k-3)/2} \beta_{j,k} (2\pi |\xi|)^j
\sin(2\pi |\xi| + \frac{\pi}{2} j)$. -/
theorem sphereSurfaceFourier_odd_eq_sum {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    {ξ : EuclideanSpace ℝ (Fin k)} (hξ : ξ ≠ 0) :
    sphereSurfaceFourier k ξ =
      (2 / (‖ξ‖ : ℂ) ^ (k - 2)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (2 * (Real.pi : ℂ) * (‖ξ‖ : ℂ)) ^ j *
            Complex.sin (2 * (Real.pi : ℂ) * (‖ξ‖ : ℂ) + ((Real.pi : ℂ) / 2) * (j : ℂ)) := by
  rw [sphereSurfaceFourier_eq_profile,
    sphereSurfaceProfile_odd_eq_sum hk_odd hk_ge (norm_ne_zero_iff.mpr hξ)]

end OddSphereClosedForm

/-! ### 3. Radial Schwartz Fourier Transform in Odd Dimensions -/

section RadialSchwartzFourier

private lemma integral_real_of_even {h : ℝ → ℂ} (hh : Integrable h volume)
    (heven : ∀ r : ℝ, h (-r) = h r) :
    ∫ r : ℝ, h r = 2 * ∫ r in Set.Ioi (0 : ℝ), h r := by
  have hsplit : ∫ r : ℝ, h r = (∫ r in Set.Iic 0, h r) + ∫ r in Set.Ioi 0, h r := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hh.integrableOn hh.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hneg : ∫ r in Set.Iic (0 : ℝ), h r = ∫ r in Set.Ioi (0 : ℝ), h r := by
    have h1 := integral_comp_neg_Iic (0 : ℝ) h
    rw [neg_zero] at h1
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Iic fun r _ ↦ (heven r).symm
  rw [hsplit, hneg, two_mul]

private lemma integral_real_of_odd {h : ℝ → ℂ} (hodd : ∀ r : ℝ, h (-r) = -h r) :
    ∫ r : ℝ, h r = 0 := by
  have h1 : ∫ r : ℝ, h r = -∫ r : ℝ, h r := by
    conv_lhs => rw [← integral_neg_eq_self h volume]
    simp_rw [hodd, integral_neg]
  linear_combination h1 / 2

private lemma fourier_one_dim_eq_cos_sub_I_sin (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (𝓕 g) t =
      (∫ r : ℝ, (Real.cos (2 * Real.pi * r * t) : ℂ) * g r) -
        Complex.I * ∫ r : ℝ, (Real.sin (2 * Real.pi * r * t) : ℂ) * g r := by
  have hhc : Integrable (fun r : ℝ ↦ (Real.cos (2 * Real.pi * r * t) : ℂ) * g r) volume :=
    Integrable.bdd_mul (c := 1) g.integrable (by fun_prop)
      (Eventually.of_forall fun r ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hhs : Integrable (fun r : ℝ ↦ (Real.sin (2 * Real.pi * r * t) : ℂ) * g r) volume :=
    Integrable.bdd_mul (c := 1) g.integrable (by fun_prop)
      (Eventually.of_forall fun r ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul, ← integral_sub hhc (hhs.const_mul Complex.I)]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  rw [smul_eq_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show -2 * Real.pi * r * t = -(2 * Real.pi * r * t) by ring,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private def powMulSchwartz (j : ℕ) (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun u : ℝ ↦ (u : ℂ) ^ j) g

private lemma powMulSchwartz_apply (j : ℕ) (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    powMulSchwartz j g u = (u : ℂ) ^ j * g u := by
  have htg : (fun s : ℝ ↦ (s : ℂ) ^ j).HasTemperateGrowth := by fun_prop
  simp [powMulSchwartz, SchwartzMap.smulLeftCLM_apply_apply htg]

private lemma deriv_fourier_one_dim_apply (h : 𝓢(ℝ, ℂ)) (t : ℝ) :
    deriv ((𝓕 h : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t =
      (-2 * (Real.pi : ℂ) * Complex.I) * (𝓕 (powMulSchwartz 1 h)) t := by
  have hline : SchwartzMap.derivCLM ℂ ℂ (𝓕 h) = ∂_{(1 : ℝ)} (𝓕 h) := by
    ext s
    rw [SchwartzMap.derivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      fderiv_apply_one_eq_deriv]
  have hsmul : SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ⟪x, (1 : ℝ)⟫_ℝ) h = powMulSchwartz 1 h := by
    have htg : (fun x : ℝ ↦ ⟪x, (1 : ℝ)⟫_ℝ).HasTemperateGrowth := by fun_prop
    ext u
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, powMulSchwartz_apply, pow_one, real_inner_comm,
      Real.inner_apply, one_mul, Complex.real_smul]
  have hd := DFunLike.congr_fun hline t
  rw [SchwartzMap.derivCLM_apply, SchwartzMap.lineDerivOp_fourier_eq, hsmul,
    FourierTransform.fourier_smul] at hd
  rw [hd]
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma iteratedDeriv_fourier_eq_powMulSchwartz :
    ∀ (j : ℕ) (g : 𝓢(ℝ, ℂ)) (t : ℝ),
      iteratedDeriv j ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t =
        (-2 * (Real.pi : ℂ) * Complex.I) ^ j * (𝓕 (powMulSchwartz j g)) t
  | 0, g, t => by
      have hp0 : powMulSchwartz 0 g = g := by ext u; simp [powMulSchwartz_apply]
      rw [iteratedDeriv_zero, pow_zero, one_mul, hp0]
  | j + 1, g, t => by
      have hfun : iteratedDeriv j ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
          fun s : ℝ ↦ (-2 * (Real.pi : ℂ) * Complex.I) ^ j * (𝓕 (powMulSchwartz j g)) s :=
        funext fun s ↦ iteratedDeriv_fourier_eq_powMulSchwartz j g s
      have hp_succ : powMulSchwartz 1 (powMulSchwartz j g) = powMulSchwartz (j + 1) g := by
        ext u
        rw [powMulSchwartz_apply, powMulSchwartz_apply, powMulSchwartz_apply, pow_one, pow_succ',
          mul_assoc]
      rw [iteratedDeriv_succ, hfun,
        deriv_const_mul _ ((𝓕 (powMulSchwartz j g)).differentiableAt),
        deriv_fourier_one_dim_apply, hp_succ, pow_succ]
      ring

/-- Polar spherical integral representation of the $k$-dimensional Fourier transform of a radial
Schwartz function for $k \ge 1$:
$\widehat{F}_k(\xi) = \int_0^\infty f(r) \widehat{\mu}_k(r\xi) r^{k-1} \, dr$. -/
theorem fourier_radialSchwartzCLM_eq_integral_Ioi {k : ℕ} (hk : 1 ≤ k)
    (f : evenSchwartzSubmodule) (ξ : EuclideanSpace ℝ (Fin k)) :
    (𝓕 (radialSchwartzCLM k f)) ξ =
      ∫ r in Set.Ioi (0 : ℝ),
        (f : 𝓢(ℝ, ℂ)) r * sphereSurfaceFourier k (r • ξ) * (r : ℂ) ^ (k - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hk)
  let F : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := radialSchwartzCLM k f
  have hint : Integrable
      (fun x : EuclideanSpace ℝ (Fin k) ↦
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * F x) volume := by
    refine Integrable.bdd_mul (c := 1) F.integrable (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫_ℝ : ℂ) =
        ((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  change (𝓕 F) ξ = _
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  have hconv : (fun x : EuclideanSpace ℝ (Fin k) ↦
        Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • F x) =
      fun x : EuclideanSpace ℝ (Fin k) ↦
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * F x := by
    ext x; simp only [smul_eq_mul]; congr 2; push_cast; ring
  rw [hconv, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint, finrank_euclideanSpace_fin]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hsphere :
      (∫ ω, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (⟪r • (ω : EuclideanSpace ℝ (Fin k)), ξ⟫_ℝ : ℂ)) *
          F (r • (ω : EuclideanSpace ℝ (Fin k)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere) =
      sphereSurfaceFourier k (r • ξ) * (f : 𝓢(ℝ, ℂ)) r := by
    have hfun : (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (⟪r • (ω : EuclideanSpace ℝ (Fin k)), ξ⟫_ℝ : ℂ)) *
            F (r • (ω : EuclideanSpace ℝ (Fin k)))) =
        fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (⟪r • ξ, (ω : EuclideanSpace ℝ (Fin k))⟫_ℝ : ℂ)) * (f : 𝓢(ℝ, ℂ)) r := by
      ext ω; dsimp only [F]
      rw [radialSchwartzCLM_apply, norm_smul, Real.norm_of_nonneg hr.le,
        norm_eq_of_mem_sphere ω, mul_one, inner_smul_left, inner_smul_left, real_inner_comm]
    rw [hfun, integral_mul_const, ← sphereSurfaceMeasure_def, ← sphereSurfaceFourier_def]
  rw [hsphere, Complex.real_smul]; push_cast; ring

/-- The radial-integral operator
$A_k f(t) = \int_0^\infty f(r) s_k(rt) r^{k-1} \, dr$ on even Schwartz functions on $\mathbb{R}$. -/
def radialFourierOpA (k : ℕ) (f : evenSchwartzSubmodule) (t : ℝ) : ℂ :=
  ∫ r in Set.Ioi (0 : ℝ), (f : 𝓢(ℝ, ℂ)) r * sphereSurfaceProfile k (r * t) * (r : ℂ) ^ (k - 1)

/-- Definitional unfolding of `radialFourierOpA`. -/
theorem radialFourierOpA_def (k : ℕ) (f : evenSchwartzSubmodule) (t : ℝ) :
    radialFourierOpA k f t =
      ∫ r in Set.Ioi (0 : ℝ),
        (f : 𝓢(ℝ, ℂ)) r * sphereSurfaceProfile k (r * t) * (r : ℂ) ^ (k - 1) := by
  rw [radialFourierOpA]

/-- For every $k \ge 1$, even Schwartz function $f$, and $\xi \in \mathbb{R}^k$,
$\widehat{F}_k(\xi) = A_k f(|\xi|)$. -/
theorem fourier_radialSchwartzCLM_eq_radialFourierOpA {k : ℕ} (hk : 1 ≤ k)
    (f : evenSchwartzSubmodule) (ξ : EuclideanSpace ℝ (Fin k)) :
    (𝓕 (radialSchwartzCLM k f)) ξ = radialFourierOpA k f ‖ξ‖ := by
  rw [fourier_radialSchwartzCLM_eq_integral_Ioi hk, radialFourierOpA_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [sphereSurfaceFourier_eq_profile, norm_smul, Real.norm_of_nonneg hr.le]

private lemma integrableOn_Ioi_radialFourierOpA_integrand (k m : ℕ) (f : evenSchwartzSubmodule)
    (t : ℝ) :
    IntegrableOn
      (fun r : ℝ ↦ (f : 𝓢(ℝ, ℂ)) r * sphereSurfaceProfile k (r * t) * (r : ℂ) ^ m)
      (Set.Ioi (0 : ℝ)) volume := by
  have hbase : Integrable (fun r : ℝ ↦ (r : ℂ) ^ m * (f : 𝓢(ℝ, ℂ)) r) volume :=
    (powMulSchwartz m (f : 𝓢(ℝ, ℂ))).integrable.congr
      (Eventually.of_forall fun r ↦ powMulSchwartz_apply m (f : 𝓢(ℝ, ℂ)) r)
  have hprod : Integrable
      (fun r : ℝ ↦ sphereSurfaceProfile k (r * t) * ((r : ℂ) ^ m * (f : 𝓢(ℝ, ℂ)) r)) volume :=
    Integrable.bdd_mul (c := (sphereSurfaceMeasure k Set.univ).toReal) hbase
      (((continuous_sphereSurfaceProfile k).comp
        (continuous_id.mul continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun r ↦ norm_sphereSurfaceProfile_le k (r * t))
  exact (hprod.congr (Eventually.of_forall fun r ↦ by ring)).integrableOn

/-- The derivative-sum operator $B_k$ on even Schwartz functions on $\mathbb{R}$:
$B_1 f(t) = \widehat{f}(t)$, and for $k \ne 1$,
$B_k f(t) = -(2\pi t^{k-1})^{-1} \sum_{j=0}^{(k-3)/2} \beta_{j,k} t^{j+1} \widehat{f}^{(j+1)}(t)$.
-/
def radialFourierOpB (k : ℕ) (f : evenSchwartzSubmodule) (t : ℝ) : ℂ :=
  if k = 1 then (𝓕 (f : 𝓢(ℝ, ℂ))) t
  else -(2 * (Real.pi : ℂ) * (t : ℂ) ^ (k - 1))⁻¹ *
    ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
      (betaCoeff j k : ℂ) * (t : ℂ) ^ (j + 1) *
        iteratedDeriv (j + 1) ((𝓕 (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t

/-- Definitional unfolding of `radialFourierOpB`. -/
theorem radialFourierOpB_def (k : ℕ) (f : evenSchwartzSubmodule) (t : ℝ) :
    radialFourierOpB k f t =
      if k = 1 then (𝓕 (f : 𝓢(ℝ, ℂ))) t
      else -(2 * (Real.pi : ℂ) * (t : ℂ) ^ (k - 1))⁻¹ *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (t : ℂ) ^ (j + 1) *
            iteratedDeriv (j + 1) ((𝓕 (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t := by
  rw [radialFourierOpB]

@[simp, grind =]
theorem radialFourierOpB_one (f : evenSchwartzSubmodule) (t : ℝ) :
    radialFourierOpB 1 f t = (𝓕 (f : 𝓢(ℝ, ℂ))) t := by
  simp [radialFourierOpB_def]

/-- Away from $k = 1$, `radialFourierOpB k f t` expands as the weighted Fourier derivative sum. -/
theorem radialFourierOpB_of_ne_one {k : ℕ} (hk : k ≠ 1) (f : evenSchwartzSubmodule) (t : ℝ) :
    radialFourierOpB k f t =
      -(2 * (Real.pi : ℂ) * (t : ℂ) ^ (k - 1))⁻¹ *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (t : ℂ) ^ (j + 1) *
            iteratedDeriv (j + 1) ((𝓕 (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t := by
  simp [radialFourierOpB_def, hk]

/-- Multiplication by $u \mapsto u^2$ on `evenSchwartzSubmodule`. -/
def sqMulEvenSchwartz (f : evenSchwartzSubmodule) : evenSchwartzSubmodule :=
  ⟨SchwartzMap.smulLeftCLM ℂ (fun u : ℝ ↦ (u : ℂ) ^ 2) (f : 𝓢(ℝ, ℂ)),
    mem_evenSchwartzSubmodule_iff.mpr fun t ↦ by
      have htg : (fun u : ℝ ↦ (u : ℂ) ^ 2).HasTemperateGrowth := by fun_prop
      simp [SchwartzMap.smulLeftCLM_apply_apply htg, evenSchwartzSubmodule_apply_neg f t]⟩

/-- Definitional unfolding of `sqMulEvenSchwartz` on the underlying Schwartz map. -/
theorem sqMulEvenSchwartz_def (f : evenSchwartzSubmodule) :
    (sqMulEvenSchwartz f : 𝓢(ℝ, ℂ)) =
      SchwartzMap.smulLeftCLM ℂ (fun u : ℝ ↦ (u : ℂ) ^ 2) (f : 𝓢(ℝ, ℂ)) := by
  rw [sqMulEvenSchwartz]

@[simp, grind =]
theorem sqMulEvenSchwartz_apply (f : evenSchwartzSubmodule) (t : ℝ) :
    (sqMulEvenSchwartz f : 𝓢(ℝ, ℂ)) t = (t : ℂ) ^ 2 * (f : 𝓢(ℝ, ℂ)) t := by
  have htg : (fun u : ℝ ↦ (u : ℂ) ^ 2).HasTemperateGrowth := by fun_prop
  rw [sqMulEvenSchwartz_def, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]

/-- The one-dimensional Fourier transform of $u \mapsto u^2 f(u)$ equals
$-(4\pi^2)^{-1} \widehat{f}''(t)$. -/
theorem fourier_sqMulEvenSchwartz_apply (f : evenSchwartzSubmodule) (t : ℝ) :
    (𝓕 (sqMulEvenSchwartz f : 𝓢(ℝ, ℂ))) t =
      -(4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        iteratedDeriv 2 ((𝓕 (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t := by
  have h2 : iteratedDeriv 2 ((𝓕 (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t =
      (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 * (𝓕 (sqMulEvenSchwartz f : 𝓢(ℝ, ℂ))) t := by
    rw [iteratedDeriv_fourier_eq_powMulSchwartz 2 (f : 𝓢(ℝ, ℂ)) t, sqMulEvenSchwartz_def]; rfl
  have hpi : 4 * (Real.pi : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [h2, show (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) by
    linear_combination (4 * (Real.pi : ℂ) ^ 2) * Complex.I_sq]
  field_simp [hpi]

private lemma iteratedDeriv_fourier_sqMulEvenSchwartz (f : evenSchwartzSubmodule) (m : ℕ) (t : ℝ) :
    iteratedDeriv m ((𝓕 (sqMulEvenSchwartz f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t =
      -(4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        iteratedDeriv (m + 2) ((𝓕 (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t := by
  have hfun : ((𝓕 (sqMulEvenSchwartz f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) =
      fun s : ℝ ↦ -(4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        iteratedDeriv 2 ((𝓕 (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) s :=
    funext (fourier_sqMulEvenSchwartz_apply f)
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate]

/-- Two-step dimension recurrence for the radial integral operator `radialFourierOpA`:
for every $k \ge 5$, even Schwartz function $f$, and $t \ne 0$,
$A_k f(t) = \frac{k - 4}{2\pi t^2} A_{k - 2} f(t) - \frac{1}{t^2} A_{k - 4}(u^2 f)(t)$. -/
theorem radialFourierOpA_recurrence {k : ℕ} (hk : 5 ≤ k)
    (f : evenSchwartzSubmodule) {t : ℝ} (ht : t ≠ 0) :
    radialFourierOpA k f t =
      (((k : ℂ) - 4) / (2 * (Real.pi : ℂ) * (t : ℂ) ^ 2)) * radialFourierOpA (k - 2) f t -
        (1 / (t : ℂ) ^ 2) * radialFourierOpA (k - 4) (sqMulEvenSchwartz f) t := by
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hint2 := (integrableOn_Ioi_radialFourierOpA_integrand (k - 2) (k - 2 - 1) f t).const_mul
    (((k : ℂ) - 4) / (2 * (Real.pi : ℂ) * (t : ℂ) ^ 2))
  have hint4 := (integrableOn_Ioi_radialFourierOpA_integrand (k - 4) (k - 4 - 1)
    (sqMulEvenSchwartz f) t).const_mul (1 / (t : ℂ) ^ 2)
  rw [radialFourierOpA_def, radialFourierOpA_def, radialFourierOpA_def,
    ← integral_const_mul, ← integral_const_mul, ← integral_sub hint2 hint4]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [sphereSurfaceProfile_recurrence hk (mul_ne_zero hr.ne' ht),
    sqMulEvenSchwartz_apply, show k - 1 = (k - 5) + 4 by omega,
    show k - 2 - 1 = (k - 5) + 2 by omega, show k - 4 - 1 = k - 5 by omega,
    pow_add (r : ℂ) (k - 5) 4, pow_add (r : ℂ) (k - 5) 2]
  push_cast; field_simp [hpi_c, ht_c, hr_c]

/-- Two-step dimension recurrence for the derivative-sum operator `radialFourierOpB`:
for every odd $k \ge 5$, even Schwartz function $f$, and $t \ne 0$,
$B_k f(t) = \frac{k - 4}{2\pi t^2} B_{k - 2} f(t) - \frac{1}{t^2} B_{k - 4}(u^2 f)(t)$. -/
theorem radialFourierOpB_recurrence {k : ℕ} (hk_odd : Odd k) (hk_ge : 5 ≤ k)
    (f : evenSchwartzSubmodule) {t : ℝ} (ht : t ≠ 0) :
    radialFourierOpB k f t =
      (((k : ℂ) - 4) / (2 * (Real.pi : ℂ) * (t : ℂ) ^ 2)) * radialFourierOpB (k - 2) f t -
        (1 / (t : ℂ) ^ 2) * radialFourierOpB (k - 4) (sqMulEvenSchwartz f) t := by
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  obtain ⟨m, rfl⟩ := hk_odd
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d + 2 := ⟨m - 2, by omega⟩
  rcases d with _ | n
  · rw [show 2 * (0 + 2) + 1 = 5 by omega, show 5 - 2 = 3 by omega, show 5 - 4 = 1 by omega,
      radialFourierOpB_of_ne_one (by omega), radialFourierOpB_of_ne_one (by omega),
      radialFourierOpB_one, fourier_sqMulEvenSchwartz_apply]
    simp only [show 5 - 1 = 4 by omega, show (5 - 3) / 2 = 1 by omega,
      show 3 - 1 = 2 by omega, show (3 - 3) / 2 = 0 by omega,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      betaCoeff_zero_five, betaCoeff_one_five, betaCoeff_zero_three,
      Nat.cast_ofNat, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_neg]
    field_simp [hpi_c, ht_c]; ring
  · let D : ℕ → ℂ := fun j ↦ iteratedDeriv j ((𝓕 (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) t
    let term (k' j : ℕ) : ℂ := (betaCoeff j k' : ℂ) * (t : ℂ) ^ (j + 1) * D (j + 1)
    rw [show 2 * (n + 1 + 2) + 1 = 2 * n + 7 by omega,
      show 2 * n + 7 - 2 = 2 * n + 5 by omega, show 2 * n + 7 - 4 = 2 * n + 3 by omega,
      radialFourierOpB_of_ne_one (by omega), radialFourierOpB_of_ne_one (by omega),
      radialFourierOpB_of_ne_one (by omega)]
    simp only [show 2 * n + 7 - 1 = 2 * n + 6 by omega,
      show (2 * n + 7 - 3) / 2 = n + 2 by omega, show 2 * n + 5 - 1 = 2 * n + 4 by omega,
      show (2 * n + 5 - 3) / 2 = n + 1 by omega, show 2 * n + 3 - 1 = 2 * n + 2 by omega,
      show (2 * n + 3 - 3) / 2 = n by omega, iteratedDeriv_fourier_sqMulEvenSchwartz]
    have hg_sum : ∑ j ∈ Finset.range (n + 1), (betaCoeff j (2 * n + 3) : ℂ) * (t : ℂ) ^ (j + 1) *
        (-(4 * (Real.pi : ℂ) ^ 2)⁻¹ * D ((j + 1) + 2)) =
        -(4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (n + 1),
          (betaCoeff j (2 * n + 3) : ℂ) * (t : ℂ) ^ (j + 1) * D (j + 3) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (j + 1) + 2 = j + 3 by omega]; ring
    change -(2 * (Real.pi : ℂ) * (t : ℂ) ^ (2 * n + 6))⁻¹ *
          ∑ j ∈ Finset.range (n + 3), term (2 * n + 7) j =
        ((((2 * n + 7 : ℕ) : ℂ) - 4) / (2 * (Real.pi : ℂ) * (t : ℂ) ^ 2)) *
          (-(2 * (Real.pi : ℂ) * (t : ℂ) ^ (2 * n + 4))⁻¹ *
            ∑ j ∈ Finset.range (n + 2), term (2 * n + 5) j) -
        (1 / (t : ℂ) ^ 2) * (-(2 * (Real.pi : ℂ) * (t : ℂ) ^ (2 * n + 2))⁻¹ *
          ∑ j ∈ Finset.range (n + 1), (betaCoeff j (2 * n + 3) : ℂ) * (t : ℂ) ^ (j + 1) *
            (-(4 * (Real.pi : ℂ) ^ 2)⁻¹ * D ((j + 1) + 2)))
    rw [hg_sum]
    have hsplit7 : ∑ j ∈ Finset.range (n + 3), term (2 * n + 7) j =
        term (2 * n + 7) 0 + term (2 * n + 7) 1 +
          (∑ j ∈ Finset.range n, term (2 * n + 7) (j + 2)) + term (2 * n + 7) (n + 2) := by
      rw [Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ' _ (n + 1),
        Finset.sum_range_succ' _ n]; ring
    have hsplit5 : ∑ j ∈ Finset.range (n + 2), term (2 * n + 5) j =
        term (2 * n + 5) 0 + term (2 * n + 5) 1 +
          ∑ j ∈ Finset.range n, term (2 * n + 5) (j + 2) := by
      rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ n]; ring
    have h0 : term (2 * n + 7) 0 =
        ((2 * (n : ℂ) + 3) / (2 * (Real.pi : ℂ))) * term (2 * n + 5) 0 := by
      dsimp only [term]; rw [betaCoeff_zero_add_four n]; push_cast; ring
    have h1 : term (2 * n + 7) 1 =
        ((2 * (n : ℂ) + 3) / (2 * (Real.pi : ℂ))) * term (2 * n + 5) 1 := by
      dsimp only [term]; rw [betaCoeff_one_add_four n]; push_cast; ring
    have htop : term (2 * n + 7) (n + 2) = ((t : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) *
        ((betaCoeff n (2 * n + 3) : ℂ) * (t : ℂ) ^ (n + 1) * D (n + 3)) := by
      dsimp only [term]; rw [betaCoeff_top_add_four n, show (n + 2) + 1 = 2 + (n + 1) by omega,
        pow_add (t : ℂ) 2 (n + 1)]; push_cast; ring
    have hmid : ∑ j ∈ Finset.range n, term (2 * n + 7) (j + 2) =
        ((2 * (n : ℂ) + 3) / (2 * (Real.pi : ℂ))) *
            (∑ j ∈ Finset.range n, term (2 * n + 5) (j + 2)) +
          ((t : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) *
            ∑ j ∈ Finset.range n,
              (betaCoeff j (2 * n + 3) : ℂ) * (t : ℂ) ^ (j + 1) * D (j + 3) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      dsimp only [term]
      rw [betaCoeff_add_two_add_four (Finset.mem_range.mp hj),
        show (j + 2) + 1 = j + 3 by omega, show j + 3 = 2 + (j + 1) by omega,
        pow_add (t : ℂ) 2 (j + 1)]; push_cast; ring
    have hsum_eq : ∑ j ∈ Finset.range (n + 3), term (2 * n + 7) j =
        ((2 * (n : ℂ) + 3) / (2 * (Real.pi : ℂ))) *
            (∑ j ∈ Finset.range (n + 2), term (2 * n + 5) j) +
          ((t : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) *
            ∑ j ∈ Finset.range (n + 1),
              (betaCoeff j (2 * n + 3) : ℂ) * (t : ℂ) ^ (j + 1) * D (j + 3) := by
      rw [hsplit7, hsplit5, Finset.sum_range_succ _ n]
      linear_combination h0 + h1 + hmid + htop
    rw [hsum_eq, show ((2 * n + 7 : ℕ) : ℂ) - 4 = 2 * (n : ℂ) + 3 by push_cast; ring,
      show 2 * n + 6 = (2 * n + 2) + 4 by omega, show 2 * n + 4 = (2 * n + 2) + 2 by omega,
      pow_add (t : ℂ) (2 * n + 2) 4, pow_add (t : ℂ) (2 * n + 2) 2]
    field_simp [hpi_c, ht_c]; ring

/-- Base case $k = 1$: for every even Schwartz function $f$ and every $t \in \mathbb{R}$,
$A_1 f(t) = \widehat{f}(t) = B_1 f(t)$. -/
theorem radialFourierOpA_one_eq_fourier (f : evenSchwartzSubmodule) (t : ℝ) :
    radialFourierOpA 1 f t = (𝓕 (f : 𝓢(ℝ, ℂ))) t := by
  let hc : ℝ → ℂ := fun r ↦ (Real.cos (2 * Real.pi * r * t) : ℂ) * (f : 𝓢(ℝ, ℂ)) r
  let hs : ℝ → ℂ := fun r ↦ (Real.sin (2 * Real.pi * r * t) : ℂ) * (f : 𝓢(ℝ, ℂ)) r
  have hhc_int : Integrable hc volume :=
    Integrable.bdd_mul (c := 1) (f : 𝓢(ℝ, ℂ)).integrable (by fun_prop)
      (Eventually.of_forall fun r ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hhc_even : ∀ r : ℝ, hc (-r) = hc r := fun r ↦ by
    dsimp only [hc]; rw [evenSchwartzSubmodule_apply_neg f r,
      show 2 * Real.pi * -r * t = -(2 * Real.pi * r * t) by ring, Real.cos_neg]
  have hhs_odd : ∀ r : ℝ, hs (-r) = -hs r := fun r ↦ by
    dsimp only [hs]; rw [evenSchwartzSubmodule_apply_neg f r,
      show 2 * Real.pi * -r * t = -(2 * Real.pi * r * t) by ring, Real.sin_neg,
      Complex.ofReal_neg, neg_mul]
  rw [fourier_one_dim_eq_cos_sub_I_sin (f : 𝓢(ℝ, ℂ)) t,
    show (∫ r : ℝ, (Real.sin (2 * Real.pi * r * t) : ℂ) * (f : 𝓢(ℝ, ℂ)) r) = ∫ r : ℝ, hs r from
      rfl,
    integral_real_of_odd hhs_odd, mul_zero, sub_zero,
    show (∫ r : ℝ, (Real.cos (2 * Real.pi * r * t) : ℂ) * (f : 𝓢(ℝ, ℂ)) r) = ∫ r : ℝ, hc r from
      rfl,
    integral_real_of_even hhc_int hhc_even, radialFourierOpA_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  dsimp only [hc]
  rw [sphereSurfaceProfile_one, Nat.sub_self, pow_zero, mul_one,
    show 2 * (Real.pi : ℂ) * ((r * t : ℝ) : ℂ) = ((2 * Real.pi * r * t : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_cos]
  ring

/-- Base case $k = 3$: for every even Schwartz function $f$ and every $t \ne 0$,
$A_3 f(t) = -\frac{1}{2\pi t} \widehat{f}'(t) = B_3 f(t)$. -/
theorem radialFourierOpA_three_eq_radialFourierOpB (f : evenSchwartzSubmodule)
    {t : ℝ} (ht : t ≠ 0) :
    radialFourierOpA 3 f t = radialFourierOpB 3 f t := by
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let g1 : 𝓢(ℝ, ℂ) := powMulSchwartz 1 (f : 𝓢(ℝ, ℂ))
  let hc : ℝ → ℂ := fun r ↦ (Real.cos (2 * Real.pi * r * t) : ℂ) * g1 r
  let hs : ℝ → ℂ := fun r ↦ (Real.sin (2 * Real.pi * r * t) : ℂ) * g1 r
  have hhs_int : Integrable hs volume :=
    Integrable.bdd_mul (c := 1) g1.integrable (by fun_prop)
      (Eventually.of_forall fun r ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hhc_odd : ∀ r : ℝ, hc (-r) = -hc r := fun r ↦ by
    dsimp only [hc, g1]
    rw [powMulSchwartz_apply, powMulSchwartz_apply, pow_one, evenSchwartzSubmodule_apply_neg f r,
      show 2 * Real.pi * -r * t = -(2 * Real.pi * r * t) by ring, Real.cos_neg]
    push_cast; ring
  have hhs_even : ∀ r : ℝ, hs (-r) = hs r := fun r ↦ by
    dsimp only [hs, g1]
    rw [powMulSchwartz_apply, powMulSchwartz_apply, pow_one, evenSchwartzSubmodule_apply_neg f r,
      show 2 * Real.pi * -r * t = -(2 * Real.pi * r * t) by ring, Real.sin_neg]
    push_cast; ring
  have hfg1 : (𝓕 g1) t = -Complex.I * ∫ r : ℝ, hs r := by
    rw [fourier_one_dim_eq_cos_sub_I_sin g1 t,
      show (∫ r : ℝ, (Real.cos (2 * Real.pi * r * t) : ℂ) * g1 r) = ∫ r : ℝ, hc r from rfl,
      integral_real_of_odd hhc_odd, zero_sub, neg_mul]
  have hopB : radialFourierOpB 3 f t = (1 / (t : ℂ)) * ∫ r : ℝ, hs r := by
    rw [radialFourierOpB_of_ne_one (by omega)]
    simp only [show 3 - 1 = 2 by omega, show (3 - 3) / 2 = 0 by omega,
      Finset.range_one, Finset.sum_singleton, zero_add, pow_one, betaCoeff_zero_three,
      Complex.ofReal_one, one_mul, iteratedDeriv_one, deriv_fourier_one_dim_apply]
    change -(2 * (Real.pi : ℂ) * (t : ℂ) ^ 2)⁻¹ *
        ((t : ℂ) * ((-2 * (Real.pi : ℂ) * Complex.I) * (𝓕 g1) t)) = _
    rw [hfg1]; field_simp [hpi_c, ht_c]
    linear_combination -(∫ r : ℝ, hs r) * Complex.I_sq
  have hopA : radialFourierOpA 3 f t = (2 / (t : ℂ)) * ∫ r in Set.Ioi (0 : ℝ), hs r := by
    rw [radialFourierOpA_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    dsimp only [hs, g1]
    rw [sphereSurfaceProfile_three (mul_ne_zero hr.ne' ht), powMulSchwartz_apply, pow_one,
      show 3 - 1 = 2 by omega]
    push_cast; field_simp [ht_c, hr_c]
  rw [hopA, hopB, integral_real_of_even hhs_int hhs_even]; ring

private lemma radialFourierOpA_eq_radialFourierOpB_aux {t : ℝ} (ht : t ≠ 0) :
    ∀ m : ℕ,
      (∀ f : evenSchwartzSubmodule,
        radialFourierOpA (2 * m + 1) f t = radialFourierOpB (2 * m + 1) f t) ∧
      (∀ f : evenSchwartzSubmodule,
        radialFourierOpA (2 * (m + 1) + 1) f t = radialFourierOpB (2 * (m + 1) + 1) f t)
  | 0 => ⟨fun f ↦ (radialFourierOpA_one_eq_fourier f t).trans (radialFourierOpB_one f t).symm,
      fun f ↦ radialFourierOpA_three_eq_radialFourierOpB f ht⟩
  | m + 1 => by
      obtain ⟨ih0, ih1⟩ := radialFourierOpA_eq_radialFourierOpB_aux ht m
      refine ⟨ih1, fun f ↦ ?_⟩
      have hk5 : 5 ≤ 2 * (m + 1 + 1) + 1 := by omega
      have hodd : Odd (2 * (m + 1 + 1) + 1) := ⟨m + 1 + 1, rfl⟩
      rw [radialFourierOpA_recurrence hk5 f ht, radialFourierOpB_recurrence hodd hk5 f ht,
        show 2 * (m + 1 + 1) + 1 - 2 = 2 * (m + 1) + 1 by omega,
        show 2 * (m + 1 + 1) + 1 - 4 = 2 * m + 1 by omega,
        ih1 f, ih0 (sqMulEvenSchwartz f)]

/-- Agreement of the radial integral operator $A_k$ and the derivative-sum operator $B_k$ in all
odd dimensions away from the origin: $A_k f(t) = B_k f(t)$ for all $t \ne 0$. -/
theorem radialFourierOpA_eq_radialFourierOpB {k : ℕ} (hk_odd : Odd k)
    (f : evenSchwartzSubmodule) {t : ℝ} (ht : t ≠ 0) :
    radialFourierOpA k f t = radialFourierOpB k f t := by
  obtain ⟨m, rfl⟩ := hk_odd
  exact (radialFourierOpA_eq_radialFourierOpB_aux ht m).1 f

/-- Explicit formula for the $k$-dimensional Fourier transform of a radial Schwartz function
$F_k(x) = f(|x|)$ in odd dimensions $k \ge 3$ away from the origin:
$\widehat{F}_k(\xi) = -\frac{1}{2\pi |\xi|^{k-1}} \sum_{j=0}^{(k-3)/2} \beta_{j,k} |\xi|^{j+1}
\widehat{f}^{(j+1)}(|\xi|)$ for $\xi \in \mathbb{R}^k \setminus \{0\}$. -/
theorem fourier_radialSchwartzCLM_of_ne_zero {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    (f : evenSchwartzSubmodule) {ξ : EuclideanSpace ℝ (Fin k)} (hξ : ξ ≠ 0) :
    (𝓕 (radialSchwartzCLM k f)) ξ =
      -(1 / (2 * (Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ (k - 1))) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (‖ξ‖ : ℂ) ^ (j + 1) *
            iteratedDeriv (j + 1) ((𝓕 (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ‖ξ‖ := by
  rw [fourier_radialSchwartzCLM_eq_radialFourierOpA (by omega : 1 ≤ k),
    radialFourierOpA_eq_radialFourierOpB hk_odd f (norm_ne_zero_iff.mpr hξ),
    radialFourierOpB_of_ne_one (by omega), one_div]

end RadialSchwartzFourier

/-! ### 4. Origin Value Formula, Meyer's $k = 3$ Formula, and Section 5 Corollaries -/

section OriginAndOddPartCorollaries

/-- Origin evaluation of the $k$-dimensional Fourier transform of a radial Schwartz function
$F_k(x) = f(|x|)$ in odd dimensions $k \ge 3$:
$\widehat{F}_k(0) = -\frac{\alpha_k}{2\pi} \widehat{f}^{(k-1)}(0)$. -/
theorem fourier_radialSchwartzCLM_zero {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    (f : evenSchwartzSubmodule) :
    (𝓕 (radialSchwartzCLM k f)) 0 =
      -((alphaCoeff k : ℂ) / (2 * (Real.pi : ℂ))) *
        iteratedDeriv (k - 1) ((𝓕 (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 := by
  obtain ⟨m, rfl⟩ := hk_odd
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk_eq : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  have hodd_k : Odd (2 * (n + 1) + 1) := ⟨n + 1, rfl⟩
  rw [fourier_radialSchwartzCLM_eq_integral_Ioi (by omega : 1 ≤ 2 * (n + 1) + 1)]
  simp only [smul_zero, sphereSurfaceFourier_zero_odd hodd_k,
    show 2 * (n + 1) + 1 - 1 = 2 * (n + 1) by omega,
    show (2 * (n + 1)) / 2 = n + 1 by omega,
    show 2 * (n + 1) + 1 - 2 = 2 * n + 1 by omega]
  let g : 𝓢(ℝ, ℂ) := powMulSchwartz (2 * (n + 1)) (f : 𝓢(ℝ, ℂ))
  have hg_even : ∀ r : ℝ, g (-r) = g r := fun r ↦ by
    rw [powMulSchwartz_apply, powMulSchwartz_apply, evenSchwartzSubmodule_apply_neg f r,
      Complex.ofReal_neg, Even.neg_pow ⟨n + 1, by omega⟩]
  have hint_eq : ∫ r in Set.Ioi (0 : ℝ),
        (f : 𝓢(ℝ, ℂ)) r *
          ((2 * (2 * Real.pi) ^ (n + 1) / ((2 * n + 1)‼ : ℝ) : ℝ) : ℂ) *
          (r : ℂ) ^ (2 * (n + 1)) =
      ((2 * (2 * Real.pi) ^ (n + 1) / ((2 * n + 1)‼ : ℝ) : ℝ) : ℂ) *
        ((2⁻¹ : ℂ) * ∫ r : ℝ, g r) := by
    have hcongr : ∫ r in Set.Ioi (0 : ℝ),
          (f : 𝓢(ℝ, ℂ)) r *
            ((2 * (2 * Real.pi) ^ (n + 1) / ((2 * n + 1)‼ : ℝ) : ℝ) : ℂ) *
            (r : ℂ) ^ (2 * (n + 1)) =
        ((2 * (2 * Real.pi) ^ (n + 1) / ((2 * n + 1)‼ : ℝ) : ℝ) : ℂ) *
          ∫ r in Set.Ioi (0 : ℝ), g r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [g]; rw [powMulSchwartz_apply]; ring
    rw [hcongr, integral_real_of_even g.integrable hg_even]; ring
  have hf_zero : (𝓕 g) 0 = ∫ r : ℝ, g r := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]; simp
  have hderiv0 : iteratedDeriv (2 * (n + 1)) ((𝓕 (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 =
      (-1 : ℂ) ^ (n + 1) * (2 * (Real.pi : ℂ)) ^ (2 * (n + 1)) * ∫ r : ℝ, g r := by
    rw [iteratedDeriv_fourier_eq_powMulSchwartz (2 * (n + 1)) (f : 𝓢(ℝ, ℂ)) 0, hf_zero,
      pow_mul, pow_mul (2 * (Real.pi : ℂ)),
      show (-2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -(2 * (Real.pi : ℂ)) ^ 2 by
        linear_combination (4 * (Real.pi : ℂ) ^ 2) * Complex.I_sq, neg_pow]
  have hdf : (((2 * n + 1)‼ : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have h2pi_n : (2 * (Real.pi : ℂ)) ^ n ≠ 0 := pow_ne_zero n (mul_ne_zero two_ne_zero hpi_c)
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  rw [hint_eq, hk_eq, alphaCoeff_def, show (2 * n + 3 - 3) / 2 = n by omega,
    show 2 * n + 3 - 2 = 2 * n + 1 by omega, hderiv0]
  push_cast
  rw [one_div, inv_pow, pow_succ (-1 : ℂ) n,
    show 2 * (n + 1) = (n + 1) + (n + 1) by omega,
    pow_add (2 * (Real.pi : ℂ)) (n + 1) (n + 1), pow_succ (2 * (Real.pi : ℂ)) n]
  field_simp [hpi_c, hdf, h2pi_n]
  linear_combination -(∫ r : ℝ, g r) * hsign

/-- Every odd Schwartz function $f \in \mathcal{S}(\mathbb{R})$ vanishes at $0$ and therefore lies
in `vanishingZeroSubmodule`. -/
theorem mem_vanishingZeroSubmodule_of_odd {f : 𝓢(ℝ, ℂ)}
    (hf : ∀ t : ℝ, f (-t) = -f t) :
    f ∈ vanishingZeroSubmodule := by
  rw [mem_vanishingZeroSubmodule_iff]
  have h0 := hf 0; rw [neg_zero] at h0
  exact (mul_eq_zero.mp (by linear_combination h0 : (2 : ℂ) * f 0 = 0)).resolve_left two_ne_zero

/-- Applying `hadamardCLM` to an odd Schwartz function $f \in \mathcal{S}(\mathbb{R})$ produces an
even Schwartz function in `evenSchwartzSubmodule`. -/
theorem hadamardCLM_mem_evenSchwartzSubmodule_of_odd {f : 𝓢(ℝ, ℂ)}
    (hf : ∀ t : ℝ, f (-t) = -f t) :
    hadamardCLM ⟨f, mem_vanishingZeroSubmodule_of_odd hf⟩ ∈ evenSchwartzSubmodule :=
  mem_evenSchwartzSubmodule_iff.mpr (hadamardCLM_neg_of_odd hf)

/-- Meyer's three-dimensional radial Fourier formula: for an odd Schwartz function
$f \in \mathcal{S}(\mathbb{R})$ and the radial Schwartz function $G(x) = g(|x|)$ on $\mathbb{R}^3$
where $t g(t) = f(t)$ ($G(x) = f(|x|) / |x|$ for $x \ne 0$), one has
$\widehat{G}(\xi) = \frac{i \widehat{f}(|\xi|)}{|\xi|}$ for every nonzero
$\xi \in \mathbb{R}^3$. -/
theorem fourier_radialSchwartzCLM_three_of_odd {f : 𝓢(ℝ, ℂ)}
    (hf : ∀ t : ℝ, f (-t) = -f t) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    (𝓕 (radialSchwartzCLM 3 ⟨hadamardCLM ⟨f, mem_vanishingZeroSubmodule_of_odd hf⟩,
        hadamardCLM_mem_evenSchwartzSubmodule_of_odd hf⟩)) ξ =
      Complex.I * (𝓕 f) ‖ξ‖ / (‖ξ‖ : ℂ) := by
  let g : evenSchwartzSubmodule :=
    ⟨hadamardCLM ⟨f, mem_vanishingZeroSubmodule_of_odd hf⟩,
      hadamardCLM_mem_evenSchwartzSubmodule_of_odd hf⟩
  have hf_eq : powMulSchwartz 1 (g : 𝓢(ℝ, ℂ)) = f := by
    ext t; rw [powMulSchwartz_apply, pow_one]
    exact mul_hadamardCLM_apply ⟨f, mem_vanishingZeroSubmodule_of_odd hf⟩ t
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnorm_c : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  change (𝓕 (radialSchwartzCLM 3 g)) ξ = _
  rw [fourier_radialSchwartzCLM_of_ne_zero (by decide : Odd 3) (by omega) g hξ]
  simp only [show 3 - 1 = 2 by omega, show (3 - 3) / 2 = 0 by omega,
    Finset.range_one, Finset.sum_singleton, zero_add, pow_one, betaCoeff_zero_three,
    Complex.ofReal_one, one_mul, iteratedDeriv_one, deriv_fourier_one_dim_apply, hf_eq]
  field_simp [hpi_c, hnorm_c]

/-- Away-from-zero Fourier formula for `oddPartRadialCLM k f` in odd dimensions $k \ge 3$:
for $f \in \mathcal{S}(\mathbb{R})$ and $\xi \in \mathbb{R}^k \setminus \{0\}$,
$\widehat{G}(\xi) = \frac{i}{|\xi|^{k-2}} \sum_{j=0}^{(k-3)/2} \beta_{j,k} |\xi|^j
(\widehat{f}^{(j)}(|\xi|) - (-1)^j \widehat{f}^{(j)}(-|\xi|))$. -/
theorem fourier_oddPartRadialCLM_of_ne_zero {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    (f : 𝓢(ℝ, ℂ)) {ξ : EuclideanSpace ℝ (Fin k)} (hξ : ξ ≠ 0) :
    (𝓕 (oddPartRadialCLM k f)) ξ =
      Complex.I / (‖ξ‖ : ℂ) ^ (k - 2) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (‖ξ‖ : ℂ) ^ j *
            (iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ‖ξ‖ -
              (-1 : ℂ) ^ j * iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-‖ξ‖)) := by
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnorm_c : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  rw [oddPartRadialCLM_def, ContinuousLinearMap.comp_apply,
    fourier_radialSchwartzCLM_of_ne_zero hk_odd hk_ge (oddPartEvenFactorCLM f) hξ]
  have hsum :
      ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (‖ξ‖ : ℂ) ^ (j + 1) *
            iteratedDeriv (j + 1)
              ((𝓕 (oddPartEvenFactorCLM f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ‖ξ‖ =
        (-2 * (Real.pi : ℂ) * Complex.I * (‖ξ‖ : ℂ)) *
          ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
            (betaCoeff j k : ℂ) * (‖ξ‖ : ℂ) ^ j *
              (iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ‖ξ‖ -
                (-1 : ℂ) ^ j * iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-‖ξ‖)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_fourier_oddPartEvenFactorCLM, pow_succ]; ring
  rw [hsum, show k - 1 = (k - 2) + 1 by omega, pow_succ (‖ξ‖ : ℂ) (k - 2)]
  field_simp [hpi_c, hnorm_c]

/-- Origin evaluation of the Fourier transform of `oddPartRadialCLM k f` in odd dimensions
$k \ge 3$: $\widehat{G}(0) = 2 i \alpha_k \widehat{f}^{(k-2)}(0)$. -/
theorem fourier_oddPartRadialCLM_zero {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    (f : 𝓢(ℝ, ℂ)) :
    (𝓕 (oddPartRadialCLM k f)) 0 =
      2 * Complex.I * (alphaCoeff k : ℂ) *
        iteratedDeriv (k - 2) ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 := by
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk2_odd : Odd (k - 2) := by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m - 1, by omega⟩
  rw [oddPartRadialCLM_def, ContinuousLinearMap.comp_apply,
    fourier_radialSchwartzCLM_zero hk_odd hk_ge (oddPartEvenFactorCLM f),
    show k - 1 = (k - 2) + 1 by omega,
    iteratedDeriv_fourier_oddPartEvenFactorCLM_zero_of_odd f hk2_odd]
  field_simp [hpi_c]; ring

/-- If the one-dimensional Fourier transform $\widehat{f}$ is compactly supported, then the
$k$-dimensional Fourier transform of `oddPartRadialCLM k f` is compactly supported for every odd
$k \ge 3$. -/
theorem hasCompactSupport_fourier_oddPartRadialCLM {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) :
    HasCompactSupport
      ((𝓕 (oddPartRadialCLM k f) : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
        EuclideanSpace ℝ (Fin k) → ℂ) := by
  let ψ : ℝ → ℂ := ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hf.isCompact.isBounded
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hsub_tsupp : tsupport ψ ⊆ Metric.closedBall (0 : ℝ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  have hderiv_zero : ∀ {s : ℝ}, R < |s| → ∀ j : ℕ, iteratedDeriv j ψ s = 0 := fun {s} hs j ↦ by
    have hnot : s ∉ tsupport ψ := fun hmem ↦ by
      have hle : |s| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub_tsupp hmem
      linarith
    have hev : ψ =ᶠ[𝓝 s] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with u hu
      exact image_eq_zero_of_notMem_tsupport hu
    exact (hev.iteratedDeriv_eq j).trans (by simp)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) R) fun ξ hξ ↦ ?_
  by_contra hnot_ball
  have hgt : R < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot_ball
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp (hR_pos.trans hgt)
  have habs_pos : R < |‖ξ‖| := by rwa [abs_of_nonneg (norm_nonneg ξ)]
  have habs_neg : R < |-‖ξ‖| := by rwa [abs_neg]
  have hzero : (𝓕 (oddPartRadialCLM k f)) ξ = 0 := by
    rw [fourier_oddPartRadialCLM_of_ne_zero hk_odd hk_ge f hξ_ne]
    have hsum0 : ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
        (betaCoeff j k : ℂ) * (‖ξ‖ : ℂ) ^ j *
          (iteratedDeriv j ψ ‖ξ‖ - (-1 : ℂ) ^ j * iteratedDeriv j ψ (-‖ξ‖)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hderiv_zero habs_pos j, hderiv_zero habs_neg j]; ring
    exact mul_eq_zero_of_right _ hsum0
  exact Function.mem_support.mp hξ hzero

end OriginAndOddPartCorollaries

end Papers.arxiv_2002_02324

end
