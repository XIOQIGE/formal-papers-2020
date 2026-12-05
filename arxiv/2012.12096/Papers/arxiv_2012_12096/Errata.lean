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

public import Papers.arxiv_2012_12096.SteadyState
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section I Prefactor Erratum for the $d$-Dimensional Steady-State Density

In Section I (`BrownianBees_revision_3.tex`, lines 117--120, Eq. (`\ref{Ur}`)), the stationary
density profile of the $d$-dimensional Brownian bees problem is printed as
$$U(r) = \frac{F(r)}{4\pi \ell_0^{d/2} J_{d/2}(\ell_0)}, \qquad r < \ell_0,$$
with a three-dimensional solid-angle factor $4\pi$ in place of the $d$-dimensional unit-sphere
surface area $\Omega_d = 2\pi^{d/2}/\Gamma(d/2)$ required by the unit-mass condition
$\Omega_d \int_0^{\ell_0} r^{d-1} U(r)\,dr = 1$ (Eqs. (`\ref{deterministicd}`),
(`\ref{conservQr}`)). While the printed expression coincides with the normalized steady state in
$d = 3$ dimensions ($\Omega_3 = 4\pi$), in $d = 1$ dimension ($\Omega_1 = 2$, $\ell_0(1) = \pi/2$)
it evaluates to $\frac{1}{4\pi}\cos x$ rather than Eq. (`\ref{Ux}`)'s $\frac{1}{2}\cos x$, giving
total mass $1/(2\pi) \ne 1$.

## Main declarations

* `paperSteadyStateDensityFormula_eq_steadyStateDensity_three`: Exact agreement between the
  printed formula and the normalized steady state in $d = 3$ dimensions.
* `paperSteadyStateDensityFormula_eq_ratio`: General scaling relation comparing the printed
  expression with `steadyStateDensity d r`.
* `paperSteadyStateDensityFormula_one_eq`: Explicit $d = 1$ evaluation
  `paperSteadyStateDensityFormula 1 |x| = (1 / (4 * Real.pi)) * Real.cos x` on $|x| < \pi/2$.
* `integral_paperSteadyStateDensityFormula_one_eq`,
  `integral_paperSteadyStateDensityFormula_one_ne_one`: Exact 1D mass $1/(2\pi)$ and counterexample
  showing violation of unit total mass on $(-\pi/2, \pi/2)$.

## Source correspondence

* `BrownianBees_revision_3.tex`, Sec. I, Eqs. (`\ref{deterministicd}`),
  (`\ref{Ur}`), and (`\ref{Ux}`).
-/

public section

namespace Papers.arxiv_2012_12096

open Real MeasureTheory Filter Set

/-- Outside $r < \ell_0(d)$, the printed formula in Eq. (`\ref{outside}`) vanishes identically. -/
theorem paperSteadyStateDensityFormula_eq_zero_of_le {d : ℕ} {r : ℝ}
    (hr : besselSteadyRadius d ≤ r) :
    paperSteadyStateDensityFormula d r = 0 := by
  rw [paperSteadyStateDensityFormula_def]
  simp [not_lt.mpr hr]

/-- In $d = 3$ dimensions, where $\Omega_3 = 4\pi$, the printed Eq. (`\ref{Ur}`) agrees with the
normalized steady-state density `steadyStateDensity 3 r` everywhere. -/
theorem paperSteadyStateDensityFormula_eq_steadyStateDensity_three (r : ℝ) :
    paperSteadyStateDensityFormula 3 r = steadyStateDensity 3 r := by
  rw [paperSteadyStateDensityFormula_def, steadyStateDensity_def, sphereSurfaceArea_three]

/-- Across all dimensions $d \ge 1$, the printed formula differs from the normalized steady-state
density by the constant factor $\Omega_d / (4\pi)$. -/
theorem paperSteadyStateDensityFormula_eq_ratio {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    paperSteadyStateDensityFormula d r =
      (sphereSurfaceArea d / (4 * Real.pi)) * steadyStateDensity d r := by
  rw [paperSteadyStateDensityFormula_def, steadyStateDensity_def]
  split_ifs with hr
  · have hOmega : sphereSurfaceArea d ≠ 0 := (sphereSurfaceArea_pos hd).ne'
    have hpi : Real.pi ≠ 0 := pi_ne_zero
    field_simp [hOmega, hpi]
  · ring

/-- In $d = 1$ dimension, evaluating the literal prefactor
$(4\pi \ell_0^{1/2} J_{1/2}(\ell_0))^{-1}$ of Eq. (`\ref{Ur}`) on $|x| < \pi/2$ yields
$(4\pi)^{-1} \cos x$ instead of $\frac{1}{2}\cos x$ in Eq. (`\ref{Ux}`). -/
theorem paperSteadyStateDensityFormula_one_eq {x : ℝ} (hx : |x| < Real.pi / 2) :
    paperSteadyStateDensityFormula 1 |x| = (1 / (4 * Real.pi)) * Real.cos x := by
  rw [paperSteadyStateDensityFormula_eq_ratio (le_refl 1), sphereSurfaceArea_one,
    steadyStateDensity_one_eq_half_cos hx]
  have hpi : Real.pi ≠ 0 := pi_ne_zero
  field_simp [hpi]

/-- Integrating the literal Eq. (`\ref{Ur}`) expression for $d = 1$ across $(-\pi/2, \pi/2)$
produces total mass $1 / (2\pi)$. -/
theorem integral_paperSteadyStateDensityFormula_one_eq :
    ∫ x in (-Real.pi / 2)..(Real.pi / 2), paperSteadyStateDensityFormula 1 |x| =
      1 / (2 * Real.pi) := by
  have hle : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [pi_pos]
  have hcongr : ∀ᵐ x ∂volume, x ∈ uIoc (-Real.pi / 2) (Real.pi / 2) →
      paperSteadyStateDensityFormula 1 |x| = (1 / (4 * Real.pi)) * Real.cos x := by
    rw [ae_iff]
    have hsub : {x | ¬ (x ∈ uIoc (-Real.pi / 2) (Real.pi / 2) →
        paperSteadyStateDensityFormula 1 |x| = (1 / (4 * Real.pi)) * Real.cos x)} ⊆
        {Real.pi / 2} := by
      intro x hx
      simp only [mem_ofPred_eq, not_imp, uIoc_of_le hle, mem_Ioc] at hx
      rcases eq_or_lt_of_le hx.1.2 with rfl | hlt
      · exact mem_singleton _
      · exact False.elim
          (hx.2 (paperSteadyStateDensityFormula_one_eq
            (abs_lt.mpr ⟨by linarith [hx.1.1], hlt⟩)))
    exact measure_mono_null hsub volume_singleton
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul,
    integral_cos]
  have hneg : -Real.pi / 2 = -(Real.pi / 2) := by ring
  rw [hneg, sin_neg, sin_pi_div_two]
  have hpi : Real.pi ≠ 0 := pi_ne_zero
  field_simp [hpi]
  ring

/-- Counterexample in $d = 1$: the literal prefactor $(4\pi)^{-1}$ in Eq. (`\ref{Ur}`)
violates the unit-mass normalization $\int_{-\ell_0}^{\ell_0} U(x)\,dx = 1$ of
Eq. (`\ref{deterministicd}`). -/
theorem integral_paperSteadyStateDensityFormula_one_ne_one :
    ∫ x in (-Real.pi / 2)..(Real.pi / 2), paperSteadyStateDensityFormula 1 |x| ≠ 1 := by
  rw [integral_paperSteadyStateDensityFormula_one_eq]
  have hgt : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlt : 1 / (2 * Real.pi) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact hlt.ne

end Papers.arxiv_2012_12096

end
