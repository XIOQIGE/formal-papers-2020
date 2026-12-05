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

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing

/-!
# Core Definitions for Persistent Fluctuations of Brownian Bees

Canonical definitions for the optimal fluctuation method (OFM) applied to persistent swarm-size
large deviations of $N$ Brownian bees in $\mathbb{R}^d$, following Baruch Meerson and Pavel
Sasorov, *Persistent fluctuations of the swarm size of Brownian bees* (`arXiv:2012.12096v1`,
Phys. Rev. E 103, 032140, 2021).

## Main declarations

* `sphereSurfaceArea`: Surface area $\Omega_d = 2\pi^{d/2}/\Gamma(d/2)$ of the unit sphere in
  $\mathbb{R}^d$.
* `besselProfile`, `besselSecondProfile`, `besselSteadyRadius`: Radial Helmholtz Bessel modes
  $F(r) = J_{d/2-1}(r)/r^{d/2-1}$, $G(r) = Y_{d/2-1}(r)/r^{d/2-1}$, and the deterministic
  steady-state radius $\ell_0(d)$ given by the first positive root of $J_{d/2-1}$.
* `steadyStateDensity`, `paperSteadyStateDensityFormula`: Normalized radial steady-state density
  $U(r)$ and the literal expression with prefactor $(4\pi)^{-1}$ from the preprint.
* `unconstrainedHamiltonianDensity`, `constrainedHamiltonianDensity`: OFM Hamiltonian densities
  $\mathcal{H}_0(q, p)$ and $\mathcal{H}(q, p, \lambda)$.
* `IsTimeDepOFMSolution`, `IsStationaryOFMSolution`, `IsStationaryColeHopfSolution`:
  Time-dependent and stationary OFM PDE systems in physical $(q, p)$ and Cole--Hopf $(Q, P)$
  variables.
* `coleHopfP`, `coleHopfQ`, `invColeHopfP`, `invColeHopfQ`: The Cole--Hopf canonical transformation
  $P = e^p - 1$, $Q = q e^{-p}$ and its inverse.
* `rateActionOriginal`, `rateActionColeHopf`: Large-deviation rate functional $R_d(\ell)$ in
  physical and Cole--Hopf variables.
* `radialLaplacian`, `IsRadialColeHopfSolution`: Radial Laplacian
  $\partial_r^2 + \frac{d-1}{r}\partial_r$ and spherically symmetric stationary Cole--Hopf
  boundary value problem.
* `cubicPotential`, `nearSteadyAmplitudeSq`, `nearSteadyCurvature`, `smallRadiusAsymptotic`:
  1D cubic potential $V(P, \lambda)$, near-steady perturbative coefficients $p_0^2$ and $\alpha_d$,
  and small-$\ell$ rate function asymptotic.
* `largeRadiusLimitingP`, `largeRadiusLimitingQ`, `largeRadiusLimitingMomentum`,
  `largeRadiusLimitingDensity`: Exact 1D large-$\ell$ homoclinic boundary-layer profiles.

## Source correspondence

* `BrownianBees_revision_3.tex`, Sec. I,
  Eqs. (`\ref{deterministicd}`)--(`\ref{outsidex}`).
* `BrownianBees_revision_3.tex`, Sec. II,
  Eqs. (`\ref{conservq}`)--(`\ref{V}`).
* `BrownianBees_revision_3.tex`, Sec. III,
  Eqs. (`\ref{wnlineartheory}`)--(`\ref{qsimple}`).

## Formalization Notes

* In Eq. (`\ref{Ur}`), the denominator of the steady-state profile $U(r)$ carries $4\pi$ instead of
  $\Omega_d = 2\pi^{d/2}/\Gamma(d/2)$; see `Papers/arxiv_2012_12096/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2012_12096

open Real MeasureTheory Metric InnerProductSpace

/-- Surface area $\Omega_d = 2\pi^{d/2} / \Gamma(d/2)$ of the $(d-1)$-dimensional unit sphere in
$\mathbb{R}^d$ (Eq. `conservQr`). -/
noncomputable def sphereSurfaceArea (d : ℕ) : ℝ :=
  2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)

lemma sphereSurfaceArea_def (d : ℕ) :
    sphereSurfaceArea d = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := rfl

/-- Radial Helmholtz mode $F(r) = J_{d/2 - 1}(r) / r^{d/2 - 1}$ for $r > 0$, extended smoothly
at $r = 0$ by $F(0) = (2^{d/2 - 1} \Gamma(d/2))^{-1}$ (Eq. `F`). -/
noncomputable def besselProfile (d : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then (2 ^ ((d : ℝ) / 2 - 1) * Real.Gamma ((d : ℝ) / 2))⁻¹
  else Real.besselJ ((d : ℝ) / 2 - 1) r / r ^ ((d : ℝ) / 2 - 1)

lemma besselProfile_def (d : ℕ) (r : ℝ) :
    besselProfile d r =
      if r = 0 then (2 ^ ((d : ℝ) / 2 - 1) * Real.Gamma ((d : ℝ) / 2))⁻¹
      else Real.besselJ ((d : ℝ) / 2 - 1) r / r ^ ((d : ℝ) / 2 - 1) := rfl

/-- Singular radial Helmholtz mode $G(r) = Y_{d/2 - 1}(r) / r^{d/2 - 1}$ built from the Bessel
function of the second kind (Eq. `G`). -/
noncomputable def besselSecondProfile (d : ℕ) (r : ℝ) : ℝ :=
  Real.besselY ((d : ℝ) / 2 - 1) r / r ^ ((d : ℝ) / 2 - 1)

lemma besselSecondProfile_def (d : ℕ) (r : ℝ) :
    besselSecondProfile d r =
      Real.besselY ((d : ℝ) / 2 - 1) r / r ^ ((d : ℝ) / 2 - 1) := rfl

/-- Deterministic steady-state swarm radius $\ell_0(d)$, defined as the first positive root of
the Bessel function $J_{d/2 - 1}$ (Sec. I). -/
noncomputable def besselSteadyRadius (d : ℕ) : ℝ :=
  Real.besselJOrderZero ((d : ℝ) / 2 - 1) 1

lemma besselSteadyRadius_def (d : ℕ) :
    besselSteadyRadius d = Real.besselJOrderZero ((d : ℝ) / 2 - 1) 1 := rfl

/-- Normalized radial steady-state density $U(r)$ in $d$ dimensions, with unit total mass over the
$d$-dimensional ball of radius $\ell_0(d)$. -/
noncomputable def steadyStateDensity (d : ℕ) (r : ℝ) : ℝ :=
  if r < besselSteadyRadius d then
    besselProfile d r /
      (sphereSurfaceArea d * (besselSteadyRadius d) ^ ((d : ℝ) / 2) *
        Real.besselJ ((d : ℝ) / 2) (besselSteadyRadius d))
  else 0

lemma steadyStateDensity_def (d : ℕ) (r : ℝ) :
    steadyStateDensity d r =
      if r < besselSteadyRadius d then
        besselProfile d r /
          (sphereSurfaceArea d * (besselSteadyRadius d) ^ ((d : ℝ) / 2) *
            Real.besselJ ((d : ℝ) / 2) (besselSteadyRadius d))
      else 0 := rfl

/-- Literal expression for $U(r)$ printed in Eq. (`Ur`) of the preprint with prefactor
$(4\pi)^{-1}$ in place of $(\Omega_d)^{-1}$. -/
noncomputable def paperSteadyStateDensityFormula (d : ℕ) (r : ℝ) : ℝ :=
  if r < besselSteadyRadius d then
    besselProfile d r /
      (4 * Real.pi * (besselSteadyRadius d) ^ ((d : ℝ) / 2) *
        Real.besselJ ((d : ℝ) / 2) (besselSteadyRadius d))
  else 0

lemma paperSteadyStateDensityFormula_def (d : ℕ) (r : ℝ) :
    paperSteadyStateDensityFormula d r =
      if r < besselSteadyRadius d then
        besselProfile d r /
          (4 * Real.pi * (besselSteadyRadius d) ^ ((d : ℝ) / 2) *
            Real.besselJ ((d : ℝ) / 2) (besselSteadyRadius d))
      else 0 := rfl

/-- Unconstrained OFM Hamiltonian density $\mathcal{H}_0(q, p) = (e^p - 1)q -
\nabla q \cdot \nabla p + q|\nabla p|^2$ on $\mathbb{R}^d$ (Eq. `H0am`). -/
noncomputable def unconstrainedHamiltonianDensity {d : ℕ}
    (q p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.exp (p x) - 1) * q x - inner ℝ (gradient q x) (gradient p x) +
    q x * ‖gradient p x‖ ^ 2

lemma unconstrainedHamiltonianDensity_def {d : ℕ}
    (q p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    unconstrainedHamiltonianDensity q p x =
      (Real.exp (p x) - 1) * q x - inner ℝ (gradient q x) (gradient p x) +
        q x * ‖gradient p x‖ ^ 2 := rfl

/-- Constrained OFM Hamiltonian density
$\mathcal{H}(q, p, \lambda) = \mathcal{H}_0(q, p) + \lambda q$
accommodating total-mass conservation (Eq. `Ham`). -/
noncomputable def constrainedHamiltonianDensity {d : ℕ}
    (q p : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  unconstrainedHamiltonianDensity q p x + lam * q x

lemma constrainedHamiltonianDensity_def {d : ℕ}
    (q p : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    constrainedHamiltonianDensity q p lam x =
      unconstrainedHamiltonianDensity q p x + lam * q x := rfl

/-- Time-dependent OFM system on $0 \le t \le T$ inside the moving ball $|\mathbf{x}| < L(t)$ with
absorbing boundary conditions and conserved unit mass (Eqs. `conservq`, `q1`, `p1`,
`absorbingwall`). -/
def IsTimeDepOFMSolution (d : ℕ) (q p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → ℝ) (L : ℝ → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, 0 < L t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
    deriv (fun s ↦ q s x) t =
      q t x * Real.exp (p t x) +
        fderivDivergence (fun y ↦ gradient (q t) y - (2 * q t y) • gradient (p t) y) x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
    deriv (fun s ↦ p s x) t =
      -(Real.exp (p t x) - 1) - laplacianWithin (p t) Set.univ x -
        ‖gradient (p t) x‖ ^ 2 - lam t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) (L t),
    q t x = 0 ∧ p t x = 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t), q t x = 1)

lemma isTimeDepOFMSolution_def (d : ℕ) (q p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → ℝ) (L : ℝ → ℝ) (T : ℝ) :
    IsTimeDepOFMSolution d q p lam L T ↔
      (∀ t ∈ Set.Icc (0 : ℝ) T, 0 < L t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        deriv (fun s ↦ q s x) t =
          q t x * Real.exp (p t x) +
            fderivDivergence (fun y ↦ gradient (q t) y - (2 * q t y) • gradient (p t) y) x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (L t),
        deriv (fun s ↦ p s x) t =
          -(Real.exp (p t x) - 1) - laplacianWithin (p t) Set.univ x -
            ‖gradient (p t) x‖ ^ 2 - lam t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) (L t),
        q t x = 0 ∧ p t x = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) (L t), q t x = 1) := Iff.rfl

/-- Stationary OFM system on the ball $|\mathbf{x}| < \ell$ in physical variables $(q, p)$
(Eqs. `eqq1`, `eqp1`, `conservq`, `absorbingwall`). -/
def IsStationaryOFMSolution (d : ℕ) (q p : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam ell : ℝ) : Prop :=
  0 < ell ∧
  (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
    q x * Real.exp (p x) +
      fderivDivergence (fun y ↦ gradient q y - (2 * q y) • gradient p y) x = 0) ∧
  (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
    -(Real.exp (p x) - 1) - laplacianWithin p Set.univ x - ‖gradient p x‖ ^ 2 = lam) ∧
  (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) ell, q x = 0 ∧ p x = 0) ∧
  (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, q x = 1)

lemma isStationaryOFMSolution_def (d : ℕ) (q p : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam ell : ℝ) :
    IsStationaryOFMSolution d q p lam ell ↔
      0 < ell ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
        q x * Real.exp (p x) +
          fderivDivergence (fun y ↦ gradient q y - (2 * q y) • gradient p y) x = 0) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
        -(Real.exp (p x) - 1) - laplacianWithin p Set.univ x - ‖gradient p x‖ ^ 2 = lam) ∧
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) ell, q x = 0 ∧ p x = 0) ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, q x = 1) := Iff.rfl

/-- Cole--Hopf momentum variable $P = e^p - 1$ (Sec. II). -/
noncomputable def coleHopfP (p : ℝ) : ℝ := Real.exp p - 1

lemma coleHopfP_def (p : ℝ) : coleHopfP p = Real.exp p - 1 := rfl

/-- Cole--Hopf density variable $Q = q e^{-p}$ (Sec. II). -/
noncomputable def coleHopfQ (q p : ℝ) : ℝ := q * Real.exp (-p)

lemma coleHopfQ_def (q p : ℝ) : coleHopfQ q p = q * Real.exp (-p) := rfl

/-- Inverse Cole--Hopf momentum map $p = \ln(P + 1)$ for $P > -1$. -/
noncomputable def invColeHopfP (P : ℝ) : ℝ := Real.log (P + 1)

lemma invColeHopfP_def (P : ℝ) : invColeHopfP P = Real.log (P + 1) := rfl

/-- Inverse Cole--Hopf density map $q = Q(P + 1)$. -/
def invColeHopfQ (Q P : ℝ) : ℝ := Q * (P + 1)

lemma invColeHopfQ_def (Q P : ℝ) : invColeHopfQ Q P = Q * (P + 1) := rfl

/-- Stationary OFM system in Cole--Hopf variables $(Q, P)$ on the ball $|\mathbf{x}| < \ell$
(Eqs. `eqQ2`, `eqP2`, `BCsedge2`, `conservQ`). -/
def IsStationaryColeHopfSolution (d : ℕ) (Q P : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam ell : ℝ) : Prop :=
  0 < ell ∧
  (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
    laplacianWithin Q Set.univ x + (2 * P x + 1 + lam) * Q x = 0) ∧
  (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
    laplacianWithin P Set.univ x + (P x + 1) * (P x + lam) = 0) ∧
  (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) ell, Q x = 0 ∧ P x = 0) ∧
  (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, Q x * (P x + 1) = 1)

lemma isStationaryColeHopfSolution_def (d : ℕ) (Q P : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam ell : ℝ) :
    IsStationaryColeHopfSolution d Q P lam ell ↔
      0 < ell ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
        laplacianWithin Q Set.univ x + (2 * P x + 1 + lam) * Q x = 0) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ell,
        laplacianWithin P Set.univ x + (P x + 1) * (P x + lam) = 0) ∧
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) ell, Q x = 0 ∧ P x = 0) ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell, Q x * (P x + 1) = 1) := Iff.rfl

/-- Stationary large-deviation rate functional $R_d(\ell)$ in physical variables $(q, p)$
(Eq. `action`). -/
noncomputable def rateActionOriginal (d : ℕ) (q p : EuclideanSpace ℝ (Fin d) → ℝ)
    (ell : ℝ) : ℝ :=
  ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell,
    (q x * (p x * Real.exp (p x) - Real.exp (p x) + 1) + q x * ‖gradient p x‖ ^ 2)

lemma rateActionOriginal_def (d : ℕ) (q p : EuclideanSpace ℝ (Fin d) → ℝ) (ell : ℝ) :
    rateActionOriginal d q p ell =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell,
        (q x * (p x * Real.exp (p x) - Real.exp (p x) + 1) + q x * ‖gradient p x‖ ^ 2) := rfl

/-- Stationary large-deviation rate functional $R_d(\ell)$ in Cole--Hopf variables $(Q, P)$
(Eq. `snewvar`). -/
noncomputable def rateActionColeHopf (d : ℕ) (Q P : EuclideanSpace ℝ (Fin d) → ℝ)
    (ell : ℝ) : ℝ :=
  -∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell,
    (Q x * (P x + P x ^ 2) - inner ℝ (gradient P x) (gradient Q x))

lemma rateActionColeHopf_def (d : ℕ) (Q P : EuclideanSpace ℝ (Fin d) → ℝ) (ell : ℝ) :
    rateActionColeHopf d Q P ell =
      -∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) ell,
        (Q x * (P x + P x ^ 2) - inner ℝ (gradient P x) (gradient Q x)) := rfl

/-- Radial Laplacian operator $\nabla_r^2 f(r) = f''(r) + \frac{d-1}{r} f'(r)$ in $d$
dimensions (Sec. II). -/
noncomputable def radialLaplacian (d : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + ((d : ℝ) - 1) / r * deriv f r

lemma radialLaplacian_def (d : ℕ) (f : ℝ → ℝ) (r : ℝ) :
    radialLaplacian d f r = deriv (deriv f) r + ((d : ℝ) - 1) / r * deriv f r := rfl

/-- Spherically symmetric stationary Cole--Hopf boundary value problem on $(0, \ell)$
(Eqs. `eqQ2`, `eqP2`, `BCsedge2`, `conservQr`). -/
def IsRadialColeHopfSolution (d : ℕ) (Q P : ℝ → ℝ) (lam ell : ℝ) : Prop :=
  0 < ell ∧
  (∀ r ∈ Set.Ioo (0 : ℝ) ell, radialLaplacian d Q r + (2 * P r + 1 + lam) * Q r = 0) ∧
  (∀ r ∈ Set.Ioo (0 : ℝ) ell, radialLaplacian d P r + (P r + 1) * (P r + lam) = 0) ∧
  Q ell = 0 ∧ P ell = 0 ∧
  sphereSurfaceArea d * ∫ r in (0 : ℝ)..ell, r ^ (d - 1) * Q r * (P r + 1) = 1

lemma isRadialColeHopfSolution_def (d : ℕ) (Q P : ℝ → ℝ) (lam ell : ℝ) :
    IsRadialColeHopfSolution d Q P lam ell ↔
      0 < ell ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) ell, radialLaplacian d Q r + (2 * P r + 1 + lam) * Q r = 0) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) ell, radialLaplacian d P r + (P r + 1) * (P r + lam) = 0) ∧
      Q ell = 0 ∧ P ell = 0 ∧
      sphereSurfaceArea d * ∫ r in (0 : ℝ)..ell, r ^ (d - 1) * Q r * (P r + 1) = 1 := Iff.rfl

/-- Effective cubic potential $V(P, \lambda) = \frac{1}{3}P^3 + \frac{1+\lambda}{2}P^2 + \lambda P$
governing the 1D mechanical conservation law (Eq. `V`). -/
noncomputable def cubicPotential (P lam : ℝ) : ℝ :=
  (1 / 3 : ℝ) * P ^ 3 + ((1 + lam) / 2) * P ^ 2 + lam * P

lemma cubicPotential_def (P lam : ℝ) :
    cubicPotential P lam =
      (1 / 3 : ℝ) * P ^ 3 + ((1 + lam) / 2) * P ^ 2 + lam * P := rfl

/-- Squared leading-order momentum amplitude $p_0^2$ in the near-steady regime
$|\ell - \ell_0| \ll \ell_0$ (Eq. `p0d`). -/
noncomputable def nearSteadyAmplitudeSq (d : ℕ) : ℝ :=
  (∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * besselProfile d r) /
    (2 ^ ((d : ℝ) - 2) * (Real.Gamma ((d : ℝ) / 2)) ^ 2 *
      ∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * (besselProfile d r) ^ 3)

lemma nearSteadyAmplitudeSq_def (d : ℕ) :
    nearSteadyAmplitudeSq d =
      (∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * besselProfile d r) /
        (2 ^ ((d : ℝ) - 2) * (Real.Gamma ((d : ℝ) / 2)) ^ 2 *
          ∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * (besselProfile d r) ^ 3) := rfl

/-- Quadratic curvature coefficient $\alpha_d$ of the rate function $R_d(\ell) \simeq
\alpha_d (\ell - \ell_0)^2$ near $\ell = \ell_0$ (Eq. `alphad`). -/
noncomputable def nearSteadyCurvature (d : ℕ) : ℝ :=
  (deriv (besselProfile d) (besselSteadyRadius d)) ^ 2 /
    ((Real.pi * besselSecondProfile d (besselSteadyRadius d)) ^ 2 *
      (∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * besselProfile d r) *
      (∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * (besselProfile d r) ^ 3))

lemma nearSteadyCurvature_def (d : ℕ) :
    nearSteadyCurvature d =
      (deriv (besselProfile d) (besselSteadyRadius d)) ^ 2 /
        ((Real.pi * besselSecondProfile d (besselSteadyRadius d)) ^ 2 *
          (∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * besselProfile d r) *
          (∫ r in (0 : ℝ)..(besselSteadyRadius d), r ^ (d - 1) * (besselProfile d r) ^ 3)) := rfl

/-- Two-term small-radius asymptotic $\ell_0^2 / \ell^2 - 2 / (\sqrt{\alpha_d}\,\ell)$ of the rate
function $R_d(\ell)$ for $\ell \ll \ell_0$ (Eq. `ellsmall`). -/
noncomputable def smallRadiusAsymptotic (d : ℕ) (ell : ℝ) : ℝ :=
  (besselSteadyRadius d) ^ 2 / ell ^ 2 - 2 / (Real.sqrt (nearSteadyCurvature d) * ell)

lemma smallRadiusAsymptotic_def (d : ℕ) (ell : ℝ) :
    smallRadiusAsymptotic d ell =
      (besselSteadyRadius d) ^ 2 / ell ^ 2 -
        2 / (Real.sqrt (nearSteadyCurvature d) * ell) := rfl

/-- Limiting 1D Cole--Hopf momentum profile $P(\xi) = -1 + \mathrm{sech}^2(\xi / \sqrt{6})$ for
$\ell \gg \ell_0$ and $\xi = x - \ell \le 0$ (Eq. `Psimple`). -/
noncomputable def largeRadiusLimitingP (xi : ℝ) : ℝ :=
  -1 + (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2

lemma largeRadiusLimitingP_def (xi : ℝ) :
    largeRadiusLimitingP xi = -1 + (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2 := rfl

/-- Limiting 1D Cole--Hopf density profile
$Q(\xi) = -\sqrt{2/3}\tanh(\xi/\sqrt{6})\,\mathrm{sech}^2(\xi/\sqrt{6})$ for $\ell \gg \ell_0$
(Eq. `Qsimple`). -/
noncomputable def largeRadiusLimitingQ (xi : ℝ) : ℝ :=
  -Real.sqrt (2 / 3) * Real.tanh (xi / Real.sqrt 6) * (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2

lemma largeRadiusLimitingQ_def (xi : ℝ) :
    largeRadiusLimitingQ xi =
      -Real.sqrt (2 / 3) * Real.tanh (xi / Real.sqrt 6) *
        (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 2 := rfl

/-- Limiting 1D physical momentum profile $p(\xi) = 2 \ln \mathrm{sech}(\xi / \sqrt{6})$ for
$\ell \gg \ell_0$ (Eq. `psimple`). -/
noncomputable def largeRadiusLimitingMomentum (xi : ℝ) : ℝ :=
  2 * Real.log (Real.cosh (xi / Real.sqrt 6))⁻¹

lemma largeRadiusLimitingMomentum_def (xi : ℝ) :
    largeRadiusLimitingMomentum xi = 2 * Real.log (Real.cosh (xi / Real.sqrt 6))⁻¹ := rfl

/-- Limiting 1D physical gas density profile
$q(\xi) = -\sqrt{2/3}\tanh(\xi/\sqrt{6})\,\mathrm{sech}^4(\xi/\sqrt{6})$ for $\ell \gg \ell_0$
(Eq. `qsimple`). -/
noncomputable def largeRadiusLimitingDensity (xi : ℝ) : ℝ :=
  -Real.sqrt (2 / 3) * Real.tanh (xi / Real.sqrt 6) * (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 4

lemma largeRadiusLimitingDensity_def (xi : ℝ) :
    largeRadiusLimitingDensity xi =
      -Real.sqrt (2 / 3) * Real.tanh (xi / Real.sqrt 6) *
        (Real.cosh (xi / Real.sqrt 6))⁻¹ ^ 4 := rfl

end Papers.arxiv_2012_12096

end
