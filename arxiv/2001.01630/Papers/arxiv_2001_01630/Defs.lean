module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Øystein S. Klemetsdal, Atgeirr F.
   Rasmussen, Olav Møyner, Knut-Andreas Lie, "Efficient Reordered Nonlinear Gauss--Seidel Solvers
   With Higher Order For Black-Oil Models", arXiv:2001.01630, https://arxiv.org/abs/2001.01630v1,
   DOI: https://doi.org/10.1007/s10596-019-09844-5. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Data.Fin.ScaledMonomial
public import PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation

/-!
# Core Definitions for Reordered Higher-Order dG Black-Oil Solvers

Core geometric, physical, polynomial, discretization, and graph-theoretic definitions for
Øystein S. Klemetsdal, Atgeirr F. Rasmussen, Olav Møyner, and Knut-Andreas Lie,
*"Efficient Reordered Nonlinear Gauss--Seidel Solvers With Higher Order For Black-Oil Models"*,
*Computational Geosciences* (`arXiv:2001.01630v1`).

## Main declarations

* **Spatial calculus operators**: `Papers.arxiv_2001_01630.spatialGrad`,
  `Papers.arxiv_2001_01630.spatialDiv`.
* **Three-phase black-oil conservation laws & sequential splitting**: `Phase`, `phaseMobility`,
  `darcyVelocity`, `darcyVelocityField`, `IsSaturationClosed`, `HasCapillaryClosure`,
  `blackOilStorage`, `blackOilFlux`, `blackOilSource`, `blackOilPDEResidual`,
  `blackOilSemiDiscreteResidual`, `pressureWeight`, `pressureSemiDiscreteResidual`,
  `totalMobility`, `fractionalFlow`, `totalVelocity`, `coreyQuadraticRelPerm`.
* **Polyhedral cell and grid geometry**: `PolyhedralCell`, `PolyhedralGrid`, `interfaceFlux`.
* **Discontinuous Galerkin weak residuals, Legendre basis, cubature, velocity interpolation, and
  order reduction**: `upwindScalar`, `dgAccumulation`, `dgFluxFunctional`, `dgSourceFunctional`,
  `dgCellResidual`, `scaledLegendreMvPoly`, `scaledLegendrePoly`, `cellLegendreBasis`,
  `momentMatrix`, `momentRHS`, `mimeticCellVelocity`, `cellAverage`, `shouldReduceOrder`,
  `orderReducedCellField`.
* **Intercell flux digraphs and localized nonlinear Gauss--Seidel sweeps**:
  `upstreamNeighbors`, `downstreamNeighbors`, `fluxDigraph`, `quadratureFluxDigraph`,
  `gaussSeidelCellStep`, `gaussSeidelSweep`.

## Source correspondence

* `paper.tex` (`arXiv:2001.01630v1`):
  - Section 2: `Phase`, `phaseMobility`, `darcyVelocity`,
    `darcyVelocityField`, `IsSaturationClosed`, `HasCapillaryClosure`, `blackOilStorage`,
    `blackOilFlux`, `blackOilSource`, `blackOilPDEResidual`.
  - Section 3: `blackOilSemiDiscreteResidual`, `pressureWeight`,
    `pressureSemiDiscreteResidual`, `totalMobility`, `fractionalFlow`, `totalVelocity`,
    `interfaceFlux`.
  - Section 4:
    `PolyhedralCell`, `PolyhedralGrid`, `upwindScalar`, `dgAccumulation`, `dgFluxFunctional`,
    `dgSourceFunctional`, `dgCellResidual`, `scaledLegendreMvPoly`, `scaledLegendrePoly`,
    `cellLegendreBasis`, `momentMatrix`, `momentRHS`, `mimeticCellVelocity`, `cellAverage`,
    `shouldReduceOrder`, `orderReducedCellField`.
  - Sections 5–6 and Section 7.2: `upstreamNeighbors`, `downstreamNeighbors`,
    `fluxDigraph`, `quadratureFluxDigraph`, `gaussSeidelCellStep`, `gaussSeidelSweep`,
    `coreyQuadraticRelPerm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open PaperLib

namespace Papers.arxiv_2001_01630

/-! ### 1. Spatial Differential Operators on `Fin d → ℝ` -/

/-- Spatial gradient $\nabla f(\vec{x}) \in \mathbb{R}^d$ of a scalar field
$f : \mathbb{R}^d \to \mathbb{R}$ via directional Fréchet derivatives along coordinate axes. -/
def spatialGrad {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun m ↦ fderiv ℝ f x (Pi.single m 1)

theorem spatialGrad_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    spatialGrad f x = fun m ↦ fderiv ℝ f x (Pi.single m 1) := rfl

@[simp, grind =]
theorem spatialGrad_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (m : Fin d) :
    spatialGrad f x m = fderiv ℝ f x (Pi.single m 1) := rfl

/-- Spatial divergence $\nabla \cdot \vec{w}(\vec{x}) = \sum_{m=1}^d \partial_{x_m} w_m(\vec{x})$
of a vector field $\vec{w} : \mathbb{R}^d \to \mathbb{R}^d$. -/
def spatialDiv {d : ℕ} (w : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  ∑ m : Fin d, fderiv ℝ (fun y ↦ w y m) x (Pi.single m 1)

theorem spatialDiv_def {d : ℕ} (w : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    spatialDiv w x = ∑ m : Fin d, fderiv ℝ (fun y ↦ w y m) x (Pi.single m 1) := rfl

/-! ### 2. Three-Phase Black-Oil Model & Sequential Splitting -/

/-- Fluid phases and pseudo-components of the three-phase black-oil model:
aqueous (`water`), oleic (`oil`), and gaseous (`gas`). -/
inductive Phase : Type
  | water
  | oil
  | gas
  deriving DecidableEq, Repr

/-- Enumeration of the three black-oil fluid phases. -/
instance instFintypePhase : Fintype Phase where
  elems := {.water, .oil, .gas}
  complete α := by cases α <;> simp

@[simp]
theorem card_phase : Fintype.card Phase = 3 := rfl

/-- Finite sum over `Phase` expands to `water + oil + gas`. -/
theorem sum_phase {M : Type*} [AddCommMonoid M] (g : Phase → M) :
    ∑ α : Phase, g α = g .water + g .oil + g .gas := by
  change (({.water, .oil, .gas} : Finset Phase).sum g) = _
  simp [add_assoc]

/-- Phase mobility $\lambda_\alpha = k_{r\alpha} / \mu_\alpha$. -/
def phaseMobility (kr μ : ℝ) : ℝ := kr / μ

theorem phaseMobility_def (kr μ : ℝ) : phaseMobility kr μ = kr / μ := rfl

@[simp]
theorem phaseMobility_zero_left (μ : ℝ) : phaseMobility 0 μ = 0 := zero_div μ

/-- Pointwise multiphase Darcy velocity
$\vec{v}_\alpha = -\lambda_\alpha \mathsf{K}(\nabla p_\alpha - \rho_\alpha g \nabla z)$. -/
def darcyVelocity {d : ℕ} (lam : ℝ) (K : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (gradP gradZ : Fin d → ℝ) (ρ g : ℝ) : Fin d → ℝ :=
  -(lam • K (gradP - (ρ * g) • gradZ))

theorem darcyVelocity_def {d : ℕ} (lam : ℝ) (K : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (gradP gradZ : Fin d → ℝ) (ρ g : ℝ) :
    darcyVelocity lam K gradP gradZ ρ g = -(lam • K (gradP - (ρ * g) • gradZ)) := rfl

@[simp, grind =]
theorem darcyVelocity_apply {d : ℕ} (lam : ℝ) (K : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (gradP gradZ : Fin d → ℝ) (ρ g : ℝ) (m : Fin d) :
    darcyVelocity lam K gradP gradZ ρ g m = -(lam * K (gradP - (ρ * g) • gradZ) m) := rfl

/-- Spatial multiphase Darcy velocity field
$\vec{v}_\alpha(\vec{x}) = -\lambda_\alpha(\vec{x})\,\mathsf{K}(\vec{x})
(\nabla p_\alpha(\vec{x}) - \rho_\alpha(\vec{x}) g \nabla z(\vec{x}))$. -/
def darcyVelocityField {d : ℕ} (lam : (Fin d → ℝ) → ℝ)
    (K : (Fin d → ℝ) → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (p z ρ : (Fin d → ℝ) → ℝ) (g : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  darcyVelocity (lam x) (K x) (spatialGrad p x) (spatialGrad z x) (ρ x) g

theorem darcyVelocityField_def {d : ℕ} (lam : (Fin d → ℝ) → ℝ)
    (K : (Fin d → ℝ) → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (p z ρ : (Fin d → ℝ) → ℝ) (g : ℝ) (x : Fin d → ℝ) :
    darcyVelocityField lam K p z ρ g x =
      darcyVelocity (lam x) (K x) (spatialGrad p x) (spatialGrad z x) (ρ x) g := rfl

/-- Pore-space saturation closure $S_w + S_o + S_g = 1$. -/
def IsSaturationClosed (S : Phase → ℝ) : Prop :=
  S .water + S .oil + S .gas = 1

theorem isSaturationClosed_def (S : Phase → ℝ) :
    IsSaturationClosed S = (S .water + S .oil + S .gas = 1) := rfl

@[grind =]
theorem isSaturationClosed_iff {S : Phase → ℝ} :
    IsSaturationClosed S ↔ S .water + S .oil + S .gas = 1 := Iff.rfl

/-- Capillary-pressure closure $p_o = p_w + P_{cow}(S_w, S_o)$ and
$p_g = p_o + P_{cgo}(S_o, S_g)$. -/
def HasCapillaryClosure (Pcow Pcgo : ℝ → ℝ → ℝ) (S p : Phase → ℝ) : Prop :=
  p .oil = p .water + Pcow (S .water) (S .oil) ∧
    p .gas = p .oil + Pcgo (S .oil) (S .gas)

theorem hasCapillaryClosure_def (Pcow Pcgo : ℝ → ℝ → ℝ) (S p : Phase → ℝ) :
    HasCapillaryClosure Pcow Pcgo S p =
      (p .oil = p .water + Pcow (S .water) (S .oil) ∧
        p .gas = p .oil + Pcgo (S .oil) (S .gas)) := rfl

@[grind =]
theorem hasCapillaryClosure_iff {Pcow Pcgo : ℝ → ℝ → ℝ} {S p : Phase → ℝ} :
    HasCapillaryClosure Pcow Pcgo S p ↔
      p .oil = p .water + Pcow (S .water) (S .oil) ∧
        p .gas = p .oil + Pcgo (S .oil) (S .gas) := Iff.rfl

/-- Conserved pseudo-component accumulation per unit bulk volume:
$\phi b_w S_w$ (water), $\phi(b_o S_o + b_g r_v S_g)$ (oil), and
$\phi(b_g S_g + b_o r_s S_o)$ (gas). -/
def blackOilStorage (c : Phase) (φ : ℝ) (b S : Phase → ℝ) (rs rv : ℝ) : ℝ :=
  match c with
  | .water => φ * b .water * S .water
  | .oil => φ * (b .oil * S .oil + b .gas * rv * S .gas)
  | .gas => φ * (b .gas * S .gas + b .oil * rs * S .oil)

@[simp, grind =]
theorem blackOilStorage_water (φ : ℝ) (b S : Phase → ℝ) (rs rv : ℝ) :
    blackOilStorage .water φ b S rs rv = φ * b .water * S .water := rfl

@[simp, grind =]
theorem blackOilStorage_oil (φ : ℝ) (b S : Phase → ℝ) (rs rv : ℝ) :
    blackOilStorage .oil φ b S rs rv = φ * (b .oil * S .oil + b .gas * rv * S .gas) := rfl

@[simp, grind =]
theorem blackOilStorage_gas (φ : ℝ) (b S : Phase → ℝ) (rs rv : ℝ) :
    blackOilStorage .gas φ b S rs rv = φ * (b .gas * S .gas + b .oil * rs * S .oil) := rfl

/-- Conserved pseudo-component Darcy flux:
$b_w \vec{v}_w$ (water), $b_o \vec{v}_o + b_g r_v \vec{v}_g$ (oil), and
$b_g \vec{v}_g + b_o r_s \vec{v}_o$ (gas). -/
def blackOilFlux {d : ℕ} (c : Phase) (b : Phase → ℝ) (rs rv : ℝ)
    (v : Phase → Fin d → ℝ) : Fin d → ℝ :=
  match c with
  | .water => b .water • v .water
  | .oil => b .oil • v .oil + (b .gas * rv) • v .gas
  | .gas => b .gas • v .gas + (b .oil * rs) • v .oil

@[simp, grind =]
theorem blackOilFlux_water {d : ℕ} (b : Phase → ℝ) (rs rv : ℝ) (v : Phase → Fin d → ℝ) :
    blackOilFlux .water b rs rv v = b .water • v .water := rfl

@[simp, grind =]
theorem blackOilFlux_oil {d : ℕ} (b : Phase → ℝ) (rs rv : ℝ) (v : Phase → Fin d → ℝ) :
    blackOilFlux .oil b rs rv v = b .oil • v .oil + (b .gas * rv) • v .gas := rfl

@[simp, grind =]
theorem blackOilFlux_gas {d : ℕ} (b : Phase → ℝ) (rs rv : ℝ) (v : Phase → Fin d → ℝ) :
    blackOilFlux .gas b rs rv v = b .gas • v .gas + (b .oil * rs) • v .oil := rfl

/-- Conserved pseudo-component volumetric source and sink term:
$b_w q_w$ (water), $b_o q_o + b_g r_v q_g$ (oil), and $b_g q_g + b_o r_s q_o$ (gas). -/
def blackOilSource (c : Phase) (b : Phase → ℝ) (rs rv : ℝ) (q : Phase → ℝ) : ℝ :=
  match c with
  | .water => b .water * q .water
  | .oil => b .oil * q .oil + b .gas * rv * q .gas
  | .gas => b .gas * q .gas + b .oil * rs * q .oil

@[simp, grind =]
theorem blackOilSource_water (b : Phase → ℝ) (rs rv : ℝ) (q : Phase → ℝ) :
    blackOilSource .water b rs rv q = b .water * q .water := rfl

@[simp, grind =]
theorem blackOilSource_oil (b : Phase → ℝ) (rs rv : ℝ) (q : Phase → ℝ) :
    blackOilSource .oil b rs rv q = b .oil * q .oil + b .gas * rv * q .gas := rfl

@[simp, grind =]
theorem blackOilSource_gas (b : Phase → ℝ) (rs rv : ℝ) (q : Phase → ℝ) :
    blackOilSource .gas b rs rv q = b .gas * q .gas + b .oil * rs * q .oil := rfl

/-- Pointwise continuous conservation PDE residual for pseudo-component `c` at space-time point
`(t, x)`. -/
def blackOilPDEResidual {d : ℕ} (c : Phase)
    (φ : ℝ → (Fin d → ℝ) → ℝ)
    (b S : Phase → ℝ → (Fin d → ℝ) → ℝ)
    (rs rv : ℝ → (Fin d → ℝ) → ℝ)
    (v : Phase → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (q : Phase → ℝ → (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun τ ↦ blackOilStorage c (φ τ x) (fun α ↦ b α τ x) (fun α ↦ S α τ x)
      (rs τ x) (rv τ x)) t +
    spatialDiv (fun y ↦ blackOilFlux c (fun α ↦ b α t y) (rs t y) (rv t y)
      (fun α ↦ v α t y)) x -
    blackOilSource c (fun α ↦ b α t x) (rs t x) (rv t x) (fun α ↦ q α t x)

theorem blackOilPDEResidual_def {d : ℕ} (c : Phase)
    (φ : ℝ → (Fin d → ℝ) → ℝ)
    (b S : Phase → ℝ → (Fin d → ℝ) → ℝ)
    (rs rv : ℝ → (Fin d → ℝ) → ℝ)
    (v : Phase → ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (q : Phase → ℝ → (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) :
    blackOilPDEResidual c φ b S rs rv v q t x =
      deriv (fun τ ↦ blackOilStorage c (φ τ x) (fun α ↦ b α τ x) (fun α ↦ S α τ x)
          (rs τ x) (rv τ x)) t +
        spatialDiv (fun y ↦ blackOilFlux c (fun α ↦ b α t y) (rs t y) (rv t y)
          (fun α ↦ v α t y)) x -
        blackOilSource c (fun α ↦ b α t x) (rs t x) (rv t x) (fun α ↦ q α t x) := rfl

/-- Backward-Euler semi-discrete conservation residual $\mathcal{R}_c$ over time step $\Delta t$. -/
def blackOilSemiDiscreteResidual {d : ℕ} (c : Phase) (Δt : ℝ)
    (φOld φNew : (Fin d → ℝ) → ℝ)
    (bOld SOld bNew SNew : Phase → (Fin d → ℝ) → ℝ)
    (rsOld rvOld rsNew rvNew : (Fin d → ℝ) → ℝ)
    (vNew : Phase → (Fin d → ℝ) → Fin d → ℝ)
    (qNew : Phase → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (1 / Δt) * (blackOilStorage c (φNew x) (fun α ↦ bNew α x) (fun α ↦ SNew α x)
        (rsNew x) (rvNew x) -
      blackOilStorage c (φOld x) (fun α ↦ bOld α x) (fun α ↦ SOld α x)
        (rsOld x) (rvOld x)) +
    spatialDiv (fun y ↦ blackOilFlux c (fun α ↦ bNew α y) (rsNew y) (rvNew y)
      (fun α ↦ vNew α y)) x -
    blackOilSource c (fun α ↦ bNew α x) (rsNew x) (rvNew x) (fun α ↦ qNew α x)

theorem blackOilSemiDiscreteResidual_def {d : ℕ} (c : Phase) (Δt : ℝ)
    (φOld φNew : (Fin d → ℝ) → ℝ)
    (bOld SOld bNew SNew : Phase → (Fin d → ℝ) → ℝ)
    (rsOld rvOld rsNew rvNew : (Fin d → ℝ) → ℝ)
    (vNew : Phase → (Fin d → ℝ) → Fin d → ℝ)
    (qNew : Phase → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    blackOilSemiDiscreteResidual c Δt φOld φNew bOld SOld bNew SNew
        rsOld rvOld rsNew rvNew vNew qNew x =
      (1 / Δt) * (blackOilStorage c (φNew x) (fun α ↦ bNew α x) (fun α ↦ SNew α x)
            (rsNew x) (rvNew x) -
          blackOilStorage c (φOld x) (fun α ↦ bOld α x) (fun α ↦ SOld α x)
            (rsOld x) (rvOld x)) +
        spatialDiv (fun y ↦ blackOilFlux c (fun α ↦ bNew α y) (rsNew y) (rvNew y)
          (fun α ↦ vNew α y)) x -
        blackOilSource c (fun α ↦ bNew α x) (rsNew x) (rvNew x) (fun α ↦ qNew α x) := rfl

/-- Sequential-splitting pressure weights $\omega_w, \omega_o, \omega_g$ eliminating updated
saturations from the semi-discrete black-oil equations:
$$\omega_w = \frac{1}{b_w},\quad
  \omega_o = \frac{1}{1 - r_s r_v}\left(\frac{1}{b_o} - \frac{r_s}{b_g}\right),\quad
  \omega_g = \frac{1}{1 - r_s r_v}\left(\frac{1}{b_g} - \frac{r_v}{b_o}\right).$$ -/
def pressureWeight (c : Phase) (b : Phase → ℝ) (rs rv : ℝ) : ℝ :=
  match c with
  | .water => 1 / b .water
  | .oil => (1 / (1 - rs * rv)) * (1 / b .oil - rs / b .gas)
  | .gas => (1 / (1 - rs * rv)) * (1 / b .gas - rv / b .oil)

@[simp, grind =]
theorem pressureWeight_water (b : Phase → ℝ) (rs rv : ℝ) :
    pressureWeight .water b rs rv = 1 / b .water := rfl

@[simp, grind =]
theorem pressureWeight_oil (b : Phase → ℝ) (rs rv : ℝ) :
    pressureWeight .oil b rs rv = (1 / (1 - rs * rv)) * (1 / b .oil - rs / b .gas) := rfl

@[simp, grind =]
theorem pressureWeight_gas (b : Phase → ℝ) (rs rv : ℝ) :
    pressureWeight .gas b rs rv = (1 / (1 - rs * rv)) * (1 / b .gas - rv / b .oil) := rfl

/-- Semi-discrete sequential pressure residual
$\mathcal{R}_p = \omega_w \mathcal{R}_w + \omega_o \mathcal{R}_o + \omega_g \mathcal{R}_g$. -/
def pressureSemiDiscreteResidual {d : ℕ} (Δt : ℝ)
    (φOld φNew : (Fin d → ℝ) → ℝ)
    (bOld SOld bNew SNew : Phase → (Fin d → ℝ) → ℝ)
    (rsOld rvOld rsNew rvNew : (Fin d → ℝ) → ℝ)
    (vNew : Phase → (Fin d → ℝ) → Fin d → ℝ)
    (qNew : Phase → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ c : Phase,
    pressureWeight c (fun α ↦ bNew α x) (rsNew x) (rvNew x) *
      blackOilSemiDiscreteResidual c Δt φOld φNew bOld SOld bNew SNew
        rsOld rvOld rsNew rvNew vNew qNew x

theorem pressureSemiDiscreteResidual_def {d : ℕ} (Δt : ℝ)
    (φOld φNew : (Fin d → ℝ) → ℝ)
    (bOld SOld bNew SNew : Phase → (Fin d → ℝ) → ℝ)
    (rsOld rvOld rsNew rvNew : (Fin d → ℝ) → ℝ)
    (vNew : Phase → (Fin d → ℝ) → Fin d → ℝ)
    (qNew : Phase → (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    pressureSemiDiscreteResidual Δt φOld φNew bOld SOld bNew SNew
        rsOld rvOld rsNew rvNew vNew qNew x =
      ∑ c : Phase,
        pressureWeight c (fun α ↦ bNew α x) (rsNew x) (rvNew x) *
          blackOilSemiDiscreteResidual c Δt φOld φNew bOld SOld bNew SNew
            rsOld rvOld rsNew rvNew vNew qNew x := rfl

/-- Total mobility $\lambda_t = \lambda_w + \lambda_o + \lambda_g$. -/
def totalMobility (lam : Phase → ℝ) : ℝ :=
  ∑ α : Phase, lam α

theorem totalMobility_def (lam : Phase → ℝ) :
    totalMobility lam = ∑ α : Phase, lam α := rfl

/-- Fractional flow function $f_\alpha = \lambda_\alpha / (\lambda_w + \lambda_o + \lambda_g)$. -/
def fractionalFlow (lam : Phase → ℝ) (α : Phase) : ℝ :=
  lam α / totalMobility lam

theorem fractionalFlow_def (lam : Phase → ℝ) (α : Phase) :
    fractionalFlow lam α = lam α / totalMobility lam := rfl

/-- Total Darcy velocity $\vec{v} = \vec{v}_w + \vec{v}_o + \vec{v}_g$. -/
def totalVelocity {d : ℕ} (v : Phase → Fin d → ℝ) : Fin d → ℝ :=
  ∑ α : Phase, v α

theorem totalVelocity_def {d : ℕ} (v : Phase → Fin d → ℝ) :
    totalVelocity v = ∑ α : Phase, v α := rfl

@[simp, grind =]
theorem totalVelocity_apply {d : ℕ} (v : Phase → Fin d → ℝ) (m : Fin d) :
    totalVelocity v m = ∑ α : Phase, v α m := by
  simp [totalVelocity]

/-- Corey quadratic relative permeability with residual saturation `Sr` and effective
saturation scale `scale`. -/
def coreyQuadraticRelPerm (Sr scale S : ℝ) : ℝ :=
  (max 0 (S - Sr) / scale) ^ 2

theorem coreyQuadraticRelPerm_def (Sr scale S : ℝ) :
    coreyQuadraticRelPerm Sr scale S = (max 0 (S - Sr) / scale) ^ 2 := rfl

/-! ### 3. Polyhedral Cell and Multi-Cell Grid Geometry -/

/-- A $d$-dimensional polyhedral cell $\Omega \subseteq \mathbb{R}^d$ equipped with its
axis-aligned bounding box, finite boundary facet family `Face`, linear facet surface-integral
functionals `faceInt`, outward normals `faceNormal`, facet centroids `faceCentroid`, and cellwise
Gauss--Green divergence identity (`NumericalAnalysis.FiniteVolume.HasCellGaussGreen`). -/
structure PolyhedralCell (d : ℕ) (Face : Type*) [Fintype Face] where
  /-- Measurable compact cell region $\Omega \subseteq \mathbb{R}^d$. -/
  domain : Set (Fin d → ℝ)
  /-- Measurability of $\Omega$. -/
  measurableSet_domain : MeasurableSet domain
  /-- Compactness of $\Omega$. -/
  isCompact_domain : IsCompact domain
  /-- Strictly positive $d$-dimensional Lebesgue volume $|\Omega| > 0$. -/
  volume_pos : 0 < volume.real domain
  /-- Nonempty topological interior of $\Omega$. -/
  interior_nonempty : (interior domain).Nonempty
  /-- Cell centroid $\vec{x}_i \in \mathbb{R}^d$. -/
  centroid : Fin d → ℝ
  /-- Defining integral formula for the cell centroid. -/
  centroid_eq : ∀ m : Fin d,
    centroid m = (1 / volume.real domain) * ∫ x in domain, x m
  /-- Dimensions $\Delta\vec{x}_i \in \mathbb{R}^d$ of the axis-aligned bounding cuboid. -/
  boxSize : Fin d → ℝ
  /-- Strictly positive bounding-box side lengths $\Delta x_{i,m} > 0$. -/
  boxSize_pos : ∀ m : Fin d, 0 < boxSize m
  /-- Every point of $\Omega$ lies inside the bounding box centered at `centroid`. -/
  mem_boundingBox : ∀ x ∈ domain, ∀ m : Fin d, |x m - centroid m| ≤ boxSize m / 2
  /-- Surface-integral functional $\int_{\Gamma_f} g\,\mathrm{d}\sigma$ on facet $f$. -/
  faceInt : Face → ((Fin d → ℝ) → ℝ) → ℝ
  /-- Outward unit normal vector $\vec{n}_f$ on facet $f$. -/
  faceNormal : Face → (Fin d → ℝ)
  /-- Strictly positive $(d-1)$-dimensional area
  $|\Gamma_f| = \int_{\Gamma_f} 1\,\mathrm{d}\sigma$. -/
  faceArea_pos : ∀ f : Face, 0 < faceInt f (fun _ ↦ 1)
  /-- Facet centroid $\vec{x}_f \in \mathbb{R}^d$. -/
  faceCentroid : Face → (Fin d → ℝ)
  /-- First-moment identity $\int_{\Gamma_f} x_m\,\mathrm{d}\sigma = |\Gamma_f|\,(\vec{x}_f)_m$. -/
  faceCentroid_eq : ∀ (f : Face) (m : Fin d),
    faceInt f (fun x ↦ x m) = faceInt f (fun _ ↦ 1) * faceCentroid f m
  /-- Linearity of `faceInt` on continuous integrands. -/
  faceInt_linear : ∀ (f : Face) (a b : ℝ) {ψ₁ ψ₂ : (Fin d → ℝ) → ℝ},
    Continuous ψ₁ → Continuous ψ₂ →
      faceInt f (fun x ↦ a * ψ₁ x + b * ψ₂ x) = a * faceInt f ψ₁ + b * faceInt f ψ₂
  /-- Cellwise Gauss--Green divergence identity on $\Omega$. -/
  gaussGreen : NumericalAnalysis.FiniteVolume.HasCellGaussGreen domain faceInt faceNormal

/-- A finite $d$-dimensional polyhedral reservoir grid $\{\Omega_i\}_{i \in \mathrm{Cell}}$ with
non-overlapping cells, symmetric neighbor graph $\mathcal{N}(i)$, shared intercell surface-integral
functionals $\int_{\Gamma_{ij}} (\cdot)\,\mathrm{d}\sigma$, opposite outward interface normals
$\vec{n}_{ji} = -\vec{n}_{ij}$, and exterior boundary facets $\partial\Omega \cap \partial\Omega_i$
completing the cellwise Gauss--Green identity on every cell. -/
structure PolyhedralGrid (d : ℕ) (Cell BndFace : Type*) [Fintype Cell] [Fintype BndFace] where
  /-- Cell domain $\Omega_i \subseteq \mathbb{R}^d$. -/
  cellDomain : Cell → Set (Fin d → ℝ)
  /-- Measurability of every cell $\Omega_i$. -/
  measurableSet_cell : ∀ i : Cell, MeasurableSet (cellDomain i)
  /-- Compactness of every cell $\Omega_i$. -/
  isCompact_cell : ∀ i : Cell, IsCompact (cellDomain i)
  /-- Strictly positive cell volume $|\Omega_i| > 0$. -/
  volume_pos : ∀ i : Cell, 0 < volume.real (cellDomain i)
  /-- Nonempty interior of every cell $\Omega_i$. -/
  interior_nonempty : ∀ i : Cell, (interior (cellDomain i)).Nonempty
  /-- Pairwise Lebesgue a.e.-disjointness of distinct cells. -/
  pairwise_aedisjoint : Pairwise (Function.onFun (AEDisjoint volume) cellDomain)
  /-- Cell centroid $\vec{x}_i \in \mathbb{R}^d$. -/
  centroid : Cell → (Fin d → ℝ)
  /-- Bounding-box side lengths $\Delta\vec{x}_i \in \mathbb{R}^d$. -/
  boxSize : Cell → (Fin d → ℝ)
  /-- Strictly positive bounding-box side lengths. -/
  boxSize_pos : ∀ (i : Cell) (m : Fin d), 0 < boxSize i m
  /-- Bounding-box containment of $\Omega_i$. -/
  mem_boundingBox : ∀ (i : Cell), ∀ x ∈ cellDomain i, ∀ m : Fin d,
    |x m - centroid i m| ≤ boxSize i m / 2
  /-- Neighboring cells $\mathcal{N}(i)$ sharing a positive-measure interface with cell $i$. -/
  neighbors : Cell → Finset Cell
  /-- No cell is its own neighbor. -/
  notMem_neighbors_self : ∀ i : Cell, i ∉ neighbors i
  /-- Symmetry of intercell adjacency
  $j \in \mathcal{N}(i) \leftrightarrow i \in \mathcal{N}(j)$. -/
  mem_neighbors_symm : ∀ i j : Cell, j ∈ neighbors i ↔ i ∈ neighbors j
  /-- Shared interface surface-integral functional $\int_{\Gamma_{ij}} g\,\mathrm{d}\sigma$. -/
  interfaceInt : Cell → Cell → ((Fin d → ℝ) → ℝ) → ℝ
  /-- `interfaceInt i j` vanishes when $j \notin \mathcal{N}(i)$. -/
  interfaceInt_eq_zero_of_notMem : ∀ (i j : Cell) (g : (Fin d → ℝ) → ℝ),
    j ∉ neighbors i → interfaceInt i j g = 0
  /-- Symmetry of the geometric surface measure on $\Gamma_{ij} = \Gamma_{ji}$. -/
  interfaceInt_symm : ∀ (i j : Cell) (g : (Fin d → ℝ) → ℝ),
    interfaceInt i j g = interfaceInt j i g
  /-- Linearity of `interfaceInt` on continuous integrands. -/
  interfaceInt_linear : ∀ (i j : Cell) (a b : ℝ) {ψ₁ ψ₂ : (Fin d → ℝ) → ℝ},
    Continuous ψ₁ → Continuous ψ₂ →
      interfaceInt i j (fun x ↦ a * ψ₁ x + b * ψ₂ x) =
        a * interfaceInt i j ψ₁ + b * interfaceInt i j ψ₂
  /-- Unit normal $\vec{n}_{ij}$ pointing from cell $i$ into neighboring cell $j$. -/
  interfaceNormal : Cell → Cell → (Fin d → ℝ)
  /-- Opposite orientation $\vec{n}_{ji} = -\vec{n}_{ij}$ across every shared interface. -/
  interfaceNormal_symm : ∀ {i j : Cell}, j ∈ neighbors i →
    interfaceNormal j i = -interfaceNormal i j
  /-- Exterior boundary surface-integral functional on $\partial\Omega_i \cap \partial\Omega$. -/
  bndFaceInt : Cell → BndFace → ((Fin d → ℝ) → ℝ) → ℝ
  /-- Linearity of `bndFaceInt` on continuous integrands. -/
  bndFaceInt_linear : ∀ (i : Cell) (b : BndFace) (c₁ c₂ : ℝ) {ψ₁ ψ₂ : (Fin d → ℝ) → ℝ},
    Continuous ψ₁ → Continuous ψ₂ →
      bndFaceInt i b (fun x ↦ c₁ * ψ₁ x + c₂ * ψ₂ x) =
        c₁ * bndFaceInt i b ψ₁ + c₂ * bndFaceInt i b ψ₂
  /-- Outward normal on exterior boundary facets of cell $i$. -/
  bndFaceNormal : Cell → BndFace → (Fin d → ℝ)
  /-- Cellwise Gauss--Green identity combining interior interfaces $j \in \mathcal{N}(i)$ and
  exterior boundary facets $b \in \mathrm{BndFace}$. -/
  cellGaussGreen : ∀ (i : Cell) (c : Fin d → ℝ) (ψ : (Fin d → ℝ) → ℝ), ContDiff ℝ 1 ψ →
    (∑ j ∈ neighbors i,
        interfaceInt i j (fun x ↦ (∑ m : Fin d, c m * interfaceNormal i j m) * ψ x)) +
      (∑ b : BndFace,
        bndFaceInt i b (fun x ↦ (∑ m : Fin d, c m * bndFaceNormal i b m) * ψ x)) =
      ∫ x in cellDomain i, ∑ m : Fin d, c m * fderiv ℝ ψ x (Pi.single m 1)

/-- Volumetric normal flux $v_{ij} = \int_{\Gamma_{ij}} \vec{v}(\vec{x})\cdot\vec{n}_{ij}\,
\mathrm{d}\sigma$ from cell $i$ to cell $j$ across interface $\Gamma_{ij}$. -/
def interfaceFlux {d : ℕ} {Cell BndFace : Type*} [Fintype Cell] [Fintype BndFace]
    (G : PolyhedralGrid d Cell BndFace)
    (v : (Fin d → ℝ) → (Fin d → ℝ)) (i j : Cell) : ℝ :=
  G.interfaceInt i j (fun x ↦ ∑ m : Fin d, v x m * G.interfaceNormal i j m)

theorem interfaceFlux_def {d : ℕ} {Cell BndFace : Type*} [Fintype Cell] [Fintype BndFace]
    (G : PolyhedralGrid d Cell BndFace)
    (v : (Fin d → ℝ) → (Fin d → ℝ)) (i j : Cell) :
    interfaceFlux G v i j =
      G.interfaceInt i j (fun x ↦ ∑ m : Fin d, v x m * G.interfaceNormal i j m) := rfl

/-! ### 4. Discontinuous Galerkin Discretization, Legendre Basis, Cubature & Velocity -/

/-- Single-point interface upwind flux operator:
$$u[y, q] = \begin{cases} y_{ij}\,q, & q > 0, \\ y_{ji}\,q, & q \le 0. \end{cases}$$ -/
def upwindScalar (y_ij y_ji vn : ℝ) : ℝ :=
  if 0 < vn then y_ij * vn else y_ji * vn

theorem upwindScalar_def (y_ij y_ji vn : ℝ) :
    upwindScalar y_ij y_ji vn = if 0 < vn then y_ij * vn else y_ji * vn := rfl

/-- When the normal flux `vn` is strictly positive, `upwindScalar` selects the interior trace
`y_ij`. -/
theorem upwindScalar_of_pos {vn : ℝ} (h : 0 < vn) (y_ij y_ji : ℝ) :
    upwindScalar y_ij y_ji vn = y_ij * vn := by
  simp [upwindScalar, h]

/-- When the normal flux `vn` is nonpositive, `upwindScalar` selects the neighbor trace `y_ji`. -/
theorem upwindScalar_of_nonpos {vn : ℝ} (h : vn ≤ 0) (y_ij y_ji : ℝ) :
    upwindScalar y_ij y_ji vn = y_ji * vn := by
  simp [upwindScalar, not_lt.mpr h]

@[simp, grind =]
theorem upwindScalar_zero (y_ij y_ji : ℝ) : upwindScalar y_ij y_ji 0 = 0 := by
  simp [upwindScalar]

/-- Weak-form cell accumulation functional
$\mathcal{A}_i(u, u^n, \psi) = \int_{\Omega_i} (u - u^n)\,\psi\,\mathrm{d}V$. -/
def dgAccumulation {d : ℕ} (Ω : Set (Fin d → ℝ)) (u uOld ψ : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in Ω, (u x - uOld x) * ψ x

theorem dgAccumulation_def {d : ℕ} (Ω : Set (Fin d → ℝ)) (u uOld ψ : (Fin d → ℝ) → ℝ) :
    dgAccumulation Ω u uOld ψ = ∫ x in Ω, (u x - uOld x) * ψ x := rfl

/-- Weak-form cell flux functional
$$\mathcal{F}_i(\mathrm{bf}, \vec{v}, \psi) =
  \sum_{j \in \mathcal{N}(i)} \int_{\Gamma_{ij}} u[\mathrm{bf}_i, \mathrm{bf}_j,
    \vec{v}\cdot\vec{n}_{ij}]\,\psi\,\mathrm{d}\sigma
  - \int_{\Omega_i} \mathrm{bf}_i(\vec{x})\,(\vec{v}(\vec{x})\cdot\nabla\psi(\vec{x}))\,
    \mathrm{d}V.$$ -/
def dgFluxFunctional {d : ℕ} {Cell BndFace : Type*} [Fintype Cell] [Fintype BndFace]
    (G : PolyhedralGrid d Cell BndFace) (i : Cell)
    (bf : Cell → (Fin d → ℝ) → ℝ)
    (v : (Fin d → ℝ) → (Fin d → ℝ))
    (ψ : (Fin d → ℝ) → ℝ) : ℝ :=
  (∑ j ∈ G.neighbors i,
      G.interfaceInt i j (fun x ↦
        upwindScalar (bf i x) (bf j x) (∑ m : Fin d, v x m * G.interfaceNormal i j m) * ψ x)) -
    ∫ x in G.cellDomain i, bf i x * ∑ m : Fin d, v x m * spatialGrad ψ x m

theorem dgFluxFunctional_def {d : ℕ} {Cell BndFace : Type*} [Fintype Cell] [Fintype BndFace]
    (G : PolyhedralGrid d Cell BndFace) (i : Cell)
    (bf : Cell → (Fin d → ℝ) → ℝ)
    (v : (Fin d → ℝ) → (Fin d → ℝ))
    (ψ : (Fin d → ℝ) → ℝ) :
    dgFluxFunctional G i bf v ψ =
      (∑ j ∈ G.neighbors i,
          G.interfaceInt i j (fun x ↦
            upwindScalar (bf i x) (bf j x) (∑ m : Fin d, v x m * G.interfaceNormal i j m) * ψ x)) -
        ∫ x in G.cellDomain i, bf i x * ∑ m : Fin d, v x m * spatialGrad ψ x m := rfl

/-- Weak-form cell source and sink functional
$\mathcal{Q}_i(bq, \psi) = \int_{\Omega_i} bq\,\psi\,\mathrm{d}V$. -/
def dgSourceFunctional {d : ℕ} (Ω : Set (Fin d → ℝ)) (bq ψ : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in Ω, bq x * ψ x

theorem dgSourceFunctional_def {d : ℕ} (Ω : Set (Fin d → ℝ)) (bq ψ : (Fin d → ℝ) → ℝ) :
    dgSourceFunctional Ω bq ψ = ∫ x in Ω, bq x * ψ x := rfl

/-- Complete weak-form dG cell residual
$\mathcal{R}_i = \frac{1}{\Delta t}\mathcal{A}_i + \mathcal{F}_i - \mathcal{Q}_i$. -/
def dgCellResidual {d : ℕ} {Cell BndFace : Type*} [Fintype Cell] [Fintype BndFace]
    (G : PolyhedralGrid d Cell BndFace) (Δt : ℝ) (i : Cell)
    (u uOld : (Fin d → ℝ) → ℝ)
    (bf : Cell → (Fin d → ℝ) → ℝ)
    (v : (Fin d → ℝ) → (Fin d → ℝ))
    (bq : (Fin d → ℝ) → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) : ℝ :=
  (1 / Δt) * dgAccumulation (G.cellDomain i) u uOld ψ +
    dgFluxFunctional G i bf v ψ -
    dgSourceFunctional (G.cellDomain i) bq ψ

theorem dgCellResidual_def {d : ℕ} {Cell BndFace : Type*} [Fintype Cell] [Fintype BndFace]
    (G : PolyhedralGrid d Cell BndFace) (Δt : ℝ) (i : Cell)
    (u uOld : (Fin d → ℝ) → ℝ)
    (bf : Cell → (Fin d → ℝ) → ℝ)
    (v : (Fin d → ℝ) → (Fin d → ℝ))
    (bq : (Fin d → ℝ) → ℝ)
    (ψ : (Fin d → ℝ) → ℝ) :
    dgCellResidual G Δt i u uOld bf v bq ψ =
      (1 / Δt) * dgAccumulation (G.cellDomain i) u uOld ψ +
        dgFluxFunctional G i bf v ψ -
        dgSourceFunctional (G.cellDomain i) bq ψ := rfl

/-- Formal $d$-variate tensor-product Legendre polynomial scaled to the bounding box with center
`center` and dimensions `boxSize`:
$$P_\alpha(\vec{X}) =
  \prod_{m=1}^d \ell_{\alpha_m}\!\left(\frac{X_m - x_{i,m}}{\Delta x_{i,m} / 2}\right).$$ -/
def scaledLegendreMvPoly {d : ℕ} (center boxSize : Fin d → ℝ)
    (α : MultiIndex d) : MvPolynomial (Fin d) ℝ :=
  ∏ m : Fin d,
    Polynomial.aeval
      (MvPolynomial.C ((boxSize m / 2)⁻¹) * (MvPolynomial.X m - MvPolynomial.C (center m)))
      (Polynomial.legendre (α m))

theorem scaledLegendreMvPoly_def {d : ℕ} (center boxSize : Fin d → ℝ) (α : MultiIndex d) :
    scaledLegendreMvPoly center boxSize α =
      ∏ m : Fin d,
        Polynomial.aeval
          (MvPolynomial.C ((boxSize m / 2)⁻¹) * (MvPolynomial.X m - MvPolynomial.C (center m)))
          (Polynomial.legendre (α m)) := rfl

/-- Pointwise evaluation of the bounding-box scaled tensor-product Legendre polynomial
$\prod_{m=1}^d \ell_{\alpha_m}\!\left(\frac{x_m - x_{i,m}}{\Delta x_{i,m}/2}\right)$
on $\mathbb{R}^d$. -/
def scaledLegendrePoly {d : ℕ} (center boxSize : Fin d → ℝ)
    (α : MultiIndex d) (x : Fin d → ℝ) : ℝ :=
  ∏ m : Fin d, Polynomial.aeval ((x m - center m) / (boxSize m / 2)) (Polynomial.legendre (α m))

theorem scaledLegendrePoly_def {d : ℕ} (center boxSize : Fin d → ℝ)
    (α : MultiIndex d) (x : Fin d → ℝ) :
    scaledLegendrePoly center boxSize α x =
      ∏ m : Fin d,
        Polynomial.aeval ((x m - center m) / (boxSize m / 2)) (Polynomial.legendre (α m)) := rfl

@[simp, grind =]
theorem scaledLegendrePoly_zero {d : ℕ} (center boxSize x : Fin d → ℝ) :
    scaledLegendrePoly center boxSize 0 x = 1 := by
  simp [scaledLegendrePoly]

/-- Cell-supported Legendre dG basis function: equals `scaledLegendrePoly center boxSize α x` on
`Ω` and `0` outside `Ω`. -/
def cellLegendreBasis {d : ℕ} (Ω : Set (Fin d → ℝ)) (center boxSize : Fin d → ℝ)
    (α : MultiIndex d) (x : Fin d → ℝ) : ℝ :=
  Ω.indicator (scaledLegendrePoly center boxSize α) x

theorem cellLegendreBasis_def {d : ℕ} (Ω : Set (Fin d → ℝ)) (center boxSize : Fin d → ℝ)
    (α : MultiIndex d) (x : Fin d → ℝ) :
    cellLegendreBasis Ω center boxSize α x =
      Ω.indicator (scaledLegendrePoly center boxSize α) x := rfl

@[simp]
theorem cellLegendreBasis_of_mem {d : ℕ} {Ω : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∈ Ω)
    (center boxSize : Fin d → ℝ) (α : MultiIndex d) :
    cellLegendreBasis Ω center boxSize α x = scaledLegendrePoly center boxSize α x :=
  Set.indicator_of_mem hx _

@[simp]
theorem cellLegendreBasis_of_notMem {d : ℕ} {Ω : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∉ Ω)
    (center boxSize : Fin d → ℝ) (α : MultiIndex d) :
    cellLegendreBasis Ω center boxSize α x = 0 :=
  Set.indicator_of_notMem hx _

/-- Moment-fitting evaluation matrix $\Psi_{m, q} = \psi_m(\vec{x}_q)$ for a basis family
$\{\psi_m\}_{m \in \iota}$ and cubature nodes $\{\vec{x}_q\}_{q \in \iota}$. -/
def momentMatrix {d : ℕ} {ι : Type*} (ψ : ι → (Fin d → ℝ) → ℝ) (pts : ι → Fin d → ℝ) :
    Matrix ι ι ℝ :=
  fun m q ↦ ψ m (pts q)

theorem momentMatrix_def {d : ℕ} {ι : Type*} (ψ : ι → (Fin d → ℝ) → ℝ) (pts : ι → Fin d → ℝ) :
    momentMatrix ψ pts = fun m q ↦ ψ m (pts q) := rfl

@[simp, grind =]
theorem momentMatrix_apply {d : ℕ} {ι : Type*} (ψ : ι → (Fin d → ℝ) → ℝ) (pts : ι → Fin d → ℝ)
    (m q : ι) :
    momentMatrix ψ pts m q = ψ m (pts q) := rfl

/-- Normalized moment right-hand side vector
$b_m = \frac{1}{|\Omega|}\int_\Omega \psi_m\,\mathrm{d}V$
for moment-fitting cubature. -/
def momentRHS {d : ℕ} {ι : Type*} (Ω : Set (Fin d → ℝ)) (ψ : ι → (Fin d → ℝ) → ℝ) : ι → ℝ :=
  fun m ↦ (1 / volume.real Ω) * ∫ x in Ω, ψ m x

theorem momentRHS_def {d : ℕ} {ι : Type*} (Ω : Set (Fin d → ℝ)) (ψ : ι → (Fin d → ℝ) → ℝ) :
    momentRHS Ω ψ = fun m ↦ (1 / volume.real Ω) * ∫ x in Ω, ψ m x := rfl

@[simp, grind =]
theorem momentRHS_apply {d : ℕ} {ι : Type*} (Ω : Set (Fin d → ℝ)) (ψ : ι → (Fin d → ℝ) → ℝ)
    (m : ι) :
    momentRHS Ω ψ m = (1 / volume.real Ω) * ∫ x in Ω, ψ m x := rfl

/-- Mimetic constant cell-velocity reconstruction from volumetric interface fluxes:
$$\vec{v}_i = \frac{1}{|\Omega_i|} \sum_{f \in \mathrm{Faces}} v_f\,(\vec{x}_f - \vec{x}_i).$$ -/
def mimeticCellVelocity {d : ℕ} {Face : Type*} (s : Finset Face) (vol : ℝ)
    (flux : Face → ℝ) (faceCenter : Face → Fin d → ℝ) (cellCenter : Fin d → ℝ) : Fin d → ℝ :=
  (1 / vol) • ∑ f ∈ s, flux f • (faceCenter f - cellCenter)

theorem mimeticCellVelocity_def {d : ℕ} {Face : Type*} (s : Finset Face) (vol : ℝ)
    (flux : Face → ℝ) (faceCenter : Face → Fin d → ℝ) (cellCenter : Fin d → ℝ) :
    mimeticCellVelocity s vol flux faceCenter cellCenter =
      (1 / vol) • ∑ f ∈ s, flux f • (faceCenter f - cellCenter) := rfl

@[simp, grind =]
theorem mimeticCellVelocity_apply {d : ℕ} {Face : Type*} (s : Finset Face) (vol : ℝ)
    (flux : Face → ℝ) (faceCenter : Face → Fin d → ℝ) (cellCenter : Fin d → ℝ) (m : Fin d) :
    mimeticCellVelocity s vol flux faceCenter cellCenter m =
      (1 / vol) * ∑ f ∈ s, flux f * (faceCenter f m - cellCenter m) := by
  simp [mimeticCellVelocity, Finset.sum_apply]

/-- Cell average $\bar{u}_\Omega = \frac{1}{|\Omega|} \int_\Omega u\,\mathrm{d}V$. -/
def cellAverage {d : ℕ} (Ω : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ) : ℝ :=
  (1 / volume.real Ω) * ∫ x in Ω, u x

theorem cellAverage_def {d : ℕ} (Ω : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ) :
    cellAverage Ω u = (1 / volume.real Ω) * ∫ x in Ω, u x := rfl

/-- Oscillation and domain-overshoot trigger for local order reduction to $\mathrm{dG}(0)$:
fires whenever `maxJump > jumpTol`, `uMin < lo - ε`, or `hi + ε < uMax`. -/
def shouldReduceOrder (jumpTol ε lo hi maxJump uMin uMax : ℝ) : Bool :=
  decide (jumpTol < maxJump ∨ uMin < lo - ε ∨ hi + ε < uMax)

theorem shouldReduceOrder_def (jumpTol ε lo hi maxJump uMin uMax : ℝ) :
    shouldReduceOrder jumpTol ε lo hi maxJump uMin uMax =
      decide (jumpTol < maxJump ∨ uMin < lo - ε ∨ hi + ε < uMax) := rfl

@[simp, grind =]
theorem shouldReduceOrder_eq_true_iff {jumpTol ε lo hi maxJump uMin uMax : ℝ} :
    shouldReduceOrder jumpTol ε lo hi maxJump uMin uMax = true ↔
      jumpTol < maxJump ∨ uMin < lo - ε ∨ hi + ε < uMax :=
  decide_eq_true_iff

/-- Local order-reduction operator: reduces the cell approximation $u$ on $\Omega$
to its constant $\mathrm{dG}(0)$ cell average whenever the oscillation/overshoot indicator
`reduce = true`, and leaves $u|_{\Omega}$ unchanged when `reduce = false`. -/
def orderReducedCellField {d : ℕ} (Ω : Set (Fin d → ℝ)) (reduce : Bool)
    (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  Ω.indicator (if reduce then fun _ ↦ cellAverage Ω u else u) x

theorem orderReducedCellField_def {d : ℕ} (Ω : Set (Fin d → ℝ)) (reduce : Bool)
    (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    orderReducedCellField Ω reduce u x =
      Ω.indicator (if reduce then fun _ ↦ cellAverage Ω u else u) x := rfl

/-! ### 5. Intercell Flux Digraphs & Localized Nonlinear Gauss--Seidel Sweeps -/

/-- Upstream neighbors $\mathcal{U}(i) = \{j \in \mathcal{N}(i) \mid v_{ij} < 0\}$ of cell $i$,
across whose interface fluid flows from cell $j$ into cell $i$. -/
def upstreamNeighbors {Cell : Type*}
    (neighbors : Cell → Finset Cell) (flux : Cell → Cell → ℝ) (i : Cell) : Finset Cell :=
  (neighbors i).filter (fun j ↦ flux i j < 0)

theorem upstreamNeighbors_def {Cell : Type*}
    (neighbors : Cell → Finset Cell) (flux : Cell → Cell → ℝ) (i : Cell) :
    upstreamNeighbors neighbors flux i = (neighbors i).filter (fun j ↦ flux i j < 0) := rfl

@[simp, grind =]
theorem mem_upstreamNeighbors_iff {Cell : Type*}
    {neighbors : Cell → Finset Cell} {flux : Cell → Cell → ℝ} {i j : Cell} :
    j ∈ upstreamNeighbors neighbors flux i ↔ j ∈ neighbors i ∧ flux i j < 0 :=
  Finset.mem_filter

/-- Downstream neighbors $\mathcal{D}(i) = \{j \in \mathcal{N}(i) \mid v_{ij} > 0\}$ of cell $i$,
across whose interface fluid flows from cell $i$ into cell $j$. -/
def downstreamNeighbors {Cell : Type*}
    (neighbors : Cell → Finset Cell) (flux : Cell → Cell → ℝ) (i : Cell) : Finset Cell :=
  (neighbors i).filter (fun j ↦ 0 < flux i j)

theorem downstreamNeighbors_def {Cell : Type*}
    (neighbors : Cell → Finset Cell) (flux : Cell → Cell → ℝ) (i : Cell) :
    downstreamNeighbors neighbors flux i = (neighbors i).filter (fun j ↦ 0 < flux i j) := rfl

@[simp, grind =]
theorem mem_downstreamNeighbors_iff {Cell : Type*}
    {neighbors : Cell → Finset Cell} {flux : Cell → Cell → ℝ} {i j : Cell} :
    j ∈ downstreamNeighbors neighbors flux i ↔ j ∈ neighbors i ∧ 0 < flux i j :=
  Finset.mem_filter

/-- Directed intercell flux graph `fluxDigraph neighbors flux`: carries a directed arc $i \to j$
precisely when $j \in \mathcal{N}(i)$ and $v_{ij} > 0$ (fluid flows from upstream cell $i$ to
downstream cell $j$). -/
def fluxDigraph {Cell : Type*} (neighbors : Cell → Finset Cell) (flux : Cell → Cell → ℝ) :
    Digraph Cell where
  Adj i j := j ∈ neighbors i ∧ 0 < flux i j

theorem fluxDigraph_def {Cell : Type*} (neighbors : Cell → Finset Cell) (flux : Cell → Cell → ℝ) :
    fluxDigraph neighbors flux = ⟨fun i j ↦ j ∈ neighbors i ∧ 0 < flux i j⟩ := rfl

@[simp, grind =]
theorem fluxDigraph_adj {Cell : Type*} (neighbors : Cell → Finset Cell) (flux : Cell → Cell → ℝ)
    (i j : Cell) :
    (fluxDigraph neighbors flux).Adj i j ↔ j ∈ neighbors i ∧ 0 < flux i j := Iff.rfl

/-- Interface-cubature flux digraph for higher-order dG discretizations with gravity and capillary
forces: carries a directed arc $i \to j$ whenever $j \in \mathcal{N}(i)$ and *at least one*
interface cubature point $q \in Q$ has strictly positive normal flux $v_{ij,q} > 0$. -/
def quadratureFluxDigraph {Cell Q : Type*} (neighbors : Cell → Finset Cell)
    (qFlux : Cell → Cell → Q → ℝ) : Digraph Cell where
  Adj i j := j ∈ neighbors i ∧ ∃ q : Q, 0 < qFlux i j q

theorem quadratureFluxDigraph_def {Cell Q : Type*} (neighbors : Cell → Finset Cell)
    (qFlux : Cell → Cell → Q → ℝ) :
    quadratureFluxDigraph neighbors qFlux =
      ⟨fun i j ↦ j ∈ neighbors i ∧ ∃ q : Q, 0 < qFlux i j q⟩ := rfl

@[simp, grind =]
theorem quadratureFluxDigraph_adj {Cell Q : Type*} (neighbors : Cell → Finset Cell)
    (qFlux : Cell → Cell → Q → ℝ) (i j : Cell) :
    (quadratureFluxDigraph neighbors qFlux).Adj i j ↔
      j ∈ neighbors i ∧ ∃ q : Q, 0 < qFlux i j q := Iff.rfl

/-- Single-cell nonlinear Gauss--Seidel update at cell `i`: updates `S i` using the local cell
solver `solveCell i S` (treating all neighboring cells' current states in `S` as known) while
leaving every cell `j ≠ i` unchanged. -/
def gaussSeidelCellStep {Cell W : Type*} [DecidableEq Cell]
    (solveCell : (i : Cell) → (Cell → W) → W) (i : Cell) (S : Cell → W) : Cell → W :=
  Function.update S i (solveCell i S)

theorem gaussSeidelCellStep_def {Cell W : Type*} [DecidableEq Cell]
    (solveCell : (i : Cell) → (Cell → W) → W) (i : Cell) (S : Cell → W) :
    gaussSeidelCellStep solveCell i S = Function.update S i (solveCell i S) := rfl

@[simp, grind =]
theorem gaussSeidelCellStep_self {Cell W : Type*} [DecidableEq Cell]
    (solveCell : (i : Cell) → (Cell → W) → W) (i : Cell) (S : Cell → W) :
    gaussSeidelCellStep solveCell i S i = solveCell i S := by
  simp [gaussSeidelCellStep]

@[simp, grind =]
theorem gaussSeidelCellStep_of_ne {Cell W : Type*} [DecidableEq Cell]
    (solveCell : (i : Cell) → (Cell → W) → W) {i j : Cell} (h : j ≠ i) (S : Cell → W) :
    gaussSeidelCellStep solveCell i S j = S j := by
  simp [gaussSeidelCellStep, h]

/-- One complete sequential nonlinear Gauss--Seidel sweep across an ordered list of cells
`order`. -/
def gaussSeidelSweep {Cell W : Type*} [DecidableEq Cell]
    (solveCell : (i : Cell) → (Cell → W) → W) (order : List Cell) (S : Cell → W) : Cell → W :=
  order.foldl (fun acc i ↦ gaussSeidelCellStep solveCell i acc) S

theorem gaussSeidelSweep_def {Cell W : Type*} [DecidableEq Cell]
    (solveCell : (i : Cell) → (Cell → W) → W) (order : List Cell) (S : Cell → W) :
    gaussSeidelSweep solveCell order S =
      order.foldl (fun acc i ↦ gaussSeidelCellStep solveCell i acc) S := rfl

@[simp, grind =]
theorem gaussSeidelSweep_nil {Cell W : Type*} [DecidableEq Cell]
    (solveCell : (i : Cell) → (Cell → W) → W) (S : Cell → W) :
    gaussSeidelSweep solveCell [] S = S := rfl

@[simp, grind =]
theorem gaussSeidelSweep_cons {Cell W : Type*} [DecidableEq Cell]
    (solveCell : (i : Cell) → (Cell → W) → W) (i : Cell) (rest : List Cell) (S : Cell → W) :
    gaussSeidelSweep solveCell (i :: rest) S =
      gaussSeidelSweep solveCell rest (gaussSeidelCellStep solveCell i S) := rfl

end Papers.arxiv_2001_01630
