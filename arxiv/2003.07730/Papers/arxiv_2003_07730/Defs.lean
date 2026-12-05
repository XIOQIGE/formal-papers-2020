module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Fazio, "The Non-Iterative
   Transformation Method", arXiv:2003.07730v1, https://arxiv.org/abs/2003.07730. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Definitions for the Non-Iterative Transformation Method (`arXiv:2003.07730v1`)

Core mathematical definitions, boundary-value and initial-value problem predicates, scaling
transformations, and power-series recurrences from Riccardo Fazio, *The Non-Iterative
Transformation Method* (`arXiv:2003.07730v1`).

## Main declarations

- `IsBoundaryLayerPDESolution`, `IsStreamFunctionSolution`, `blasiusSimilarityEta`,
  `blasiusStreamFromProfile`: steady 2D boundary-layer PDE (Eq. (1)), stream-function
  formulation (Eqs. (2)–(3)), and Blasius similarity variables (Eq. (4), Section 2).
- `IsBlasiusODE`, `IsBlasiusBVPSolution`, `IsBlasiusAuxiliaryIVPSolution`: Blasius differential
  equation, semi-infinite BVP (Eq. (5)), and auxiliary IVP (Eq. (17)).
- `blasiusSeriesCoeff`, `toepferForwardScale`, `toepferInverseScale`, `toepferLambdaFromSlope`:
  Blasius series expansion (Eqs. (6)–(11)) and Töpfer scaling group (Eqs. (12), (16)).
- `IsRubelTruncatedBVPSolution`: Rubel's truncated boundary formulation (Eq. (18)).
- `IsGeneralThirdOrderBVPSolution`, `generalScaleForward`, `generalScaleInverse`,
  `IsScalingInvariantRHS`, `invariantRHSFromReduced`, `generalLambdaFromSlope`: general
  third-order BVP scaling analysis (Eqs. (28)–(34)).
- `naScaledParams`, `IsMovingWallBVPSolution`, `IsMovingWallAuxiliaryIVPSolution`,
  `movingWallLambda`, `IsSlipFlowBVPSolution`, `IsSlipFlowAuxiliaryIVPSolution`,
  `IsSurfaceGasificationBVPSolution`, `IsSurfaceGasificationAuxiliaryIVPSolution`:
  parameter-extended scaling groups for moving wall, slip flow, and surface gasification problems
  (Eqs. (35)–(49), Sections 6–7).
- `IsFalknerSkanODE`, `IsFalknerSkanBVPSolution`, `IsFalknerSkanExponentInvariant`:
  Falkner–Skan governing ODE, BVP, and scaling invariance exponent equations (Eqs. (50)–(52)).

## Source correspondence

- Compiled source: `Fazio2019.tex` (`arXiv:2003.07730v1`), Sections 2–8 (Eqs. (1)–(52)).

## Formalization notes

- Section 4 (Eq. (18) vs. Eq. (5)): `IsBlasiusODE` is parameterized by `c₀ : ℝ` so both
  `c₀ = 1 / 2` (Eq. (5)) and `c₀ = 1` (Eq. (18)) are represented faithfully.
- Section 5 (Eqs. (30)–(31)): `invariantRHSFromReduced` implements the exact scaling-invariant
  exponents `η^{(1 - 3δ)/δ} Φ(η^{-1/δ} u₀, η^{(δ - 1)/δ} u₁, η^{(2δ - 1)/δ} u₂)`, while
  `paperPrintedRHSFromReduced` records the printed formula for counterexample verification.
-/

public section

namespace Papers.arxiv_2003_07730

open Filter Topology

section PartialDerivatives

/-- First partial derivative `∂u/∂y` of a scalar field `u : ℝ × ℝ → ℝ` at `(y, z)`. -/
noncomputable def partialY (u : ℝ × ℝ → ℝ) (y z : ℝ) : ℝ :=
  deriv (fun y' ↦ u (y', z)) y

/-- First partial derivative `∂u/∂z` of a scalar field `u : ℝ × ℝ → ℝ` at `(y, z)`. -/
noncomputable def partialZ (u : ℝ × ℝ → ℝ) (y z : ℝ) : ℝ :=
  deriv (fun z' ↦ u (y, z')) z

/-- Second partial derivative `∂²u/∂z²` of a scalar field `u : ℝ × ℝ → ℝ` at `(y, z)`. -/
noncomputable def partialZZ (u : ℝ × ℝ → ℝ) (y z : ℝ) : ℝ :=
  iteratedDeriv 2 (fun z' ↦ u (y, z')) z

/-- Third partial derivative `∂³u/∂z³` of a scalar field `u : ℝ × ℝ → ℝ` at `(y, z)`. -/
noncomputable def partialZZZ (u : ℝ × ℝ → ℝ) (y z : ℝ) : ℝ :=
  iteratedDeriv 3 (fun z' ↦ u (y, z')) z

/-- Mixed partial derivative `∂²u/(∂y ∂z) = ∂/∂y (∂u/∂z)` at `(y, z)`. -/
noncomputable def partialYZ (u : ℝ × ℝ → ℝ) (y z : ℝ) : ℝ :=
  deriv (fun y' ↦ partialZ u y' z) y

/-- Mixed partial derivative `∂²u/(∂z ∂y) = ∂/∂z (∂u/∂y)` at `(y, z)`. -/
noncomputable def partialZY (u : ℝ × ℝ → ℝ) (y z : ℝ) : ℝ :=
  deriv (fun z' ↦ partialY u y z') z

end PartialDerivatives

section FluidFlow

/-- Steady 2D boundary-layer PDE model (Eq. (1)) for velocity components `(v, w)`
with kinematic viscosity `ν > 0` and mainstream velocity `Vinf > 0` on `y > 0, z ≥ 0`. -/
def IsBoundaryLayerPDESolution (ν Vinf : ℝ) (v w : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 v {p : ℝ × ℝ | 0 < p.1} ∧ ContDiffOn ℝ 1 w {p : ℝ × ℝ | 0 < p.1} ∧
    ∀ y : ℝ, 0 < y →
      (∀ z : ℝ, 0 < z → partialY v y z + partialZ w y z = 0) ∧
      (∀ z : ℝ, 0 < z →
        v (y, z) * partialY v y z + w (y, z) * partialZ v y z = ν * partialZZ v y z) ∧
      v (y, 0) = 0 ∧
      w (y, 0) = 0 ∧
      Tendsto (fun z ↦ v (y, z)) atTop (nhds Vinf)

/-- Stream-function boundary-layer PDE formulation (Eq. (3)) for `ψ(y, z)` with
`v = ∂ψ/∂z` and `w = -∂ψ/∂y` (Eq. (2)). -/
def IsStreamFunctionSolution (ν Vinf : ℝ) (ψ : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 ψ {p : ℝ × ℝ | 0 < p.1} ∧
    ∀ y : ℝ, 0 < y →
      (∀ z : ℝ, 0 < z →
        ν * partialZZZ ψ y z + partialY ψ y z * partialZZ ψ y z -
          partialZ ψ y z * partialYZ ψ y z = 0) ∧
      partialY ψ y 0 = 0 ∧
      partialZ ψ y 0 = 0 ∧
      Tendsto (fun z ↦ partialZ ψ y z) atTop (nhds Vinf)

/-- Blasius similarity coordinate `η = z * (Vinf / (ν * y)) ^ (1 / 2)` (Eq. (4), Section 2.1). -/
noncomputable def blasiusSimilarityEta (ν Vinf y z : ℝ) : ℝ :=
  z * (Vinf / (ν * y)) ^ (1 / 2 : ℝ)

/-- Stream function `ψ(y, z) = (ν * y * Vinf) ^ (1 / 2) * f(η)` induced by a similarity profile `f`
(Eq. (4), Section 2.1). -/
noncomputable def blasiusStreamFromProfile (ν Vinf : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (ν * p.1 * Vinf) ^ (1 / 2 : ℝ) * f (blasiusSimilarityEta ν Vinf p.1 p.2)

/-- Blasius third-order ordinary differential equation `f'''(η) + c₀ * f(η) * f''(η) = 0` on
`[0, ∞)` with nonlinear coupling parameter `c₀` (`c₀ = 1/2` in Eq. (5), `c₀ = 1` in Eq. (18)). -/
def IsBlasiusODE (c₀ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → iteratedDeriv 3 f η + c₀ * f η * iteratedDeriv 2 f η = 0

/-- Classical Blasius boundary value problem (Eq. (5)): `C³` solution on `[0, ∞)` of
`f''' + (1/2) f f'' = 0` with `f(0) = f'(0) = 0` and `f'(η) → 1` as `η → ∞`. -/
def IsBlasiusBVPSolution (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧
    IsBlasiusODE (1 / 2) f ∧
    f 0 = 0 ∧
    deriv f 0 = 0 ∧
    Tendsto (deriv f) atTop (nhds 1)

/-- Auxiliary initial value problem (Eq. (17)) for Töpfer's algorithm: `C³` solution
on `[0, ∞)` of `(f*)''' + (1/2) f* (f*)'' = 0` with `f*(0) = (f*)'(0) = 0` and `(f*)''(0) = p`. -/
def IsBlasiusAuxiliaryIVPSolution (p : ℝ) (fStar : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 fStar ∧
    IsBlasiusODE (1 / 2) fStar ∧
    fStar 0 = 0 ∧
    deriv fStar 0 = 0 ∧
    iteratedDeriv 2 fStar 0 = p

end FluidFlow

section ToepferScaling

/-- Power-series coefficients `C_n` of the Blasius solution `f(η) = (λ/2) η² + ∑_{n ≥ 3} C_n η^n`
satisfying `(m+3)(m+2)(m+1) C_{m+3} + (1/2) ∑_{j=0}^m (j+2)(j+1) C_{j+2} C_{m-j} = 0`
(Eqs. (7)–(10), Section 3). -/
noncomputable def blasiusSeriesCoeff (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => lam / 2
  | m + 3 =>
    -(1 / (2 * ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) *
      ∑ j : Fin (m + 1),
        (((j.1 + 2 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * blasiusSeriesCoeff lam (j.1 + 2) *
          blasiusSeriesCoeff lam (m - j.1))
termination_by n => n
decreasing_by
  all_goals omega

/-- Forward Töpfer scaling transformation `f*(η*) = λ^{-1/3} f(λ^{-1/3} η*)` (Eq. (12)). -/
noncomputable def toepferForwardScale (lam : ℝ) (f : ℝ → ℝ) (ηStar : ℝ) : ℝ :=
  lam ^ (-(1 / 3 : ℝ)) * f (lam ^ (-(1 / 3 : ℝ)) * ηStar)

/-- Inverse Töpfer scaling transformation `f(η) = λ^{1/3} f*(λ^{1/3} η)` recovering the BVP
solution from the auxiliary IVP solution (Section 3.1). -/
noncomputable def toepferInverseScale (lam : ℝ) (fStar : ℝ → ℝ) (η : ℝ) : ℝ :=
  lam ^ (1 / 3 : ℝ) * fStar (lam ^ (1 / 3 : ℝ) * η)

/-- Töpfer shear-stress parameter `λ = [slope]^{-3/2}` (Eq. (16)). -/
noncomputable def toepferLambdaFromSlope (slope : ℝ) : ℝ :=
  slope ^ (-(3 / 2 : ℝ))

end ToepferScaling

section RubelTruncated

/-- Rubel's truncated-boundary Blasius problem (Eq. (18)): `C³` solution `f_M` on `[0, ∞)` of
`f_M''' + c₀ f_M f_M'' = 0` with `f_M(0) = f_M'(0) = 0` and `f_M'(M) = 1`. -/
def IsRubelTruncatedBVPSolution (c₀ M : ℝ) (fM : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 fM ∧
    IsBlasiusODE c₀ fM ∧
    fM 0 = 0 ∧
    deriv fM 0 = 0 ∧
    deriv fM M = 1

end RubelTruncated

section GeneralSimilarity

/-- General third-order BVP (Eq. (28)): `f'''(η) = φ(η, f(η), f'(η), f''(η))` with
`f(0) = a`, `f'(0) = b + c f''(0)`, and `f'(η) → d` as `η → ∞`. -/
def IsGeneralThirdOrderBVPSolution (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (a b c d : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧
    (∀ η : ℝ, 0 ≤ η → iteratedDeriv 3 f η = φ η (f η) (deriv f η) (iteratedDeriv 2 f η)) ∧
    f 0 = a ∧
    deriv f 0 = b + c * iteratedDeriv 2 f 0 ∧
    Tendsto (deriv f) atTop (nhds d)

/-- Forward general scaling group action `f*(η*) = λ f(λ^{-δ} η*)` (Eq. (29)). -/
noncomputable def generalScaleForward (lam δ : ℝ) (f : ℝ → ℝ) (ηStar : ℝ) : ℝ :=
  lam * f (lam ^ (-δ) * ηStar)

/-- Inverse general scaling transformation `f(η) = λ^{-1} f*(λ^δ η)` (Eq. (34)). -/
noncomputable def generalScaleInverse (lam δ : ℝ) (fStar : ℝ → ℝ) (η : ℝ) : ℝ :=
  lam⁻¹ * fStar (lam ^ δ * η)

/-- Scaling invariance of the third-order right-hand side `φ` under `η* = λ^δ η`, `f* = λ f`,
`(f*)' = λ^{1-δ} f'`, `(f*)'' = λ^{1-2δ} f''` (Eq. (29)). -/
def IsScalingInvariantRHS (δ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ lam η u₀ u₁ u₂ : ℝ, 0 < lam → 0 < η →
    φ (lam ^ δ * η) (lam * u₀) (lam ^ (1 - δ) * u₁) (lam ^ (1 - 2 * δ) * u₂) =
      lam ^ (1 - 3 * δ) * φ η u₀ u₁ u₂

/-- Exact scaling-invariant third-order right-hand side constructed from a three-variable reduced
function `Φ`: `η^{(1-3δ)/δ} Φ(η^{-1/δ} u₀, η^{(δ-1)/δ} u₁, η^{(2δ-1)/δ} u₂)`
(corrected Eq. (30)). -/
noncomputable def invariantRHSFromReduced (δ : ℝ) (Φ : ℝ → ℝ → ℝ → ℝ) (η u₀ u₁ u₂ : ℝ) : ℝ :=
  η ^ ((1 - 3 * δ) / δ) *
    Φ (η ^ (-1 / δ) * u₀) (η ^ ((δ - 1) / δ) * u₁) (η ^ ((2 * δ - 1) / δ) * u₂)

/-- Formula printed in Eq. (30) of `Fazio2019.tex` before sign/exponent correction,
retained solely to state the counterexample in `SimilarityExtensions.lean`
(see `README.md` `## Formalization Notes`). -/
noncomputable def paperPrintedRHSFromReduced (δ : ℝ) (Φ : ℝ → ℝ → ℝ → ℝ) (η u₀ u₁ u₂ : ℝ) : ℝ :=
  η ^ (1 - 3 * δ) *
    Φ (η ^ (1 / δ) * u₀) (η ^ ((1 - δ) / δ) * u₁) (η ^ ((1 - 2 * δ) / δ) * u₂)

/-- General scaling parameter recovery `λ = (slope / d)^{1 / (1 - δ)}` (Eq. (33)). -/
noncomputable def generalLambdaFromSlope (δ d slope : ℝ) : ℝ :=
  (slope / d) ^ (1 / (1 - δ))

/-- Auxiliary initial value problem (Eq. (31)) for the general scaling-invariant class:
`(f*)''' = φ(η*, f*, (f*)', (f*)'')` with `f*(0) = (f*)'(0) = 0` and `(f*)''(0) = p`. -/
def IsGeneralAuxiliaryIVPSolution (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (p : ℝ) (fStar : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 fStar ∧
    (∀ ηStar : ℝ, 0 ≤ ηStar →
      iteratedDeriv 3 fStar ηStar =
        φ ηStar (fStar ηStar) (deriv fStar ηStar) (iteratedDeriv 2 fStar ηStar)) ∧
    fStar 0 = 0 ∧
    deriv fStar 0 = 0 ∧
    iteratedDeriv 2 fStar 0 = p

end GeneralSimilarity

section NaExtensions

/-- Na's parameter transformation `(a*, b*, c*) = (λ a, λ^{1-δ} b, λ^δ c)` (Eq. (35)). -/
noncomputable def naScaledParams (lam δ a b c : ℝ) : ℝ × ℝ × ℝ :=
  (lam * a, lam ^ (1 - δ) * b, lam ^ δ * c)

/-- Moving-wall Blasius BVP (Eq. (36)): `f''' + (1/2) f f'' = 0` with `f(0) = 0`,
`f'(0) = b`, and `f'(η) → 1 - b` as `η → ∞`. -/
def IsMovingWallBVPSolution (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧
    IsBlasiusODE (1 / 2) f ∧
    f 0 = 0 ∧
    deriv f 0 = b ∧
    Tendsto (deriv f) atTop (nhds (1 - b))

/-- Auxiliary IVP for the moving-wall problem (Eq. (38)): `(f*)''' + (1/2) f* (f*)'' = 0`
with `f*(0) = 0`, `(f*)'(0) = b*`, and `(f*)''(0) = p`. -/
def IsMovingWallAuxiliaryIVPSolution (bStar p : ℝ) (fStar : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 fStar ∧
    IsBlasiusODE (1 / 2) fStar ∧
    fStar 0 = 0 ∧
    deriv fStar 0 = bStar ∧
    iteratedDeriv 2 fStar 0 = p

/-- Scaling factor `λ = (slope* + b*)^{1/2}` for the moving-wall problem (Eq. (39)). -/
noncomputable def movingWallLambda (slopeStar bStar : ℝ) : ℝ :=
  (slopeStar + bStar) ^ (1 / 2 : ℝ)

/-- Slip-flow Blasius BVP (Eq. (42), Section 6.2): `f''' + (1/2) f f'' = 0` with `f(0) = 0`,
`f'(0) = c f''(0)`, and `f'(η) → 1` as `η → ∞`. -/
def IsSlipFlowBVPSolution (c : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧
    IsBlasiusODE (1 / 2) f ∧
    f 0 = 0 ∧
    deriv f 0 = c * iteratedDeriv 2 f 0 ∧
    Tendsto (deriv f) atTop (nhds 1)

/-- Auxiliary IVP for the slip-flow problem (Section 6.2): `(f*)''' + (1/2) f* (f*)'' = 0` with
`f*(0) = 0`, `(f*)'(0) = c*`, and `(f*)''(0) = 1`. -/
def IsSlipFlowAuxiliaryIVPSolution (cStar : ℝ) (fStar : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 fStar ∧
    IsBlasiusODE (1 / 2) fStar ∧
    fStar 0 = 0 ∧
    deriv fStar 0 = cStar ∧
    iteratedDeriv 2 fStar 0 = 1

/-- Surface gasification Blasius BVP (Eq. (45)): `f''' + f f'' = 0` with
`f(0) = -s f''(0)`, `f'(0) = 0`, and `f'(η) → 1` as `η → ∞`. -/
def IsSurfaceGasificationBVPSolution (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧
    IsBlasiusODE 1 f ∧
    f 0 = -s * iteratedDeriv 2 f 0 ∧
    deriv f 0 = 0 ∧
    Tendsto (deriv f) atTop (nhds 1)

/-- Auxiliary IVP for the surface gasification problem (Eq. (47)):
`(f*)''' + f* (f*)'' = 0` with `f*(0) = -s*`, `(f*)'(0) = 0`, and `(f*)''(0) = 1`. -/
def IsSurfaceGasificationAuxiliaryIVPSolution (sStar : ℝ) (fStar : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 fStar ∧
    IsBlasiusODE 1 fStar ∧
    fStar 0 = -sStar ∧
    deriv fStar 0 = 0 ∧
    iteratedDeriv 2 fStar 0 = 1

end NaExtensions

section FalknerSkan

/-- Falkner–Skan governing third-order differential equation (Eq. (50)):
`f'''(η) + f(η) f''(η) + P (1 - (f'(η))²) = 0` on `[0, ∞)`. -/
def IsFalknerSkanODE (P : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η →
    iteratedDeriv 3 f η + f η * iteratedDeriv 2 f η + P * (1 - (deriv f η) ^ 2) = 0

/-- Falkner–Skan boundary value problem (Eq. (50)):
`f''' + f f'' + P (1 - (f')²) = 0` with `f(0) = f'(0) = 0` and `f'(η) → 1` as `η → ∞`. -/
def IsFalknerSkanBVPSolution (P : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧
    IsFalknerSkanODE P f ∧
    f 0 = 0 ∧
    deriv f 0 = 0 ∧
    Tendsto (deriv f) atTop (nhds 1)

/-- Scaling invariance exponent conditions `α₂ - 3 α₁ = 2 (α₂ - α₁) = α₃ = α₃ + 2 (α₂ - α₁)`
for the Falkner–Skan equation (Eq. (52)). -/
def IsFalknerSkanExponentInvariant (α₁ α₂ α₃ : ℝ) : Prop :=
  α₂ - 3 * α₁ = 2 * (α₂ - α₁) ∧
    2 * (α₂ - α₁) = α₃ ∧
    α₃ = α₃ + 2 * (α₂ - α₁)

end FalknerSkan

section UnfoldingAPI

theorem partialY_def (u : ℝ × ℝ → ℝ) (y z : ℝ) :
    partialY u y z = deriv (fun y' ↦ u (y', z)) y := by rfl

theorem partialZ_def (u : ℝ × ℝ → ℝ) (y z : ℝ) :
    partialZ u y z = deriv (fun z' ↦ u (y, z')) z := by rfl

theorem partialZZ_def (u : ℝ × ℝ → ℝ) (y z : ℝ) :
    partialZZ u y z = iteratedDeriv 2 (fun z' ↦ u (y, z')) z := by rfl

theorem partialZZZ_def (u : ℝ × ℝ → ℝ) (y z : ℝ) :
    partialZZZ u y z = iteratedDeriv 3 (fun z' ↦ u (y, z')) z := by rfl

theorem partialYZ_def (u : ℝ × ℝ → ℝ) (y z : ℝ) :
    partialYZ u y z = deriv (fun y' ↦ partialZ u y' z) y := by rfl

theorem partialZY_def (u : ℝ × ℝ → ℝ) (y z : ℝ) :
    partialZY u y z = deriv (fun z' ↦ partialY u y z') z := by rfl

theorem isBoundaryLayerPDESolution_def (ν Vinf : ℝ) (v w : ℝ × ℝ → ℝ) :
    IsBoundaryLayerPDESolution ν Vinf v w ↔
      ContDiffOn ℝ 2 v {p : ℝ × ℝ | 0 < p.1} ∧ ContDiffOn ℝ 1 w {p : ℝ × ℝ | 0 < p.1} ∧
        ∀ y : ℝ, 0 < y →
          (∀ z : ℝ, 0 < z → partialY v y z + partialZ w y z = 0) ∧
          (∀ z : ℝ, 0 < z →
            v (y, z) * partialY v y z + w (y, z) * partialZ v y z = ν * partialZZ v y z) ∧
          v (y, 0) = 0 ∧ w (y, 0) = 0 ∧ Tendsto (fun z ↦ v (y, z)) atTop (nhds Vinf) := by
  rfl

theorem isStreamFunctionSolution_def (ν Vinf : ℝ) (ψ : ℝ × ℝ → ℝ) :
    IsStreamFunctionSolution ν Vinf ψ ↔
      ContDiffOn ℝ 3 ψ {p : ℝ × ℝ | 0 < p.1} ∧
        ∀ y : ℝ, 0 < y →
          (∀ z : ℝ, 0 < z →
            ν * partialZZZ ψ y z + partialY ψ y z * partialZZ ψ y z -
              partialZ ψ y z * partialYZ ψ y z = 0) ∧
          partialY ψ y 0 = 0 ∧ partialZ ψ y 0 = 0 ∧
          Tendsto (fun z ↦ partialZ ψ y z) atTop (nhds Vinf) := by
  rfl

theorem blasiusSimilarityEta_def (ν Vinf y z : ℝ) :
    blasiusSimilarityEta ν Vinf y z = z * (Vinf / (ν * y)) ^ (1 / 2 : ℝ) := by rfl

theorem blasiusStreamFromProfile_def (ν Vinf : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    blasiusStreamFromProfile ν Vinf f p =
      (ν * p.1 * Vinf) ^ (1 / 2 : ℝ) * f (blasiusSimilarityEta ν Vinf p.1 p.2) := by rfl

theorem isBlasiusODE_def (c₀ : ℝ) (f : ℝ → ℝ) :
    IsBlasiusODE c₀ f ↔
      ∀ η : ℝ, 0 ≤ η → iteratedDeriv 3 f η + c₀ * f η * iteratedDeriv 2 f η = 0 := by
  rfl

theorem isBlasiusBVPSolution_def (f : ℝ → ℝ) :
    IsBlasiusBVPSolution f ↔
      ContDiff ℝ 3 f ∧ IsBlasiusODE (1 / 2) f ∧ f 0 = 0 ∧ deriv f 0 = 0 ∧
        Tendsto (deriv f) atTop (nhds 1) := by
  rfl

theorem isBlasiusAuxiliaryIVPSolution_def (p : ℝ) (fStar : ℝ → ℝ) :
    IsBlasiusAuxiliaryIVPSolution p fStar ↔
      ContDiff ℝ 3 fStar ∧ IsBlasiusODE (1 / 2) fStar ∧ fStar 0 = 0 ∧ deriv fStar 0 = 0 ∧
        iteratedDeriv 2 fStar 0 = p := by
  rfl

@[simp]
theorem blasiusSeriesCoeff_zero (lam : ℝ) : blasiusSeriesCoeff lam 0 = 0 := by
  simp [blasiusSeriesCoeff]

@[simp]
theorem blasiusSeriesCoeff_one (lam : ℝ) : blasiusSeriesCoeff lam 1 = 0 := by
  simp [blasiusSeriesCoeff]

@[simp]
theorem blasiusSeriesCoeff_two (lam : ℝ) : blasiusSeriesCoeff lam 2 = lam / 2 := by
  simp [blasiusSeriesCoeff]

theorem blasiusSeriesCoeff_succ_succ_succ (lam : ℝ) (m : ℕ) :
    blasiusSeriesCoeff lam (m + 3) =
      -(1 / (2 * ((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) *
        ∑ j : Fin (m + 1),
          (((j.1 + 2 : ℕ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * blasiusSeriesCoeff lam (j.1 + 2) *
            blasiusSeriesCoeff lam (m - j.1)) := by
  rw [blasiusSeriesCoeff]

theorem toepferForwardScale_def (lam : ℝ) (f : ℝ → ℝ) (ηStar : ℝ) :
    toepferForwardScale lam f ηStar = lam ^ (-(1 / 3 : ℝ)) * f (lam ^ (-(1 / 3 : ℝ)) * ηStar) := by
  rfl

theorem toepferInverseScale_def (lam : ℝ) (fStar : ℝ → ℝ) (η : ℝ) :
    toepferInverseScale lam fStar η = lam ^ (1 / 3 : ℝ) * fStar (lam ^ (1 / 3 : ℝ) * η) := by
  rfl

theorem toepferLambdaFromSlope_def (slope : ℝ) :
    toepferLambdaFromSlope slope = slope ^ (-(3 / 2 : ℝ)) := by
  rfl

theorem isRubelTruncatedBVPSolution_def (c₀ M : ℝ) (fM : ℝ → ℝ) :
    IsRubelTruncatedBVPSolution c₀ M fM ↔
      ContDiff ℝ 3 fM ∧ IsBlasiusODE c₀ fM ∧ fM 0 = 0 ∧ deriv fM 0 = 0 ∧ deriv fM M = 1 := by
  rfl

theorem isGeneralThirdOrderBVPSolution_def (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (a b c d : ℝ) (f : ℝ → ℝ) :
    IsGeneralThirdOrderBVPSolution φ a b c d f ↔
      ContDiff ℝ 3 f ∧
        (∀ η : ℝ, 0 ≤ η → iteratedDeriv 3 f η = φ η (f η) (deriv f η) (iteratedDeriv 2 f η)) ∧
        f 0 = a ∧ deriv f 0 = b + c * iteratedDeriv 2 f 0 ∧ Tendsto (deriv f) atTop (nhds d) := by
  rfl

theorem generalScaleForward_def (lam δ : ℝ) (f : ℝ → ℝ) (ηStar : ℝ) :
    generalScaleForward lam δ f ηStar = lam * f (lam ^ (-δ) * ηStar) := by
  rfl

theorem generalScaleInverse_def (lam δ : ℝ) (fStar : ℝ → ℝ) (η : ℝ) :
    generalScaleInverse lam δ fStar η = lam⁻¹ * fStar (lam ^ δ * η) := by
  rfl

theorem isScalingInvariantRHS_def (δ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsScalingInvariantRHS δ φ ↔
      ∀ lam η u₀ u₁ u₂ : ℝ, 0 < lam → 0 < η →
        φ (lam ^ δ * η) (lam * u₀) (lam ^ (1 - δ) * u₁) (lam ^ (1 - 2 * δ) * u₂) =
          lam ^ (1 - 3 * δ) * φ η u₀ u₁ u₂ := by
  rfl

theorem invariantRHSFromReduced_def (δ : ℝ) (Φ : ℝ → ℝ → ℝ → ℝ) (η u₀ u₁ u₂ : ℝ) :
    invariantRHSFromReduced δ Φ η u₀ u₁ u₂ =
      η ^ ((1 - 3 * δ) / δ) *
        Φ (η ^ (-1 / δ) * u₀) (η ^ ((δ - 1) / δ) * u₁) (η ^ ((2 * δ - 1) / δ) * u₂) := by
  rfl

theorem paperPrintedRHSFromReduced_def (δ : ℝ) (Φ : ℝ → ℝ → ℝ → ℝ) (η u₀ u₁ u₂ : ℝ) :
    paperPrintedRHSFromReduced δ Φ η u₀ u₁ u₂ =
      η ^ (1 - 3 * δ) *
        Φ (η ^ (1 / δ) * u₀) (η ^ ((1 - δ) / δ) * u₁) (η ^ ((1 - 2 * δ) / δ) * u₂) := by
  rfl

theorem generalLambdaFromSlope_def (δ d slope : ℝ) :
    generalLambdaFromSlope δ d slope = (slope / d) ^ (1 / (1 - δ)) := by
  rfl

theorem isGeneralAuxiliaryIVPSolution_def (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (p : ℝ) (fStar : ℝ → ℝ) :
    IsGeneralAuxiliaryIVPSolution φ p fStar ↔
      ContDiff ℝ 3 fStar ∧
        (∀ ηStar : ℝ, 0 ≤ ηStar →
          iteratedDeriv 3 fStar ηStar =
            φ ηStar (fStar ηStar) (deriv fStar ηStar) (iteratedDeriv 2 fStar ηStar)) ∧
        fStar 0 = 0 ∧ deriv fStar 0 = 0 ∧ iteratedDeriv 2 fStar 0 = p := by
  rfl

theorem naScaledParams_def (lam δ a b c : ℝ) :
    naScaledParams lam δ a b c = (lam * a, lam ^ (1 - δ) * b, lam ^ δ * c) := by
  rfl

theorem isMovingWallBVPSolution_def (b : ℝ) (f : ℝ → ℝ) :
    IsMovingWallBVPSolution b f ↔
      ContDiff ℝ 3 f ∧ IsBlasiusODE (1 / 2) f ∧ f 0 = 0 ∧ deriv f 0 = b ∧
        Tendsto (deriv f) atTop (nhds (1 - b)) := by
  rfl

theorem isMovingWallAuxiliaryIVPSolution_def (bStar p : ℝ) (fStar : ℝ → ℝ) :
    IsMovingWallAuxiliaryIVPSolution bStar p fStar ↔
      ContDiff ℝ 3 fStar ∧ IsBlasiusODE (1 / 2) fStar ∧ fStar 0 = 0 ∧ deriv fStar 0 = bStar ∧
        iteratedDeriv 2 fStar 0 = p := by
  rfl

theorem movingWallLambda_def (slopeStar bStar : ℝ) :
    movingWallLambda slopeStar bStar = (slopeStar + bStar) ^ (1 / 2 : ℝ) := by
  rfl

theorem isSlipFlowBVPSolution_def (c : ℝ) (f : ℝ → ℝ) :
    IsSlipFlowBVPSolution c f ↔
      ContDiff ℝ 3 f ∧ IsBlasiusODE (1 / 2) f ∧ f 0 = 0 ∧
        deriv f 0 = c * iteratedDeriv 2 f 0 ∧ Tendsto (deriv f) atTop (nhds 1) := by
  rfl

theorem isSlipFlowAuxiliaryIVPSolution_def (cStar : ℝ) (fStar : ℝ → ℝ) :
    IsSlipFlowAuxiliaryIVPSolution cStar fStar ↔
      ContDiff ℝ 3 fStar ∧ IsBlasiusODE (1 / 2) fStar ∧ fStar 0 = 0 ∧ deriv fStar 0 = cStar ∧
        iteratedDeriv 2 fStar 0 = 1 := by
  rfl

theorem isSurfaceGasificationBVPSolution_def (s : ℝ) (f : ℝ → ℝ) :
    IsSurfaceGasificationBVPSolution s f ↔
      ContDiff ℝ 3 f ∧ IsBlasiusODE 1 f ∧ f 0 = -s * iteratedDeriv 2 f 0 ∧ deriv f 0 = 0 ∧
        Tendsto (deriv f) atTop (nhds 1) := by
  rfl

theorem isSurfaceGasificationAuxiliaryIVPSolution_def (sStar : ℝ) (fStar : ℝ → ℝ) :
    IsSurfaceGasificationAuxiliaryIVPSolution sStar fStar ↔
      ContDiff ℝ 3 fStar ∧ IsBlasiusODE 1 fStar ∧ fStar 0 = -sStar ∧ deriv fStar 0 = 0 ∧
        iteratedDeriv 2 fStar 0 = 1 := by
  rfl

theorem isFalknerSkanODE_def (P : ℝ) (f : ℝ → ℝ) :
    IsFalknerSkanODE P f ↔
      ∀ η : ℝ, 0 ≤ η →
        iteratedDeriv 3 f η + f η * iteratedDeriv 2 f η + P * (1 - (deriv f η) ^ 2) = 0 := by
  rfl

theorem isFalknerSkanBVPSolution_def (P : ℝ) (f : ℝ → ℝ) :
    IsFalknerSkanBVPSolution P f ↔
      ContDiff ℝ 3 f ∧ IsFalknerSkanODE P f ∧ f 0 = 0 ∧ deriv f 0 = 0 ∧
        Tendsto (deriv f) atTop (nhds 1) := by
  rfl

theorem isFalknerSkanExponentInvariant_def (α₁ α₂ α₃ : ℝ) :
    IsFalknerSkanExponentInvariant α₁ α₂ α₃ ↔
      α₂ - 3 * α₁ = 2 * (α₂ - α₁) ∧
      2 * (α₂ - α₁) = α₃ ∧
      α₃ = α₃ + 2 * (α₂ - α₁) := by
  rfl

end UnfoldingAPI

end Papers.arxiv_2003_07730
