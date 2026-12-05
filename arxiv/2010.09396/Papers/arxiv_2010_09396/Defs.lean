module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iulian Martin, Ronald Quirchmayr,
   "Explicit and exact solutions concerning the Antarctic Circumpolar Current with variable
   density in spherical coordinates", arXiv:2010.09396 (v1), https://arxiv.org/abs/2010.09396,
   DOI: https://doi.org/10.1063/1.5120627. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact

/-!
# Definitions for Exact Solutions of the Antarctic Circumpolar Current

Core definitions for the steady, purely-azimuthal, stratified geophysical fluid model in
spherical coordinates, its characteristic curves, explicit azimuthal velocity and pressure
formulas, and the dimensionless free-surface operator.

## Main declarations

- `Papers.arxiv_2010_09396.eR`, `eTheta`, `ePhi`: right-handed spherical unit basis vectors.
- `Papers.arxiv_2010_09396.accLatSet`, `ACCLat`: the polar angle interval
  `[3π / 4 - π / 18, 3π / 4 + π / 18]` covering the Antarctic Circumpolar Current.
- `Papers.arxiv_2010_09396.SatisfiesAzimuthalEuler`: the steady purely-azimuthal Euler system
  with variable density, Coriolis and centripetal accelerations, and meridional body force.
- `Papers.arxiv_2010_09396.charAngle`, `charRadius`, `charEndTime`: characteristic curves and
  parameter-time map solving the first-order transport equation.
- `Papers.arxiv_2010_09396.charForcingIntegral`, `explicitAzimuthalVel`, `explicitPressure`:
  explicit integral formulas for the azimuthal velocity and pressure fields.
- `Papers.arxiv_2010_09396.freeSurfaceOp`, `freeSurfaceLinDeriv`: the dimensionless
  free-surface operator on `freeSurfaceBall × C(ACCLat, ℝ)` and its Fréchet derivative at
  `(0, P₀)`.

## Source correspondence

- `eR`, `eTheta`, `ePhi`, `omegaVec`, `posVec`, `velVec`, `bodyForceVec`: spherical coordinate
  vectors and rotating-frame fields (`ACCdensity_final.tex`, Section 2, `spherical.pdf`).
- `accLatSet`, `ACCLat`: ACC polar-angle band (Eq. (2.1)).
- `SatisfiesAzimuthalEuler`: steady purely-azimuthal Euler equations (Eq. (2.7)).
- `reducedZ`, `reducedU`, `forcingTermH`, `SatisfiesCharacteristicPDE`: reduced variables and
  characteristic PDE (Eqs. (3.3), (3.7), (3.18), (3.8)).
- `charAngle`, `charRadius`, `charEndTime`: characteristic solution (Eqs. (3.9), (3.16)–(3.17)).
- `charForcingIntegral`, `explicitAzimuthalVel`, `explicitPressure`: explicit velocity and
  pressure (Eqs. (3.24), (3.20), (3.27)).
- `surfacePressure0`, `atmPressureRef`, `nondimSurfacePressure0`, `freeSurfaceBall`,
  `freeSurfaceOp`, `freeSurfaceLinDeriv`: dimensionless free-surface operator and derivative
  (Eqs. (3.29)–(3.31), (3.33), (3.35), (3.38)).
-/

public section

namespace Papers.arxiv_2010_09396

/-- Radial unit vector `e_r(θ, φ)` in right-handed spherical coordinates. -/
noncomputable def eR (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Polar unit vector `e_θ(θ, φ)` pointing from North to South. -/
noncomputable def eTheta (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

/-- Azimuthal unit vector `e_φ(φ)` pointing from West to East. -/
noncomputable def ePhi (φ : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin φ, Real.cos φ, 0]

/-- Earth's angular velocity vector `Ω (e_r cos θ - e_θ sin θ)` in spherical components. -/
noncomputable def omegaVec (Ω θ φ : ℝ) : Fin 3 → ℝ :=
  Ω • (Real.cos θ • eR θ φ - Real.sin θ • eTheta θ φ)

/-- Position vector `r e_r(θ, φ)` from the centre of the Earth. -/
noncomputable def posVec (r θ φ : ℝ) : Fin 3 → ℝ :=
  r • eR θ φ

/-- Velocity vector `u e_r + v e_θ + w e_φ` in spherical coordinates. -/
noncomputable def velVec (u v w θ φ : ℝ) : Fin 3 → ℝ :=
  u • eR θ φ + v • eTheta θ φ + w • ePhi φ

/-- Body-force vector `(-g, G, 0)` in the spherical frame `(e_r, e_θ, e_φ)`. -/
noncomputable def bodyForceVec (g G θ φ : ℝ) : Fin 3 → ℝ :=
  (-g) • eR θ φ + G • eTheta θ φ

/-- Compact polar-angle interval `I = [3π/4 - π/18, 3π/4 + π/18]` for the ACC region. -/
noncomputable abbrev accLatSet : Set ℝ :=
  Set.Icc (3 * Real.pi / 4 - Real.pi / 18) (3 * Real.pi / 4 + Real.pi / 18)

/-- Subtype of polar angles `θ ∈ I` in the Antarctic Circumpolar Current region. -/
abbrev ACCLat : Type := accLatSet

/-- Steady purely-azimuthal Euler equations for an incompressible inviscid stratified fluid
with density `ρ(r, θ)`, azimuthal velocity `w(r, θ)`, pressure partial derivatives `pr(r, θ)`
and `pθ(r, θ)`, gravitational acceleration `g`, rotation speed `Ω`, and meridional body force
`G(r, θ)` at `(r, θ)`. -/
def SatisfiesAzimuthalEuler (ρ : ℝ → ℝ → ℝ) (g Ω : ℝ) (G w pr pθ : ℝ → ℝ → ℝ)
    (r θ : ℝ) : Prop :=
  -(w r θ) ^ 2 / r - 2 * Ω * w r θ * Real.sin θ - r * Ω ^ 2 * (Real.sin θ) ^ 2 =
      -(1 / ρ r θ) * pr r θ - g ∧
    -(w r θ) ^ 2 / r * Real.cot θ - 2 * Ω * w r θ * Real.cos θ -
      r * Ω ^ 2 * Real.sin θ * Real.cos θ =
      -(1 / (ρ r θ * r)) * pθ r θ + G r θ

/-- Auxiliary quantity `Z(r, θ) = (w(r, θ) + Ω r sin θ)^2 / r`. -/
noncomputable def reducedZ (Ω : ℝ) (w : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  (w r θ + Ω * r * Real.sin θ) ^ 2 / r

/-- Auxiliary quantity `U(r, θ) = ρ(r, θ) r Z(r, θ)`. -/
noncomputable def reducedU (ρ : ℝ → ℝ → ℝ) (Ω : ℝ) (w : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  ρ r θ * r * reducedZ Ω w r θ

/-- Combined density-forcing product `H(r, θ) = r ρ(r, θ) G(r, θ)`. -/
noncomputable def forcingTermH (ρ G : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  r * ρ r θ * G r θ

/-- First-order linear PDE `-(r cos θ) U_r + (sin θ) U_θ = (r sin θ) (g ρ_θ + H_r)`
obtained by eliminating pressure from the steady purely-azimuthal Euler equations. -/
def SatisfiesCharacteristicPDE (Ur Uθ ρθ Hr : ℝ → ℝ → ℝ) (g r θ : ℝ) : Prop :=
  -(r * Real.cos θ) * Ur r θ + Real.sin θ * Uθ r θ =
    r * Real.sin θ * (g * ρθ r θ + Hr r θ)

/-- Polar-angle characteristic `θ̄(s) = arccos((1 - exp(2s)) / (1 + exp(2s)))`. -/
noncomputable def charAngle (s : ℝ) : ℝ :=
  Real.arccos ((1 - Real.exp (2 * s)) / (1 + Real.exp (2 * s)))

/-- Radial characteristic `r̄(s) = (r sin θ / 2) (exp s + exp(-s))` passing through
`(r sin θ, π / 2)` at `s = 0` and `(r, θ)` at `s = f(θ)`. -/
noncomputable def charRadius (r θ s : ℝ) : ℝ :=
  (r * Real.sin θ / 2) * (Real.exp s + Real.exp (-s))

/-- Characteristic arrival time `f(θ) = (1 / 2) ln((1 - cos θ) / (1 + cos θ))`. -/
noncomputable def charEndTime (θ : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 - Real.cos θ) / (1 + Real.cos θ))

/-- Characteristic line integral `F(y, θ)` of `g ρ_θ + H_r` from `s = 0` to `s = f(θ)`. -/
noncomputable def charForcingIntegral (g : ℝ) (ρθ Hr : ℝ → ℝ → ℝ) (y θ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..charEndTime θ,
    (g * ρθ (y * (Real.exp s + Real.exp (-s)) / 2) (charAngle s) +
      Hr (y * (Real.exp s + Real.exp (-s)) / 2) (charAngle s))

/-- Explicit azimuthal velocity formula `w(r, θ)` parameterized by an arbitrary function `F`. -/
noncomputable def explicitAzimuthalVel (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (r θ : ℝ) : ℝ :=
  -Ω * r * Real.sin θ +
    Real.sqrt ((F (r * Real.sin θ) +
      r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ) / ρ r θ)

/-- Explicit pressure formula `p(r, θ)` parameterized by constants `a, b` and function `F`. -/
noncomputable def explicitPressure (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b r θ : ℝ) : ℝ :=
  b - g * (∫ r' in a..r, ρ r' θ) +
    (∫ y in (a * Real.sin θ)..(r * Real.sin θ),
      (F y / y + charForcingIntegral g ρθ Hr y θ)) +
    (∫ θ' in (3 * Real.pi / 4)..θ,
      (F (a * Real.sin θ') * Real.cot θ' +
        charForcingIntegral g ρθ Hr (a * Real.sin θ') θ' * a * Real.cos θ' + H a θ'))

/-- Surface pressure `P₀(θ) = p(R, θ)` at the undisturbed spherical surface `h ≡ 0`. -/
noncomputable def surfacePressure0 (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R θ : ℝ) : ℝ :=
  explicitPressure g ρ ρθ Hr F H a b R θ

/-- Constant atmospheric pressure reference `P_a = P₀(3π / 4)` at the centre of the ACC band. -/
noncomputable def atmPressureRef (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ) : ℝ :=
  surfacePressure0 g ρ ρθ Hr F H a b R (3 * Real.pi / 4)

/-- Dimensionless undisturbed surface pressure `P₀(θ) / P_a` on `ACCLat`. -/
noncomputable def nondimSurfacePressure0 (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hP0 : ContinuousOn (surfacePressure0 g ρ ρθ Hr F H a b R) accLatSet) :
    C(ACCLat, ℝ) :=
  ⟨fun θ ↦ surfacePressure0 g ρ ρθ Hr F H a b R θ.1 / atmPressureRef g ρ ρθ Hr F H a b R,
    (hP0.comp_continuous continuous_subtype_val fun θ ↦ θ.2).div_const _⟩

/-- Open ball `B ⊂ C(ACCLat, ℝ)` of radius `10⁻⁵` centered at `0` for realistic dimensionless
free-surface distortions `h / R`. -/
noncomputable def freeSurfaceBall : Set C(ACCLat, ℝ) :=
  Metric.ball 0 (10 ^ (-5 : ℤ))

/-- Dimensionless nonlinear free-surface operator `F(h, P)` on `freeSurfaceBall × C(ACCLat, ℝ)`. -/
noncomputable def freeSurfaceOp (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hP : ∀ h ∈ freeSurfaceBall,
      Continuous fun θ : ACCLat ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + h θ) * R) θ.1)
    (h : freeSurfaceBall) (P : C(ACCLat, ℝ)) : C(ACCLat, ℝ) :=
  -P + ⟨fun θ ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + h.1 θ) * R) θ.1 /
      atmPressureRef g ρ ρθ Hr F H a b R, (hP h.1 h.2).div_const _⟩

/-- Pointwise multiplier `m(θ) = (ρ(R, θ) / P_a) (-g R + (w(R, θ) + Ω R sin θ)^2)` of the
linearized free-surface operator `D_h F(0, P₀)`. -/
noncomputable def freeSurfaceMultiplier (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R θ : ℝ) : ℝ :=
  (ρ R θ / atmPressureRef g ρ ρθ Hr F H a b R) *
    (-g * R + (explicitAzimuthalVel Ω g ρ ρθ Hr F R θ + Ω * R * Real.sin θ) ^ 2)

/-- Linearization `D_h F(0, P₀) : C(ACCLat, ℝ) →L[ℝ] C(ACCLat, ℝ)` acting by pointwise
multiplication by `freeSurfaceMultiplier`. -/
noncomputable def freeSurfaceLinDeriv (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hm : ContinuousOn (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R) accLatSet) :
    C(ACCLat, ℝ) →L[ℝ] C(ACCLat, ℝ) where
  toFun φ := ⟨fun θ ↦ freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ.1 * φ θ,
    (hm.comp_continuous continuous_subtype_val fun θ ↦ θ.2).mul φ.continuous⟩
  map_add' φ ψ := by ext θ; simp [mul_add]
  map_smul' c φ := by ext θ; simp; ring
  cont := by
    let mC : C(ACCLat, ℝ) := ⟨fun θ ↦ freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ.1,
      hm.comp_continuous continuous_subtype_val fun θ ↦ θ.2⟩
    have hmul : Continuous fun φ : C(ACCLat, ℝ) ↦ mC * φ := continuous_const.mul continuous_id
    convert hmul using 1

lemma eR_def (θ φ : ℝ) :
    eR θ φ = ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by
  unfold eR; rfl

lemma eTheta_def (θ φ : ℝ) :
    eTheta θ φ = ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] := by
  unfold eTheta; rfl

lemma ePhi_def (φ : ℝ) :
    ePhi φ = ![-Real.sin φ, Real.cos φ, 0] := by
  unfold ePhi; rfl

lemma omegaVec_def (Ω θ φ : ℝ) :
    omegaVec Ω θ φ = Ω • (Real.cos θ • eR θ φ - Real.sin θ • eTheta θ φ) := by
  unfold omegaVec; rfl

lemma posVec_def (r θ φ : ℝ) :
    posVec r θ φ = r • eR θ φ := by
  unfold posVec; rfl

lemma velVec_def (u v w θ φ : ℝ) :
    velVec u v w θ φ = u • eR θ φ + v • eTheta θ φ + w • ePhi φ := by
  unfold velVec; rfl

lemma bodyForceVec_def (g G θ φ : ℝ) :
    bodyForceVec g G θ φ = (-g) • eR θ φ + G • eTheta θ φ := by
  unfold bodyForceVec; rfl

lemma accLatSet_def :
    accLatSet = Set.Icc (3 * Real.pi / 4 - Real.pi / 18) (3 * Real.pi / 4 + Real.pi / 18) := rfl

lemma satisfiesAzimuthalEuler_def (ρ : ℝ → ℝ → ℝ) (g Ω : ℝ) (G w pr pθ : ℝ → ℝ → ℝ)
    (r θ : ℝ) :
    SatisfiesAzimuthalEuler ρ g Ω G w pr pθ r θ ↔
      (-(w r θ) ^ 2 / r - 2 * Ω * w r θ * Real.sin θ - r * Ω ^ 2 * (Real.sin θ) ^ 2 =
          -(1 / ρ r θ) * pr r θ - g ∧
        -(w r θ) ^ 2 / r * Real.cot θ - 2 * Ω * w r θ * Real.cos θ -
          r * Ω ^ 2 * Real.sin θ * Real.cos θ =
          -(1 / (ρ r θ * r)) * pθ r θ + G r θ) := by
  unfold SatisfiesAzimuthalEuler; rfl

lemma reducedZ_def (Ω : ℝ) (w : ℝ → ℝ → ℝ) (r θ : ℝ) :
    reducedZ Ω w r θ = (w r θ + Ω * r * Real.sin θ) ^ 2 / r := by
  unfold reducedZ; rfl

lemma reducedU_def (ρ : ℝ → ℝ → ℝ) (Ω : ℝ) (w : ℝ → ℝ → ℝ) (r θ : ℝ) :
    reducedU ρ Ω w r θ = ρ r θ * r * reducedZ Ω w r θ := by
  unfold reducedU; rfl

lemma forcingTermH_def (ρ G : ℝ → ℝ → ℝ) (r θ : ℝ) :
    forcingTermH ρ G r θ = r * ρ r θ * G r θ := by
  unfold forcingTermH; rfl

lemma satisfiesCharacteristicPDE_def (Ur Uθ ρθ Hr : ℝ → ℝ → ℝ) (g r θ : ℝ) :
    SatisfiesCharacteristicPDE Ur Uθ ρθ Hr g r θ ↔
      -(r * Real.cos θ) * Ur r θ + Real.sin θ * Uθ r θ =
        r * Real.sin θ * (g * ρθ r θ + Hr r θ) := by
  unfold SatisfiesCharacteristicPDE; rfl

lemma charAngle_def (s : ℝ) :
    charAngle s = Real.arccos ((1 - Real.exp (2 * s)) / (1 + Real.exp (2 * s))) := by
  unfold charAngle; rfl

lemma charRadius_def (r θ s : ℝ) :
    charRadius r θ s = (r * Real.sin θ / 2) * (Real.exp s + Real.exp (-s)) := by
  unfold charRadius; rfl

lemma charEndTime_def (θ : ℝ) :
    charEndTime θ = (1 / 2) * Real.log ((1 - Real.cos θ) / (1 + Real.cos θ)) := by
  unfold charEndTime; rfl

lemma charForcingIntegral_def (g : ℝ) (ρθ Hr : ℝ → ℝ → ℝ) (y θ : ℝ) :
    charForcingIntegral g ρθ Hr y θ =
      ∫ s in (0 : ℝ)..charEndTime θ,
        (g * ρθ (y * (Real.exp s + Real.exp (-s)) / 2) (charAngle s) +
          Hr (y * (Real.exp s + Real.exp (-s)) / 2) (charAngle s)) := by
  unfold charForcingIntegral; rfl

lemma explicitAzimuthalVel_def (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (r θ : ℝ) :
    explicitAzimuthalVel Ω g ρ ρθ Hr F r θ =
      -Ω * r * Real.sin θ +
        Real.sqrt ((F (r * Real.sin θ) +
          r * Real.sin θ * charForcingIntegral g ρθ Hr (r * Real.sin θ) θ) / ρ r θ) := by
  unfold explicitAzimuthalVel; rfl

lemma explicitPressure_def (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (a b r θ : ℝ) :
    explicitPressure g ρ ρθ Hr F H a b r θ =
      b - g * (∫ r' in a..r, ρ r' θ) +
        (∫ y in (a * Real.sin θ)..(r * Real.sin θ),
          (F y / y + charForcingIntegral g ρθ Hr y θ)) +
        (∫ θ' in (3 * Real.pi / 4)..θ,
          (F (a * Real.sin θ') * Real.cot θ' +
            charForcingIntegral g ρθ Hr (a * Real.sin θ') θ' * a * Real.cos θ' +
            H a θ')) := by
  unfold explicitPressure; rfl

lemma surfacePressure0_def (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (a b R θ : ℝ) :
    surfacePressure0 g ρ ρθ Hr F H a b R θ = explicitPressure g ρ ρθ Hr F H a b R θ := by
  unfold surfacePressure0; rfl

lemma atmPressureRef_def (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (a b R : ℝ) :
    atmPressureRef g ρ ρθ Hr F H a b R =
      surfacePressure0 g ρ ρθ Hr F H a b R (3 * Real.pi / 4) := by
  unfold atmPressureRef; rfl

@[simp]
lemma nondimSurfacePressure0_apply (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hP0 : ContinuousOn (surfacePressure0 g ρ ρθ Hr F H a b R) accLatSet)
    (θ : ACCLat) :
    nondimSurfacePressure0 g ρ ρθ Hr F H a b R hP0 θ =
      surfacePressure0 g ρ ρθ Hr F H a b R θ.1 / atmPressureRef g ρ ρθ Hr F H a b R := by
  unfold nondimSurfacePressure0; rfl

lemma freeSurfaceBall_def :
    freeSurfaceBall = Metric.ball (0 : C(ACCLat, ℝ)) (10 ^ (-5 : ℤ)) := by
  unfold freeSurfaceBall; rfl

/-- The undisturbed flat surface `h ≡ 0` lies in `freeSurfaceBall`. -/
lemma zero_mem_freeSurfaceBall : (0 : C(ACCLat, ℝ)) ∈ freeSurfaceBall := by
  rw [freeSurfaceBall_def, Metric.mem_ball, dist_self]
  exact zpow_pos (show (0 : ℝ) < 10 from (Nat.cast_pos (α := ℝ)).mpr (by decide)) (-5 : ℤ)

@[simp]
lemma freeSurfaceOp_apply (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hP : ∀ h ∈ freeSurfaceBall,
      Continuous fun θ : ACCLat ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + h θ) * R) θ.1)
    (h : freeSurfaceBall) (P : C(ACCLat, ℝ)) (θ : ACCLat) :
    freeSurfaceOp g ρ ρθ Hr F H a b R hP h P θ =
      -P θ + explicitPressure g ρ ρθ Hr F H a b ((1 + h.1 θ) * R) θ.1 /
        atmPressureRef g ρ ρθ Hr F H a b R := by
  unfold freeSurfaceOp; rfl

lemma freeSurfaceMultiplier_def (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R θ : ℝ) :
    freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ =
      (ρ R θ / atmPressureRef g ρ ρθ Hr F H a b R) *
        (-g * R + (explicitAzimuthalVel Ω g ρ ρθ Hr F R θ + Ω * R * Real.sin θ) ^ 2) := by
  unfold freeSurfaceMultiplier; rfl

@[simp]
lemma freeSurfaceLinDeriv_apply (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hm : ContinuousOn (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R) accLatSet)
    (φ : C(ACCLat, ℝ)) (θ : ACCLat) :
    freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm φ θ =
      freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ.1 * φ θ := by
  unfold freeSurfaceLinDeriv; rfl

end Papers.arxiv_2010_09396
