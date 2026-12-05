module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi G. Patel, Indu Manickam, Nathaniel A.
   Trask, Mitchell A. Wood, Myoungkyu Lee, Ignacio Tomas, Eric C. Cyr, "Thermodynamically
   consistent physics-informed neural networks for hyperbolic systems", arXiv:2012.05343,
   https://arxiv.org/abs/2012.05343. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05343.ControlVolumePINN
public import TauCeti.Analysis.BoundedVariation.TotalVariation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.BigOperators.Fin

/-!
# Control Volume PINN Regularizations and Forward Loss (Section 3, Parts 3–6)

Formalization of Section 3 regularizations and the combined forward loss (Eqns. (9)–(15)) of
Patel–Manickam–Trask–Wood–Lee–Tomas–Cyr (*Thermodynamically consistent physics-informed neural
networks for hyperbolic systems*, arXiv:2012.05343) under standard Lean axioms, extending
`Papers.«arxiv-2012.05343».ControlVolumePINN`:

1. **Reisner–Serencsa–Shkoller artificial viscosity**: `artificialViscSpatialFlux`,
   `extendedArtificialViscFlux`, `spaceTimeFluxDiv1D`, `artificialViscPDEResidual`, inviscid
   reduction, $O(\Delta x^2)$ bound, and PDE equivalence.
2. **Entropy inequality penalization**: `entropyPenaltyLoss`, `cartesianCellEntropyIntegral`,
   and global entropy telescoping.
3. **Total Variation & TVD penalization**: `distributionalTV` via `TauCeti.totalVariationOn`
   (`< 1` vs `≤ 1` equivalence and $C^1$ interval formula), `discreteTV1D`, `discreteVecTV1D`,
   and `tvdPenaltyLoss`.
4. **Forward physics-informed cvPINN loss**: `forwardCvPINNLoss`, `cartesianForwardCvPINNLoss`,
   joint zero-loss characterization, `IsMinOn`, and non-vacuous `NeuralNetwork.ANN` witness.

## Source correspondence

From `main.tex` (Section 3, lines 240–319):
- `\label{eq:avisc}` & `\label{spacetimeClawVisc}` (unifying $\beta$ with
  $\varepsilon_{\mathrm{AV}}$): `artificialViscSpatialFlux`, `extendedArtificialViscFlux`,
  `artificialViscPDEResidual`, `spaceTimeFluxDiv1D_extendedArtificialViscFlux_eq_zero_iff`.
- `\label{eq:eres}`: `entropyPenaltyLoss`, `entropyPenaltyLoss_eq_zero_iff`,
  `cartesianCellEntropyIntegral`.
- `\label{TVDbound}` (Eqns. (12)–(14)): `distributionalTV`,
  `totalVariationOn_eq_iSup_norm_lt_one`, `IsContinuousTVD`, `discreteTV1D`, `discreteVecTV1D`,
  `tvdPenaltyLoss`, `tvdPenaltyLoss_eq_zero_iff`.
- `\label{eq:pderesTVD}`: `forwardCvPINNLoss`, `cartesianForwardCvPINNLoss`,
  `cartesianForwardCvPINNLoss_eq_zero_iff`, `isMinOn_cartesianForwardCvPINNLoss_of_admissible`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2012_05343

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal BigOperators Distributions Topology

/-! ### 1. Reisner–Serencsa–Shkoller Artificial Viscosity -/

section ArtificialViscosity

variable {P : ℕ}

/-- 1D artificial-viscosity spatial flux `F(u) - ε_AV * Δx² * |∂_x v| * ∂_x u`. -/
def artificialViscSpatialFlux (ε_AV Δx : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) : Fin P → ℝ :=
  fun p ↦ F (u t x) p - ε_AV * Δx ^ 2 * (|deriv (v t) x| * deriv (fun y ↦ u t y p) x)

lemma artificialViscSpatialFlux_def (ε_AV Δx : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) :
    artificialViscSpatialFlux ε_AV Δx F v u t x =
      fun p ↦ F (u t x) p - ε_AV * Δx ^ 2 * (|deriv (v t) x| * deriv (fun y ↦ u t y p) x) := rfl

/-- Extended 1D artificial-viscosity space-time flux
`F̂_AV = ⟨uᵀ, F - ε_AV * Δx² * (|∂_x v| ∂_x u)⟩`. -/
def extendedArtificialViscFlux (ε_AV Δx : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) : Fin 2 → Fin P → ℝ :=
  Fin.cons (u t x) (fun _ : Fin 1 ↦ artificialViscSpatialFlux ε_AV Δx F v u t x)

lemma extendedArtificialViscFlux_def (ε_AV Δx : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) :
    extendedArtificialViscFlux ε_AV Δx F v u t x =
      Fin.cons (u t x) (fun _ : Fin 1 ↦ artificialViscSpatialFlux ε_AV Δx F v u t x) := rfl

/-- Space-time divergence `∂_t (F̂₀) + ∂_x (F̂₁)` of a 1D space-time flux `F̂`. -/
def spaceTimeFluxDiv1D (Fhat : ℝ → ℝ → Fin 2 → Fin P → ℝ) (t x : ℝ) (p : Fin P) : ℝ :=
  deriv (fun τ ↦ Fhat τ x 0 p) t + deriv (fun y ↦ Fhat t y 1 p) x

lemma spaceTimeFluxDiv1D_def (Fhat : ℝ → ℝ → Fin 2 → Fin P → ℝ) (t x : ℝ) (p : Fin P) :
    spaceTimeFluxDiv1D Fhat t x p =
      deriv (fun τ ↦ Fhat τ x 0 p) t + deriv (fun y ↦ Fhat t y 1 p) x := rfl

/-- 1D artificial-viscosity PDE residual
`∂_t u + ∂_x F(u) - ε_AV * Δx² * ∂_x (|∂_x v| ∂_x u)`. -/
def artificialViscPDEResidual (ε_AV Δx : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) (p : Fin P) : ℝ :=
  deriv (fun τ ↦ u τ x p) t + deriv (fun y ↦ F (u t y) p) x -
    ε_AV * Δx ^ 2 * deriv (fun y ↦ |deriv (v t) y| * deriv (fun z ↦ u t z p) y) x

lemma artificialViscPDEResidual_def (ε_AV Δx : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) (p : Fin P) :
    artificialViscPDEResidual ε_AV Δx F v u t x p =
      deriv (fun τ ↦ u τ x p) t + deriv (fun y ↦ F (u t y) p) x -
        ε_AV * Δx ^ 2 * deriv (fun y ↦ |deriv (v t) y| * deriv (fun z ↦ u t z p) y) x := rfl

@[simp] theorem artificialViscSpatialFlux_zero_eps (Δx : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) :
    artificialViscSpatialFlux 0 Δx F v u t x = F (u t x) := by
  ext p; simp [artificialViscSpatialFlux]

@[simp] theorem artificialViscSpatialFlux_zero_dx (ε_AV : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) :
    artificialViscSpatialFlux ε_AV 0 F v u t x = F (u t x) := by
  ext p; simp [artificialViscSpatialFlux]

@[simp] theorem extendedArtificialViscFlux_zero_eps (Δx : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) :
    extendedArtificialViscFlux 0 Δx F v u t x =
      extendedSpaceTimeFlux (fun w _ ↦ F w) (u t x) := by
  ext μ p
  refine Fin.cases ?_ ?_ μ <;>
    simp [extendedArtificialViscFlux, extendedSpaceTimeFlux_def]

@[simp] theorem extendedArtificialViscFlux_zero_dx (ε_AV : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) :
    extendedArtificialViscFlux ε_AV 0 F v u t x =
      extendedSpaceTimeFlux (fun w _ ↦ F w) (u t x) := by
  ext μ p
  refine Fin.cases ?_ ?_ μ <;>
    simp [extendedArtificialViscFlux, extendedSpaceTimeFlux_def]

/-- Quadratic $O(\Delta x^2)$ vanishing-viscosity bound for `artificialViscSpatialFlux`. -/
theorem abs_artificialViscSpatialFlux_sub_le (ε_AV Δx : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) (p : Fin P) {Mv Mu : ℝ}
    (hv : |deriv (v t) x| ≤ Mv) (hu : |deriv (fun y ↦ u t y p) x| ≤ Mu) :
    |artificialViscSpatialFlux ε_AV Δx F v u t x p - F (u t x) p| ≤ |ε_AV| * Mv * Mu * Δx ^ 2 := by
  rw [artificialViscSpatialFlux, sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_mul,
    abs_abs, abs_pow, sq_abs]
  have h1 := mul_le_mul hv hu (abs_nonneg _) ((abs_nonneg _).trans hv)
  calc |ε_AV| * Δx ^ 2 * (|deriv (v t) x| * |deriv (fun y ↦ u t y p) x|)
      ≤ |ε_AV| * Δx ^ 2 * (Mv * Mu) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |ε_AV| * Mv * Mu * Δx ^ 2 := by ring

/-- Vanishing-viscosity convergence of `artificialViscSpatialFlux` as `Δx → 0`. -/
theorem tendsto_artificialViscSpatialFlux_nhds_zero (ε_AV : ℝ) (F : (Fin P → ℝ) → Fin P → ℝ)
    (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) (p : Fin P) :
    Tendsto (fun Δx ↦ artificialViscSpatialFlux ε_AV Δx F v u t x p) (𝓝 0) (𝓝 (F (u t x) p)) := by
  have hc : Continuous (fun Δx : ℝ ↦
      F (u t x) p - ε_AV * Δx ^ 2 * (|deriv (v t) x| * deriv (fun y ↦ u t y p) x)) := by fun_prop
  simpa [artificialViscSpatialFlux] using (hc.continuousAt (x := 0)).tendsto

/-- Identity between `spaceTimeFluxDiv1D (extendedArtificialViscFlux ...)` and
`artificialViscPDEResidual` under spatial differentiability. -/
theorem spaceTimeFluxDiv1D_extendedArtificialViscFlux_eq (ε_AV Δx : ℝ)
    (F : (Fin P → ℝ) → Fin P → ℝ) (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ)
    (t x : ℝ) (p : Fin P) (hF : DifferentiableAt ℝ (fun y ↦ F (u t y) p) x)
    (hvisc : DifferentiableAt ℝ (fun y ↦ |deriv (v t) y| * deriv (fun z ↦ u t z p) y) x) :
    spaceTimeFluxDiv1D (extendedArtificialViscFlux ε_AV Δx F v u) t x p =
      artificialViscPDEResidual ε_AV Δx F v u t x p := by
  have h0 : (fun τ ↦ extendedArtificialViscFlux ε_AV Δx F v u τ x 0 p) = fun τ ↦ u τ x p := rfl
  have h1 : (fun y ↦ extendedArtificialViscFlux ε_AV Δx F v u t y 1 p) =
      fun y ↦ F (u t y) p - ε_AV * Δx ^ 2 * (|deriv (v t) y| * deriv (fun z ↦ u t z p) y) := rfl
  have hd : HasDerivAt
      (fun y ↦ F (u t y) p - ε_AV * Δx ^ 2 * (|deriv (v t) y| * deriv (fun z ↦ u t z p) y))
      (deriv (fun y ↦ F (u t y) p) x -
        ε_AV * Δx ^ 2 * deriv (fun y ↦ |deriv (v t) y| * deriv (fun z ↦ u t z p) y) x) x :=
    hF.hasDerivAt.sub (hvisc.hasDerivAt.const_mul (ε_AV * Δx ^ 2))
  rw [spaceTimeFluxDiv1D, h0, h1, hd.deriv, artificialViscPDEResidual]; ring

/-- Equivalence between `spaceTimeFluxDiv1D (extendedArtificialViscFlux ...) = 0` and vanishing
of the 1D artificial-viscosity PDE residual. -/
theorem spaceTimeFluxDiv1D_extendedArtificialViscFlux_eq_zero_iff (ε_AV Δx : ℝ)
    (F : (Fin P → ℝ) → Fin P → ℝ) (v : ℝ → ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ)
    (t x : ℝ) (p : Fin P) (hF : DifferentiableAt ℝ (fun y ↦ F (u t y) p) x)
    (hvisc : DifferentiableAt ℝ (fun y ↦ |deriv (v t) y| * deriv (fun z ↦ u t z p) y) x) :
    spaceTimeFluxDiv1D (extendedArtificialViscFlux ε_AV Δx F v u) t x p = 0 ↔
      artificialViscPDEResidual ε_AV Δx F v u t x p = 0 := by
  rw [spaceTimeFluxDiv1D_extendedArtificialViscFlux_eq ε_AV Δx F v u t x p hF hvisc]

end ArtificialViscosity

/-! ### 2. Entropy Inequality Penalization -/

section EntropyPenalty

/-- Entropy inequality penalty loss `L_ent = ∑_c (max 0 (∫_{∂c} q̂ · dA))²`. -/
def entropyPenaltyLoss {ι_c : Type*} [Fintype ι_c] (cellEntInt : ι_c → ℝ) : ℝ :=
  ∑ c : ι_c, (max 0 (cellEntInt c)) ^ 2

lemma entropyPenaltyLoss_def {ι_c : Type*} [Fintype ι_c] (cellEntInt : ι_c → ℝ) :
    entropyPenaltyLoss cellEntInt = ∑ c : ι_c, (max 0 (cellEntInt c)) ^ 2 := rfl

theorem entropyPenaltyLoss_nonneg {ι_c : Type*} [Fintype ι_c] (cellEntInt : ι_c → ℝ) :
    0 ≤ entropyPenaltyLoss cellEntInt := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `entropyPenaltyLoss` vanishes if and only if every cell satisfies `cellEntInt c ≤ 0`. -/
theorem entropyPenaltyLoss_eq_zero_iff {ι_c : Type*} [Fintype ι_c] (cellEntInt : ι_c → ℝ) :
    entropyPenaltyLoss cellEntInt = 0 ↔ ∀ c, cellEntInt c ≤ 0 := by
  rw [entropyPenaltyLoss, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff]
  exact ⟨fun h c ↦ (le_max_right 0 (cellEntInt c)).trans_eq (h c), fun h c ↦ max_eq_left (h c)⟩

theorem isMinOn_entropyPenaltyLoss_of_nonpos {V : Type*} {ι_c : Type*} [Fintype ι_c]
    (cellEnt : V → ι_c → ℝ) {u : V} (hu : ∀ c, cellEnt u c ≤ 0) :
    IsMinOn (fun v ↦ entropyPenaltyLoss (cellEnt v)) Set.univ u := by
  intro v _; change entropyPenaltyLoss (cellEnt u) ≤ entropyPenaltyLoss (cellEnt v)
  rw [(entropyPenaltyLoss_eq_zero_iff (cellEnt u)).mpr hu]; exact entropyPenaltyLoss_nonneg _

/-- Exact 1D Cartesian space-time cell boundary entropy integral `∫_{∂c_{i,n}} q̂ · dA`. -/
def cartesianCellEntropyIntegral (m : CartesianSpaceTimeMesh) {P : ℕ}
    (η q : (Fin P → ℝ) → ℝ) (u₀ : ℝ → Fin P → ℝ) (eastUpwind westUpwind : Bool)
    (qEast qWest : ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (i : Fin m.Nx) (n : Fin m.Nt) : ℝ :=
  cartesianCellQuad m (fun f a b ↦ ∫ x in a..b, f x) (fun t x ↦ η (u t x)) (fun x ↦ η (u₀ x))
    eastUpwind westUpwind (fun t x ↦ q (u t x)) qEast qWest i n

lemma cartesianCellEntropyIntegral_def (m : CartesianSpaceTimeMesh) {P : ℕ}
    (η q : (Fin P → ℝ) → ℝ) (u₀ : ℝ → Fin P → ℝ) (eastUpwind westUpwind : Bool)
    (qEast qWest : ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ) (i : Fin m.Nx) (n : Fin m.Nt) :
    cartesianCellEntropyIntegral m η q u₀ eastUpwind westUpwind qEast qWest u i n =
      cartesianCellQuad m (fun f a b ↦ ∫ x in a..b, f x) (fun t x ↦ η (u t x)) (fun x ↦ η (u₀ x))
        eastUpwind westUpwind (fun t x ↦ q (u t x)) qEast qWest i n := rfl

/-- Global telescoping of `cartesianCellEntropyIntegral` across all cells of a 1D mesh. -/
theorem sum_cartesianCellEntropyIntegral_eq_globalBalance (m : CartesianSpaceTimeMesh) {P : ℕ}
    (η q : (Fin P → ℝ) → ℝ) (u₀ : ℝ → Fin P → ℝ) (eastUpwind westUpwind : Bool)
    (qEast qWest : ℝ → ℝ) (u : ℝ → ℝ → Fin P → ℝ)
    (hηT : IntervalIntegrable (fun x ↦ η (u m.T x)) volume m.xa m.xb)
    (hη₀ : IntervalIntegrable (fun x ↦ η (u₀ x)) volume m.xa m.xb)
    (hE : IntervalIntegrable (if eastUpwind then qEast else fun t ↦ q (u t m.xb)) volume 0 m.T)
    (hW : IntervalIntegrable (if westUpwind then qWest else fun t ↦ q (u t m.xa)) volume 0 m.T) :
    ∑ c : Fin m.Nx × Fin m.Nt,
        cartesianCellEntropyIntegral m η q u₀ eastUpwind westUpwind qEast qWest u c.1 c.2 =
      (∫ x in m.xa..m.xb, η (u m.T x)) - (∫ x in m.xa..m.xb, η (u₀ x)) +
        (if eastUpwind then ∫ t in (0 : ℝ)..m.T, qEast t else ∫ t in (0 : ℝ)..m.T, q (u t m.xb)) +
        (if westUpwind then ∫ t in (0 : ℝ)..m.T, qWest t
         else -(∫ t in (0 : ℝ)..m.T, q (u t m.xa))) :=
  sum_cartesianCellQuad_integral_eq_globalBalance m (fun t x ↦ η (u t x)) (fun x ↦ η (u₀ x))
    eastUpwind westUpwind (fun t x ↦ q (u t x)) qEast qWest hηT hη₀ hE hW

end EntropyPenalty

/-! ### 3. Distributional and Discrete 1D Total Variation and TVD Penalization -/

section TotalVariation

/-- Distributional total variation `TV(u)` on `Ω ⊆ E` via `TauCeti.totalVariationOn`. -/
def distributionalTV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] (Ω : Opens E) (u : E → ℝ) : ℝ≥0∞ :=
  TauCeti.totalVariationOn volume Ω u

lemma distributionalTV_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] (Ω : Opens E) (u : E → ℝ) :
    distributionalTV Ω u = TauCeti.totalVariationOn volume Ω u := rfl

/-- Equivalence between strict `‖φ x‖ < 1` and `‖φ x‖ ≤ 1` in `TauCeti.totalVariationOn`. -/
theorem totalVariationOn_eq_iSup_norm_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    TauCeti.totalVariationOn μ Ω u =
      ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ < 1),
        ENNReal.ofReal (∫ x, TestFunction.divergenceCLM φ x * u x ∂μ) := by
  refine le_antisymm ?_
    (iSup₂_le fun φ hφ ↦ TauCeti.ofReal_integral_le_totalVariationOn φ (fun x ↦ (hφ x).le))
  refine TauCeti.totalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  set R := ⨆ (ψ : 𝓓(Ω, E)) (_ : ∀ x, ‖ψ x‖ < 1),
    ENNReal.ofReal (∫ x, TestFunction.divergenceCLM ψ x * u x ∂μ)
  have hseq : ∀ k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) / ((k : ℝ) + 2) *
      ∫ x, TestFunction.divergenceCLM φ x * u x ∂μ) ≤ R := fun k ↦ by
    set c : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2)
    have hc0 : 0 < c := by positivity
    have hc1 : c < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hnorm : ∀ x, ‖(c • φ) x‖ < 1 := fun x ↦ by
      change ‖c • φ x‖ < 1; rw [norm_smul, Real.norm_of_nonneg hc0.le]
      exact (mul_le_of_le_one_right hc0.le (hφ x)).trans_lt hc1
    have hpair : ∫ x, TestFunction.divergenceCLM (c • φ) x * u x ∂μ =
        c * ∫ x, TestFunction.divergenceCLM φ x * u x ∂μ := by
      rw [map_smul]; simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        MeasureTheory.integral_const_mul]
    rw [← hpair]
    exact le_iSup₂_of_le (f := fun (ψ : 𝓓(Ω, E)) (_ : ∀ x, ‖ψ x‖ < 1) ↦
      ENNReal.ofReal (∫ x, TestFunction.divergenceCLM ψ x * u x ∂μ)) (c • φ) hnorm le_rfl
  have hlim : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (((k : ℝ) + 1) / ((k : ℝ) + 2) *
        ∫ x, TestFunction.divergenceCLM φ x * u x ∂μ)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, TestFunction.divergenceCLM φ x * u x ∂μ))) := by
    refine ENNReal.tendsto_ofReal ?_
    have hc_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
      rw [sub_zero] at h1
      refine h1.congr fun k ↦ ?_
      have hp : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hp]; ring
    simpa using hc_lim.mul_const (∫ x, TestFunction.divergenceCLM φ x * u x ∂μ)
  exact le_of_tendsto hlim (.of_forall hseq)

/-- Continuous-time total variation diminishing (TVD) property on `Ω`. -/
def IsContinuousTVD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] (Ω : Opens E) (u : ℝ → E → ℝ) : Prop :=
  ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ → distributionalTV Ω (u t₂) ≤ distributionalTV Ω (u t₁)

@[simp, grind =] theorem isContinuousTVD_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] (Ω : Opens E)
    (u : ℝ → E → ℝ) :
    IsContinuousTVD Ω u ↔
      ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ≤ t₂ → distributionalTV Ω (u t₂) ≤ distributionalTV Ω (u t₁) := Iff.rfl

/-- Discrete-time step continuous TVD property: `TV(u(t_{n+1})) ≤ TV(u(t_n))`. -/
def IsStepContinuousTVD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] {Nt : ℕ} (Ω : Opens E)
    (t : Fin (Nt + 1) → ℝ) (u : ℝ → E → ℝ) : Prop :=
  ∀ n : Fin Nt, distributionalTV Ω (u (t n.succ)) ≤ distributionalTV Ω (u (t n.castSucc))

@[simp, grind =] theorem isStepContinuousTVD_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] {Nt : ℕ} (Ω : Opens E)
    (t : Fin (Nt + 1) → ℝ) (u : ℝ → E → ℝ) :
    IsStepContinuousTVD Ω t u ↔
      ∀ n : Fin Nt, distributionalTV Ω (u (t n.succ)) ≤ distributionalTV Ω (u (t n.castSucc)) :=
  Iff.rfl

private lemma norm_fderiv_real_eq_abs_deriv (f : ℝ → ℝ) (x : ℝ) :
    ‖fderiv ℝ f x‖ = |deriv f x| := by
  by_cases hf : DifferentiableAt ℝ f x
  · rw [hf.hasDerivAt.hasFDerivAt.fderiv]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun y ↦ by
      simp [Real.norm_eq_abs, mul_comm]) ?_
    calc |deriv f x| = ‖((1 : ℝ →L[ℝ] ℝ).smulRight (deriv f x)) 1‖ := by simp
      _ ≤ ‖(1 : ℝ →L[ℝ] ℝ).smulRight (deriv f x)‖ * ‖(1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ 1
      _ = ‖(1 : ℝ →L[ℝ] ℝ).smulRight (deriv f x)‖ := by simp
  · rw [fderiv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf,
      norm_zero, abs_zero]

/-- For `C¹` `f : ℝ → ℝ` on `(a, b)` (`a ≤ b`), `distributionalTV` equals
`ENNReal.ofReal (∫ x in a..b, |deriv f x|)`. -/
theorem distributionalTV_Ioo_eq_ofReal_integral_abs_deriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 1 f) :
    distributionalTV ⟨Ioo a b, isOpen_Ioo⟩ f = ENNReal.ofReal (∫ x in a..b, |deriv f x|) := by
  have hloc : LocallyLipschitzOn (Ioo a b) f := hf.locallyLipschitz.locallyLipschitzOn
  rw [distributionalTV, hloc.totalVariationOn_eq_setLIntegral_enorm_fderiv]
  have heq : ∀ x, ‖fderiv ℝ f x‖ₑ = ENNReal.ofReal |deriv f x| := fun x ↦ by
    rw [← ofReal_norm, norm_fderiv_real_eq_abs_deriv]
  simp_rw [heq]
  have hint : IntegrableOn (fun x ↦ |deriv f x|) (Ioo a b) volume :=
    (hf.continuous_deriv le_rfl).abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  change ∫⁻ x in Ioo a b, ENNReal.ofReal |deriv f x| = ENNReal.ofReal (∫ x in a..b, |deriv f x|)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _),
    intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

/-- 1D discrete cell-center total variation `TV_h(u_n) = ∑ i, |u_{i+1,n} - u_{i,n}|`. -/
def discreteTV1D {Nx : ℕ} (u_n : Fin (Nx + 1) → ℝ) : ℝ :=
  ∑ i : Fin Nx, |u_n i.succ - u_n i.castSucc|

lemma discreteTV1D_def {Nx : ℕ} (u_n : Fin (Nx + 1) → ℝ) :
    discreteTV1D u_n = ∑ i : Fin Nx, |u_n i.succ - u_n i.castSucc| := rfl

theorem discreteTV1D_nonneg {Nx : ℕ} (u_n : Fin (Nx + 1) → ℝ) : 0 ≤ discreteTV1D u_n :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp] theorem discreteTV1D_const {Nx : ℕ} (c : ℝ) :
    discreteTV1D (fun _ : Fin (Nx + 1) ↦ c) = 0 := by simp [discreteTV1D]

theorem discreteTV1D_eq_zero_iff {Nx : ℕ} (u_n : Fin (Nx + 1) → ℝ) :
    discreteTV1D u_n = 0 ↔ ∀ i j : Fin (Nx + 1), u_n i = u_n j := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [discreteTV1D]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h i.succ i.castSucc, sub_self, abs_zero]⟩
  rw [discreteTV1D, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at h
  have h0 : ∀ k : ℕ, (hk : k ≤ Nx) → u_n ⟨k, by omega⟩ = u_n 0 := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (sub_eq_zero.mp (abs_eq_zero.mp (h ⟨k, hk⟩ (Finset.mem_univ _)))).trans
        (ih (Nat.lt_of_succ_le hk).le)
  intro i j
  rw [show i = ⟨i.val, i.isLt⟩ from rfl, show j = ⟨j.val, j.isLt⟩ from rfl,
    h0 i.val (Nat.lt_succ_iff.mp i.isLt), h0 j.val (Nat.lt_succ_iff.mp j.isLt)]

theorem discreteTV1D_add_le {Nx : ℕ} (u_n v_n : Fin (Nx + 1) → ℝ) :
    discreteTV1D (u_n + v_n) ≤ discreteTV1D u_n + discreteTV1D v_n := by
  rw [discreteTV1D, discreteTV1D, discreteTV1D, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [Pi.add_apply]
  rw [show u_n i.succ + v_n i.succ - (u_n i.castSucc + v_n i.castSucc) =
      (u_n i.succ - u_n i.castSucc) + (v_n i.succ - v_n i.castSucc) by ring]
  exact abs_add_le _ _

theorem discreteTV1D_smul {Nx : ℕ} (c : ℝ) (u_n : Fin (Nx + 1) → ℝ) :
    discreteTV1D (c • u_n) = |c| * discreteTV1D u_n := by
  rw [discreteTV1D, discreteTV1D, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]

/-- Telescoping of `discreteTV1D` for monotone discrete profiles. -/
theorem discreteTV1D_monotone {Nx : ℕ} {u_n : Fin (Nx + 1) → ℝ} (hu : Monotone u_n) :
    discreteTV1D u_n = u_n (Fin.last Nx) - u_n 0 := by
  rw [discreteTV1D]
  have habs : ∀ i : Fin Nx, |u_n i.succ - u_n i.castSucc| = u_n i.succ - u_n i.castSucc :=
    fun i ↦ abs_of_nonneg (sub_nonneg.mpr (hu (Fin.castSucc_le_succ i)))
  simp_rw [habs]
  have hneg : ∑ i : Fin Nx, (u_n i.succ - u_n i.castSucc) =
      -(∑ i : Fin Nx, (u_n i.castSucc - u_n i.succ)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hneg, Fin.sum_univ_castSucc_sub_succ]; ring

/-- Telescoping of `discreteTV1D` for antitone discrete profiles. -/
theorem discreteTV1D_antitone {Nx : ℕ} {u_n : Fin (Nx + 1) → ℝ} (hu : Antitone u_n) :
    discreteTV1D u_n = u_n 0 - u_n (Fin.last Nx) := by
  rw [discreteTV1D]
  have habs : ∀ i : Fin Nx, |u_n i.succ - u_n i.castSucc| = u_n i.castSucc - u_n i.succ :=
    fun i ↦ by rw [abs_of_nonpos (sub_nonpos.mpr (hu (Fin.castSucc_le_succ i))), neg_sub]
  simp_rw [habs]; exact Fin.sum_univ_castSucc_sub_succ u_n

theorem discreteTV1D_of_monotone_or_antitone {Nx : ℕ} {u_n : Fin (Nx + 1) → ℝ}
    (hu : Monotone u_n ∨ Antitone u_n) : discreteTV1D u_n = |u_n (Fin.last Nx) - u_n 0| := by
  rcases hu with h | h
  · rw [discreteTV1D_monotone h, abs_of_nonneg (sub_nonneg.mpr (h (Fin.zero_le _)))]
  · rw [discreteTV1D_antitone h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h (Fin.zero_le _)))]

/-- Domination of 1D discrete variation by `∫ t in a..b, |deriv f t|` for `C¹` functions. -/
theorem discreteTV1D_comp_le_integral_abs_deriv {Nx : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    {x : Fin (Nx + 1) → ℝ} (hx : Monotone x) (hxa : a ≤ x 0) (hxb : x (Fin.last Nx) ≤ b)
    (hf : ContDiff ℝ 1 f) : discreteTV1D (fun i ↦ f (x i)) ≤ ∫ t in a..b, |deriv f t| := by
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t ↦ |deriv f t|) volume u v := fun u v ↦
    (hf.continuous_deriv le_rfl).abs.intervalIntegrable u v
  let y : ℕ → ℝ := fun k ↦ if hk : k ≤ Nx then x ⟨k, Nat.lt_succ_of_le hk⟩ else x (Fin.last Nx)
  have hstep : ∀ i : Fin Nx,
      |f (x i.succ) - f (x i.castSucc)| ≤ ∫ t in (x i.castSucc)..(x i.succ), |deriv f t| := by
    intro i
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x i.castSucc) (b := x i.succ)
      (fun t _ ↦ ((hf.differentiable one_ne_zero) t).hasDerivAt)
      ((hf.continuous_deriv le_rfl).intervalIntegrable (x i.castSucc) (x i.succ))
    rw [← hftc]; exact intervalIntegral.abs_integral_le_integral_abs (hx (Fin.castSucc_le_succ i))
  calc discreteTV1D (fun i ↦ f (x i))
      ≤ ∑ i : Fin Nx, ∫ t in (x i.castSucc)..(x i.succ), |deriv f t| :=
        Finset.sum_le_sum fun i _ ↦ hstep i
    _ = ∑ i : Fin Nx, ∫ t in (y i.val)..(y (i.val + 1)), |deriv f t| :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hy1 : y i.val = x i.castSucc := by simp [y, i.isLt.le]; rfl
          have hy2 : y (i.val + 1) = x i.succ := by simp [y, Nat.succ_le_of_lt i.isLt]; rfl
          rw [hy1, hy2]
    _ = ∑ k ∈ Finset.range Nx, ∫ t in (y k)..(y (k + 1)), |deriv f t| :=
        Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in (y k)..(y (k + 1)), |deriv f t|) Nx
    _ = ∫ t in (x 0)..(x (Fin.last Nx)), |deriv f t| := by
        rw [intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦ hint _ _]; simp [y, Fin.last]
    _ ≤ ∫ t in a..b, |deriv f t| :=
        intervalIntegral.integral_mono_interval hxa (hx (Fin.zero_le _))
          hxb (.of_forall fun _ ↦ abs_nonneg _) (hint a b)

/-- Vector-valued 1D discrete total variation `∑ p, TV_h(u^p)`. -/
def discreteVecTV1D {Nx P : ℕ} (u_n : Fin (Nx + 1) → Fin P → ℝ) : ℝ :=
  ∑ p : Fin P, discreteTV1D (fun i ↦ u_n i p)

lemma discreteVecTV1D_def {Nx P : ℕ} (u_n : Fin (Nx + 1) → Fin P → ℝ) :
    discreteVecTV1D u_n = ∑ p : Fin P, discreteTV1D (fun i ↦ u_n i p) := rfl

theorem discreteVecTV1D_nonneg {Nx P : ℕ} (u_n : Fin (Nx + 1) → Fin P → ℝ) :
    0 ≤ discreteVecTV1D u_n := Finset.sum_nonneg fun _ _ ↦ discreteTV1D_nonneg _

theorem discreteVecTV1D_eq_zero_iff {Nx P : ℕ} (u_n : Fin (Nx + 1) → Fin P → ℝ) :
    discreteVecTV1D u_n = 0 ↔ ∀ (i j : Fin (Nx + 1)) (p : Fin P), u_n i p = u_n j p := by
  rw [discreteVecTV1D, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ discreteTV1D_nonneg _]
  simp only [Finset.mem_univ, forall_const, discreteTV1D_eq_zero_iff]
  exact ⟨fun h i j p ↦ h p i j, fun h p i j ↦ h i j p⟩

/-- 1D TVD penalty loss `L_TVD = ∑_{n, p} max(0, TV_h(u^p_{n+1}) - TV_h(u^p_n))²`. -/
def tvdPenaltyLoss {Nt Nx P : ℕ} (u : Fin (Nt + 1) → Fin (Nx + 1) → Fin P → ℝ) : ℝ :=
  ∑ n : Fin Nt, ∑ p : Fin P,
    (max 0 (discreteTV1D (fun i ↦ u n.succ i p) - discreteTV1D (fun i ↦ u n.castSucc i p))) ^ 2

lemma tvdPenaltyLoss_def {Nt Nx P : ℕ} (u : Fin (Nt + 1) → Fin (Nx + 1) → Fin P → ℝ) :
    tvdPenaltyLoss u = ∑ n : Fin Nt, ∑ p : Fin P,
      (max 0 (discreteTV1D (fun i ↦ u n.succ i p) -
        discreteTV1D (fun i ↦ u n.castSucc i p))) ^ 2 := rfl

theorem tvdPenaltyLoss_nonneg {Nt Nx P : ℕ} (u : Fin (Nt + 1) → Fin (Nx + 1) → Fin P → ℝ) :
    0 ≤ tvdPenaltyLoss u := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `tvdPenaltyLoss u = 0` iff every component `p` is discrete TVD across all time levels. -/
theorem tvdPenaltyLoss_eq_zero_iff {Nt Nx P : ℕ}
    (u : Fin (Nt + 1) → Fin (Nx + 1) → Fin P → ℝ) :
    tvdPenaltyLoss u = 0 ↔ ∀ (n : Fin Nt) (p : Fin P),
      discreteTV1D (fun i ↦ u n.succ i p) ≤ discreteTV1D (fun i ↦ u n.castSucc i p) := by
  rw [tvdPenaltyLoss,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const]
  have hinner : ∀ n : Fin Nt, (∑ p : Fin P, (max 0 (discreteTV1D (fun i ↦ u n.succ i p) -
        discreteTV1D (fun i ↦ u n.castSucc i p))) ^ 2 = 0) ↔ ∀ p : Fin P,
      discreteTV1D (fun i ↦ u n.succ i p) ≤ discreteTV1D (fun i ↦ u n.castSucc i p) := fun n ↦ by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
    simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff]
    exact ⟨fun h p ↦ by linarith [(le_max_right 0 _).trans_eq (h p)],
      fun h p ↦ max_eq_left (sub_nonpos.mpr (h p))⟩
  simp only [hinner]

@[simp] theorem tvdPenaltyLoss_const_time {Nt Nx P : ℕ} (u₀ : Fin (Nx + 1) → Fin P → ℝ) :
    tvdPenaltyLoss (Nt := Nt) (fun _ ↦ u₀) = 0 :=
  (tvdPenaltyLoss_eq_zero_iff _).mpr fun _ _ ↦ le_rfl

/-- Cell-center TVD penalty on a `CartesianSpaceTimeMesh` `m`. -/
def cartesianTvdPenaltyLoss (m : CartesianSpaceTimeMesh) {P : ℕ} (u : ℝ → ℝ → Fin P → ℝ) : ℝ :=
  tvdPenaltyLoss (Nt := m.Nt - 1) (Nx := m.Nx - 1) (fun n i p ↦
    u (m.tCenter ⟨n.val, by have := m.hNt; omega⟩) (m.xCenter ⟨i.val, by have := m.hNx; omega⟩) p)

lemma cartesianTvdPenaltyLoss_def (m : CartesianSpaceTimeMesh) {P : ℕ}
    (u : ℝ → ℝ → Fin P → ℝ) :
    cartesianTvdPenaltyLoss m u =
      tvdPenaltyLoss (Nt := m.Nt - 1) (Nx := m.Nx - 1) (fun n i p ↦
        u (m.tCenter ⟨n.val, by have := m.hNt; omega⟩)
          (m.xCenter ⟨i.val, by have := m.hNx; omega⟩) p) := rfl

theorem cartesianTvdPenaltyLoss_nonneg (m : CartesianSpaceTimeMesh) {P : ℕ}
    (u : ℝ → ℝ → Fin P → ℝ) : 0 ≤ cartesianTvdPenaltyLoss m u := tvdPenaltyLoss_nonneg _

theorem cartesianTvdPenaltyLoss_eq_zero_iff (m : CartesianSpaceTimeMesh) {P : ℕ}
    (u : ℝ → ℝ → Fin P → ℝ) :
    cartesianTvdPenaltyLoss m u = 0 ↔
      ∀ (n : Fin (m.Nt - 1)) (p : Fin P),
        discreteTV1D (fun i : Fin ((m.Nx - 1) + 1) ↦
          u (m.tCenter ⟨n.succ.val, by have := m.hNt; omega⟩)
            (m.xCenter ⟨i.val, by have := m.hNx; omega⟩) p) ≤
        discreteTV1D (fun i : Fin ((m.Nx - 1) + 1) ↦
          u (m.tCenter ⟨n.castSucc.val, by have := m.hNt; omega⟩)
            (m.xCenter ⟨i.val, by have := m.hNx; omega⟩) p) :=
  tvdPenaltyLoss_eq_zero_iff _

end TotalVariation

/-! ### 4. Forward Physics-Informed cvPINN Loss and Concrete `ANN` Witness -/

section ForwardCvPINN

/-- Forward physics-informed cvPINN loss `L_fwd = L_cvPINN + ε_ent * L_ent + ε_TVD * L_TVD`. -/
def forwardCvPINNLoss (ε_ent ε_TVD L_cv L_ent L_TVD : ℝ) : ℝ := L_cv + ε_ent * L_ent + ε_TVD * L_TVD

lemma forwardCvPINNLoss_def (ε_ent ε_TVD L_cv L_ent L_TVD : ℝ) :
    forwardCvPINNLoss ε_ent ε_TVD L_cv L_ent L_TVD = L_cv + ε_ent * L_ent + ε_TVD * L_TVD := rfl

theorem forwardCvPINNLoss_nonneg {ε_ent ε_TVD L_cv L_ent L_TVD : ℝ} (hεe : 0 ≤ ε_ent)
    (hεt : 0 ≤ ε_TVD) (hcv : 0 ≤ L_cv) (hent : 0 ≤ L_ent) (htvd : 0 ≤ L_TVD) :
    0 ≤ forwardCvPINNLoss ε_ent ε_TVD L_cv L_ent L_TVD :=
  add_nonneg (add_nonneg hcv (mul_nonneg hεe hent)) (mul_nonneg hεt htvd)

theorem forwardCvPINNLoss_eq_zero_iff {ε_ent ε_TVD L_cv L_ent L_TVD : ℝ} (hεe : 0 < ε_ent)
    (hεt : 0 < ε_TVD) (hcv : 0 ≤ L_cv) (hent : 0 ≤ L_ent) (htvd : 0 ≤ L_TVD) :
    forwardCvPINNLoss ε_ent ε_TVD L_cv L_ent L_TVD = 0 ↔ L_cv = 0 ∧ L_ent = 0 ∧ L_TVD = 0 := by
  rw [forwardCvPINNLoss,
    add_eq_zero_iff_of_nonneg (add_nonneg hcv (mul_nonneg hεe.le hent)) (mul_nonneg hεt.le htvd),
    add_eq_zero_iff_of_nonneg hcv (mul_nonneg hεe.le hent),
    mul_eq_zero, mul_eq_zero, or_iff_right hεe.ne', or_iff_right hεt.ne', and_assoc]

section CartesianForwardLoss

variable (m : CartesianSpaceTimeMesh) {P : ℕ} (F : (Fin P → ℝ) → Fin P → ℝ)
  (η q : (Fin P → ℝ) → ℝ) (u₀ : ℝ → Fin P → ℝ) (eastUpwind westUpwind : Bool)
  (gEast gWest : ℝ → Fin P → ℝ) (qEast qWest : ℝ → ℝ)

/-- Complete forward physics-informed cvPINN loss on a 1D `CartesianSpaceTimeMesh`. -/
def cartesianForwardCvPINNLoss (ε_ent ε_TVD : ℝ) (u : ℝ → ℝ → Fin P → ℝ) : ℝ :=
  forwardCvPINNLoss ε_ent ε_TVD
    (cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
      cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u c.1 c.2))
    (entropyPenaltyLoss (fun c : Fin m.Nx × Fin m.Nt ↦
      cartesianCellEntropyIntegral m η q u₀ eastUpwind westUpwind qEast qWest u c.1 c.2))
    (cartesianTvdPenaltyLoss m u)

lemma cartesianForwardCvPINNLoss_def (ε_ent ε_TVD : ℝ) (u : ℝ → ℝ → Fin P → ℝ) :
    cartesianForwardCvPINNLoss m F η q u₀ eastUpwind westUpwind gEast gWest qEast qWest
        ε_ent ε_TVD u =
      forwardCvPINNLoss ε_ent ε_TVD
        (cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
          cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u c.1 c.2))
        (entropyPenaltyLoss (fun c : Fin m.Nx × Fin m.Nt ↦
          cartesianCellEntropyIntegral m η q u₀ eastUpwind westUpwind qEast qWest u c.1 c.2))
        (cartesianTvdPenaltyLoss m u) := rfl

theorem cartesianForwardCvPINNLoss_nonneg {ε_ent ε_TVD : ℝ} (hεe : 0 ≤ ε_ent) (hεt : 0 ≤ ε_TVD)
    (u : ℝ → ℝ → Fin P → ℝ) :
    0 ≤ cartesianForwardCvPINNLoss m F η q u₀ eastUpwind westUpwind gEast gWest qEast qWest
      ε_ent ε_TVD u :=
  forwardCvPINNLoss_nonneg hεe hεt (cvPINNLoss_nonneg _) (entropyPenaltyLoss_nonneg _)
    (cartesianTvdPenaltyLoss_nonneg m u)

/-- **Joint zero-loss characterization**: for `0 < ε_ent` and `0 < ε_TVD`,
`cartesianForwardCvPINNLoss` vanishes iff every cell satisfies exact integral conservation,
every cell satisfies the integral entropy inequality, and every component is discrete TVD. -/
theorem cartesianForwardCvPINNLoss_eq_zero_iff {ε_ent ε_TVD : ℝ} (hεe : 0 < ε_ent)
    (hεt : 0 < ε_TVD) (u : ℝ → ℝ → Fin P → ℝ) :
    cartesianForwardCvPINNLoss m F η q u₀ eastUpwind westUpwind gEast gWest qEast qWest
        ε_ent ε_TVD u = 0 ↔
      (∀ (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P),
        cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u i n p = 0) ∧
      (∀ (i : Fin m.Nx) (n : Fin m.Nt),
        cartesianCellEntropyIntegral m η q u₀ eastUpwind westUpwind qEast qWest u i n ≤ 0) ∧
      (∀ (n : Fin (m.Nt - 1)) (p : Fin P),
        discreteTV1D (fun i : Fin ((m.Nx - 1) + 1) ↦
          u (m.tCenter ⟨n.succ.val, by have := m.hNt; omega⟩)
            (m.xCenter ⟨i.val, by have := m.hNx; omega⟩) p) ≤
        discreteTV1D (fun i : Fin ((m.Nx - 1) + 1) ↦
          u (m.tCenter ⟨n.castSucc.val, by have := m.hNt; omega⟩)
            (m.xCenter ⟨i.val, by have := m.hNx; omega⟩) p)) := by
  rw [cartesianForwardCvPINNLoss,
    forwardCvPINNLoss_eq_zero_iff hεe hεt (cvPINNLoss_nonneg _) (entropyPenaltyLoss_nonneg _)
      (cartesianTvdPenaltyLoss_nonneg m u),
    cvPINNLoss_eq_zero_iff, entropyPenaltyLoss_eq_zero_iff, cartesianTvdPenaltyLoss_eq_zero_iff]
  simp only [Prod.forall]

/-- Global optimality (`IsMinOn`) of any admissible conserving, entropy-dissipative, discrete
TVD solution for `cartesianForwardCvPINNLoss`. -/
theorem isMinOn_cartesianForwardCvPINNLoss_of_admissible {ε_ent ε_TVD : ℝ} (hεe : 0 ≤ ε_ent)
    (hεt : 0 ≤ ε_TVD) {u : ℝ → ℝ → Fin P → ℝ}
    (hcons : ∀ (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin P),
      cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u i n p = 0)
    (hent : ∀ (i : Fin m.Nx) (n : Fin m.Nt),
      cartesianCellEntropyIntegral m η q u₀ eastUpwind westUpwind qEast qWest u i n ≤ 0)
    (htvd : ∀ (n : Fin (m.Nt - 1)) (p : Fin P),
      discreteTV1D (fun i : Fin ((m.Nx - 1) + 1) ↦
        u (m.tCenter ⟨n.succ.val, by have := m.hNt; omega⟩)
          (m.xCenter ⟨i.val, by have := m.hNx; omega⟩) p) ≤
      discreteTV1D (fun i : Fin ((m.Nx - 1) + 1) ↦
        u (m.tCenter ⟨n.castSucc.val, by have := m.hNt; omega⟩)
          (m.xCenter ⟨i.val, by have := m.hNx; omega⟩) p)) :
    IsMinOn (cartesianForwardCvPINNLoss m F η q u₀ eastUpwind westUpwind gEast gWest qEast qWest
      ε_ent ε_TVD) Set.univ u := by
  intro v _
  have hc : cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
      cartesianCellResidual m F u₀ eastUpwind westUpwind gEast gWest u c.1 c.2) = 0 :=
    (cvPINNLoss_eq_zero_iff _).mpr fun c p ↦ hcons c.1 c.2 p
  have he : entropyPenaltyLoss (fun c : Fin m.Nx × Fin m.Nt ↦
      cartesianCellEntropyIntegral m η q u₀ eastUpwind westUpwind qEast qWest u c.1 c.2) = 0 :=
    (entropyPenaltyLoss_eq_zero_iff _).mpr fun c ↦ hent c.1 c.2
  have ht : cartesianTvdPenaltyLoss m u = 0 := (cartesianTvdPenaltyLoss_eq_zero_iff m u).mpr htvd
  change cartesianForwardCvPINNLoss m F η q u₀ eastUpwind westUpwind gEast gWest qEast qWest
      ε_ent ε_TVD u ≤
    cartesianForwardCvPINNLoss m F η q u₀ eastUpwind westUpwind gEast gWest qEast qWest
      ε_ent ε_TVD v
  rw [cartesianForwardCvPINNLoss, forwardCvPINNLoss, hc, he, ht, mul_zero, mul_zero,
    add_zero, add_zero]
  exact cartesianForwardCvPINNLoss_nonneg m F η q u₀ eastUpwind westUpwind gEast gWest qEast qWest
    hεe hεt v

end CartesianForwardLoss

/-! #### Non-Vacuous Instantiation on a Genuine `NeuralNetwork.ANN` Witness -/

/-- Canonical 2×2 Cartesian space-time mesh on `[0, 1] × [0, 1]`. -/
def unitTwoByTwoMesh : CartesianSpaceTimeMesh :=
  ⟨0, 1, zero_lt_one, 1, zero_lt_one, 2, 2, by norm_num, by norm_num⟩

lemma unitTwoByTwoMesh_def : unitTwoByTwoMesh =
    ⟨0, 1, zero_lt_one, 1, zero_lt_one, 2, 2, by norm_num, by norm_num⟩ := rfl

private def exactAdvectLayer : NeuralNetwork.AffineLayer 2 1 := ⟨!![-1, 1], ![1]⟩
private def badAdvectLayer : NeuralNetwork.AffineLayer 2 1 := ⟨!![-1, 1], ![2]⟩

private lemma affineAdvect_eval (b t x : ℝ) :
    let L : NeuralNetwork.AffineLayer 2 1 := ⟨!![-1, 1], ![b]⟩
    annSpaceTimeField (NeuralNetwork.ANN.single L) Real.tanh (d := 1)
      (NeuralNetwork.ANN.inDim_single L) (NeuralNetwork.ANN.outDim_single L)
      (t, fun _ ↦ x) ⟨0, Nat.zero_lt_one⟩ = x - t + b := by
  intro L
  have h0 : Fin.cons (α := fun _ ↦ ℝ) t (fun _ : Fin 1 ↦ x) 0 = t := rfl
  have h1 : Fin.cons (α := fun _ ↦ ℝ) t (fun _ : Fin 1 ↦ x) 1 = x := rfl
  rw [annSpaceTimeField_def, NeuralNetwork.ANN.realizeAt_apply]
  have hreal := congr_fun (NeuralNetwork.ANN.realize_single L Real.tanh
    (NeuralNetwork.castVec (NeuralNetwork.ANN.inDim_single L)
      (Fin.cons (α := fun _ ↦ ℝ) t (fun _ ↦ x))))
    (Fin.cast (NeuralNetwork.ANN.outDim_single L).symm ⟨0, Nat.zero_lt_one⟩)
  refine hreal.trans ?_
  have hcast : L.eval (NeuralNetwork.castVec (NeuralNetwork.ANN.inDim_single L)
      (Fin.cons (α := fun _ ↦ ℝ) t (fun _ ↦ x)))
      (Fin.cast (NeuralNetwork.ANN.outDim_single L).symm ⟨0, Nat.zero_lt_one⟩) =
      L.eval (Fin.cons (α := fun _ ↦ ℝ) t (fun _ ↦ x)) 0 := rfl
  refine hcast.trans ?_
  simp only [L, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, h0, h1]
  norm_num; ring

private lemma integral_add_const (c a b : ℝ) :
    ∫ x in a..b, (x + c) = (b ^ 2 - a ^ 2) / 2 + c * (b - a) := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ (t * t) / 2 + c * t) (x + c) x := fun x _ ↦ by
    have hid := hasDerivAt_id' x; convert ((hid.mul hid).div_const 2).add (hid.const_mul c) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun x : ℝ ↦ x + c) a b)]
  ring

private lemma integral_const_sub (c a b : ℝ) :
    ∫ t in a..b, (c - t) = c * (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ c * s - (s * s) / 2) (c - t) t := fun t _ ↦ by
    have hid := hasDerivAt_id' t; convert (hid.const_mul c).sub ((hid.mul hid).div_const 2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun t : ℝ ↦ c - t) a b)]
  ring

private lemma integral_add_const_sq (c a b : ℝ) :
    ∫ x in a..b, (x + c) ^ 2 = ((b + c) ^ 3 - (a + c) ^ 3) / 3 := by
  have hd : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (t + c) * (t + c) * (t + c) / 3) ((x + c) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + c) 1 x := (hasDerivAt_id' x).add_const c
    convert (((h1.mul h1).mul h1).div_const 3) using 1; dsimp [Pi.mul_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
    (μ := volume) (by fun_prop : Continuous fun x : ℝ ↦ (x + c) ^ 2) a b)]
  ring

private lemma integral_const_sub_sq (c a b : ℝ) :
    ∫ t in a..b, (c - t) ^ 2 = ((c - a) ^ 3 - (c - b) ^ 3) / 3 := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -((c - s) * (c - s) * (c - s)) / 3) ((c - t) ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ c - s) (-1) t := (hasDerivAt_id' t).const_sub c
    convert ((((h1.mul h1).mul h1).neg).div_const 3) using 1; dsimp [Pi.mul_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
    (μ := volume) (by fun_prop : Continuous fun t : ℝ ↦ (c - t) ^ 2) a b)]
  ring

/-- **Non-vacuity witness**: on `unitTwoByTwoMesh` for 1D linear advection `∂_t u + ∂_x u = 0`
with quadratic entropy `(u², u²)`, a genuine non-constant `NeuralNetwork.ANN` realization
`u(t, x) = x - t + 1` achieves zero `cartesianForwardCvPINNLoss`, is a global minimizer
(`IsMinOn`), and has strictly smaller loss than a perturbed `ANN` `v(t, x) = x - t + 2`. -/
theorem exists_ann_admissible_and_nonadmissible_forwardCvPINN :
    ∃ (Φ_good Φ_bad : NeuralNetwork.ANN)
      (hgi : Φ_good.inDim = 2) (hgo : Φ_good.outDim = 1)
      (hbi : Φ_bad.inDim = 2) (hbo : Φ_bad.outDim = 1),
      let F : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w ↦ w
      let η : (Fin 1 → ℝ) → ℝ := fun w ↦ w 0 ^ 2
      let q : (Fin 1 → ℝ) → ℝ := fun w ↦ w 0 ^ 2
      let u₀ : ℝ → Fin 1 → ℝ := fun x _ ↦ x + 1
      let gEast : ℝ → Fin 1 → ℝ := fun t _ ↦ 2 - t
      let gWest : ℝ → Fin 1 → ℝ := fun t _ ↦ t - 1
      let qEast : ℝ → ℝ := fun t ↦ (2 - t) ^ 2
      let qWest : ℝ → ℝ := fun t ↦ -(1 - t) ^ 2
      let u_good : ℝ → ℝ → Fin 1 → ℝ :=
        fun t x ↦ annSpaceTimeField Φ_good Real.tanh (d := 1) hgi hgo (t, fun _ ↦ x)
      let u_bad : ℝ → ℝ → Fin 1 → ℝ :=
        fun t x ↦ annSpaceTimeField Φ_bad Real.tanh (d := 1) hbi hbo (t, fun _ ↦ x)
      cartesianForwardCvPINNLoss unitTwoByTwoMesh F η q u₀ true true gEast gWest qEast qWest
        1 1 u_good = 0 ∧
      IsMinOn (cartesianForwardCvPINNLoss unitTwoByTwoMesh F η q u₀ true true gEast gWest
        qEast qWest 1 1) Set.univ u_good ∧
      0 < cartesianForwardCvPINNLoss unitTwoByTwoMesh F η q u₀ true true gEast gWest qEast qWest
        1 1 u_bad := by
  refine ⟨NeuralNetwork.ANN.single exactAdvectLayer, NeuralNetwork.ANN.single badAdvectLayer,
    NeuralNetwork.ANN.inDim_single exactAdvectLayer,
    NeuralNetwork.ANN.outDim_single exactAdvectLayer,
    NeuralNetwork.ANN.inDim_single badAdvectLayer,
    NeuralNetwork.ANN.outDim_single badAdvectLayer, ?_⟩
  intro F η q u₀ gEast gWest qEast qWest u_good u_bad
  have hu_good : ∀ t x, u_good t x 0 = x - t + 1 := affineAdvect_eval 1
  have hu_bad : ∀ t x, u_bad t x 0 = x - t + 2 := affineAdvect_eval 2
  have h_u_int : ∀ (b : ℝ) (v : ℝ → ℝ → Fin 1 → ℝ), (∀ t x, v t x 0 = x - t + b) →
      (∀ τ a d : ℝ, ∫ x in a..d, v τ x 0 = (d ^ 2 - a ^ 2) / 2 + (b - τ) * (d - a)) ∧
      (∀ ξ a d : ℝ, ∫ t in a..d, F (v t ξ) 0 = (ξ + b) * (d - a) - (d ^ 2 - a ^ 2) / 2) :=
    fun b v hv ↦ ⟨fun τ a d ↦ by
        rw [show (fun x ↦ v τ x 0) = fun x ↦ x + (b - τ) from funext fun x ↦ by rw [hv]; ring,
          integral_add_const],
      fun ξ a d ↦ by
        rw [show (fun t ↦ F (v t ξ) 0) = fun t ↦ (ξ + b) - t from funext fun t ↦ by
          simp only [F, hv]; ring, integral_const_sub]⟩
  have h_u0 : ∀ a b : ℝ, ∫ x in a..b, u₀ x 0 = (b ^ 2 - a ^ 2) / 2 + (b - a) := fun a b ↦ by
    simpa [u₀] using integral_add_const 1 a b
  have h_gE : ∀ a b : ℝ, ∫ t in a..b, gEast t 0 = 2 * (b - a) - (b ^ 2 - a ^ 2) / 2 :=
    integral_const_sub 2
  have h_gW : ∀ a b : ℝ, ∫ t in a..b, gWest t 0 = (b ^ 2 - a ^ 2) / 2 - (b - a) := fun a b ↦ by
    rw [show (fun t ↦ gWest t 0) = fun t ↦ t + (-1) from funext fun t ↦ by
      simp only [gWest]; ring, integral_add_const]; ring
  obtain ⟨hg_x, hg_t⟩ := h_u_int 1 u_good hu_good
  obtain ⟨hb_x, hb_t⟩ := h_u_int 2 u_bad hu_bad
  have hcons : ∀ (i : Fin unitTwoByTwoMesh.Nx) (n : Fin unitTwoByTwoMesh.Nt) (p : Fin 1),
      cartesianCellResidual unitTwoByTwoMesh F u₀ true true gEast gWest u_good i n p = 0 := by
    intro i n p; fin_cases p; rw [cartesianCellResidual_def]
    fin_cases i <;> fin_cases n <;>
      simp [unitTwoByTwoMesh, CartesianSpaceTimeMesh.xFace_def, CartesianSpaceTimeMesh.tFace_def,
        CartesianSpaceTimeMesh.dx_def, CartesianSpaceTimeMesh.dt_def,
        hg_x, h_u0, hg_t, h_gE, h_gW] <;> ring
  have hent : ∀ (i : Fin unitTwoByTwoMesh.Nx) (n : Fin unitTwoByTwoMesh.Nt),
      cartesianCellEntropyIntegral unitTwoByTwoMesh η q u₀ true true qEast qWest u_good i n
        ≤ 0 := by
    intro i n; simp only [cartesianCellEntropyIntegral, cartesianCellQuad_def]
    have h_ηu : ∀ τ a b : ℝ, ∫ x in a..b, η (u_good τ x) =
        ((b + (1 - τ)) ^ 3 - (a + (1 - τ)) ^ 3) / 3 := fun τ a b ↦ by
      rw [show (fun x ↦ η (u_good τ x)) = fun x ↦ (x + (1 - τ)) ^ 2 from funext fun x ↦ by
        simp only [η, hu_good]; ring, integral_add_const_sq]
    have h_η0 : ∀ a b : ℝ, ∫ x in a..b, η (u₀ x) = ((b + 1) ^ 3 - (a + 1) ^ 3) / 3 :=
      integral_add_const_sq 1
    have h_qu : ∀ ξ a b : ℝ, ∫ t in a..b, q (u_good t ξ) =
        ((ξ + 1 - a) ^ 3 - (ξ + 1 - b) ^ 3) / 3 := fun ξ a b ↦ by
      rw [show (fun t ↦ q (u_good t ξ)) = fun t ↦ (ξ + 1 - t) ^ 2 from funext fun t ↦ by
        simp only [q, hu_good]; ring, integral_const_sub_sq]
    have h_qE : ∀ a b : ℝ, ∫ t in a..b, qEast t = ((2 - a) ^ 3 - (2 - b) ^ 3) / 3 :=
      integral_const_sub_sq 2
    have h_qW : ∀ a b : ℝ, ∫ t in a..b, qWest t = -(((1 - a) ^ 3 - (1 - b) ^ 3) / 3) :=
      fun a b ↦ by simp only [qWest, intervalIntegral.integral_neg, integral_const_sub_sq]
    fin_cases i <;> fin_cases n <;>
      simp [unitTwoByTwoMesh, CartesianSpaceTimeMesh.xFace_def, CartesianSpaceTimeMesh.tFace_def,
        CartesianSpaceTimeMesh.dx_def, CartesianSpaceTimeMesh.dt_def,
        h_ηu, h_η0, h_qu, h_qE, h_qW] <;> norm_num
  have htvd : ∀ (n : Fin (unitTwoByTwoMesh.Nt - 1)) (p : Fin 1),
      discreteTV1D (fun i : Fin ((unitTwoByTwoMesh.Nx - 1) + 1) ↦
        u_good (unitTwoByTwoMesh.tCenter ⟨n.succ.val, by have := unitTwoByTwoMesh.hNt; omega⟩)
          (unitTwoByTwoMesh.xCenter ⟨i.val, by have := unitTwoByTwoMesh.hNx; omega⟩) p) ≤
      discreteTV1D (fun i : Fin ((unitTwoByTwoMesh.Nx - 1) + 1) ↦
        u_good (unitTwoByTwoMesh.tCenter ⟨n.castSucc.val, by have := unitTwoByTwoMesh.hNt; omega⟩)
          (unitTwoByTwoMesh.xCenter ⟨i.val, by have := unitTwoByTwoMesh.hNx; omega⟩) p) := by
    intro n p; fin_cases n; fin_cases p
    simp [unitTwoByTwoMesh, discreteTV1D, CartesianSpaceTimeMesh.xCenter_def,
      CartesianSpaceTimeMesh.tCenter_def, CartesianSpaceTimeMesh.dx_def,
      CartesianSpaceTimeMesh.dt_def, hu_good]
  refine ⟨(cartesianForwardCvPINNLoss_eq_zero_iff unitTwoByTwoMesh F η q u₀ true true gEast gWest
      qEast qWest zero_lt_one zero_lt_one u_good).mpr ⟨hcons, hent, htvd⟩,
    isMinOn_cartesianForwardCvPINNLoss_of_admissible unitTwoByTwoMesh F η q u₀ true true gEast
      gWest qEast qWest zero_le_one zero_le_one hcons hent htvd, ?_⟩
  have hcell00 : cartesianCellResidual unitTwoByTwoMesh F u₀ true true gEast gWest u_bad
      ⟨0, unitTwoByTwoMesh.hNx⟩ ⟨0, unitTwoByTwoMesh.hNt⟩ 0 ≠ 0 := by
    rw [cartesianCellResidual_def]
    simp [unitTwoByTwoMesh, CartesianSpaceTimeMesh.xFace_def, CartesianSpaceTimeMesh.tFace_def,
      CartesianSpaceTimeMesh.dx_def, CartesianSpaceTimeMesh.dt_def,
      hb_x, h_u0, hb_t, h_gW]
    norm_num
  have hcv_pos : 0 < cvPINNLoss (fun c : Fin unitTwoByTwoMesh.Nx × Fin unitTwoByTwoMesh.Nt ↦
      cartesianCellResidual unitTwoByTwoMesh F u₀ true true gEast gWest u_bad c.1 c.2) := by
    have hne : cvPINNLoss (fun c : Fin unitTwoByTwoMesh.Nx × Fin unitTwoByTwoMesh.Nt ↦
        cartesianCellResidual unitTwoByTwoMesh F u₀ true true gEast gWest u_bad c.1 c.2) ≠ 0 := by
      rw [ne_eq, cvPINNLoss_eq_zero_iff]; push Not
      exact ⟨(⟨0, unitTwoByTwoMesh.hNx⟩, ⟨0, unitTwoByTwoMesh.hNt⟩), 0, hcell00⟩
    exact lt_of_le_of_ne (cvPINNLoss_nonneg _) hne.symm
  have hent_nn := entropyPenaltyLoss_nonneg
    (fun c : Fin unitTwoByTwoMesh.Nx × Fin unitTwoByTwoMesh.Nt ↦
      cartesianCellEntropyIntegral unitTwoByTwoMesh η q u₀ true true qEast qWest u_bad c.1 c.2)
  have htvd_nn := cartesianTvdPenaltyLoss_nonneg unitTwoByTwoMesh u_bad
  rw [cartesianForwardCvPINNLoss, forwardCvPINNLoss]; linarith

end ForwardCvPINN

end Papers.arxiv_2012_05343
