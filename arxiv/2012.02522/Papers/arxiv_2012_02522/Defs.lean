module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, "Accelerating Inexact
   Successive Quadratic Approximation for Regularized Optimization Through Manifold
   Identification", arXiv:2012.02522 (v5), https://arxiv.org/abs/2012.02522v5, DOI:
   https://doi.org/10.1007/s10107-022-01916-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PolyhedralProximal
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Core Definitions for Inexact Successive Quadratic Approximation

Core definitions of `Γ₀` regularizers (`TauCeti.InGamma0`), local `L`-smoothness, composite
objective quantities, variable-metric proximal maps, and quadratic subproblems `Q_H(p; x)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal

section GammaZero

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- A functional `ψ : E → EReal` belongs to `Γ₀` (`TauCeti.InGamma0`). -/
public abbrev IsGammaZero (ψ : E → EReal) : Prop := TauCeti.InGamma0 ψ

/-- Defining formula for `IsGammaZero`. -/
theorem isGammaZero_def (ψ : E → EReal) :
    IsGammaZero ψ =
      (TauCeti.IsProper ψ ∧ Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ) :=
  propext (TauCeti.inGamma0_def ψ)

/-- Characterization of `IsGammaZero ψ`. -/
theorem isGammaZero_iff {ψ : E → EReal} :
    IsGammaZero ψ ↔
      TauCeti.IsProper ψ ∧ Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ :=
  TauCeti.inGamma0_iff

end GammaZero

section LocalSmoothness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `f : E → ℝ` is locally `L`-smooth at `xStar` with gradient `grad`. -/
def IsLocallyLSmoothAt (L : ℝ) (f : E → ℝ) (grad : E → E) (xStar : E) : Prop :=
  0 < L ∧ ∃ U ∈ 𝓝 xStar,
    (∀ x ∈ U, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
    ∀ x ∈ U, ∀ y ∈ U, ‖grad x - grad y‖ ≤ L * ‖x - y‖

/-- Defining formula for `IsLocallyLSmoothAt`. -/
theorem isLocallyLSmoothAt_def (L : ℝ) (f : E → ℝ) (grad : E → E) (xStar : E) :
    IsLocallyLSmoothAt L f grad xStar =
      (0 < L ∧ ∃ U ∈ 𝓝 xStar,
        (∀ x ∈ U, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖grad x - grad y‖ ≤ L * ‖x - y‖) := (rfl)

/-- Characterization of `IsLocallyLSmoothAt`. -/
@[simp, grind =]
theorem isLocallyLSmoothAt_iff {L : ℝ} {f : E → ℝ} {grad : E → E} {xStar : E} :
    IsLocallyLSmoothAt L f grad xStar ↔
      0 < L ∧ ∃ U ∈ 𝓝 xStar,
        (∀ x ∈ U, HasFDerivAt f (innerSL ℝ (grad x)) x) ∧
        ∀ x ∈ U, ∀ y ∈ U, ‖grad x - grad y‖ ≤ L * ‖x - y‖ := Iff.rfl

end LocalSmoothness

section CompositeObjective

/-- Solution set `Ω = argmin_x (f(x) + Ψ(x))` of the composite optimization problem. -/
def solutionSet {E : Type*} (f : E → ℝ) (ψ : E → EReal) : Set E :=
  {x | IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ x}

/-- Defining formula for `solutionSet`. -/
theorem solutionSet_def {E : Type*} (f : E → ℝ) (ψ : E → EReal) :
    solutionSet f ψ = {x | IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ x} := (rfl)

/-- Membership characterization for `solutionSet`. -/
@[simp]
theorem mem_solutionSet_iff {E : Type*} {f : E → ℝ} {ψ : E → EReal} {x : E} :
    x ∈ solutionSet f ψ ↔ IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ x := Iff.rfl

/-- Minimum value `F* = inf {f(x) + Ψ(x) | x ∈ dom(Ψ)}` of the composite objective. -/
def compositeMinVal {E : Type*} (f : E → ℝ) (ψ : E → EReal) : ℝ :=
  sInf ((fun x ↦ TauCeti.compositeObj f ψ x) '' {x | ψ x ≠ ⊤})

/-- Defining formula for `compositeMinVal`. -/
theorem compositeMinVal_def {E : Type*} (f : E → ℝ) (ψ : E → EReal) :
    compositeMinVal f ψ = sInf ((fun x ↦ TauCeti.compositeObj f ψ x) '' {x | ψ x ≠ ⊤}) := (rfl)

/-- Optimality gap `F(x) - F*` on the effective domain of `ψ`. -/
def objGap {E : Type*} (f : E → ℝ) (ψ : E → EReal) (x : E) : ℝ :=
  TauCeti.compositeObj f ψ x - compositeMinVal f ψ

/-- Defining formula for `objGap`. -/
theorem objGap_def {E : Type*} (f : E → ℝ) (ψ : E → EReal) :
    objGap f ψ = fun x ↦ TauCeti.compositeObj f ψ x - compositeMinVal f ψ := (rfl)

/-- Pointwise evaluation formula for `objGap`. -/
@[simp]
theorem objGap_apply {E : Type*} (f : E → ℝ) (ψ : E → EReal) (x : E) :
    objGap f ψ x = TauCeti.compositeObj f ψ x - compositeMinVal f ψ := (rfl)

/-- Sublevel set `Lev(ξ) = {x ∈ dom(Ψ) | F(x) - F* ≤ ξ}`. -/
def levelSet {E : Type*} (f : E → ℝ) (ψ : E → EReal) (ξ : ℝ) : Set E :=
  {x | ψ x ≠ ⊤ ∧ objGap f ψ x ≤ ξ}

/-- Defining formula for `levelSet`. -/
theorem levelSet_def {E : Type*} (f : E → ℝ) (ψ : E → EReal) (ξ : ℝ) :
    levelSet f ψ ξ = {x | ψ x ≠ ⊤ ∧ objGap f ψ x ≤ ξ} := (rfl)

/-- Membership characterization for `levelSet`. -/
@[simp]
theorem mem_levelSet_iff {E : Type*} {f : E → ℝ} {ψ : E → EReal} {ξ : ℝ} {x : E} :
    x ∈ levelSet f ψ ξ ↔ ψ x ≠ ⊤ ∧ objGap f ψ x ≤ ξ := Iff.rfl

end CompositeObjective

section SubproblemDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Generalized gradient / composite subdifferential `∂F(x) = ∇f(x) + ∂Ψ(x)`. -/
def compositeSubdiff (grad : E → E) (ψ : E → EReal) (x : E) : Set E :=
  (fun v ↦ grad x + v) '' TauCeti.subdifferential (innerₗ E) ψ x

/-- Defining formula for `compositeSubdiff`. -/
theorem compositeSubdiff_def (grad : E → E) (ψ : E → EReal) (x : E) :
    compositeSubdiff grad ψ x =
      (fun v ↦ grad x + v) '' TauCeti.subdifferential (innerₗ E) ψ x := (rfl)

/-- Variable-metric proximal operator `prox^Λ_{τ Ψ}(z)`. -/
def weightedProx (ψ : E → EReal) (Λ : E →L[ℝ] E) (τ : ℝ) (z : E) : E :=
  MonotoneOperator.precondResolvent Λ (TauCeti.subdifferential (innerₗ E) ψ) τ z

/-- Defining formula for `weightedProx`. -/
theorem weightedProx_def (ψ : E → EReal) (Λ : E →L[ℝ] E) (τ : ℝ) (z : E) :
    weightedProx ψ Λ τ z =
      MonotoneOperator.precondResolvent Λ (TauCeti.subdifferential (innerₗ E) ψ) τ z := (rfl)

/-- Extended-real quadratic model `Q_H(p; x)` for the SQA subproblem. -/
def quadApprox (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (x p : E) : EReal :=
  ((⟪grad x, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H p⟫_ℝ - (ψ x).toReal : ℝ) : EReal) + ψ (x + p)

/-- Defining formula for `quadApprox`. -/
theorem quadApprox_def (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (x p : E) :
    quadApprox grad ψ H x p =
      ((⟪grad x, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H p⟫_ℝ - (ψ x).toReal : ℝ) : EReal) + ψ (x + p) := (rfl)

/-- Real-valued quadratic model `Q_H(p; x)` on `dom(Ψ(x + ·))`. -/
def quadApproxReal (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (x p : E) : ℝ :=
  ⟪grad x, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H p⟫_ℝ + (ψ (x + p)).toReal - (ψ x).toReal

/-- Defining formula for `quadApproxReal`. -/
theorem quadApproxReal_def (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (x p : E) :
    quadApproxReal grad ψ H x p =
      ⟪grad x, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H p⟫_ℝ + (ψ (x + p)).toReal - (ψ x).toReal := (rfl)

/-- Exact minimizer `p* = argmin_p Q_H(p; x)` of the quadratic subproblem. -/
def quadApproxMinimizer (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (x : E) : E :=
  MonotoneOperator.precondResolvent H
    (TauCeti.subdifferential (innerₗ E) (fun p ↦ (⟪grad x, p⟫_ℝ : EReal) + ψ (x + p))) 1 0

/-- Defining formula for `quadApproxMinimizer`. -/
theorem quadApproxMinimizer_def (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (x : E) :
    quadApproxMinimizer grad ψ H x =
      MonotoneOperator.precondResolvent H
        (TauCeti.subdifferential (innerₗ E) (fun p ↦ (⟪grad x, p⟫_ℝ : EReal) + ψ (x + p))) 1 0 :=
  (rfl)

/-- Optimal value `Q_H* = Q_H(p*; x)` of the quadratic subproblem. -/
def quadApproxMinVal (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (x : E) : ℝ :=
  quadApproxReal grad ψ H x (quadApproxMinimizer grad ψ H x)

/-- Defining formula for `quadApproxMinVal`. -/
theorem quadApproxMinVal_def (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (x : E) :
    quadApproxMinVal grad ψ H x =
      quadApproxReal grad ψ H x (quadApproxMinimizer grad ψ H x) := (rfl)

/-- Convex subdifferential `∂Q_H(·; x)(p)` of the quadratic subproblem. -/
def quadApproxSubdiff (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (x p : E) : Set E :=
  TauCeti.subdifferential (innerₗ E) (quadApprox grad ψ H x) p

/-- Defining formula for `quadApproxSubdiff`. -/
theorem quadApproxSubdiff_def (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (x p : E) :
    quadApproxSubdiff grad ψ H x p =
      TauCeti.subdifferential (innerₗ E) (quadApprox grad ψ H x) p := (rfl)

/-- Proximal-gradient step `p̄_τ = prox_{τ Ψ}((x + p) - τ (∇f(x) + H p)) - x`. -/
def proxGradPoint (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (τ : ℝ≥0) (x p : E) : E :=
  TauCeti.proximalMap ψ τ ((x + p) - (τ : ℝ) • (grad x + H p)) - x

/-- Defining formula for `proxGradPoint`. -/
theorem proxGradPoint_def (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (τ : ℝ≥0) (x p : E) :
    proxGradPoint grad ψ H τ x p =
      TauCeti.proximalMap ψ τ ((x + p) - (τ : ℝ) • (grad x + H p)) - x := (rfl)

/-- Norm `G^τ_H(p; x) = ‖p - p̄_τ‖` of the proximal-gradient mapping. -/
def gradMappingNorm (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (τ : ℝ≥0) (x p : E) : ℝ :=
  ‖p - proxGradPoint grad ψ H τ x p‖

/-- Defining formula for `gradMappingNorm`. -/
theorem gradMappingNorm_def (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (τ : ℝ≥0) (x p : E) :
    gradMappingNorm grad ψ H τ x p = ‖p - proxGradPoint grad ψ H τ x p‖ := (rfl)

/-- Unit-metric proximal-gradient step `G(x) = argmin_p Q_I(p; x)`. -/
def unitProxStep (grad : E → E) (ψ : E → EReal) (x : E) : E :=
  quadApproxMinimizer grad ψ (ContinuousLinearMap.id ℝ E) x

/-- Defining formula for `unitProxStep`. -/
theorem unitProxStep_def (grad : E → E) (ψ : E → EReal) (x : E) :
    unitProxStep grad ψ x = quadApproxMinimizer grad ψ (ContinuousLinearMap.id ℝ E) x := (rfl)

end SubproblemDefs

end Papers.arxiv_2012_02522
