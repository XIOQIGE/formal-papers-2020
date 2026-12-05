module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Andrea Zanelli, Quoc
   Tran-Dinh, Moritz Diehl, Frank Hutter, "Convergence Analysis of Homotopy-SGD for non-convex
   optimization", arXiv:2011.10298 (v1), https://arxiv.org/abs/2011.10298. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10298.Defs
public import PaperLib.Optimization.FirstOrder.StochasticGradientABC
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Structural and Stochastic Assumptions (Section 3.1)

Formalizes Assumptions 3.1–3.6 (`iclr2021_conference.tex:206-277`) together with $L^2$/$L^1$
smoothness regularity lemmas, general producers (`Optimization.IsStochasticGradABC` equivalence,
additive zero-mean $L^2$ noise, Gaussian noise, and Section 1 mini-batch subsampling), and
conditional-expectation bridges for *Convergence Analysis of Homotopy-SGD for non-convex
optimization* (`arXiv:2011.10298v1`):

1. **Localization and parameter regularity (Assumptions 3.1–3.3)**:
   - Local minimizer locus `localMinimizerSet` ($U^*(\lambda)$), localized solution slice
     `localizedSolSet` ($W^*(\lambda)$), solution graph `solutionGraph` ($\Sigma$), and
     Assumption 3.1 `HasRegularSolLoc`.
   - Regularity 1 `IsParamLipschitz` (Assumption 3.2, Equation (5), with linear homotopy producer
     `isParamLipschitz_linearHomotopy`) and Regularity 2 `IsOptValLipschitz`
     (Assumption 3.3, Equation (6)).
2. **Smoothness and bounded variance (Assumptions 3.4–3.5)**:
   - $L$-smoothness `HasParamLipschitzGrad` (Assumption 3.4, Equation (7), with finite-sum producer
     `hasParamLipschitzGrad_finiteSumObj`).
   - Bounded gradient variance `HasBoundedGradVariance` and step expectation form
     `HasStepBoundedVariance` (Assumption 3.5, Equations (8)–(9)), bridged both ways to canonical
     `Optimization.IsStochasticGradABC` (`hasBoundedGradVariance_of_isStochasticGradABC`,
     `isStochasticGradABC_of_hasBoundedGradVariance`), instantiated for exact gradients
     (`hasBoundedGradVariance_exact`), general additive zero-mean $L^2$ noise
     (`hasBoundedGradVariance_addNoise`), continuous Gaussian noise
     (`hasBoundedGradVariance_gaussianReal`), and Section 1 mini-batch subsampling
     (`hasBoundedGradVariance_miniBatchGrad`), together with orthogonality and
     conditional-expectation bridges `memLp_grad_of_hasLipschitzGrad`,
     `integrable_of_hasLipschitzGrad`, `hasStepBoundedVariance_of_zero_inner_error`,
     `hasStepBoundedVariance_of_condExp`, and `hasStepBoundedVariance_of_const_exact`.
3. **Expected optimality gap and Polyak–Łojasiewicz condition (Assumption 3.6)**:
   - Expected optimality gap `expectedGap` ($\phi_v(\lambda)$) and expected PL condition
     `HasExpectedPL` (Assumption 3.6, Equation (10)).

## Main declarations

- `Papers.arxiv_2011_10298.localMinimizerSet`, `Papers.arxiv_2011_10298.localizedSolSet`,
  `Papers.arxiv_2011_10298.solutionGraph`, `Papers.arxiv_2011_10298.HasRegularSolLoc`,
  `Papers.arxiv_2011_10298.IsParamLipschitz`,
  `Papers.arxiv_2011_10298.isParamLipschitz_linearHomotopy`,
  `Papers.arxiv_2011_10298.IsOptValLipschitz`.
- `Papers.arxiv_2011_10298.HasParamLipschitzGrad`,
  `Papers.arxiv_2011_10298.hasParamLipschitzGrad_finiteSumObj`,
  `Papers.arxiv_2011_10298.HasBoundedGradVariance`,
  `Papers.arxiv_2011_10298.hasBoundedGradVariance_of_isStochasticGradABC`,
  `Papers.arxiv_2011_10298.isStochasticGradABC_of_hasBoundedGradVariance`,
  `Papers.arxiv_2011_10298.hasBoundedGradVariance_exact`,
  `Papers.arxiv_2011_10298.hasBoundedGradVariance_addNoise`,
  `Papers.arxiv_2011_10298.hasBoundedGradVariance_gaussianReal`,
  `Papers.arxiv_2011_10298.hasBoundedGradVariance_miniBatchGrad`,
  `Papers.arxiv_2011_10298.HasStepBoundedVariance`,
  `Papers.arxiv_2011_10298.memLp_grad_of_hasLipschitzGrad`,
  `Papers.arxiv_2011_10298.integrable_of_hasLipschitzGrad`,
  `Papers.arxiv_2011_10298.hasStepBoundedVariance_of_zero_inner_error`,
  `Papers.arxiv_2011_10298.hasStepBoundedVariance_of_condExp`,
  `Papers.arxiv_2011_10298.hasStepBoundedVariance_of_const_exact`.
- `Papers.arxiv_2011_10298.expectedGap`, `Papers.arxiv_2011_10298.HasExpectedPL`.

## Source correspondence

- Assumption 3.1 (`iclr2021_conference.tex:212-215`): `localMinimizerSet`,
  `localizedSolSet`, `solutionGraph`, `HasRegularSolLoc`.
- Assumption 3.2 / Equation (5) (`iclr2021_conference.tex:218-223`): `IsParamLipschitz`.
- Assumption 3.3 / Equation (6) (`iclr2021_conference.tex:225-230`): `IsOptValLipschitz`.
- Assumption 3.4 / Equation (7) (`iclr2021_conference.tex:232-237`): `HasParamLipschitzGrad`.
- Assumption 3.5 / Equations (8)–(9) (`iclr2021_conference.tex:257-268`):
  `HasBoundedGradVariance`, `HasStepBoundedVariance`, `hasBoundedGradVariance_miniBatchGrad`,
  `hasStepBoundedVariance_of_condExp`.
- Assumption 3.6 / Equation (10) (`iclr2021_conference.tex:271-277`): `expectedGap`,
  `HasExpectedPL`. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

/-! ### Structural and stochastic assumptions (Section 3.1) -/

section Assumptions

section TopologicalAssumptions

variable {E : Type*} {z : ℕ} [TopologicalSpace E]

/-- The set $U^*(\lambda)$ of local (and global) minimizers of $w \mapsto f(w, \lambda)$
(`iclr2021_conference.tex:204`). -/
def localMinimizerSet (f : E → EuclideanSpace ℝ (Fin z) → ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) : Set E :=
  {y : E | IsLocalMin (fun w ↦ f w lam) y}

/-- Defining formula for `localMinimizerSet`. -/
theorem localMinimizerSet_def (f : E → EuclideanSpace ℝ (Fin z) → ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) :
    localMinimizerSet f lam = {y : E | IsLocalMin (fun w ↦ f w lam) y} := rfl

@[simp, grind =]
theorem mem_localMinimizerSet_iff {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {lam : EuclideanSpace ℝ (Fin z)} {y : E} :
    y ∈ localMinimizerSet f lam ↔ IsLocalMin (fun w ↦ f w lam) y := Iff.rfl

/-- Every global minimizer of $w \mapsto f(w, \lambda)$ belongs to $U^*(\lambda)$. -/
theorem mem_localMinimizerSet_of_isMinOn {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {lam : EuclideanSpace ℝ (Fin z)} {y : E} (hmin : IsMinOn (fun w ↦ f w lam) univ y) :
    y ∈ localMinimizerSet f lam :=
  hmin.isLocalMin univ_mem

/-- The localized solution slice $W^*(\lambda) \coloneqq
\{y \mid (y, \lambda) \in S\} \cap U^*(\lambda)$ associated with a localization domain
$S \subseteq E \times [0, 1]^z$ (Assumption 3.1). -/
def localizedSolSet (S : Set (E × EuclideanSpace ℝ (Fin z)))
    (f : E → EuclideanSpace ℝ (Fin z) → ℝ) (lam : EuclideanSpace ℝ (Fin z)) : Set E :=
  {y : E | (y, lam) ∈ S} ∩ localMinimizerSet f lam

/-- Defining formula for `localizedSolSet`. -/
theorem localizedSolSet_def (S : Set (E × EuclideanSpace ℝ (Fin z)))
    (f : E → EuclideanSpace ℝ (Fin z) → ℝ) (lam : EuclideanSpace ℝ (Fin z)) :
    localizedSolSet S f lam = {y : E | (y, lam) ∈ S} ∩ localMinimizerSet f lam := rfl

@[simp, grind =]
theorem mem_localizedSolSet_iff {S : Set (E × EuclideanSpace ℝ (Fin z))}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {lam : EuclideanSpace ℝ (Fin z)} {y : E} :
    y ∈ localizedSolSet S f lam ↔ (y, lam) ∈ S ∧ IsLocalMin (fun w ↦ f w lam) y := Iff.rfl

/-- The localized solution graph
$\Sigma \coloneqq \{(y, \lambda) \in E \times [0, 1]^z \mid y \in W^*(\lambda)\}$
(Assumption 3.1). -/
def solutionGraph (S : Set (E × EuclideanSpace ℝ (Fin z)))
    (f : E → EuclideanSpace ℝ (Fin z) → ℝ) : Set (E × EuclideanSpace ℝ (Fin z)) :=
  {p : E × EuclideanSpace ℝ (Fin z) |
    p.2 ∈ EuclideanSpace.unitCube z ∧ p.1 ∈ localizedSolSet S f p.2}

/-- Defining formula for `solutionGraph`. -/
theorem solutionGraph_def (S : Set (E × EuclideanSpace ℝ (Fin z)))
    (f : E → EuclideanSpace ℝ (Fin z) → ℝ) :
    solutionGraph S f =
      {p : E × EuclideanSpace ℝ (Fin z) |
        p.2 ∈ EuclideanSpace.unitCube z ∧ p.1 ∈ localizedSolSet S f p.2} := rfl

@[simp, grind =]
theorem mem_solutionGraph_iff {S : Set (E × EuclideanSpace ℝ (Fin z))}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {p : E × EuclideanSpace ℝ (Fin z)} :
    p ∈ solutionGraph S f ↔
      p.2 ∈ EuclideanSpace.unitCube z ∧ p.1 ∈ localizedSolSet S f p.2 := Iff.rfl

/-- **Assumption 3.1**: existence of a regular localization
$S \subseteq E \times [0, 1]^z$ of the solution map such that for every $\lambda \in [0, 1]^z$,
$W^*(\lambda)$ is non-empty and connected, the graph $\Sigma$ is non-empty and connected, and all
points $y \in W^*(\lambda)$ share the common objective value $f^*(\lambda) = f(y, \lambda)$.
Note that in Mathlib, `IsConnected s` encodes `s.Nonempty ∧ IsPreconnected s`. -/
def HasRegularSolLoc (S : Set (E × EuclideanSpace ℝ (Fin z)))
    (f : E → EuclideanSpace ℝ (Fin z) → ℝ) (fStar : EuclideanSpace ℝ (Fin z) → ℝ) : Prop :=
  S ⊆ univ ×ˢ EuclideanSpace.unitCube z ∧
    (∀ lam ∈ EuclideanSpace.unitCube z, IsConnected (localizedSolSet S f lam)) ∧
    IsConnected (solutionGraph S f) ∧
    ∀ lam ∈ EuclideanSpace.unitCube z, ∀ y ∈ localizedSolSet S f lam, f y lam = fStar lam

/-- Defining formula for `HasRegularSolLoc`. -/
theorem hasRegularSolLoc_def (S : Set (E × EuclideanSpace ℝ (Fin z)))
    (f : E → EuclideanSpace ℝ (Fin z) → ℝ) (fStar : EuclideanSpace ℝ (Fin z) → ℝ) :
    HasRegularSolLoc S f fStar =
      (S ⊆ univ ×ˢ EuclideanSpace.unitCube z ∧
        (∀ lam ∈ EuclideanSpace.unitCube z, IsConnected (localizedSolSet S f lam)) ∧
        IsConnected (solutionGraph S f) ∧
        ∀ lam ∈ EuclideanSpace.unitCube z,
          ∀ y ∈ localizedSolSet S f lam, f y lam = fStar lam) := rfl

@[simp, grind =]
theorem hasRegularSolLoc_iff {S : Set (E × EuclideanSpace ℝ (Fin z))}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {fStar : EuclideanSpace ℝ (Fin z) → ℝ} :
    HasRegularSolLoc S f fStar ↔
      S ⊆ univ ×ˢ EuclideanSpace.unitCube z ∧
        (∀ lam ∈ EuclideanSpace.unitCube z, IsConnected (localizedSolSet S f lam)) ∧
        IsConnected (solutionGraph S f) ∧
        ∀ lam ∈ EuclideanSpace.unitCube z,
          ∀ y ∈ localizedSolSet S f lam, f y lam = fStar lam := Iff.rfl

namespace HasRegularSolLoc

theorem subset_prod {S : Set (E × EuclideanSpace ℝ (Fin z))}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    (h : HasRegularSolLoc S f fStar) : S ⊆ univ ×ˢ EuclideanSpace.unitCube z := h.1

theorem isConnected_localizedSolSet {S : Set (E × EuclideanSpace ℝ (Fin z))}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    (h : HasRegularSolLoc S f fStar) {lam : EuclideanSpace ℝ (Fin z)}
    (hlam : lam ∈ EuclideanSpace.unitCube z) :
    IsConnected (localizedSolSet S f lam) := h.2.1 lam hlam

theorem nonempty_localizedSolSet {S : Set (E × EuclideanSpace ℝ (Fin z))}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    (h : HasRegularSolLoc S f fStar) {lam : EuclideanSpace ℝ (Fin z)}
    (hlam : lam ∈ EuclideanSpace.unitCube z) : (localizedSolSet S f lam).Nonempty :=
  (h.isConnected_localizedSolSet hlam).nonempty

theorem isConnected_solutionGraph {S : Set (E × EuclideanSpace ℝ (Fin z))}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    (h : HasRegularSolLoc S f fStar) : IsConnected (solutionGraph S f) := h.2.2.1

theorem nonempty_solutionGraph {S : Set (E × EuclideanSpace ℝ (Fin z))}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    (h : HasRegularSolLoc S f fStar) : (solutionGraph S f).Nonempty :=
  h.isConnected_solutionGraph.nonempty

theorem apply_eq_fStar {S : Set (E × EuclideanSpace ℝ (Fin z))}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    (h : HasRegularSolLoc S f fStar) {lam : EuclideanSpace ℝ (Fin z)}
    (hlam : lam ∈ EuclideanSpace.unitCube z) {y : E} (hy : y ∈ localizedSolSet S f lam) :
    f y lam = fStar lam := h.2.2.2 lam hlam y hy

end HasRegularSolLoc

end TopologicalAssumptions

section ParameterRegularity

variable {E : Type*} {z : ℕ}

/-- **Assumption 3.2 (regularity 1, Equation (5))**: $\delta$-Lipschitz continuity
of $f(w, \cdot)$ with respect to the homotopy parameter $\lambda \in [0, 1]^z$ uniformly in
$w \in E$. -/
def IsParamLipschitz (f : E → EuclideanSpace ℝ (Fin z) → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ w : E, ∀ lam₁ ∈ EuclideanSpace.unitCube z, ∀ lam₂ ∈ EuclideanSpace.unitCube z,
    |f w lam₁ - f w lam₂| ≤ δ * ‖lam₁ - lam₂‖

/-- Defining formula for `IsParamLipschitz`. -/
theorem isParamLipschitz_def (f : E → EuclideanSpace ℝ (Fin z) → ℝ) (δ : ℝ) :
    IsParamLipschitz f δ =
      (0 < δ ∧ ∀ w : E, ∀ lam₁ ∈ EuclideanSpace.unitCube z, ∀ lam₂ ∈ EuclideanSpace.unitCube z,
        |f w lam₁ - f w lam₂| ≤ δ * ‖lam₁ - lam₂‖) := rfl

@[simp, grind =]
theorem isParamLipschitz_iff {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {δ : ℝ} :
    IsParamLipschitz f δ ↔
      0 < δ ∧ ∀ w : E, ∀ lam₁ ∈ EuclideanSpace.unitCube z, ∀ lam₂ ∈ EuclideanSpace.unitCube z,
        |f w lam₁ - f w lam₂| ≤ δ * ‖lam₁ - lam₂‖ := Iff.rfl

/-- General linear homotopy producer for `IsParamLipschitz`: for any source and target objectives
$f_0, f_1 : E \to \mathbb{R}$ with uniformly bounded gap $|f_1(w) - f_0(w)| \le \delta$ ($\delta >
0$), the linear homotopy $f(w, \lambda) = (1 - \lambda_0) f_0(w) + \lambda_0 f_1(w)$ satisfies
`IsParamLipschitz f δ`. -/
theorem isParamLipschitz_linearHomotopy {f₀ f₁ : E → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hbd : ∀ w : E, |f₁ w - f₀ w| ≤ δ) :
    IsParamLipschitz (fun w (lam : EuclideanSpace ℝ (Fin 1)) ↦
      (1 - lam 0) * f₀ w + lam 0 * f₁ w) δ := by
  refine ⟨hδ, fun w lam₁ _ lam₂ _ ↦ ?_⟩
  have hdiff : ((1 - lam₁ 0) * f₀ w + lam₁ 0 * f₁ w) - ((1 - lam₂ 0) * f₀ w + lam₂ 0 * f₁ w) =
      (f₁ w - f₀ w) * (lam₁ 0 - lam₂ 0) := by ring
  have hnorm : |lam₁ 0 - lam₂ 0| = ‖lam₁ - lam₂‖ := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  rw [hdiff, abs_mul, hnorm]
  exact mul_le_mul_of_nonneg_right (hbd w) (norm_nonneg _)

/-- **Assumption 3.3 (regularity 2, Equation (6))**: $\gamma$-Lipschitz continuity
of the localized optimal value map $f^*(\cdot)$ on $[0, 1]^z$. -/
def IsOptValLipschitz (fStar : EuclideanSpace ℝ (Fin z) → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ lam₁ ∈ EuclideanSpace.unitCube z, ∀ lam₂ ∈ EuclideanSpace.unitCube z,
    |fStar lam₁ - fStar lam₂| ≤ γ * ‖lam₁ - lam₂‖

/-- Defining formula for `IsOptValLipschitz`. -/
theorem isOptValLipschitz_def (fStar : EuclideanSpace ℝ (Fin z) → ℝ) (γ : ℝ) :
    IsOptValLipschitz fStar γ =
      (0 < γ ∧ ∀ lam₁ ∈ EuclideanSpace.unitCube z, ∀ lam₂ ∈ EuclideanSpace.unitCube z,
        |fStar lam₁ - fStar lam₂| ≤ γ * ‖lam₁ - lam₂‖) := rfl

@[simp, grind =]
theorem isOptValLipschitz_iff {fStar : EuclideanSpace ℝ (Fin z) → ℝ} {γ : ℝ} :
    IsOptValLipschitz fStar γ ↔
      0 < γ ∧ ∀ lam₁ ∈ EuclideanSpace.unitCube z, ∀ lam₂ ∈ EuclideanSpace.unitCube z,
        |fStar lam₁ - fStar lam₂| ≤ γ * ‖lam₁ - lam₂‖ := Iff.rfl

end ParameterRegularity

section MetricAssumptions

variable {Ω E Ξ : Type*} {m : MeasurableSpace Ω} {z : ℕ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Assumption 3.4 ($L$-smoothness, Equation (7))**: $L > 0$ and for every
$\lambda \in [0, 1]^z$, $w \mapsto f(w, \lambda)$ has $L$-Lipschitz gradient
$w \mapsto \nabla_w f(w, \lambda)$ (`TauCeti.HasLipschitzGrad L`). -/
def HasParamLipschitzGrad (f : E → EuclideanSpace ℝ (Fin z) → ℝ)
    (gradF : E → EuclideanSpace ℝ (Fin z) → E) (L : ℝ) : Prop :=
  0 < L ∧ ∀ lam ∈ EuclideanSpace.unitCube z,
    TauCeti.HasLipschitzGrad L (fun w ↦ f w lam) (fun w ↦ gradF w lam)

/-- Defining formula for `HasParamLipschitzGrad`. -/
theorem hasParamLipschitzGrad_def (f : E → EuclideanSpace ℝ (Fin z) → ℝ)
    (gradF : E → EuclideanSpace ℝ (Fin z) → E) (L : ℝ) :
    HasParamLipschitzGrad f gradF L =
      (0 < L ∧ ∀ lam ∈ EuclideanSpace.unitCube z,
        TauCeti.HasLipschitzGrad L (fun w ↦ f w lam) (fun w ↦ gradF w lam)) := rfl

@[simp, grind =]
theorem hasParamLipschitzGrad_iff {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E} {L : ℝ} :
    HasParamLipschitzGrad f gradF L ↔
      0 < L ∧ ∀ lam ∈ EuclideanSpace.unitCube z,
        TauCeti.HasLipschitzGrad L (fun w ↦ f w lam) (fun w ↦ gradF w lam) := Iff.rfl

/-- Finite-sum producer for `HasParamLipschitzGrad`: if each component $f_j(\cdot, \lambda)$ of a
parametric finite-sum objective has $L$-Lipschitz gradient $\nabla_w f_j(\cdot, \lambda)$ on
$[0, 1]^z$ ($L > 0$), then the finite-sum objective satisfies `HasParamLipschitzGrad`. -/
theorem hasParamLipschitzGrad_finiteSumObj {N : ℕ} {L : ℝ}
    {f_j : Fin N → E → EuclideanSpace ℝ (Fin z) → ℝ}
    {grad_j : Fin N → E → EuclideanSpace ℝ (Fin z) → E} (hL : 0 < L)
    (hsmooth : ∀ j : Fin N, ∀ lam ∈ EuclideanSpace.unitCube z,
      TauCeti.HasLipschitzGrad L (fun w ↦ f_j j w lam) (fun w ↦ grad_j j w lam)) :
    HasParamLipschitzGrad
      (fun w lam ↦ TauCeti.finiteSumObj (fun j x ↦ f_j j x lam) w)
      (fun w lam ↦ TauCeti.finiteSumGrad (fun j x ↦ grad_j j x lam) w) L :=
  ⟨hL, fun lam hlam ↦ hasLipschitzGrad_finiteSumObj hL.le (fun j ↦ hsmooth j lam hlam)⟩

/-- **Assumption 3.5 (bounded gradient variance, Equations (8)–(9))**:
for every $w \in E$ and $\lambda \in [0, 1]^z$, the stochastic gradient estimator
$g(w, \xi, \lambda)$ is an unbiased estimator of $\nabla_w f(w, \lambda)$ with variance
$\mathbb{E}_\xi[\|g(w, \xi, \lambda) - \nabla_w f(w, \lambda)\|^2] \le \sigma^2$. -/
def HasBoundedGradVariance {mΞ : MeasurableSpace Ξ} (μ_ξ : Measure Ξ)
    (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E)
    (gradF : E → EuclideanSpace ℝ (Fin z) → E) (σSq : ℝ) : Prop :=
  0 ≤ σSq ∧ ∀ w : E, ∀ lam ∈ EuclideanSpace.unitCube z,
    Integrable (fun ξ ↦ g w ξ lam) μ_ξ ∧
      (∫ ξ, g w ξ lam ∂μ_ξ = gradF w lam) ∧
      Integrable (fun ξ ↦ ‖g w ξ lam - gradF w lam‖ ^ 2) μ_ξ ∧
      ∫ ξ, ‖g w ξ lam - gradF w lam‖ ^ 2 ∂μ_ξ ≤ σSq

/-- Defining formula for `HasBoundedGradVariance`. -/
theorem hasBoundedGradVariance_def {mΞ : MeasurableSpace Ξ} (μ_ξ : Measure Ξ)
    (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E)
    (gradF : E → EuclideanSpace ℝ (Fin z) → E) (σSq : ℝ) :
    HasBoundedGradVariance μ_ξ g gradF σSq =
      (0 ≤ σSq ∧ ∀ w : E, ∀ lam ∈ EuclideanSpace.unitCube z,
        Integrable (fun ξ ↦ g w ξ lam) μ_ξ ∧
          (∫ ξ, g w ξ lam ∂μ_ξ = gradF w lam) ∧
          Integrable (fun ξ ↦ ‖g w ξ lam - gradF w lam‖ ^ 2) μ_ξ ∧
          ∫ ξ, ‖g w ξ lam - gradF w lam‖ ^ 2 ∂μ_ξ ≤ σSq) := rfl

@[simp, grind =]
theorem hasBoundedGradVariance_iff {mΞ : MeasurableSpace Ξ} {μ_ξ : Measure Ξ}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E} {σSq : ℝ} :
    HasBoundedGradVariance μ_ξ g gradF σSq ↔
      0 ≤ σSq ∧ ∀ w : E, ∀ lam ∈ EuclideanSpace.unitCube z,
        Integrable (fun ξ ↦ g w ξ lam) μ_ξ ∧
          (∫ ξ, g w ξ lam ∂μ_ξ = gradF w lam) ∧
          Integrable (fun ξ ↦ ‖g w ξ lam - gradF w lam‖ ^ 2) μ_ξ ∧
          ∫ ξ, ‖g w ξ lam - gradF w lam‖ ^ 2 ∂μ_ξ ≤ σSq := Iff.rfl

/-- **Canonical ABC-condition producer for `HasBoundedGradVariance`**:
on any complete real Hilbert space $E$ and probability measure $\mu_\xi$, the canonical
`Optimization.IsStochasticGradABC` condition with $(A, B, C) = (0, 1, \sigma^2)$ across
$\lambda \in [0, 1]^z$ implies `HasBoundedGradVariance`. -/
theorem hasBoundedGradVariance_of_isStochasticGradABC [CompleteSpace E]
    {mΞ : MeasurableSpace Ξ} {μ_ξ : Measure Ξ} [IsProbabilityMeasure μ_ξ]
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (habc : ∀ lam ∈ EuclideanSpace.unitCube z,
      Optimization.IsStochasticGradABC (fun _ ↦ (0 : ℝ)) (fun w ↦ gradF w lam) 0 0 1 σSq
        (fun w ξ ↦ g w ξ lam) μ_ξ) :
    HasBoundedGradVariance μ_ξ g gradF σSq := by
  refine ⟨hσ, fun w lam hlam ↦ ?_⟩
  have h := habc lam hlam
  have hmem : MemLp (fun ξ ↦ g w ξ lam) 2 μ_ξ := h.memLp w
  have hint : Integrable (fun ξ ↦ g w ξ lam) μ_ξ := hmem.integrable one_le_two
  have hmean : ∫ ξ, g w ξ lam ∂μ_ξ = gradF w lam := h.integral_eq w
  have hdiff_mem : MemLp (fun ξ ↦ g w ξ lam - gradF w lam) 2 μ_ξ :=
    hmem.sub (memLp_const (gradF w lam))
  have hvar_int : Integrable (fun ξ ↦ ‖g w ξ lam - gradF w lam‖ ^ 2) μ_ξ :=
    hdiff_mem.integrable_norm_pow (by norm_num)
  have hdecomp := Optimization.integral_norm_sq_eq_norm_integral_sq_add_variance hmem
  rw [hmean] at hdecomp
  have hbd := h.integral_norm_sq_le w
  exact ⟨hint, hmean, hvar_int, by linarith⟩

/-- **Converse bridge into canonical `Optimization.IsStochasticGradABC`**:
on any complete real Hilbert space $E$ and probability measure $\mu_\xi$,
`HasBoundedGradVariance` implies `Optimization.IsStochasticGradABC` with
$(A, B, C) = (0, 1, \sigma^2)$ for every $\lambda \in [0, 1]^z$. -/
theorem isStochasticGradABC_of_hasBoundedGradVariance [CompleteSpace E]
    {mΞ : MeasurableSpace Ξ} {μ_ξ : Measure Ξ} [IsProbabilityMeasure μ_ξ]
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E} {σSq : ℝ}
    (hbv : HasBoundedGradVariance μ_ξ g gradF σSq)
    {lam : EuclideanSpace ℝ (Fin z)} (hlam : lam ∈ EuclideanSpace.unitCube z) :
    Optimization.IsStochasticGradABC (fun _ ↦ (0 : ℝ)) (fun w ↦ gradF w lam) 0 0 1 σSq
      (fun w ξ ↦ g w ξ lam) μ_ξ := by
  refine Optimization.isStochasticGradABC_iff.mpr
    ⟨le_rfl, zero_le_one, hbv.1, fun w ↦ ?_, fun w ↦ (hbv.2 w lam hlam).2.1, fun w ↦ ?_⟩
  · obtain ⟨hint, _, hvar_int, _⟩ := hbv.2 w lam hlam
    have herr_mem : MemLp (fun ξ ↦ g w ξ lam - gradF w lam) 2 μ_ξ :=
      (memLp_two_iff_integrable_sq_norm (hint.aestronglyMeasurable.sub
        aestronglyMeasurable_const)).mpr hvar_int
    have hpt : (fun ξ ↦ g w ξ lam) = fun ξ ↦ (g w ξ lam - gradF w lam) + gradF w lam := by
      ext ξ; abel
    rw [hpt]
    exact herr_mem.add (memLp_const _)
  · obtain ⟨hint, hmean, hvar_int, hvar_le⟩ := hbv.2 w lam hlam
    have herr_mem : MemLp (fun ξ ↦ g w ξ lam - gradF w lam) 2 μ_ξ :=
      (memLp_two_iff_integrable_sq_norm (hint.aestronglyMeasurable.sub
        aestronglyMeasurable_const)).mpr hvar_int
    have hmem : MemLp (fun ξ ↦ g w ξ lam) 2 μ_ξ := by
      have hpt : (fun ξ ↦ g w ξ lam) = fun ξ ↦ (g w ξ lam - gradF w lam) + gradF w lam := by
        ext ξ; abel
      rw [hpt]
      exact herr_mem.add (memLp_const _)
    have hdecomp := Optimization.integral_norm_sq_eq_norm_integral_sq_add_variance hmem
    rw [hmean] at hdecomp
    linarith

/-- **Exact-gradient producer for `HasBoundedGradVariance`**:
for any probability measure $\mu_\xi$ on any sample space $\Xi$ and any $\sigma^2 \ge 0$, the exact
gradient $g(w, \xi, \lambda) = \nabla_w f(w, \lambda)$ satisfies `HasBoundedGradVariance`. -/
theorem hasBoundedGradVariance_exact [CompleteSpace E] {mΞ : MeasurableSpace Ξ} (μ_ξ : Measure Ξ)
    [IsProbabilityMeasure μ_ξ] (gradF : E → EuclideanSpace ℝ (Fin z) → E)
    {σSq : ℝ} (hσ : 0 ≤ σSq) :
    HasBoundedGradVariance μ_ξ (fun w _ lam ↦ gradF w lam) gradF σSq := by
  refine ⟨hσ, fun w lam _ ↦ ⟨integrable_const _, ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [integral_const, probReal_univ, one_smul]
  · simp
  · simp [hσ]

/-- **Additive zero-mean $L^2$ noise producer for `HasBoundedGradVariance`**:
on any complete real Hilbert space $E$ with any probability measure $\mu_\xi$ on $E$ having zero
mean and second moment $\int \|\xi\|^2 \, d\mu_\xi \le \sigma^2$, the additive estimator
$g(w, \xi, \lambda) = \nabla_w f(w, \lambda) + \xi$ satisfies `HasBoundedGradVariance`. -/
theorem hasBoundedGradVariance_addNoise [CompleteSpace E] {mE : MeasurableSpace E} (μ_ξ : Measure E)
    [IsProbabilityMeasure μ_ξ] (gradF : E → EuclideanSpace ℝ (Fin z) → E) {σSq : ℝ}
    (hint : Integrable (fun ξ : E ↦ ξ) μ_ξ) (hmean : ∫ ξ, ξ ∂μ_ξ = 0)
    (hsq_int : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2) μ_ξ)
    (hvar : ∫ ξ : E, ‖ξ‖ ^ 2 ∂μ_ξ ≤ σSq) :
    HasBoundedGradVariance μ_ξ (fun w ξ lam ↦ gradF w lam + ξ) gradF σSq := by
  have hσ : 0 ≤ σSq := (integral_nonneg fun ξ ↦ sq_nonneg ‖ξ‖).trans hvar
  refine ⟨hσ, fun w lam _ ↦ ⟨(integrable_const _).add hint, ?_, ?_, ?_⟩⟩
  · dsimp only
    rw [integral_add (f := fun _ ↦ gradF w lam) (g := fun ξ ↦ ξ) (integrable_const _) hint,
      integral_const, probReal_univ, one_smul, hmean, add_zero]
  · simpa only [add_sub_cancel_left] using hsq_int
  · simpa only [add_sub_cancel_left] using hvar

/-- **Continuous Gaussian noise producer for `HasBoundedGradVariance`**:
for any real objective gradient $\nabla_w f : \mathbb{R} \times [0, 1]^z \to \mathbb{R}$ and any
variance parameter $v \in \mathbb{R}_{\ge 0}$, additive Gaussian noise
$\xi \sim \mathcal{N}(0, v)$ satisfies `HasBoundedGradVariance` with $\sigma^2 = v$. -/
theorem hasBoundedGradVariance_gaussianReal (gradF : ℝ → EuclideanSpace ℝ (Fin z) → ℝ)
    (v : NNReal) :
    HasBoundedGradVariance (ProbabilityTheory.gaussianReal 0 v)
      (fun w ξ lam ↦ gradF w lam + ξ) gradF (v : ℝ) := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  refine hasBoundedGradVariance_addNoise (ProbabilityTheory.gaussianReal 0 v) gradF
    (hmem.integrable one_le_two) ProbabilityTheory.integral_id_gaussianReal
    (hmem.integrable_norm_pow (by norm_num)) ?_
  have hsq : ∫ x : ℝ, ‖x‖ ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) =
      ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsq, TauCeti.Probability.integral_sq_gaussianReal 0 v]
  norm_num

/-- **Section 1 mini-batch subsampling producer for `HasBoundedGradVariance`**
(`iclr2021_conference.tex:112`):
on any complete real Hilbert space $E$, if a mini-batch sampling law $\mu_\xi$ on $\mathbb{R}^N$
is supported on mini-batch masks of size $M > 0$ (`IsMiniBatchMask M`) with uniform marginal
inclusion $\mathbb{E}[\xi_j] = M / N$, and the component gradient deviations from the full
finite-sum gradient are uniformly bounded by $C \ge 0$, then `miniBatchGrad` satisfies
`HasBoundedGradVariance` with $\sigma^2 = C^2$. -/
theorem hasBoundedGradVariance_miniBatchGrad [CompleteSpace E] {N M : ℕ} (hM : 0 < M)
    (μ_ξ : Measure (Fin N → ℝ)) [IsProbabilityMeasure μ_ξ]
    (grad_j : Fin N → E → EuclideanSpace ℝ (Fin z) → E) {C : ℝ}
    (hmask : ∀ᵐ ξ ∂μ_ξ, IsMiniBatchMask M ξ)
    (hmean : ∀ j : Fin N, ∫ ξ, ξ j ∂μ_ξ = (M : ℝ) / (N : ℝ))
    (hdev : ∀ j : Fin N, ∀ w : E, ∀ lam ∈ EuclideanSpace.unitCube z,
      ‖grad_j j w lam - TauCeti.finiteSumGrad (fun k x ↦ grad_j k x lam) w‖ ≤ C) :
    HasBoundedGradVariance μ_ξ
      (fun w ξ lam ↦ miniBatchGrad (fun j x ↦ grad_j j x lam) M w ξ)
      (fun w lam ↦ TauCeti.finiteSumGrad (fun j x ↦ grad_j j x lam) w) (C ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcoord_int : ∀ j : Fin N, Integrable (fun ξ : Fin N → ℝ ↦ ξ j) μ_ξ := fun j ↦ by
    refine Integrable.of_bound (measurable_pi_apply j).aestronglyMeasurable 1 ?_
    filter_upwards [hmask] with ξ hξ
    rcases hξ.1 j with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨sq_nonneg C, fun w lam hlam ↦ ?_⟩
  let g_j : Fin N → E → E := fun j x ↦ grad_j j x lam
  have hsum_int : Integrable (fun ξ : Fin N → ℝ ↦ ∑ j : Fin N, ξ j • g_j j w) μ_ξ := by
    have haux : ∀ s : Finset (Fin N), Integrable (fun ξ : Fin N → ℝ ↦ ∑ j ∈ s, ξ j • g_j j w)
        μ_ξ := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        exact ((hcoord_int a).smul_const (g_j a w)).add ih
    exact haux Finset.univ
  have hg_int : Integrable (fun ξ ↦ miniBatchGrad g_j M w ξ) μ_ξ := by
    simp only [miniBatchGrad_apply]
    exact hsum_int.smul (M : ℝ)⁻¹
  have hg_mean : ∫ ξ, miniBatchGrad g_j M w ξ ∂μ_ξ = TauCeti.finiteSumGrad g_j w :=
    miniBatchGrad_unbiased μ_ξ hM g_j w id hcoord_int hmean
  have herr_aesm :
      AEStronglyMeasurable (fun ξ ↦ ‖miniBatchGrad g_j M w ξ - TauCeti.finiteSumGrad g_j w‖ ^ 2)
        μ_ξ :=
    (continuous_pow 2).comp_aestronglyMeasurable
      (hg_int.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
  have hpt_bd : ∀ᵐ ξ ∂μ_ξ, ‖miniBatchGrad g_j M w ξ - TauCeti.finiteSumGrad g_j w‖ ≤ C := by
    filter_upwards [hmask] with ξ hξ
    have hdiff : miniBatchGrad g_j M w ξ - TauCeti.finiteSumGrad g_j w =
        (M : ℝ)⁻¹ • ∑ j : Fin N, ξ j • (g_j j w - TauCeti.finiteSumGrad g_j w) := by
      simp only [miniBatchGrad_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hξ.2,
        smul_sub, inv_smul_smul₀ hM_pos.ne']
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    have hsum_le : ‖∑ j : Fin N, ξ j • (g_j j w - TauCeti.finiteSumGrad g_j w)‖ ≤
        ∑ j : Fin N, ξ j * C := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hξ_nn : 0 ≤ ξ j := by rcases hξ.1 j with h0 | h1 <;> linarith
      rw [norm_smul, Real.norm_of_nonneg hξ_nn]
      exact mul_le_mul_of_nonneg_left (hdev j w lam hlam) hξ_nn
    calc (M : ℝ)⁻¹ * ‖∑ j : Fin N, ξ j • (g_j j w - TauCeti.finiteSumGrad g_j w)‖
        ≤ (M : ℝ)⁻¹ * ∑ j : Fin N, ξ j * C :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hM_pos.le)
      _ = (M : ℝ)⁻¹ * ((∑ j : Fin N, ξ j) * C) := by rw [Finset.sum_mul]
      _ = (M : ℝ)⁻¹ * ((M : ℝ) * C) := by rw [hξ.2]
      _ = C := inv_mul_cancel_left₀ hM_pos.ne' C
  have hsq_bd : ∀ᵐ ξ ∂μ_ξ,
      ‖‖miniBatchGrad g_j M w ξ - TauCeti.finiteSumGrad g_j w‖ ^ 2‖ ≤ C ^ 2 := by
    filter_upwards [hpt_bd] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hξ 2
  have hsq_int :
      Integrable (fun ξ ↦ ‖miniBatchGrad g_j M w ξ - TauCeti.finiteSumGrad g_j w‖ ^ 2) μ_ξ :=
    Integrable.of_bound herr_aesm (C ^ 2) hsq_bd
  have hsq_le : ∫ ξ, ‖miniBatchGrad g_j M w ξ - TauCeti.finiteSumGrad g_j w‖ ^ 2 ∂μ_ξ ≤ C ^ 2 := by
    calc ∫ ξ, ‖miniBatchGrad g_j M w ξ - TauCeti.finiteSumGrad g_j w‖ ^ 2 ∂μ_ξ
        ≤ ∫ _ : Fin N → ℝ, C ^ 2 ∂μ_ξ :=
          integral_mono_ae hsq_int (integrable_const _) (by
            filter_upwards [hpt_bd] with ξ hξ
            exact pow_le_pow_left₀ (norm_nonneg _) hξ 2)
      _ = C ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  exact ⟨hg_int, hg_mean, hsq_int, hsq_le⟩

/-- **Assumption 3.5 (bounded variance — step expectation form, Equations (8)–(9))**:
at an SGD step from random iterate $w : \Omega \to E$ with noise $\xi : \Omega \to \Xi$ and
parameter $\lambda$, the iterated expectation law (Appendices D and E,
`iclr2021_conference.tex:613-615, 654-656`) gives unbiased inner product expectation
$\mathbb{E}[\langle \nabla_w f(w, \lambda), g(w, \xi, \lambda) \rangle] =
\mathbb{E}[\|\nabla_w f(w, \lambda)\|^2]$ and second-moment bound
$\mathbb{E}[\|g(w, \xi, \lambda)\|^2] \le \mathbb{E}[\|\nabla_w f(w, \lambda)\|^2] + \sigma^2$. -/
def HasStepBoundedVariance (P : Measure Ω)
    (f : E → EuclideanSpace ℝ (Fin z) → ℝ) (gradF : E → EuclideanSpace ℝ (Fin z) → E)
    (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) (w : Ω → E) (ξ : Ω → Ξ) (σSq : ℝ) : Prop :=
  0 ≤ σSq ∧
    Integrable (fun ω ↦ f (w ω) lam) P ∧
    Integrable (fun ω ↦ f (sgdStep g α lam (w ω) (ξ ω)) lam) P ∧
    Integrable (fun ω ↦ ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam⟫) P ∧
    Integrable (fun ω ↦ ‖gradF (w ω) lam‖ ^ 2) P ∧
    Integrable (fun ω ↦ ‖g (w ω) (ξ ω) lam‖ ^ 2) P ∧
    (∫ ω, ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam⟫ ∂P = ∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) ∧
    ∫ ω, ‖g (w ω) (ξ ω) lam‖ ^ 2 ∂P ≤ (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) + σSq

/-- Defining formula for `HasStepBoundedVariance`. -/
theorem hasStepBoundedVariance_def (P : Measure Ω)
    (f : E → EuclideanSpace ℝ (Fin z) → ℝ) (gradF : E → EuclideanSpace ℝ (Fin z) → E)
    (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) (w : Ω → E) (ξ : Ω → Ξ) (σSq : ℝ) :
    HasStepBoundedVariance P f gradF g α lam w ξ σSq =
      (0 ≤ σSq ∧
        Integrable (fun ω ↦ f (w ω) lam) P ∧
        Integrable (fun ω ↦ f (sgdStep g α lam (w ω) (ξ ω)) lam) P ∧
        Integrable (fun ω ↦ ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam⟫) P ∧
        Integrable (fun ω ↦ ‖gradF (w ω) lam‖ ^ 2) P ∧
        Integrable (fun ω ↦ ‖g (w ω) (ξ ω) lam‖ ^ 2) P ∧
        (∫ ω, ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam⟫ ∂P = ∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) ∧
        ∫ ω, ‖g (w ω) (ξ ω) lam‖ ^ 2 ∂P ≤ (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) + σSq) := rfl

@[simp, grind =]
theorem hasStepBoundedVariance_iff {P : Measure Ω}
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} {α : ℝ}
    {lam : EuclideanSpace ℝ (Fin z)} {w : Ω → E} {ξ : Ω → Ξ} {σSq : ℝ} :
    HasStepBoundedVariance P f gradF g α lam w ξ σSq ↔
      0 ≤ σSq ∧
        Integrable (fun ω ↦ f (w ω) lam) P ∧
        Integrable (fun ω ↦ f (sgdStep g α lam (w ω) (ξ ω)) lam) P ∧
        Integrable (fun ω ↦ ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam⟫) P ∧
        Integrable (fun ω ↦ ‖gradF (w ω) lam‖ ^ 2) P ∧
        Integrable (fun ω ↦ ‖g (w ω) (ξ ω) lam‖ ^ 2) P ∧
        (∫ ω, ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam⟫ ∂P = ∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) ∧
        ∫ ω, ‖g (w ω) (ξ ω) lam‖ ^ 2 ∂P ≤ (∫ ω, ‖gradF (w ω) lam‖ ^ 2 ∂P) + σSq := Iff.rfl

/-- Under `TauCeti.HasLipschitzGrad L W gradW` on a finite measure space, if $X \in L^2(P)$, then
$\nabla W(X) \in L^2(P)$. -/
theorem memLp_grad_of_hasLipschitzGrad {P : Measure Ω} [IsFiniteMeasure P]
    {L : ℝ} {W : E → ℝ} {gradW : E → E} (hW : TauCeti.HasLipschitzGrad L W gradW)
    {X : Ω → E} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ gradW (X ω)) 2 P := by
  have hbd : MemLp (fun ω ↦ ‖gradW 0‖ + L * ‖X ω‖) 2 P :=
    (memLp_const ‖gradW 0‖).add (hX.norm.const_mul L)
  refine hbd.mono' (hW.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := hW.lipschitz (X ω) 0; rw [sub_zero] at hlip
  linarith [norm_le_insert' (gradW (X ω)) (gradW 0)]

/-- Under `TauCeti.HasLipschitzGrad L W gradW` on a finite measure space, if $X \in L^2(P)$, then
$W(X) \in L^1(P)$. -/
theorem integrable_of_hasLipschitzGrad {P : Measure Ω} [IsFiniteMeasure P]
    {L : ℝ} {W : E → ℝ} {gradW : E → E} (hW : TauCeti.HasLipschitzGrad L W gradW)
    {X : Ω → E} (hX : MemLp X 2 P) :
    Integrable (fun ω ↦ W (X ω)) P := by
  have hdom : Integrable (fun ω ↦ |W 0| + ‖gradW 0‖ * ‖X ω‖ + (L / 2) * ‖X ω‖ ^ 2) P :=
    ((integrable_const |W 0|).add ((hX.integrable one_le_two).norm.const_mul ‖gradW 0‖)).add
      ((hX.integrable_norm_pow (by norm_num)).const_mul (L / 2))
  refine hdom.mono' (hW.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hW.abs_sub_sub_inner_le 0 (X ω); rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (gradW 0) (X ω)
  have h1 : |W (X ω)| ≤ |W (X ω) - W 0 - ⟪gradW 0, X ω⟫| + |W 0 + ⟪gradW 0, X ω⟫| := by
    simpa only [sub_add_add_cancel, sub_add_cancel] using
      abs_add_le (W (X ω) - W 0 - ⟪gradW 0, X ω⟫) (W 0 + ⟪gradW 0, X ω⟫)
  linarith [abs_add_le (W 0) ⟪gradW 0, X ω⟫]

/-- General orthogonality-and-variance derivation of `HasStepBoundedVariance`:
under $L$-smoothness of $w \mapsto f(w, \lambda)$, if $w \in L^2(P)$, $g(w, \xi, \lambda) \in
L^2(P)$, $\mathbb{E}[\langle \nabla_w f(w, \lambda), g(w, \xi, \lambda) - \nabla_w f(w, \lambda)
\rangle] = 0$, and $\mathbb{E}[\|g(w, \xi, \lambda) - \nabla_w f(w, \lambda)\|^2] \le \sigma^2$,
then `HasStepBoundedVariance` holds. -/
theorem hasStepBoundedVariance_of_zero_inner_error {P : Measure Ω} [IsFiniteMeasure P]
    {L σSq : ℝ} {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} (α : ℝ)
    {lam : EuclideanSpace ℝ (Fin z)}
    (hsmooth : TauCeti.HasLipschitzGrad L (fun x ↦ f x lam) (fun x ↦ gradF x lam))
    {w : Ω → E} {ξ : Ω → Ξ} (hw_L2 : MemLp w 2 P)
    (hg_L2 : MemLp (fun ω ↦ g (w ω) (ξ ω) lam) 2 P) (hσ : 0 ≤ σSq)
    (hint_ge_zero :
      ∫ ω, ⟪gradF (w ω) lam, g (w ω) (ξ ω) lam - gradF (w ω) lam⟫ ∂P = 0)
    (hvar : ∫ ω, ‖g (w ω) (ξ ω) lam - gradF (w ω) lam‖ ^ 2 ∂P ≤ σSq) :
    HasStepBoundedVariance P f gradF g α lam w ξ σSq := by
  let gradW : Ω → E := fun ω ↦ gradF (w ω) lam
  let gW : Ω → E := fun ω ↦ g (w ω) (ξ ω) lam
  let eW : Ω → E := fun ω ↦ gW ω - gradW ω
  have hgrad_L2 : MemLp gradW 2 P := memLp_grad_of_hasLipschitzGrad hsmooth hw_L2
  have he_L2 : MemLp eW 2 P := hg_L2.sub hgrad_L2
  have hw1_L2 : MemLp (fun ω ↦ sgdStep g α lam (w ω) (ξ ω)) 2 P :=
    hw_L2.sub (hg_L2.const_smul α)
  have hf_int : Integrable (fun ω ↦ f (w ω) lam) P := integrable_of_hasLipschitzGrad hsmooth hw_L2
  have hf1_int : Integrable (fun ω ↦ f (sgdStep g α lam (w ω) (ξ ω)) lam) P :=
    integrable_of_hasLipschitzGrad hsmooth hw1_L2
  have hgg_int : Integrable (fun ω ↦ ⟪gradW ω, gW ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 hg_L2)
  have hge_int : Integrable (fun ω ↦ ⟪gradW ω, eW ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 he_L2)
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gradW ω‖ ^ 2) P :=
    hgrad_L2.integrable_norm_pow (by norm_num)
  have hg_sq_int : Integrable (fun ω ↦ ‖gW ω‖ ^ 2) P :=
    hg_L2.integrable_norm_pow (by norm_num)
  have he_sq_int : Integrable (fun ω ↦ ‖eW ω‖ ^ 2) P :=
    he_L2.integrable_norm_pow (by norm_num)
  have hinner_eq : ∫ ω, ⟪gradW ω, gW ω⟫ ∂P = ∫ ω, ‖gradW ω‖ ^ 2 ∂P := by
    have hpt : (fun ω ↦ ⟪gradW ω, gW ω⟫) =
        (fun ω ↦ ‖gradW ω‖ ^ 2 + ⟪gradW ω, eW ω⟫) := by
      ext ω
      dsimp only [eW]
      rw [inner_sub_right, real_inner_self_eq_norm_sq, add_sub_cancel]
    rw [hpt, integral_add hgrad_sq_int hge_int, hint_ge_zero, add_zero]
  have hnorm_sq_le : ∫ ω, ‖gW ω‖ ^ 2 ∂P ≤ (∫ ω, ‖gradW ω‖ ^ 2 ∂P) + σSq := by
    have hpt : (fun ω ↦ ‖gW ω‖ ^ 2) =
        (fun ω ↦ (‖gradW ω‖ ^ 2 + 2 * ⟪gradW ω, eW ω⟫) + ‖eW ω‖ ^ 2) := by
      ext ω
      have hsum : gW ω = gradW ω + eW ω := by dsimp only [eW]; abel
      rw [hsum, norm_add_sq_real]
    rw [hpt, integral_add (f := fun ω ↦ ‖gradW ω‖ ^ 2 + 2 * ⟪gradW ω, eW ω⟫)
        (g := fun ω ↦ ‖eW ω‖ ^ 2) (hgrad_sq_int.add (hge_int.const_mul 2)) he_sq_int,
      integral_add (f := fun ω ↦ ‖gradW ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪gradW ω, eW ω⟫)
        hgrad_sq_int (hge_int.const_mul 2),
      integral_const_mul, hint_ge_zero, mul_zero, add_zero]
    linarith
  exact ⟨hσ, hf_int, hf1_int, hgg_int, hgrad_sq_int, hg_sq_int, hinner_eq, hnorm_sq_le⟩

/-- **Law of Iterated Expectations bridge (`iclr2021_conference.tex:613-615, 654-656`)**:
if $w$ is $m_0$-strongly measurable in $L^2(P)$ for a sub-$\sigma$-algebra $m_0 \le m$,
$g(w, \xi, \lambda) \in L^2(P)$ is conditionally unbiased given $m_0$
($P[g(w, \xi, \lambda) - \nabla_w f(w, \lambda) \mid m_0] = 0$ a.e.), and
$\mathbb{E}[\|g(w, \xi, \lambda) - \nabla_w f(w, \lambda)\|^2] \le \sigma^2$, then
`HasStepBoundedVariance` holds. -/
theorem hasStepBoundedVariance_of_condExp [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ m)
    {L σSq : ℝ} {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {g : E → Ξ → EuclideanSpace ℝ (Fin z) → E} (α : ℝ)
    {lam : EuclideanSpace ℝ (Fin z)}
    (hsmooth : TauCeti.HasLipschitzGrad L (fun x ↦ f x lam) (fun x ↦ gradF x lam))
    {w : Ω → E} {ξ : Ω → Ξ}
    (hw_meas : StronglyMeasurable[m₀] w) (hw_L2 : MemLp w 2 P)
    (hg_L2 : MemLp (fun ω ↦ g (w ω) (ξ ω) lam) 2 P)
    (hσ : 0 ≤ σSq)
    (hunbiased : P[fun ω ↦ g (w ω) (ξ ω) lam - gradF (w ω) lam | m₀] =ᵐ[P] 0)
    (hvar : ∫ ω, ‖g (w ω) (ξ ω) lam - gradF (w ω) lam‖ ^ 2 ∂P ≤ σSq) :
    HasStepBoundedVariance P f gradF g α lam w ξ σSq := by
  let gradW : Ω → E := fun ω ↦ gradF (w ω) lam
  let eW : Ω → E := fun ω ↦ g (w ω) (ξ ω) lam - gradW ω
  have hgrad_L2 : MemLp gradW 2 P := memLp_grad_of_hasLipschitzGrad hsmooth hw_L2
  have he_L2 : MemLp eW 2 P := hg_L2.sub hgrad_L2
  have hge_int : Integrable (fun ω ↦ ⟪gradW ω, eW ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 he_L2)
  have hgrad_meas : StronglyMeasurable[m₀] gradW :=
    hsmooth.continuous_grad.comp_stronglyMeasurable hw_meas
  have hpull : P[fun ω ↦ ⟪gradW ω, eW ω⟫ | m₀] =ᵐ[P] fun ω ↦ ⟪gradW ω, P[eW | m₀] ω⟫ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hgrad_meas hge_int
      (he_L2.integrable one_le_two)
  have hcond_zero : P[fun ω ↦ ⟪gradW ω, eW ω⟫ | m₀] =ᵐ[P] 0 := by
    filter_upwards [hpull, hunbiased] with ω hp hz
    simp only [Pi.zero_apply] at hz ⊢
    rw [hp, hz, inner_zero_right]
  have hint_ge_zero : ∫ ω, ⟪gradW ω, eW ω⟫ ∂P = 0 := by
    calc ∫ ω, ⟪gradW ω, eW ω⟫ ∂P
        = ∫ ω, P[fun ω ↦ ⟪gradW ω, eW ω⟫ | m₀] ω ∂P := (integral_condExp hm₀).symm
      _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae hcond_zero
      _ = 0 := integral_zero _ _
  exact hasStepBoundedVariance_of_zero_inner_error α hsmooth hw_L2 hg_L2 hσ
    hint_ge_zero hvar

/-- Deterministic special case of `HasStepBoundedVariance`: when $\Omega$ is equipped with any
probability measure $P$, $w$ is constant across $\Omega$, and the gradient estimator is exact
($g(w, \xi, \lambda) = \nabla_w f(w, \lambda)$), `HasStepBoundedVariance` holds for every
$\sigma^2 \ge 0$. -/
theorem hasStepBoundedVariance_of_const_exact {P : Measure Ω} [IsProbabilityMeasure P]
    (f : E → EuclideanSpace ℝ (Fin z) → ℝ) (gradF : E → EuclideanSpace ℝ (Fin z) → E)
    (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) (w₀ : E) (ξ : Ω → Ξ) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hexact : ∀ ω : Ω, g w₀ (ξ ω) lam = gradF w₀ lam) :
    HasStepBoundedVariance P f gradF g α lam (fun _ ↦ w₀) ξ σSq := by
  have hstep : (fun ω ↦ f (sgdStep g α lam w₀ (ξ ω)) lam) =
      fun _ ↦ f (w₀ - α • gradF w₀ lam) lam := by
    ext ω; simp [sgdStep_apply, hexact ω]
  have hinner : (fun ω ↦ ⟪gradF w₀ lam, g w₀ (ξ ω) lam⟫) =
      fun _ ↦ ‖gradF w₀ lam‖ ^ 2 := by
    ext ω; rw [hexact ω, real_inner_self_eq_norm_sq]
  have hnorm : (fun ω ↦ ‖g w₀ (ξ ω) lam‖ ^ 2) = fun _ ↦ ‖gradF w₀ lam‖ ^ 2 := by
    ext ω; rw [hexact ω]
  refine ⟨hσ, integrable_const _, ?_, ?_, integrable_const _, ?_, ?_, ?_⟩
  · rw [hstep]; exact integrable_const _
  · rw [hinner]; exact integrable_const _
  · rw [hnorm]; exact integrable_const _
  · rw [hinner]
  · rw [hnorm]; linarith

end MetricAssumptions

section ExpectedGapSection

variable {Ω E : Type*} {m : MeasurableSpace Ω} {z : ℕ}

/-- Expected optimality gap $\phi_v(\lambda) \coloneqq \mathbb{E}_v[f(v, \lambda)] - f^*(\lambda)$
(Section 3.3, `iclr2021_conference.tex:312`). -/
def expectedGap (P : Measure Ω) (f : E → EuclideanSpace ℝ (Fin z) → ℝ)
    (fStar : EuclideanSpace ℝ (Fin z) → ℝ) (v : Ω → E)
    (lam : EuclideanSpace ℝ (Fin z)) : ℝ :=
  (∫ ω, f (v ω) lam ∂P) - fStar lam

/-- Defining formula for `expectedGap`. -/
theorem expectedGap_def (P : Measure Ω) (f : E → EuclideanSpace ℝ (Fin z) → ℝ)
    (fStar : EuclideanSpace ℝ (Fin z) → ℝ) (v : Ω → E)
    (lam : EuclideanSpace ℝ (Fin z)) :
    expectedGap P f fStar v lam = (∫ ω, f (v ω) lam ∂P) - fStar lam := rfl

@[simp, grind =]
theorem expectedGap_apply (P : Measure Ω) (f : E → EuclideanSpace ℝ (Fin z) → ℝ)
    (fStar : EuclideanSpace ℝ (Fin z) → ℝ) (v : Ω → E)
    (lam : EuclideanSpace ℝ (Fin z)) :
    expectedGap P f fStar v lam = (∫ ω, f (v ω) lam ∂P) - fStar lam := rfl

/-- For a deterministic (constant) random vector $v(\omega) = w_0$ under a probability measure $P$,
$\phi_v(\lambda) = f(w_0, \lambda) - f^*(\lambda)$. -/
theorem expectedGap_const {P : Measure Ω} [IsProbabilityMeasure P]
    (f : E → EuclideanSpace ℝ (Fin z) → ℝ) (fStar : EuclideanSpace ℝ (Fin z) → ℝ)
    (w₀ : E) (lam : EuclideanSpace ℝ (Fin z)) :
    expectedGap P f fStar (fun _ ↦ w₀) lam = f w₀ lam - fStar lam := by
  simp [expectedGap]

end ExpectedGapSection

section ExpectedPLSection

variable {Ω E : Type*} {m : MeasurableSpace Ω} {z : ℕ} [Norm E]

/-- **Assumption 3.6 (expected PL condition, Equation (10))**:
$\mu > 0$, $B > \frac{\sigma^2}{2\mu}$, and whenever
$\mathrm{E}[f(v, \lambda)] - f^*(\lambda) \le B$,
$\mathrm{E}[\|\nabla_w f(v, \lambda)\|^2] \ge 2\mu (\mathrm{E}[f(v, \lambda)] - f^*(\lambda))$. -/
def HasExpectedPL (P : Measure Ω) (f : E → EuclideanSpace ℝ (Fin z) → ℝ)
    (gradF : E → EuclideanSpace ℝ (Fin z) → E) (fStar : EuclideanSpace ℝ (Fin z) → ℝ)
    (B μ σSq : ℝ) (v : Ω → E) (lam : EuclideanSpace ℝ (Fin z)) : Prop :=
  0 < μ ∧ σSq / (2 * μ) < B ∧
    (expectedGap P f fStar v lam ≤ B →
      2 * μ * expectedGap P f fStar v lam ≤ ∫ ω, ‖gradF (v ω) lam‖ ^ 2 ∂P)

/-- Defining formula for `HasExpectedPL`. -/
theorem hasExpectedPL_def (P : Measure Ω) (f : E → EuclideanSpace ℝ (Fin z) → ℝ)
    (gradF : E → EuclideanSpace ℝ (Fin z) → E) (fStar : EuclideanSpace ℝ (Fin z) → ℝ)
    (B μ σSq : ℝ) (v : Ω → E) (lam : EuclideanSpace ℝ (Fin z)) :
    HasExpectedPL P f gradF fStar B μ σSq v lam =
      (0 < μ ∧ σSq / (2 * μ) < B ∧
        (expectedGap P f fStar v lam ≤ B →
          2 * μ * expectedGap P f fStar v lam ≤ ∫ ω, ‖gradF (v ω) lam‖ ^ 2 ∂P)) := rfl

@[simp, grind =]
theorem hasExpectedPL_iff {P : Measure Ω} {f : E → EuclideanSpace ℝ (Fin z) → ℝ}
    {gradF : E → EuclideanSpace ℝ (Fin z) → E} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {B μ σSq : ℝ} {v : Ω → E} {lam : EuclideanSpace ℝ (Fin z)} :
    HasExpectedPL P f gradF fStar B μ σSq v lam ↔
      0 < μ ∧ σSq / (2 * μ) < B ∧
        (expectedGap P f fStar v lam ≤ B →
          2 * μ * expectedGap P f fStar v lam ≤ ∫ ω, ‖gradF (v ω) lam‖ ^ 2 ∂P) := Iff.rfl

end ExpectedPLSection

end Assumptions

end Papers.arxiv_2011_10298

end
