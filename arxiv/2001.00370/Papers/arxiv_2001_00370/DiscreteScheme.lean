module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Miguel de Oliveira Vilaca, Bryan
   Gomez-Vargas, Sarvesh Kumar, Ricardo Ruiz-Baier, Nitesh Verma, "Stability analysis for a new
   model of multispecies convection-diffusion-reaction in poroelastic tissue", arXiv:2001.00370,
   https://arxiv.org/abs/2001.00370, DOI: https://doi.org/10.1016/j.apm.2020.04.014. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.NumericalAnalysis.FiniteElement.CoupledGalerkin
public import Papers.arxiv_2001_00370.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Discrete Mixed Finite Element Variational Formulation and Coercivity

Formalizes the time-discrete mixed finite element variational formulation of Section 3 of
De Oliveira Vilaca, Gomez-Vargas, Kumar, Ruiz-Baier, and Verma (`arXiv:2001.00370`): the
implicit centred-difference / backward-Euler coupled poroelastic-chemical step, its coupled
block bilinear form via `ContinuousLinearMap.coupledBlockForm`, strict coercivity of both the
three-field poroelastic block and the chemical species blocks, and well-posedness (existence and
uniqueness) of a single discrete time step via Lax–Milgram.

## Main declarations

* `DiscretePoroelasticStep`, `DiscreteSpeciesStep`, `DiscreteCoupledStep`: the five coupled
  discrete variational equations using `Elasticity.backwardDiff1` and
  `Elasticity.backwardDiff2`.
* `poroelasticFluidTotalForm`, `poroelasticBlockForm`, `poroelasticRhsFunctional`,
  `poroelasticBlockForm_eq_iff_step`.
* `poroelasticFluidTotalForm_coercive_bound`, `isCoercive_poroelasticBlockForm`,
  `speciesStepForm`, `isCoercive_speciesStepForm`, `existsUnique_discreteCoupledStep`.

## Source correspondence

- `z-for-arxiv.tex`, Section 3 (`sec:FE`, lines 768–797):
  discrete variational equations `(3.1)`–`(3.5)` (`weak-u-h` through `weak-w2-h`) and bilinear
  forms and linear functionals `(3.6)` (`eq:forms`).

## Formalization Notes

None for the variational equations `(3.1)`–`(3.6)` themselves; typographical discrepancies in
the subsequent basis-expanded matrix assembly (lines 804–852) are formalized and refuted in
`DiscreteMatrix.lean` and `DiscreteWitness.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00370

open ContinuousLinearMap Elasticity
open scoped InnerProductSpace

/-! ### 1. Time-Discrete Mixed Variational Formulation -/

section DiscreteVariational

variable {V Q Z W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (V_h : Submodule ℝ V) (Q_h : Submodule ℝ Q) (Z_h : Submodule ℝ Z)
  (W_h : Submodule ℝ W)
  (m₁ a₁ : V →L[ℝ] V →L[ℝ] ℝ) (b₁ : V →L[ℝ] Z →L[ℝ] ℝ)
  (m₂ a₂ : Q →L[ℝ] Q →L[ℝ] ℝ) (b₂ : Q →L[ℝ] Z →L[ℝ] ℝ)
  (a₃ : Z →L[ℝ] Z →L[ℝ] ℝ) (m₄ a₄ a₅ : W →L[ℝ] W →L[ℝ] ℝ)
  (F : V →L[ℝ] ℝ) (G : Q →L[ℝ] ℝ) (J₁ J₂ : W →L[ℝ] ℝ) (Δt c₀ α lam : ℝ)

/-- Three-field discrete poroelastic variational step with implicit centred second difference
for displacement inertia and backward Euler first differences for fluid pressure and total
pressure. -/
def DiscretePoroelasticStep
    (uPrev uCurr uNext : V) (pCurr pNext : Q) (ψCurr ψNext : Z) : Prop :=
  (∀ v ∈ V_h,
    m₁ (backwardDiff2 Δt uNext uCurr uPrev) v + a₁ uNext v + b₁ v ψNext = F v) ∧
  (∀ q ∈ Q_h,
    (c₀ + α ^ 2 / lam) * m₂ (backwardDiff1 Δt pNext pCurr) q + a₂ pNext q -
      b₂ q (backwardDiff1 Δt ψNext ψCurr) = G q) ∧
  (∀ φ ∈ Z_h, b₁ uNext φ + b₂ pNext φ - a₃ ψNext φ = 0)

/-- Definitional unfolding of `DiscretePoroelasticStep`. -/
theorem discretePoroelasticStep_def
    (uPrev uCurr uNext : V) (pCurr pNext : Q) (ψCurr ψNext : Z) :
    DiscretePoroelasticStep V_h Q_h Z_h m₁ a₁ b₁ m₂ a₂ b₂ a₃ F G Δt c₀ α lam
      uPrev uCurr uNext pCurr pNext ψCurr ψNext =
    ((∀ v ∈ V_h,
      m₁ (backwardDiff2 Δt uNext uCurr uPrev) v + a₁ uNext v + b₁ v ψNext = F v) ∧
    (∀ q ∈ Q_h,
      (c₀ + α ^ 2 / lam) * m₂ (backwardDiff1 Δt pNext pCurr) q + a₂ pNext q -
        b₂ q (backwardDiff1 Δt ψNext ψCurr) = G q) ∧
    (∀ φ ∈ Z_h, b₁ uNext φ + b₂ pNext φ - a₃ ψNext φ = 0)) := by rfl

/-- Backward-Euler discrete variational step for the two diffusing chemical species. -/
def DiscreteSpeciesStep (w₁Curr w₁Next w₂Curr w₂Next : W) : Prop :=
  (∀ s₁ ∈ W_h, m₄ (backwardDiff1 Δt w₁Next w₁Curr) s₁ + a₄ w₁Next s₁ = J₁ s₁) ∧
  (∀ s₂ ∈ W_h, m₄ (backwardDiff1 Δt w₂Next w₂Curr) s₂ + a₅ w₂Next s₂ = J₂ s₂)

/-- Definitional unfolding of `DiscreteSpeciesStep`. -/
theorem discreteSpeciesStep_def (w₁Curr w₁Next w₂Curr w₂Next : W) :
    DiscreteSpeciesStep W_h m₄ a₄ a₅ J₁ J₂ Δt w₁Curr w₁Next w₂Curr w₂Next =
    ((∀ s₁ ∈ W_h, m₄ (backwardDiff1 Δt w₁Next w₁Curr) s₁ + a₄ w₁Next s₁ = J₁ s₁) ∧
    (∀ s₂ ∈ W_h, m₄ (backwardDiff1 Δt w₂Next w₂Curr) s₂ + a₅ w₂Next s₂ = J₂ s₂)) := by rfl

/-- Full five-equation coupled poroelastic-chemical discrete variational step. -/
def DiscreteCoupledStep
    (uPrev uCurr uNext : V) (pCurr pNext : Q) (ψCurr ψNext : Z)
    (w₁Curr w₁Next w₂Curr w₂Next : W) : Prop :=
  DiscretePoroelasticStep V_h Q_h Z_h m₁ a₁ b₁ m₂ a₂ b₂ a₃ F G Δt c₀ α lam
      uPrev uCurr uNext pCurr pNext ψCurr ψNext ∧
    DiscreteSpeciesStep W_h m₄ a₄ a₅ J₁ J₂ Δt w₁Curr w₁Next w₂Curr w₂Next

/-- Definitional unfolding of `DiscreteCoupledStep`. -/
theorem discreteCoupledStep_def
    (uPrev uCurr uNext : V) (pCurr pNext : Q) (ψCurr ψNext : Z)
    (w₁Curr w₁Next w₂Curr w₂Next : W) :
    DiscreteCoupledStep V_h Q_h Z_h W_h m₁ a₁ b₁ m₂ a₂ b₂ a₃ m₄ a₄ a₅ F G J₁ J₂ Δt c₀ α lam
      uPrev uCurr uNext pCurr pNext ψCurr ψNext w₁Curr w₁Next w₂Curr w₂Next =
    (DiscretePoroelasticStep V_h Q_h Z_h m₁ a₁ b₁ m₂ a₂ b₂ a₃ F G Δt c₀ α lam
        uPrev uCurr uNext pCurr pNext ψCurr ψNext ∧
      DiscreteSpeciesStep W_h m₄ a₄ a₅ J₁ J₂ Δt w₁Curr w₁Next w₂Curr w₂Next) := by rfl

end DiscreteVariational

/-! ### 2. Coupled Block Bilinear Form and Coercivity -/

section CoupledBlockCoercivity

variable {V Q Z W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (m₁ a₁ : V →L[ℝ] V →L[ℝ] ℝ) (b₁ : V →L[ℝ] Z →L[ℝ] ℝ)
  (m₂ a₂ : Q →L[ℝ] Q →L[ℝ] ℝ) (b₂ : Q →L[ℝ] Z →L[ℝ] ℝ)
  (a₃ : Z →L[ℝ] Z →L[ℝ] ℝ) (Δt c₀ α lam : ℝ)

/-- Fluid-pressure and total-pressure symmetric coupling block on `WithLp 2 (Q × Z)`. -/
def poroelasticFluidTotalForm : WithLp 2 (Q × Z) →L[ℝ] WithLp 2 (Q × Z) →L[ℝ] ℝ :=
  ((c₀ + α ^ 2 / lam) • m₂ + Δt • a₂).bilinearComp
      (WithLp.fstL 2 ℝ Q Z) (WithLp.fstL 2 ℝ Q Z) -
    b₂.flip.bilinearComp (WithLp.sndL 2 ℝ Q Z) (WithLp.fstL 2 ℝ Q Z) -
    b₂.bilinearComp (WithLp.fstL 2 ℝ Q Z) (WithLp.sndL 2 ℝ Q Z) +
    a₃.bilinearComp (WithLp.sndL 2 ℝ Q Z) (WithLp.sndL 2 ℝ Q Z)

/-- Definitional unfolding of `poroelasticFluidTotalForm`. -/
theorem poroelasticFluidTotalForm_def :
    poroelasticFluidTotalForm m₂ a₂ b₂ a₃ Δt c₀ α lam =
    ((c₀ + α ^ 2 / lam) • m₂ + Δt • a₂).bilinearComp
        (WithLp.fstL 2 ℝ Q Z) (WithLp.fstL 2 ℝ Q Z) -
      b₂.flip.bilinearComp (WithLp.sndL 2 ℝ Q Z) (WithLp.fstL 2 ℝ Q Z) -
      b₂.bilinearComp (WithLp.fstL 2 ℝ Q Z) (WithLp.sndL 2 ℝ Q Z) +
      a₃.bilinearComp (WithLp.sndL 2 ℝ Q Z) (WithLp.sndL 2 ℝ Q Z) := by rfl

/-- Pointwise evaluation of `poroelasticFluidTotalForm`. -/
@[simp, grind =]
theorem poroelasticFluidTotalForm_apply (x y : WithLp 2 (Q × Z)) :
    poroelasticFluidTotalForm m₂ a₂ b₂ a₃ Δt c₀ α lam x y =
      (c₀ + α ^ 2 / lam) * m₂ x.fst y.fst + Δt * a₂ x.fst y.fst -
        b₂ y.fst x.snd - b₂ x.fst y.snd + a₃ x.snd y.snd := by
  simp [poroelasticFluidTotalForm_def]

/-- Coupled three-field poroelastic block bilinear form on `WithLp 2 (V × WithLp 2 (Q × Z))`
built via `ContinuousLinearMap.coupledBlockForm`. -/
def poroelasticBlockForm :
    WithLp 2 (V × WithLp 2 (Q × Z)) →L[ℝ] WithLp 2 (V × WithLp 2 (Q × Z)) →L[ℝ] ℝ :=
  coupledBlockForm ((Δt ^ 2)⁻¹ • m₁ + a₁)
    ((-b₁).bilinearComp (ContinuousLinearMap.id ℝ V) (WithLp.sndL 2 ℝ Q Z))
    (poroelasticFluidTotalForm m₂ a₂ b₂ a₃ Δt c₀ α lam)

/-- Definitional unfolding of `poroelasticBlockForm`. -/
theorem poroelasticBlockForm_def :
    poroelasticBlockForm m₁ a₁ b₁ m₂ a₂ b₂ a₃ Δt c₀ α lam =
    coupledBlockForm ((Δt ^ 2)⁻¹ • m₁ + a₁)
      ((-b₁).bilinearComp (ContinuousLinearMap.id ℝ V) (WithLp.sndL 2 ℝ Q Z))
      (poroelasticFluidTotalForm m₂ a₂ b₂ a₃ Δt c₀ α lam) := by rfl

/-- Pointwise evaluation of `poroelasticBlockForm`. -/
@[simp, grind =]
theorem poroelasticBlockForm_apply (x y : WithLp 2 (V × WithLp 2 (Q × Z))) :
    poroelasticBlockForm m₁ a₁ b₁ m₂ a₂ b₂ a₃ Δt c₀ α lam x y =
      ((Δt ^ 2)⁻¹ * m₁ x.fst y.fst + a₁ x.fst y.fst) +
        b₁ y.fst x.snd.snd - b₁ x.fst y.snd.snd +
        ((c₀ + α ^ 2 / lam) * m₂ x.snd.fst y.snd.fst + Δt * a₂ x.snd.fst y.snd.fst -
          b₂ y.snd.fst x.snd.snd - b₂ x.snd.fst y.snd.snd + a₃ x.snd.snd y.snd.snd) := by
  rw [poroelasticBlockForm_def, coupledBlockForm_apply]
  simp only [add_apply, smul_apply, bilinearComp_apply, neg_apply, id_apply, WithLp.sndL_apply,
    smul_eq_mul, poroelasticFluidTotalForm_apply]
  ring

/-- Diagonal quadratic form of `poroelasticBlockForm`, where the skew-symmetric displacement-total
pressure coupling terms cancel identically. -/
theorem poroelasticBlockForm_self (x : WithLp 2 (V × WithLp 2 (Q × Z))) :
    poroelasticBlockForm m₁ a₁ b₁ m₂ a₂ b₂ a₃ Δt c₀ α lam x x =
      (Δt ^ 2)⁻¹ * m₁ x.fst x.fst + a₁ x.fst x.fst +
        (c₀ + α ^ 2 / lam) * m₂ x.snd.fst x.snd.fst + Δt * a₂ x.snd.fst x.snd.fst -
        2 * b₂ x.snd.fst x.snd.snd + a₃ x.snd.snd x.snd.snd := by
  rw [poroelasticBlockForm_apply]
  ring

/-- Combined continuous linear right-hand side functional for a single poroelastic time step. -/
def poroelasticRhsFunctional
    (F : V →L[ℝ] ℝ) (G : Q →L[ℝ] ℝ) (uPrev uCurr : V) (pCurr : Q) (ψCurr : Z) :
    WithLp 2 (V × WithLp 2 (Q × Z)) →L[ℝ] ℝ :=
  (F + (Δt ^ 2)⁻¹ • ((2 : ℝ) • m₁ uCurr - m₁ uPrev)).comp
      (WithLp.fstL 2 ℝ V (WithLp 2 (Q × Z))) +
    (Δt • G + (c₀ + α ^ 2 / lam) • m₂ pCurr - b₂.flip ψCurr).comp
      ((WithLp.fstL 2 ℝ Q Z).comp (WithLp.sndL 2 ℝ V (WithLp 2 (Q × Z))))

/-- Definitional unfolding of `poroelasticRhsFunctional`. -/
theorem poroelasticRhsFunctional_def
    (F : V →L[ℝ] ℝ) (G : Q →L[ℝ] ℝ) (uPrev uCurr : V) (pCurr : Q) (ψCurr : Z) :
    poroelasticRhsFunctional m₁ m₂ b₂ Δt c₀ α lam F G uPrev uCurr pCurr ψCurr =
    (F + (Δt ^ 2)⁻¹ • ((2 : ℝ) • m₁ uCurr - m₁ uPrev)).comp
        (WithLp.fstL 2 ℝ V (WithLp 2 (Q × Z))) +
      (Δt • G + (c₀ + α ^ 2 / lam) • m₂ pCurr - b₂.flip ψCurr).comp
        ((WithLp.fstL 2 ℝ Q Z).comp (WithLp.sndL 2 ℝ V (WithLp 2 (Q × Z)))) := by rfl

/-- Pointwise evaluation of `poroelasticRhsFunctional`. -/
@[simp, grind =]
theorem poroelasticRhsFunctional_apply
    (F : V →L[ℝ] ℝ) (G : Q →L[ℝ] ℝ) (uPrev uCurr : V) (pCurr : Q) (ψCurr : Z)
    (y : WithLp 2 (V × WithLp 2 (Q × Z))) :
    poroelasticRhsFunctional m₁ m₂ b₂ Δt c₀ α lam F G uPrev uCurr pCurr ψCurr y =
      F y.fst + (Δt ^ 2)⁻¹ * (2 * m₁ uCurr y.fst - m₁ uPrev y.fst) +
        (Δt * G y.snd.fst + (c₀ + α ^ 2 / lam) * m₂ pCurr y.snd.fst -
          b₂ y.snd.fst ψCurr) := by
  simp [poroelasticRhsFunctional_def]

/-- Testing `poroelasticBlockForm` against `poroelasticRhsFunctional` on the product discrete
subspace is equivalent to the three poroelastic variational equations whenever `Δt ≠ 0`. -/
theorem poroelasticBlockForm_eq_iff_step
    (V_h : Submodule ℝ V) (Q_h : Submodule ℝ Q) (Z_h : Submodule ℝ Z)
    (F : V →L[ℝ] ℝ) (G : Q →L[ℝ] ℝ) (hΔt : Δt ≠ 0)
    (uPrev uCurr uNext : V) (pCurr pNext : Q) (ψCurr ψNext : Z) :
    (∀ y ∈ coupledSubmodule V_h (coupledSubmodule Q_h Z_h),
      poroelasticBlockForm m₁ a₁ b₁ m₂ a₂ b₂ a₃ Δt c₀ α lam
          (WithLp.toLp 2 (uNext, WithLp.toLp 2 (pNext, ψNext))) y =
        poroelasticRhsFunctional m₁ m₂ b₂ Δt c₀ α lam F G uPrev uCurr pCurr ψCurr y) ↔
    DiscretePoroelasticStep V_h Q_h Z_h m₁ a₁ b₁ m₂ a₂ b₂ a₃ F G Δt c₀ α lam
      uPrev uCurr uNext pCurr pNext ψCurr ψNext := by
  rw [discretePoroelasticStep_def]
  constructor
  · intro h
    refine ⟨fun v hv ↦ ?_, fun q hq ↦ ?_, fun φ hφ ↦ ?_⟩
    · have hv' := h (WithLp.toLp 2 (v, WithLp.toLp 2 ((0 : Q), (0 : Z))))
        (by simp [mem_coupledSubmodule, hv])
      rw [poroelasticBlockForm_apply, poroelasticRhsFunctional_apply] at hv'
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero, zero_apply, mul_zero, add_zero,
        sub_zero] at hv'
      rw [backwardDiff2_def, map_smul, map_add, map_sub, map_smul]
      simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
      linarith
    · have hq' := h (WithLp.toLp 2 ((0 : V), WithLp.toLp 2 (q, (0 : Z))))
        (by simp [mem_coupledSubmodule, hq])
      rw [poroelasticBlockForm_apply, poroelasticRhsFunctional_apply] at hq'
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero, zero_apply, mul_zero, add_zero,
        sub_zero, zero_add] at hq'
      rw [backwardDiff1_def, backwardDiff1_def, map_smul, map_sub, map_smul, map_sub]
      simp only [smul_apply, sub_apply, smul_eq_mul]
      apply mul_left_cancel₀ hΔt
      have hsimp : Δt * ((c₀ + α ^ 2 / lam) * (Δt⁻¹ * (m₂ pNext q - m₂ pCurr q)) + a₂ pNext q -
          Δt⁻¹ * (b₂ q ψNext - b₂ q ψCurr)) =
          (c₀ + α ^ 2 / lam) * (m₂ pNext q - m₂ pCurr q) + Δt * a₂ pNext q -
            (b₂ q ψNext - b₂ q ψCurr) := by field_simp
      linarith
    · have hφ' := h (WithLp.toLp 2 ((0 : V), WithLp.toLp 2 ((0 : Q), φ)))
        (by simp [mem_coupledSubmodule, hφ])
      rw [poroelasticBlockForm_apply, poroelasticRhsFunctional_apply] at hφ'
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_zero, zero_apply, mul_zero, add_zero,
        sub_zero, zero_sub] at hφ'
      linarith
  · rintro ⟨h1, h2, h3⟩ y hy
    rw [mem_coupledSubmodule, mem_coupledSubmodule] at hy
    have hv := h1 y.fst hy.1
    have hq := h2 y.snd.fst hy.2.1
    have hφ := h3 y.snd.snd hy.2.2
    rw [backwardDiff2_def, map_smul, map_add, map_sub, map_smul] at hv
    simp only [smul_apply, add_apply, sub_apply, smul_eq_mul] at hv
    rw [backwardDiff1_def, backwardDiff1_def, map_smul, map_sub, map_smul, map_sub] at hq
    simp only [smul_apply, sub_apply, smul_eq_mul] at hq
    have hq_scaled : (c₀ + α ^ 2 / lam) * (m₂ pNext y.snd.fst - m₂ pCurr y.snd.fst) +
        Δt * a₂ pNext y.snd.fst - (b₂ y.snd.fst ψNext - b₂ y.snd.fst ψCurr) =
        Δt * G y.snd.fst := by
      have hmul := congrArg (fun t ↦ Δt * t) hq
      have hsimp : Δt * ((c₀ + α ^ 2 / lam) *
            (Δt⁻¹ * (m₂ pNext y.snd.fst - m₂ pCurr y.snd.fst)) +
          a₂ pNext y.snd.fst - Δt⁻¹ * (b₂ y.snd.fst ψNext - b₂ y.snd.fst ψCurr)) =
          (c₀ + α ^ 2 / lam) * (m₂ pNext y.snd.fst - m₂ pCurr y.snd.fst) +
          Δt * a₂ pNext y.snd.fst - (b₂ y.snd.fst ψNext - b₂ y.snd.fst ψCurr) := by field_simp
      linarith
    rw [poroelasticBlockForm_apply, poroelasticRhsFunctional_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    linarith

/-- Elementary completing-the-square coercivity lower bound for the coupled `(p, ψ)` block:
if `b₂(p, ψ)^2 ≤ (α^2 / λ) m₂(p, p) a₃(ψ, ψ)` with `c₀ > 0` and `λ > 0`, then
`poroelasticFluidTotalForm` is strictly positive definite in `(p, ψ)`. -/
theorem poroelasticFluidTotalForm_coercive_bound
    {γ₂ γ₃ : ℝ} (hΔt : 0 ≤ Δt) (hc₀ : 0 < c₀) (hlam : 0 < lam)
    (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃)
    (hm₂ : ∀ p : Q, γ₂ * ‖p‖ ^ 2 ≤ m₂ p p) (ha₂ : ∀ p : Q, 0 ≤ a₂ p p)
    (ha₃ : ∀ ψ : Z, γ₃ * ‖ψ‖ ^ 2 ≤ a₃ ψ ψ)
    (hb₂ : ∀ (p : Q) (ψ : Z), b₂ p ψ ^ 2 ≤ (α ^ 2 / lam) * m₂ p p * a₃ ψ ψ)
    (z : WithLp 2 (Q × Z)) :
    min (c₀ * γ₂ / 2) (c₀ * γ₃ / (c₀ + 2 * (α ^ 2 / lam))) * ‖z‖ ^ 2 ≤
      poroelasticFluidTotalForm m₂ a₂ b₂ a₃ Δt c₀ α lam z z := by
  set a : ℝ := α ^ 2 / lam
  have ha_nonneg : 0 ≤ a := div_nonneg (sq_nonneg α) hlam.le
  have hden_pos : 0 < c₀ + 2 * a := by linarith
  have hM : 0 ≤ m₂ z.fst z.fst := le_trans (mul_nonneg hγ₂.le (sq_nonneg _)) (hm₂ z.fst)
  have hA : 0 ≤ a₃ z.snd z.snd := le_trans (mul_nonneg hγ₃.le (sq_nonneg _)) (ha₃ z.snd)
  have hdisc : (4 * (c₀ + 2 * a) * b₂ z.fst z.snd) ^ 2 ≤
      4 * ((c₀ + 2 * a) ^ 2 * m₂ z.fst z.fst) * (4 * a * a₃ z.snd z.snd) := by
    have hmul : 16 * (c₀ + 2 * a) ^ 2 * b₂ z.fst z.snd ^ 2 ≤
        16 * (c₀ + 2 * a) ^ 2 * (a * m₂ z.fst z.fst * a₃ z.snd z.snd) :=
      mul_le_mul_of_nonneg_left (hb₂ z.fst z.snd) (by positivity)
    linarith
  have hcs : 4 * (c₀ + 2 * a) * b₂ z.fst z.snd ≤
      (c₀ + 2 * a) ^ 2 * m₂ z.fst z.fst + 4 * a * a₃ z.snd z.snd := by
    have hP : 0 ≤ (c₀ + 2 * a) ^ 2 * m₂ z.fst z.fst := by positivity
    have hQ : 0 ≤ 4 * a * a₃ z.snd z.snd := by positivity
    nlinarith [sq_nonneg ((c₀ + 2 * a) ^ 2 * m₂ z.fst z.fst - 4 * a * a₃ z.snd z.snd)]
  have hcore : c₀ / 2 * m₂ z.fst z.fst + c₀ / (c₀ + 2 * a) * a₃ z.snd z.snd ≤
      (c₀ + a) * m₂ z.fst z.fst - 2 * b₂ z.fst z.snd + a₃ z.snd z.snd := by
    have hsimp : 2 * (c₀ + 2 * a) *
        ((c₀ + a) * m₂ z.fst z.fst - 2 * b₂ z.fst z.snd + a₃ z.snd z.snd -
          (c₀ / 2 * m₂ z.fst z.fst + c₀ / (c₀ + 2 * a) * a₃ z.snd z.snd)) =
        (c₀ + 2 * a) ^ 2 * m₂ z.fst z.fst + 4 * a * a₃ z.snd z.snd -
          4 * (c₀ + 2 * a) * b₂ z.fst z.snd := by
      field_simp [hden_pos.ne']
      ring
    nlinarith
  have hnorm : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := by
    simpa using WithLp.prod_norm_sq_eq_of_L2 z
  have h1 : c₀ * γ₂ / 2 * ‖z.fst‖ ^ 2 ≤ c₀ / 2 * m₂ z.fst z.fst := by
    have := mul_le_mul_of_nonneg_left (hm₂ z.fst) (by positivity : 0 ≤ c₀ / 2)
    linarith
  have h2 : c₀ * γ₃ / (c₀ + 2 * a) * ‖z.snd‖ ^ 2 ≤ c₀ / (c₀ + 2 * a) * a₃ z.snd z.snd := by
    have := mul_le_mul_of_nonneg_left (ha₃ z.snd) (by positivity : 0 ≤ c₀ / (c₀ + 2 * a))
    have hEq : c₀ * γ₃ / (c₀ + 2 * a) * ‖z.snd‖ ^ 2 =
        c₀ / (c₀ + 2 * a) * (γ₃ * ‖z.snd‖ ^ 2) := by ring
    linarith
  have hmin1 := mul_le_mul_of_nonneg_right
    (min_le_left (c₀ * γ₂ / 2) (c₀ * γ₃ / (c₀ + 2 * a))) (sq_nonneg ‖z.fst‖)
  have hmin2 := mul_le_mul_of_nonneg_right
    (min_le_right (c₀ * γ₂ / 2) (c₀ * γ₃ / (c₀ + 2 * a))) (sq_nonneg ‖z.snd‖)
  have ha₂_term : 0 ≤ Δt * a₂ z.fst z.fst := mul_nonneg hΔt (ha₂ z.fst)
  rw [poroelasticFluidTotalForm_apply, hnorm, mul_add]
  linarith

/-- Backward-Euler bilinear form `Δt⁻¹ m₄ + a_s` for a chemical species equation. -/
def speciesStepForm (m₄ aS : W →L[ℝ] W →L[ℝ] ℝ) (Δt : ℝ) : W →L[ℝ] W →L[ℝ] ℝ :=
  Δt⁻¹ • m₄ + aS

/-- Definitional unfolding of `speciesStepForm`. -/
theorem speciesStepForm_def (m₄ aS : W →L[ℝ] W →L[ℝ] ℝ) (Δt : ℝ) :
    speciesStepForm m₄ aS Δt = Δt⁻¹ • m₄ + aS := by rfl

/-- Pointwise evaluation of `speciesStepForm`. -/
@[simp, grind =]
theorem speciesStepForm_apply (m₄ aS : W →L[ℝ] W →L[ℝ] ℝ) (Δt : ℝ) (w s : W) :
    speciesStepForm m₄ aS Δt w s = Δt⁻¹ * m₄ w s + aS w s := by
  simp [speciesStepForm_def]

/-- Strict coercivity of the backward-Euler species bilinear form `Δt⁻¹ m₄ + a_s`. -/
theorem isCoercive_speciesStepForm (m₄ aS : W →L[ℝ] W →L[ℝ] ℝ) {Δt γ₄ : ℝ}
    (hΔt : 0 < Δt) (hγ₄ : 0 < γ₄)
    (hm₄ : ∀ w : W, γ₄ * ‖w‖ ^ 2 ≤ m₄ w w) (haS : ∀ w : W, 0 ≤ aS w w) :
    IsCoercive (speciesStepForm m₄ aS Δt) := by
  refine ⟨Δt⁻¹ * γ₄, by positivity, fun w ↦ ?_⟩
  rw [speciesStepForm_apply]
  have h1 := mul_le_mul_of_nonneg_left (hm₄ w) (by positivity : 0 ≤ Δt⁻¹)
  linarith [haS w]

end CoupledBlockCoercivity

section InnerProductCoercivity

variable {V Q Z : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Strict coercivity of the coupled three-field poroelastic block bilinear form via
`ContinuousLinearMap.isCoercive_coupledBlockForm`. -/
theorem isCoercive_poroelasticBlockForm
    (m₁ a₁ : V →L[ℝ] V →L[ℝ] ℝ) (b₁ : V →L[ℝ] Z →L[ℝ] ℝ)
    (m₂ a₂ : Q →L[ℝ] Q →L[ℝ] ℝ) (b₂ : Q →L[ℝ] Z →L[ℝ] ℝ)
    (a₃ : Z →L[ℝ] Z →L[ℝ] ℝ)
    {Δt c₀ α lam γ₁ γ₂ γ₃ : ℝ} (hΔt : 0 < Δt) (hc₀ : 0 < c₀) (hlam : 0 < lam)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃)
    (hm₁ : ∀ u : V, γ₁ * ‖u‖ ^ 2 ≤ m₁ u u) (ha₁ : ∀ u : V, 0 ≤ a₁ u u)
    (hm₂ : ∀ p : Q, γ₂ * ‖p‖ ^ 2 ≤ m₂ p p) (ha₂ : ∀ p : Q, 0 ≤ a₂ p p)
    (ha₃ : ∀ ψ : Z, γ₃ * ‖ψ‖ ^ 2 ≤ a₃ ψ ψ)
    (hb₂ : ∀ (p : Q) (ψ : Z), b₂ p ψ ^ 2 ≤ (α ^ 2 / lam) * m₂ p p * a₃ ψ ψ) :
    IsCoercive (poroelasticBlockForm m₁ a₁ b₁ m₂ a₂ b₂ a₃ Δt c₀ α lam) := by
  rw [poroelasticBlockForm_def]
  have hα₀ : 0 < (Δt ^ 2)⁻¹ * γ₁ := by positivity
  have hden : 0 < c₀ + 2 * (α ^ 2 / lam) := by positivity
  have hγ : 0 < min (c₀ * γ₂ / 2) (c₀ * γ₃ / (c₀ + 2 * (α ^ 2 / lam))) :=
    lt_min (by positivity) (by positivity)
  refine isCoercive_coupledBlockForm ((Δt ^ 2)⁻¹ • m₁ + a₁)
    ((-b₁).bilinearComp (ContinuousLinearMap.id ℝ V) (WithLp.sndL 2 ℝ Q Z))
    (poroelasticFluidTotalForm m₂ a₂ b₂ a₃ Δt c₀ α lam)
    hα₀ (fun u ↦ ?_) hγ
    (poroelasticFluidTotalForm_coercive_bound m₂ a₂ b₂ a₃ Δt c₀ α lam hΔt.le hc₀ hlam
      hγ₂ hγ₃ hm₂ ha₂ ha₃ hb₂)
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hm₁ u) (by positivity : 0 ≤ (Δt ^ 2)⁻¹)
  linarith [ha₁ u]

/-- Existence and uniqueness of the full five-equation discrete variational step on complete
inner-product spaces via Lax–Milgram coercivity. -/
theorem existsUnique_discreteCoupledStep
    {W : Type*} [CompleteSpace V] [CompleteSpace Q] [CompleteSpace Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (m₁ a₁ : V →L[ℝ] V →L[ℝ] ℝ) (b₁ : V →L[ℝ] Z →L[ℝ] ℝ)
    (m₂ a₂ : Q →L[ℝ] Q →L[ℝ] ℝ) (b₂ : Q →L[ℝ] Z →L[ℝ] ℝ)
    (a₃ : Z →L[ℝ] Z →L[ℝ] ℝ) (m₄ a₄ a₅ : W →L[ℝ] W →L[ℝ] ℝ)
    (F : V →L[ℝ] ℝ) (G : Q →L[ℝ] ℝ) (J₁ J₂ : W →L[ℝ] ℝ)
    {Δt c₀ α lam γ₁ γ₂ γ₃ γ₄ : ℝ}
    (hΔt : 0 < Δt) (hc₀ : 0 < c₀) (hlam : 0 < lam)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hγ₃ : 0 < γ₃) (hγ₄ : 0 < γ₄)
    (hm₁ : ∀ u : V, γ₁ * ‖u‖ ^ 2 ≤ m₁ u u) (ha₁ : ∀ u : V, 0 ≤ a₁ u u)
    (hm₂ : ∀ p : Q, γ₂ * ‖p‖ ^ 2 ≤ m₂ p p) (ha₂ : ∀ p : Q, 0 ≤ a₂ p p)
    (ha₃ : ∀ ψ : Z, γ₃ * ‖ψ‖ ^ 2 ≤ a₃ ψ ψ)
    (hb₂ : ∀ (p : Q) (ψ : Z), b₂ p ψ ^ 2 ≤ (α ^ 2 / lam) * m₂ p p * a₃ ψ ψ)
    (hm₄ : ∀ w : W, γ₄ * ‖w‖ ^ 2 ≤ m₄ w w)
    (ha₄ : ∀ w : W, 0 ≤ a₄ w w) (ha₅ : ∀ w : W, 0 ≤ a₅ w w)
    (uPrev uCurr : V) (pCurr : Q) (ψCurr : Z) (w₁Curr w₂Curr : W) :
    ∃! sol : V × Q × Z × W × W,
      DiscreteCoupledStep ⊤ ⊤ ⊤ ⊤ m₁ a₁ b₁ m₂ a₂ b₂ a₃ m₄ a₄ a₅ F G J₁ J₂ Δt c₀ α lam
        uPrev uCurr sol.1 pCurr sol.2.1 ψCurr sol.2.2.1
        w₁Curr sol.2.2.2.1 w₂Curr sol.2.2.2.2 := by
  have hPoro := isCoercive_poroelasticBlockForm m₁ a₁ b₁ m₂ a₂ b₂ a₃
    hΔt hc₀ hlam hγ₁ hγ₂ hγ₃ hm₁ ha₁ hm₂ ha₂ ha₃ hb₂
  have hS₁ := isCoercive_speciesStepForm m₄ a₄ hΔt hγ₄ hm₄ ha₄
  have hS₂ := isCoercive_speciesStepForm m₄ a₅ hΔt hγ₄ hm₄ ha₅
  obtain ⟨xP, hxP, hxPu⟩ := hPoro.existsUnique_forall_eq
    (poroelasticRhsFunctional m₁ m₂ b₂ Δt c₀ α lam F G uPrev uCurr pCurr ψCurr)
  obtain ⟨w₁, hw₁, hw₁u⟩ := hS₁.existsUnique_forall_eq (J₁ + Δt⁻¹ • m₄ w₁Curr)
  obtain ⟨w₂, hw₂, hw₂u⟩ := hS₂.existsUnique_forall_eq (J₂ + Δt⁻¹ • m₄ w₂Curr)
  have hSp : ∀ (aS : W →L[ℝ] W →L[ℝ] ℝ) (J : W →L[ℝ] ℝ) (wC wN : W),
      (∀ s : W, speciesStepForm m₄ aS Δt wN s = (J + Δt⁻¹ • m₄ wC) s) ↔
      (∀ s ∈ (⊤ : Submodule ℝ W), m₄ (backwardDiff1 Δt wN wC) s + aS wN s = J s) := by
    intro aS J wC wN
    constructor <;> intro h s
    · intro _
      have hs := h s
      rw [speciesStepForm_apply, add_apply, smul_apply, smul_eq_mul] at hs
      rw [backwardDiff1_def, map_smul, map_sub]
      simp only [smul_apply, sub_apply, smul_eq_mul]
      linarith
    · have hs := h s Submodule.mem_top
      rw [backwardDiff1_def, map_smul, map_sub] at hs
      simp only [smul_apply, sub_apply, smul_eq_mul] at hs
      rw [speciesStepForm_apply, add_apply, smul_apply, smul_eq_mul]
      linarith
  refine ⟨(xP.fst, xP.snd.fst, xP.snd.snd, w₁, w₂), ?_, ?_⟩
  · dsimp only
    rw [discreteCoupledStep_def, discreteSpeciesStep_def]
    refine ⟨(poroelasticBlockForm_eq_iff_step m₁ a₁ b₁ m₂ a₂ b₂ a₃ Δt c₀ α lam ⊤ ⊤ ⊤ F G
        hΔt.ne' uPrev uCurr xP.fst pCurr xP.snd.fst ψCurr xP.snd.snd).mp (fun y _ ↦ hxP y),
      (hSp a₄ J₁ w₁Curr w₁).mp hw₁, (hSp a₅ J₂ w₂Curr w₂).mp hw₂⟩
  · rintro ⟨u', p', ψ', w₁', w₂'⟩ hsol
    dsimp only at hsol
    rw [discreteCoupledStep_def, discreteSpeciesStep_def] at hsol
    have hx' : WithLp.toLp 2 (u', WithLp.toLp 2 (p', ψ')) = xP :=
      hxPu _ fun y ↦ (poroelasticBlockForm_eq_iff_step m₁ a₁ b₁ m₂ a₂ b₂ a₃ Δt c₀ α lam ⊤ ⊤ ⊤
        F G hΔt.ne' uPrev uCurr u' pCurr p' ψCurr ψ').mpr hsol.1 y
        (by simp [mem_coupledSubmodule])
    have hw₁' : w₁' = w₁ := hw₁u w₁' ((hSp a₄ J₁ w₁Curr w₁').mpr hsol.2.1)
    have hw₂' : w₂' = w₂ := hw₂u w₂' ((hSp a₅ J₂ w₂Curr w₂').mpr hsol.2.2)
    have hu' : u' = xP.fst := congrArg (fun z ↦ z.fst) hx'
    have hp' : p' = xP.snd.fst := congrArg (fun z ↦ z.snd.fst) hx'
    have hψ' : ψ' = xP.snd.snd := congrArg (fun z ↦ z.snd.snd) hx'
    simp [hu', hp', hψ', hw₁', hw₂']

end InnerProductCoercivity

end Papers.arxiv_2001_00370
