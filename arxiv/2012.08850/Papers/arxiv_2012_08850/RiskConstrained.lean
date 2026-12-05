module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Cherukuri, Ashish R. Hota,
   "Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
   Wasserstein Ambiguity Sets", arXiv:2012.08850, https://arxiv.org/abs/2012.08850v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ashish Cherukuri and Ashish R. Hota,
"Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under
Wasserstein Ambiguity Sets", arXiv:2012.08850 (v1), https://arxiv.org/abs/2012.08850v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2012_08850.TailRisk
public import Papers.arxiv_2012_08850.WassersteinBalls

/-!
# Distributionally Robust Risk-Constrained Program Formulations and Regularity

This module formalizes the risk-constrained program (RCP), its Rockafellar--Uryasev epigraph
reformulation, its data-driven `1`-Wasserstein distributionally robust counterpart (DRRCP), and
the standing regularity predicate from Section III of Cherukuri and Hota, *Consistency of
Distributionally Robust Risk- and Chance-Constrained Optimization under Wasserstein Ambiguity Sets*
(`arXiv:2012.08850v1`), proved under standard Lean axioms.

1. **Risk-Constrained Program (RCP) Formulation**: auxiliary Rockafellar--Uryasev constraint
   expectation `Papers.arxiv_2012_08850.rcpConstraintFn`, CVaR feasible set
   `Papers.arxiv_2012_08850.rcpFeasibleSet`, epigraph feasible set
   `Papers.arxiv_2012_08850.rcpEpigraphFeasibleSet`, optimal values in `EReal` and `ℝ`, optimizer
   sets, and feasibility and optimal-value equivalence with the epigraph reformulation.
2. **Distributionally Robust Risk-Constrained Program (DRRCP) Formulation**: worst-case CVaR
   feasible set `Papers.arxiv_2012_08850.drrcpFeasibleSet`, worst-case auxiliary constraint
   function `Papers.arxiv_2012_08850.drrcpConstraintFn`, epigraph feasible set
   `Papers.arxiv_2012_08850.drrcpEpigraphFeasibleSet`, optimal values in `EReal` and `ℝ`, and
   optimizer sets.
3. **Regularity Predicate**: `Papers.arxiv_2012_08850.IsRegularDRRCP` capturing joint continuity
   of `F`, convexity in the decision variable `x ∈ X`, slicewise boundedness in `ξ`, and uniform
   Lipschitz continuity in `ξ` over `X`.

Constraint min-max interchange, epigraph equivalence for the DRRCP, and uniform convergence of
`Papers.arxiv_2012_08850.drrcpConstraintFn` are proved in
`Papers.arxiv_2012_08850.RiskConstrainedMinimax`. Asymptotic consistency, the counterexample
without Slater's condition, and the continuous two-dimensional witness are proved in
`Papers.arxiv_2012_08850.RiskConstrainedConsistency`.

## Main declarations

* `Papers.arxiv_2012_08850.rcpConstraintFn`,
  `Papers.arxiv_2012_08850.rcpConstraintFn_def`,
  `Papers.arxiv_2012_08850.rcpConstraintFn_apply`,
  `Papers.arxiv_2012_08850.rcpConstraintFn_eq_integral_sub`,
  `Papers.arxiv_2012_08850.rcpFeasibleSet`,
  `Papers.arxiv_2012_08850.rcpFeasibleSet_def`,
  `Papers.arxiv_2012_08850.mem_rcpFeasibleSet_iff`,
  `Papers.arxiv_2012_08850.rcpEpigraphFeasibleSet`,
  `Papers.arxiv_2012_08850.rcpEpigraphFeasibleSet_def`,
  `Papers.arxiv_2012_08850.mem_rcpEpigraphFeasibleSet_iff`,
  `Papers.arxiv_2012_08850.mem_rcpFeasibleSet_iff_exists_epigraph`,
  `Papers.arxiv_2012_08850.rcpOptimalValue`,
  `Papers.arxiv_2012_08850.rcpOptimalValue_def`,
  `Papers.arxiv_2012_08850.rcpOptimalValueReal`,
  `Papers.arxiv_2012_08850.rcpOptimalValueReal_def`,
  `Papers.arxiv_2012_08850.rcpOptimizers`,
  `Papers.arxiv_2012_08850.rcpOptimizers_def`,
  `Papers.arxiv_2012_08850.mem_rcpOptimizers_iff`,
  `Papers.arxiv_2012_08850.rcpOptimalValue_eq_coe_of_mem_rcpOptimizers`,
  `Papers.arxiv_2012_08850.rcpOptimalValueReal_eq_of_mem_rcpOptimizers`,
  `Papers.arxiv_2012_08850.rcpOptimalValue_eq_coe_rcpOptimalValueReal`,
  `Papers.arxiv_2012_08850.rcpOptimalValue_eq_epigraph`,
  `Papers.arxiv_2012_08850.rcpOptimalValueReal_eq_epigraph`.
* `Papers.arxiv_2012_08850.drrcpFeasibleSet`,
  `Papers.arxiv_2012_08850.drrcpFeasibleSet_def`,
  `Papers.arxiv_2012_08850.mem_drrcpFeasibleSet_iff`,
  `Papers.arxiv_2012_08850.drrcpConstraintFn`,
  `Papers.arxiv_2012_08850.drrcpConstraintFn_def`,
  `Papers.arxiv_2012_08850.drrcpConstraintFn_apply`,
  `Papers.arxiv_2012_08850.drrcpEpigraphFeasibleSet`,
  `Papers.arxiv_2012_08850.drrcpEpigraphFeasibleSet_def`,
  `Papers.arxiv_2012_08850.mem_drrcpEpigraphFeasibleSet_iff`,
  `Papers.arxiv_2012_08850.drrcpOptimalValue`,
  `Papers.arxiv_2012_08850.drrcpOptimalValue_def`,
  `Papers.arxiv_2012_08850.drrcpOptimalValueReal`,
  `Papers.arxiv_2012_08850.drrcpOptimalValueReal_def`,
  `Papers.arxiv_2012_08850.drrcpOptimizers`,
  `Papers.arxiv_2012_08850.drrcpOptimizers_def`,
  `Papers.arxiv_2012_08850.mem_drrcpOptimizers_iff`,
  `Papers.arxiv_2012_08850.drrcpOptimalValue_eq_coe_of_mem_drrcpOptimizers`,
  `Papers.arxiv_2012_08850.drrcpOptimalValueReal_eq_of_mem_drrcpOptimizers`,
  `Papers.arxiv_2012_08850.drrcpOptimalValue_eq_coe_drrcpOptimalValueReal`.
* `Papers.arxiv_2012_08850.IsRegularDRRCP`,
  `Papers.arxiv_2012_08850.isRegularDRRCP_def`,
  `Papers.arxiv_2012_08850.isRegularDRRCP_iff`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Section III:

* , , and :
  `rcpConstraintFn`, `rcpConstraintFn_def`, `rcpConstraintFn_apply`,
  `rcpConstraintFn_eq_integral_sub`, `rcpFeasibleSet`, `rcpFeasibleSet_def`,
  `mem_rcpFeasibleSet_iff`, `rcpEpigraphFeasibleSet`, `rcpEpigraphFeasibleSet_def`,
  `mem_rcpEpigraphFeasibleSet_iff`, `mem_rcpFeasibleSet_iff_exists_epigraph`, `rcpOptimalValue`,
  `rcpOptimalValue_def`, `rcpOptimalValueReal`, `rcpOptimalValueReal_def`, `rcpOptimizers`,
  `rcpOptimizers_def`, `mem_rcpOptimizers_iff`, `rcpOptimalValue_eq_coe_of_mem_rcpOptimizers`,
  `rcpOptimalValueReal_eq_of_mem_rcpOptimizers`, `rcpOptimalValue_eq_coe_rcpOptimalValueReal`,
  `rcpOptimalValue_eq_epigraph`, `rcpOptimalValueReal_eq_epigraph`.
* , , and :
  `drrcpFeasibleSet`, `drrcpFeasibleSet_def`, `mem_drrcpFeasibleSet_iff`, `drrcpConstraintFn`,
  `drrcpConstraintFn_def`, `drrcpConstraintFn_apply`, `drrcpEpigraphFeasibleSet`,
  `drrcpEpigraphFeasibleSet_def`, `mem_drrcpEpigraphFeasibleSet_iff`, `drrcpOptimalValue`,
  `drrcpOptimalValue_def`, `drrcpOptimalValueReal`, `drrcpOptimalValueReal_def`,
  `drrcpOptimizers`, `drrcpOptimizers_def`, `mem_drrcpOptimizers_iff`,
  `drrcpOptimalValue_eq_coe_of_mem_drrcpOptimizers`,
  `drrcpOptimalValueReal_eq_of_mem_drrcpOptimizers`,
  `drrcpOptimalValue_eq_coe_drrcpOptimalValueReal`.
* :
  `IsRegularDRRCP`, `isRegularDRRCP_def`, `isRegularDRRCP_iff`.

## Formalization Notes

None in this module (see `Papers.arxiv_2012_08850.RiskConstrainedConsistency` for the Slater
strict-feasibility discrepancy in ).
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 1. Risk-Constrained and Distributionally Robust Formulations -/

private lemma integrable_max_add_const {Ξ : Type*} [MeasurableSpace Ξ]
    {μ : Measure Ξ} [IsProbabilityMeasure μ] {g : Ξ → ℝ} (hg : Integrable g μ) (t : ℝ) :
    Integrable (fun ξ ↦ max (g ξ + t) 0) μ :=
  (hg.add (integrable_const t)).sup (integrable_const 0)

section RCPDefs

variable {Ξ : Type*} [MetricSpace Ξ] [MeasurableSpace Ξ] {n : ℕ}

/-- Auxiliary Rockafellar--Uryasev constraint expectation
`v(x, t) := ∫ ξ, (max (F (x, ξ) + t) 0 - t * α) ∂P` of the risk-constrained program. -/
noncomputable def rcpConstraintFn (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ ξ, (max (F (x, ξ) + t) 0 - t * α) ∂((P : ProbabilityMeasure Ξ) : Measure Ξ)

/-- Definitional unfolding of `rcpConstraintFn`. -/
theorem rcpConstraintFn_def (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : rcpConstraintFn P α F = fun x t ↦
      ∫ ξ, (max (F (x, ξ) + t) 0 - t * α) ∂((P : ProbabilityMeasure Ξ) : Measure Ξ) := rfl

/-- Pointwise evaluation of `rcpConstraintFn`. -/
@[simp, grind =] theorem rcpConstraintFn_apply (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    rcpConstraintFn P α F x t =
      ∫ ξ, (max (F (x, ξ) + t) 0 - t * α) ∂((P : ProbabilityMeasure Ξ) : Measure Ξ) := rfl

/-- When `ξ ↦ F (x, ξ)` is integrable under `P`, `rcpConstraintFn P α F x t` splits as
`(∫ ξ, max (F (x, ξ) + t) 0 ∂P) - t * α`. -/
theorem rcpConstraintFn_eq_integral_sub (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hInt : Integrable (fun ξ ↦ F (x, ξ)) ((P : ProbabilityMeasure Ξ) : Measure Ξ)) (t : ℝ) :
    rcpConstraintFn P α F x t =
      (∫ ξ, max (F (x, ξ) + t) 0 ∂((P : ProbabilityMeasure Ξ) : Measure Ξ)) - t * α := by
  rw [rcpConstraintFn_apply, integral_sub (integrable_max_add_const hInt t) (integrable_const _),
    integral_const, probReal_univ, one_smul]

/-- Feasibility set `{x ∈ X | tailCVaR P α (F (x, ·)) ≤ 0}` of the risk-constrained program. -/
def rcpFeasibleSet (X : Set (EuclideanSpace ℝ (Fin n))) (P : TauCeti.WassersteinSpace 1 Ξ)
    (α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x, ξ)) ≤ 0}

/-- Definitional unfolding of `rcpFeasibleSet`. -/
theorem rcpFeasibleSet_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) :
    rcpFeasibleSet X P α F =
      {x ∈ X | tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x, ξ)) ≤ 0} :=
  rfl

/-- Membership characterization for `rcpFeasibleSet`. -/
@[simp, grind =] theorem mem_rcpFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ} {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ rcpFeasibleSet X P α F ↔
      x ∈ X ∧ tailCVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x, ξ)) ≤ 0 :=
  Iff.rfl

/-- Extended feasibility set `{(x, t) | x ∈ X ∧ (∫ ξ, max (F (x, ξ) + t) 0 ∂P) - t * α ≤ 0}` of
the epigraph reformulation of the risk-constrained program. -/
def rcpEpigraphFeasibleSet (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {xt | xt.1 ∈ X ∧ (∫ ξ, max (F (xt.1, ξ) + xt.2) 0
    ∂((P : ProbabilityMeasure Ξ) : Measure Ξ)) - xt.2 * α ≤ 0}

/-- Definitional unfolding of `rcpEpigraphFeasibleSet`. -/
theorem rcpEpigraphFeasibleSet_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) :
    rcpEpigraphFeasibleSet X P α F = {xt | xt.1 ∈ X ∧ (∫ ξ, max (F (xt.1, ξ) + xt.2) 0
      ∂((P : ProbabilityMeasure Ξ) : Measure Ξ)) - xt.2 * α ≤ 0} := rfl

/-- Membership characterization for `rcpEpigraphFeasibleSet`. -/
@[simp, grind =] theorem mem_rcpEpigraphFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ} {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    {xt : EuclideanSpace ℝ (Fin n) × ℝ} : xt ∈ rcpEpigraphFeasibleSet X P α F ↔ xt.1 ∈ X ∧
      (∫ ξ, max (F (xt.1, ξ) + xt.2) 0 ∂((P : ProbabilityMeasure Ξ) : Measure Ξ)) -
        xt.2 * α ≤ 0 := Iff.rfl

/-- Equivalence between feasibility in the risk-constrained program and existence of an auxiliary
threshold `t : ℝ` feasible for the epigraph reformulation. -/
theorem mem_rcpFeasibleSet_iff_exists_epigraph {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hInt : Integrable (fun ξ ↦ F (x, ξ)) ((P : ProbabilityMeasure Ξ) : Measure Ξ)) :
    x ∈ rcpFeasibleSet X P α F ↔ ∃ t : ℝ, (x, t) ∈ rcpEpigraphFeasibleSet X P α F := by
  rw [mem_rcpFeasibleSet_iff, tailCVaR_le_zero_iff_exists _ hα hInt]
  exact ⟨fun ⟨hx, t, ht⟩ ↦ ⟨t, hx, ht⟩, fun ⟨t, hx, ht⟩ ↦ ⟨hx, t, ht⟩⟩

/-- Extended-real optimal value `sInf {((inner ℝ c x : ℝ) : EReal) | x ∈ rcpFeasibleSet X P α F}`
of the risk-constrained program. -/
noncomputable def rcpOptimalValue (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : EReal :=
  sInf ((fun x ↦ ((inner ℝ c x : ℝ) : EReal)) '' rcpFeasibleSet X P α F)

/-- Definitional unfolding of `rcpOptimalValue`. -/
theorem rcpOptimalValue_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : rcpOptimalValue X c P α F =
      sInf ((fun x ↦ ((inner ℝ c x : ℝ) : EReal)) '' rcpFeasibleSet X P α F) := rfl

/-- Real-valued optimal value `sInf {inner ℝ c x | x ∈ rcpFeasibleSet X P α F}` of the
risk-constrained program. -/
noncomputable def rcpOptimalValueReal (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : ℝ :=
  sInf ((fun x ↦ inner ℝ c x) '' rcpFeasibleSet X P α F)

/-- Definitional unfolding of `rcpOptimalValueReal`. -/
theorem rcpOptimalValueReal_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : rcpOptimalValueReal X c P α F =
      sInf ((fun x ↦ inner ℝ c x) '' rcpFeasibleSet X P α F) := rfl

/-- Set of optimal solutions of the risk-constrained program minimizing `inner ℝ c` over
`rcpFeasibleSet X P α F`. -/
def rcpOptimizers (X : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
    (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ rcpFeasibleSet X P α F | ∀ y ∈ rcpFeasibleSet X P α F, inner ℝ c x ≤ inner ℝ c y}

/-- Definitional unfolding of `rcpOptimizers`. -/
theorem rcpOptimizers_def (X : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
    (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) :
    rcpOptimizers X c P α F =
      {x ∈ rcpFeasibleSet X P α F | ∀ y ∈ rcpFeasibleSet X P α F, inner ℝ c x ≤ inner ℝ c y} := rfl

/-- Membership characterization for `rcpOptimizers`. -/
@[simp, grind =] theorem mem_rcpOptimizers_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rcpOptimizers X c P α F ↔
      x ∈ rcpFeasibleSet X P α F ∧ ∀ y ∈ rcpFeasibleSet X P α F, inner ℝ c x ≤ inner ℝ c y :=
  Iff.rfl

private lemma sInf_ereal_eq_coe_of_isMin {E : Type*} {S : Set E} {f : E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ S) (hmin : ∀ y ∈ S, f x₀ ≤ f y) :
    sInf ((fun x ↦ ((f x : ℝ) : EReal)) '' S) = ((f x₀ : ℝ) : EReal) :=
  le_antisymm (sInf_le ⟨x₀, hx₀, rfl⟩)
    (le_sInf (by rintro _ ⟨y, hy, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hmin y hy)))

private lemma csInf_real_eq_of_isMin {E : Type*} {S : Set E} {f : E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ S) (hmin : ∀ y ∈ S, f x₀ ≤ f y) : sInf (f '' S) = f x₀ :=
  le_antisymm
    (csInf_le ⟨f x₀, by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy⟩ (Set.mem_image_of_mem f hx₀))
    (le_csInf ⟨f x₀, Set.mem_image_of_mem f hx₀⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy))

private lemma ereal_coe_sInf_image {E : Type*} {S : Set E} {f : E → ℝ}
    (hne : S.Nonempty) (hbdd : BddBelow (f '' S)) :
    ((sInf (f '' S) : ℝ) : EReal) = sInf ((fun x ↦ ((f x : ℝ) : EReal)) '' S) := by
  refine le_antisymm (le_sInf (by
    rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩))) ?_
  generalize hI : sInf ((fun x ↦ ((f x : ℝ) : EReal)) '' S) = I
  induction I using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr (le_csInf (hne.image f) (by
      rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mp (hI ▸ sInf_le ⟨x, hx, rfl⟩)))
  | top =>
    obtain ⟨x₀, hx₀⟩ := hne
    exact False.elim (EReal.coe_ne_top _
      (top_le_iff.mp (hI ▸ sInf_le (Set.mem_image_of_mem _ hx₀))))

/-- Any RCP optimizer `xStar ∈ rcpOptimizers X c P α F` attains `rcpOptimalValue X c P α F` in
`EReal`. -/
theorem rcpOptimalValue_eq_coe_of_mem_rcpOptimizers {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ rcpOptimizers X c P α F) :
    rcpOptimalValue X c P α F = ((inner ℝ c xStar : ℝ) : EReal) :=
  sInf_ereal_eq_coe_of_isMin hx.1 hx.2

/-- Any RCP optimizer `xStar ∈ rcpOptimizers X c P α F` attains `rcpOptimalValueReal X c P α F` in
`ℝ`. -/
theorem rcpOptimalValueReal_eq_of_mem_rcpOptimizers {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ rcpOptimizers X c P α F) :
    rcpOptimalValueReal X c P α F = inner ℝ c xStar := csInf_real_eq_of_isMin hx.1 hx.2

/-- When `rcpFeasibleSet X P α F` is nonempty and the linear objective `inner ℝ c` is bounded below
on it, `rcpOptimalValue` equals the coercion of `rcpOptimalValueReal` to `EReal`. -/
theorem rcpOptimalValue_eq_coe_rcpOptimalValueReal {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hne : (rcpFeasibleSet X P α F).Nonempty)
    (hbdd : BddBelow ((fun x ↦ inner ℝ c x) '' rcpFeasibleSet X P α F)) :
    rcpOptimalValue X c P α F = ((rcpOptimalValueReal X c P α F : ℝ) : EReal) :=
  (ereal_coe_sInf_image hne hbdd).symm

private lemma fst_image_rcpEpigraphFeasibleSet {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hInt : ∀ x ∈ X, Integrable (fun ξ ↦ F (x, ξ)) ((P : ProbabilityMeasure Ξ) : Measure Ξ)) :
    Prod.fst '' rcpEpigraphFeasibleSet X P α F = rcpFeasibleSet X P α F := by
  ext x; by_cases hx : x ∈ X
  · rw [mem_rcpFeasibleSet_iff_exists_epigraph hα (hInt x hx)]
    simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]
  · simp only [Set.mem_image, mem_rcpEpigraphFeasibleSet_iff, mem_rcpFeasibleSet_iff, hx,
      false_and]
    exact ⟨by rintro ⟨xt, hxt, rfl⟩; exact hx hxt.1, False.elim⟩

/-- Equality between `rcpOptimalValue` and the `EReal` optimal value of the epigraph reformulation
`rcpEpigraphFeasibleSet`. -/
theorem rcpOptimalValue_eq_epigraph {X : Set (EuclideanSpace ℝ (Fin n))}
    (c : EuclideanSpace ℝ (Fin n)) {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hInt : ∀ x ∈ X, Integrable (fun ξ ↦ F (x, ξ)) ((P : ProbabilityMeasure Ξ) : Measure Ξ)) :
    rcpOptimalValue X c P α F = sInf ((fun xt : EuclideanSpace ℝ (Fin n) × ℝ ↦
      ((inner ℝ c xt.1 : ℝ) : EReal)) '' rcpEpigraphFeasibleSet X P α F) := by
  rw [rcpOptimalValue_def, ← fst_image_rcpEpigraphFeasibleSet hα hInt, Set.image_image]

/-- Equality between `rcpOptimalValueReal` and the real-valued optimal value of the epigraph
reformulation `rcpEpigraphFeasibleSet`. -/
theorem rcpOptimalValueReal_eq_epigraph {X : Set (EuclideanSpace ℝ (Fin n))}
    (c : EuclideanSpace ℝ (Fin n)) {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hInt : ∀ x ∈ X, Integrable (fun ξ ↦ F (x, ξ)) ((P : ProbabilityMeasure Ξ) : Measure Ξ)) :
    rcpOptimalValueReal X c P α F = sInf ((fun xt : EuclideanSpace ℝ (Fin n) × ℝ ↦
      inner ℝ c xt.1) '' rcpEpigraphFeasibleSet X P α F) := by
  rw [rcpOptimalValueReal_def, ← fst_image_rcpEpigraphFeasibleSet hα hInt, Set.image_image]

end RCPDefs

section DRRCPDefs

variable {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ] [SecondCountableTopology Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ] {n : ℕ}

/-- Feasibility set of the data-driven `1`-Wasserstein distributionally robust risk-constrained
program (DRRCP) of radius `θ` around the empirical law of `ξ : Fin N → Ξ`. -/
def drrcpFeasibleSet (X : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ+) (ξ : Fin N → Ξ)
    (θ α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ sInf (Set.range fun t : ℝ ↦
    ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ))) ''
    wassersteinAmbiguityBall1 N ξ θ) ≤ 0}

/-- Definitional unfolding of `drrcpFeasibleSet`. -/
theorem drrcpFeasibleSet_def (X : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ+) (ξ : Fin N → Ξ)
    (θ α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : drrcpFeasibleSet X N ξ θ α F =
      {x ∈ X | sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ sInf (Set.range fun t : ℝ ↦
        ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ))) ''
        wassersteinAmbiguityBall1 N ξ θ) ≤ 0} := rfl

/-- Membership characterization for `drrcpFeasibleSet`. -/
@[simp, grind =] theorem mem_drrcpFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin n))} {N : ℕ+}
    {ξ : Fin N → Ξ} {θ α : ℝ} {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ drrcpFeasibleSet X N ξ θ α F ↔ x ∈ X ∧
      sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ sInf (Set.range fun t : ℝ ↦
        ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ))) ''
        wassersteinAmbiguityBall1 N ξ θ) ≤ 0 := Iff.rfl

/-- Worst-case auxiliary constraint function
`v̂_N(x, t) := sSup {∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂Q | Q ∈ wassersteinAmbiguityBall1 N ξ θ}`
of the epigraph DRRCP. -/
noncomputable def drrcpConstraintFn (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
    ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ)) ''
    wassersteinAmbiguityBall1 N ξ θ)

/-- Definitional unfolding of `drrcpConstraintFn`. -/
theorem drrcpConstraintFn_def (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : drrcpConstraintFn N ξ θ α F = fun x t ↦
      sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦ ∫ ω, (max (F (x, ω) + t) 0 - t * α)
        ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ)) '' wassersteinAmbiguityBall1 N ξ θ) := rfl

/-- Pointwise evaluation of `drrcpConstraintFn`. -/
@[simp, grind =] theorem drrcpConstraintFn_apply (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    drrcpConstraintFn N ξ θ α F x t = sSup ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
      ∫ ω, (max (F (x, ω) + t) 0 - t * α) ∂((Q : ProbabilityMeasure Ξ) : Measure Ξ)) ''
      wassersteinAmbiguityBall1 N ξ θ) := rfl

/-- Extended feasibility set `{(x, t) | x ∈ X ∧ drrcpConstraintFn N ξ θ α F x t ≤ 0}` of the
epigraph reformulation of the DRRCP. -/
def drrcpEpigraphFeasibleSet (X : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ+) (ξ : Fin N → Ξ)
    (θ α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {xt | xt.1 ∈ X ∧ drrcpConstraintFn N ξ θ α F xt.1 xt.2 ≤ 0}

/-- Definitional unfolding of `drrcpEpigraphFeasibleSet`. -/
theorem drrcpEpigraphFeasibleSet_def (X : Set (EuclideanSpace ℝ (Fin n))) (N : ℕ+)
    (ξ : Fin N → Ξ) (θ α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) :
    drrcpEpigraphFeasibleSet X N ξ θ α F =
      {xt | xt.1 ∈ X ∧ drrcpConstraintFn N ξ θ α F xt.1 xt.2 ≤ 0} := rfl

/-- Membership characterization for `drrcpEpigraphFeasibleSet`. -/
@[simp, grind =] theorem mem_drrcpEpigraphFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {N : ℕ+} {ξ : Fin N → Ξ} {θ α : ℝ} {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    {xt : EuclideanSpace ℝ (Fin n) × ℝ} : xt ∈ drrcpEpigraphFeasibleSet X N ξ θ α F ↔
      xt.1 ∈ X ∧ drrcpConstraintFn N ξ θ α F xt.1 xt.2 ≤ 0 := Iff.rfl

/-- Extended-real optimal value
`sInf {((inner ℝ c x : ℝ) : EReal) | x ∈ drrcpFeasibleSet X N ξ θ α F}` of the DRRCP. -/
noncomputable def drrcpOptimalValue (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : EReal :=
  sInf ((fun x ↦ ((inner ℝ c x : ℝ) : EReal)) '' drrcpFeasibleSet X N ξ θ α F)

/-- Definitional unfolding of `drrcpOptimalValue`. -/
theorem drrcpOptimalValue_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : drrcpOptimalValue X c N ξ θ α F =
      sInf ((fun x ↦ ((inner ℝ c x : ℝ) : EReal)) '' drrcpFeasibleSet X N ξ θ α F) := rfl

/-- Real-valued optimal value `sInf {inner ℝ c x | x ∈ drrcpFeasibleSet X N ξ θ α F}` of the
DRRCP. -/
noncomputable def drrcpOptimalValueReal (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : ℝ :=
  sInf ((fun x ↦ inner ℝ c x) '' drrcpFeasibleSet X N ξ θ α F)

/-- Definitional unfolding of `drrcpOptimalValueReal`. -/
theorem drrcpOptimalValueReal_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : EuclideanSpace ℝ (Fin n)) (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : drrcpOptimalValueReal X c N ξ θ α F =
      sInf ((fun x ↦ inner ℝ c x) '' drrcpFeasibleSet X N ξ θ α F) := rfl

/-- Set of optimal solutions of the DRRCP minimizing `inner ℝ c` over
`drrcpFeasibleSet X N ξ θ α F`. -/
def drrcpOptimizers (X : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
    (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ drrcpFeasibleSet X N ξ θ α F |
    ∀ y ∈ drrcpFeasibleSet X N ξ θ α F, inner ℝ c x ≤ inner ℝ c y}

/-- Definitional unfolding of `drrcpOptimizers`. -/
theorem drrcpOptimizers_def (X : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
    (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) :
    drrcpOptimizers X c N ξ θ α F = {x ∈ drrcpFeasibleSet X N ξ θ α F |
      ∀ y ∈ drrcpFeasibleSet X N ξ θ α F, inner ℝ c x ≤ inner ℝ c y} := rfl

/-- Membership characterization for `drrcpOptimizers`. -/
@[simp, grind =] theorem mem_drrcpOptimizers_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {N : ℕ+} {ξ : Fin N → Ξ} {θ α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ drrcpOptimizers X c N ξ θ α F ↔ x ∈ drrcpFeasibleSet X N ξ θ α F ∧
      ∀ y ∈ drrcpFeasibleSet X N ξ θ α F, inner ℝ c x ≤ inner ℝ c y := Iff.rfl

/-- Any DRRCP optimizer `xStar ∈ drrcpOptimizers X c N ξ θ α F` attains
`drrcpOptimalValue X c N ξ θ α F` in `EReal`. -/
theorem drrcpOptimalValue_eq_coe_of_mem_drrcpOptimizers {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {N : ℕ+} {ξ : Fin N → Ξ} {θ α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ drrcpOptimizers X c N ξ θ α F) :
    drrcpOptimalValue X c N ξ θ α F = ((inner ℝ c xStar : ℝ) : EReal) :=
  sInf_ereal_eq_coe_of_isMin hx.1 hx.2

/-- Any DRRCP optimizer `xStar ∈ drrcpOptimizers X c N ξ θ α F` attains
`drrcpOptimalValueReal X c N ξ θ α F` in `ℝ`. -/
theorem drrcpOptimalValueReal_eq_of_mem_drrcpOptimizers {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {N : ℕ+} {ξ : Fin N → Ξ} {θ α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ drrcpOptimizers X c N ξ θ α F) :
    drrcpOptimalValueReal X c N ξ θ α F = inner ℝ c xStar := csInf_real_eq_of_isMin hx.1 hx.2

/-- When `drrcpFeasibleSet X N ξ θ α F` is nonempty and `inner ℝ c` is bounded below on it,
`drrcpOptimalValue` equals the coercion of `drrcpOptimalValueReal` to `EReal`. -/
theorem drrcpOptimalValue_eq_coe_drrcpOptimalValueReal {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {N : ℕ+} {ξ : Fin N → Ξ} {θ α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hne : (drrcpFeasibleSet X N ξ θ α F).Nonempty)
    (hbdd : BddBelow ((fun x ↦ inner ℝ c x) '' drrcpFeasibleSet X N ξ θ α F)) :
    drrcpOptimalValue X c N ξ θ α F = ((drrcpOptimalValueReal X c N ξ θ α F : ℝ) : EReal) :=
  (ereal_coe_sInf_image hne hbdd).symm

end DRRCPDefs

/-! ### 2. Regularity Conditions for the DRRCP -/

section RegularityDef

variable {Ξ : Type*} [MetricSpace Ξ] {n : ℕ}

/-- Standing regularity predicate for the distributionally robust risk-constrained program:
joint continuity of `F`, convexity of `x ↦ F (x, ξ)` on `X` for each `ξ`, boundedness of
`ξ ↦ F (x, ξ)` for each `x ∈ X`, and uniform Lipschitz continuity in `ξ` over `X`. -/
def IsRegularDRRCP (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : Prop :=
  Continuous F ∧ (∀ ξ : Ξ, ConvexOn ℝ X (fun x ↦ F (x, ξ))) ∧
    (∀ x ∈ X, Bornology.IsBounded (Set.range fun ξ : Ξ ↦ F (x, ξ))) ∧
    ∃ L > 0, ∀ ξ ξ' : Ξ, ∀ x ∈ X, |F (x, ξ) - F (x, ξ')| ≤ L * dist ξ ξ'

/-- Definitional unfolding of `IsRegularDRRCP`. -/
theorem isRegularDRRCP_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) : IsRegularDRRCP X F =
      (Continuous F ∧ (∀ ξ : Ξ, ConvexOn ℝ X (fun x ↦ F (x, ξ))) ∧
        (∀ x ∈ X, Bornology.IsBounded (Set.range fun ξ : Ξ ↦ F (x, ξ))) ∧
        ∃ L > 0, ∀ ξ ξ' : Ξ, ∀ x ∈ X, |F (x, ξ) - F (x, ξ')| ≤ L * dist ξ ξ') := rfl

/-- Equivalence characterization of `IsRegularDRRCP`. -/
@[simp, grind =] theorem isRegularDRRCP_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} : IsRegularDRRCP X F ↔
      Continuous F ∧ (∀ ξ : Ξ, ConvexOn ℝ X (fun x ↦ F (x, ξ))) ∧
        (∀ x ∈ X, Bornology.IsBounded (Set.range fun ξ : Ξ ↦ F (x, ξ))) ∧
        ∃ L > 0, ∀ ξ ξ' : Ξ, ∀ x ∈ X, |F (x, ξ) - F (x, ξ')| ≤ L * dist ξ ξ' := Iff.rfl

end RegularityDef

end Papers.arxiv_2012_08850
