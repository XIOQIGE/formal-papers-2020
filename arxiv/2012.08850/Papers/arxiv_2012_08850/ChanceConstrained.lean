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

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Distributionally Robust Chance-Constrained Programs: Formulations and Semicontinuity

This module formalizes the chance-constrained program (CCP) and distributionally robust
chance-constrained program (DRCCP) formulations from Section IV of Cherukuri and Hota,
*Consistency of Distributionally Robust Risk- and Chance-Constrained Optimization under Wasserstein
Ambiguity Sets* (`arXiv:2012.08850v1`), proved under standard Lean axioms:

1. **Chance-Constrained Program Formulation**: satisfaction probability
   `Papers.arxiv_2012_08850.ccpProbFn`, feasible set
   `Papers.arxiv_2012_08850.ccpFeasibleSet`, right-tail Value-at-Risk characterization
   `Papers.arxiv_2012_08850.mem_ccpFeasibleSet_iff_tailVaR`, optimal values in `EReal` and `ℝ`
   (`Papers.arxiv_2012_08850.ccpOptimalValue`, `Papers.arxiv_2012_08850.ccpOptimalValueReal`),
   and optimizer set `Papers.arxiv_2012_08850.ccpOptimizers`.
2. **Semicontinuity and Continuity of Satisfaction Probability**: upper semicontinuity
   `Papers.arxiv_2012_08850.upperSemicontinuous_ccpProbFn`, closedness of
   `Papers.arxiv_2012_08850.ccpFeasibleSet` under jointly continuous `F`
   (`Papers.arxiv_2012_08850.isClosed_ccpFeasibleSet`), and continuity on `X` under zero-level
   nullity (`Papers.arxiv_2012_08850.continuousOn_ccpProbFn_of_measure_eq_zero`).
3. **Distributionally Robust Chance-Constrained Program Formulation**: worst-case satisfaction
   probability `Papers.arxiv_2012_08850.drccpProbFn`, feasible set
   `Papers.arxiv_2012_08850.drccpFeasibleSet` (with universal characterization
   `Papers.arxiv_2012_08850.mem_drccpFeasibleSet_iff_forall`), optimal values, optimizer set,
   closedness (`Papers.arxiv_2012_08850.isClosed_drccpFeasibleSet`), and Weierstrass
   compact-domain optimizer attainment
   (`Papers.arxiv_2012_08850.nonempty_drccpOptimizers_of_isCompact`).

## Main declarations

* `Papers.arxiv_2012_08850.ccpProbFn`, `Papers.arxiv_2012_08850.ccpProbFn_def`,
  `Papers.arxiv_2012_08850.ccpProbFn_apply`, `Papers.arxiv_2012_08850.ccpProbFn_nonneg`,
  `Papers.arxiv_2012_08850.ccpProbFn_le_one`.
* `Papers.arxiv_2012_08850.ccpFeasibleSet`, `Papers.arxiv_2012_08850.ccpFeasibleSet_def`,
  `Papers.arxiv_2012_08850.ccpFeasibleSet_subset`,
  `Papers.arxiv_2012_08850.mem_ccpFeasibleSet_iff`,
  `Papers.arxiv_2012_08850.mem_ccpFeasibleSet_iff_tailVaR`.
* `Papers.arxiv_2012_08850.ccpOptimalValue`, `Papers.arxiv_2012_08850.ccpOptimalValue_def`,
  `Papers.arxiv_2012_08850.ccpOptimalValue_apply`,
  `Papers.arxiv_2012_08850.ccpOptimalValueReal`,
  `Papers.arxiv_2012_08850.ccpOptimalValueReal_def`,
  `Papers.arxiv_2012_08850.ccpOptimalValueReal_apply`,
  `Papers.arxiv_2012_08850.ccpOptimizers`, `Papers.arxiv_2012_08850.ccpOptimizers_def`,
  `Papers.arxiv_2012_08850.ccpOptimizers_subset_ccpFeasibleSet`,
  `Papers.arxiv_2012_08850.mem_ccpOptimizers_iff`,
  `Papers.arxiv_2012_08850.mem_ccpOptimizers_iff_isMinOn`,
  `Papers.arxiv_2012_08850.ccpOptimalValueReal_eq_of_mem_ccpOptimizers`,
  `Papers.arxiv_2012_08850.ccpOptimalValue_eq_coe_of_mem_ccpOptimizers`.
* `Papers.arxiv_2012_08850.upperSemicontinuous_ccpProbFn`,
  `Papers.arxiv_2012_08850.isClosed_ccpFeasibleSet`,
  `Papers.arxiv_2012_08850.continuousOn_ccpProbFn_of_measure_eq_zero`.
* `Papers.arxiv_2012_08850.drccpProbFn`, `Papers.arxiv_2012_08850.drccpProbFn_def`,
  `Papers.arxiv_2012_08850.drccpProbFn_apply`,
  `Papers.arxiv_2012_08850.bddBelow_drccpProbFn_set`,
  `Papers.arxiv_2012_08850.drccpProbFn_nonneg`,
  `Papers.arxiv_2012_08850.drccpProbFn_le_of_mem`,
  `Papers.arxiv_2012_08850.drccpProbFn_le_one`.
* `Papers.arxiv_2012_08850.drccpFeasibleSet`,
  `Papers.arxiv_2012_08850.drccpFeasibleSet_def`,
  `Papers.arxiv_2012_08850.drccpFeasibleSet_subset`,
  `Papers.arxiv_2012_08850.mem_drccpFeasibleSet_iff`,
  `Papers.arxiv_2012_08850.mem_drccpFeasibleSet_iff_forall`,
  `Papers.arxiv_2012_08850.drccpFeasibleSet_subset_ccpFeasibleSet_of_mem`,
  `Papers.arxiv_2012_08850.isClosed_drccpFeasibleSet`.
* `Papers.arxiv_2012_08850.drccpOptimalValue`,
  `Papers.arxiv_2012_08850.drccpOptimalValue_def`,
  `Papers.arxiv_2012_08850.drccpOptimalValue_apply`,
  `Papers.arxiv_2012_08850.drccpOptimalValueReal`,
  `Papers.arxiv_2012_08850.drccpOptimalValueReal_def`,
  `Papers.arxiv_2012_08850.drccpOptimalValueReal_apply`,
  `Papers.arxiv_2012_08850.drccpOptimizers`, `Papers.arxiv_2012_08850.drccpOptimizers_def`,
  `Papers.arxiv_2012_08850.drccpOptimizers_subset_drccpFeasibleSet`,
  `Papers.arxiv_2012_08850.mem_drccpOptimizers_iff`,
  `Papers.arxiv_2012_08850.mem_drccpOptimizers_iff_isMinOn`,
  `Papers.arxiv_2012_08850.drccpOptimalValueReal_eq_of_mem_drccpOptimizers`,
  `Papers.arxiv_2012_08850.drccpOptimalValue_eq_coe_of_mem_drccpOptimizers`,
  `Papers.arxiv_2012_08850.nonempty_drccpOptimizers_of_isCompact`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2012.08850v1`), Section IV:

*  and : `ccpProbFn`, `ccpFeasibleSet`,
  `mem_ccpFeasibleSet_iff_tailVaR`, `ccpOptimalValue`, `ccpOptimalValueReal`, `ccpOptimizers`,
  `upperSemicontinuous_ccpProbFn`, `isClosed_ccpFeasibleSet`,
  `continuousOn_ccpProbFn_of_measure_eq_zero`.
*  and : `drccpProbFn`, `bddBelow_drccpProbFn_set`,
  `drccpFeasibleSet`, `mem_drccpFeasibleSet_iff_forall`, `isClosed_drccpFeasibleSet`,
  `drccpOptimalValue`, `drccpOptimalValueReal`, `drccpOptimizers`,
  `nonempty_drccpOptimizers_of_isCompact`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_08850

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Chance-Constrained Program Formulation -/

private lemma coe_sInf_eq_sInf_image {s : Set ℝ} (hs : s.Nonempty) (hbdd : BddBelow s) :
    ((sInf s : ℝ) : EReal) = sInf ((fun r : ℝ ↦ (r : EReal)) '' s) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨r, hr, rfl⟩; exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd hr)
  · have ⟨B, hB⟩ := hbdd
    have ⟨r₀, hr₀⟩ := hs
    set z : EReal := sInf ((fun r : ℝ ↦ (r : EReal)) '' s)
    have hz_ge : (B : EReal) ≤ z := by
      refine le_sInf ?_; rintro _ ⟨r, hr, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hB hr)
    have hz_bot : z ≠ ⊥ := fun h ↦ not_le_of_gt (EReal.bot_lt_coe B) (h ▸ hz_ge)
    have hz_top : z ≠ ⊤ := fun h ↦ not_le_of_gt (EReal.coe_lt_top r₀) (h ▸ sInf_le ⟨r₀, hr₀, rfl⟩)
    lift z to ℝ using ⟨hz_top, hz_bot⟩ with w hw
    exact EReal.coe_le_coe_iff.mpr
      (le_csInf hs fun r hr ↦ EReal.coe_le_coe_iff.mp (hw ▸ sInf_le ⟨r, hr, rfl⟩))

section CCPFormulation

variable {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] [PseudoEMetricSpace Ξ]

section Explicit

variable (X : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
  (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ)
  (x : EuclideanSpace ℝ (Fin n))

/-- Constraint satisfaction probability `x ↦ P(F(x, ξ) ≤ 0)` of a chance-constrained program
under a `1`-Wasserstein probability law `P`. -/
noncomputable def ccpProbFn : ℝ :=
  ((P : ProbabilityMeasure Ξ) : Measure Ξ).real {ξ : Ξ | F (x, ξ) ≤ 0}

/-- Definitional unfolding of `ccpProbFn`. -/
theorem ccpProbFn_def :
    ccpProbFn P F = fun x ↦ ((P : ProbabilityMeasure Ξ) : Measure Ξ).real {ξ | F (x, ξ) ≤ 0} := rfl

/-- Pointwise evaluation of `ccpProbFn`. -/
@[simp, grind =] theorem ccpProbFn_apply :
    ccpProbFn P F x = ((P : ProbabilityMeasure Ξ) : Measure Ξ).real {ξ | F (x, ξ) ≤ 0} := rfl

/-- `ccpProbFn P F x` is nonnegative. -/
theorem ccpProbFn_nonneg : 0 ≤ ccpProbFn P F x := measureReal_nonneg

/-- `ccpProbFn P F x` is at most `1`. -/
theorem ccpProbFn_le_one : ccpProbFn P F x ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Feasible set `{x ∈ X | 1 - α ≤ P(F(x, ξ) ≤ 0)}` of the chance-constrained program. -/
def ccpFeasibleSet : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ X | 1 - α ≤ ccpProbFn P F x}

/-- Definitional unfolding of `ccpFeasibleSet`. -/
theorem ccpFeasibleSet_def : ccpFeasibleSet X P α F = {x ∈ X | 1 - α ≤ ccpProbFn P F x} := rfl

/-- Every CCP-feasible decision lies in `X`. -/
theorem ccpFeasibleSet_subset : ccpFeasibleSet X P α F ⊆ X := fun _ hx ↦ hx.1

/-- Extended-real optimal value `inf_{x ∈ ccpFeasibleSet X P α F} ⟪c, x⟫` (`⊤` when infeasible). -/
noncomputable def ccpOptimalValue : EReal :=
  sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ((inner ℝ c x : ℝ) : EReal)) '' ccpFeasibleSet X P α F)

/-- Definitional unfolding of `ccpOptimalValue`. -/
theorem ccpOptimalValue_def : ccpOptimalValue X c P α = fun F ↦
    sInf ((fun x ↦ ((inner ℝ c x : ℝ) : EReal)) '' ccpFeasibleSet X P α F) := rfl

/-- Pointwise evaluation of `ccpOptimalValue`. -/
@[simp, grind =] theorem ccpOptimalValue_apply : ccpOptimalValue X c P α F =
    sInf ((fun x ↦ ((inner ℝ c x : ℝ) : EReal)) '' ccpFeasibleSet X P α F) := rfl

/-- Real-valued optimal value `sInf ((inner ℝ c) '' ccpFeasibleSet X P α F)` of the CCP. -/
noncomputable def ccpOptimalValueReal : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c x) '' ccpFeasibleSet X P α F)

/-- Definitional unfolding of `ccpOptimalValueReal`. -/
theorem ccpOptimalValueReal_def : ccpOptimalValueReal X c P α = fun F ↦
    sInf ((fun x ↦ inner ℝ c x) '' ccpFeasibleSet X P α F) := rfl

/-- Pointwise evaluation of `ccpOptimalValueReal`. -/
@[simp, grind =] theorem ccpOptimalValueReal_apply :
    ccpOptimalValueReal X c P α F = sInf ((fun x ↦ inner ℝ c x) '' ccpFeasibleSet X P α F) := rfl

/-- Set of optimal solutions of the chance-constrained program minimizing `y ↦ inner ℝ c y`. -/
def ccpOptimizers : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ ccpFeasibleSet X P α F | ∀ y ∈ ccpFeasibleSet X P α F, inner ℝ c x ≤ inner ℝ c y}

/-- Definitional unfolding of `ccpOptimizers`. -/
theorem ccpOptimizers_def : ccpOptimizers X c P α F =
    {x : EuclideanSpace ℝ (Fin n) | x ∈ ccpFeasibleSet X P α F ∧
      ∀ y : EuclideanSpace ℝ (Fin n), y ∈ ccpFeasibleSet X P α F → inner ℝ c x ≤ inner ℝ c y} := rfl

/-- Every CCP optimizer is CCP-feasible. -/
theorem ccpOptimizers_subset_ccpFeasibleSet : ccpOptimizers X c P α F ⊆ ccpFeasibleSet X P α F :=
  fun _ hx ↦ hx.1

end Explicit

section Implicit

variable {X : Set (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)}
  {P : TauCeti.WassersteinSpace 1 Ξ} {α : ℝ} {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
  {x : EuclideanSpace ℝ (Fin n)}

/-- Membership characterization for `ccpFeasibleSet`. -/
@[simp, grind =] theorem mem_ccpFeasibleSet_iff :
    x ∈ ccpFeasibleSet X P α F ↔ x ∈ X ∧ 1 - α ≤ ccpProbFn P F x := Iff.rfl

/-- Value-at-Risk reformulation of CCP feasibility: for `α ∈ Set.Ioo 0 1` and measurable
`ξ ↦ F(x, ξ)`, `x ∈ ccpFeasibleSet X P α F` holds iff `x ∈ X` and
`tailVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x, ξ)) ≤ 0`. -/
theorem mem_ccpFeasibleSet_iff_tailVaR (hα : α ∈ Set.Ioo 0 1)
    (hFx : Measurable fun ξ : Ξ ↦ F (x, ξ)) :
    x ∈ ccpFeasibleSet X P α F ↔
      x ∈ X ∧ tailVaR (P : ProbabilityMeasure Ξ) α (fun ξ ↦ F (x, ξ)) ≤ 0 := by
  rw [mem_ccpFeasibleSet_iff, ccpProbFn_apply,
    measureReal_le_zero_ge_iff_tailVaR_le_zero (P : ProbabilityMeasure Ξ) hα hFx]

/-- Membership characterization for `ccpOptimizers`. -/
@[simp, grind =] theorem mem_ccpOptimizers_iff :
    x ∈ ccpOptimizers X c P α F ↔
      x ∈ ccpFeasibleSet X P α F ∧ ∀ y ∈ ccpFeasibleSet X P α F, inner ℝ c x ≤ inner ℝ c y :=
  Iff.rfl

/-- Bridge characterizing `ccpOptimizers` via `IsMinOn`. -/
theorem mem_ccpOptimizers_iff_isMinOn :
    x ∈ ccpOptimizers X c P α F ↔
      x ∈ ccpFeasibleSet X P α F ∧
        IsMinOn (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y) (ccpFeasibleSet X P α F) x := by
  rw [mem_ccpOptimizers_iff, isMinOn_iff]

/-- At any optimizer `x ∈ ccpOptimizers X c P α F`,
`ccpOptimalValueReal X c P α F = inner ℝ c x`. -/
theorem ccpOptimalValueReal_eq_of_mem_ccpOptimizers (hx : x ∈ ccpOptimizers X c P α F) :
    ccpOptimalValueReal X c P α F = inner ℝ c x := by
  rw [ccpOptimalValueReal_apply]
  refine IsLeast.csInf_eq ⟨⟨x, hx.1, rfl⟩, ?_⟩; rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy

/-- At any optimizer `x ∈ ccpOptimizers X c P α F`,
`ccpOptimalValue X c P α F = ((inner ℝ c x : ℝ) : EReal)`. -/
theorem ccpOptimalValue_eq_coe_of_mem_ccpOptimizers (hx : x ∈ ccpOptimizers X c P α F) :
    ccpOptimalValue X c P α F = ((inner ℝ c x : ℝ) : EReal) := by
  have hne : ((fun y ↦ inner ℝ c y) '' ccpFeasibleSet X P α F).Nonempty := ⟨_, x, hx.1, rfl⟩
  have hbdd : BddBelow ((fun y ↦ inner ℝ c y) '' ccpFeasibleSet X P α F) := by
    refine ⟨inner ℝ c x, ?_⟩; rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy
  rw [← ccpOptimalValueReal_eq_of_mem_ccpOptimizers hx, ccpOptimalValueReal_apply,
    coe_sInf_eq_sInf_image hne hbdd, ← Set.image_comp]; rfl

end Implicit

end CCPFormulation

/-! ### 2. Semicontinuity and Continuity of Satisfaction Probability -/

section CCPSemicontinuity

variable {n : ℕ} {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ] [OpensMeasurableSpace Ξ]
  [PseudoEMetricSpace Ξ]

/-- Whenever `F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ` is jointly continuous, `ccpProbFn P F` is upper
semicontinuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem upperSemicontinuous_ccpProbFn (P : TauCeti.WassersteinSpace 1 Ξ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hF : Continuous F) :
    UpperSemicontinuous (ccpProbFn P F) := by
  let μ : Measure Ξ := ((P : ProbabilityMeasure Ξ) : Measure Ξ)
  rw [upperSemicontinuous_iff_isOpen_preimage]; intro r; rw [Metric.isOpen_iff]; intro x hx
  by_contra hnot; push Not at hnot
  have hseq : ∀ k : ℕ, ∃ y : EuclideanSpace ℝ (Fin n),
      dist y x < 1 / ((k : ℝ) + 1) ∧ r ≤ ccpProbFn P F y := fun k ↦ by
    obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.mp (hnot (1 / ((k : ℝ) + 1)) (by positivity))
    rw [Set.mem_preimage, Set.mem_Iio, not_lt] at hy_not
    exact ⟨y, Metric.mem_ball.mp hy_ball, hy_not⟩
  choose y hy_dist hy_ge using hseq
  have hy_lim : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk ↦ (hy_dist k).trans_le ?_⟩
    have hK' : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    rw [div_le_iff₀ (by positivity)]; nlinarith
  let A : ℕ → Set Ξ := fun k ↦ {ξ : Ξ | F (y k, ξ) ≤ 0}
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    (isClosed_Iic.preimage (hF.comp (continuous_const.prodMk continuous_id))).measurableSet
  let B : ℕ → Set Ξ := fun m ↦ ⋃ k ≥ m, A k
  have hB_meas : ∀ m : ℕ, MeasurableSet (B m) := fun m ↦
    MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hA_meas k
  have hB_anti : Antitone B := fun m₁ m₂ hm ξ hξ ↦ by
    rcases mem_iUnion₂.mp hξ with ⟨k, hk, hkA⟩; exact mem_iUnion₂.mpr ⟨k, hm.trans hk, hkA⟩
  have hInter_sub : (⋂ m : ℕ, B m) ⊆ {ξ : Ξ | F (x, ξ) ≤ 0} := fun ξ hξ ↦ by
    by_contra hpos; rw [Set.mem_ofPred_eq, not_le] at hpos
    have hcont_ξ : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ F (z, ξ) :=
      hF.comp (continuous_id.prodMk continuous_const)
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (((hcont_ξ.tendsto x).comp hy_lim).eventually (eventually_gt_nhds hpos))
    obtain ⟨k, hkM, hkA⟩ := mem_iUnion₂.mp (mem_iInter.mp hξ M)
    exact not_le_of_gt (hM k hkM) hkA
  have htend_real : Tendsto (fun m : ℕ ↦ μ.real (B m)) atTop (𝓝 (μ.real (⋂ m : ℕ, B m))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun m ↦ (hB_meas m).nullMeasurableSet) hB_anti
        ⟨0, measure_ne_top μ (B 0)⟩)
  have hB_ge : ∀ m : ℕ, r ≤ μ.real (B m) := fun m ↦
    (hy_ge m).trans (measureReal_mono (subset_iUnion₂ (s := fun k _ ↦ A k) m le_rfl))
  exact not_lt_of_ge ((ge_of_tendsto' htend_real hB_ge).trans (measureReal_mono hInter_sub)) hx

/-- For closed `X` and jointly continuous `F`, `ccpFeasibleSet X P α F` is closed. -/
theorem isClosed_ccpFeasibleSet {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    (P : TauCeti.WassersteinSpace 1 Ξ) (α : ℝ) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hF : Continuous F) : IsClosed (ccpFeasibleSet X P α F) :=
  hX.inter ((upperSemicontinuous_ccpProbFn P hF).isClosed_preimage (1 - α))

/-- If `F` is jointly continuous and `P {ξ | F(x, ξ) = 0} = 0` for every `x ∈ X`, then
`ccpProbFn P F` is continuous on `X`. -/
theorem continuousOn_ccpProbFn_of_measure_eq_zero {X : Set (EuclideanSpace ℝ (Fin n))}
    (P : TauCeti.WassersteinSpace 1 Ξ) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hF : Continuous F)
    (hzero : ∀ x ∈ X, ((P : ProbabilityMeasure Ξ) : Measure Ξ) {ξ : Ξ | F (x, ξ) = 0} = 0) :
    ContinuousOn (ccpProbFn P F) X := by
  let μ : Measure Ξ := ((P : ProbabilityMeasure Ξ) : Measure Ξ)
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun u x hux ↦ ?_
  have hx_val : Tendsto (fun k : ℕ ↦ (u k : EuclideanSpace ℝ (Fin n))) atTop
      (𝓝 (x : EuclideanSpace ℝ (Fin n))) := (continuous_subtype_val.tendsto x).comp hux
  let g : ℕ → Ξ → ℝ := fun k ξ ↦ {ω : Ξ | F (u k, ω) ≤ 0}.indicator (1 : Ξ → ℝ) ξ
  let g₀ : Ξ → ℝ := fun ξ ↦ {ω : Ξ | F (x, ω) ≤ 0}.indicator (1 : Ξ → ℝ) ξ
  have hmeas_set : ∀ z : EuclideanSpace ℝ (Fin n), MeasurableSet {ω : Ξ | F (z, ω) ≤ 0} :=
    fun z ↦ (isClosed_Iic.preimage (hF.comp (continuous_const.prodMk continuous_id))).measurableSet
  have hg_meas : ∀ k : ℕ, AEStronglyMeasurable (g k) μ := fun k ↦
    (measurable_const.indicator (hmeas_set (u k))).aestronglyMeasurable
  have hg_bound : ∀ k : ℕ, ∀ᵐ ξ ∂μ, ‖g k ξ‖ ≤ 1 := fun k ↦
    ae_of_all _ fun ξ ↦ by by_cases hξ : F (u k, ξ) ≤ 0 <;> simp [g, hξ]
  have hae : ∀ᵐ ξ ∂μ, F (x, ξ) ≠ 0 := by
    rw [ae_iff]; simpa only [Classical.not_not] using hzero x.1 x.2
  have hg_lim : ∀ᵐ ξ ∂μ, Tendsto (fun k : ℕ ↦ g k ξ) atTop (𝓝 (g₀ ξ)) := by
    filter_upwards [hae] with ξ hξ_ne
    have hcont_ξ : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ F (z, ξ) :=
      hF.comp (continuous_id.prodMk continuous_const)
    have ht_ξ : Tendsto (fun k : ℕ ↦ F (u k, ξ)) atTop (𝓝 (F (x, ξ))) :=
      (hcont_ξ.tendsto (x : EuclideanSpace ℝ (Fin n))).comp hx_val
    rcases lt_or_gt_of_ne hξ_ne with hneg | hpos
    · have hev := ht_ξ.eventually (eventually_lt_nhds hneg)
      rw [show g₀ ξ = 1 from Set.indicator_of_mem hneg.le _]
      exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ (Set.indicator_of_mem hk.le _).symm)
    · have hev := ht_ξ.eventually (eventually_gt_nhds hpos)
      rw [show g₀ ξ = 0 from Set.indicator_of_notMem (not_le_of_gt hpos) _]
      exact tendsto_const_nhds.congr'
        (hev.mono fun k hk ↦ (Set.indicator_of_notMem (not_le_of_gt hk) _).symm)
  have hint := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hg_meas
    (integrable_const 1) hg_bound hg_lim
  have heq_k : ∀ k : ℕ, ∫ ξ, g k ξ ∂μ = ccpProbFn P F (u k) := fun k ↦
    integral_indicator_one (hmeas_set (u k))
  have heq_0 : ∫ ξ, g₀ ξ ∂μ = ccpProbFn P F x := integral_indicator_one (hmeas_set x)
  simp_rw [heq_k, heq_0] at hint; exact hint

end CCPSemicontinuity

/-! ### 3. Distributionally Robust Chance-Constrained Program Formulation -/

section DRCCPFormulation

variable {n : ℕ} {Ξ : Type*} [MetricSpace Ξ] [CompleteSpace Ξ] [SecondCountableTopology Ξ]
  [MeasurableSpace Ξ] [BorelSpace Ξ]

section Explicit

variable (X : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
  (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ)
  (x : EuclideanSpace ℝ (Fin n))

/-- Worst-case constraint satisfaction probability
`inf_{Q ∈ wassersteinAmbiguityBall1 N ξ θ} Q(F(x, ω) ≤ 0)` of the DRCCP. -/
noncomputable def drccpProbFn : ℝ :=
  sInf ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
    ((Q : ProbabilityMeasure Ξ) : Measure Ξ).real {ω : Ξ | F (x, ω) ≤ 0}) ''
      wassersteinAmbiguityBall1 N ξ θ)

/-- Definitional unfolding of `drccpProbFn`. -/
theorem drccpProbFn_def :
    drccpProbFn N ξ θ F = fun x ↦ sInf ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
      ((Q : ProbabilityMeasure Ξ) : Measure Ξ).real {ω | F (x, ω) ≤ 0}) ''
        wassersteinAmbiguityBall1 N ξ θ) := rfl

/-- Pointwise evaluation of `drccpProbFn`. -/
@[simp, grind =] theorem drccpProbFn_apply :
    drccpProbFn N ξ θ F x = sInf ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
      ((Q : ProbabilityMeasure Ξ) : Measure Ξ).real {ω | F (x, ω) ≤ 0}) ''
        wassersteinAmbiguityBall1 N ξ θ) := rfl

/-- The set of satisfaction probabilities over `wassersteinAmbiguityBall1 N ξ θ` defining
`drccpProbFn N ξ θ F x` is bounded below by `0`. -/
theorem bddBelow_drccpProbFn_set : BddBelow ((fun Q : TauCeti.WassersteinSpace 1 Ξ ↦
    ((Q : ProbabilityMeasure Ξ) : Measure Ξ).real {ω : Ξ | F (x, ω) ≤ 0}) ''
      wassersteinAmbiguityBall1 N ξ θ) := by
  refine ⟨0, ?_⟩; rintro _ ⟨_, -, rfl⟩; exact measureReal_nonneg

/-- `drccpProbFn N ξ θ F x` is nonnegative. -/
theorem drccpProbFn_nonneg : 0 ≤ drccpProbFn N ξ θ F x :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ measureReal_nonneg

/-- Feasible set `{x ∈ X | 1 - α ≤ drccpProbFn N ξ θ F x}` of the DRCCP. -/
def drccpFeasibleSet : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ X | 1 - α ≤ drccpProbFn N ξ θ F x}

/-- Definitional unfolding of `drccpFeasibleSet`. -/
theorem drccpFeasibleSet_def :
    drccpFeasibleSet X N ξ θ α F = {x ∈ X | 1 - α ≤ drccpProbFn N ξ θ F x} := rfl

/-- Every DRCCP-feasible decision lies in `X`. -/
theorem drccpFeasibleSet_subset : drccpFeasibleSet X N ξ θ α F ⊆ X := fun _ hx ↦ hx.1

/-- Extended-real optimal value `inf_{x ∈ drccpFeasibleSet X N ξ θ α F} ⟪c, x⟫` (`⊤` if empty). -/
noncomputable def drccpOptimalValue : EReal :=
  sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ ((inner ℝ c x : ℝ) : EReal)) ''
    drccpFeasibleSet X N ξ θ α F)

/-- Definitional unfolding of `drccpOptimalValue`. -/
theorem drccpOptimalValue_def : drccpOptimalValue X c N ξ θ α = fun F ↦
    sInf ((fun x ↦ ((inner ℝ c x : ℝ) : EReal)) '' drccpFeasibleSet X N ξ θ α F) := rfl

/-- Pointwise evaluation of `drccpOptimalValue`. -/
@[simp, grind =] theorem drccpOptimalValue_apply : drccpOptimalValue X c N ξ θ α F =
    sInf ((fun x ↦ ((inner ℝ c x : ℝ) : EReal)) '' drccpFeasibleSet X N ξ θ α F) := rfl

/-- Real-valued optimal value `sInf ((inner ℝ c) '' drccpFeasibleSet X N ξ θ α F)` of the DRCCP. -/
noncomputable def drccpOptimalValueReal : ℝ :=
  sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c x) '' drccpFeasibleSet X N ξ θ α F)

/-- Definitional unfolding of `drccpOptimalValueReal`. -/
theorem drccpOptimalValueReal_def : drccpOptimalValueReal X c N ξ θ α = fun F ↦
    sInf ((fun x ↦ inner ℝ c x) '' drccpFeasibleSet X N ξ θ α F) := rfl

/-- Pointwise evaluation of `drccpOptimalValueReal`. -/
@[simp, grind =] theorem drccpOptimalValueReal_apply : drccpOptimalValueReal X c N ξ θ α F =
    sInf ((fun x ↦ inner ℝ c x) '' drccpFeasibleSet X N ξ θ α F) := rfl

/-- Set of optimal solutions of the DRCCP minimizing `y ↦ inner ℝ c y`. -/
def drccpOptimizers : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ drccpFeasibleSet X N ξ θ α F | ∀ y ∈ drccpFeasibleSet X N ξ θ α F, inner ℝ c x ≤ inner ℝ c y}

/-- Definitional unfolding of `drccpOptimizers`. -/
theorem drccpOptimizers_def : drccpOptimizers X c N ξ θ α F =
    {x : EuclideanSpace ℝ (Fin n) | x ∈ drccpFeasibleSet X N ξ θ α F ∧
      ∀ y : EuclideanSpace ℝ (Fin n), y ∈ drccpFeasibleSet X N ξ θ α F →
        inner ℝ c x ≤ inner ℝ c y} := rfl

/-- Every DRCCP optimizer is DRCCP-feasible. -/
theorem drccpOptimizers_subset_drccpFeasibleSet :
    drccpOptimizers X c N ξ θ α F ⊆ drccpFeasibleSet X N ξ θ α F := fun _ hx ↦ hx.1

end Explicit

section Implicit

/-- Every distribution `Q ∈ wassersteinAmbiguityBall1 N ξ θ` upper-bounds `drccpProbFn N ξ θ F x`
by `ccpProbFn Q F x`. -/
theorem drccpProbFn_le_of_mem {N : ℕ+} {ξ : Fin N → Ξ} {θ : ℝ}
    {Q : TauCeti.WassersteinSpace 1 Ξ} (hQ : Q ∈ wassersteinAmbiguityBall1 N ξ θ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    drccpProbFn N ξ θ F x ≤ ccpProbFn Q F x :=
  csInf_le (bddBelow_drccpProbFn_set N ξ θ F x) ⟨Q, hQ, rfl⟩

/-- `drccpProbFn N ξ θ F x` is at most `1`. -/
theorem drccpProbFn_le_one (N : ℕ+) (ξ : Fin N → Ξ) (θ : ℝ)
    (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    drccpProbFn N ξ θ F x ≤ 1 := by
  rcases lt_or_ge θ 0 with hθ | hθ
  · rw [drccpProbFn_apply, wassersteinAmbiguityBall1_def, Metric.closedBall_eq_empty.mpr hθ,
      Set.image_empty, Real.sInf_empty]; exact zero_le_one
  · exact (drccpProbFn_le_of_mem (empiricalWasserstein1_mem_wassersteinAmbiguityBall1 N ξ hθ) F x)
      |>.trans (ccpProbFn_le_one _ F x)

/-- Membership characterization for `drccpFeasibleSet`. -/
@[simp, grind =] theorem mem_drccpFeasibleSet_iff {X : Set (EuclideanSpace ℝ (Fin n))} {N : ℕ+}
    {ξ : Fin N → Ξ} {θ α : ℝ} {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ drccpFeasibleSet X N ξ θ α F ↔ x ∈ X ∧ 1 - α ≤ drccpProbFn N ξ θ F x := Iff.rfl

/-- Universal-quantifier characterization of DRCCP feasibility for nonnegative radius `0 ≤ θ`. -/
theorem mem_drccpFeasibleSet_iff_forall {X : Set (EuclideanSpace ℝ (Fin n))} {N : ℕ+}
    {ξ : Fin N → Ξ} {θ α : ℝ} (hθ : 0 ≤ θ) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ drccpFeasibleSet X N ξ θ α F ↔
      x ∈ X ∧ ∀ Q ∈ wassersteinAmbiguityBall1 N ξ θ,
        1 - α ≤ ((Q : ProbabilityMeasure Ξ) : Measure Ξ).real {ω : Ξ | F (x, ω) ≤ 0} := by
  rw [mem_drccpFeasibleSet_iff, drccpProbFn_apply,
    le_csInf_iff (bddBelow_drccpProbFn_set N ξ θ F x)
      ((nonempty_wassersteinAmbiguityBall1 N ξ hθ).image _)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Whenever `P ∈ wassersteinAmbiguityBall1 N ξ θ`, every DRCCP-feasible point is CCP-feasible. -/
theorem drccpFeasibleSet_subset_ccpFeasibleSet_of_mem {X : Set (EuclideanSpace ℝ (Fin n))}
    {P : TauCeti.WassersteinSpace 1 Ξ} {N : ℕ+} {ξ : Fin N → Ξ} {θ : ℝ}
    (hP : P ∈ wassersteinAmbiguityBall1 N ξ θ) (α : ℝ) (F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ) :
    drccpFeasibleSet X N ξ θ α F ⊆ ccpFeasibleSet X P α F :=
  fun x hx ↦ ⟨hx.1, hx.2.trans (drccpProbFn_le_of_mem hP F x)⟩

/-- For closed `X` and jointly continuous `F`, `drccpFeasibleSet X N ξ θ α F` is closed. -/
theorem isClosed_drccpFeasibleSet {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ) {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ}
    (hF : Continuous F) : IsClosed (drccpFeasibleSet X N ξ θ α F) := by
  rcases lt_or_ge θ 0 with hθ | hθ
  · have hconst : ∀ x : EuclideanSpace ℝ (Fin n), drccpProbFn N ξ θ F x = 0 := fun x ↦ by
      rw [drccpProbFn_apply, wassersteinAmbiguityBall1_def, Metric.closedBall_eq_empty.mpr hθ,
        Set.image_empty, Real.sInf_empty]
    have heq : drccpFeasibleSet X N ξ θ α F = X ∩ {x | 1 - α ≤ 0} := by
      ext x; rw [mem_drccpFeasibleSet_iff, hconst x]; rfl
    exact heq ▸ hX.inter isClosed_const
  · have heq : drccpFeasibleSet X N ξ θ α F =
        X ∩ ⋂ Q ∈ wassersteinAmbiguityBall1 N ξ θ, ccpFeasibleSet X Q α F := by
      ext x; rw [mem_drccpFeasibleSet_iff_forall hθ]
      simp only [Set.mem_inter_iff, Set.mem_iInter, mem_ccpFeasibleSet_iff, ccpProbFn_apply]
      exact ⟨fun ⟨hx, hQ⟩ ↦ ⟨hx, fun Q hQm ↦ ⟨hx, hQ Q hQm⟩⟩,
        fun ⟨hx, hQ⟩ ↦ ⟨hx, fun Q hQm ↦ (hQ Q hQm).2⟩⟩
    exact heq ▸ hX.inter (isClosed_biInter fun Q _ ↦ isClosed_ccpFeasibleSet hX Q α hF)

/-- Membership characterization for `drccpOptimizers`. -/
@[simp, grind =] theorem mem_drccpOptimizers_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {N : ℕ+} {ξ : Fin N → Ξ} {θ α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ drccpOptimizers X c N ξ θ α F ↔
      x ∈ drccpFeasibleSet X N ξ θ α F ∧
        ∀ y ∈ drccpFeasibleSet X N ξ θ α F, inner ℝ c x ≤ inner ℝ c y := Iff.rfl

/-- Bridge characterizing `drccpOptimizers` via `IsMinOn`. -/
theorem mem_drccpOptimizers_iff_isMinOn {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {N : ℕ+} {ξ : Fin N → Ξ} {θ α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ drccpOptimizers X c N ξ θ α F ↔
      x ∈ drccpFeasibleSet X N ξ θ α F ∧
        IsMinOn (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y)
          (drccpFeasibleSet X N ξ θ α F) x := by
  rw [mem_drccpOptimizers_iff, isMinOn_iff]

/-- At any optimizer `x ∈ drccpOptimizers X c N ξ θ α F`,
`drccpOptimalValueReal X c N ξ θ α F = inner ℝ c x`. -/
theorem drccpOptimalValueReal_eq_of_mem_drccpOptimizers {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {N : ℕ+} {ξ : Fin N → Ξ} {θ α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ drccpOptimizers X c N ξ θ α F) :
    drccpOptimalValueReal X c N ξ θ α F = inner ℝ c x := by
  rw [drccpOptimalValueReal_apply]
  refine IsLeast.csInf_eq ⟨⟨x, hx.1, rfl⟩, ?_⟩; rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy

/-- At any optimizer `x ∈ drccpOptimizers X c N ξ θ α F`,
`drccpOptimalValue X c N ξ θ α F = ((inner ℝ c x : ℝ) : EReal)`. -/
theorem drccpOptimalValue_eq_coe_of_mem_drccpOptimizers {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {N : ℕ+} {ξ : Fin N → Ξ} {θ α : ℝ}
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ drccpOptimizers X c N ξ θ α F) :
    drccpOptimalValue X c N ξ θ α F = ((inner ℝ c x : ℝ) : EReal) := by
  have hne : ((fun y ↦ inner ℝ c y) '' drccpFeasibleSet X N ξ θ α F).Nonempty := ⟨_, x, hx.1, rfl⟩
  have hbdd : BddBelow ((fun y ↦ inner ℝ c y) '' drccpFeasibleSet X N ξ θ α F) := by
    refine ⟨inner ℝ c x, ?_⟩; rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy
  rw [← drccpOptimalValueReal_eq_of_mem_drccpOptimizers hx, drccpOptimalValueReal_apply,
    coe_sInf_eq_sInf_image hne hbdd, ← Set.image_comp]; rfl

/-- Weierstrass optimizer attainment for DRCCP on compact `X` with continuous `F`. -/
theorem nonempty_drccpOptimizers_of_isCompact {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsCompact X) (c : EuclideanSpace ℝ (Fin n)) (N : ℕ+) (ξ : Fin N → Ξ) (θ α : ℝ)
    {F : EuclideanSpace ℝ (Fin n) × Ξ → ℝ} (hF : Continuous F)
    (hne : (drccpFeasibleSet X N ξ θ α F).Nonempty) :
    (drccpOptimizers X c N ξ θ α F).Nonempty := by
  have hK : IsCompact (drccpFeasibleSet X N ξ θ α F) :=
    hX.of_isClosed_subset (isClosed_drccpFeasibleSet hX.isClosed N ξ θ α hF)
      (drccpFeasibleSet_subset X N ξ θ α F)
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y :=
    continuous_const.inner continuous_id
  obtain ⟨x, hx_mem, hx_min⟩ := hK.exists_isMinOn hne hcont.continuousOn
  exact ⟨x, mem_drccpOptimizers_iff_isMinOn.mpr ⟨hx_mem, hx_min⟩⟩

end Implicit

end DRCCPFormulation

end Papers.arxiv_2012_08850
