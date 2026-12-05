module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Yugeng Xi, Yunwen
   Xu, "Data-driven approximation for feasible regions in nonlinear model predictive control",
   arXiv:2012.03428, https://arxiv.org/abs/2012.03428. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03428.GridFeasibilityOracle
public import Papers.arxiv_2012_03428.UniversalKernel
public import Papers.arxiv_2012_03428.RobustTubeFeasibility
public import Papers.arxiv_2012_03428.SVMOptimization
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Superlevel Representations and Primal SVM Empirical Consistency

This module formalizes the smooth zero-superlevel boundary representation (Assumption 4),
standing-hypothesis counterexamples to the literal statement of Theorem 1, asymptotic empirical
consistency of soft-margin SVM primal minimizers (Section 3.3, Theorem 1), and segment frontier
localization from Yuanqiang Zhou, Dewei Li, Yugeng Xi, and Yunwen Xu, *"Data-driven approximation
for feasible regions in nonlinear model predictive control"*, `arXiv:2012.03428` (2020-12-06),
proved under standard Lean axioms. Core-sample SVM sign separation and Section 4.2 robust NMPC
integration continue in `Papers.arxiv_2012_03428.SVMCoreConvergence` and
`Papers.arxiv_2012_03428.RobustNMPCIntegration`.

## Main declarations

* `Papers.arxiv_2012_03428.IsSmoothLevelSetRep`,
  `Papers.arxiv_2012_03428.isSmoothLevelSetRep_smul_pos`,
  `Papers.arxiv_2012_03428.isSmoothLevelSetRep_closedBall_finOne_quadratic`,
  `Papers.arxiv_2012_03428.not_isCompact_strictSuperlevel_unitInterval`,
  `Papers.arxiv_2012_03428.empty_strictSublevel_of_isFullFeasibleRegion`,
  `Papers.arxiv_2012_03428.not_theorem1_literal_under_all_assumptions`: smooth zero-superlevel
  representation (Assumption 4) and full standing-hypothesis counterexamples to literal Theorem 1.
* `Papers.arxiv_2012_03428.exists_kolmogorov_classifier_empirical_consistent`,
  `Papers.arxiv_2012_03428.svm_primal_minimizer_empirical_consistent`: universal RKHS margin
  separation and asymptotic empirical consistency of every soft-margin SVM primal minimizer
  (`IsSVMPrimalMinimizer`) for any penalty `L > 0`.
* `Papers.arxiv_2012_03428.exists_mem_frontier_segment_of_mem_of_notMem`: segment frontier
  intersection between feasible and infeasible states.

## Source correspondence

* Section 3.3, Assumption 4 (`root.tex`, lines 274–279): `IsSmoothLevelSetRep`.
* Section 3.3, Theorem 1 (`root.tex`, lines 459–466):
  `not_theorem1_literal_under_all_assumptions`,
  `exists_kolmogorov_classifier_empirical_consistent`, and
  `svm_primal_minimizer_empirical_consistent`.

## Formalization notes

* Section 3.3, Assumption 4 (`root.tex`, lines 274–279) and Theorem 1 (lines 459–466,
  `arXiv:2012.03428`):
  1. Positive scaling `φ ↦ c * φ` (`c > 0`) preserves `IsSmoothLevelSetRep`
     (`isSmoothLevelSetRep_smul_pos`), so Assumption 4 leaves the scale of `φ` unnormalized and
     pointwise convergence `φ_N x → φ x` cannot hold for an arbitrary representative `φ`.
  2. Strict superlevel sets `{x ∈ X | ε < φ x}` of continuous `φ` are relatively open rather than
     compact (`not_isCompact_strictSuperlevel_unitInterval` on `[-1, 1]` with `φ(x) = 1 - x²`,
     `ε = 1 / 2`).
  3. On a compact hypercube `X = [-1, 1]` with full feasible region `F = X`, `φ(x) = 1 - x²`
     satisfies `IsSmoothLevelSetRep X X φ` while `{x ∈ X | φ x < -ε} = ∅` for every `ε > 0`
     (`empty_strictSublevel_of_isFullFeasibleRegion`), and every dual SVM minimizer has `α_k = 0`
     under all five standing assumptions (`not_theorem1_literal_under_all_assumptions`).
-/

public section

namespace Papers.arxiv_2012_03428

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators InnerProductSpace Topology

/-! ### 1. Smooth Superlevel Representation and Assumption 4 / Theorem 1 Counterexamples -/

section SmoothLevelSet

/-- Smooth zero-superlevel boundary representation (Assumption 4): `φ` is `C¹` on
`EuclideanSpace ℝ (Fin n)` and `interior F = {x ∈ X | 0 < φ x}`. -/
@[expose] def IsSmoothLevelSetRep {n : ℕ} (X F : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ interior F = {x ∈ X | 0 < φ x}

/-- Definitional equality for `IsSmoothLevelSetRep`. -/
theorem isSmoothLevelSetRep_def {n : ℕ} (X F : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSmoothLevelSetRep X F φ = (ContDiff ℝ 1 φ ∧ interior F = {x ∈ X | 0 < φ x}) := rfl

@[simp, grind =] theorem isSmoothLevelSetRep_iff {n : ℕ}
    {X F : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSmoothLevelSetRep X F φ ↔ ContDiff ℝ 1 φ ∧ interior F = {x ∈ X | 0 < φ x} := Iff.rfl

/-- Positive scaling `φ ↦ c * φ` (`c > 0`) preserves `IsSmoothLevelSetRep X F`, showing that
Assumption 4 does not normalize the scale of `φ`. -/
theorem isSmoothLevelSetRep_smul_pos {n : ℕ} {X F : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} (hc : 0 < c) :
    IsSmoothLevelSetRep X F φ ↔ IsSmoothLevelSetRep X F (fun x ↦ c * φ x) := by
  simp only [isSmoothLevelSetRep_iff]
  refine and_congr ⟨fun hφ ↦ contDiff_const.mul hφ, fun hφc ↦ ?_⟩ ?_
  · have heq : φ = fun x ↦ c⁻¹ * (c * φ x) := by ext x; rw [inv_mul_cancel_left₀ hc.ne']
    rw [heq]; exact contDiff_const.mul hφc
  · have hset : {x ∈ X | 0 < φ x} = {x ∈ X | 0 < c * φ x} := by
      ext x; simp only [Set.mem_ofPred_eq, mul_pos_iff_of_pos_left hc]
    rw [hset]

private lemma norm_single_finOne (r : ℝ) :
    ‖(EuclideanSpace.single (0 : Fin 1) r : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_single 2 (β := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) r

/-- Quadratic smooth zero-superlevel representation `x ↦ R ^ 2 - (x 0) ^ 2` for the 1D closed
ball `Metric.closedBall 0 R` inside the symmetric hypercube `[-M, M]` (`0 < R ≤ M`). -/
theorem isSmoothLevelSetRep_closedBall_finOne_quadratic {R M : ℝ} (hR : 0 < R) (hRM : R ≤ M) :
    IsSmoothLevelSetRep (stateHypercube (fun _ : Fin 1 ↦ -M) (fun _ ↦ M))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)
      (fun x ↦ R ^ 2 - (x 0) ^ 2) := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -M) (fun _ ↦ M)
  let F : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 R
  have hproj_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hF_eq : F = stateHypercube (fun _ ↦ -R) (fun _ ↦ R) :=
    (stateHypercube_symm_eq_closedBall_fin_one R).symm
  refine ⟨contDiff_const.sub (hproj_cd.pow 2), Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hxF : x ∈ F := interior_subset hx
    have hxX : x ∈ X := fun i ↦ by
      rw [hF_eq] at hxF; have h := hxF i; exact ⟨by linarith [h.1], by linarith [h.2]⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let δ : ℝ := min (r / 2) (R / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos hR)
    have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hp_mem : x + EuclideanSpace.single 0 δ ∈ F := hball (mem_ball.mpr <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_single_finOne, abs_of_pos hδ_pos]; exact hδ_lt_r)
    have hm_mem : x - EuclideanSpace.single 0 δ ∈ F := hball (mem_ball.mpr <| by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_single_finOne, abs_of_pos hδ_pos]
      exact hδ_lt_r)
    rw [hF_eq] at hp_mem hm_mem
    have hp_le : x 0 + δ ≤ R := by simpa using (mem_stateHypercube_iff.mp hp_mem 0).2
    have hm_ge : -R ≤ x 0 - δ := by simpa using (mem_stateHypercube_iff.mp hm_mem 0).1
    exact ⟨hxX, by nlinarith⟩
  · intro x hx
    let U : Set (EuclideanSpace ℝ (Fin 1)) :=
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ⁻¹' Set.Ioo (-R) R
    have hU_open : IsOpen U := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
    have hUF : U ⊆ F := fun y hy ↦ by
      rw [hF_eq]; intro i; fin_cases i; exact Ioo_subset_Icc_self hy
    have hpos : 0 < R ^ 2 - (x 0) ^ 2 := hx.2
    exact interior_maximal hUF hU_open ⟨by nlinarith, by nlinarith⟩

/-- On `X = [-1, 1]` in `EuclideanSpace ℝ (Fin 1)` with `φ x = 1 - (x 0) ^ 2` and `ε = 1 / 2`,
`IsSmoothLevelSetRep X X φ` holds and `{x ∈ X | ε < φ x}` is nonempty and relatively open in `X`,
yet not compact. -/
theorem not_isCompact_strictSuperlevel_unitInterval :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ 1)
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
    let ε : ℝ := 1 / 2
    let Fpos : Set (EuclideanSpace ℝ (Fin 1)) := {x ∈ X | ε < φ x}
    IsSmoothLevelSetRep X X φ ∧ Fpos.Nonempty ∧
      IsOpen ((Subtype.val : ↥X → EuclideanSpace ℝ (Fin 1)) ⁻¹' Fpos) ∧ ¬ IsCompact Fpos := by
  dsimp only
  let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ 1)
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
  let Fpos : Set (EuclideanSpace ℝ (Fin 1)) := {x ∈ X | (1 / 2 : ℝ) < φ x}
  have hrep : IsSmoothLevelSetRep X X φ := by
    have h := isSmoothLevelSetRep_closedBall_finOne_quadratic (R := 1) (M := 1) one_pos le_rfl
    simpa only [X, φ, ← stateHypercube_symm_eq_closedBall_fin_one, one_pow] using h
  have hne : Fpos.Nonempty := ⟨0, fun i ↦ by fin_cases i; simp, by dsimp only [φ]; norm_num⟩
  have hopen : IsOpen ((Subtype.val : ↥X → EuclideanSpace ℝ (Fin 1)) ⁻¹' Fpos) := by
    have hFpos_eq : Fpos = φ ⁻¹' Set.Ioi (1 / 2) := by
      ext x; simp only [Fpos, φ, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
      fin_cases i; simp only [Fin.zero_eta]; exact ⟨by nlinarith, by nlinarith⟩
    rw [hFpos_eq]
    exact (isOpen_Ioi.preimage hrep.1.continuous).preimage continuous_subtype_val
  have hnot_comp : ¬ IsCompact Fpos := by
    intro hcomp
    have hclosed : IsClosed Fpos := hcomp.isClosed
    let s : ℝ := Real.sqrt (1 / 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hs_sq : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hs_lt_one : s < 1 := by nlinarith
    let z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 s
    have hz_not : z ∉ Fpos := fun hz ↦ by
      have hgt : (1 / 2 : ℝ) < 1 - (z 0) ^ 2 := hz.2
      simp only [z, PiLp.single_apply, ↓reduceIte] at hgt; linarith
    have hz_cl : z ∈ closure Fpos := by
      rw [Metric.mem_closure_iff]; intro r hr
      let δ : ℝ := min (r / 2) (s / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos hs_pos)
      have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
      have hδ_lt_s : δ < s := (min_le_right _ _).trans_lt (half_lt_self hs_pos)
      let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (s - δ)
      have hy0 : y 0 = s - δ := by simp [y]
      have hy_mem : y ∈ Fpos := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i; simp only [Fin.zero_eta, hy0]; exact ⟨by linarith, by linarith⟩
        · dsimp only [φ]; rw [hy0]; nlinarith
      refine ⟨y, hy_mem, ?_⟩
      have hsub : z - y = EuclideanSpace.single 0 δ := by ext i; fin_cases i; simp [z, y]
      rw [dist_eq_norm, hsub, norm_single_finOne, abs_of_pos hδ_pos]; exact hδ_lt_r
    rw [hclosed.closure_eq] at hz_cl; exact hz_not hz_cl
  exact ⟨hrep, hne, hopen, hnot_comp⟩

/-- On the compact hypercube `X = [-1, 1]` with full feasible region `F = X`, `φ x = 1 - (x 0) ^ 2`
satisfies `IsSmoothLevelSetRep X X φ` while the strict sublevel set `{x ∈ X | φ x < -ε}` is empty
for every `ε > 0`. -/
theorem empty_strictSublevel_of_isFullFeasibleRegion :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ 1)
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
    IsHypercubeStateSet (fun _ ↦ -1) (fun _ ↦ 1) X ∧
      IsFullFeasibleRegion X X ∧
      IsSmoothLevelSetRep X X φ ∧
      ∀ ε : ℝ, 0 < ε → {x ∈ X | φ x < -ε} = ∅ := by
  dsimp only
  let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ 1)
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
  have hX : IsHypercubeStateSet (fun _ : Fin 1 ↦ -1) (fun _ ↦ 1) X :=
    isHypercubeStateSet_iff.mpr ⟨rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hrep : IsSmoothLevelSetRep X X φ := by
    have h := isSmoothLevelSetRep_closedBall_finOne_quadratic (R := 1) (M := 1) one_pos le_rfl
    simpa only [X, φ, ← stateHypercube_symm_eq_closedBall_fin_one, one_pow] using h
  refine ⟨hX, rfl, hrep, fun ε hε ↦ ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hlt
  have hx0 := hx 0
  nlinarith [hx0.1, hx0.2]

/-- **Standing-hypothesis refutation of literal Theorem 1**: on `EuclideanSpace ℝ (Fin 1)` with
`X = U = [-1, 1]`, `W = closedBall 0 (1 / 4)`, `F x u w = -x + u + w`, `Ω = X`, `T = 1`,
`Ψ x u = ‖x‖ ^ 2 + ‖u‖ ^ 2`, `Φ x = ‖x‖ ^ 2`, `κ = 0`, `φ₁ x = 1 - (x 0) ^ 2`,
`φ₂ x = 2 * (1 - (x 0) ^ 2)`, `pts = affineHaltonSeq (-1) 1`, and `K = gaussianRBFKernel 1`, all
five standing assumptions and kernel universality hold, yet for every penalty `L > 0`, every
sequence of dual SVM minimizers `α` has `α N k = 0` on `Finset.Icc 1 N`, the resulting SVM
decision function cannot converge pointwise to `φ₁` on `X`, its decision boundary never equals
`frontier F_nom`, and no single sequence of functions can converge simultaneously to both `φ₁`
and `φ₂` at `0`. -/
theorem not_theorem1_literal_under_all_assumptions :
    let a : Fin 1 → ℝ := fun _ ↦ -1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube a b
    let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube a b
    let w_bar : ℝ := 1 / 4
    let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) := fun x u w ↦ -x + u + w
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := X
    let F_nom : Set (EuclideanSpace ℝ (Fin 1)) := feasibleRegion (nominalField F) X U Ω 1
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2
    let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let φ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
    let φ₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * (1 - (x 0) ^ 2)
    let pts : ℕ → EuclideanSpace ℝ (Fin 1) := affineHaltonSeq a b
    let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := gaussianRBFKernel 1
    IsHypercubeStateSet a b X ∧ IsInputConstraintSet U ∧ W = disturbanceBox w_bar ∧
      IsPerturbedLipschitzOn F X U W 1 id ∧
      IsStageCostOn Ψ X U (fun r ↦ r ^ 2) 0 2 ∧
      IsContinuousTerminalCostOn (nominalField F) Ψ Φ Ω (fun r ↦ r ^ 2) (fun r ↦ r ^ 2) κ 2 ∧
      IsSmoothLevelSetRep X F_nom φ₁ ∧ IsSmoothLevelSetRep X F_nom φ₂ ∧
      IsLowDiscrepancySeq X pts ∧
      TauCeti.IsUniversalKernel (fun u v : ↥X ↦ K u.1 v.1) ∧
      (∀ L : ℝ, 0 < L → ∀ (α : ℕ → ℕ → ℝ) (v : ℕ → ℝ),
        (∀ N, IsSVMDualMinimizer K F_nom pts N L (α N)) →
        (∀ N, ∀ k ∈ Finset.Icc 1 N, α N k = 0) ∧
        ¬ (∀ x ∈ X, Tendsto (fun N ↦ svmDecisionFunction K F_nom pts N (α N) (v N) x)
          atTop (nhds (φ₁ x))) ∧
        ∀ N, svmDecisionBoundary X K F_nom pts N (α N) (v N) ≠ frontier F_nom) ∧
      ∀ g : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ,
        ¬ (Tendsto (fun N ↦ g N 0) atTop (nhds (φ₁ 0)) ∧
          Tendsto (fun N ↦ g N 0) atTop (nhds (φ₂ 0))) := by
  dsimp only
  let a : Fin 1 → ℝ := fun _ ↦ -1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube a b
  let U : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube a b
  let w_bar : ℝ := 1 / 4
  let W : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 w_bar
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
    EuclideanSpace ℝ (Fin 1) := fun x u w ↦ -x + u + w
  let F_nom : Set (EuclideanSpace ℝ (Fin 1)) := feasibleRegion (nominalField F) X U X 1
  let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2
  let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let φ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
  let φ₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 2 * (1 - (x 0) ^ 2)
  let pts : ℕ → EuclideanSpace ℝ (Fin 1) := affineHaltonSeq a b
  let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := gaussianRBFKernel 1
  have hab : ∀ i : Fin 1, a i < 0 ∧ 0 < b i := fun _ ↦ ⟨by norm_num [a], by norm_num [b]⟩
  have hX : IsHypercubeStateSet a b X := isHypercubeStateSet_iff.mpr ⟨rfl, hab⟩
  have hU : IsInputConstraintSet U := isInputConstraintSet_stateHypercube hab
  have hW : W = disturbanceBox w_bar := closedBall_zero_eq_disturbanceBox_fin_one w_bar
  have hX_ball : X = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    stateHypercube_symm_eq_closedBall_fin_one 1
  have hLip : IsPerturbedLipschitzOn F X U W 1 id := by
    refine isPerturbedLipschitzOn_iff.mpr ⟨by positivity, ODE.isClassK_id,
      fun x₁ _ x₂ _ u _ w _ ↦ ?_⟩
    have hdiff : F x₁ u w - F x₂ u 0 = -(x₁ - x₂) + w := by simp only [F, add_zero]; abel
    have hw_norm : ‖w‖ ≤ ‖WithLp.ofLp w‖ := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp w) 0
    rw [hdiff, one_mul, id_eq]
    calc ‖-(x₁ - x₂) + w‖
      _ ≤ ‖-(x₁ - x₂)‖ + ‖w‖ := norm_add_le _ _
      _ = ‖x₁ - x₂‖ + ‖w‖ := by rw [norm_neg]
      _ ≤ ‖x₁ - x₂‖ + ‖WithLp.ofLp w‖ := by linarith
  have hsq : ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) := ODE.isClassKInf_pow two_ne_zero
  have hsq_lip : ∀ x₁ ∈ X, ∀ x₂ ∈ X, |‖x₁‖ ^ 2 - ‖x₂‖ ^ 2| ≤ 2 * ‖x₁ - x₂‖ := by
    intro x₁ hx₁ x₂ hx₂
    rw [hX_ball, mem_closedBall_zero_iff] at hx₁ hx₂
    have hsum : ‖x₁‖ + ‖x₂‖ ≤ 2 := by linarith
    have hdiff : |‖x₁‖ - ‖x₂‖| ≤ ‖x₁ - x₂‖ := abs_norm_sub_norm_le x₁ x₂
    calc |‖x₁‖ ^ 2 - ‖x₂‖ ^ 2|
      _ = |(‖x₁‖ + ‖x₂‖) * (‖x₁‖ - ‖x₂‖)| := by ring_nf
      _ = (‖x₁‖ + ‖x₂‖) * |‖x₁‖ - ‖x₂‖| := by rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 2 * ‖x₁ - x₂‖ := mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
  have hStage : IsStageCostOn Ψ X U (fun r ↦ r ^ 2) 0 2 := by
    refine isStageCostOn_iff.mpr ⟨by simp [Ψ], hsq, by positivity,
      fun x _ u _ ↦ by dsimp only [Ψ]; nlinarith [sq_nonneg ‖u‖],
      fun x₁ hx₁ x₂ hx₂ u _ ↦ ?_⟩
    simpa only [Ψ, add_sub_add_right_eq_sub] using hsq_lip x₁ hx₁ x₂ hx₂
  have hfderiv (x : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt Φ (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hTerm : IsContinuousTerminalCostOn (nominalField F) Ψ Φ X
      (fun r ↦ r ^ 2) (fun r ↦ r ^ 2) κ 2 := by
    refine ⟨hsq, hsq, continuous_const, rfl, by positivity,
      fun x _ ↦ (hfderiv x).differentiableAt, fun x _ ↦ ⟨le_rfl, le_rfl⟩, hsq_lip, fun x _ ↦ ?_⟩
    rw [(hfderiv x).fderiv]
    have hnom : nominalField F x (κ x) = -x := by simp [nominalField_apply, F, κ]
    rw [hnom]
    have hval : (2 • innerSL ℝ x) (-x) = -(2 * ‖x‖ ^ 2) := by
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_neg_right,
        real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hval]; dsimp only [Ψ, κ]; rw [norm_zero]; nlinarith [sq_nonneg ‖x‖]
  have h0U : (0 : EuclideanSpace ℝ (Fin 1)) ∈ U := interior_subset hU.2.2
  have hFnom_eq : F_nom = X := by
    refine Set.Subset.antisymm (feasibleRegion_subset_state (nominalField F) X U X 1) ?_
    intro x₀ hx₀
    rw [mem_feasibleRegion_iff, isFeasibleState_iff]
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-t) • x₀
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    have hx_cont : Continuous x := (Real.continuous_exp.comp continuous_neg).smul continuous_const
    have hfield : (fun τ ↦ nominalField F (x τ) (u τ)) = fun τ ↦ (-Real.exp (-τ)) • x₀ := by
      funext τ; simp [nominalField_apply, F, x, u, neg_smul]
    have hfield_cont : Continuous (fun τ ↦ (-Real.exp (-τ)) • x₀) :=
      (Real.continuous_exp.comp continuous_neg).neg.smul continuous_const
    have hderiv (τ : ℝ) : HasDerivAt x ((-Real.exp (-τ)) • x₀) τ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
        simpa only [mul_neg_one] using (hasDerivAt_neg τ).exp
      exact h1.smul_const x₀
    have htraj : IsNominalTrajectoryOn (nominalField F) 1 x₀ x u := by
      rw [isNominalTrajectoryOn_iff]
      refine ⟨zero_le_one, hx_cont.continuousOn, ?_, fun t _ ↦ ?_⟩
      · rw [hfield]; exact hfield_cont.integrableOn_Icc
      · rw [hfield,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
            (hfield_cont.intervalIntegrable 0 t)]
        have hx0 : x 0 = x₀ := by simp [x]
        rw [hx0]; abel
    have hx₀_norm : ‖x₀‖ ≤ 1 := by
      rwa [hX_ball, mem_closedBall_zero_iff] at hx₀
    have hx_mem (t : ℝ) (ht : 0 ≤ t) : x t ∈ X := by
      rw [hX_ball, mem_closedBall_zero_iff]
      dsimp only [x]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      calc Real.exp (-t) * ‖x₀‖ ≤ 1 * 1 :=
            mul_le_mul hexp_le hx₀_norm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact ⟨hx₀, x, u, htraj, fun t ht ↦ ⟨hx_mem t ht.1, h0U⟩, hx_mem 1 zero_le_one⟩
  have hrep1 : IsSmoothLevelSetRep X F_nom φ₁ := by
    rw [hFnom_eq]
    have h := isSmoothLevelSetRep_closedBall_finOne_quadratic (R := 1) (M := 1) one_pos le_rfl
    simpa only [X, a, b, φ₁, ← stateHypercube_symm_eq_closedBall_fin_one, one_pow] using h
  have hrep2 : IsSmoothLevelSetRep X F_nom φ₂ := (isSmoothLevelSetRep_smul_pos two_pos).mp hrep1
  have hpts : IsLowDiscrepancySeq X pts :=
    isLowDiscrepancySeq_affineHaltonSeq fun i ↦ (hab i).1.trans (hab i).2
  have hKu : TauCeti.IsUniversalKernel (fun u v : ↥X ↦ K u.1 v.1) :=
    isUniversalKernel_gaussianRBFKernel_subtype one_pos (isCompact_stateHypercube a b)
      (interior_stateHypercube_nonempty hab)
  refine ⟨hX, hU, hW, hLip, hStage, hTerm, hrep1, hrep2, hpts, hKu, ?_, ?_⟩
  · intro L _ α v hmin
    have hα_zero : ∀ N, ∀ k ∈ Finset.Icc 1 N, α N k = 0 := by
      intro N
      have hfeas := (hmin N).1
      have hsum0 : ∑ k ∈ Finset.Icc 1 N, α N k = 0 := by
        have h1 := hfeas.1
        have hcongr : ∀ k ∈ Finset.Icc 1 N, α N k * feasibilityOracle F_nom (pts k) = α N k := by
          intro k hk
          have hkF : pts k ∈ F_nom := hFnom_eq ▸ hpts.mem (Finset.mem_Icc.mp hk).1
          rw [feasibilityOracle_of_mem hkF, mul_one]
        rwa [Finset.sum_congr rfl hcongr] at h1
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ (hfeas.2 k hk).1).mp hsum0
    have hdec_eq : ∀ N x, svmDecisionFunction K F_nom pts N (α N) (v N) x = v N := by
      intro N x
      rw [svmDecisionFunction_apply]
      have hsum : ∑ k ∈ Finset.Icc 1 N,
          α N k * feasibilityOracle F_nom (pts k) * K (pts k) x = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hα_zero N k hk]; ring
      rw [hsum, zero_add]
    have h0X : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X :=
      interior_subset (zero_mem_interior_stateHypercube hab)
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have heX : e ∈ X := fun i ↦ by fin_cases i; simp [e, a, b]
    have hnot_conv : ¬ (∀ x ∈ X, Tendsto (fun N ↦ svmDecisionFunction K F_nom pts N (α N) (v N) x)
        atTop (nhds (φ₁ x))) := by
      intro hconv
      have ht0 : Tendsto v atTop (nhds (φ₁ 0)) := by
        simpa only [hdec_eq] using hconv 0 h0X
      have hte : Tendsto v atTop (nhds (φ₁ e)) := by
        simpa only [hdec_eq] using hconv e heX
      have heq := tendsto_nhds_unique ht0 hte
      simp only [φ₁, e, PiLp.zero_apply, PiLp.single_apply, ↓reduceIte] at heq
      norm_num at heq
    have hnot_bdry : ∀ N, svmDecisionBoundary X K F_nom pts N (α N) (v N) ≠ frontier F_nom := by
      intro N heq
      by_cases hv : v N = 0
      · have h0_in : (0 : EuclideanSpace ℝ (Fin 1)) ∈
            svmDecisionBoundary X K F_nom pts N (α N) (v N) := by
          rw [mem_svmDecisionBoundary, hdec_eq]; exact ⟨h0X, hv⟩
        rw [heq] at h0_in
        have h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior F_nom := by
          rw [hFnom_eq]; exact zero_mem_interior_stateHypercube hab
        exact h0_in.2 h0_int
      · have he_fr : e ∈ frontier F_nom := by
          refine ⟨subset_closure (hFnom_eq ▸ heX), fun he_int ↦ ?_⟩
          have hpos : 0 < φ₁ e := (hrep1.2 ▸ he_int).2
          simp only [φ₁, e, PiLp.single_apply, ↓reduceIte] at hpos; norm_num at hpos
        rw [← heq, mem_svmDecisionBoundary, hdec_eq] at he_fr
        exact hv he_fr.2
    exact ⟨hα_zero, hnot_conv, hnot_bdry⟩
  · rintro g ⟨h1, h2⟩
    have heq := tendsto_nhds_unique h1 h2
    simp only [PiLp.zero_apply] at heq
    norm_num at heq

end SmoothLevelSet

/-! ### 2. Repaired Theorem 1: Universal RKHS Consistency, Primal Minimizers, and Core-Sample SVM -/

section SVMConvergence

private lemma bounds_of_strict_subbox_subset_hypercube {n : ℕ} {a b u v : Fin n → ℝ}
    (huv : ∀ i, u i < v i) (hsub : eucHalfOpenBox u v ⊆ stateHypercube a b) :
    ∀ i, a i ≤ u i ∧ v i ≤ b i := by
  have hu_mem : WithLp.toLp 2 u ∈ eucHalfOpenBox u v :=
    mem_eucHalfOpenBox.mpr fun j ↦ ⟨le_rfl, huv j⟩
  intro i
  refine ⟨(hsub hu_mem i).1, ?_⟩
  by_contra hvb; push Not at hvb
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update u i ((b i + v i) / 2))
  have hy_mem : y ∈ eucHalfOpenBox u v := by
    rw [mem_eucHalfOpenBox]; intro j
    rcases eq_or_ne j i with rfl | hji
    · simp only [y, Function.update_self, Set.mem_Ico]
      exact ⟨by linarith [(hsub hu_mem j).2], by linarith⟩
    · simp only [y, Function.update_of_ne hji, Set.mem_Ico]; exact ⟨le_rfl, huv j⟩
  have hy_le : y i ≤ b i := (hsub hy_mem i).2
  simp only [y, Function.update_self] at hy_le; linarith

/-- Fattening a box Jordan-content-zero cover of `{x ∈ X | φ x = 0}` yields `δ ∈ (0, ε]` such
that `{x ∈ X | |φ x| < δ}` is covered by finitely many half-open subboxes of `X` of total
Lebesgue volume `< (η / 2) * volume.real X`. -/
private lemma exists_delta_sublevel_boxCover {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : ContinuousOn φ (stateHypercube a b))
    (hzero : HasBoxJordanContentZero (stateHypercube a b)
      {x ∈ stateHypercube a b | φ x = 0})
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (δ : ℝ) (m' : ℕ) (u' v' : Fin m' → Fin n → ℝ),
      0 < δ ∧ δ ≤ ε ∧
      (∀ j i, u' j i ≤ v' j i) ∧
      (∀ j, eucHalfOpenBox (u' j) (v' j) ⊆ stateHypercube a b) ∧
      {x ∈ stateHypercube a b | |φ x| < δ} ⊆ ⋃ j : Fin m', eucHalfOpenBox (u' j) (v' j) ∧
      (∑ j : Fin m', MeasureTheory.volume.real (eucHalfOpenBox (u' j) (v' j))) <
        (η / 2) * MeasureTheory.volume.real (stateHypercube a b) := by
  classical
  set X : Set (EuclideanSpace ℝ (Fin n)) := stateHypercube a b
  have hvolX_pos : 0 < MeasureTheory.volume.real X := by
    dsimp only [X]; rw [stateHypercube_def, volume_real_closedBox fun i ↦ (hab i).le]
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  obtain ⟨m, u, v, huv, hsub, hcov, hvol⟩ := hzero (mul_pos (half_pos hη) hvolX_pos)
  let S_idx : Finset (Fin m) := Finset.univ.filter fun j ↦ ∀ i : Fin n, u j i < v j i
  have hcov_S : {x ∈ X | φ x = 0} ⊆ ⋃ j ∈ S_idx, eucHalfOpenBox (u j) (v j) := by
    intro x hx; rcases Set.mem_iUnion.mp (hcov hx) with ⟨j, hj⟩
    have hj_strict : ∀ i : Fin n, u j i < v j i := fun i ↦
      lt_of_le_of_lt (mem_eucHalfOpenBox.mp hj i).1 (mem_eucHalfOpenBox.mp hj i).2
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_strict⟩, hj⟩
  have hvol_S : (∑ j ∈ S_idx, MeasureTheory.volume.real (eucHalfOpenBox (u j) (v j))) <
      (η / 2) * MeasureTheory.volume.real X :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ measureReal_nonneg).trans_lt hvol
  let f_vol : ℝ → ℝ := fun r ↦ ∑ j ∈ S_idx, ∏ i : Fin n, (v j i - max (a i) (u j i - r))
  have hf_cont : Continuous f_vol := by fun_prop
  have hf0 : f_vol 0 = ∑ j ∈ S_idx, MeasureTheory.volume.real (eucHalfOpenBox (u j) (v j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hbds := bounds_of_strict_subbox_subset_hypercube (Finset.mem_filter.mp hj).2 (hsub j)
    rw [volume_real_eucHalfOpenBox (huv j)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [max_eq_right (hbds i).1]
  have hgap : 0 < ((η / 2) * MeasureTheory.volume.real X - f_vol 0) / 2 := by rw [hf0]; linarith
  obtain ⟨δ_r, hδr_pos, hδr_close⟩ := Metric.continuous_iff.mp hf_cont 0 _ hgap
  let r : ℝ := δ_r / 2
  have hr_pos : 0 < r := half_pos hδr_pos
  have hfr_lt : f_vol r < (η / 2) * MeasureTheory.volume.real X := by
    have hd := hδr_close r
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact half_lt_self hδr_pos)
    rw [Real.dist_eq, abs_lt] at hd; linarith [hd.2]
  let u_fat : Fin m → Fin n → ℝ := fun j i ↦ max (a i) (u j i - r)
  have hufat_le (j : Fin m) (hj : j ∈ S_idx) (i : Fin n) : u_fat j i ≤ v j i := by
    have hbds := bounds_of_strict_subbox_subset_hypercube (Finset.mem_filter.mp hj).2 (hsub j)
    exact max_le ((hbds i).1.trans (huv j i)) (by linarith [huv j i])
  have hufat_sub (j : Fin m) (hj : j ∈ S_idx) : eucHalfOpenBox (u_fat j) (v j) ⊆ X := by
    have hbds := bounds_of_strict_subbox_subset_hypercube (Finset.mem_filter.mp hj).2 (hsub j)
    intro x hx i; have hxi := mem_eucHalfOpenBox.mp hx i
    exact ⟨(le_max_left _ _).trans hxi.1, hxi.2.le.trans (hbds i).2⟩
  let O_box : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    {x | ∀ i : Fin n, x i ∈ Set.Ioo (u j i - r) (v j i)}
  let O : Set (EuclideanSpace ℝ (Fin n)) := ⋃ j ∈ S_idx, O_box j
  have hO_open : IsOpen O := isOpen_biUnion fun j _ ↦ by
    have heq : O_box j = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
        Set.Ioo (u j i - r) (v j i) := by
      ext x; simp [O_box]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  have hzero_O : {x ∈ X | φ x = 0} ⊆ O := by
    intro x hx; rcases Set.mem_iUnion₂.mp (hcov_S hx) with ⟨j, hj, hxj⟩
    refine Set.mem_iUnion₂.mpr ⟨j, hj, fun i ↦ ?_⟩
    have hxi := mem_eucHalfOpenBox.mp hxj i; exact ⟨by linarith [hxi.1], hxi.2⟩
  have hOX_sub : O ∩ X ⊆ ⋃ j ∈ S_idx, eucHalfOpenBox (u_fat j) (v j) := by
    rintro x ⟨hxO, hxX⟩; rcases Set.mem_iUnion₂.mp hxO with ⟨j, hj, hxj⟩
    refine Set.mem_iUnion₂.mpr ⟨j, hj, mem_eucHalfOpenBox.mpr fun i ↦ ?_⟩
    exact ⟨max_le (hxX i).1 (hxj i).1.le, (hxj i).2⟩
  let K_rem : Set (EuclideanSpace ℝ (Fin n)) := X \ O
  have hK_comp : IsCompact K_rem := (isCompact_stateHypercube a b).diff hO_open
  obtain ⟨δ, hδ_pos, hδ_le, hsub_collar⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ {x ∈ X | |φ x| < δ} ⊆ O ∩ X := by
    rcases K_rem.eq_empty_or_nonempty with hemp | hne
    · refine ⟨ε, hε, le_rfl, fun x hx ↦ ⟨?_, hx.1⟩⟩
      by_contra hxO; have hmem : x ∈ K_rem := ⟨hx.1, hxO⟩; rw [hemp] at hmem; exact hmem
    · obtain ⟨x₀, hx₀, hmin⟩ := hK_comp.exists_isMinOn hne (hφ_cont.abs.mono sdiff_subset)
      have habs_pos : 0 < |φ x₀| := abs_pos.mpr fun h0 ↦ hx₀.2 (hzero_O ⟨hx₀.1, h0⟩)
      refine ⟨min ε (|φ x₀| / 2), lt_min hε (half_pos habs_pos), min_le_left _ _,
        fun x hx ↦ ⟨?_, hx.1⟩⟩
      by_contra hxO; have hle : |φ x₀| ≤ |φ x| := hmin ⟨hx.1, hxO⟩
      have hlt : |φ x| < |φ x₀| :=
        hx.2.trans_le ((min_le_right _ _).trans (half_le_self habs_pos.le))
      linarith
  let e : Fin S_idx.card ≃ {j // j ∈ S_idx} := S_idx.equivFin.symm
  refine ⟨δ, S_idx.card, fun k ↦ u_fat (e k).1, fun k ↦ v (e k).1, hδ_pos, hδ_le,
    fun k i ↦ hufat_le (e k).1 (e k).2 i, fun k ↦ hufat_sub (e k).1 (e k).2, ?_, ?_⟩
  · intro x hx; rcases Set.mem_iUnion₂.mp (hOX_sub (hsub_collar hx)) with ⟨j, hj, hxj⟩
    exact Set.mem_iUnion.mpr ⟨S_idx.equivFin ⟨j, hj⟩, by simpa [e] using hxj⟩
  · have hsum_eq :
        (∑ k : Fin S_idx.card,
          MeasureTheory.volume.real (eucHalfOpenBox (u_fat (e k).1) (v (e k).1))) = f_vol r := by
      calc ∑ k : Fin S_idx.card,
            MeasureTheory.volume.real (eucHalfOpenBox (u_fat (e k).1) (v (e k).1))
        _ = ∑ j : {j // j ∈ S_idx},
              MeasureTheory.volume.real (eucHalfOpenBox (u_fat j.1) (v j.1)) :=
            Equiv.sum_comp e fun j ↦ MeasureTheory.volume.real (eucHalfOpenBox (u_fat j.1) (v j.1))
        _ = ∑ j ∈ S_idx, MeasureTheory.volume.real (eucHalfOpenBox (u_fat j) (v j)) :=
            Finset.sum_coe_sort S_idx
              fun j ↦ MeasureTheory.volume.real (eucHalfOpenBox (u_fat j) (v j))
        _ = f_vol r :=
            Finset.sum_congr rfl fun j hj ↦ by rw [volume_real_eucHalfOpenBox (hufat_le j hj)]
    rw [hsum_eq]; exact hfr_lt

/-- **Universal RKHS Separation and Asymptotic Empirical Consistency**:
on `X = stateHypercube a b` (`∀ i, a i < b i`), for any positive-semidefinite kernel `K` that is
universal on `↥X`, any continuous level-set representation `φ` of a regular feasible region
`F ⊆ X` (`F ⊆ closure (interior F)`) whose zero locus `{x ∈ X | φ x = 0}` has box Jordan content
zero, and any low-discrepancy sequence `pts` on `X`, for every `ε > 0` and `η > 0` there exist
an RKHS weight vector `ρ : Matrix.PosSemidef.KolmogorovSpace hK` and `N₀ : ℕ` achieving unit margin
on `{x ∈ X | ε ≤ φ x}` and `{x ∈ X | φ x ≤ -ε}`, `|⟪ρ, Γ(x)⟫_ℝ| ≤ 2` on `X`, and empirical
margin-violation fraction `< η` for all `N ≥ N₀`. -/
theorem exists_kolmogorov_classifier_empirical_consistent {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF_sub : F ⊆ stateHypercube a b) (hF_reg : F ⊆ closure (interior F))
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : Matrix.PosSemidef K)
    (hKu : TauCeti.IsUniversalKernel (fun u v : ↥(stateHypercube a b) ↦ K u.1 v.1))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : ContinuousOn φ (stateHypercube a b))
    (hF_rep : interior F = {x ∈ stateHypercube a b | 0 < φ x})
    {pts : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpts : IsLowDiscrepancySeq (stateHypercube a b) pts)
    (hzero : HasBoxJordanContentZero (stateHypercube a b)
      {x ∈ stateHypercube a b | φ x = 0})
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (ρ : Matrix.PosSemidef.KolmogorovSpace hK) (N₀ : ℕ),
      (∀ x ∈ stateHypercube a b, ε ≤ φ x →
        1 ≤ ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK x⟫_ℝ) ∧
      (∀ x ∈ stateHypercube a b, φ x ≤ -ε →
        ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK x⟫_ℝ ≤ -1) ∧
      (∀ x ∈ stateHypercube a b,
        |⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK x⟫_ℝ| ≤ 2) ∧
      ∀ N ≥ N₀,
        (((Finset.Icc 1 N).filter (fun k ↦
          feasibilityOracle F (pts k) *
            ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK (pts k)⟫_ℝ < 1)).card : ℝ) /
          (N : ℝ) < η := by
  classical
  set X : Set (EuclideanSpace ℝ (Fin n)) := stateHypercube a b
  have hX_comp : IsCompact X := isCompact_stateHypercube a b
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX_comp
  obtain ⟨δ, m', u', v', hδ_pos, hδ_le, huv', hsub', hcov', hvol'⟩ :=
    exists_delta_sublevel_boxCover hab hφ_cont hzero hε hη
  let KX : ↥X → ↥X → ℝ := fun u v ↦ K u.1 v.1
  have hKX : Matrix.PosSemidef KX := hK.submatrix Subtype.val
  let A_δ : Set ↥X := {u : ↥X | δ ≤ φ u.1}
  let B_δ : Set ↥X := {u : ↥X | φ u.1 ≤ -δ}
  have hA_comp : IsCompact A_δ := (isClosed_Ici.preimage hφ_cont.domRestrict).isCompact
  have hB_comp : IsCompact B_δ := (isClosed_Iic.preimage hφ_cont.domRestrict).isCompact
  have hAB_disj : Disjoint A_δ B_δ := Set.disjoint_left.mpr fun u huA huB ↦ by
    have h1 : δ ≤ φ u.1 := huA; have h2 : φ u.1 ≤ -δ := huB; linarith
  obtain ⟨ρX, hA_sep, hB_sep, hX_bound⟩ :=
    exists_kolmogorov_margin_separator hKX hKu hA_comp hB_comp hAB_disj
  let ι : Matrix.PosSemidef.KolmogorovSpace hKX →ₗᵢ[ℝ] Matrix.PosSemidef.KolmogorovSpace hK :=
    Matrix.PosSemidef.kolmogorovIsometry hKX
      (fun u : ↥X ↦ Matrix.PosSemidef.kolmogorovFeature hK u.1)
      (fun u v ↦ Matrix.PosSemidef.inner_kolmogorovFeature hK u.1 v.1)
  let ρ : Matrix.PosSemidef.KolmogorovSpace hK := ι ρX
  have hinner_eq (u : ↥X) :
      ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK u.1⟫_ℝ =
        ⟪ρX, Matrix.PosSemidef.kolmogorovFeature hKX u⟫_ℝ := by
    have hmap := Matrix.PosSemidef.kolmogorovIsometry_apply hKX
      (fun u : ↥X ↦ Matrix.PosSemidef.kolmogorovFeature hK u.1)
      (fun u v ↦ Matrix.PosSemidef.inner_kolmogorovFeature hK u.1 v.1) u
    rw [← hmap]; exact ι.inner_map_map ρX _
  have hφ_nonneg_of_mem_F {x : EuclideanSpace ℝ (Fin n)} (hxF : x ∈ F) : 0 ≤ φ x := by
    have hxX : x ∈ X := hF_sub hxF
    have hx_cl : x ∈ closure (interior F) := hF_reg hxF
    have hclosed_set : IsClosed {u : ↥X | 0 ≤ φ u.1} := isClosed_Ici.preimage hφ_cont.domRestrict
    have hy_u : (⟨x, hxX⟩ : ↥X) ∈ closure ((Subtype.val : ↥X → EuclideanSpace ℝ (Fin n)) ⁻¹'
        interior F) := by
      rw [Metric.mem_closure_iff] at hx_cl ⊢; intro r hr
      obtain ⟨z, hz_int, hdist⟩ := hx_cl r hr
      exact ⟨⟨z, hF_sub (interior_subset hz_int)⟩, hz_int, hdist⟩
    have hpre_sub : (Subtype.val : ↥X → EuclideanSpace ℝ (Fin n)) ⁻¹' interior F ⊆
        {u : ↥X | 0 ≤ φ u.1} := fun u hu ↦ by
      have hpos : u.1 ∈ X ∧ 0 < φ u.1 := by rwa [hF_rep] at hu
      exact hpos.2.le
    exact hclosed_set.closure_subset_iff.mpr hpre_sub hy_u
  have hvolX_pos : 0 < MeasureTheory.volume.real X := by
    dsimp only [X]; rw [stateHypercube_def, volume_real_closedBox fun i ↦ (hab i).le]
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (sampleCount pts N (⋃ j : Fin m', eucHalfOpenBox (u' j) (v' j)) : ℝ) / (N : ℝ) < η := by
    rcases eq_or_ne m' 0 with rfl | hm'
    · refine ⟨1, fun N _ ↦ ?_⟩
      have hemp : (⋃ j : Fin 0, eucHalfOpenBox (u' j) (v' j)) = ∅ := by simp
      have hcnt0 : sampleCount pts N (⋃ j : Fin 0, eucHalfOpenBox (u' j) (v' j)) = 0 := by
        rw [hemp, sampleCount_eq_card_filter]; simp
      simpa [hcnt0] using hη
    · have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm')
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hpts.2 (η / (2 * (m' : ℝ)))
        (div_pos hη (mul_pos two_pos hm'_pos))
      refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
      have hN1 : 1 ≤ N := (le_max_right N₁ 1).trans hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hdisc : boxDiscrepancy X pts N < η / (2 * (m' : ℝ)) := by
        have hd := hN₁ N ((le_max_left N₁ 1).trans hN)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (boxDiscrepancy_nonneg X pts N)] at hd
      have hcov_univ : (⋃ j : Fin m', eucHalfOpenBox (u' j) (v' j)) ⊆
          ⋃ j ∈ (Finset.univ : Finset (Fin m')), eucHalfOpenBox (u' j) (v' j) := fun x hx ↦ by
        rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
        exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj⟩
      have hcnt_le : (sampleCount pts N (⋃ j : Fin m', eucHalfOpenBox (u' j) (v' j)) : ℝ) ≤
          ∑ j : Fin m', (sampleCount pts N (eucHalfOpenBox (u' j) (v' j)) : ℝ) := by
        exact_mod_cast (sampleCount_mono pts N hcov_univ).trans
          (sampleCount_iUnion_le Finset.univ pts N fun j ↦ eucHalfOpenBox (u' j) (v' j))
      have hdiv_sum :
          (sampleCount pts N (⋃ j : Fin m', eucHalfOpenBox (u' j) (v' j)) : ℝ) / (N : ℝ) ≤
            ∑ j : Fin m', ((sampleCount pts N (eucHalfOpenBox (u' j) (v' j)) : ℝ) / (N : ℝ)) := by
        rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hcnt_le hN_pos.le
      have hbox_sum :
          ∑ j : Fin m', ((sampleCount pts N (eucHalfOpenBox (u' j) (v' j)) : ℝ) / (N : ℝ)) ≤
            (∑ j : Fin m', MeasureTheory.volume.real (eucHalfOpenBox (u' j) (v' j))) /
              MeasureTheory.volume.real X + (m' : ℝ) * boxDiscrepancy X pts N := by
        calc ∑ j : Fin m', ((sampleCount pts N (eucHalfOpenBox (u' j) (v' j)) : ℝ) / (N : ℝ))
          _ ≤ ∑ j : Fin m', (MeasureTheory.volume.real (eucHalfOpenBox (u' j) (v' j)) /
                MeasureTheory.volume.real X + boxDiscrepancy X pts N) :=
              Finset.sum_le_sum fun j _ ↦
                div_sampleCount_le_of_boxDiscrepancy pts hN1 hvolX_pos (huv' j) (hsub' j)
          _ = (∑ j : Fin m', MeasureTheory.volume.real (eucHalfOpenBox (u' j) (v' j))) /
                MeasureTheory.volume.real X + (m' : ℝ) * boxDiscrepancy X pts N := by
              rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
      have h1 : (∑ j : Fin m', MeasureTheory.volume.real (eucHalfOpenBox (u' j) (v' j))) /
          MeasureTheory.volume.real X < η / 2 := (div_lt_iff₀ hvolX_pos).mpr hvol'
      have h2 : (m' : ℝ) * boxDiscrepancy X pts N < η / 2 := by
        calc (m' : ℝ) * boxDiscrepancy X pts N
          _ < (m' : ℝ) * (η / (2 * (m' : ℝ))) := mul_lt_mul_of_pos_left hdisc hm'_pos
          _ = η / 2 := by field_simp [hm'_pos.ne']
      linarith [hdiv_sum.trans hbox_sum]
  refine ⟨ρ, max N₀ 1, fun x hxX hφx ↦ ?_, fun x hxX hφx ↦ ?_, fun x hxX ↦ ?_, fun N hN ↦ ?_⟩
  · rw [hinner_eq ⟨x, hxX⟩]; exact hA_sep ⟨x, hxX⟩ (hδ_le.trans hφx)
  · rw [hinner_eq ⟨x, hxX⟩]; exact hB_sep ⟨x, hxX⟩ (hφx.trans (neg_le_neg hδ_le))
  · rw [hinner_eq ⟨x, hxX⟩]; exact hX_bound ⟨x, hxX⟩
  · have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hcard_le :
        ((Finset.Icc 1 N).filter (fun k ↦
          feasibilityOracle F (pts k) *
            ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK (pts k)⟫_ℝ < 1)).card ≤
          sampleCount pts N (⋃ j : Fin m', eucHalfOpenBox (u' j) (v' j)) := by
      rw [sampleCount_eq_card_filter]
      refine Finset.card_le_card fun k hk ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨hk.1, hcov' ⟨hpts.mem hk.1.1, ?_⟩⟩
      have hptsX : pts k ∈ X := hpts.mem hk.1.1
      rw [abs_lt]; refine ⟨?_, ?_⟩
      · by_contra hle; push Not at hle
        have hnotF : pts k ∉ F := fun hkF ↦ by linarith [hφ_nonneg_of_mem_F hkF]
        have hor := feasibilityOracle_of_notMem hnotF
        have hval : ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK (pts k)⟫_ℝ ≤ -1 := by
          rw [hinner_eq ⟨pts k, hptsX⟩]; exact hB_sep ⟨pts k, hptsX⟩ hle
        rw [hor] at hk; linarith [hk.2]
      · by_contra hge; push Not at hge
        have hkF : pts k ∈ F := interior_subset (by rw [hF_rep]; exact ⟨hptsX, by linarith⟩)
        have hor := feasibilityOracle_of_mem hkF
        have hval : 1 ≤ ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK (pts k)⟫_ℝ := by
          rw [hinner_eq ⟨pts k, hptsX⟩]; exact hA_sep ⟨pts k, hptsX⟩ hge
        rw [hor] at hk; linarith [hk.2]
    have hdiv_le :
        (((Finset.Icc 1 N).filter (fun k ↦
          feasibilityOracle F (pts k) *
            ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK (pts k)⟫_ℝ < 1)).card : ℝ) / (N : ℝ) ≤
          (sampleCount pts N (⋃ j : Fin m', eucHalfOpenBox (u' j) (v' j)) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hN_pos.le
    exact hdiv_le.trans_lt (hN₀ N ((le_max_left N₀ 1).trans hN))

/-- **Repaired Theorem 1A (Asymptotic Empirical Consistency of Soft-Margin SVM Primal Minimizers)**:
under the hypotheses of `exists_kolmogorov_classifier_empirical_consistent`, for every penalty
`L > 0` and tolerance `η > 0`, there exists `N₀` such that for all `N ≥ N₀` and EVERY global
minimizer `(ρ, v, s)` of `IsSVMPrimalMinimizer`, both the average slack `(∑ s_k) / N` and the
empirical misclassification fraction are strictly less than `η`. -/
theorem svm_primal_minimizer_empirical_consistent {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF_sub : F ⊆ stateHypercube a b) (hF_reg : F ⊆ closure (interior F))
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : Matrix.PosSemidef K)
    (hKu : TauCeti.IsUniversalKernel (fun u v : ↥(stateHypercube a b) ↦ K u.1 v.1))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : ContinuousOn φ (stateHypercube a b))
    (hF_rep : interior F = {x ∈ stateHypercube a b | 0 < φ x})
    {pts : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpts : IsLowDiscrepancySeq (stateHypercube a b) pts)
    (hzero : HasBoxJordanContentZero (stateHypercube a b)
      {x ∈ stateHypercube a b | φ x = 0})
    {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (ρ : Matrix.PosSemidef.KolmogorovSpace hK) (v : ℝ) (s : ℕ → ℝ),
      IsSVMPrimalMinimizer (Matrix.PosSemidef.kolmogorovFeature hK) F pts N L ρ v s →
        (∑ k ∈ Finset.Icc 1 N, s k) / (N : ℝ) < η ∧
        (((Finset.Icc 1 N).filter (fun k ↦
          feasibilityOracle F (pts k) *
            (⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK (pts k)⟫_ℝ + v) ≤ 0)).card : ℝ) /
          (N : ℝ) < η := by
  classical
  let Γ := Matrix.PosSemidef.kolmogorovFeature hK
  obtain ⟨ρ_star, N₁, -, -, hbound, hfrac⟩ :=
    exists_kolmogorov_classifier_empirical_consistent hab hF_sub hF_reg hK hKu hφ_cont hF_rep
      hpts hzero one_pos (show (0 : ℝ) < η / 6 by positivity)
  let N₀ : ℕ := max (max N₁ 1) (⌊‖ρ_star‖ ^ 2 / (L * η)⌋₊ + 1)
  refine ⟨N₀, fun N hN ρ v s hmin ↦ ?_⟩
  have hN_ge_N1 : N₁ ≤ N := ((le_max_left N₁ 1).trans (le_max_left _ _)).trans hN
  have hN1 : 1 ≤ N := ((le_max_right N₁ 1).trans (le_max_left _ _)).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_large : ‖ρ_star‖ ^ 2 / (L * η) < (N : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (le_max_right _ _).trans hN)
  let s_star : ℕ → ℝ := fun k ↦ max 0 (1 - feasibilityOracle F (pts k) * ⟪ρ_star, Γ (pts k)⟫_ℝ)
  have hfeas_star : IsSVMPrimalFeasible Γ F pts N ρ_star 0 s_star :=
    isSVMPrimalFeasible_iff_unified.mpr fun k _ ↦ by
      rw [add_zero]
      have hle : 1 - feasibilityOracle F (pts k) * ⟪ρ_star, Γ (pts k)⟫_ℝ ≤ s_star k :=
        le_max_right _ _
      exact ⟨by linarith, le_max_left _ _⟩
  have hobj_le : svmPrimalObj L N ρ s ≤ svmPrimalObj L N ρ_star s_star :=
    hmin.2 ρ_star 0 s_star hfeas_star
  let B : Finset ℕ := (Finset.Icc 1 N).filter fun k ↦
    feasibilityOracle F (pts k) * ⟪ρ_star, Γ (pts k)⟫_ℝ < 1
  have hs_star_sum : ∑ k ∈ Finset.Icc 1 N, s_star k ≤ 3 * (B.card : ℝ) := by
    have hsplit : ∑ k ∈ Finset.Icc 1 N, s_star k = ∑ k ∈ B, s_star k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hkI hkB ↦ ?_
      have hge : 1 ≤ feasibilityOracle F (pts k) * ⟪ρ_star, Γ (pts k)⟫_ℝ := by
        by_contra hlt; push Not at hlt
        exact hkB (Finset.mem_filter.mpr ⟨hkI, hlt⟩)
      exact max_eq_left (by linarith)
    rw [hsplit]
    calc ∑ k ∈ B, s_star k
      _ ≤ ∑ _k ∈ B, (3 : ℝ) := Finset.sum_le_sum fun k hk ↦ by
          have hkI := (Finset.mem_filter.mp hk).1
          have hptsX : pts k ∈ stateHypercube a b := hpts.mem (Finset.mem_Icc.mp hkI).1
          have hprod : |feasibilityOracle F (pts k) * ⟪ρ_star, Γ (pts k)⟫_ℝ| ≤ 2 := by
            rw [abs_mul, abs_feasibilityOracle, one_mul]; exact hbound (pts k) hptsX
          exact max_le (by norm_num) (by linarith [(abs_le.mp hprod).1])
      _ = 3 * (B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hLsum_le : L * ∑ k ∈ Finset.Icc 1 N, s k ≤
      (1 / 2 : ℝ) * ‖ρ_star‖ ^ 2 + L * (3 * (B.card : ℝ)) := by
    rw [svmPrimalObj_def, svmPrimalObj_def] at hobj_le
    have hLmul := mul_le_mul_of_nonneg_left hs_star_sum hL.le
    nlinarith [sq_nonneg ‖ρ‖]
  have hterm1 : ‖ρ_star‖ ^ 2 / (2 * L * (N : ℝ)) < η / 2 := by
    have hmul : ‖ρ_star‖ ^ 2 < (N : ℝ) * (L * η) := (div_lt_iff₀ (mul_pos hL hη)).mp hN_large
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hterm2 : 3 * ((B.card : ℝ) / (N : ℝ)) < η / 2 := by linarith [hfrac N hN_ge_N1]
  have havg : (∑ k ∈ Finset.Icc 1 N, s k) / (N : ℝ) < η := by
    have hdiv : (∑ k ∈ Finset.Icc 1 N, s k) / (N : ℝ) ≤
        ‖ρ_star‖ ^ 2 / (2 * L * (N : ℝ)) + 3 * ((B.card : ℝ) / (N : ℝ)) := by
      have hLN : 0 < L * (N : ℝ) := mul_pos hL hN_pos
      have hstep : (∑ k ∈ Finset.Icc 1 N, s k) / (N : ℝ) =
          (L * ∑ k ∈ Finset.Icc 1 N, s k) / (L * (N : ℝ)) := by
        field_simp [hL.ne', hN_pos.ne']
      rw [hstep]
      calc (L * ∑ k ∈ Finset.Icc 1 N, s k) / (L * (N : ℝ))
        _ ≤ ((1 / 2 : ℝ) * ‖ρ_star‖ ^ 2 + L * (3 * (B.card : ℝ))) / (L * (N : ℝ)) :=
            div_le_div_of_nonneg_right hLsum_le hLN.le
        _ = ‖ρ_star‖ ^ 2 / (2 * L * (N : ℝ)) + 3 * ((B.card : ℝ) / (N : ℝ)) := by
            field_simp [hL.ne', hN_pos.ne']
    linarith
  have hmis :
      (((Finset.Icc 1 N).filter (fun k ↦
        feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v) ≤ 0)).card : ℝ) / (N : ℝ) < η := by
    let Mset := (Finset.Icc 1 N).filter fun k ↦
      feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v) ≤ 0
    have hfeas_min := isSVMPrimalFeasible_iff_unified.mp hmin.1
    have hcard_le : (Mset.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N, s k := by
      calc (Mset.card : ℝ)
        _ = ∑ _k ∈ Mset, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Mset, s k := Finset.sum_le_sum fun k hk ↦ by
            have hkI := (Finset.mem_filter.mp hk).1
            have hle0 := (Finset.mem_filter.mp hk).2
            linarith [(hfeas_min k hkI).1]
        _ ≤ ∑ k ∈ Finset.Icc 1 N, s k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun k hk _ ↦ (hfeas_min k hk).2
    exact (div_le_div_of_nonneg_right hcard_le hN_pos.le).trans_lt havg
  exact ⟨havg, hmis⟩

/-- **Intermediate-value frontier localization on line segments**: any line segment connecting
`x₁ ∈ F` and `x₂ ∉ F` in `EuclideanSpace ℝ (Fin n)` intersects `frontier F`. -/
theorem exists_mem_frontier_segment_of_mem_of_notMem {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ F) (hx₂ : x₂ ∉ F) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • x₁ + θ • x₂ ∈ frontier F := by
  by_contra hno; push Not at hno
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ (1 - θ) • x₁ + θ • x₂
  have hγ_cont : Continuous γ := by fun_prop
  let U₁ : Set ℝ := γ ⁻¹' interior F
  let U₂ : Set ℝ := γ ⁻¹' (closure F)ᶜ
  have hU₁ : IsOpen U₁ := isOpen_interior.preimage hγ_cont
  have hU₂ : IsOpen U₂ := isClosed_closure.isOpen_compl.preimage hγ_cont
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := fun θ hθ ↦ by
    by_cases hcl : γ θ ∈ closure F
    · exact Or.inl (by_contra fun hni ↦ hno θ hθ ⟨hcl, hni⟩)
    · exact Or.inr hcl
  have hdisj : Set.Icc (0 : ℝ) 1 ∩ (U₁ ∩ U₂) = ∅ := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h1, h2⟩; exact h2 (subset_closure (interior_subset h1))
  rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Icc U₁ U₂ hU₁ hU₂ hcov
      hdisj with hsub1 | hsub2
  · have h1 : γ 1 ∈ interior F := hsub1 ⟨zero_le_one, le_rfl⟩
    have hγ1 : γ 1 = x₂ := by simp [γ]
    exact hx₂ (interior_subset (hγ1 ▸ h1))
  · have h0 : γ 0 ∈ (closure F)ᶜ := hsub2 ⟨le_rfl, zero_le_one⟩
    have hγ0 : γ 0 = x₁ := by simp [γ]
    exact h0 (subset_closure (hγ0 ▸ hx₁))

end SVMConvergence

end Papers.arxiv_2012_03428
