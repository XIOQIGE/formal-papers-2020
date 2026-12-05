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
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# Soft-Margin Kernel SVM Optimization, Duality, and Inner/Outer Region Approximations

This module formalizes the soft-margin support vector machine (SVM) primal and dual optimization
problems, representer identity, primal and dual minimizer existence, weak and KKT strong duality,
and strict inner/outer feasible-region approximations from Sections 3.1 and 3.2
(`root.tex`, lines 348–423) of Yuanqiang Zhou, Dewei Li, Yugeng Xi,
and Yunwen Xu, *"Data-driven approximation for feasible regions in nonlinear model predictive
control"*, `arXiv:2012.03428` (2020-12-06). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_03428.svmPrimalObj`,
  `Papers.arxiv_2012_03428.IsSVMPrimalFeasible`,
  `Papers.arxiv_2012_03428.isSVMPrimalFeasible_iff_unified`,
  `Papers.arxiv_2012_03428.IsSVMPrimalMinimizer`,
  `Papers.arxiv_2012_03428.exists_isSVMPrimalMinimizer`,
  `Papers.arxiv_2012_03428.mem_span_of_isSVMPrimalMinimizer`: soft-margin primal SVM objective,
  constraints, global minimizer existence, and feature-span representer membership in a Hilbert
  space `H` (Eqs. 13a–13c).
* `Papers.arxiv_2012_03428.IsSVMPrimalFeasibleLiteral`,
  `Papers.arxiv_2012_03428.unboundedBelow_svmPrimalObj_literal`: proof that omitting `0 ≤ s k`
  for `k ∈ negSampleFinset` in Eq. (13c) makes the primal objective unbounded below whenever
  `0 < L` and `(posSampleFinset F pts N).card < (negSampleFinset F pts N).card`.
* `Papers.arxiv_2012_03428.IsSVMDualFeasible`,
  `Papers.arxiv_2012_03428.svmDualObj`,
  `Papers.arxiv_2012_03428.IsSVMDualMinimizer`,
  `Papers.arxiv_2012_03428.exists_isSVMDualMinimizer`: dual soft-margin SVM problem and
  compactness attainment of a global dual minimizer for `0 ≤ L` (Eqs. 14a–14c).
* `Papers.arxiv_2012_03428.svmDecisionFunction`,
  `Papers.arxiv_2012_03428.svmDecisionBoundary`,
  `Papers.arxiv_2012_03428.representerWeight`,
  `Papers.arxiv_2012_03428.inner_representerWeight_add_eq_svmDecisionFunction`,
  `Papers.arxiv_2012_03428.inner_representerWeight_kolmogorovFeature`: SVM decision function
  $\phi_N$, estimated boundary $\mathcal{S}_N$, and RKHS representer identity (Eqs. 15–16).
* `Papers.arxiv_2012_03428.neg_svmDualObj_le_svmPrimalObj`,
  `Papers.arxiv_2012_03428.isSVMPrimalMinimizer_and_isSVMDualMinimizer_of_kkt`,
  `Papers.arxiv_2012_03428.exists_svm_primal_dual_kkt_witness`: weak duality, zero-duality-gap
  global optimality under KKT complementarity, and a concrete non-degenerate KKT witness.
* `Papers.arxiv_2012_03428.strictInnerRegion`,
  `Papers.arxiv_2012_03428.strictOuterRegion`,
  `Papers.arxiv_2012_03428.svmInnerApprox`,
  `Papers.arxiv_2012_03428.svmOuterApprox`,
  `Papers.arxiv_2012_03428.not_exists_argmin_strict_inner_threshold`,
  `Papers.arxiv_2012_03428.isGLB_strictInnerThresholdSet_zero`,
  `Papers.arxiv_2012_03428.not_exists_argmax_strict_outer_threshold`,
  `Papers.arxiv_2012_03428.isLUB_strictOuterThresholdSet_zero`,
  `Papers.arxiv_2012_03428.innerMarginThreshold`,
  `Papers.arxiv_2012_03428.outerMarginThreshold`,
  `Papers.arxiv_2012_03428.notMem_svmInnerApprox_of_mem_negSampleFinset`,
  `Papers.arxiv_2012_03428.notMem_svmOuterApprox_of_mem_posSampleFinset`: strict inner/outer
  approximations (Eqs. 17–22), unattained `0` infimum/supremum of the literal strict problems in
  Eqs. (20a)–(20b)/(22a)–(22b), attainment of the non-strict margin thresholds
  `innerMarginThreshold` (`argmax`/`IsLUB`) and `outerMarginThreshold` (`argmin`/`IsGLB`), and
  sample-exclusion guarantees.

## Source correspondence

* Section 3.1, Eqs. (13a)–(13c) (`\label{non:constrained:OP}`, lines 348–360): `svmPrimalObj`,
  `IsSVMPrimalFeasible`, `isSVMPrimalFeasible_iff_unified`, `IsSVMPrimalMinimizer`,
  `exists_isSVMPrimalMinimizer`, `mem_span_of_isSVMPrimalMinimizer`,
  `IsSVMPrimalFeasibleLiteral`, `unboundedBelow_svmPrimalObj_literal`.
* Section 3.1, Eqs. (14a)–(16) (`\label{non:constrained:OP2}`, lines 361–377):
  `IsSVMDualFeasible`, `svmDualObj`,
  `IsSVMDualMinimizer`, `exists_isSVMDualMinimizer`, `svmDecisionFunction`,
  `svmDecisionBoundary`, `representerWeight`,
  `inner_representerWeight_add_eq_svmDecisionFunction`, `neg_svmDualObj_le_svmPrimalObj`,
  `isSVMPrimalMinimizer_and_isSVMDualMinimizer_of_kkt`, `exists_svm_primal_dual_kkt_witness`.
* Section 3.2, Eqs. (17)–(22) (`\label{F+}`, lines 389–423):
  `strictInnerRegion`, `strictOuterRegion`, `svmInnerApprox`, `svmOuterApprox`,
  `not_exists_argmin_strict_inner_threshold`, `isGLB_strictInnerThresholdSet_zero`,
  `not_exists_argmax_strict_outer_threshold`, `isLUB_strictOuterThresholdSet_zero`,
  `innerMarginThreshold`, `outerMarginThreshold`,
  `notMem_svmInnerApprox_of_mem_negSampleFinset`,
  `notMem_svmOuterApprox_of_mem_posSampleFinset`.

## Formalization notes

* Section 3.1, Eq. (13c) (`root.tex`, line 356, `arXiv:2012.03428`): the slack nonnegativity
  constraint `0 ≤ s_k` is written on Eq. (13b) for `k ∈ Π⁺` (line 355) and omitted on Eq. (13c)
  for `k ∈ Π⁻` (line 356). Without `0 ≤ s_k` on `Π⁻`, taking `ρ = 0`, `v = -M`, `s_k = M + 1` on
  `Π⁺`, and `s_k = 1 - M` on `Π⁻` drives the primal objective to `-∞` as `M → +∞` whenever
  `L > 0` and `|Π⁺| < |Π⁻|` (`unboundedBelow_svmPrimalObj_literal`). We include `0 ≤ s k` for all
  `k ∈ Finset.Icc 1 N` in `IsSVMPrimalFeasible`, matching the dual box constraint `0 ≤ α_k ≤ L` in
  Eq. (14c).
* Section 3.2, Eqs. (20a)–(20b) and (22a)–(22b) (`root.tex`, lines 406–407 and 418–419,
  `arXiv:2012.03428`): the literal strict threshold problems `argmin_{ε > 0} ε` subject to
  `φ_N(x_k) > ε` for `x_k ∈ Π⁺` and `argmax_{ε < 0} ε` subject to `φ_N(x_k) < ε` for `x_k ∈ Π⁻`
  have unattained infimum `0` (`isGLB_strictInnerThresholdSet_zero`,
  `not_exists_argmin_strict_inner_threshold`) and unattained supremum `0`
  (`isLUB_strictOuterThresholdSet_zero`, `not_exists_argmax_strict_outer_threshold`). Under
  non-strict `≤`, `innerMarginThreshold` attains the *supremum* (`argmax`, `IsLUB`) of the strict
  feasible set (`isLUB_strictInnerThresholdSet`, `isGreatest_innerMarginThreshold`), and
  symmetrically `outerMarginThreshold` attains the *infimum* (`argmin`, `IsGLB`) of the strict
  feasible set (`isGLB_strictOuterThresholdSet`, `isLeast_outerMarginThreshold`).
-/

public section

namespace Papers.arxiv_2012_03428

open Set
open scoped BigOperators InnerProductSpace

/-! ### 1. Soft-Margin Primal SVM Problem -/

section PrimalSVM

/-- Soft-margin primal SVM objective `(1 / 2) * ‖ρ‖ ^ 2 + L * ∑ k ∈ Finset.Icc 1 N, s k`
(Eq. 13a). -/
@[expose] noncomputable def svmPrimalObj {H : Type*} [NormedAddCommGroup H]
    (L : ℝ) (N : ℕ) (ρ : H) (s : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖ρ‖ ^ 2 + L * ∑ k ∈ Finset.Icc 1 N, s k

/-- Definitional equality for `svmPrimalObj`. -/
theorem svmPrimalObj_def {H : Type*} [NormedAddCommGroup H]
    (L : ℝ) (N : ℕ) (ρ : H) (s : ℕ → ℝ) :
    svmPrimalObj L N ρ s = (1 / 2 : ℝ) * ‖ρ‖ ^ 2 + L * ∑ k ∈ Finset.Icc 1 N, s k :=
  rfl

/-- The soft-margin primal objective is nonnegative whenever `0 ≤ L` and `0 ≤ s k` for all
`k ∈ Finset.Icc 1 N`. -/
theorem svmPrimalObj_nonneg {H : Type*} [NormedAddCommGroup H]
    {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (ρ : H) {s : ℕ → ℝ}
    (hs : ∀ k ∈ Finset.Icc 1 N, 0 ≤ s k) :
    0 ≤ svmPrimalObj L N ρ s := by
  rw [svmPrimalObj_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖ρ‖ ^ 2 := by positivity
  have h2 : 0 ≤ L * ∑ k ∈ Finset.Icc 1 N, s k :=
    mul_nonneg hL (Finset.sum_nonneg hs)
  linarith

/-- Feasibility predicate for the soft-margin primal SVM problem (Eqs. 13b–13c), including slack
nonnegativity `0 ≤ s k` on both `posSampleFinset` and `negSampleFinset`. -/
@[expose] def IsSVMPrimalFeasible {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (ρ : H) (v : ℝ) (s : ℕ → ℝ) : Prop :=
  (∀ k ∈ posSampleFinset F pts N, 1 - s k ≤ ⟪ρ, Γ (pts k)⟫_ℝ + v ∧ 0 ≤ s k) ∧
    (∀ k ∈ negSampleFinset F pts N, ⟪ρ, Γ (pts k)⟫_ℝ + v ≤ -1 + s k ∧ 0 ≤ s k)

/-- Definitional equality for `IsSVMPrimalFeasible`. -/
theorem isSVMPrimalFeasible_def {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (ρ : H) (v : ℝ) (s : ℕ → ℝ) :
    IsSVMPrimalFeasible Γ F pts N ρ v s =
      ((∀ k ∈ posSampleFinset F pts N, 1 - s k ≤ ⟪ρ, Γ (pts k)⟫_ℝ + v ∧ 0 ≤ s k) ∧
        (∀ k ∈ negSampleFinset F pts N, ⟪ρ, Γ (pts k)⟫_ℝ + v ≤ -1 + s k ∧ 0 ≤ s k)) :=
  rfl

@[simp, grind =]
theorem isSVMPrimalFeasible_iff {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : EuclideanSpace ℝ (Fin n) → H} {F : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ} {ρ : H} {v : ℝ} {s : ℕ → ℝ} :
    IsSVMPrimalFeasible Γ F pts N ρ v s ↔
      (∀ k ∈ posSampleFinset F pts N, 1 - s k ≤ ⟪ρ, Γ (pts k)⟫_ℝ + v ∧ 0 ≤ s k) ∧
        (∀ k ∈ negSampleFinset F pts N, ⟪ρ, Γ (pts k)⟫_ℝ + v ≤ -1 + s k ∧ 0 ≤ s k) :=
  Iff.rfl

/-- Unified signed-margin characterization of `IsSVMPrimalFeasible` across all sample indices
`k ∈ Finset.Icc 1 N`. -/
theorem isSVMPrimalFeasible_iff_unified {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : EuclideanSpace ℝ (Fin n) → H} {F : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ} {ρ : H} {v : ℝ} {s : ℕ → ℝ} :
    IsSVMPrimalFeasible Γ F pts N ρ v s ↔
      ∀ k ∈ Finset.Icc 1 N,
        1 - s k ≤ feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v) ∧ 0 ≤ s k := by
  constructor
  · rintro ⟨hpos, hneg⟩ k hk
    by_cases hF : pts k ∈ F
    · have hk_pos : k ∈ posSampleFinset F pts N :=
        mem_posSampleFinset.mpr ⟨Finset.mem_Icc.mp hk, hF⟩
      obtain ⟨h1, h2⟩ := hpos k hk_pos
      rw [feasibilityOracle_of_mem hF, one_mul]
      exact ⟨h1, h2⟩
    · have hk_neg : k ∈ negSampleFinset F pts N :=
        mem_negSampleFinset.mpr ⟨Finset.mem_Icc.mp hk, hF⟩
      obtain ⟨h1, h2⟩ := hneg k hk_neg
      rw [feasibilityOracle_of_notMem hF]
      exact ⟨by linarith, h2⟩
  · intro hall
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨hkIcc, hF⟩ := mem_posSampleFinset.mp hk
      obtain ⟨h1, h2⟩ := hall k (Finset.mem_Icc.mpr hkIcc)
      rw [feasibilityOracle_of_mem hF, one_mul] at h1
      exact ⟨h1, h2⟩
    · obtain ⟨hkIcc, hF⟩ := mem_negSampleFinset.mp hk
      obtain ⟨h1, h2⟩ := hall k (Finset.mem_Icc.mpr hkIcc)
      rw [feasibilityOracle_of_notMem hF] at h1
      exact ⟨by linarith, h2⟩

/-- Global minimizer predicate for the soft-margin primal SVM problem. -/
@[expose] def IsSVMPrimalMinimizer {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (L : ℝ)
    (ρ_star : H) (v_star : ℝ) (s_star : ℕ → ℝ) : Prop :=
  IsSVMPrimalFeasible Γ F pts N ρ_star v_star s_star ∧
    ∀ (ρ : H) (v : ℝ) (s : ℕ → ℝ),
      IsSVMPrimalFeasible Γ F pts N ρ v s →
        svmPrimalObj L N ρ_star s_star ≤ svmPrimalObj L N ρ s

/-- Definitional equality for `IsSVMPrimalMinimizer`. -/
theorem isSVMPrimalMinimizer_def {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (L : ℝ)
    (ρ_star : H) (v_star : ℝ) (s_star : ℕ → ℝ) :
    IsSVMPrimalMinimizer Γ F pts N L ρ_star v_star s_star =
      (IsSVMPrimalFeasible Γ F pts N ρ_star v_star s_star ∧
        ∀ (ρ : H) (v : ℝ) (s : ℕ → ℝ),
          IsSVMPrimalFeasible Γ F pts N ρ v s →
            svmPrimalObj L N ρ_star s_star ≤ svmPrimalObj L N ρ s) :=
  rfl

@[simp, grind =]
theorem isSVMPrimalMinimizer_iff {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : EuclideanSpace ℝ (Fin n) → H} {F : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ} {L : ℝ}
    {ρ_star : H} {v_star : ℝ} {s_star : ℕ → ℝ} :
    IsSVMPrimalMinimizer Γ F pts N L ρ_star v_star s_star ↔
      IsSVMPrimalFeasible Γ F pts N ρ_star v_star s_star ∧
        ∀ (ρ : H) (v : ℝ) (s : ℕ → ℝ),
          IsSVMPrimalFeasible Γ F pts N ρ v s →
            svmPrimalObj L N ρ_star s_star ≤ svmPrimalObj L N ρ s :=
  Iff.rfl

/-- Literal transcription of Eqs. (13b)–(13c) without the slack nonnegativity constraint `0 ≤ s k`
for `k ∈ negSampleFinset F pts N`. -/
@[expose] def IsSVMPrimalFeasibleLiteral {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (ρ : H) (v : ℝ) (s : ℕ → ℝ) : Prop :=
  (∀ k ∈ posSampleFinset F pts N, 1 - s k ≤ ⟪ρ, Γ (pts k)⟫_ℝ + v ∧ 0 ≤ s k) ∧
    (∀ k ∈ negSampleFinset F pts N, ⟪ρ, Γ (pts k)⟫_ℝ + v ≤ -1 + s k)

/-- Definitional equality for `IsSVMPrimalFeasibleLiteral`. -/
theorem isSVMPrimalFeasibleLiteral_def {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (ρ : H) (v : ℝ) (s : ℕ → ℝ) :
    IsSVMPrimalFeasibleLiteral Γ F pts N ρ v s =
      ((∀ k ∈ posSampleFinset F pts N, 1 - s k ≤ ⟪ρ, Γ (pts k)⟫_ℝ + v ∧ 0 ≤ s k) ∧
        (∀ k ∈ negSampleFinset F pts N, ⟪ρ, Γ (pts k)⟫_ℝ + v ≤ -1 + s k)) :=
  rfl

@[simp, grind =]
theorem isSVMPrimalFeasibleLiteral_iff {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : EuclideanSpace ℝ (Fin n) → H} {F : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ} {ρ : H} {v : ℝ} {s : ℕ → ℝ} :
    IsSVMPrimalFeasibleLiteral Γ F pts N ρ v s ↔
      (∀ k ∈ posSampleFinset F pts N, 1 - s k ≤ ⟪ρ, Γ (pts k)⟫_ℝ + v ∧ 0 ≤ s k) ∧
        (∀ k ∈ negSampleFinset F pts N, ⟪ρ, Γ (pts k)⟫_ℝ + v ≤ -1 + s k) :=
  Iff.rfl

/-- Without `0 ≤ s k` on `negSampleFinset`, the soft-margin primal objective is unbounded below
whenever `0 < L` and there are strictly more negative than positive samples in
`Finset.Icc 1 N`. -/
theorem unboundedBelow_svmPrimalObj_literal {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) {L : ℝ} (hL : 0 < L)
    (hcard : (posSampleFinset F pts N).card < (negSampleFinset F pts N).card)
    (B : ℝ) :
    ∃ (ρ : H) (v : ℝ) (s : ℕ → ℝ),
      IsSVMPrimalFeasibleLiteral Γ F pts N ρ v s ∧ svmPrimalObj L N ρ s < B := by
  classical
  let p : ℝ := ((posSampleFinset F pts N).card : ℝ)
  let q : ℝ := ((negSampleFinset F pts N).card : ℝ)
  have hpq : p < q := by
    dsimp only [p, q]
    exact_mod_cast hcard
  have hqp : 0 < q - p := sub_pos.mpr hpq
  let M : ℝ := max 1 ((p + q + (|B| + 1) / L) / (q - p))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : (p + q + (|B| + 1) / L) / (q - p) ≤ M := le_max_right _ _
  let s : ℕ → ℝ := fun k ↦ if pts k ∈ F then M + 1 else 1 - M
  refine ⟨0, -M, s, ?_, ?_⟩
  · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hF : pts k ∈ F := (mem_posSampleFinset.mp hk).2
      have hsk : s k = M + 1 := ite_eq_left_iff.mpr fun h ↦ (h hF).elim
      rw [inner_zero_left, hsk]
      exact ⟨by linarith, by linarith⟩
    · have hF : pts k ∉ F := (mem_negSampleFinset.mp hk).2
      have hsk : s k = 1 - M := ite_eq_right_iff.mpr fun h ↦ (hF h).elim
      rw [inner_zero_left, hsk]
      linarith
  · have hsum_split : ∑ k ∈ Finset.Icc 1 N, s k =
        (∑ k ∈ posSampleFinset F pts N, s k) + ∑ k ∈ negSampleFinset F pts N, s k := by
      rw [← posSampleFinset_union_negSampleFinset F pts N,
        Finset.sum_union (disjoint_posSampleFinset_negSampleFinset F pts N)]
    have hsum_pos : ∑ k ∈ posSampleFinset F pts N, s k = p * (M + 1) := by
      have hcongr : ∀ k ∈ posSampleFinset F pts N, s k = M + 1 := fun k hk ↦
        ite_eq_left_iff.mpr fun h ↦ (h (mem_posSampleFinset.mp hk).2).elim
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hsum_neg : ∑ k ∈ negSampleFinset F pts N, s k = q * (1 - M) := by
      have hcongr : ∀ k ∈ negSampleFinset F pts N, s k = 1 - M := fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ ((mem_negSampleFinset.mp hk).2 h).elim
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hmul_bound : p + q + (|B| + 1) / L ≤ M * (q - p) :=
      (div_le_iff₀ hqp).mp hM2
    have hsum_bound : ∑ k ∈ Finset.Icc 1 N, s k ≤ -((|B| + 1) / L) := by
      linarith [hsum_split, hsum_pos, hsum_neg, hmul_bound]
    have hLsum : L * ∑ k ∈ Finset.Icc 1 N, s k ≤ -(|B| + 1) := by
      calc L * ∑ k ∈ Finset.Icc 1 N, s k
          ≤ L * -((|B| + 1) / L) := mul_le_mul_of_nonneg_left hsum_bound hL.le
        _ = -(|B| + 1) := by field_simp [hL.ne']
    have hB : -(|B| + 1) < B := by linarith [neg_abs_le B]
    rw [svmPrimalObj_def, norm_zero]
    linarith

/-- Existence of a global minimizer for the soft-margin primal SVM problem in any real Hilbert
space `H` whenever `0 ≤ L`. -/
theorem exists_isSVMPrimalMinimizer {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ (ρ_star : H) (v_star : ℝ) (s_star : ℕ → ℝ),
      IsSVMPrimalMinimizer Γ F pts N L ρ_star v_star s_star := by
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨0, 0, fun _ ↦ 1, ?_, fun ρ v s hp ↦ ?_⟩
    · refine isSVMPrimalFeasible_iff_unified.mpr fun k _ ↦ ?_
      rw [inner_zero_left, add_zero, mul_zero]
      exact ⟨by norm_num, by norm_num⟩
    · have h0 : svmPrimalObj 0 N (0 : H) (fun _ ↦ 1) = 0 := by
        rw [svmPrimalObj_def, norm_zero]
        ring
      rw [h0]
      exact svmPrimalObj_nonneg le_rfl N ρ fun k hk ↦ (isSVMPrimalFeasible_iff_unified.mp hp k hk).2
  have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  by_cases hpos_empty : posSampleFinset F pts N = ∅
  · refine ⟨0, -1, fun _ ↦ 0, ⟨?_, ?_⟩, fun ρ v s hp ↦ ?_⟩
    · intro k hk
      rw [hpos_empty] at hk
      exact (Finset.notMem_empty k hk).elim
    · intro k _
      rw [inner_zero_left]
      exact ⟨by norm_num, le_rfl⟩
    · have h0 : svmPrimalObj L N (0 : H) (fun _ ↦ 0) = 0 := by
        rw [svmPrimalObj_def, norm_zero, Finset.sum_const_zero]
        ring
      rw [h0]
      exact svmPrimalObj_nonneg hL N ρ fun k hk ↦ (isSVMPrimalFeasible_iff_unified.mp hp k hk).2
  by_cases hneg_empty : negSampleFinset F pts N = ∅
  · refine ⟨0, 1, fun _ ↦ 0, ⟨?_, ?_⟩, fun ρ v s hp ↦ ?_⟩
    · intro k _
      rw [inner_zero_left]
      exact ⟨by norm_num, le_rfl⟩
    · intro k hk
      rw [hneg_empty] at hk
      exact (Finset.notMem_empty k hk).elim
    · have h0 : svmPrimalObj L N (0 : H) (fun _ ↦ 0) = 0 := by
        rw [svmPrimalObj_def, norm_zero, Finset.sum_const_zero]
        ring
      rw [h0]
      exact svmPrimalObj_nonneg hL N ρ fun k hk ↦ (isSVMPrimalFeasible_iff_unified.mp hp k hk).2
  obtain ⟨k_pos, hk_pos⟩ := Finset.nonempty_iff_ne_empty.mpr hpos_empty
  obtain ⟨k_neg, hk_neg⟩ := Finset.nonempty_iff_ne_empty.mpr hneg_empty
  have hk_pos_Icc : k_pos ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (mem_posSampleFinset.mp hk_pos).1
  have hk_pos_F : pts k_pos ∈ F := (mem_posSampleFinset.mp hk_pos).2
  have hk_neg_Icc : k_neg ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr (mem_negSampleFinset.mp hk_neg).1
  have hk_neg_F : pts k_neg ∉ F := (mem_negSampleFinset.mp hk_neg).2
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by
    have hnat : 1 ≤ N := le_trans (Finset.mem_Icc.mp hk_pos_Icc).1 (Finset.mem_Icc.mp hk_pos_Icc).2
    exact_mod_cast hnat
  let S : Submodule ℝ H :=
    Submodule.span ℝ ((fun k ↦ Γ (pts k)) '' (Finset.Icc 1 N : Set ℕ))
  have hS_fd : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet (Finset.Icc 1 N)).image _)
  have hS_complete : CompleteSpace S := (S.isClosed_of_finiteDimensional).completeSpace_coe
  have hS_proj : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  have hS_proper : ProperSpace S := FiniteDimensional.proper ℝ S
  have hinner_proj : ∀ (ρ : H) (k : ℕ), k ∈ Finset.Icc 1 N →
      ⟪S.starProjection ρ, Γ (pts k)⟫_ℝ = ⟪ρ, Γ (pts k)⟫_ℝ := by
    intro ρ k hk
    have hmem : Γ (pts k) ∈ S :=
      Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩
    have horth := Submodule.starProjection_inner_eq_zero ρ (Γ (pts k)) hmem
    rw [inner_sub_left] at horth
    linarith
  let J : ↥S × ℝ → ℝ := fun p ↦
    (1 / 2 : ℝ) * ‖(p.1 : H)‖ ^ 2 +
      L * ∑ k ∈ Finset.Icc 1 N,
        max 0 (1 - feasibilityOracle F (pts k) * (⟪(p.1 : H), Γ (pts k)⟫_ℝ + p.2))
  have hJ_cont : Continuous J := by
    dsimp only [J]
    fun_prop
  have hJ_zero : J (0, 0) = L * (N : ℝ) := by
    dsimp only [J]
    simp only [ZeroMemClass.coe_zero, norm_zero, sq, mul_zero, zero_add, inner_zero_left, sub_zero,
      max_eq_right zero_le_one, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      Nat.add_sub_cancel]
  let R_ρ : ℝ := Real.sqrt (2 * L * (N : ℝ)) + 1
  let v_lo : ℝ := 1 - (N : ℝ) - R_ρ * ‖Γ (pts k_pos)‖ - 1
  let v_hi : ℝ := (N : ℝ) - 1 + R_ρ * ‖Γ (pts k_neg)‖ + 1
  have hR_nonneg : 0 ≤ R_ρ := by positivity
  have hv_lo_le : v_lo ≤ 0 := by
    have hmul : 0 ≤ R_ρ * ‖Γ (pts k_pos)‖ := mul_nonneg hR_nonneg (norm_nonneg _)
    dsimp only [v_lo]
    linarith
  have hv_hi_ge : 0 ≤ v_hi := by
    have hmul : 0 ≤ R_ρ * ‖Γ (pts k_neg)‖ := mul_nonneg hR_nonneg (norm_nonneg _)
    dsimp only [v_hi]
    linarith
  let K : Set (↥S × ℝ) := Metric.closedBall (0 : ↥S) R_ρ ×ˢ Set.Icc v_lo v_hi
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ↥S) R_ρ).prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), Metric.mem_closedBall_self hR_nonneg, hv_lo_le, hv_hi_ge⟩
  have hmem_K : ∀ p : ↥S × ℝ, J p ≤ L * (N : ℝ) → p ∈ K := by
    intro p hpJ
    have hsum_nonneg :
        0 ≤ ∑ k ∈ Finset.Icc 1 N,
          max 0 (1 - feasibilityOracle F (pts k) * (⟪(p.1 : H), Γ (pts k)⟫_ℝ + p.2)) :=
      Finset.sum_nonneg fun k _ ↦ le_max_left _ _
    have hnorm_sq : ‖(p.1 : H)‖ ^ 2 ≤ 2 * L * (N : ℝ) := by
      have hterm : 0 ≤ L * ∑ k ∈ Finset.Icc 1 N,
          max 0 (1 - feasibilityOracle F (pts k) * (⟪(p.1 : H), Γ (pts k)⟫_ℝ + p.2)) :=
        mul_nonneg hL hsum_nonneg
      dsimp only [J] at hpJ
      linarith
    have hnorm_le : ‖(p.1 : H)‖ ≤ R_ρ := by
      have hsqrt : ‖(p.1 : H)‖ ≤ Real.sqrt (2 * L * (N : ℝ)) := by
        rw [← Real.sqrt_sq (norm_nonneg (p.1 : H))]
        exact Real.sqrt_le_sqrt hnorm_sq
      dsimp only [R_ρ]
      linarith
    have hterm_le : ∀ k ∈ Finset.Icc 1 N,
        1 - feasibilityOracle F (pts k) * (⟪(p.1 : H), Γ (pts k)⟫_ℝ + p.2) ≤ (N : ℝ) := by
      intro k hk
      have hsingle :
          max 0 (1 - feasibilityOracle F (pts k) * (⟪(p.1 : H), Γ (pts k)⟫_ℝ + p.2)) ≤
            ∑ j ∈ Finset.Icc 1 N,
              max 0 (1 - feasibilityOracle F (pts j) * (⟪(p.1 : H), Γ (pts j)⟫_ℝ + p.2)) :=
        Finset.single_le_sum
          (f := fun j ↦
            max 0 (1 - feasibilityOracle F (pts j) * (⟪(p.1 : H), Γ (pts j)⟫_ℝ + p.2)))
          (fun j _ ↦ le_max_left _ _) hk
      have hmul_le :
          L * max 0 (1 - feasibilityOracle F (pts k) * (⟪(p.1 : H), Γ (pts k)⟫_ℝ + p.2)) ≤
            L * (N : ℝ) := by
        have hsq : 0 ≤ (1 / 2 : ℝ) * ‖(p.1 : H)‖ ^ 2 := by positivity
        dsimp only [J] at hpJ
        have hLsingle := mul_le_mul_of_nonneg_left hsingle hL
        linarith
      have hmax_le :
          max 0 (1 - feasibilityOracle F (pts k) * (⟪(p.1 : H), Γ (pts k)⟫_ℝ + p.2)) ≤ (N : ℝ) :=
        le_of_mul_le_mul_left hmul_le hL_pos
      exact le_trans (le_max_right _ _) hmax_le
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hnorm_le
    · have hpos_b := hterm_le k_pos hk_pos_Icc
      rw [feasibilityOracle_of_mem hk_pos_F, one_mul] at hpos_b
      have hcs : ⟪(p.1 : H), Γ (pts k_pos)⟫_ℝ ≤ R_ρ * ‖Γ (pts k_pos)‖ :=
        calc ⟪(p.1 : H), Γ (pts k_pos)⟫_ℝ
            ≤ |⟪(p.1 : H), Γ (pts k_pos)⟫_ℝ| := le_abs_self _
          _ ≤ ‖(p.1 : H)‖ * ‖Γ (pts k_pos)‖ := abs_real_inner_le_norm _ _
          _ ≤ R_ρ * ‖Γ (pts k_pos)‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
      dsimp only [v_lo]
      linarith
    · have hneg_b := hterm_le k_neg hk_neg_Icc
      rw [feasibilityOracle_of_notMem hk_neg_F] at hneg_b
      have hcs : -⟪(p.1 : H), Γ (pts k_neg)⟫_ℝ ≤ R_ρ * ‖Γ (pts k_neg)‖ :=
        calc -⟪(p.1 : H), Γ (pts k_neg)⟫_ℝ
            ≤ |⟪(p.1 : H), Γ (pts k_neg)⟫_ℝ| := neg_le_abs _
          _ ≤ ‖(p.1 : H)‖ * ‖Γ (pts k_neg)‖ := abs_real_inner_le_norm _ _
          _ ≤ R_ρ * ‖Γ (pts k_neg)‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
      dsimp only [v_hi]
      linarith
  obtain ⟨⟨ρ_sub, v_star⟩, _, hmin_K⟩ := hK_compact.exists_isMinOn hK_ne hJ_cont.continuousOn
  let ρ_star : H := (ρ_sub : H)
  let s_star : ℕ → ℝ := fun k ↦
    max 0 (1 - feasibilityOracle F (pts k) * (⟪ρ_star, Γ (pts k)⟫_ℝ + v_star))
  refine ⟨ρ_star, v_star, s_star, ?_, fun ρ v s hp ↦ ?_⟩
  · refine isSVMPrimalFeasible_iff_unified.mpr fun k _ ↦ ?_
    have h1 : 1 - feasibilityOracle F (pts k) * (⟪ρ_star, Γ (pts k)⟫_ℝ + v_star) ≤ s_star k :=
      le_max_right _ _
    have h2 : 0 ≤ s_star k := le_max_left _ _
    exact ⟨by linarith, h2⟩
  · let p' : ↥S × ℝ := (⟨S.starProjection ρ, S.starProjection_apply_mem ρ⟩, v)
    have hp_unif := isSVMPrimalFeasible_iff_unified.mp hp
    have hJ_le_obj : J p' ≤ svmPrimalObj L N ρ s := by
      rw [svmPrimalObj_def]
      dsimp only [J, p']
      have hnorm : ‖S.starProjection ρ‖ ^ 2 ≤ ‖ρ‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (S.norm_starProjection_apply_le ρ) 2
      have hsum :
          ∑ k ∈ Finset.Icc 1 N,
            max 0 (1 - feasibilityOracle F (pts k) * (⟪S.starProjection ρ, Γ (pts k)⟫_ℝ + v)) ≤
            ∑ k ∈ Finset.Icc 1 N, s k := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [hinner_proj ρ k hk]
        obtain ⟨hm, hs0⟩ := hp_unif k hk
        exact max_le hs0 (by linarith)
      have hLsum := mul_le_mul_of_nonneg_left hsum hL
      linarith
    have hmin_le_p' : J (ρ_sub, v_star) ≤ J p' := by
      by_cases hle : J p' ≤ L * (N : ℝ)
      · exact hmin_K (hmem_K p' hle)
      · push Not at hle
        have h0 : J (ρ_sub, v_star) ≤ J (0, 0) :=
          hmin_K ⟨Metric.mem_closedBall_self hR_nonneg, hv_lo_le, hv_hi_ge⟩
        rw [hJ_zero] at h0
        exact h0.trans hle.le
    have hobj_star : svmPrimalObj L N ρ_star s_star = J (ρ_sub, v_star) := rfl
    rw [hobj_star]
    exact hmin_le_p'.trans hJ_le_obj

/-- Every global minimizer weight vector `ρ_star` of the soft-margin primal SVM problem lies in the
finite-dimensional feature span `Submodule.span ℝ ((fun k ↦ Γ (pts k)) '' (Finset.Icc 1 N))`. -/
theorem mem_span_of_isSVMPrimalMinimizer {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : EuclideanSpace ℝ (Fin n) → H} {F : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ} {L : ℝ}
    {ρ_star : H} {v_star : ℝ} {s_star : ℕ → ℝ}
    (hmin : IsSVMPrimalMinimizer Γ F pts N L ρ_star v_star s_star) :
    ρ_star ∈ Submodule.span ℝ ((fun k ↦ Γ (pts k)) '' (Finset.Icc 1 N : Set ℕ)) := by
  let S : Submodule ℝ H :=
    Submodule.span ℝ ((fun k ↦ Γ (pts k)) '' (Finset.Icc 1 N : Set ℕ))
  have hS_fd : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet (Finset.Icc 1 N)).image _)
  have hS_complete : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have hS_proj : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let ρ' : H := S.starProjection ρ_star
  have hp' : IsSVMPrimalFeasible Γ F pts N ρ' v_star s_star := by
    refine isSVMPrimalFeasible_iff_unified.mpr fun k hk ↦ ?_
    have hmem : Γ (pts k) ∈ S :=
      Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩
    have horth := Submodule.starProjection_inner_eq_zero ρ_star (Γ (pts k)) hmem
    rw [inner_sub_left] at horth
    have hinner : ⟪ρ', Γ (pts k)⟫_ℝ = ⟪ρ_star, Γ (pts k)⟫_ℝ := by
      dsimp only [ρ']
      linarith
    rw [hinner]
    exact isSVMPrimalFeasible_iff_unified.mp hmin.1 k hk
  have hobj_le : svmPrimalObj L N ρ_star s_star ≤ svmPrimalObj L N ρ' s_star :=
    hmin.2 ρ' v_star s_star hp'
  rw [svmPrimalObj_def, svmPrimalObj_def] at hobj_le
  have hsq : ‖ρ_star‖ ^ 2 ≤ ‖ρ'‖ ^ 2 := by linarith
  have hge : ‖ρ_star‖ ≤ ‖ρ'‖ := by
    nlinarith [norm_nonneg ρ_star, norm_nonneg ρ']
  have hle : ‖ρ'‖ ≤ ‖ρ_star‖ := S.norm_starProjection_apply_le ρ_star
  exact (S.mem_iff_norm_starProjection ρ_star).mpr (le_antisymm hle hge)

end PrimalSVM

/-! ### 2. Dual Soft-Margin SVM, Representer Identity, and Duality -/

section DualSVM

/-- Dual feasibility predicate for the soft-margin SVM problem (Eqs. 14b–14c). -/
@[expose] def IsSVMDualFeasible {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (L : ℝ) (α : ℕ → ℝ) : Prop :=
  (∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k)) = 0 ∧
    ∀ k ∈ Finset.Icc 1 N, 0 ≤ α k ∧ α k ≤ L

/-- Definitional equality for `IsSVMDualFeasible`. -/
theorem isSVMDualFeasible_def {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (L : ℝ) (α : ℕ → ℝ) :
    IsSVMDualFeasible F pts N L α =
      ((∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k)) = 0 ∧
        ∀ k ∈ Finset.Icc 1 N, 0 ≤ α k ∧ α k ≤ L) :=
  rfl

@[simp, grind =]
theorem isSVMDualFeasible_iff {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ} {L : ℝ} {α : ℕ → ℝ} :
    IsSVMDualFeasible F pts N L α ↔
      (∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k)) = 0 ∧
        ∀ k ∈ Finset.Icc 1 N, 0 ≤ α k ∧ α k ≤ L :=
  Iff.rfl

/-- The zero multiplier sequence is dual feasible whenever `0 ≤ L`. -/
theorem isSVMDualFeasible_zero {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    IsSVMDualFeasible F pts N L 0 :=
  ⟨by simp, fun _ _ ↦ ⟨le_rfl, hL⟩⟩

/-- Dual soft-margin SVM objective (Eq. 14a) expressed directly in terms of a kernel `K`. -/
@[expose] noncomputable def svmDualObj {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (α : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (∑ i ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
      α i * α k * feasibilityOracle F (pts i) * feasibilityOracle F (pts k) *
        K (pts i) (pts k)) -
    ∑ k ∈ Finset.Icc 1 N, α k

/-- Definitional equality for `svmDualObj`. -/
theorem svmDualObj_def {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (α : ℕ → ℝ) :
    svmDualObj K F pts N α =
      (1 / 2 : ℝ) *
        (∑ i ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          α i * α k * feasibilityOracle F (pts i) * feasibilityOracle F (pts k) *
            K (pts i) (pts k)) -
        ∑ k ∈ Finset.Icc 1 N, α k :=
  rfl

/-- Global minimizer predicate for the dual soft-margin SVM problem (Eq. 14). -/
@[expose] def IsSVMDualMinimizer {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (L : ℝ) (α_star : ℕ → ℝ) : Prop :=
  IsSVMDualFeasible F pts N L α_star ∧
    ∀ α, IsSVMDualFeasible F pts N L α →
      svmDualObj K F pts N α_star ≤ svmDualObj K F pts N α

/-- Definitional equality for `IsSVMDualMinimizer`. -/
theorem isSVMDualMinimizer_def {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (L : ℝ) (α_star : ℕ → ℝ) :
    IsSVMDualMinimizer K F pts N L α_star =
      (IsSVMDualFeasible F pts N L α_star ∧
        ∀ α, IsSVMDualFeasible F pts N L α →
          svmDualObj K F pts N α_star ≤ svmDualObj K F pts N α) :=
  rfl

@[simp, grind =]
theorem isSVMDualMinimizer_iff {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)}
    {N : ℕ} {L : ℝ} {α_star : ℕ → ℝ} :
    IsSVMDualMinimizer K F pts N L α_star ↔
      IsSVMDualFeasible F pts N L α_star ∧
        ∀ α, IsSVMDualFeasible F pts N L α →
          svmDualObj K F pts N α_star ≤ svmDualObj K F pts N α :=
  Iff.rfl

/-- Attainment of a global minimizer for the dual soft-margin SVM problem whenever `0 ≤ L`, by
compactness of the feasible polytope on `Finset.Icc 1 N` and continuity of `svmDualObj`. -/
theorem exists_isSVMDualMinimizer {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ α_star : ℕ → ℝ, IsSVMDualMinimizer K F pts N L α_star := by
  let I := Finset.Icc 1 N
  let S : Set (I → ℝ) :=
    {β | (∑ k : I, β k * feasibilityOracle F (pts k.1)) = 0 ∧
      ∀ k : I, β k ∈ Set.Icc (0 : ℝ) L}
  have hS_ne : S.Nonempty :=
    ⟨0, by simp, fun _ ↦ ⟨le_rfl, hL⟩⟩
  have hS_eq : S =
      {β : I → ℝ | (∑ k : I, β k * feasibilityOracle F (pts k.1)) = 0} ∩
        Set.pi Set.univ (fun _ : I ↦ Set.Icc (0 : ℝ) L) := by
    ext β
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left]
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left ?_
    refine isClosed_eq ?_ continuous_const
    fun_prop
  let f : (I → ℝ) → ℝ := fun β ↦
    (1 / 2 : ℝ) * (∑ i : I, ∑ k : I,
      β i * β k * feasibilityOracle F (pts i.1) * feasibilityOracle F (pts k.1) *
        K (pts i.1) (pts k.1)) -
      ∑ k : I, β k
  have hf_cont : Continuous f := by
    fun_prop
  obtain ⟨β_star, hβ_mem, hβ_min⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
  let α_star : ℕ → ℝ := fun k ↦ if hk : k ∈ I then β_star ⟨k, hk⟩ else 0
  have hdual_eq : ∀ α : ℕ → ℝ, svmDualObj K F pts N α = f (fun k : I ↦ α k.1) := by
    intro α
    rw [svmDualObj_def]
    dsimp only [f]
    congr 1
    · congr 1
      rw [← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort I]
    · rw [← Finset.sum_coe_sort I]
  have hα_star_restrict : (fun k : I ↦ α_star k.1) = β_star := by
    ext k
    simp [α_star, k.2]
  refine ⟨α_star, ⟨?_, fun k hk ↦ ?_⟩, fun α hα ↦ ?_⟩
  · have hsum := hβ_mem.1
    rw [← Finset.sum_coe_sort I]
    simpa [α_star] using hsum
  · dsimp only [α_star]
    split_ifs with h
    · exact hβ_mem.2 ⟨k, hk⟩
    · exact (h hk).elim
  · have hα_mem : (fun k : I ↦ α k.1) ∈ S := by
      refine ⟨?_, fun k ↦ ?_⟩
      · rw [Finset.sum_coe_sort I (fun k ↦ α k * feasibilityOracle F (pts k))]
        exact hα.1
      · exact hα.2 k.1 k.2
    rw [hdual_eq α_star, hα_star_restrict, hdual_eq α]
    exact hβ_min hα_mem

/-- Kernel SVM decision function `φ_N(x) = ∑ k ∈ Finset.Icc 1 N, α k * y k * K(x_k, x) + v`
(Eq. 15). -/
@[expose] noncomputable def svmDecisionFunction {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (α : ℕ → ℝ) (v : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * K (pts k) x) + v

/-- Definitional equality for `svmDecisionFunction`. -/
theorem svmDecisionFunction_def {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (α : ℕ → ℝ) (v : ℝ) :
    svmDecisionFunction K F pts N α v =
      fun x ↦ (∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * K (pts k) x) + v :=
  rfl

@[simp, grind =]
theorem svmDecisionFunction_apply {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (α : ℕ → ℝ) (v : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    svmDecisionFunction K F pts N α v x =
      (∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * K (pts k) x) + v :=
  rfl

/-- Estimated feasibility-region boundary `S_N = {x ∈ X | svmDecisionFunction K F pts N α v x = 0}`
(Eq. 16). -/
@[expose] def svmDecisionBoundary {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (α : ℕ → ℝ) (v : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | svmDecisionFunction K F pts N α v x = 0}

/-- Definitional equality for `svmDecisionBoundary`. -/
theorem svmDecisionBoundary_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (α : ℕ → ℝ) (v : ℝ) :
    svmDecisionBoundary X K F pts N α v =
      {x ∈ X | svmDecisionFunction K F pts N α v x = 0} :=
  rfl

@[simp, grind =]
theorem mem_svmDecisionBoundary {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)}
    {N : ℕ} {α : ℕ → ℝ} {v : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ svmDecisionBoundary X K F pts N α v ↔
      x ∈ X ∧ svmDecisionFunction K F pts N α v x = 0 :=
  Iff.rfl

/-- RKHS representer weight vector `∑ k ∈ Finset.Icc 1 N, (α k * feasibilityOracle F (pts k)) •
Γ (pts k)` associated with dual multipliers `α`. -/
@[expose] noncomputable def representerWeight {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (α : ℕ → ℝ) : H :=
  ∑ k ∈ Finset.Icc 1 N, (α k * feasibilityOracle F (pts k)) • Γ (pts k)

/-- Definitional equality for `representerWeight`. -/
theorem representerWeight_def {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (α : ℕ → ℝ) :
    representerWeight Γ F pts N α =
      ∑ k ∈ Finset.Icc 1 N, (α k * feasibilityOracle F (pts k)) • Γ (pts k) :=
  rfl

/-- Representer identity: when `K x y = ⟪Γ x, Γ y⟫_ℝ`, evaluating the feature-space linear form
`⟪representerWeight Γ F pts N α, Γ x⟫_ℝ + v` recovers `svmDecisionFunction K F pts N α v x`. -/
theorem inner_representerWeight_add_eq_svmDecisionFunction {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : EuclideanSpace ℝ (Fin n) → H}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : ∀ x y, K x y = ⟪Γ x, Γ y⟫_ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (α : ℕ → ℝ) (v : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪representerWeight Γ F pts N α, Γ x⟫_ℝ + v = svmDecisionFunction K F pts N α v x := by
  rw [representerWeight_def, sum_inner, svmDecisionFunction_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, hK, mul_assoc]

/-- Specialization of `inner_representerWeight_add_eq_svmDecisionFunction` to the canonical
Kolmogorov feature map `Matrix.PosSemidef.kolmogorovFeature hK` of a positive-semidefinite kernel
`K`. -/
theorem inner_representerWeight_kolmogorovFeature {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : Matrix.PosSemidef K)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (α : ℕ → ℝ) (v : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪representerWeight (Matrix.PosSemidef.kolmogorovFeature hK) F pts N α,
        Matrix.PosSemidef.kolmogorovFeature hK x⟫_ℝ + v =
      svmDecisionFunction K F pts N α v x :=
  inner_representerWeight_add_eq_svmDecisionFunction
    (fun a b ↦ (Matrix.PosSemidef.inner_kolmogorovFeature hK a b).symm) F pts N α v x

/-- Squared RKHS norm of `representerWeight Γ F pts N α` in terms of the Gram kernel `K`. -/
theorem norm_sq_representerWeight {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : EuclideanSpace ℝ (Fin n) → H}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : ∀ x y, K x y = ⟪Γ x, Γ y⟫_ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) (α : ℕ → ℝ) :
    ‖representerWeight Γ F pts N α‖ ^ 2 =
      ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        α i * α k * feasibilityOracle F (pts i) * feasibilityOracle F (pts k) *
          K (pts i) (pts k) := by
  rw [← real_inner_self_eq_norm_sq, representerWeight_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, hK]
  ring

/-- Weak duality between the soft-margin primal and dual SVM problems: for every primal-feasible
`(ρ, v, s)` and dual-feasible `α`, `-svmDualObj K F pts N α ≤ svmPrimalObj L N ρ s`. -/
theorem neg_svmDualObj_le_svmPrimalObj {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : EuclideanSpace ℝ (Fin n) → H}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : ∀ x y, K x y = ⟪Γ x, Γ y⟫_ℝ)
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)}
    {N : ℕ} {L : ℝ} {ρ : H} {v : ℝ} {s α : ℕ → ℝ}
    (hp : IsSVMPrimalFeasible Γ F pts N ρ v s)
    (hd : IsSVMDualFeasible F pts N L α) :
    -svmDualObj K F pts N α ≤ svmPrimalObj L N ρ s := by
  let w := representerWeight Γ F pts N α
  have hp_unif := isSVMPrimalFeasible_iff_unified.mp hp
  have hinner_w : ⟪ρ, w⟫_ℝ =
      ∑ k ∈ Finset.Icc 1 N,
        α k * (feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v)) := by
    have h1 : ⟪ρ, w⟫_ℝ =
        ∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * ⟪ρ, Γ (pts k)⟫_ℝ := by
      rw [show w = representerWeight Γ F pts N α from rfl, representerWeight_def, inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_right]
    have h2 : ∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * v = 0 := by
      rw [← Finset.sum_mul, hd.1, zero_mul]
    calc ⟪ρ, w⟫_ℝ
        = (∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * ⟪ρ, Γ (pts k)⟫_ℝ) +
            ∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * v := by
          rw [h1, h2, add_zero]
      _ = ∑ k ∈ Finset.Icc 1 N,
            α k * (feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_le :
      (∑ k ∈ Finset.Icc 1 N, α k) - L * ∑ k ∈ Finset.Icc 1 N, s k ≤ ⟪ρ, w⟫_ℝ := by
    rw [hinner_w, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨hmargin, hsk⟩ := hp_unif k hk
    obtain ⟨hα0, hαL⟩ := hd.2 k hk
    have h1 : α k * (1 - s k) ≤ α k * (feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v)) :=
      mul_le_mul_of_nonneg_left hmargin hα0
    have h2 : α k * s k ≤ L * s k := mul_le_mul_of_nonneg_right hαL hsk
    linarith
  have hnorm_sq : 0 ≤ ‖ρ - w‖ ^ 2 := sq_nonneg _
  have hexpand : ‖ρ - w‖ ^ 2 = ‖ρ‖ ^ 2 - 2 * ⟪ρ, w⟫_ℝ + ‖w‖ ^ 2 :=
    norm_sub_sq_real ρ w
  have hw_norm : ‖w‖ ^ 2 =
      ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        α i * α k * feasibilityOracle F (pts i) * feasibilityOracle F (pts k) *
          K (pts i) (pts k) :=
    norm_sq_representerWeight hK F pts N α
  rw [svmDualObj_def, svmPrimalObj_def, ← hw_norm]
  linarith

/-- Strong KKT duality: if `(ρ, v, s)` is primal feasible, `α` is dual feasible, `ρ` equals
`representerWeight Γ F pts N α`, and complementary slackness holds on all `k ∈ Finset.Icc 1 N`,
then the duality gap vanishes and both `(ρ, v, s)` and `α` are global minimizers. -/
theorem isSVMPrimalMinimizer_and_isSVMDualMinimizer_of_kkt {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : EuclideanSpace ℝ (Fin n) → H}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : ∀ x y, K x y = ⟪Γ x, Γ y⟫_ℝ)
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)}
    {N : ℕ} {L : ℝ} {ρ : H} {v : ℝ} {s α : ℕ → ℝ}
    (hp : IsSVMPrimalFeasible Γ F pts N ρ v s)
    (hd : IsSVMDualFeasible F pts N L α)
    (hρ : ρ = representerWeight Γ F pts N α)
    (hcomp1 : ∀ k ∈ Finset.Icc 1 N,
      α k * (feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v) - 1 + s k) = 0)
    (hcomp2 : ∀ k ∈ Finset.Icc 1 N, (L - α k) * s k = 0) :
    -svmDualObj K F pts N α = svmPrimalObj L N ρ s ∧
      IsSVMPrimalMinimizer Γ F pts N L ρ v s ∧
      IsSVMDualMinimizer K F pts N L α := by
  have hgap : -svmDualObj K F pts N α = svmPrimalObj L N ρ s := by
    have hinner_ρ : ⟪ρ, ρ⟫_ℝ =
        ∑ k ∈ Finset.Icc 1 N,
          α k * (feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v)) := by
      have h1 : ⟪ρ, ρ⟫_ℝ =
          ∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * ⟪ρ, Γ (pts k)⟫_ℝ := by
        calc ⟪ρ, ρ⟫_ℝ
            = ⟪representerWeight Γ F pts N α, ρ⟫_ℝ := by rw [← hρ]
          _ = ∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * ⟪Γ (pts k), ρ⟫_ℝ := by
              rw [representerWeight_def, sum_inner]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [real_inner_smul_left]
          _ = ∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * ⟪ρ, Γ (pts k)⟫_ℝ := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [real_inner_comm]
      have h2 : ∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * v = 0 := by
        rw [← Finset.sum_mul, hd.1, zero_mul]
      calc ⟪ρ, ρ⟫_ℝ
          = (∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * ⟪ρ, Γ (pts k)⟫_ℝ) +
              ∑ k ∈ Finset.Icc 1 N, α k * feasibilityOracle F (pts k) * v := by
            rw [h1, h2, add_zero]
        _ = ∑ k ∈ Finset.Icc 1 N,
              α k * (feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_eq :
        (∑ k ∈ Finset.Icc 1 N, α k) - L * ∑ k ∈ Finset.Icc 1 N, s k = ⟪ρ, ρ⟫_ℝ := by
      rw [hinner_ρ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hc1 := hcomp1 k hk
      have hc2 := hcomp2 k hk
      linarith
    have hρ_norm : ‖ρ‖ ^ 2 =
        ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          α i * α k * feasibilityOracle F (pts i) * feasibilityOracle F (pts k) *
            K (pts i) (pts k) := by
      rw [hρ]
      exact norm_sq_representerWeight hK F pts N α
    rw [real_inner_self_eq_norm_sq] at hsum_eq
    rw [svmDualObj_def, svmPrimalObj_def, ← hρ_norm]
    linarith
  refine ⟨hgap, ⟨hp, fun ρ' v' s' hp' ↦ ?_⟩, ⟨hd, fun α' hd' ↦ ?_⟩⟩
  · rw [← hgap]
    exact neg_svmDualObj_le_svmPrimalObj hK hp' hd
  · have hweak := neg_svmDualObj_le_svmPrimalObj hK hp hd'
    linarith

/-- Concrete non-vacuity witness for primal-dual KKT strong duality on `EuclideanSpace ℝ (Fin 1)`
with linear kernel `K x y = ⟪x, y⟫_ℝ`, `F = {x | 0 ≤ x 0}`, two opposite unit samples, `L = 1`,
non-zero primal weight `ρ = EuclideanSpace.single 0 1`, and non-zero dual multiplier `α 1 = 1/2`. -/
theorem exists_svm_primal_dual_kkt_witness :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 1))) (pts : ℕ → EuclideanSpace ℝ (Fin 1))
      (ρ : EuclideanSpace ℝ (Fin 1)) (v : ℝ) (s α : ℕ → ℝ),
      ρ ≠ 0 ∧ α 1 ≠ 0 ∧
        -svmDualObj (fun x y : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, y⟫_ℝ) F pts 2 α =
          svmPrimalObj 1 2 ρ s ∧
        IsSVMPrimalMinimizer id F pts 2 1 ρ v s ∧
        IsSVMDualMinimizer (fun x y : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, y⟫_ℝ) F pts 2 1 α := by
  let F : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let pts : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k = 1 then e else -e
  let α : ℕ → ℝ := fun k ↦ if k = 1 ∨ k = 2 then (1 / 2 : ℝ) else 0
  have he0 : e 0 = 1 := by simp [e]
  have hpts1 : pts 1 = e := by simp [pts]
  have hpts2 : pts 2 = -e := by simp [pts]
  have hpts1_mem : pts 1 ∈ F := by
    change 0 ≤ (pts 1) 0
    rw [hpts1, he0]
    norm_num
  have hpts2_notMem : pts 2 ∉ F := by
    change ¬ 0 ≤ (pts 2) 0
    rw [hpts2]
    simp [he0]
  have hy1 : feasibilityOracle F (pts 1) = 1 := feasibilityOracle_of_mem hpts1_mem
  have hy2 : feasibilityOracle F (pts 2) = -1 := feasibilityOracle_of_notMem hpts2_notMem
  have hee : ⟪e, e⟫_ℝ = 1 := by
    simp [e]
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hp : IsSVMPrimalFeasible id F pts 2 e 0 0 := by
    refine isSVMPrimalFeasible_iff_unified.mpr fun k hk ↦ ?_
    rw [hIcc2, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [id_eq, hy1, hpts1, hee]
      simp
    · rw [id_eq, hy2, hpts2, inner_neg_right, hee]
      simp
  have hd : IsSVMDualFeasible F pts 2 1 α := by
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hy1, hy2]
      simp only [α]
      norm_num
    · rw [hIcc2, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp only [α] <;> norm_num
  have hρ : e = representerWeight id F pts 2 α := by
    rw [representerWeight_def, hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      id_eq, id_eq, hy1, hy2, hpts1, hpts2]
    simp only [α, true_or, or_true, ↓reduceIte, mul_one, mul_neg, neg_smul, smul_neg, neg_neg]
    rw [← add_smul]
    norm_num
  have hcomp1 : ∀ k ∈ Finset.Icc 1 2,
      α k * (feasibilityOracle F (pts k) * (⟪e, id (pts k)⟫_ℝ + 0) - 1 + (0 : ℕ → ℝ) k) = 0 := by
    intro k hk
    rw [hIcc2, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [id_eq, hy1, hpts1, hee]
      simp
    · rw [id_eq, hy2, hpts2, inner_neg_right, hee]
      simp
  have hcomp2 : ∀ k ∈ Finset.Icc 1 2, (1 - α k) * (0 : ℕ → ℝ) k = 0 := fun _ _ ↦ by simp
  obtain ⟨hgap, hminP, hminD⟩ :=
    isSVMPrimalMinimizer_and_isSVMDualMinimizer_of_kkt
      (fun _ _ ↦ rfl) hp hd hρ hcomp1 hcomp2
  have he_ne : e ≠ 0 := by
    intro h
    have h0 : e 0 = 0 := by simp [h]
    linarith [he0, h0]
  have hα1_ne : α 1 ≠ 0 := by
    simp only [α]
    norm_num
  exact ⟨F, pts, e, 0, 0, α, he_ne, hα1_ne, hgap, hminP, hminD⟩

end DualSVM

/-! ### 3. Inner and Outer Approximations of the Feasible Region -/

section InnerOuterApprox

/-- Strict inner region `F⁺ = {x ∈ X | ε < φ x}` (Eq. 17). -/
@[expose] def strictInnerRegion {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | ε < φ x}

/-- Definitional equality for `strictInnerRegion`. -/
theorem strictInnerRegion_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    strictInnerRegion X φ ε = {x ∈ X | ε < φ x} :=
  rfl

@[simp, grind =]
theorem mem_strictInnerRegion {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ strictInnerRegion X φ ε ↔ x ∈ X ∧ ε < φ x :=
  Iff.rfl

/-- Strict outer region `F⁻ = {x ∈ X | φ x < -ε}` (Eq. 18). -/
@[expose] def strictOuterRegion {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | φ x < -ε}

/-- Definitional equality for `strictOuterRegion`. -/
theorem strictOuterRegion_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    strictOuterRegion X φ ε = {x ∈ X | φ x < -ε} :=
  rfl

@[simp, grind =]
theorem mem_strictOuterRegion {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ strictOuterRegion X φ ε ↔ x ∈ X ∧ φ x < -ε :=
  Iff.rfl

/-- For `0 ≤ ε`, `strictInnerRegion X φ ε` and `strictOuterRegion X φ ε` are disjoint. -/
theorem disjoint_strictInnerRegion_strictOuterRegion {n : ℕ}
    (X : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Disjoint (strictInnerRegion X φ ε) (strictOuterRegion X φ ε) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  have hlt1 := (mem_strictInnerRegion.mp h1).2
  have hlt2 := (mem_strictOuterRegion.mp h2).2
  linarith

/-- SVM inner approximation `F_N⁺ = {x ∈ X | ε_pos < φ_N x}` (Eq. 19). -/
@[expose] def svmInnerApprox {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (φ_N : EuclideanSpace ℝ (Fin n) → ℝ) (ε_pos : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | ε_pos < φ_N x}

/-- Definitional equality for `svmInnerApprox`. -/
theorem svmInnerApprox_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (φ_N : EuclideanSpace ℝ (Fin n) → ℝ) (ε_pos : ℝ) :
    svmInnerApprox X φ_N ε_pos = {x ∈ X | ε_pos < φ_N x} :=
  rfl

@[simp, grind =]
theorem mem_svmInnerApprox {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ} {ε_pos : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ svmInnerApprox X φ_N ε_pos ↔ x ∈ X ∧ ε_pos < φ_N x :=
  Iff.rfl

/-- SVM outer approximation `F_N⁻ = {x ∈ X | φ_N x < ε_neg}` (Eq. 21). -/
@[expose] def svmOuterApprox {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (φ_N : EuclideanSpace ℝ (Fin n) → ℝ) (ε_neg : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | φ_N x < ε_neg}

/-- Definitional equality for `svmOuterApprox`. -/
theorem svmOuterApprox_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (φ_N : EuclideanSpace ℝ (Fin n) → ℝ) (ε_neg : ℝ) :
    svmOuterApprox X φ_N ε_neg = {x ∈ X | φ_N x < ε_neg} :=
  rfl

@[simp, grind =]
theorem mem_svmOuterApprox {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ} {ε_neg : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ svmOuterApprox X φ_N ε_neg ↔ x ∈ X ∧ φ_N x < ε_neg :=
  Iff.rfl

/-- Non-attainment of Eqs. (20a)–(20b): whenever `posSampleFinset F pts N` is nonempty and
`0 < φ_N (pts k)` on `posSampleFinset F pts N`, the strict feasible set
`{ε > 0 | ∀ k ∈ Π⁺, ε < φ_N (pts k)}` is nonempty yet has no minimum `ε_star`. -/
theorem not_exists_argmin_strict_inner_threshold {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (posSampleFinset F pts N).Nonempty)
    (hpos : ∀ k ∈ posSampleFinset F pts N, 0 < φ_N (pts k)) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ posSampleFinset F pts N, ε < φ_N (pts k)) ∧
      ¬ ∃ ε_star : ℝ,
        (0 < ε_star ∧ ∀ k ∈ posSampleFinset F pts N, ε_star < φ_N (pts k)) ∧
          ∀ ε : ℝ, (0 < ε ∧ ∀ k ∈ posSampleFinset F pts N, ε < φ_N (pts k)) → ε_star ≤ ε := by
  refine ⟨⟨(posSampleFinset F pts N).inf' hne (fun k ↦ φ_N (pts k)) / 2, ?_, ?_⟩, ?_⟩
  · exact half_pos ((Finset.lt_inf'_iff hne).mpr hpos)
  · intro k hk
    have hm_pos : 0 < (posSampleFinset F pts N).inf' hne (fun j ↦ φ_N (pts j)) :=
      (Finset.lt_inf'_iff hne).mpr hpos
    exact (half_lt_self hm_pos).trans_le (Finset.inf'_le (fun j ↦ φ_N (pts j)) hk)
  · rintro ⟨ε_star, ⟨hε_pos, hε_feas⟩, hε_min⟩
    have hle : ε_star ≤ ε_star / 2 :=
      hε_min (ε_star / 2) ⟨half_pos hε_pos, fun k hk ↦ by linarith [hε_feas k hk]⟩
    linarith

/-- Non-attainment of Eqs. (22a)–(22b): whenever `negSampleFinset F pts N` is nonempty and
`φ_N (pts k) < 0` on `negSampleFinset F pts N`, the strict feasible set
`{ε < 0 | ∀ k ∈ Π⁻, φ_N (pts k) < ε}` is nonempty yet has no maximum `ε_star`. -/
theorem not_exists_argmax_strict_outer_threshold {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (negSampleFinset F pts N).Nonempty)
    (hneg : ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < 0) :
    (∃ ε : ℝ, ε < 0 ∧ ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < ε) ∧
      ¬ ∃ ε_star : ℝ,
        (ε_star < 0 ∧ ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < ε_star) ∧
          ∀ ε : ℝ, (ε < 0 ∧ ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < ε) → ε ≤ ε_star := by
  refine ⟨⟨(negSampleFinset F pts N).sup' hne (fun k ↦ φ_N (pts k)) / 2, ?_, ?_⟩, ?_⟩
  · have hm_neg : (negSampleFinset F pts N).sup' hne (fun j ↦ φ_N (pts j)) < 0 :=
      (Finset.sup'_lt_iff hne).mpr hneg
    linarith
  · intro k hk
    have hm_neg : (negSampleFinset F pts N).sup' hne (fun j ↦ φ_N (pts j)) < 0 :=
      (Finset.sup'_lt_iff hne).mpr hneg
    have hle : φ_N (pts k) ≤ (negSampleFinset F pts N).sup' hne (fun j ↦ φ_N (pts j)) :=
      Finset.le_sup' (fun j ↦ φ_N (pts j)) hk
    linarith
  · rintro ⟨ε_star, ⟨hε_neg, hε_feas⟩, hε_max⟩
    have hle : ε_star / 2 ≤ ε_star :=
      hε_max (ε_star / 2) ⟨by linarith, fun k hk ↦ by linarith [hε_feas k hk]⟩
    linarith

/-- Attained non-strict positive margin threshold `min_{k ∈ Π⁺} φ_N (pts k)`. Under non-strict `≤`,
this threshold attains the *supremum* (`argmax`, `IsLUB`) of the feasible set of Eqs. (20a)–(20b),
whereas the literal `argmin` of Eqs. (20a)–(20b) has unattained infimum `0`
(`isGLB_strictInnerThresholdSet_zero`). -/
@[expose] noncomputable def innerMarginThreshold {n : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (φ_N : EuclideanSpace ℝ (Fin n) → ℝ)
    (hne : (posSampleFinset F pts N).Nonempty) : ℝ :=
  (posSampleFinset F pts N).inf' hne (fun k ↦ φ_N (pts k))

/-- Definitional equality for `innerMarginThreshold`. -/
theorem innerMarginThreshold_def {n : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (φ_N : EuclideanSpace ℝ (Fin n) → ℝ)
    (hne : (posSampleFinset F pts N).Nonempty) :
    innerMarginThreshold F pts N φ_N hne =
      (posSampleFinset F pts N).inf' hne (fun k ↦ φ_N (pts k)) :=
  rfl

/-- `innerMarginThreshold` is strictly positive whenever `0 < φ_N (pts k)` on
`posSampleFinset F pts N`. -/
theorem innerMarginThreshold_pos {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (posSampleFinset F pts N).Nonempty)
    (hpos : ∀ k ∈ posSampleFinset F pts N, 0 < φ_N (pts k)) :
    0 < innerMarginThreshold F pts N φ_N hne :=
  (Finset.lt_inf'_iff hne).mpr hpos

/-- Every positive sample satisfies `innerMarginThreshold F pts N φ_N hne ≤ φ_N (pts k)`. -/
theorem innerMarginThreshold_le {n : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (φ_N : EuclideanSpace ℝ (Fin n) → ℝ)
    (hne : (posSampleFinset F pts N).Nonempty)
    {k : ℕ} (hk : k ∈ posSampleFinset F pts N) :
    innerMarginThreshold F pts N φ_N hne ≤ φ_N (pts k) :=
  Finset.inf'_le (fun k ↦ φ_N (pts k)) hk

/-- Under non-strict `≤`, `innerMarginThreshold` attains the *supremum* (`argmax`, greatest
element) of all positive lower bounds on `{φ_N (pts k) | k ∈ posSampleFinset F pts N}` (in contrast
to the literal `argmin` of Eqs. (20a)–(20b), whose infimum `0` is unattained). -/
theorem isGreatest_innerMarginThreshold {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (posSampleFinset F pts N).Nonempty)
    (hpos : ∀ k ∈ posSampleFinset F pts N, 0 < φ_N (pts k)) :
    (0 < innerMarginThreshold F pts N φ_N hne ∧
      ∀ k ∈ posSampleFinset F pts N,
        innerMarginThreshold F pts N φ_N hne ≤ φ_N (pts k)) ∧
      ∀ ε : ℝ, (0 < ε ∧ ∀ k ∈ posSampleFinset F pts N, ε ≤ φ_N (pts k)) →
        ε ≤ innerMarginThreshold F pts N φ_N hne :=
  ⟨⟨innerMarginThreshold_pos hne hpos, fun _ hk ↦ innerMarginThreshold_le F pts N φ_N hne hk⟩,
    fun _ hε ↦ (Finset.le_inf'_iff hne _).mpr hε.2⟩

/-- `innerMarginThreshold` is the least upper bound (`IsLUB`, i.e., supremum) of the strict
feasible set of Eqs. (20a)–(20b), whereas its greatest lower bound (`IsGLB`) is `0`. -/
theorem isLUB_strictInnerThresholdSet {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (posSampleFinset F pts N).Nonempty)
    (hpos : ∀ k ∈ posSampleFinset F pts N, 0 < φ_N (pts k)) :
    IsLUB {ε : ℝ | 0 < ε ∧ ∀ k ∈ posSampleFinset F pts N, ε < φ_N (pts k)}
      (innerMarginThreshold F pts N φ_N hne) := by
  refine ⟨fun ε hε ↦ ?_, fun b hb ↦ ?_⟩
  · exact (Finset.le_inf'_iff hne _).mpr fun k hk ↦ (hε.2 k hk).le
  · by_contra hlt
    push Not at hlt
    have hm : 0 < innerMarginThreshold F pts N φ_N hne := innerMarginThreshold_pos hne hpos
    let ε := max (innerMarginThreshold F pts N φ_N hne / 2)
      ((innerMarginThreshold F pts N φ_N hne + b) / 2)
    have hε_pos : 0 < ε := lt_of_lt_of_le (half_pos hm) (le_max_left _ _)
    have hε_lt_m : ε < innerMarginThreshold F pts N φ_N hne :=
      max_lt (half_lt_self hm) (by linarith)
    have hε_mem : ε ∈ {ε : ℝ | 0 < ε ∧ ∀ k ∈ posSampleFinset F pts N, ε < φ_N (pts k)} :=
      ⟨hε_pos, fun k hk ↦ hε_lt_m.trans_le (innerMarginThreshold_le F pts N φ_N hne hk)⟩
    have hb_le : ε ≤ b := hb hε_mem
    have hb_lt_ε : b < ε := lt_max_of_lt_right (by linarith)
    linarith

/-- The infimum (`IsGLB`) of the strict feasible set of Eqs. (20a)–(20b) is `0` whenever
`posSampleFinset F pts N` is nonempty and `0 < φ_N (pts k)` on `posSampleFinset F pts N`. -/
theorem isGLB_strictInnerThresholdSet_zero {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (posSampleFinset F pts N).Nonempty)
    (hpos : ∀ k ∈ posSampleFinset F pts N, 0 < φ_N (pts k)) :
    IsGLB {ε : ℝ | 0 < ε ∧ ∀ k ∈ posSampleFinset F pts N, ε < φ_N (pts k)} 0 := by
  refine ⟨fun ε hε ↦ hε.1.le, fun b hb ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hm : 0 < innerMarginThreshold F pts N φ_N hne := innerMarginThreshold_pos hne hpos
  let ε : ℝ := min (innerMarginThreshold F pts N φ_N hne / 2) (b / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hm) (half_pos hlt)
  have hε_lt_m : ε < innerMarginThreshold F pts N φ_N hne :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hm)
  have hε_mem : ε ∈ {ε : ℝ | 0 < ε ∧ ∀ k ∈ posSampleFinset F pts N, ε < φ_N (pts k)} :=
    ⟨hε_pos, fun k hk ↦ hε_lt_m.trans_le (innerMarginThreshold_le F pts N φ_N hne hk)⟩
  have hb_le : b ≤ ε := hb hε_mem
  have hε_lt_b : ε < b := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hlt)
  linarith

/-- Attained non-strict negative margin threshold `max_{k ∈ Π⁻} φ_N (pts k)`. Under non-strict `≤`,
this threshold attains the *infimum* (`argmin`, `IsGLB`) of the feasible set of Eqs. (22a)–(22b),
whereas the literal `argmax` of Eqs. (22a)–(22b) has unattained supremum `0`
(`isLUB_strictOuterThresholdSet_zero`). -/
@[expose] noncomputable def outerMarginThreshold {n : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (φ_N : EuclideanSpace ℝ (Fin n) → ℝ)
    (hne : (negSampleFinset F pts N).Nonempty) : ℝ :=
  (negSampleFinset F pts N).sup' hne (fun k ↦ φ_N (pts k))

/-- Definitional equality for `outerMarginThreshold`. -/
theorem outerMarginThreshold_def {n : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (φ_N : EuclideanSpace ℝ (Fin n) → ℝ)
    (hne : (negSampleFinset F pts N).Nonempty) :
    outerMarginThreshold F pts N φ_N hne =
      (negSampleFinset F pts N).sup' hne (fun k ↦ φ_N (pts k)) :=
  rfl

/-- `outerMarginThreshold` is strictly negative whenever `φ_N (pts k) < 0` on
`negSampleFinset F pts N`. -/
theorem outerMarginThreshold_neg {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (negSampleFinset F pts N).Nonempty)
    (hneg : ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < 0) :
    outerMarginThreshold F pts N φ_N hne < 0 :=
  (Finset.sup'_lt_iff hne).mpr hneg

/-- Every negative sample satisfies `φ_N (pts k) ≤ outerMarginThreshold F pts N φ_N hne`. -/
theorem le_outerMarginThreshold {n : ℕ}
    (F : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (φ_N : EuclideanSpace ℝ (Fin n) → ℝ)
    (hne : (negSampleFinset F pts N).Nonempty)
    {k : ℕ} (hk : k ∈ negSampleFinset F pts N) :
    φ_N (pts k) ≤ outerMarginThreshold F pts N φ_N hne :=
  Finset.le_sup' (fun k ↦ φ_N (pts k)) hk

/-- Under non-strict `≤`, `outerMarginThreshold` attains the *infimum* (`argmin`, least element) of
all negative upper bounds on `{φ_N (pts k) | k ∈ negSampleFinset F pts N}` (in contrast to the
literal `argmax` of Eqs. (22a)–(22b), whose supremum `0` is unattained). -/
theorem isLeast_outerMarginThreshold {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (negSampleFinset F pts N).Nonempty)
    (hneg : ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < 0) :
    (outerMarginThreshold F pts N φ_N hne < 0 ∧
      ∀ k ∈ negSampleFinset F pts N,
        φ_N (pts k) ≤ outerMarginThreshold F pts N φ_N hne) ∧
      ∀ ε : ℝ, (ε < 0 ∧ ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) ≤ ε) →
        outerMarginThreshold F pts N φ_N hne ≤ ε :=
  ⟨⟨outerMarginThreshold_neg hne hneg, fun _ hk ↦ le_outerMarginThreshold F pts N φ_N hne hk⟩,
    fun _ hε ↦ (Finset.sup'_le_iff hne _).mpr hε.2⟩

/-- `outerMarginThreshold` is the greatest lower bound (`IsGLB`, i.e., infimum) of the strict
feasible set of Eqs. (22a)–(22b), whereas its least upper bound (`IsLUB`) is `0`. -/
theorem isGLB_strictOuterThresholdSet {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (negSampleFinset F pts N).Nonempty)
    (hneg : ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < 0) :
    IsGLB {ε : ℝ | ε < 0 ∧ ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < ε}
      (outerMarginThreshold F pts N φ_N hne) := by
  refine ⟨fun ε hε ↦ ?_, fun b hb ↦ ?_⟩
  · exact (Finset.sup'_le_iff hne _).mpr fun k hk ↦ (hε.2 k hk).le
  · by_contra hlt
    push Not at hlt
    have hm : outerMarginThreshold F pts N φ_N hne < 0 := outerMarginThreshold_neg hne hneg
    let ε := min (outerMarginThreshold F pts N φ_N hne / 2)
      ((outerMarginThreshold F pts N φ_N hne + b) / 2)
    have hε_neg : ε < 0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hm_lt_ε : outerMarginThreshold F pts N φ_N hne < ε := lt_min (by linarith) (by linarith)
    have hε_mem : ε ∈ {ε : ℝ | ε < 0 ∧ ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < ε} :=
      ⟨hε_neg, fun k hk ↦ (le_outerMarginThreshold F pts N φ_N hne hk).trans_lt hm_lt_ε⟩
    have hb_le : b ≤ ε := hb hε_mem
    have hε_lt_b : ε < b := min_lt_of_right_lt (by linarith)
    linarith

/-- The supremum (`IsLUB`) of the strict feasible set of Eqs. (22a)–(22b) is `0` whenever
`negSampleFinset F pts N` is nonempty and `φ_N (pts k) < 0` on `negSampleFinset F pts N`. -/
theorem isLUB_strictOuterThresholdSet_zero {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (negSampleFinset F pts N).Nonempty)
    (hneg : ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < 0) :
    IsLUB {ε : ℝ | ε < 0 ∧ ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < ε} 0 := by
  refine ⟨fun ε hε ↦ hε.1.le, fun b hb ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hm : outerMarginThreshold F pts N φ_N hne < 0 := outerMarginThreshold_neg hne hneg
  let ε : ℝ := max (outerMarginThreshold F pts N φ_N hne / 2) (b / 2)
  have hε_neg : ε < 0 := max_lt (by linarith) (by linarith)
  have hm_lt_ε : outerMarginThreshold F pts N φ_N hne < ε :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hε_mem : ε ∈ {ε : ℝ | ε < 0 ∧ ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) < ε} :=
    ⟨hε_neg, fun k hk ↦ (le_outerMarginThreshold F pts N φ_N hne hk).trans_lt hm_lt_ε⟩
  have hb_le : ε ≤ b := hb hε_mem
  have hb_lt_ε : b < ε := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  linarith

/-- Whenever `0 ≤ ε_pos` and `φ_N (pts k) ≤ 0` on `negSampleFinset F pts N`, `svmInnerApprox X
φ_N ε_pos` contains no infeasible sample `pts k` (`k ∈ negSampleFinset F pts N`). -/
theorem notMem_svmInnerApprox_of_mem_negSampleFinset {n : ℕ}
    {X F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ} {ε_pos : ℝ}
    (hε : 0 ≤ ε_pos)
    (hneg : ∀ k ∈ negSampleFinset F pts N, φ_N (pts k) ≤ 0)
    {k : ℕ} (hk : k ∈ negSampleFinset F pts N) :
    pts k ∉ svmInnerApprox X φ_N ε_pos := by
  intro hmem
  have h1 := (mem_svmInnerApprox.mp hmem).2
  have h2 := hneg k hk
  linarith

/-- Whenever `ε_neg ≤ 0` and `0 ≤ φ_N (pts k)` on `posSampleFinset F pts N`, `svmOuterApprox X
φ_N ε_neg` contains no feasible sample `pts k` (`k ∈ posSampleFinset F pts N`). -/
theorem notMem_svmOuterApprox_of_mem_posSampleFinset {n : ℕ}
    {X F : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ}
    {φ_N : EuclideanSpace ℝ (Fin n) → ℝ} {ε_neg : ℝ}
    (hε : ε_neg ≤ 0)
    (hpos : ∀ k ∈ posSampleFinset F pts N, 0 ≤ φ_N (pts k))
    {k : ℕ} (hk : k ∈ posSampleFinset F pts N) :
    pts k ∉ svmOuterApprox X φ_N ε_neg := by
  intro hmem
  have h1 := (mem_svmOuterApprox.mp hmem).2
  have h2 := hpos k hk
  linarith

end InnerOuterApprox

end Papers.arxiv_2012_03428
