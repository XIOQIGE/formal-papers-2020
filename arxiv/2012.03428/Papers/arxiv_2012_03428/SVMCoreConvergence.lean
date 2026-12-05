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

public import Papers.arxiv_2012_03428.SVMConvergence
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Core-Sample SVM Minimizers and Pointwise Sign Separation

This module continues the formalization of Section 3.3 (Theorem 1) of Yuanqiang Zhou, Dewei Li,
Yugeng Xi, and Yunwen Xu, *"Data-driven approximation for feasible regions in nonlinear model
predictive control"*, `arXiv:2012.03428` (2020-12-06), establishing existence of core-sample
soft-margin SVM primal minimizers, Chakrabarty–Steinwart pointwise sign separation on compact
inner/outer subsets, the Gaussian RBF RKHS Lipschitz bound, and a joint non-vacuity witness for
both SVM convergence theorems under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_03428.coreSampleFinset`,
  `Papers.arxiv_2012_03428.coreSVMPrimalObj`,
  `Papers.arxiv_2012_03428.IsCoreSVMPrimalFeasible`,
  `Papers.arxiv_2012_03428.IsCoreSVMPrimalMinimizer`,
  `Papers.arxiv_2012_03428.exists_isCoreSVMPrimalMinimizer`: core-sample soft-margin SVM
  formulation on disjoint compact core subsets `A, B ⊆ X` and global minimizer existence in any
  real Hilbert space for `0 ≤ L`.
* `Papers.arxiv_2012_03428.svm_core_minimizer_pointwise_sign_separation`: pointwise sign
  separation on compact inner/outer test subsets `Kpos ⊆ interior A`, `Kneg ⊆ interior B` and
  zero-set localization inside `X \ (Kpos ∪ Kneg)` for every core-sample SVM primal minimizer.
* `Papers.arxiv_2012_03428.lipschitzOn_kolmogorov_inner_gaussianRBF`: Lipschitz constant
  `‖ρ‖ / σ` for Gaussian RBF RKHS linear functionals.
* `Papers.arxiv_2012_03428.exists_svm_convergence_nonvacuity_witness`: unconditional joint
  non-vacuity witness verifying all hypotheses of `svm_primal_minimizer_empirical_consistent` and
  `svm_core_minimizer_pointwise_sign_separation` simultaneously.

## Source correspondence

* Section 3.3, Theorem 1 (`root.tex`, lines 459–466): `exists_isCoreSVMPrimalMinimizer`,
  `svm_core_minimizer_pointwise_sign_separation`, `lipschitzOn_kolmogorov_inner_gaussianRBF`, and
  `exists_svm_convergence_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2012_03428

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators InnerProductSpace Topology

section SVMCoreConvergence

/-- Uniform Lebesgue-ball radius inside an open set `U` around a compact subset `K ⊆ U`. -/
private lemma exists_ball_radius_of_isCompact_subset_isOpen {n : ℕ}
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, Metric.ball x r ⊆ U := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ hx ↦ False.elim hx⟩
  · rcases Uᶜ.eq_empty_or_nonempty with hUc | hUc_ne
    · have hU_univ : U = Set.univ := compl_empty_iff.mp hUc
      exact ⟨1, one_pos, fun x _ ↦ by rw [hU_univ]; exact subset_univ _⟩
    · let d : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Metric.infDist x Uᶜ
      have hd_cont : Continuous d := Metric.continuous_infDist_pt Uᶜ
      obtain ⟨x₀, hx₀K, hmin⟩ := hK.exists_isMinOn hKne hd_cont.continuousOn
      have hx₀_pos : 0 < d x₀ := by
        obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hKU hx₀K))
        refine hρ.trans_le ((Metric.le_infDist hUc_ne).mpr fun y hy ↦ ?_)
        by_contra hlt
        exact hy (hball (mem_ball'.mpr (by simpa [dist_comm] using not_le.mp hlt)))
      refine ⟨d x₀, hx₀_pos, fun x hxK y hy ↦ ?_⟩
      by_contra hyU
      have hle : d x ≤ dist x y := Metric.infDist_le_dist_of_mem hyU
      have hdist : dist x y < d x₀ := by simpa [dist_comm] using mem_ball.mp hy
      have hmin_x : d x₀ ≤ d x := hmin hxK
      linarith

/-- Sample indices in `Finset.Icc 1 N` landing inside the compact core pair `A ∪ B`
(Chakrabarty–Steinwart core-sample training set). -/
@[expose] noncomputable def coreSampleFinset {n : ℕ}
    (A B : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun k ↦ pts k ∈ A ∨ pts k ∈ B)
    (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)

/-- Definitional equality for `coreSampleFinset`. -/
theorem coreSampleFinset_def {n : ℕ}
    (A B : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    coreSampleFinset A B pts N =
      @Finset.filter ℕ (fun k ↦ pts k ∈ A ∨ pts k ∈ B)
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N) := rfl

@[simp, grind =] theorem mem_coreSampleFinset {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N k : ℕ} :
    k ∈ coreSampleFinset A B pts N ↔ (1 ≤ k ∧ k ≤ N) ∧ (pts k ∈ A ∨ pts k ∈ B) := by
  rw [coreSampleFinset_def, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _),
    Finset.mem_Icc]

/-- Core-sample soft-margin primal SVM objective summed over `coreSampleFinset A B pts N`. -/
@[expose] noncomputable def coreSVMPrimalObj {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (A B : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (L : ℝ) (N : ℕ) (ρ : H) (s : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖ρ‖ ^ 2 + L * ∑ k ∈ coreSampleFinset A B pts N, s k

/-- Definitional equality for `coreSVMPrimalObj`. -/
theorem coreSVMPrimalObj_def {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (A B : Set (EuclideanSpace ℝ (Fin n))) (pts : ℕ → EuclideanSpace ℝ (Fin n))
    (L : ℝ) (N : ℕ) (ρ : H) (s : ℕ → ℝ) :
    coreSVMPrimalObj A B pts L N ρ s =
      (1 / 2 : ℝ) * ‖ρ‖ ^ 2 + L * ∑ k ∈ coreSampleFinset A B pts N, s k := rfl

/-- Primal feasibility predicate for the core-sample soft-margin SVM problem on `A ∪ B`. -/
@[expose] def IsCoreSVMPrimalFeasible {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F A B : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (ρ : H) (v : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ k ∈ coreSampleFinset A B pts N,
    1 - s k ≤ feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v) ∧ 0 ≤ s k

/-- Definitional equality for `IsCoreSVMPrimalFeasible`. -/
theorem isCoreSVMPrimalFeasible_def {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F A B : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (ρ : H) (v : ℝ) (s : ℕ → ℝ) :
    IsCoreSVMPrimalFeasible Γ F A B pts N ρ v s =
      (∀ k ∈ coreSampleFinset A B pts N,
        1 - s k ≤ feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v) ∧ 0 ≤ s k) := rfl

@[simp, grind =] theorem isCoreSVMPrimalFeasible_iff {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : EuclideanSpace ℝ (Fin n) → H} {F A B : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ} {ρ : H} {v : ℝ} {s : ℕ → ℝ} :
    IsCoreSVMPrimalFeasible Γ F A B pts N ρ v s ↔
      ∀ k ∈ coreSampleFinset A B pts N,
        1 - s k ≤ feasibilityOracle F (pts k) * (⟪ρ, Γ (pts k)⟫_ℝ + v) ∧ 0 ≤ s k := Iff.rfl

/-- Global minimizer predicate for the core-sample soft-margin primal SVM problem on `A ∪ B`. -/
@[expose] def IsCoreSVMPrimalMinimizer {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F A B : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (L : ℝ)
    (ρ_star : H) (v_star : ℝ) (s_star : ℕ → ℝ) : Prop :=
  IsCoreSVMPrimalFeasible Γ F A B pts N ρ_star v_star s_star ∧
    ∀ (ρ : H) (v : ℝ) (s : ℕ → ℝ),
      IsCoreSVMPrimalFeasible Γ F A B pts N ρ v s →
        coreSVMPrimalObj A B pts L N ρ_star s_star ≤ coreSVMPrimalObj A B pts L N ρ s

/-- Definitional equality for `IsCoreSVMPrimalMinimizer`. -/
theorem isCoreSVMPrimalMinimizer_def {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F A B : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) (L : ℝ)
    (ρ_star : H) (v_star : ℝ) (s_star : ℕ → ℝ) :
    IsCoreSVMPrimalMinimizer Γ F A B pts N L ρ_star v_star s_star =
      (IsCoreSVMPrimalFeasible Γ F A B pts N ρ_star v_star s_star ∧
        ∀ (ρ : H) (v : ℝ) (s : ℕ → ℝ),
          IsCoreSVMPrimalFeasible Γ F A B pts N ρ v s →
            coreSVMPrimalObj A B pts L N ρ_star s_star ≤ coreSVMPrimalObj A B pts L N ρ s) := rfl

@[simp, grind =] theorem isCoreSVMPrimalMinimizer_iff {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Γ : EuclideanSpace ℝ (Fin n) → H} {F A B : Set (EuclideanSpace ℝ (Fin n))}
    {pts : ℕ → EuclideanSpace ℝ (Fin n)} {N : ℕ} {L : ℝ}
    {ρ_star : H} {v_star : ℝ} {s_star : ℕ → ℝ} :
    IsCoreSVMPrimalMinimizer Γ F A B pts N L ρ_star v_star s_star ↔
      IsCoreSVMPrimalFeasible Γ F A B pts N ρ_star v_star s_star ∧
        ∀ (ρ : H) (v : ℝ) (s : ℕ → ℝ),
          IsCoreSVMPrimalFeasible Γ F A B pts N ρ v s →
            coreSVMPrimalObj A B pts L N ρ_star s_star ≤ coreSVMPrimalObj A B pts L N ρ s :=
  Iff.rfl

/-- Existence of a global minimizer for the core-sample soft-margin primal SVM problem in any real
Hilbert space `H` whenever `0 ≤ L`. -/
theorem exists_isCoreSVMPrimalMinimizer {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Γ : EuclideanSpace ℝ (Fin n) → H) (F A B : Set (EuclideanSpace ℝ (Fin n)))
    (pts : ℕ → EuclideanSpace ℝ (Fin n)) (N : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ (ρ_star : H) (v_star : ℝ) (s_star : ℕ → ℝ),
      IsCoreSVMPrimalMinimizer Γ F A B pts N L ρ_star v_star s_star := by
  classical
  let I : Finset ℕ := coreSampleFinset A B pts N
  have hobj_nn : ∀ (ρ : H) (s : ℕ → ℝ), (∀ k ∈ I, 0 ≤ s k) →
      0 ≤ coreSVMPrimalObj A B pts L N ρ s := fun ρ s hs ↦ by
    rw [coreSVMPrimalObj_def]; exact add_nonneg (by positivity)
      (mul_nonneg hL (Finset.sum_nonneg hs))
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨0, 0, fun _ ↦ 1, fun _ _ ↦ by rw [inner_zero_left, add_zero, mul_zero]; norm_num,
      fun ρ _ s hp ↦ ?_⟩
    rw [coreSVMPrimalObj_def, norm_zero, show (1 / 2 : ℝ) * 0 ^ 2 + 0 * _ = 0 by ring]
    exact hobj_nn ρ s fun k hk ↦ (hp k hk).2
  have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  by_cases hpos_empty : I.filter (fun k ↦ pts k ∈ F) = ∅
  · refine ⟨0, -1, fun _ ↦ 0, fun k hk ↦ ?_, fun ρ _ s hp ↦ ?_⟩
    · have hk_notF : pts k ∉ F := fun hkF ↦ by
        have hmem : k ∈ I.filter (fun k ↦ pts k ∈ F) := Finset.mem_filter.mpr ⟨hk, hkF⟩
        rw [hpos_empty] at hmem; exact Finset.notMem_empty k hmem
      rw [feasibilityOracle_of_notMem hk_notF, inner_zero_left]; norm_num
    · rw [coreSVMPrimalObj_def, norm_zero, Finset.sum_const_zero,
        show (1 / 2 : ℝ) * 0 ^ 2 + L * 0 = 0 by ring]
      exact hobj_nn ρ s fun k hk ↦ (hp k hk).2
  by_cases hneg_empty : I.filter (fun k ↦ pts k ∉ F) = ∅
  · refine ⟨0, 1, fun _ ↦ 0, fun k hk ↦ ?_, fun ρ _ s hp ↦ ?_⟩
    · have hk_F : pts k ∈ F := by_contra fun hk_notF ↦ by
        have hmem : k ∈ I.filter (fun k ↦ pts k ∉ F) := Finset.mem_filter.mpr ⟨hk, hk_notF⟩
        rw [hneg_empty] at hmem; exact Finset.notMem_empty k hmem
      rw [feasibilityOracle_of_mem hk_F, inner_zero_left]; norm_num
    · rw [coreSVMPrimalObj_def, norm_zero, Finset.sum_const_zero,
        show (1 / 2 : ℝ) * 0 ^ 2 + L * 0 = 0 by ring]
      exact hobj_nn ρ s fun k hk ↦ (hp k hk).2
  obtain ⟨k_pos, hk_pos⟩ := Finset.nonempty_iff_ne_empty.mpr hpos_empty
  obtain ⟨k_neg, hk_neg⟩ := Finset.nonempty_iff_ne_empty.mpr hneg_empty
  have hk_pos_I : k_pos ∈ I := (Finset.mem_filter.mp hk_pos).1
  have hk_pos_F : pts k_pos ∈ F := (Finset.mem_filter.mp hk_pos).2
  have hk_neg_I : k_neg ∈ I := (Finset.mem_filter.mp hk_neg).1
  have hk_neg_F : pts k_neg ∉ F := (Finset.mem_filter.mp hk_neg).2
  have hcard_ge1 : (1 : ℝ) ≤ (I.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨k_pos, hk_pos_I⟩
  let S : Submodule ℝ H := Submodule.span ℝ ((fun k ↦ Γ (pts k)) '' (I : Set ℕ))
  have hS_fd : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet I).image _)
  have hS_complete : CompleteSpace S := (S.isClosed_of_finiteDimensional).completeSpace_coe
  have hS_proj : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  have hS_proper : ProperSpace S := FiniteDimensional.proper ℝ S
  have hinner_proj : ∀ (ρ : H) (k : ℕ), k ∈ I →
      ⟪S.starProjection ρ, Γ (pts k)⟫_ℝ = ⟪ρ, Γ (pts k)⟫_ℝ := fun ρ k hk ↦ by
    have hmem : Γ (pts k) ∈ S := Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩
    have horth := Submodule.starProjection_inner_eq_zero ρ (Γ (pts k)) hmem
    rw [inner_sub_left] at horth; linarith
  let J : ↥S × ℝ → ℝ := fun p ↦
    (1 / 2 : ℝ) * ‖(p.1 : H)‖ ^ 2 +
      L * ∑ k ∈ I, max 0 (1 - feasibilityOracle F (pts k) * (⟪(p.1 : H), Γ (pts k)⟫_ℝ + p.2))
  have hJ_cont : Continuous J := by dsimp only [J]; fun_prop
  have hJ_zero : J (0, 0) = L * (I.card : ℝ) := by
    dsimp only [J]
    simp only [ZeroMemClass.coe_zero, norm_zero, sq, mul_zero, zero_add, inner_zero_left, sub_zero,
      max_eq_right zero_le_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  let R_ρ : ℝ := Real.sqrt (2 * L * (I.card : ℝ)) + 1
  let v_lo : ℝ := 1 - (I.card : ℝ) - R_ρ * ‖Γ (pts k_pos)‖ - 1
  let v_hi : ℝ := (I.card : ℝ) - 1 + R_ρ * ‖Γ (pts k_neg)‖ + 1
  have hR_nn : 0 ≤ R_ρ := by positivity
  have hv_lo_le : v_lo ≤ 0 := by
    dsimp only [v_lo]; nlinarith [mul_nonneg hR_nn (norm_nonneg (Γ (pts k_pos)))]
  have hv_hi_ge : 0 ≤ v_hi := by
    dsimp only [v_hi]; nlinarith [mul_nonneg hR_nn (norm_nonneg (Γ (pts k_neg)))]
  let Kset : Set (↥S × ℝ) := Metric.closedBall (0 : ↥S) R_ρ ×ˢ Set.Icc v_lo v_hi
  have hK_comp : IsCompact Kset := (isCompact_closedBall (0 : ↥S) R_ρ).prod isCompact_Icc
  have hK_ne : Kset.Nonempty := ⟨(0, 0), Metric.mem_closedBall_self hR_nn, hv_lo_le, hv_hi_ge⟩
  have hmem_K : ∀ p : ↥S × ℝ, J p ≤ L * (I.card : ℝ) → p ∈ Kset := fun p hpJ ↦ by
    have hsum_nn : 0 ≤ ∑ k ∈ I,
        max 0 (1 - feasibilityOracle F (pts k) * (⟪(p.1 : H), Γ (pts k)⟫_ℝ + p.2)) :=
      Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
    have hnorm_sq : ‖(p.1 : H)‖ ^ 2 ≤ 2 * L * (I.card : ℝ) := by
      dsimp only [J] at hpJ; nlinarith [mul_nonneg hL hsum_nn]
    have hnorm_le : ‖(p.1 : H)‖ ≤ R_ρ := by
      have hsqrt : ‖(p.1 : H)‖ ≤ Real.sqrt (2 * L * (I.card : ℝ)) := by
        rw [← Real.sqrt_sq (norm_nonneg (p.1 : H))]; exact Real.sqrt_le_sqrt hnorm_sq
      dsimp only [R_ρ]; linarith
    have hterm_le : ∀ k ∈ I,
        1 - feasibilityOracle F (pts k) * (⟪(p.1 : H), Γ (pts k)⟫_ℝ + p.2) ≤ (I.card : ℝ) := by
      intro k hk
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ max 0 (1 - feasibilityOracle F (pts j) * (⟪(p.1 : H), Γ (pts j)⟫_ℝ + p.2)))
        (fun _ _ ↦ le_max_left _ _) hk
      have hLsingle := mul_le_mul_of_nonneg_left hsingle hL
      have hmul_le : L * max 0 (1 - feasibilityOracle F (pts k) * (⟪(p.1 : H), Γ (pts k)⟫_ℝ + p.2))
          ≤ L * (I.card : ℝ) := by dsimp only [J] at hpJ; nlinarith [sq_nonneg ‖(p.1 : H)‖]
      exact (le_max_right _ _).trans (le_of_mul_le_mul_left hmul_le hL_pos)
    refine ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm_le, ?_, ?_⟩
    · have hpos_b := hterm_le k_pos hk_pos_I
      rw [feasibilityOracle_of_mem hk_pos_F, one_mul] at hpos_b
      have hcs : ⟪(p.1 : H), Γ (pts k_pos)⟫_ℝ ≤ R_ρ * ‖Γ (pts k_pos)‖ :=
        (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <|
          mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
      dsimp only [v_lo]; linarith
    · have hneg_b := hterm_le k_neg hk_neg_I
      rw [feasibilityOracle_of_notMem hk_neg_F] at hneg_b
      have hcs : -⟪(p.1 : H), Γ (pts k_neg)⟫_ℝ ≤ R_ρ * ‖Γ (pts k_neg)‖ :=
        (neg_le_abs _).trans <| (abs_real_inner_le_norm _ _).trans <|
          mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
      dsimp only [v_hi]; linarith
  obtain ⟨⟨ρ_sub, v_star⟩, _, hmin_K⟩ := hK_comp.exists_isMinOn hK_ne hJ_cont.continuousOn
  let ρ_star : H := (ρ_sub : H)
  let s_star : ℕ → ℝ := fun k ↦
    max 0 (1 - feasibilityOracle F (pts k) * (⟪ρ_star, Γ (pts k)⟫_ℝ + v_star))
  refine ⟨ρ_star, v_star, s_star, fun k _ ↦ ?_, fun ρ v s hp ↦ ?_⟩
  · have hle : 1 - feasibilityOracle F (pts k) * (⟪ρ_star, Γ (pts k)⟫_ℝ + v_star) ≤ s_star k :=
      le_max_right _ _
    exact ⟨by linarith, le_max_left _ _⟩
  let p' : ↥S × ℝ := (⟨S.starProjection ρ, S.starProjection_apply_mem ρ⟩, v)
  have hJ_le : J p' ≤ coreSVMPrimalObj A B pts L N ρ s := by
    rw [coreSVMPrimalObj_def]; dsimp only [J, p']
    have hnorm : ‖S.starProjection ρ‖ ^ 2 ≤ ‖ρ‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (S.norm_starProjection_apply_le ρ) 2
    have hsum : ∑ k ∈ I,
        max 0 (1 - feasibilityOracle F (pts k) * (⟪S.starProjection ρ, Γ (pts k)⟫_ℝ + v)) ≤
        ∑ k ∈ I, s k := Finset.sum_le_sum fun k hk ↦ by
      rw [hinner_proj ρ k hk]; obtain ⟨hm, hs0⟩ := hp k hk; exact max_le hs0 (by linarith)
    linarith [mul_le_mul_of_nonneg_left hsum hL]
  have hmin_le : J (ρ_sub, v_star) ≤ J p' := by
    by_cases hle : J p' ≤ L * (I.card : ℝ)
    · exact hmin_K (hmem_K p' hle)
    · have h0 : J (ρ_sub, v_star) ≤ J (0, 0) :=
        hmin_K ⟨Metric.mem_closedBall_self hR_nn, hv_lo_le, hv_hi_ge⟩
      rw [hJ_zero] at h0; linarith
  exact hmin_le.trans hJ_le

/-- **Repaired Theorem 1B (Chakrabarty–Steinwart Core-Sample Pointwise Sign Separation)**:
on `X = stateHypercube a b` (`∀ i, a i < b i`), for disjoint compact core sets `A, B ⊆ X` with
`A ⊆ F` and `Disjoint B F`, compact inner/outer test sets `Kpos ⊆ interior A` and
`Kneg ⊆ interior B`, any positive-semidefinite universal kernel `K` on `↥X` with `L_Γ`-Lipschitz
Kolmogorov feature map on `X`, any low-discrepancy sequence `pts` on `X`, and any penalty `L > 0`,
there exists `N₀` such that for all `N ≥ N₀` and EVERY core-sample SVM primal minimizer
`(ρ, v, s)`, the classifier `x ↦ ⟪ρ, Γ(x)⟫_ℝ + v` is strictly positive on `Kpos`, strictly
negative on `Kneg`, and has its zero set in `X \ (Kpos ∪ Kneg)`. -/
theorem svm_core_minimizer_pointwise_sign_separation {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i)
    {F A B Kpos Kneg : Set (EuclideanSpace ℝ (Fin n))}
    (hA_comp : IsCompact A) (hA_subX : A ⊆ stateHypercube a b)
    (hB_comp : IsCompact B) (hB_subX : B ⊆ stateHypercube a b)
    (hAB_disj : Disjoint A B) (hA_subF : A ⊆ F) (hBF_disj : Disjoint B F)
    (hKpos_comp : IsCompact Kpos) (hKpos_sub : Kpos ⊆ interior A)
    (hKneg_comp : IsCompact Kneg) (hKneg_sub : Kneg ⊆ interior B)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK : Matrix.PosSemidef K)
    (hKu : TauCeti.IsUniversalKernel (fun u v : ↥(stateHypercube a b) ↦ K u.1 v.1))
    {L_Γ : ℝ} (hL_Γ : 0 ≤ L_Γ)
    (hΓ_lip : ∀ x ∈ stateHypercube a b, ∀ y ∈ stateHypercube a b,
      ‖Matrix.PosSemidef.kolmogorovFeature hK x -
        Matrix.PosSemidef.kolmogorovFeature hK y‖ ≤ L_Γ * ‖x - y‖)
    {pts : ℕ → EuclideanSpace ℝ (Fin n)}
    (hpts : IsLowDiscrepancySeq (stateHypercube a b) pts)
    {L : ℝ} (hL : 0 < L) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (ρ : Matrix.PosSemidef.KolmogorovSpace hK) (v : ℝ) (s : ℕ → ℝ),
      IsCoreSVMPrimalMinimizer (Matrix.PosSemidef.kolmogorovFeature hK) F A B pts N L ρ v s →
        (∀ x ∈ Kpos, 0 < ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK x⟫_ℝ + v) ∧
        (∀ x ∈ Kneg, ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK x⟫_ℝ + v < 0) ∧
        {z ∈ stateHypercube a b |
          ⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK z⟫_ℝ + v = 0} ⊆
          stateHypercube a b \ (Kpos ∪ Kneg) := by
  classical
  set X : Set (EuclideanSpace ℝ (Fin n)) := stateHypercube a b
  let Γ := Matrix.PosSemidef.kolmogorovFeature hK
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp (isCompact_stateHypercube a b)
  let KX : ↥X → ↥X → ℝ := fun u v ↦ K u.1 v.1
  have hKX : Matrix.PosSemidef KX := hK.submatrix Subtype.val
  let A_sub : Set ↥X := (Subtype.val : ↥X → EuclideanSpace ℝ (Fin n)) ⁻¹' A
  let B_sub : Set ↥X := (Subtype.val : ↥X → EuclideanSpace ℝ (Fin n)) ⁻¹' B
  have hA_sub_comp : IsCompact A_sub := (hA_comp.isClosed.preimage continuous_subtype_val).isCompact
  have hB_sub_comp : IsCompact B_sub := (hB_comp.isClosed.preimage continuous_subtype_val).isCompact
  have hAB_sub_disj : Disjoint A_sub B_sub :=
    Set.disjoint_left.mpr fun u huA huB ↦ Set.disjoint_left.mp hAB_disj huA huB
  obtain ⟨ρX, hA_sep, hB_sep, -⟩ :=
    exists_kolmogorov_margin_separator hKX hKu hA_sub_comp hB_sub_comp hAB_sub_disj
  let ι : Matrix.PosSemidef.KolmogorovSpace hKX →ₗᵢ[ℝ] Matrix.PosSemidef.KolmogorovSpace hK :=
    Matrix.PosSemidef.kolmogorovIsometry hKX (fun u : ↥X ↦ Γ u.1)
      (fun u v ↦ Matrix.PosSemidef.inner_kolmogorovFeature hK u.1 v.1)
  let ρ_star : Matrix.PosSemidef.KolmogorovSpace hK := ι ρX
  have hinner_eq (u : ↥X) : ⟪ρ_star, Γ u.1⟫_ℝ =
    ⟪ρX, Matrix.PosSemidef.kolmogorovFeature hKX u⟫_ℝ := by
    have hmap := Matrix.PosSemidef.kolmogorovIsometry_apply hKX (fun u : ↥X ↦ Γ u.1)
      (fun u v ↦ Matrix.PosSemidef.inner_kolmogorovFeature hK u.1 v.1) u
    rw [← hmap]; exact ι.inner_map_map ρX _
  have hρ_star_A : ∀ x ∈ A, 1 ≤ ⟪ρ_star, Γ x⟫_ℝ := fun x hxA ↦ by
    rw [hinner_eq ⟨x, hA_subX hxA⟩]; exact hA_sep ⟨x, hA_subX hxA⟩ hxA
  have hρ_star_B : ∀ x ∈ B, ⟪ρ_star, Γ x⟫_ℝ ≤ -1 := fun x hxB ↦ by
    rw [hinner_eq ⟨x, hB_subX hxB⟩]; exact hB_sep ⟨x, hB_subX hxB⟩ hxB
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    exists_ball_radius_of_isCompact_subset_isOpen hKpos_comp isOpen_interior hKpos_sub
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    exists_ball_radius_of_isCompact_subset_isOpen hKneg_comp isOpen_interior hKneg_sub
  set diam : ℝ := dist (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  let L_eff : ℝ := L_Γ * ‖ρ_star‖ + 1
  have hLeff_pos : 0 < L_eff := by positivity
  let r : ℝ := min (min r₁ r₂) (1 / (2 * L_eff))
  have hr_pos : 0 < r := lt_min (lt_min hr₁ hr₂) (by positivity)
  let M : ℕ := max 1 (⌊diam / r⌋₊ + 1)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hdiam_lt_r : diam / (M : ℝ) < r := by
    have hlt : diam / r < (M : ℝ) :=
      (Nat.lt_floor_add_one (diam / r)).trans_le (by exact_mod_cast le_max_right 1 _)
    exact (div_lt_iff₀ hMpos).mpr (by linarith [(div_lt_iff₀ hr_pos).mp hlt])
  have hlip_half : L_Γ * ‖ρ_star‖ * (diam / (M : ℝ)) < 1 / 2 := by
    have h1 : diam / (M : ℝ) < 1 / (2 * L_eff) := hdiam_lt_r.trans_le (min_le_right _ _)
    have h2 : L_eff * (diam / (M : ℝ)) < 1 / 2 := by
      have hm := mul_lt_mul_of_pos_left h1 hLeff_pos
      have heq : L_eff * (1 / (2 * L_eff)) = 1 / 2 := by field_simp [hLeff_pos.ne']
      linarith
    have h3 : L_Γ * ‖ρ_star‖ * (diam / (M : ℝ)) ≤ L_eff * (diam / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right (by dsimp only [L_eff]; linarith) (div_nonneg dist_nonneg hMpos.le)
    linarith
  let m : ℕ := ⌊‖ρ_star‖ ^ 2 / L⌋₊ + 1
  have hm_gt : ‖ρ_star‖ ^ 2 / L < (m : ℝ) := by
    dsimp only [m]; push_cast; exact Nat.lt_floor_add_one _
  obtain ⟨N₀, hN₀⟩ := eventually_forall_sampleCount_ge (ι := Fin n → Fin M) hpts
    (volume_closedBox_ne_top hab) (gridSubboxLower_lt_gridSubboxUpper hab)
    (gridHalfOpenSubbox_subset_closedBox fun i ↦ (hab i).le) m
  refine ⟨max N₀ 1, fun N hN ρ v s hmin ↦ ?_⟩
  have hfeas_star : IsCoreSVMPrimalFeasible Γ F A B pts N ρ_star 0 (fun _ ↦ 0) := by
    intro k hk
    rcases (mem_coreSampleFinset.mp hk).2 with hkA | hkB
    · rw [feasibilityOracle_of_mem (hA_subF hkA), one_mul, add_zero, sub_zero]
      exact ⟨hρ_star_A (pts k) hkA, le_rfl⟩
    · have hk_notF : pts k ∉ F := Set.disjoint_left.mp hBF_disj hkB
      rw [feasibilityOracle_of_notMem hk_notF, add_zero, sub_zero]
      exact ⟨by linarith [hρ_star_B (pts k) hkB], le_rfl⟩
  have hobj_le := hmin.2 ρ_star 0 (fun _ ↦ 0) hfeas_star
  rw [coreSVMPrimalObj_def, coreSVMPrimalObj_def, Finset.sum_const_zero, mul_zero,
    add_zero] at hobj_le
  have hsum_nn : 0 ≤ ∑ k ∈ coreSampleFinset A B pts N, s k :=
    Finset.sum_nonneg fun k hk ↦ (hmin.1 k hk).2
  have hnorm_le : ‖ρ‖ ≤ ‖ρ_star‖ := by
    have hsq : ‖ρ‖ ^ 2 ≤ ‖ρ_star‖ ^ 2 := by nlinarith [mul_nonneg hL.le hsum_nn]
    nlinarith [norm_nonneg ρ, norm_nonneg ρ_star]
  have hsum_le : ∑ k ∈ coreSampleFinset A B pts N, s k ≤ ‖ρ_star‖ ^ 2 / (2 * L) := by
    have hLsum : L * ∑ k ∈ coreSampleFinset A B pts N, s k ≤ (1 / 2 : ℝ) * ‖ρ_star‖ ^ 2 := by
      nlinarith [sq_nonneg ‖ρ‖]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hex_good : ∀ S : Finset ℕ, S ⊆ coreSampleFinset A B pts N → m ≤ S.card →
      ∃ k ∈ S, s k < 1 / 2 := by
    intro S hS_sub hS_card
    by_contra hno; push Not at hno
    have hlow : (m : ℝ) / 2 ≤ ∑ k ∈ S, s k := by
      calc (m : ℝ) / 2
        _ ≤ (S.card : ℝ) * (1 / 2 : ℝ) := by
            have hmc : (m : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_card
            linarith
        _ = ∑ _k ∈ S, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ S, s k := Finset.sum_le_sum hno
    have hup : ∑ k ∈ S, s k ≤ ∑ k ∈ coreSampleFinset A B pts N, s k :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k hk _ ↦ (hmin.1 k hk).2
    have hdiv : ‖ρ_star‖ ^ 2 / (2 * L) = (‖ρ_star‖ ^ 2 / L) / 2 := by ring
    linarith
  have hdiff_bound : ∀ x ∈ X, ∀ y ∈ X, dist y x ≤ diam / (M : ℝ) →
      |⟪ρ, Γ y⟫_ℝ - ⟪ρ, Γ x⟫_ℝ| < 1 / 2 := fun x hxX y hyX hdist ↦ by
    rw [← inner_sub_right]
    calc |⟪ρ, Γ y - Γ x⟫_ℝ|
      _ ≤ ‖ρ‖ * ‖Γ y - Γ x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ρ_star‖ * (L_Γ * ‖y - x‖) :=
          mul_le_mul hnorm_le (hΓ_lip y hyX x hxX) (norm_nonneg _) (norm_nonneg _)
      _ = L_Γ * ‖ρ_star‖ * dist y x := by rw [dist_eq_norm]; ring
      _ ≤ L_Γ * ‖ρ_star‖ * (diam / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ < 1 / 2 := hlip_half
  have hpos : ∀ x ∈ Kpos, 0 < ⟪ρ, Γ x⟫_ℝ + v := by
    intro x hxK
    have hxX : x ∈ X := hA_subX (interior_subset (hKpos_sub hxK))
    rcases Set.mem_iUnion.mp
        (closedBox_subset_iUnion_closure_gridHalfOpenSubbox hab hM1 hxX) with ⟨idx, hx_cl⟩
    let S := (Finset.Icc 1 N).filter fun k ↦ pts k ∈ gridHalfOpenSubbox a b M idx
    have hS_card : m ≤ S.card := by
      rw [← sampleCount_eq_card_filter]; exact hN₀ N ((le_max_left N₀ 1).trans hN) idx
    have hS_A : ∀ k ∈ S, pts k ∈ A := fun k hk ↦ by
      have hk_dist : dist x (pts k) ≤ diam / (M : ℝ) :=
        dist_le_of_mem_closure_gridHalfOpenSubbox hx_cl (subset_closure (Finset.mem_filter.mp hk).2)
      exact interior_subset (hball₁ x hxK (mem_ball'.mpr
        (hk_dist.trans_lt (hdiam_lt_r.trans_le ((min_le_left _ _).trans (min_le_left _ _))))))
    have hS_sub : S ⊆ coreSampleFinset A B pts N := fun k hk ↦
      mem_coreSampleFinset.mpr ⟨Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1, Or.inl (hS_A k hk)⟩
    obtain ⟨k, hkS, hsk⟩ := hex_good S hS_sub hS_card
    have hk_dist : dist (pts k) x ≤ diam / (M : ℝ) := by
      rw [dist_comm]
      exact dist_le_of_mem_closure_gridHalfOpenSubbox hx_cl
        (subset_closure (Finset.mem_filter.mp hkS).2)
    have hmarg := (hmin.1 k (hS_sub hkS)).1
    rw [feasibilityOracle_of_mem (hA_subF (hS_A k hkS)), one_mul] at hmarg
    have hdiff := hdiff_bound x hxX (pts k) (hA_subX (hS_A k hkS)) hk_dist
    linarith [(abs_lt.mp hdiff).2]
  have hneg : ∀ x ∈ Kneg, ⟪ρ, Γ x⟫_ℝ + v < 0 := by
    intro x hxK
    have hxX : x ∈ X := hB_subX (interior_subset (hKneg_sub hxK))
    rcases Set.mem_iUnion.mp
        (closedBox_subset_iUnion_closure_gridHalfOpenSubbox hab hM1 hxX) with ⟨idx, hx_cl⟩
    let S := (Finset.Icc 1 N).filter fun k ↦ pts k ∈ gridHalfOpenSubbox a b M idx
    have hS_card : m ≤ S.card := by
      rw [← sampleCount_eq_card_filter]; exact hN₀ N ((le_max_left N₀ 1).trans hN) idx
    have hS_B : ∀ k ∈ S, pts k ∈ B := fun k hk ↦ by
      have hk_dist : dist x (pts k) ≤ diam / (M : ℝ) :=
        dist_le_of_mem_closure_gridHalfOpenSubbox hx_cl (subset_closure (Finset.mem_filter.mp hk).2)
      exact interior_subset (hball₂ x hxK (mem_ball'.mpr
        (hk_dist.trans_lt (hdiam_lt_r.trans_le ((min_le_left _ _).trans (min_le_right _ _))))))
    have hS_sub : S ⊆ coreSampleFinset A B pts N := fun k hk ↦
      mem_coreSampleFinset.mpr ⟨Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1, Or.inr (hS_B k hk)⟩
    obtain ⟨k, hkS, hsk⟩ := hex_good S hS_sub hS_card
    have hk_dist : dist (pts k) x ≤ diam / (M : ℝ) := by
      rw [dist_comm]
      exact dist_le_of_mem_closure_gridHalfOpenSubbox hx_cl
        (subset_closure (Finset.mem_filter.mp hkS).2)
    have hmarg := (hmin.1 k (hS_sub hkS)).1
    rw [feasibilityOracle_of_notMem (Set.disjoint_left.mp hBF_disj (hS_B k hkS))] at hmarg
    have hdiff := hdiff_bound x hxX (pts k) (hB_subX (hS_B k hkS)) hk_dist
    linarith [(abs_lt.mp hdiff).1]
  refine ⟨hpos, hneg, fun z hz ↦ ⟨hz.1, ?_⟩⟩
  rintro (hzpos | hzneg)
  · linarith [hpos z hzpos, hz.2]
  · linarith [hneg z hzneg, hz.2]

/-- Lipschitz constant `‖ρ‖ / σ` for an RKHS linear functional
`x ↦ ⟪ρ, kolmogorovFeature (posSemidef_gaussianRBFKernel σ) x⟫_ℝ` when `0 < σ`. -/
theorem lipschitzOn_kolmogorov_inner_gaussianRBF {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ρ : Matrix.PosSemidef.KolmogorovSpace (posSemidef_gaussianRBFKernel (n := n) σ))
    (x y : EuclideanSpace ℝ (Fin n)) :
    |⟪ρ, Matrix.PosSemidef.kolmogorovFeature (posSemidef_gaussianRBFKernel (n := n) σ) x⟫_ℝ -
      ⟪ρ, Matrix.PosSemidef.kolmogorovFeature (posSemidef_gaussianRBFKernel (n := n) σ) y⟫_ℝ| ≤
      (‖ρ‖ / σ) * dist x y := by
  let hK := posSemidef_gaussianRBFKernel (n := n) σ
  rw [← inner_sub_right]
  calc |⟪ρ, Matrix.PosSemidef.kolmogorovFeature hK x - Matrix.PosSemidef.kolmogorovFeature hK y⟫_ℝ|
    _ ≤ ‖ρ‖ *
          ‖Matrix.PosSemidef.kolmogorovFeature hK x - Matrix.PosSemidef.kolmogorovFeature hK y‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖ρ‖ * ((1 / σ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (lipschitz_kolmogorovFeature_gaussianRBFKernel hσ x y)
          (norm_nonneg ρ)
    _ = (‖ρ‖ / σ) * dist x y := by rw [dist_eq_norm]; ring

/-- **Non-vacuity witness for `svm_primal_minimizer_empirical_consistent` and
`svm_core_minimizer_pointwise_sign_separation`**: on `X = [-1, 1]` with `F = [-1/2, 1/2]`,
`A = [-1/3, 1/3]`, `B = [-1, -2/3]`, `Kpos = [-1/4, 1/4]`, `Kneg = [-7/8, -3/4]`,
`φ x = 1/4 - (x 0) ^ 2`, `pts = affineHaltonSeq (-1) 1`, `K = gaussianRBFKernel 1`, and `L = 1`,
every hypothesis of both convergence theorems holds simultaneously together with global minimizer
existence for every `N`. -/
theorem exists_svm_convergence_nonvacuity_witness :
    let a : Fin 1 → ℝ := fun _ ↦ -1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube a b
    let F : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -(1 / 2)) (fun _ ↦ 1 / 2)
    let A : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -(1 / 3)) (fun _ ↦ 1 / 3)
    let B : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ -(2 / 3))
    let Kpos : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -(1 / 4)) (fun _ ↦ 1 / 4)
    let Kneg : Set (EuclideanSpace ℝ (Fin 1)) :=
      stateHypercube (fun _ ↦ -(7 / 8)) (fun _ ↦ -(3 / 4))
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 / 4 - (x 0) ^ 2
    let pts : ℕ → EuclideanSpace ℝ (Fin 1) := affineHaltonSeq a b
    let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := gaussianRBFKernel 1
    (∀ i, a i < b i) ∧
      F ⊆ X ∧ F ⊆ closure (interior F) ∧
      Matrix.PosSemidef K ∧
      TauCeti.IsUniversalKernel (fun u v : ↥X ↦ K u.1 v.1) ∧
      ContinuousOn φ X ∧
      interior F = {x ∈ X | 0 < φ x} ∧
      IsLowDiscrepancySeq X pts ∧
      HasBoxJordanContentZero X {x ∈ X | φ x = 0} ∧
      IsCompact A ∧ A ⊆ X ∧ IsCompact B ∧ B ⊆ X ∧ Disjoint A B ∧
      A ⊆ F ∧ Disjoint B F ∧
      IsCompact Kpos ∧ Kpos ⊆ interior A ∧ Kpos.Nonempty ∧
      IsCompact Kneg ∧ Kneg ⊆ interior B ∧ Kneg.Nonempty ∧
      (∀ x ∈ X, ∀ y ∈ X,
        ‖Matrix.PosSemidef.kolmogorovFeature (posSemidef_gaussianRBFKernel (n := 1) 1) x -
          Matrix.PosSemidef.kolmogorovFeature (posSemidef_gaussianRBFKernel (n := 1) 1) y‖ ≤
          1 * ‖x - y‖) ∧
      (∀ N : ℕ, ∃ (ρ : Matrix.PosSemidef.KolmogorovSpace (posSemidef_gaussianRBFKernel (n := 1) 1))
        (v : ℝ) (s : ℕ → ℝ),
        IsSVMPrimalMinimizer
          (Matrix.PosSemidef.kolmogorovFeature (posSemidef_gaussianRBFKernel (n := 1) 1))
          F pts N 1 ρ v s) ∧
      (∀ N : ℕ, ∃ (ρ : Matrix.PosSemidef.KolmogorovSpace (posSemidef_gaussianRBFKernel (n := 1) 1))
        (v : ℝ) (s : ℕ → ℝ),
        IsCoreSVMPrimalMinimizer
          (Matrix.PosSemidef.kolmogorovFeature (posSemidef_gaussianRBFKernel (n := 1) 1))
          F A B pts N 1 ρ v s) := by
  dsimp only
  let a : Fin 1 → ℝ := fun _ ↦ -1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let X : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube a b
  let F : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -(1 / 2)) (fun _ ↦ 1 / 2)
  let A : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -(1 / 3)) (fun _ ↦ 1 / 3)
  let B : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -1) (fun _ ↦ -(2 / 3))
  let Kpos : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -(1 / 4)) (fun _ ↦ 1 / 4)
  let Kneg : Set (EuclideanSpace ℝ (Fin 1)) := stateHypercube (fun _ ↦ -(7 / 8)) (fun _ ↦ -(3 / 4))
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 / 4 - (x 0) ^ 2
  let pts : ℕ → EuclideanSpace ℝ (Fin 1) := affineHaltonSeq a b
  let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := gaussianRBFKernel 1
  have hab : ∀ i : Fin 1, a i < b i := fun _ ↦ by norm_num [a, b]
  have hrep : IsSmoothLevelSetRep X F φ := by
    have h := isSmoothLevelSetRep_closedBall_finOne_quadratic (R := 1 / 2) (M := 1)
      (by norm_num) (by norm_num)
    have hsq : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
    simpa only [X, F, φ, a, b, ← stateHypercube_symm_eq_closedBall_fin_one, hsq] using h
  have hF_sub : F ⊆ X := fun x hx i ↦ by
    have h := hx i; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hF_reg : F ⊆ closure (interior F) := by
    intro x hxF
    rw [Metric.mem_closure_iff]; intro r hr
    let t : ℝ := min (1 / 2) (r / (2 * (‖x‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
    have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let y : EuclideanSpace ℝ (Fin 1) := (1 - t) • x
    have hy_int : y ∈ interior F := by
      rw [hrep.2]; refine ⟨fun i ↦ ?_, ?_⟩
      · have hx := hxF i; simp only [y, PiLp.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
      · have hx0 := hxF 0; dsimp only [φ, y]; simp only [PiLp.smul_apply, smul_eq_mul]
        have hx0_sq : (x 0) ^ 2 ≤ 1 / 4 := by nlinarith [hx0.1, hx0.2]
        have h1t : (1 - t) ^ 2 < 1 := by nlinarith
        have hmul_sq : ((1 - t) * x 0) ^ 2 = (1 - t) ^ 2 * (x 0) ^ 2 := by ring
        rw [hmul_sq]
        nlinarith [sq_nonneg (x 0)]
    refine ⟨y, hy_int, ?_⟩
    have hsub : x - y = t • x := by dsimp only [y]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ r / (2 * (‖x‖ + 1)) := min_le_right _ _
    have hm : t * (2 * (‖x‖ + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp ht_le
    nlinarith [norm_nonneg x]
  have hzero : HasBoxJordanContentZero X {x ∈ X | φ x = 0} := by
    intro ε hε
    let δ : ℝ := min (1 / 4) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ ε / 4 := min_le_right _ _
    let u : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then -(1 / 2) else 1 / 2
    let v : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then -(1 / 2) + δ else 1 / 2 + δ
    refine ⟨2, u, v, fun j _ ↦ ?_, fun j x hx i ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · fin_cases j <;> simp [u, v, hδ_pos.le]
    · have hxi := mem_eucHalfOpenBox.mp hx i
      fin_cases j
      · change -(1 / 2 : ℝ) ≤ x i ∧ x i < -(1 / 2 : ℝ) + δ at hxi
        exact ⟨by dsimp only [a]; linarith [hxi.1], by dsimp only [b]; linarith [hxi.2]⟩
      · change (1 / 2 : ℝ) ≤ x i ∧ x i < (1 / 2 : ℝ) + δ at hxi
        exact ⟨by dsimp only [a]; linarith [hxi.1], by dsimp only [b]; linarith [hxi.2]⟩
    · have h0 : (x 0) ^ 2 = 1 / 4 := by
        have hφ0 : 1 / 4 - (x 0) ^ 2 = 0 := hx.2
        linarith
      have hcases : x 0 = -(1 / 2) ∨ x 0 = 1 / 2 := by
        have hfac : (x 0 - 1 / 2) * (x 0 + 1 / 2) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      rcases hcases with hneg | hpos
      · refine Set.mem_iUnion.mpr ⟨0, mem_eucHalfOpenBox.mpr fun i ↦ ?_⟩
        fin_cases i
        change -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 < -(1 / 2 : ℝ) + δ
        rw [hneg]; exact ⟨le_rfl, by linarith⟩
      · refine Set.mem_iUnion.mpr ⟨1, mem_eucHalfOpenBox.mpr fun i ↦ ?_⟩
        fin_cases i
        change (1 / 2 : ℝ) ≤ x 0 ∧ x 0 < (1 / 2 : ℝ) + δ
        rw [hpos]; exact ⟨le_rfl, by linarith⟩
    · rw [Fin.sum_univ_two, volume_real_eucHalfOpenBox (fun _ ↦ by simp [u, v, hδ_pos.le]),
        volume_real_eucHalfOpenBox (fun _ ↦ by simp [u, v, hδ_pos.le])]
      simp only [Fin.prod_univ_one]
      change (-(1 / 2 : ℝ) + δ - -(1 / 2 : ℝ)) + ((1 / 2 : ℝ) + δ - (1 / 2 : ℝ)) < ε
      linarith
  have hKpos_int : Kpos ⊆ interior A := by
    let U : Set (EuclideanSpace ℝ (Fin 1)) :=
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ⁻¹' Set.Ioo (-(1 / 3)) (1 / 3)
    have hU_open : IsOpen U := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
    have hUA : U ⊆ A := fun y hy i ↦ by fin_cases i; exact Ioo_subset_Icc_self hy
    exact fun x hx ↦ interior_maximal hUA hU_open ⟨by linarith [(hx 0).1], by linarith [(hx 0).2]⟩
  have hKneg_int : Kneg ⊆ interior B := by
    let U : Set (EuclideanSpace ℝ (Fin 1)) :=
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ⁻¹' Set.Ioo (-1) (-(2 / 3))
    have hU_open : IsOpen U := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
    have hUB : U ⊆ B := fun y hy i ↦ by fin_cases i; exact Ioo_subset_Icc_self hy
    exact fun x hx ↦ interior_maximal hUB hU_open ⟨by linarith [(hx 0).1], by linarith [(hx 0).2]⟩
  refine ⟨hab, hF_sub, hF_reg, posSemidef_gaussianRBFKernel 1,
    isUniversalKernel_gaussianRBFKernel_subtype one_pos (isCompact_stateHypercube a b)
      (interior_stateHypercube_nonempty fun _ ↦ ⟨by norm_num [a], by norm_num [b]⟩),
    hrep.1.continuous.continuousOn, hrep.2, isLowDiscrepancySeq_affineHaltonSeq hab, hzero,
    isCompact_stateHypercube _ _, fun x hx i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩,
    isCompact_stateHypercube _ _, fun x hx i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩,
    Set.disjoint_left.mpr fun x hxA hxB ↦ by linarith [(hxA 0).1, (hxB 0).2],
    fun x hx i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩,
    Set.disjoint_left.mpr fun x hxB hxF ↦ by linarith [(hxB 0).2, (hxF 0).1],
    isCompact_stateHypercube _ _, hKpos_int, ⟨0, fun i ↦ ⟨by norm_num, by norm_num⟩⟩,
    isCompact_stateHypercube _ _, hKneg_int,
    ⟨EuclideanSpace.single 0 (-(13 / 16)), fun i ↦ by
      fin_cases i; simp only [PiLp.single_apply, Set.mem_Icc]; constructor <;> norm_num⟩,
    fun x _ y _ ↦ by
      simpa only [div_one] using lipschitz_kolmogorovFeature_gaussianRBFKernel (n := 1) one_pos x y,
    fun N ↦ exists_isSVMPrimalMinimizer _ F pts N zero_le_one,
    fun N ↦ exists_isCoreSVMPrimalMinimizer _ F A B pts N zero_le_one⟩

end SVMCoreConvergence

end Papers.arxiv_2012_03428
