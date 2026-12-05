module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Ferdinando Fioretto,
   Pascal Van Hentenryck, Jalal Kazempour, Pierre Pinson, "Differentially Private Convex
   Optimization with Feasibility Guarantees", arXiv:2006.12338 (v1),
   https://arxiv.org/abs/2006.12338. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_12338.Defs

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Privacy Mechanisms, Query Implementability, and Post-Processing

Formalization of Sections 2 and 3 (Theorems 1–3, Definitions 1–2, Appendices A–B) of Vladimir
Dvorkin, Ferdinando Fioretto, Pascal Van Hentenryck, Jalal Kazempour, and Pierre Pinson,
*Differentially Private Convex Optimization with Feasibility Guarantees* (`arXiv:2006.12338v1`),
under standard Lean axioms. Gaussian mechanisms (Theorem 4), iterative composition (Theorem 5),
and unreleased-coordinate sharpness counterexamples live in
`Papers.arxiv_2006_12338.PrivacyComposition`.

## Main declarations

- **Section 2 & Theorem 1**: `l2VecNorm_le_l1VecNorm`,
  `hasL1Sensitivity_of_colSum_ge_one_monotone`, `hasL1Sensitivity_of_binary_eqMat_monotone`,
  `not_hasL1Sensitivity_binary_eqMat_nonmonotone`,
  `laplacePiMeasure_eq_map_piqLaplaceNoise`, `isPureAlphaDPOn_laplacePiMeasure`,
  `isPureAlphaDPOn_add_piqLaplaceNoise`.
- **Section 3 recourse, queries, balance & implementability**:
  `integral_affineRecourse_of_integral_eq_zero`, `mem_identityRecourseSet_iff_of_isDiagSelector`,
  `mul_eq_self_of_mem_identityRecourseSet`, `piqReleaseMeasure_piqLaplaceNoise_eq_masked`,
  `mulVec_affineRecourse_of_mem_sumRecourseSet`, `l1VecNorm_mulVec_le_of_isDisjointSumMatrix`,
  `not_l1VecNorm_mulVec_le_overlapping_sumMatrix`,
  `ae_eqMat_affineRecourse_of_satisfiesBalanceEquations`,
  `satisfiesBalanceEquations_iff_ae_of_centered_pos_var`,
  `trace_le_sub_rank_of_isImplementableQuery`, `isImplementableQuery_onesRow_iff_trace_lt`,
  `not_isImplementableQuery_triangle_incidence`.
- **Theorems 2–3 & post-processing**: `isPureAlphaDPOn_piqReleaseMeasure`,
  `isPureAlphaDPOn_piqReleaseMeasure_of_solution_sensitivity`,
  `measureReal_isAffineFeasible_ge_of_isChanceConstrainedFeasible`,
  `isPureAlphaDPOn_psqReleaseMeasure`, `isPureAlphaDPOn_psqReleaseMeasure_of_isDisjointSumMatrix`,
  `isAlphaDPOn_postProcess`, `isAlphaDPOn_with_public_feasibility_bit`.

## Formalization notes

See `Papers/arxiv-2006.12338/README.md` (`## Formalization Notes`) for notes on:
- Section 2 (`arxiv.tex:352–354`): binary $G \in \{0, 1\}^{\ell \times n}$ and $d \in [0, 1]^\ell$
  do not imply $\Delta_\alpha \le \alpha$ without column nonzeroness and monotonicity
  (`not_hasL1Sensitivity_binary_eqMat_nonmonotone`);
- Section 3 (`arxiv.tex:449–451`): rank-$(n - 1)$ incidence matrices permit $\mathrm{Tr}(I) \le 1$,
  not $\mathrm{Tr}(I) < n$ (`not_isImplementableQuery_triangle_incidence`);
- Section 3 (`arxiv.tex:532`, Theorem 5 / Algorithms 3–4): checking $A \hat{z} \le b$ on
  unreleased coordinates breaks pure $\varepsilon$-DP
  (`not_isPureAlphaDPOn_joint_unreleased_feasibility_bit`,
  `not_isPureAlphaDPOn_iterative_unreleased_test`);
- Theorem 3, Algorithm 4, and Appendix D (`arxiv.tex:478, 1028, 1091, 1127`): parenthesization,
  scale division $T \Delta_\alpha / \varepsilon$, and geometric sum starting at $i = 0$.
-/

public section

namespace Papers.arxiv_2006_12338

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix ENNReal NNReal

/-! ### 1. Section 2 sensitivity bounds and Theorem 1 (Laplace mechanism) -/

section SensitivityAndLaplace

/-- Euclidean $\ell_2$ norm is bounded above by the $\ell_1$ norm on any finite index type. -/
theorem l2VecNorm_le_l1VecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l2VecNorm v ≤ l1VecNorm v := by
  rw [l2VecNorm_eq_sqrt_sum_sq, l1VecNorm_apply]
  have hsq : ∑ i : ι, v i ^ 2 ≤ (∑ i : ι, |v i|) ^ 2 := by
    simpa [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i : ι ↦ |v i|) (fun i _ ↦ abs_nonneg (v i))
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)))

private lemma l1VecNorm_sub_le_of_colSum_ge_one {ell n : ℕ} {G : Matrix (Fin ell) (Fin n) ℝ}
    (hG : ∀ j : Fin n, 1 ≤ ∑ i : Fin ell, G i j) {u v : Fin n → ℝ} (huv : ∀ j, v j ≤ u j) :
    l1VecNorm (u - v) ≤ l1VecNorm (G *ᵥ u - G *ᵥ v) := by
  rw [l1VecNorm_apply, l1VecNorm_apply]
  have hnn : ∀ j : Fin n, 0 ≤ u j - v j := fun j ↦ sub_nonneg.mpr (huv j)
  calc ∑ j : Fin n, |(u - v) j|
      = ∑ j : Fin n, 1 * (u j - v j) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [abs_of_nonneg (hnn j)]
    _ ≤ ∑ j : Fin n, (∑ i : Fin ell, G i j) * (u j - v j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hG j) (hnn j)
    _ = ∑ i : Fin ell, ∑ j : Fin n, G i j * (u j - v j) := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ i : Fin ell, (G *ᵥ u - G *ᵥ v) i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin ell, |(G *ᵥ u - G *ᵥ v) i| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _

/-- Monotone solution maps of $G z = d$ with column sums $\ge 1$ have $\ell_1$-sensitivity
at most $\alpha$. -/
theorem hasL1Sensitivity_of_colSum_ge_one_monotone {ell n : ℕ} {α : ℝ}
    {D : Set (Fin ell → ℝ)} {G : Matrix (Fin ell) (Fin n) ℝ}
    (hG : ∀ j : Fin n, 1 ≤ ∑ i : Fin ell, G i j) {M : (Fin ell → ℝ) → (Fin n → ℝ)}
    (hEq : ∀ d ∈ D, G *ᵥ M d = d)
    (hMono : ∀ d ∈ D, ∀ d' ∈ D, AlphaIndistinguishable α d d' →
      (∀ j : Fin n, M d' j ≤ M d j) ∨ (∀ j : Fin n, M d j ≤ M d' j)) :
    HasL1Sensitivity α D M α := by
  rw [hasL1Sensitivity_iff]
  intro d hd d' hd' hAdj
  rcases hMono d hd d' hd' hAdj with hle | hge
  · exact (l1VecNorm_sub_le_of_colSum_ge_one hG hle).trans
      (by rw [hEq d hd, hEq d' hd']; exact hAdj.l1VecNorm_sub_le)
  · rw [l1VecNorm_sub_comm]
    exact (l1VecNorm_sub_le_of_colSum_ge_one hG hge).trans
      (by rw [hEq d' hd', hEq d hd]; exact hAdj.symm.l1VecNorm_sub_le)

/-- Section 2 sensitivity bound (`arxiv.tex:352-354`, repaired): for nonnegative $G$ with an entry
$\ge 1$ in each column (`hG_col`, needed because zero columns allow arbitrary null-space drift)
and coordinatewise-monotone solution maps (`hMono`, needed because out-of-merit redispatch under
binding inequality constraints can exceed $\alpha$; see
`not_hasL1Sensitivity_binary_eqMat_nonmonotone`), $G \mathcal{M}(d) = d$ implies
$\ell_1$-sensitivity at most $\alpha$. -/
theorem hasL1Sensitivity_of_binary_eqMat_monotone {ell n : ℕ} {α : ℝ}
    {D : Set (Fin ell → ℝ)} {G : Matrix (Fin ell) (Fin n) ℝ}
    (hG_nn : ∀ i : Fin ell, ∀ j : Fin n, 0 ≤ G i j)
    (hG_col : ∀ j : Fin n, ∃ i : Fin ell, 1 ≤ G i j)
    {M : (Fin ell → ℝ) → (Fin n → ℝ)} (hEq : ∀ d ∈ D, G *ᵥ M d = d)
    (hMono : ∀ d ∈ D, ∀ d' ∈ D, AlphaIndistinguishable α d d' →
      (∀ j : Fin n, M d' j ≤ M d j) ∨ (∀ j : Fin n, M d j ≤ M d' j)) :
    HasL1Sensitivity α D M α :=
  hasL1Sensitivity_of_colSum_ge_one_monotone (fun j ↦ by
    obtain ⟨i₀, hi₀⟩ := hG_col j
    exact hi₀.trans (Finset.single_le_sum (fun i _ ↦ hG_nn i j) (Finset.mem_univ i₀))) hEq hMono

/-- Counterexample refuting the unconditioned binary-$G$ sensitivity claim (`arxiv.tex:352-354`):
for $G = [1\;\;1] \in \{0, 1\}^{1 \times 2}$ (with no zero columns), $D = [0, 1]^1$, and a
strictly convex compact nonempty `BaseProblem` on $[0, 1]^2$, the unique optimal solution map $M$
violates $\ell_1$-sensitivity $\alpha = 3 / 10$ ($\|M([1/2]) - M([4/5])\|_1 = 3/5 > 3/10$). -/
theorem not_hasL1Sensitivity_binary_eqMat_nonmonotone :
    ∃ (P : BaseProblem 3 1 2) (M : (Fin 1 → ℝ) → Fin 2 → ℝ),
      (∀ i j, P.eqMat i j = 0 ∨ P.eqMat i j = 1) ∧
      (∀ j, ∃ i, 1 ≤ P.eqMat i j) ∧
      StrictConvexOn ℝ Set.univ P.cost ∧
      (∀ d ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1),
        (∀ z, P.IsFeasible d z → z ∈ Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1)) ∧
        P.IsOptimal d (M d) ∧
        ∀ z, P.IsOptimal d z → z = M d) ∧
      ¬ HasL1Sensitivity (3 / 10) (Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1)) M (3 / 10) := by
  let cost : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 + 2 * z 1 + (z 0 ^ 2 + z 1 ^ 2) / 100
  have hstrict : StrictConvexOn ℝ Set.univ cost := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hpos : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      have hne : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
        by_contra h
        push Not at h
        exact hxy (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr (sub_ne_zero.mpr h0)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr (sub_ne_zero.mpr h1))
    have hid : cost (a • x + b • y) - (a • cost x + b • cost y) =
        -(a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) / 100 := by
      simp only [cost, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      ring
    have hneg : 0 < a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 100 := by positivity
    simp only [smul_eq_mul] at hid ⊢
    linarith
  let P : BaseProblem 3 1 2 :=
    { cost := cost
      convex_cost := hstrict.convexOn
      ineqMat := Matrix.of ![![1, 0], ![0, 1], ![3, 1]]
      ineqRhs := ![1, 1, 3 / 2]
      eqMat := Matrix.of ![![1, 1]] }
  let M : (Fin 1 → ℝ) → Fin 2 → ℝ := fun d ↦
    ![min (d 0) (3 / 4 - d 0 / 2), d 0 - min (d 0) (3 / 4 - d 0 / 2)]
  refine ⟨P, M, ?_, ?_, hstrict, ?_, ?_⟩
  · intro i j
    fin_cases i; fin_cases j <;> simp [P]
  · intro j
    fin_cases j <;> exact ⟨0, by simp [P]⟩
  · intro d hd
    have hd0 : 0 ≤ d 0 ∧ d 0 ≤ 1 := ⟨hd.1 0, hd.2 0⟩
    have hm0 : 0 ≤ M d 0 ∧ M d 0 ≤ 1 := by
      simp only [M, Matrix.cons_val_zero]
      exact ⟨le_min hd0.1 (by linarith), (min_le_left _ _).trans hd0.2⟩
    have hm1 : 0 ≤ M d 1 ∧ M d 1 ≤ 1 := by
      simp only [M, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hmin_nn : 0 ≤ min (d 0) (3 / 4 - d 0 / 2) := le_min hd0.1 (by linarith)
      exact ⟨sub_nonneg.mpr (min_le_left _ _), by linarith⟩
    have hfeasM : P.IsFeasible d (M d) := by
      refine P.isFeasible_iff.mpr ⟨fun j ↦ ?_, fun i ↦ ?_, ?_⟩
      · fin_cases j <;> [exact hm0.1; exact hm1.1]
      · fin_cases i
        · simpa [P, mulVec, dotProduct] using hm0.2
        · simpa [P, mulVec, dotProduct] using hm1.2
        · simp only [P, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
          change 3 * M d 0 + 1 * M d 1 ≤ 3 / 2
          have hle : M d 0 ≤ 3 / 4 - d 0 / 2 := by
            simp only [M, Matrix.cons_val_zero]; exact min_le_right _ _
          have hsum : M d 0 + M d 1 = d 0 := by simp [M]
          linarith
      · ext i
        fin_cases i
        simp [P, M, mulVec, dotProduct]
    have hbox : ∀ z, P.IsFeasible d z → z ∈ Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ 1) := by
      intro z hz
      rcases P.isFeasible_iff.mp hz with ⟨hnn, hineq, _⟩
      refine ⟨hnn, fun j ↦ ?_⟩
      fin_cases j
      · simpa [P, mulVec, dotProduct] using hineq 0
      · simpa [P, mulVec, dotProduct] using hineq 1
    have hgap : ∀ z, P.IsFeasible d z →
        (M d 0 - z 0) * (98 / 100) ≤ P.cost z - P.cost (M d) ∧ 0 ≤ M d 0 - z 0 := by
      intro z hz
      rcases P.isFeasible_iff.mp hz with ⟨hnn, hineq, heq⟩
      have hzsum : z 0 + z 1 = d 0 := by
        have h := congrFun heq 0
        simpa [P, mulVec, dotProduct] using h
      have h3 : 3 * z 0 + z 1 ≤ 3 / 2 := by
        have h := hineq 2
        simpa [P, mulVec, dotProduct, Fin.sum_univ_two] using h
      have hz0_le : z 0 ≤ M d 0 := by
        simp only [M, Matrix.cons_val_zero]
        exact le_min (by linarith [hnn 1]) (by linarith)
      have hδ : 0 ≤ M d 0 - z 0 := sub_nonneg.mpr hz0_le
      set δ := M d 0 - z 0
      have hz0_eq : z 0 = M d 0 - δ := by ring
      have hz1_eq : z 1 = M d 1 + δ := by
        have hmsum : M d 0 + M d 1 = d 0 := by simp [M]
        linarith
      have hcost_diff : P.cost z - P.cost (M d) =
          δ * (1 + (2 * (M d 1 - M d 0) + 2 * δ) / 100) := by
        simp only [P, cost]
        rw [hz0_eq, hz1_eq]
        ring
      have hfac : (98 / 100 : ℝ) ≤ 1 + (2 * (M d 1 - M d 0) + 2 * δ) / 100 := by
        linarith [hm0.2, hm1.1]
      exact ⟨by rw [hcost_diff]; exact mul_le_mul_of_nonneg_left hfac hδ, hδ⟩
    refine ⟨hbox, P.isOptimal_iff.mpr ⟨hfeasM, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
    · have hg := hgap z hz
      have hprod : 0 ≤ (M d 0 - z 0) * (98 / 100) := mul_nonneg hg.2 (by norm_num)
      linarith [hg.1]
    · rcases P.isOptimal_iff.mp hz with ⟨hz_feas, hz_le⟩
      have hleM := hz_le (M d) hfeasM
      have hg := hgap z hz_feas
      have hδ0 : M d 0 - z 0 = 0 := by nlinarith
      have hzsum : z 0 + z 1 = d 0 := by
        have h := congrFun (P.isFeasible_iff.mp hz_feas).2.2 0
        simpa [P, mulVec, dotProduct] using h
      have hmsum : M d 0 + M d 1 = d 0 := by simp [M]
      have hz0 : z 0 = M d 0 := by linarith
      have hz1 : z 1 = M d 1 := by linarith
      ext j
      fin_cases j
      · exact hz0
      · exact hz1
  · intro hSens
    let d₀ : Fin 1 → ℝ := ![1 / 2]
    let d₁ : Fin 1 → ℝ := ![4 / 5]
    have hd₀ : d₀ ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1) :=
      ⟨fun i ↦ by fin_cases i; norm_num [d₀], fun i ↦ by fin_cases i; norm_num [d₀]⟩
    have hd₁ : d₁ ∈ Set.Icc (0 : Fin 1 → ℝ) (fun _ ↦ 1) :=
      ⟨fun i ↦ by fin_cases i; norm_num [d₁], fun i ↦ by fin_cases i; norm_num [d₁]⟩
    have hadj : AlphaIndistinguishable (3 / 10) d₀ d₁ :=
      alphaIndistinguishable_iff.mpr
        ⟨0, by change |(1 / 2 : ℝ) - 4 / 5| ≤ 3 / 10; norm_num,
          fun j hj ↦ absurd (Fin.eq_zero j) hj⟩
    have hle := (hasL1Sensitivity_iff.mp hSens) d₀ hd₀ d₁ hd₁ hadj
    rw [l1VecNorm_apply, Fin.sum_univ_two] at hle
    have hM00 : M d₀ 0 = 1 / 2 := by
      change min (1 / 2 : ℝ) (3 / 4 - (1 / 2) / 2) = 1 / 2; norm_num
    have hM01 : M d₀ 1 = 0 := by
      change (1 / 2 : ℝ) - min (1 / 2) (3 / 4 - (1 / 2) / 2) = 0; norm_num
    have hM10 : M d₁ 0 = 7 / 20 := by
      change min (4 / 5 : ℝ) (3 / 4 - (4 / 5) / 2) = 7 / 20; norm_num
    have hM11 : M d₁ 1 = 9 / 20 := by
      change (4 / 5 : ℝ) - min (4 / 5) (3 / 4 - (4 / 5) / 2) = 9 / 20; norm_num
    change |(M d₀ 0 - M d₁ 0)| + |(M d₀ 1 - M d₁ 1)| ≤ 3 / 10 at hle
    rw [hM00, hM01, hM10, hM11] at hle
    norm_num at hle

/-- Adding `piqLaplaceNoise n b` to $\mu$ yields `InformationTheory.laplacePiMeasure μ b`. -/
theorem laplacePiMeasure_eq_map_piqLaplaceNoise {n : ℕ} (μ : Fin n → ℝ) (b : ℝ) :
    (piqLaplaceNoise n b).map (fun ξ ↦ μ + ξ) = InformationTheory.laplacePiMeasure μ b := by
  rw [piqLaplaceNoise_def, show (fun ξ : Fin n → ℝ ↦ μ + ξ) = (· + μ) from
    funext fun ξ ↦ add_comm μ ξ, InformationTheory.laplacePiMeasure_map_add_const, zero_add]

/-- Theorem 1 (`\label{th:laplace}`, `arxiv.tex:360-362`): perturbing $\mathcal{M}$ of
$\ell_1$-sensitivity $\Delta > 0$ by $\mathrm{Lap}(\Delta / \varepsilon)^\kappa$ achieves
`IsPureAlphaDPOn`. -/
theorem isPureAlphaDPOn_laplacePiMeasure {ι κ : Type*} [Fintype κ] {α Δ ε : ℝ}
    {D : Set (ι → ℝ)} {M : (ι → ℝ) → (κ → ℝ)}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hSens : HasL1Sensitivity α D M Δ) :
    IsPureAlphaDPOn α D (fun d ↦ InformationTheory.laplacePiMeasure (M d) (Δ / ε)) ε := by
  rw [isPureAlphaDPOn_iff, isAlphaDPOn_iff]
  intro d hd d' hd' hAdj
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hle : (∑ j : κ, |M d j - M d' j|) / (Δ / ε) ≤ ε := by
    rw [div_le_iff₀ hb, ← l1VecNorm_apply]
    exact ((hasL1Sensitivity_iff.mp hSens) d hd d' hd' hAdj).trans_eq (by field_simp [hε.ne'])
  exact (InformationTheory.isApproxIndistinguishable_laplacePiMeasure hb (M d) (M d')).mono
    hle le_rfl

/-- Theorem 1 (`\label{th:laplace}`, additive noise form): $\mathcal{M}(d) + \xi$ with
$\xi \sim \mathrm{Lap}(\Delta / \varepsilon)^n$ satisfies `IsPureAlphaDPOn`. -/
theorem isPureAlphaDPOn_add_piqLaplaceNoise {ell n : ℕ} {α Δ ε : ℝ}
    {D : Set (Fin ell → ℝ)} {M : (Fin ell → ℝ) → (Fin n → ℝ)}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hSens : HasL1Sensitivity α D M Δ) :
    IsPureAlphaDPOn α D (fun d ↦ (piqLaplaceNoise n (Δ / ε)).map (fun ξ ↦ M d + ξ)) ε := by
  simp_rw [laplacePiMeasure_eq_map_piqLaplaceNoise]
  exact isPureAlphaDPOn_laplacePiMeasure hΔ hε hSens

end SensitivityAndLaplace

/-! ### 2. Section 3 recourse expectations, query sets, balance equations, and implementability -/

section RecourseAndQueries

/-- Coordinatewise and vector expectation $\mathbb{E}[\tilde{z} + Z \xi] = \tilde{z}$ under any
centered probability measure `Pξ` (`arxiv.tex:376-379`). -/
theorem integral_affineRecourse_of_integral_eq_zero {n p : ℕ}
    {Pξ : Measure (Fin p → ℝ)} [IsProbabilityMeasure Pξ]
    (hInt : ∀ k : Fin p, Integrable (fun ξ : Fin p → ℝ ↦ ξ k) Pξ)
    (hMean : ∀ k : Fin p, ∫ ξ, ξ k ∂Pξ = 0)
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    (∀ i : Fin n, ∫ ξ, affineRecourse zTilde Z ξ i ∂Pξ = zTilde i) ∧
      ∫ ξ, affineRecourse zTilde Z ξ ∂Pξ = zTilde := by
  have hAff : ∀ i : Fin n, (fun ξ : Fin p → ℝ ↦ affineRecourse zTilde Z ξ i) =
      fun ξ ↦ zTilde i + ∑ k : Fin p, Z i k * ξ k := fun i ↦ by
    ext ξ; simp [affineRecourse_apply, mulVec, dotProduct]
  have hCoord : ∀ i : Fin n, ∫ ξ, affineRecourse zTilde Z ξ i ∂Pξ = zTilde i := fun i ↦ by
    rw [hAff i, integral_add (integrable_const _)
        (integrable_finsetSum _ fun k _ ↦ (hInt k).const_mul _),
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_finsetSum _ fun k _ ↦ (hInt k).const_mul _]
    simp_rw [integral_const_mul, hMean, mul_zero, Finset.sum_const_zero, add_zero]
  have hAffInt : ∀ i : Fin n, Integrable (fun ξ : Fin p → ℝ ↦ affineRecourse zTilde Z ξ i) Pξ :=
    fun i ↦ (hAff i).symm ▸ (integrable_const _).add
      (integrable_finsetSum _ fun k _ ↦ (hInt k).const_mul _)
  exact ⟨hCoord, funext fun i ↦ (eval_integral hAffInt i).trans (hCoord i)⟩

/-- Mean $\mathbb{E}[\tilde{z} + Z \xi] = \tilde{z}$ under `piqLaplaceNoise p b` ($b > 0$). -/
theorem integral_affineRecourse_piqLaplaceNoise {n p : ℕ} {b : ℝ} (hb : 0 < b)
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    ∫ ξ, affineRecourse zTilde Z ξ ∂piqLaplaceNoise p b = zTilde := by
  rw [piqLaplaceNoise_def]
  have _ := InformationTheory.isProbabilityMeasure_laplacePiMeasure hb (0 : Fin p → ℝ)
  have hInt := integrable_pi_iff.mp
    (InformationTheory.integrable_id_laplacePiMeasure (0 : Fin p → ℝ) b)
  refine (integral_affineRecourse_of_integral_eq_zero hInt (fun k ↦ ?_) zTilde Z).2
  exact (eval_integral (f := fun x ↦ x) hInt k).symm.trans
    (by rw [InformationTheory.integral_id_laplacePiMeasure hb]; rfl)

/-- Mean $\mathbb{E}[\tilde{z} + Z \xi] = \tilde{z}$ under `isotropicGaussianNoise p σ`. -/
theorem integral_affineRecourse_isotropicGaussianNoise {n p : ℕ} (σ : ℝ)
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    ∫ ξ, affineRecourse zTilde Z ξ ∂isotropicGaussianNoise p σ = zTilde := by
  rw [isotropicGaussianNoise_def]
  have hInt : ∀ k : Fin p, Integrable (fun x : Fin p → ℝ ↦ x k)
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    fun _ ↦ integrable_eval IsGaussian.integrable_id
  refine (integral_affineRecourse_of_integral_eq_zero hInt (fun k ↦ ?_) zTilde Z).2
  rw [integral_eval, integral_id_gaussianReal]

/-- Entrywise characterization of Definition 1 (`\label{def:identity_query}`, `arxiv.tex:399-401`):
under `IsDiagSelector I`, $Z \in \mathcal{Q}(I)$ iff every released row $i$ ($I_{ii} = 1$) equals
the $i$-th standard basis row. -/
theorem mem_identityRecourseSet_iff_of_isDiagSelector {n : ℕ}
    {I Z : Matrix (Fin n) (Fin n) ℝ} (hI : IsDiagSelector I) :
    Z ∈ IdentityRecourseSet I ↔
      ∀ i : Fin n, I i i = 1 → Z i i = 1 ∧ ∀ j : Fin n, j ≠ i → Z i j = 0 := by
  rw [mem_identityRecourseSet_iff]
  rcases isDiagSelector_iff.mp hI with ⟨hOff, hDiag⟩
  refine ⟨fun ⟨hZI, hZOff⟩ i hi ↦ ⟨?_, fun j hji ↦ ?_⟩, fun hRow ↦ ⟨Matrix.ext fun i j ↦ ?_,
    Matrix.ext fun i j ↦ ?_⟩⟩
  · simpa [hadamard_apply, hi] using congrFun (congrFun hZI i) i
  · simpa [hadamard_apply, hOff i j hji.symm, hi] using congrFun (congrFun hZOff i) j
  · simp only [hadamard_apply]
    by_cases hij : i = j
    · subst hij
      rcases hDiag i with hi1 | hi0
      · simp [hi1, (hRow i hi1).1]
      · simp [hi0]
    · simp [hOff i j hij]
  · simp only [hadamard_apply, Matrix.sub_apply, diagOnesOuter_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; ring
    · rw [hOff i j hij]
      rcases hDiag i with hi1 | hi0
      · simp [(hRow i hi1).2 j (Ne.symm hij)]
      · simp [hi0]

private lemma mulVec_apply_of_isDiagSelector {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ}
    (hI : IsDiagSelector I) (v : Fin n → ℝ) (i : Fin n) :
    (I *ᵥ v) i = if I i i = 1 then v i else 0 := by
  rcases isDiagSelector_iff.mp hI with ⟨hOff, hDiag⟩
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hOff i j hji.symm]) (by simp)]
  rcases hDiag i with hi1 | hi0
  · simp [hi1]
  · simp [hi0]

private lemma mul_self_of_isDiagSelector {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ}
    (hI : IsDiagSelector I) : I * I = I := by
  rcases isDiagSelector_iff.mp hI with ⟨hOff, hDiag⟩
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single i
    (fun k _ hki ↦ by simp [hOff i k hki.symm]) (by simp)]
  by_cases hij : i = j
  · subst hij
    rcases hDiag i with hi1 | hi0
    · simp [hi1]
    · simp [hi0]
  · simp [hOff i j hij]

/-- Definition 1 (`\label{def:identity_query}`, `arxiv.tex:397-406`): for `IsDiagSelector I` and
$Z \in \mathcal{Q}(I)$, $I Z = I$, $I(\tilde{z} + Z \xi) = I \tilde{z} + I \xi$, and
$(I(\tilde{z} + Z \xi))_i = \tilde{z}_i + \xi_i$ if $I_{ii} = 1$ ($0$ otherwise). -/
theorem mul_eq_self_of_mem_identityRecourseSet {n : ℕ} {I Z : Matrix (Fin n) (Fin n) ℝ}
    (hI : IsDiagSelector I) (hZ : Z ∈ IdentityRecourseSet I) :
    I * Z = I ∧ ∀ zTilde ξ : Fin n → ℝ,
      I *ᵥ affineRecourse zTilde Z ξ = I *ᵥ zTilde + I *ᵥ ξ ∧
        ∀ i : Fin n, (I *ᵥ affineRecourse zTilde Z ξ) i =
          if I i i = 1 then zTilde i + ξ i else 0 := by
  have hRow := (mem_identityRecourseSet_iff_of_isDiagSelector hI).mp hZ
  rcases isDiagSelector_iff.mp hI with ⟨hOff, hDiag⟩
  have hIZ : I * Z = I := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [hOff i k hki.symm]) (by simp)]
    rcases hDiag i with hi1 | hi0
    · by_cases hij : j = i
      · subst hij; simp [hi1, (hRow j hi1).1]
      · simp [hi1, (hRow i hi1).2 j hij, hOff i j (Ne.symm hij)]
    · by_cases hij : i = j
      · subst hij; simp [hi0]
      · simp [hi0, hOff i j hij]
  refine ⟨hIZ, fun zTilde ξ ↦ ?_⟩
  have hVec : I *ᵥ affineRecourse zTilde Z ξ = I *ᵥ zTilde + I *ᵥ ξ := by
    rw [affineRecourse_apply, mulVec_add, mulVec_mulVec, hIZ]
  refine ⟨hVec, fun i ↦ ?_⟩
  rw [hVec, Pi.add_apply, mulVec_apply_of_isDiagSelector hI, mulVec_apply_of_isDiagSelector hI]
  split_ifs <;> simp

/-- Multiplying by a diagonal selector $I$ is $\ell_1$-contractive. -/
theorem l1VecNorm_mulVec_le_of_isDiagSelector {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ}
    (hI : IsDiagSelector I) (v : Fin n → ℝ) : l1VecNorm (I *ᵥ v) ≤ l1VecNorm v := by
  rw [l1VecNorm_apply, l1VecNorm_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mulVec_apply_of_isDiagSelector hI]; split_ifs <;> simp

/-- Multiplying by a diagonal selector $I$ is $\ell_2$-contractive. -/
theorem l2VecNorm_mulVec_le_of_isDiagSelector {n : ℕ} {I : Matrix (Fin n) (Fin n) ℝ}
    (hI : IsDiagSelector I) (v : Fin n → ℝ) : l2VecNorm (I *ᵥ v) ≤ l2VecNorm v := by
  rw [l2VecNorm_eq_sqrt_sum_sq, l2VecNorm_eq_sqrt_sum_sq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [mulVec_apply_of_isDiagSelector hI]; split_ifs <;> simp [sq_nonneg (v i)]

/-- Unification of Definition 1 (`piqMaskedLaplaceNoise`) and Algorithm 1 (`piqLaplaceNoise`)
for $b > 0$, `IsDiagSelector I`, and $Z(d) \in \mathcal{Q}(I)$. -/
theorem piqReleaseMeasure_piqLaplaceNoise_eq_masked {ell n : ℕ} {b : ℝ} (hb : 0 < b)
    {I : Matrix (Fin n) (Fin n) ℝ} (hI : IsDiagSelector I)
    (zTilde : (Fin ell → ℝ) → (Fin n → ℝ)) (Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (d : Fin ell → ℝ) (hZ : Z d ∈ IdentityRecourseSet I) :
    piqReleaseMeasure I zTilde Z (piqLaplaceNoise n b) d =
      piqReleaseMeasure I zTilde Z (piqMaskedLaplaceNoise I b) d := by
  rw [piqReleaseMeasure_def, piqReleaseMeasure_def, piqLaplaceNoise_def,
    InformationTheory.laplacePiMeasure_def, piqMaskedLaplaceNoise_def]
  simp only [Pi.zero_apply]
  let f : Fin n → ℝ → ℝ := fun i x ↦ if I i i = 1 then zTilde d i + x else 0
  have hfun : (fun ξ : Fin n → ℝ ↦ I *ᵥ affineRecourse (zTilde d) (Z d) ξ) =
      fun ξ i ↦ f i (ξ i) := funext fun ξ ↦ funext fun i ↦
    ((mul_eq_self_of_mem_identityRecourseSet hI hZ).2 (zTilde d) ξ).2 i
  have hfm : ∀ i : Fin n, Measurable (f i) := fun i ↦ by
    dsimp only [f]; split_ifs; exacts [measurable_const.add measurable_id, measurable_const]
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (0 : ℝ) b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have _ : ∀ i : Fin n, IsProbabilityMeasure
      (if I i i = 1 then TauCeti.Probability.laplaceMeasure 0 b else Measure.dirac 0) :=
    fun i ↦ by split_ifs <;> infer_instance
  rw [hfun, Measure.pi_map_pi (fun i ↦ (hfm i).aemeasurable),
    Measure.pi_map_pi (fun i ↦ (hfm i).aemeasurable)]
  congr 1; ext i; by_cases hi : I i i = 1
  · simp [hi]
  · simp only [f, hi, ↓reduceIte]
    rw [Measure.map_const, Measure.map_const]
    simp

/-- Definition 2 (`\label{def:sum_query}`, `arxiv.tex:420-422`): for $Z \in \mathcal{Q}(S)$,
$S(\tilde{z} + Z \xi) = S \tilde{z} + \xi$. -/
theorem mulVec_affineRecourse_of_mem_sumRecourseSet {n p : ℕ}
    {S : Matrix (Fin p) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin p) ℝ}
    (hZ : Z ∈ SumRecourseSet S) (zTilde : Fin n → ℝ) (ξ : Fin p → ℝ) :
    S *ᵥ affineRecourse zTilde Z ξ = S *ᵥ zTilde + ξ := by
  rw [affineRecourse_apply, mulVec_add, mulVec_mulVec, mem_sumRecourseSet_iff.mp hZ, one_mulVec]

/-- Under `IsDisjointSumMatrix S`, $\|S v\|_1 \le \|v\|_1$ (step `(iv)` of Appendix B). -/
theorem l1VecNorm_mulVec_le_of_isDisjointSumMatrix {n p : ℕ}
    {S : Matrix (Fin p) (Fin n) ℝ} (hS : IsDisjointSumMatrix S) (v : Fin n → ℝ) :
    l1VecNorm (S *ᵥ v) ≤ l1VecNorm v := by
  rcases isDisjointSumMatrix_iff.mp hS with ⟨h01, hDisj⟩
  have hnn : ∀ i j, 0 ≤ S i j := fun i j ↦ by rcases h01 i j with h | h <;> linarith
  have hCol : ∀ j : Fin n, ∑ i : Fin p, S i j ≤ 1 := fun j ↦ by
    by_cases hex : ∃ i₀ : Fin p, S i₀ j = 1
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ (h01 i j).resolve_left fun h1 ↦
        hi (hDisj j i i₀ h1 hi₀)) (by simp), hi₀]
    · push Not at hex
      simp [Finset.sum_eq_zero fun i _ ↦ (h01 i j).resolve_left (hex i)]
  rw [l1VecNorm_apply, l1VecNorm_apply]
  calc ∑ i : Fin p, |(S *ᵥ v) i|
      ≤ ∑ i : Fin p, ∑ j : Fin n, S i j * |v j| := Finset.sum_le_sum fun i _ ↦ by
        simp only [mulVec, dotProduct]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hnn i j)])
    _ = ∑ j : Fin n, (∑ i : Fin p, S i j) * |v j| := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ ∑ j : Fin n, 1 * |v j| := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hCol j) (abs_nonneg (v j))
    _ = ∑ j : Fin n, |v j| := by simp

/-- Under `IsDisjointSumMatrix S`, $\ell_1$-sensitivity $\Delta$ transfers from $\tilde{z}$ to
$d \mapsto S \tilde{z}(d)$. -/
theorem hasL1Sensitivity_mulVec_of_isDisjointSumMatrix {ι : Type*} {n p : ℕ} {α Δ : ℝ}
    {D : Set (ι → ℝ)} {S : Matrix (Fin p) (Fin n) ℝ} (hS : IsDisjointSumMatrix S)
    {zTilde : (ι → ℝ) → (Fin n → ℝ)} (hSens : HasL1Sensitivity α D zTilde Δ) :
    HasL1Sensitivity α D (fun d ↦ S *ᵥ zTilde d) Δ := by
  rw [hasL1Sensitivity_iff] at hSens ⊢
  intro d hd d' hd' hAdj
  rw [← mulVec_sub]
  exact (l1VecNorm_mulVec_le_of_isDisjointSumMatrix hS _).trans (hSens d hd d' hd' hAdj)

/-- Overlapping binary rows $S = \begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$ violate
$\|S v\|_1 \le \|v\|_1$. -/
theorem not_l1VecNorm_mulVec_le_overlapping_sumMatrix :
    let S : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![1, 1]]
    let v : Fin 2 → ℝ := ![1, 0]
    (∀ i j : Fin 2, S i j = 1 ∨ S i j = 0) ∧
      ¬ IsDisjointSumMatrix S ∧ ¬ l1VecNorm (S *ᵥ v) ≤ l1VecNorm v := by
  intro S v
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [S],
    fun hD ↦ Fin.zero_ne_one ((isDisjointSumMatrix_iff.mp hD).2 0 0 1 (by simp [S]) (by simp [S])),
    ?_⟩
  rw [l1VecNorm_apply, l1VecNorm_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [S, v, mulVec, dotProduct]

/-- Balance equations `(4)` (`\label{balance}`) imply $G(\tilde{z} + Z \xi) = d$ for all $\xi$. -/
theorem ae_eqMat_affineRecourse_of_satisfiesBalanceEquations {ell n p : ℕ}
    {G : Matrix (Fin ell) (Fin n) ℝ} {d : Fin ell → ℝ}
    {zTilde : Fin n → ℝ} {Z : Matrix (Fin n) (Fin p) ℝ}
    (hBal : SatisfiesBalanceEquations G d zTilde Z) (Pξ : Measure (Fin p → ℝ)) :
    (∀ ξ : Fin p → ℝ, G *ᵥ affineRecourse zTilde Z ξ = d) ∧
      ∀ᵐ ξ ∂Pξ, G *ᵥ affineRecourse zTilde Z ξ = d := by
  rcases satisfiesBalanceEquations_iff.mp hBal with ⟨hz, hZ⟩
  have hall : ∀ ξ : Fin p → ℝ, G *ᵥ affineRecourse zTilde Z ξ = d := fun ξ ↦ by
    rw [affineRecourse_apply, mulVec_add, mulVec_mulVec, hz, hZ, zero_mulVec, add_zero]
  exact ⟨hall, Filter.Eventually.of_forall hall⟩

/-- Equivalence of almost-sure equality `(3c)` and deterministic balance equations `(4)`
(`arxiv.tex:444-447`) under independent centered coordinates with positive variance. -/
theorem satisfiesBalanceEquations_iff_ae_of_centered_pos_var {ell n p : ℕ}
    {μ : Fin p → Measure ℝ} (hProb : ∀ k : Fin p, IsProbabilityMeasure (μ k))
    (hMem : ∀ k : Fin p, MemLp id 2 (μ k)) (hMean : ∀ k : Fin p, ∫ x, x ∂μ k = 0)
    (hVar : ∀ k : Fin p, 0 < variance id (μ k))
    (G : Matrix (Fin ell) (Fin n) ℝ) (d : Fin ell → ℝ)
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    (∀ᵐ ξ ∂Measure.pi μ, G *ᵥ affineRecourse zTilde Z ξ = d) ↔
      SatisfiesBalanceEquations G d zTilde Z := by
  refine ⟨fun hae ↦ ?_, fun hBal ↦
    (ae_eqMat_affineRecourse_of_satisfiesBalanceEquations hBal (Measure.pi μ)).2⟩
  have _ := hProb
  set Pξ : Measure (Fin p → ℝ) := Measure.pi μ
  have hCM : ∀ k : Fin p, MemLp (fun ξ : Fin p → ℝ ↦ ξ k) 2 Pξ := fun k ↦
    (hMem k).comp_measurePreserving (measurePreserving_eval μ k)
  have hCI : ∀ k : Fin p, Integrable (fun ξ : Fin p → ℝ ↦ ξ k) Pξ := fun k ↦
    (hCM k).integrable one_le_two
  have hmap : ∀ k : Fin p, Pξ.map (Function.eval k) = μ k :=
    fun k ↦ (measurePreserving_eval μ k).map_eq
  have hC0 : ∀ k : Fin p, ∫ ξ, ξ k ∂Pξ = 0 := fun k ↦ by
    rw [← hMean k, ← hmap k]
    exact (integral_map (measurePreserving_eval μ k).measurable.aemeasurable
      aestronglyMeasurable_id).symm
  have hz : G *ᵥ zTilde = d := by
    ext i
    have hae_i : (fun ξ : Fin p → ℝ ↦ (G *ᵥ zTilde) i + ∑ k : Fin p, (G * Z) i k * ξ k) =ᵐ[Pξ]
        fun _ ↦ d i := hae.mono fun ξ hξ ↦ by
      have hi := congrFun hξ i
      rw [affineRecourse_apply, mulVec_add, mulVec_mulVec, Pi.add_apply] at hi
      exact hi
    have hIntL := integral_congr_ae hae_i
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun k _ ↦ (hCI k).const_mul _),
      integral_const, integral_const, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul, one_mul,
      integral_finsetSum _ fun k _ ↦ (hCI k).const_mul _] at hIntL
    simpa [integral_const_mul, hC0] using hIntL
  refine satisfiesBalanceEquations_iff.mpr ⟨hz, Matrix.ext fun i k₀ ↦ ?_⟩
  rw [Matrix.zero_apply]
  have hae_s : ∀ᵐ ξ ∂Pξ, (∑ k : Fin p, (G * Z) i k * (ξ k * ξ k₀)) = 0 := hae.mono fun ξ hξ ↦ by
    have hi := congrFun hξ i
    rw [affineRecourse_apply, mulVec_add, mulVec_mulVec, hz, Pi.add_apply, add_eq_left,
      mulVec, dotProduct] at hi
    simpa [Finset.sum_mul, mul_assoc] using congrArg (· * ξ k₀) hi
  have hInt0 : ∫ ξ, ∑ k : Fin p, (G * Z) i k * (ξ k * ξ k₀) ∂Pξ = 0 := by
    simp [integral_congr_ae hae_s]
  rw [integral_finsetSum (f := fun k (ξ : Fin p → ℝ) ↦ (G * Z) i k * (ξ k * ξ k₀)) _
    fun k _ ↦ ((hCM k).integrable_mul (hCM k₀)).const_mul _] at hInt0
  have hInd := iIndepFun_pi (μ := μ) fun _ : Fin p ↦ measurable_id.aemeasurable
  have hTerm : ∀ k : Fin p, ∫ ξ, (G * Z) i k * (ξ k * ξ k₀) ∂Pξ =
      if k = k₀ then (G * Z) i k₀ * variance id (μ k₀) else 0 := fun k ↦ by
    rw [integral_const_mul]
    by_cases hk : k = k₀
    · subst hk; simp only [↓reduceIte]; congr 1
      have hmp : ∫ ξ, ξ k * ξ k ∂Pξ = ∫ x, x * x ∂μ k := by
        rw [← hmap k]
        exact (integral_map (f := fun x : ℝ ↦ x * x)
          (measurePreserving_eval μ k).measurable.aemeasurable
          (continuous_id.mul continuous_id).measurable.aestronglyMeasurable).symm
      have hvar : variance id (μ k) = ∫ x, x * x ∂μ k := by
        rw [variance_eq_integral (hMem k).aemeasurable]; simp [hMean k, sq]
      rw [hmp, ← hvar]
    · simp only [hk, ↓reduceIte]
      have hmul : ∫ a, a k * a k₀ ∂Pξ = (∫ a, a k ∂Pξ) * ∫ a, a k₀ ∂Pξ :=
        (hInd.indepFun hk).integral_fun_mul_eq_mul_integral (hCM k).aestronglyMeasurable
          (hCM k₀).aestronglyMeasurable
      rw [hmul, hC0 k, zero_mul, mul_zero]
  simp_rw [hTerm] at hInt0
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hInt0
  exact (mul_eq_zero.mp hInt0).resolve_right (hVar k₀).ne'

/-- Balance-equation equivalence specialized to `piqLaplaceNoise p b` ($b > 0$). -/
theorem satisfiesBalanceEquations_iff_ae_piqLaplaceNoise {ell n p : ℕ} {b : ℝ} (hb : 0 < b)
    (G : Matrix (Fin ell) (Fin n) ℝ) (d : Fin ell → ℝ)
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    (∀ᵐ ξ ∂piqLaplaceNoise p b, G *ᵥ affineRecourse zTilde Z ξ = d) ↔
      SatisfiesBalanceEquations G d zTilde Z := by
  rw [piqLaplaceNoise_def, InformationTheory.laplacePiMeasure_def]
  refine satisfiesBalanceEquations_iff_ae_of_centered_pos_var
    (fun _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0) (fun _ ↦ ?_)
    (fun _ ↦ TauCeti.Probability.integral_id_laplaceMeasure hb 0) (fun _ ↦ ?_) G d zTilde Z
  · rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    simpa [sq_abs] using TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) 0 2
  · rw [TauCeti.Probability.variance_id_laplaceMeasure hb 0]; positivity

/-- Balance-equation equivalence specialized to `isotropicGaussianNoise p σ` ($\sigma > 0$). -/
theorem satisfiesBalanceEquations_iff_ae_isotropicGaussianNoise {ell n p : ℕ} {σ : ℝ}
    (hσ : 0 < σ) (G : Matrix (Fin ell) (Fin n) ℝ) (d : Fin ell → ℝ)
    (zTilde : Fin n → ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) :
    (∀ᵐ ξ ∂isotropicGaussianNoise p σ, G *ᵥ affineRecourse zTilde Z ξ = d) ↔
      SatisfiesBalanceEquations G d zTilde Z := by
  rw [isotropicGaussianNoise_def]
  refine satisfiesBalanceEquations_iff_ae_of_centered_pos_var
    (fun _ ↦ instIsProbabilityMeasureGaussianReal _ _)
    (fun _ ↦ @IsGaussian.memLp_two_id _ _ _ _ _ _ (isGaussian_gaussianReal _ _) _ _)
    (fun _ ↦ integral_id_gaussianReal) (fun _ ↦ ?_) G d zTilde Z
  have hvar : variance id (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) = σ ^ 2 :=
    variance_id_gaussianReal
  exact hvar.symm ▸ sq_pos_of_pos hσ

/-- Rank-nullity bound for implementable identity queries (`arxiv.tex:449-452`):
`IsImplementableQuery G (IdentityRecourseSet I)` implies $\mathrm{Tr}(I) \le n - \mathrm{rank}(G)$
(and $\mathrm{Tr}(I) < n$ whenever $G \ne 0$). -/
theorem trace_le_sub_rank_of_isImplementableQuery {ell n : ℕ}
    {G : Matrix (Fin ell) (Fin n) ℝ} {I : Matrix (Fin n) (Fin n) ℝ}
    (hI : IsDiagSelector I) (hImp : IsImplementableQuery G (IdentityRecourseSet I)) :
    I.trace ≤ (n : ℝ) - (G.rank : ℝ) ∧ (G ≠ 0 → I.trace < (n : ℝ)) := by
  classical
  obtain ⟨Z, hZ, hGZ⟩ := isImplementableQuery_iff.mp hImp
  have hRow := (mem_identityRecourseSet_iff_of_isDiagSelector hI).mp hZ
  rcases isDiagSelector_iff.mp hI with ⟨_, hDiag⟩
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ I j j = 1
  let colVec : S → LinearMap.ker G.mulVecLin := fun j ↦ ⟨fun k ↦ Z k j.1, by
    rw [LinearMap.mem_ker, mulVecLin_apply]; ext r
    simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun hGZ r) j.1⟩
  have hLI : LinearIndependent ℝ colVec := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hi1 : I i.1 i.1 = 1 := (Finset.mem_filter.mp i.2).2
    have hval : (∑ j : S, c j • (colVec j : Fin n → ℝ)) i.1 = 0 := by
      have hsub := congrArg Subtype.val hc
      rw [Submodule.coe_sum] at hsub; exact congrFun hsub i.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colVec] at hval
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [(hRow i.1 hi1).2 j.1 (fun h ↦ hji (Subtype.ext h)), mul_zero]) (by simp),
      (hRow i.1 hi1).1, mul_one] at hval
    exact hval
  have hRN := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  rw [Module.finrank_fin_fun ℝ] at hRN
  have hRank : G.rank + S.card ≤ n := by
    have _ := hLI.fintype_card_le_finrank
    have _ : G.rank = Module.finrank ℝ (LinearMap.range G.mulVecLin) := rfl
    have _ := Fintype.card_coe S; omega
  have hTrace : I.trace = (S.card : ℝ) := by
    rw [Matrix.trace, Finset.card_filter]; simp only [diag_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hDiag i with hi1 | hi0
    · simp [hi1]
    · simp [hi0]
  have hLe : I.trace ≤ (n : ℝ) - (G.rank : ℝ) := by
    have hR : (G.rank : ℝ) + (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hRank
    linarith
  refine ⟨hLe, fun hG ↦ ?_⟩
  have hpos : 0 < G.rank := Nat.pos_of_ne_zero fun h0 ↦ hG <| Matrix.ext fun r j ↦ by
    have hbot : LinearMap.range G.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hm : G.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℝ (Fin ell → ℝ)) :=
      hbot ▸ LinearMap.mem_range_self G.mulVecLin (Pi.single j 1)
    simpa [mulVecLin_apply, mulVec_single] using congrFun ((Submodule.mem_bot ℝ).mp hm) r
  have hposR : (0 : ℝ) < (G.rank : ℝ) := Nat.cast_pos.mpr hpos
  linarith

/-- For single-row total conservation $\mathbf{1}^\top z = d_0$ ($n > 0$), an identity query is
implementable iff $\mathrm{Tr}(I) < n$. -/
theorem isImplementableQuery_onesRow_iff_trace_lt {n : ℕ} (hn : 0 < n)
    {I : Matrix (Fin n) (Fin n) ℝ} (hI : IsDiagSelector I) :
    IsImplementableQuery (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ℝ))
      (IdentityRecourseSet I) ↔ I.trace < (n : ℝ) := by
  let G : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨fun hImp ↦ (trace_le_sub_rank_of_isImplementableQuery hI hImp).2 fun h0 ↦ by
    simpa [G] using congrFun (congrFun h0 0) ⟨0, hn⟩, fun hlt ↦ ?_⟩
  rcases isDiagSelector_iff.mp hI with ⟨_, hDiag⟩
  have hex0 : ∃ k₀ : Fin n, I k₀ k₀ = 0 := by
    by_contra! hall
    have hall1 : ∀ i : Fin n, I i i = 1 := fun i ↦ (hDiag i).resolve_right (hall i)
    have htr : I.trace = (n : ℝ) := by simp [Matrix.trace, hall1]
    linarith
  obtain ⟨k₀, hk₀⟩ := hex0
  let Z : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if I j j = 1 then (if i = j then 1 else if i = k₀ then -1 else 0) else 0
  refine isImplementableQuery_iff.mpr ⟨Z,
    (mem_identityRecourseSet_iff_of_isDiagSelector hI).mpr fun i hi ↦ ?_, Matrix.ext fun _ j ↦ ?_⟩
  · refine ⟨by simp [Z, hi], fun j hji ↦ ?_⟩
    have hik₀ : i ≠ k₀ := fun h ↦ by subst h; linarith
    simp [Z, hji.symm, hik₀]
  · simp only [Matrix.mul_apply, of_apply, one_mul, Matrix.zero_apply]
    by_cases hj1 : I j j = 1
    · have hjk₀ : j ≠ k₀ := fun h ↦ by subst h; linarith
      simp only [Z, of_apply, hj1, ↓reduceIte]
      rw [Finset.sum_eq_add j k₀ hjk₀
        (fun i _ ⟨hij, hik⟩ ↦ by simp [hij, hik]) (by simp) (by simp)]
      simp [hjk₀.symm]
    · simp [Z, hj1]

/-- $K_3$ flow-conservation counterexample (`arxiv.tex:449-451`): the oriented triangle incidence
matrix $G \in \mathbb{R}^{3 \times 3}$ of $K_3$ has $\mathrm{rank}(G) = 3 - 1 = 2$, and
$I = \mathrm{diag}(1, 1, 0)$ satisfies `IsDiagSelector I` and $\mathrm{Tr}(I) = 2 < 3$, yet
`IsImplementableQuery G (IdentityRecourseSet I)` fails. -/
theorem not_isImplementableQuery_triangle_incidence :
    let G : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, -1], ![-1, 1, 0], ![0, -1, 1]]
    let I : Matrix (Fin 3) (Fin 3) ℝ := selectorMatrix ![true, true, false]
    G.rank = 3 - 1 ∧ IsDiagSelector I ∧ I.trace = 2 ∧ (2 : ℝ) < 3 ∧
      ¬ IsImplementableQuery G (IdentityRecourseSet I) := by
  intro G I
  have hI : IsDiagSelector I := isDiagSelector_selectorMatrix _
  have hTrace : I.trace = 2 := by rw [Matrix.trace, Fin.sum_univ_three]; simp [I]; norm_num
  have hRankLe : G.rank ≤ 2 := by
    have hker : (![1, 1, 1] : Fin 3 → ℝ) ∈ LinearMap.ker G.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext i; fin_cases i <;> simp [G, mulVec, dotProduct, Fin.sum_univ_three]
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker G.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨![1, 1, 1], hker⟩, fun h0 ↦ by
        simpa using congrFun (congrArg Subtype.val h0) 0⟩
    have hRN := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
    rw [Module.finrank_fin_fun ℝ] at hRN
    have _ : G.rank = Module.finrank ℝ (LinearMap.range G.mulVecLin) := rfl; omega
  have hRankGe : 2 ≤ G.rank := by
    let u : Fin 2 → LinearMap.range G.mulVecLin :=
      ![⟨G.mulVecLin ![1, 0, 0], LinearMap.mem_range_self _ _⟩,
        ⟨G.mulVecLin ![0, 1, 0], LinearMap.mem_range_self _ _⟩]
    have hLI : LinearIndependent ℝ u := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
      have hval := congrArg Subtype.val hc
      rw [Submodule.coe_sum, Fin.sum_univ_two] at hval
      simp only [Fin.isValue, mulVecBilin_apply, cons_val_zero, SetLike.mk_smul_mk, cons_val_one,
        cons_val_fin_one, ZeroMemClass.coe_zero, u] at hval
      have h0 : c 0 = 0 := by
        simpa [G, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hval 0
      have h2 : c 1 = 0 := by
        simpa [G, mulVec, dotProduct, Fin.sum_univ_three] using congrFun hval 2
      intro j; fin_cases j <;> simp [h0, h2]
    change 2 ≤ Module.finrank ℝ (LinearMap.range G.mulVecLin)
    simpa using hLI.fintype_card_le_finrank
  have hRank : G.rank = 2 := le_antisymm hRankLe hRankGe
  refine ⟨hRank, hI, hTrace, by norm_num, fun hImp ↦ ?_⟩
  have hBnd := (trace_le_sub_rank_of_isImplementableQuery hI hImp).1
  rw [hTrace, hRank] at hBnd; norm_num at hBnd

end RecourseAndQueries

/-! ### 3. Main privacy & composition theorems (Theorems 2–5) and post-processing sharpness -/

section PrivacyAndComposition

private lemma measurable_mulVec {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    Measurable fun v : Fin c → ℝ ↦ M *ᵥ v :=
  (Matrix.mulVecLin M).continuous_of_finiteDimensional.measurable

private lemma piqReleaseMeasure_eq_map_laplacePiMeasure {ell n : ℕ}
    {I : Matrix (Fin n) (Fin n) ℝ} (hI : IsDiagSelector I)
    (zTilde : (Fin ell → ℝ) → (Fin n → ℝ)) (Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ) {d : Fin ell → ℝ} (hZ : Z d ∈ IdentityRecourseSet I) :
    piqReleaseMeasure I zTilde Z (piqLaplaceNoise n b) d =
      (InformationTheory.laplacePiMeasure (I *ᵥ zTilde d) b).map (fun y ↦ I *ᵥ y) := by
  rw [← laplacePiMeasure_eq_map_piqLaplaceNoise,
    Measure.map_map (measurable_mulVec I) (by fun_prop), piqReleaseMeasure_def]
  congr 1; funext ξ; dsimp only [Function.comp_apply]
  rw [((mul_eq_self_of_mem_identityRecourseSet hI hZ).2 (zTilde d) ξ).1,
    mulVec_add, mulVec_mulVec, mul_self_of_isDiagSelector hI]

/-- Theorem 2 (`\label{th:identity_query}`, `arxiv.tex:463-469, 932-1022`): Algorithm 1 (PIQ)
with query-level $\ell_1$-sensitivity $\Delta$ is pure $\varepsilon$-differentially private under
both `piqLaplaceNoise` and `piqMaskedLaplaceNoise`. -/
theorem isPureAlphaDPOn_piqReleaseMeasure {ell n : ℕ} {α Δ ε : ℝ}
    {D : Set (Fin ell → ℝ)} {I : Matrix (Fin n) (Fin n) ℝ} (hI : IsDiagSelector I)
    {zTilde : (Fin ell → ℝ) → (Fin n → ℝ)} {Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hZ : ∀ d ∈ D, Z d ∈ IdentityRecourseSet I)
    (hSens : HasL1Sensitivity α D (fun d ↦ I *ᵥ zTilde d) Δ) :
    IsPureAlphaDPOn α D (piqReleaseMeasure I zTilde Z (piqLaplaceNoise n (Δ / ε))) ε ∧
      IsPureAlphaDPOn α D (piqReleaseMeasure I zTilde Z (piqMaskedLaplaceNoise I (Δ / ε))) ε := by
  have hLap := isPureAlphaDPOn_laplacePiMeasure hΔ hε hSens
  have hFull :
      IsPureAlphaDPOn α D (piqReleaseMeasure I zTilde Z (piqLaplaceNoise n (Δ / ε))) ε := by
    rw [isPureAlphaDPOn_iff, isAlphaDPOn_iff] at hLap ⊢
    intro d hd d' hd' hAdj
    rw [piqReleaseMeasure_eq_map_laplacePiMeasure hI zTilde Z _ (hZ d hd),
      piqReleaseMeasure_eq_map_laplacePiMeasure hI zTilde Z _ (hZ d' hd')]
    exact (hLap d hd d' hd' hAdj).map (measurable_mulVec I)
  refine ⟨hFull, isPureAlphaDPOn_iff.mpr <| isAlphaDPOn_iff.mpr fun d hd d' hd' hAdj ↦ ?_⟩
  rw [← piqReleaseMeasure_piqLaplaceNoise_eq_masked (div_pos hΔ hε) hI zTilde Z d (hZ d hd),
    ← piqReleaseMeasure_piqLaplaceNoise_eq_masked (div_pos hΔ hε) hI zTilde Z d' (hZ d' hd')]
  exact (isPureAlphaDPOn_iff.mp hFull |> isAlphaDPOn_iff.mp) d hd d' hd' hAdj

/-- Theorem 2 under full-solution $\ell_1$-sensitivity `HasL1Sensitivity α D zTilde Δ`. -/
theorem isPureAlphaDPOn_piqReleaseMeasure_of_solution_sensitivity {ell n : ℕ} {α Δ ε : ℝ}
    {D : Set (Fin ell → ℝ)} {I : Matrix (Fin n) (Fin n) ℝ} (hI : IsDiagSelector I)
    {zTilde : (Fin ell → ℝ) → (Fin n → ℝ)} {Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hZ : ∀ d ∈ D, Z d ∈ IdentityRecourseSet I)
    (hSens : HasL1Sensitivity α D zTilde Δ) :
    IsPureAlphaDPOn α D (piqReleaseMeasure I zTilde Z (piqLaplaceNoise n (Δ / ε))) ε ∧
      IsPureAlphaDPOn α D (piqReleaseMeasure I zTilde Z (piqMaskedLaplaceNoise I (Δ / ε))) ε := by
  refine isPureAlphaDPOn_piqReleaseMeasure hI hΔ hε hZ (hasL1Sensitivity_iff.mpr fun d hd d' hd' h ↦
    ?_)
  rw [← mulVec_sub]
  exact (l1VecNorm_mulVec_le_of_isDiagSelector hI _).trans ((hasL1Sensitivity_iff.mp hSens) d hd d'
    hd' h)

/-- Probabilistic feasibility certificate (`arxiv.tex:460`): any chance-constrained feasible pair
$(\tilde{z}, Z)$ satisfies $A(\tilde{z} + Z \xi) \le b \wedge G(\tilde{z} + Z \xi) = d$ with
probability at least $1 - \eta$. -/
theorem measureReal_isAffineFeasible_ge_of_isChanceConstrainedFeasible {m ell n p : ℕ}
    {P : BaseProblem m ell n} {d : Fin ell → ℝ} {Q : Set (Matrix (Fin n) (Fin p) ℝ)}
    {Pξ : Measure (Fin p → ℝ)} {η : ℝ} {zTilde : Fin n → ℝ} {Z : Matrix (Fin n) (Fin p) ℝ}
    (hFeas : IsChanceConstrainedFeasible P d Q Pξ η zTilde Z) :
    1 - η ≤ Pξ.real {ξ | P.IsAffineFeasible d (affineRecourse zTilde Z ξ)} := by
  rcases isChanceConstrainedFeasible_iff.mp hFeas with ⟨_, hJCC, hAE⟩
  rw [ChanceConstrained.isMeasureJCCFeasible_iff] at hJCC
  have hEv : ChanceConstrained.jointSatisfiedEvent
      (affineInequalityConstraint P.ineqMat P.ineqRhs) (zTilde, Z) =ᵐ[Pξ]
      {ξ | P.IsAffineFeasible d (affineRecourse zTilde Z ξ)} :=
    hAE.mono fun ξ hEq ↦
      (ChanceConstrained.mem_jointSatisfiedEvent_iff.trans
        (jointSatisfied_affineInequalityConstraint_iff _ _ _ _ _)).trans
        ⟨fun hIn ↦ P.isAffineFeasible_iff.mpr ⟨hIn, hEq⟩,
          fun hAf ↦ (P.isAffineFeasible_iff.mp hAf).1⟩
  rwa [measureReal_congr hEv] at hJCC

/-- Theorem 3 (`\label{th:affine_transofrmation_query}`, `arxiv.tex:475-481, 1024-1052`):
Algorithm 2 (PSQ) with query-level $\ell_1$-sensitivity $\Delta$ is pure
$\varepsilon$-differentially private. -/
theorem isPureAlphaDPOn_psqReleaseMeasure {ell n p : ℕ} {α Δ ε : ℝ}
    {D : Set (Fin ell → ℝ)} {S : Matrix (Fin p) (Fin n) ℝ}
    {zTilde : (Fin ell → ℝ) → (Fin n → ℝ)} {Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hZ : ∀ d ∈ D, Z d ∈ SumRecourseSet S)
    (hSens : HasL1Sensitivity α D (fun d ↦ S *ᵥ zTilde d) Δ) :
    IsPureAlphaDPOn α D (psqReleaseMeasure S zTilde Z (piqLaplaceNoise p (Δ / ε))) ε := by
  have hLap := isPureAlphaDPOn_laplacePiMeasure hΔ hε hSens
  have hRep : ∀ d ∈ D, psqReleaseMeasure S zTilde Z (piqLaplaceNoise p (Δ / ε)) d =
      InformationTheory.laplacePiMeasure (S *ᵥ zTilde d) (Δ / ε) := fun d hd ↦ by
    rw [psqReleaseMeasure_def]
    simp_rw [mulVec_affineRecourse_of_mem_sumRecourseSet (hZ d hd) (zTilde d)]
    exact laplacePiMeasure_eq_map_piqLaplaceNoise (S *ᵥ zTilde d) (Δ / ε)
  rw [isPureAlphaDPOn_iff, isAlphaDPOn_iff] at hLap ⊢
  intro d hd d' hd' hAdj; rw [hRep d hd, hRep d' hd']; exact hLap d hd d' hd' hAdj

/-- Theorem 3 under `IsDisjointSumMatrix S` and full-solution $\ell_1$-sensitivity. -/
theorem isPureAlphaDPOn_psqReleaseMeasure_of_isDisjointSumMatrix {ell n p : ℕ} {α Δ ε : ℝ}
    {D : Set (Fin ell → ℝ)} {S : Matrix (Fin p) (Fin n) ℝ} (hS : IsDisjointSumMatrix S)
    {zTilde : (Fin ell → ℝ) → (Fin n → ℝ)} {Z : (Fin ell → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hZ : ∀ d ∈ D, Z d ∈ SumRecourseSet S)
    (hSens : HasL1Sensitivity α D zTilde Δ) :
    IsPureAlphaDPOn α D (psqReleaseMeasure S zTilde Z (piqLaplaceNoise p (Δ / ε))) ε :=
  isPureAlphaDPOn_psqReleaseMeasure hΔ hε hZ
    (hasL1Sensitivity_mulVec_of_isDisjointSumMatrix hS hSens)

/-- Post-processing immunity (`arxiv.tex:532`): measurable data-independent maps preserve
`IsAlphaDPOn`, including public feasibility checks $(y, \mathbf{1}_{A_{\mathrm{rel}} y \le b})$. -/
theorem isAlphaDPOn_postProcess {ι Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {α ε δ : ℝ} {D : Set (ι → ℝ)} {M : (ι → ℝ) → Measure Y}
    (hDP : IsAlphaDPOn α D M ε δ) {g : Y → W} (hg : Measurable g) :
    IsAlphaDPOn α D (fun d ↦ (M d).map g) ε δ :=
  isAlphaDPOn_iff.mpr fun d hd d' hd' hAdj ↦ ((isAlphaDPOn_iff.mp hDP) d hd d' hd' hAdj).map hg

/-- Appending the Boolean feasibility certificate of any public constraint
$A_{\mathrm{rel}} y \le b$ on the released query output preserves `IsAlphaDPOn`. -/
theorem isAlphaDPOn_with_public_feasibility_bit {ι : Type*} {m q : ℕ} {α ε δ : ℝ}
    {D : Set (ι → ℝ)} {M : (ι → ℝ) → Measure (Fin q → ℝ)} (hDP : IsAlphaDPOn α D M ε δ)
    (A_rel : Matrix (Fin m) (Fin q) ℝ) (b : Fin m → ℝ)
    [DecidablePred fun y : Fin q → ℝ ↦ A_rel *ᵥ y ≤ b] :
    IsAlphaDPOn α D (fun d ↦ (M d).map fun y ↦ (y, decide (A_rel *ᵥ y ≤ b))) ε δ := by
  classical
  have hM : MeasurableSet {y : Fin q → ℝ | A_rel *ᵥ y ≤ b} := by
    rw [show {y : Fin q → ℝ | A_rel *ᵥ y ≤ b} = ⋂ i : Fin m, {y | (A_rel *ᵥ y) i ≤ b i} by
      ext y; simp [Pi.le_def]]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le ((measurable_pi_apply i).comp (measurable_mulVec A_rel)) measurable_const
  refine isAlphaDPOn_postProcess hDP (measurable_id.prodMk ?_)
  have hDec : (fun y : Fin q → ℝ ↦ decide (A_rel *ᵥ y ≤ b)) =
      fun y ↦ if y ∈ {y : Fin q → ℝ | A_rel *ᵥ y ≤ b} then true else false := by
    ext y; by_cases hy : A_rel *ᵥ y ≤ b <;> simp [hy]
  rw [hDec]; exact Measurable.ite hM measurable_const measurable_const


end PrivacyAndComposition

end Papers.arxiv_2006_12338
