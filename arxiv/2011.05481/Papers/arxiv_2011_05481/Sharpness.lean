module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, "Balanced flows for
   transshipment problems", arXiv:2011.05481v1, https://arxiv.org/abs/2011.05481v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05481.BalancedFlow

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Benchmarks, Counterexamples, and Sharp Perturbation Repair

This module provides concrete multi-vertex transshipment benchmarks, compiling counterexamples for
the three statement and proof-step discrepancies documented in `README.md` (`## Formalization
Notes`) for Vladimir Gurvich, *Balanced flows for transshipment problems* (`arXiv:2011.05481v1`),
a concrete symmetric digraph witness, and sharp `ε`-perturbation theorems for critical-cut
selection via the two-pole min-cut.

## Main declarations

* `Papers.arxiv_2011_05481.corollary_1_counterexample_nonclosed_fin2`,
  `Papers.arxiv_2011_05481.corollary_1_counterexample_empty_fin2`: counterexamples on `Fin 2 → ℝ`
  showing that closedness and nonemptiness cannot be omitted from lexmin-minimizer existence.
* `Papers.arxiv_2011_05481.BenchmarkHom`, `benchmarkDemand`, `benchmarkCap`, `benchmarkProblem`,
  `benchmarkCutZero`, `benchmarkCutZeroOne`, `benchmarkBalancedFlow`, `benchmarkCirculatingFlow`,
  `benchmarkProblem_joint_nonvacuity`: 3-vertex intended-domain benchmark verifying joint
  satisfiability of all network hypotheses, `minmaxRatio = 7 / 60`, and `balancedFlow`.
* `Papers.arxiv_2011_05481.counterexample_cutFlow_ne_cutDeficiency`,
  `Papers.arxiv_2011_05481.counterexample_perturbation_one_div_M`: counterexamples on
  `benchmarkProblem` for reverse cut flow (`x_C = 11 ≠ 10 = d_C`) and non-critical two-pole min-cut
  selection at `z = r^0 - 1 / M`.
* `Papers.arxiv_2011_05481.SymmetricBenchmarkHom`, `symmetricBenchmarkCap`,
  `exists_symmetricDigraph_fin3`: 3-vertex symmetric digraph witness and cut-reversal invariance.
* `Papers.arxiv_2011_05481.twoPoleMinCut_isCriticalCut_of_sub_eps`,
  `Papers.arxiv_2011_05481.exists_eps_twoPoleMinCut_isCriticalCut`,
  `Papers.arxiv_2011_05481.twoPoleMinCut_isCriticalCut_of_int`: sharp `z = r^0 - ε` critical-cut
  selection theorems, including `ε = 1 / (∑_e λ_e)^2` for integer data.

## Source correspondence

* Section 1 (`main.tex` lines 302–305) of `arXiv:2011.05481v1`: sharpness of `K.Nonempty` and
  `IsClosed K` in `corollary_1_unique_lexmin`.
* Section 4 (`main.tex` lines 738–739, 756–764, and 828) of `arXiv:2011.05481v1`: reverse cut flow,
  failure of `z = r^0 - 1 / M`, and repaired `z = r^0 - ε` critical-cut selection.
* Section 5 (`main.tex` lines 854–869) of `arXiv:2011.05481v1`: symmetric digraph witness.
-/

public section

namespace Papers.arxiv_2011_05481

open Finset

/-! ### Counterexamples for Lexmin Minimizer Existence on Non-Closed or Empty Convex Sets -/

section LexminCounterexamples

/-- On the nonempty open convex box `(1, 2) × (1, 2) ⊆ ℝ_{\ge 0}^2` with positive weights
`![1, 2]`, every feasible point is strictly dominated coordinatewise by a feasible point closer to
`(1, 1)`, so no lexmin minimizer exists. -/
theorem corollary_1_counterexample_nonclosed_fin2 :
    let lam : Fin 2 → ℝ := ![1, 2]
    let K : Set (Fin 2 → ℝ) := {x | 1 < x 0 ∧ x 0 < 2 ∧ 1 < x 1 ∧ x 1 < 2}
    (∀ i, 0 < lam i) ∧ K.Nonempty ∧ Convex ℝ K ∧ (∀ x ∈ K, ∀ i, 0 ≤ x i) ∧
      ¬ ∃ xStar : Fin 2 → ℝ, PaperLib.Optimization.IsLexminMin lam K xStar := by
  intro lam K
  have hK_pi : K = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (1 : ℝ) 2 := by
    ext x
    simp [K, Set.mem_pi, Fin.forall_fin_two, and_assoc]
  refine ⟨?_, ⟨![3 / 2, 3 / 2], by norm_num [K]⟩, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [lam]
  · rw [hK_pi]
    exact convex_pi fun _ _ ↦ convex_Ioo 1 2
  · intro x hx
    rw [Fin.forall_fin_two]
    exact ⟨by linarith [hx.1], by linarith [hx.2.2.1]⟩
  · rintro ⟨x, hx⟩
    have hxK := hx.mem
    let y : Fin 2 → ℝ := ![(1 + x 0) / 2, (1 + x 1) / 2]
    have hyK : y ∈ K := by
      simp only [K, y, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith [hxK.1], by linarith [hxK.2.1],
        by linarith [hxK.2.2.1], by linarith [hxK.2.2.2]⟩
    have hne : y ≠ x := by
      intro heq
      have h0 := congrFun heq 0
      simp only [y, Matrix.cons_val_zero] at h0
      linarith [hxK.1]
    obtain ⟨z, hlt, _⟩ := hx.lexminLt_of_ne hyK hne
    have hratio_lt : ∀ i : Fin 2,
        Optimization.ratioVec lam y i < Optimization.ratioVec lam x i := by
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · norm_num [Optimization.ratioVec_apply, lam, y]
        linarith [hxK.1]
      · norm_num [Optimization.ratioVec_apply, lam, y]
        linarith [hxK.2.2.1]
    have hle : Optimization.levelSetSize lam y z ≤ Optimization.levelSetSize lam x z := by
      rw [Optimization.levelSetSize_def, Optimization.levelSetSize_def]
      refine Finset.card_le_card fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.trans (hratio_lt i).le⟩
    exact not_lt_of_ge hle hlt

/-- The empty subset of `Fin 2 → ℝ` is closed, convex, and vacuously contained in the nonnegative
orthant, yet admits no lexmin minimizer under positive weights `![1, 2]`. -/
theorem corollary_1_counterexample_empty_fin2 :
    let lam : Fin 2 → ℝ := ![1, 2]
    let K : Set (Fin 2 → ℝ) := ∅
    (∀ i, 0 < lam i) ∧ IsClosed K ∧ Convex ℝ K ∧ (∀ x ∈ K, ∀ i, 0 ≤ x i) ∧
      ¬ ∃ xStar : Fin 2 → ℝ, PaperLib.Optimization.IsLexminMin lam K xStar := by
  intro lam K
  refine ⟨?_, isClosed_empty, convex_empty, fun _ hx ↦ hx.elim, ?_⟩
  · intro i
    fin_cases i <;> norm_num [lam]
  · rintro ⟨_, hx⟩
    exact hx.mem

end LexminCounterexamples

/-! ### Concrete 3-Vertex Transshipment Benchmark and Counterexamples -/

section Benchmark

/-- Directed arrow family on `Fin 3` with four arcs `(0, 1)`, `(0, 2)`, `(1, 0)`, and `(2, 0)`. -/
abbrev BenchmarkHom (u v : Fin 3) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0))

/-- Balanced vertex demands `(10, -3, -7)` on `Fin 3`. -/
noncomputable def benchmarkDemand : Fin 3 → ℝ :=
  ![10, -3, -7]

/-- Positive arc capacities on `BenchmarkHom`: `27` on `(0, 1)`, `60` on `(0, 2)`, and `1` on the
reverse arcs `(1, 0)` and `(2, 0)`. -/
noncomputable def benchmarkCap : TauCeti.Assignment BenchmarkHom ℝ :=
  fun u v _ ↦ if u = 0 ∧ v = 1 then 27 else if u = 0 ∧ v = 2 then 60 else 1

/-- Concrete 3-vertex transshipment problem `(Fin 3, BenchmarkHom, benchmarkDemand,
benchmarkCap)`. -/
noncomputable def benchmarkProblem : TransshipmentProblem (Fin 3) BenchmarkHom where
  demand := benchmarkDemand
  cap := benchmarkCap
  sum_demand_eq_zero := by
    rw [Fin.sum_univ_three]
    norm_num [benchmarkDemand]
  cap_pos e := by
    dsimp only [benchmarkCap]
    split_ifs <;> norm_num

/-- Proper cut `({0}, {1, 2})` of `Fin 3`. -/
def benchmarkCutZero : ProperCut (Fin 3) :=
  ProperCut.ofMemNotMem (by decide : (0 : Fin 3) ≠ 1)

/-- Proper cut `({0, 1}, {2})` of `Fin 3`, which is the unique critical cut of
`benchmarkProblem`. -/
def benchmarkCutZeroOne : ProperCut (Fin 3) where
  left := {0, 1}
  left_nonempty := ⟨0, by simp⟩
  right_nonempty := ⟨2, by decide⟩

/-- The unique balanced flow of `benchmarkProblem`, sending `3` along `(0, 1)`, `7` along `(0, 2)`,
and `0` along reverse arcs. -/
noncomputable def benchmarkBalancedFlow : TauCeti.Assignment BenchmarkHom ℝ :=
  fun u v _ ↦ if u = 0 ∧ v = 1 then 3 else if u = 0 ∧ v = 2 then 7 else 0

/-- A weakly feasible flow for `benchmarkProblem` that sends an extra unit around the `0 ↔ 1`
two-cycle (`4` on `(0, 1)`, `7` on `(0, 2)`, `1` on `(1, 0)`, and `0` on `(2, 0)`). -/
noncomputable def benchmarkCirculatingFlow : TauCeti.Assignment BenchmarkHom ℝ :=
  fun u v _ ↦
    if u = 0 ∧ v = 1 then 4
    else if u = 0 ∧ v = 2 then 7
    else if u = 1 ∧ v = 0 then 1
    else 0

private def arc01 : BenchmarkHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
private def arc02 : BenchmarkHom 0 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
private def arc10 : BenchmarkHom 1 0 := ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
private def arc20 : BenchmarkHom 2 0 := ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private lemma benchmarkCutZero_left : benchmarkCutZero.left = {0} :=
  ProperCut.ofMemNotMem_left _

private lemma sum_subsingleton {α : Type*} [Fintype α] [Subsingleton α] (a : α) (g : α → ℝ) :
    ∑ e : α, g e = g a := by
  have huniv : (Finset.univ : Finset α) = {a} := by
    ext e
    simp [Subsingleton.elim e a]
  rw [huniv, Finset.sum_singleton]

private lemma sum_benchmarkHom_empty {u v : Fin 3}
    (h : ¬ ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0)))
    (g : BenchmarkHom u v → ℝ) :
    ∑ e : BenchmarkHom u v, g e = 0 :=
  Finset.sum_eq_zero fun e _ ↦ (h e.down).elim

private lemma arrowSum_benchmarkHom (f : TauCeti.Assignment BenchmarkHom ℝ)
    (A B : Finset (Fin 3)) :
    TauCeti.arrowSum f A B =
      (if (0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∈ B then f arc01 else 0) +
      (if (0 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ B then f arc02 else 0) +
      (if (1 : Fin 3) ∈ A ∧ (0 : Fin 3) ∈ B then f arc10 else 0) +
      (if (2 : Fin 3) ∈ A ∧ (0 : Fin 3) ∈ B then f arc20 else 0) := by
  rw [TauCeti.arrowSum_def]
  have houter : (∑ u ∈ A, ∑ v ∈ B, ∑ e : BenchmarkHom u v, f e) =
      ∑ u : Fin 3, if u ∈ A then
        (∑ v : Fin 3, if v ∈ B then ∑ e : BenchmarkHom u v, f e else 0) else 0 := by
    rw [← Finset.sum_filter]
    have hA : Finset.univ.filter (fun u ↦ u ∈ A) = A := by ext; simp
    rw [hA]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    have hB : Finset.univ.filter (fun v ↦ v ∈ B) = B := by ext; simp
    rw [hB]
  rw [houter, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  rw [sum_benchmarkHom_empty (by decide), sum_subsingleton arc01, sum_subsingleton arc02,
    sum_subsingleton arc10, sum_benchmarkHom_empty (by decide), sum_benchmarkHom_empty (by decide),
    sum_subsingleton arc20, sum_benchmarkHom_empty (by decide), sum_benchmarkHom_empty (by decide)]
  by_cases h0A : (0 : Fin 3) ∈ A <;> by_cases h1A : (1 : Fin 3) ∈ A <;>
    by_cases h2A : (2 : Fin 3) ∈ A <;> by_cases h0B : (0 : Fin 3) ∈ B <;>
    by_cases h1B : (1 : Fin 3) ∈ B <;> by_cases h2B : (2 : Fin 3) ∈ B <;>
    simp [h0A, h1A, h2A, h0B, h1B, h2B]

private lemma excessAt_benchmarkHom_0 (x : TauCeti.Assignment BenchmarkHom ℝ) :
    TauCeti.excessAt x 0 = (x arc10 + x arc20) - (x arc01 + x arc02) := by
  rw [TauCeti.excessAt_def, Fin.sum_univ_three, Fin.sum_univ_three,
    sum_benchmarkHom_empty (by decide), sum_subsingleton arc10, sum_subsingleton arc20,
    sum_subsingleton arc01, sum_subsingleton arc02]
  ring

private lemma excessAt_benchmarkHom_1 (x : TauCeti.Assignment BenchmarkHom ℝ) :
    TauCeti.excessAt x 1 = x arc01 - x arc10 := by
  rw [TauCeti.excessAt_def, Fin.sum_univ_three, Fin.sum_univ_three,
    sum_subsingleton arc01, sum_benchmarkHom_empty (by decide), sum_benchmarkHom_empty (by decide),
    sum_subsingleton arc10, sum_benchmarkHom_empty (by decide)]
  ring

private lemma excessAt_benchmarkHom_2 (x : TauCeti.Assignment BenchmarkHom ℝ) :
    TauCeti.excessAt x 2 = x arc02 - x arc20 := by
  rw [TauCeti.excessAt_def, Fin.sum_univ_three, Fin.sum_univ_three,
    sum_subsingleton arc02, sum_benchmarkHom_empty (by decide), sum_benchmarkHom_empty (by decide),
    sum_subsingleton arc20, sum_benchmarkHom_empty (by decide)]
  ring

private lemma sum_fin3_subset (d : Fin 3 → ℝ) (A : Finset (Fin 3)) :
    ∑ v ∈ A, d v = (if (0 : Fin 3) ∈ A then d 0 else 0) +
      (if (1 : Fin 3) ∈ A then d 1 else 0) + (if (2 : Fin 3) ∈ A then d 2 else 0) := by
  have hA : A = Finset.univ.filter (fun v ↦ v ∈ A) := by ext; simp
  conv_lhs => rw [hA]
  rw [Finset.sum_filter, Fin.sum_univ_three]

private lemma finset_fin3_cases (U : Finset (Fin 3)) :
    U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {2} ∨
      U = {0, 1} ∨ U = {0, 2} ∨ U = {1, 2} ∨ U = Finset.univ := by
  revert U; decide

private lemma properCut_fin3_cases (C : ProperCut (Fin 3)) :
    C.left = {0} ∨ C.left = {1} ∨ C.left = {2} ∨
      C.left = {0, 1} ∨ C.left = {0, 2} ∨ C.left = {1, 2} := by
  rcases finset_fin3_cases C.left with h | h | h | h | h | h | h | h
  · obtain ⟨x, hx⟩ := C.left_nonempty; exact (Finset.notMem_empty x (h ▸ hx)).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · obtain ⟨x, hx⟩ := C.right_nonempty; rw [h] at hx; simp at hx

private lemma totalSupply_benchmarkDemand : totalSupply benchmarkDemand = 10 := by
  rw [totalSupply_eq_sum_max, Fin.sum_univ_three]; norm_num [benchmarkDemand]

private lemma lexminLt_of_le_of_ne {ι : Type*} [Fintype ι] {lam u v : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) (hle : ∀ i, u i ≤ v i) (hne : u ≠ v) :
    Optimization.LexminLt lam u v := by
  have hlev_le : ∀ z : ℝ,
      Optimization.levelSetSize lam u z ≤ Optimization.levelSetSize lam v z := fun z ↦ by
    rw [Optimization.levelSetSize_def, Optimization.levelSetSize_def]
    refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans (div_le_div_of_nonneg_right (hle i) (hlam i).le)⟩
  rcases Optimization.exists_eq_or_lexminLt lam u v with heq | hlt | ⟨z, hgt_z, _⟩
  · exfalso
    obtain ⟨σ, hσ⟩ := (Optimization.levelSetSize_eq_iff_exists_perm lam u v).1 heq
    have hsum_eq : ∑ i : ι, Optimization.ratioVec lam u i =
        ∑ i : ι, Optimization.ratioVec lam v i := by
      have hcongr : ∑ i : ι, Optimization.ratioVec lam u i =
          ∑ i : ι, Optimization.ratioVec lam v (σ i) :=
        Finset.sum_congr rfl fun i _ ↦ congrFun hσ i
      rw [hcongr, Equiv.sum_comp σ (Optimization.ratioVec lam v)]
    have hdiff_zero :
        ∑ i : ι, (Optimization.ratioVec lam v i - Optimization.ratioVec lam u i) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hall_eq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      sub_nonneg.2 (div_le_div_of_nonneg_right (hle i) (hlam i).le)).1 hdiff_zero
    refine hne (Optimization.ratioVec_injective_of_pos hlam (funext fun i ↦ ?_))
    have hi := hall_eq i (Finset.mem_univ i)
    simp only [Optimization.ratioVec_apply] at hi ⊢
    linarith
  · exact hlt
  · exact (not_lt_of_ge (hlev_le z) hgt_z).elim

private lemma cutCapacity_benchmarkCap_pos (C : ProperCut (Fin 3)) :
    0 < cutCapacity benchmarkCap C := by
  rw [cutCapacity_def, ProperCut.right_def, arrowSum_benchmarkHom]
  rcases properCut_fin3_cases C with h | h | h | h | h | h <;>
    rw [h] <;> norm_num [benchmarkCap]

private lemma cutRatio_benchmarkCutZeroOne :
    cutRatio benchmarkDemand benchmarkCap benchmarkCutZeroOne = 7 / 60 := by
  rw [cutRatio_def, cutDeficiency_def, sum_fin3_subset, cutCapacity_def, ProperCut.right_def,
    arrowSum_benchmarkHom]
  have hl : benchmarkCutZeroOne.left = {0, 1} := rfl
  rw [hl]; norm_num [benchmarkDemand, benchmarkCap]

private lemma cutRatio_benchmarkProblem_le (C : ProperCut (Fin 3)) :
    cutRatio benchmarkDemand benchmarkCap C ≤ 7 / 60 := by
  rw [cutRatio_def, cutDeficiency_def, sum_fin3_subset, cutCapacity_def, ProperCut.right_def,
    arrowSum_benchmarkHom]
  rcases properCut_fin3_cases C with h | h | h | h | h | h <;>
    rw [h] <;> norm_num [benchmarkDemand, benchmarkCap]

private lemma benchmarkBalancedFlow_isWeaklyFeasible :
    IsWeaklyFeasible benchmarkDemand benchmarkBalancedFlow := by
  refine (isWeaklyFeasible_iff _ _).2 ⟨fun u v _ ↦ ?_, fun v ↦ ?_⟩
  · dsimp only [benchmarkBalancedFlow]; split_ifs <;> norm_num
  · rcases (show v = 0 ∨ v = 1 ∨ v = 2 by revert v; decide) with rfl | rfl | rfl
    · rw [excessAt_benchmarkHom_0]
      norm_num [benchmarkBalancedFlow, benchmarkDemand, arc01, arc02, arc10, arc20]
    · rw [excessAt_benchmarkHom_1]
      norm_num [benchmarkBalancedFlow, benchmarkDemand, arc01, arc10]
    · rw [excessAt_benchmarkHom_2]
      norm_num [benchmarkBalancedFlow, benchmarkDemand, arc02, arc20]

/-- Joint non-vacuity and exact evaluation on `benchmarkProblem`: the 3-vertex network has a
non-loop arc, no fatal cuts, weak solvability, critical cut `benchmarkCutZeroOne`, minimax ratio
`7 / 60`, and constructive `balancedFlow` equal to `benchmarkBalancedFlow`. -/
theorem benchmarkProblem_joint_nonvacuity :
    HasNonLoopArc BenchmarkHom ∧
      (∀ C : ProperCut (Fin 3), ¬ IsFatalCut benchmarkProblem.demand benchmarkProblem.cap C) ∧
      (∃ x : TauCeti.Assignment BenchmarkHom ℝ, IsWeaklyFeasible benchmarkProblem.demand x) ∧
      IsCriticalCut benchmarkProblem.demand benchmarkProblem.cap benchmarkCutZeroOne ∧
      minmaxRatio benchmarkProblem.demand benchmarkProblem.cap = 7 / 60 ∧
      balancedFlow benchmarkProblem = benchmarkBalancedFlow := by
  have harc : HasNonLoopArc BenchmarkHom := (hasNonLoopArc_iff _).2 ⟨0, 1, by decide, ⟨arc01⟩⟩
  have hno : ∀ C : ProperCut (Fin 3),
      ¬ IsFatalCut benchmarkProblem.demand benchmarkProblem.cap C :=
    fun C hfat ↦ (cutCapacity_benchmarkCap_pos C).ne' ((isFatalCut_iff _ _ _).1 hfat).2
  have hcrit : IsCriticalCut benchmarkProblem.demand benchmarkProblem.cap benchmarkCutZeroOne :=
    (isCriticalCut_iff _ _ _).2 ⟨cutCapacity_benchmarkCap_pos benchmarkCutZeroOne, fun C' _ ↦ by
      dsimp only [benchmarkProblem]
      rw [cutRatio_benchmarkCutZeroOne]
      exact cutRatio_benchmarkProblem_le C'⟩
  have hr0 : minmaxRatio benchmarkProblem.demand benchmarkProblem.cap = 7 / 60 := by
    have hcor := corollary_4_2_criticalCut_eq_minmaxRatio benchmarkProblem.sum_demand_eq_zero
      benchmarkProblem.cap_pos hno hcrit
    have h1 : cutRatio benchmarkProblem.demand benchmarkProblem.cap benchmarkCutZeroOne = 7 / 60 :=
      cutRatio_benchmarkCutZeroOne
    linarith [hcor.1, hcor.2]
  have hbal : balancedFlow benchmarkProblem = benchmarkBalancedFlow := by
    refine balancedFlow_eq_of_isLexminMin benchmarkProblem ?_
    refine (isLexminMin_weaklyFeasibleSet_iff _ _).2
      ⟨benchmarkBalancedFlow_isWeaklyFeasible, fun y hy_mem hy_ne ↦ ?_⟩
    have hy1 : y arc01 - y arc10 = 3 := by
      have h := hy_mem.excessAt_eq 1
      rw [excessAt_benchmarkHom_1] at h; norm_num [benchmarkProblem, benchmarkDemand] at h; linarith
    have hy2 : y arc02 - y arc20 = 7 := by
      have h := hy_mem.excessAt_eq 2
      rw [excessAt_benchmarkHom_2] at h; norm_num [benchmarkProblem, benchmarkDemand] at h; linarith
    have hy10 : (0 : ℝ) ≤ y arc10 := hy_mem.nonneg 1 0 arc10
    have hy20 : (0 : ℝ) ≤ y arc20 := hy_mem.nonneg 2 0 arc20
    rw [flowLexminLt_iff]
    refine lexminLt_of_le_of_ne
      (fun ⟨_, _, e⟩ ↦ by rw [flowToVec_apply]; exact benchmarkProblem.cap_pos e)
      (fun ⟨_, _, e⟩ ↦ ?_) (fun heq ↦ hy_ne (flowToVec_injective heq.symm))
    rw [flowToVec_apply, flowToVec_apply]
    rcases e.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Subsingleton.elim e arc01]; norm_num [benchmarkBalancedFlow]; linarith
    · rw [Subsingleton.elim e arc02]; norm_num [benchmarkBalancedFlow]; linarith
    · rw [Subsingleton.elim e arc10]; norm_num [benchmarkBalancedFlow]; exact hy10
    · rw [Subsingleton.elim e arc20]; norm_num [benchmarkBalancedFlow]; exact hy20
  exact ⟨harc, hno, ⟨benchmarkBalancedFlow, benchmarkBalancedFlow_isWeaklyFeasible⟩,
    hcrit, hr0, hbal⟩

/-- On `benchmarkProblem`, `benchmarkCirculatingFlow` is weakly feasible yet sends forward cut flow
`11` across `benchmarkCutZero` (`left = {0}`), strictly exceeding its cut deficiency `10`. -/
theorem counterexample_cutFlow_ne_cutDeficiency :
    IsWeaklyFeasible benchmarkProblem.demand benchmarkCirculatingFlow ∧
      cutFlow benchmarkCirculatingFlow benchmarkCutZero = 11 ∧
      cutDeficiency benchmarkProblem.demand benchmarkCutZero = 10 ∧
      cutFlow benchmarkCirculatingFlow benchmarkCutZero ≠
        cutDeficiency benchmarkProblem.demand benchmarkCutZero := by
  have hwf : IsWeaklyFeasible benchmarkProblem.demand benchmarkCirculatingFlow := by
    refine (isWeaklyFeasible_iff _ _).2 ⟨fun u v _ ↦ ?_, fun v ↦ ?_⟩
    · dsimp only [benchmarkCirculatingFlow]; split_ifs <;> norm_num
    · rcases (show v = 0 ∨ v = 1 ∨ v = 2 by revert v; decide) with rfl | rfl | rfl
      · rw [excessAt_benchmarkHom_0]
        norm_num [benchmarkCirculatingFlow, benchmarkProblem, benchmarkDemand,
          arc01, arc02, arc10, arc20]
      · rw [excessAt_benchmarkHom_1]
        norm_num [benchmarkCirculatingFlow, benchmarkProblem, benchmarkDemand, arc01, arc10]
      · rw [excessAt_benchmarkHom_2]
        norm_num [benchmarkCirculatingFlow, benchmarkProblem, benchmarkDemand, arc02, arc20]
  have hflow : cutFlow benchmarkCirculatingFlow benchmarkCutZero = 11 := by
    rw [cutFlow_def, ProperCut.right_def, arrowSum_benchmarkHom, benchmarkCutZero_left]
    norm_num [benchmarkCirculatingFlow, arc01, arc02, arc10, arc20]
  have hdef : cutDeficiency benchmarkProblem.demand benchmarkCutZero = 10 := by
    rw [cutDeficiency_def, sum_fin3_subset, benchmarkCutZero_left]
    norm_num [benchmarkProblem, benchmarkDemand]
  exact ⟨hwf, hflow, hdef, by linarith⟩

/-- On `benchmarkProblem`, scaling capacities by `z = r^0 - 1 / M = 1 / 60` (`M = D / min_e λ_e =
10`) causes the two-pole minimum `s`–`t` cut to have capacity `29 / 20 < 10` and project uniquely
to `benchmarkCutZero`, which is critical neither for the original problem nor for the `z`-scaled
problem. -/
theorem counterexample_perturbation_one_div_M :
    let hne : Nonempty (Arrow BenchmarkHom) :=
      ⟨⟨0, 1, ⟨Or.inl ⟨rfl, by decide⟩⟩⟩⟩
    let lamMin := Finset.univ.inf' (@Finset.univ_nonempty (Arrow BenchmarkHom) _ hne)
      (fun a ↦ benchmarkProblem.cap a.2.2)
    let M := totalSupply benchmarkProblem.demand / lamMin
    let r0 := minmaxRatio benchmarkProblem.demand benchmarkProblem.cap
    let z := r0 - 1 / M
    let lamZ : TauCeti.Assignment BenchmarkHom ℝ :=
      fun _ _ e ↦ z * benchmarkProblem.cap e
    0 < z ∧ M = 10 ∧ z = 1 / 60 ∧
      twoPoleMinCutCap benchmarkProblem.demand lamZ <
        totalSupply benchmarkProblem.demand ∧
      twoPoleCutCap benchmarkProblem.demand lamZ (properCutToTwoPole benchmarkCutZero) =
        twoPoleMinCutCap benchmarkProblem.demand lamZ ∧
      (∀ S : Finset (Fin 3 ⊕ Bool),
        Sum.inr false ∈ S → Sum.inr true ∉ S →
        twoPoleCutCap benchmarkProblem.demand lamZ S =
          twoPoleMinCutCap benchmarkProblem.demand lamZ →
        S.toLeft = benchmarkCutZero.left) ∧
      ¬ IsCriticalCut benchmarkProblem.demand benchmarkProblem.cap benchmarkCutZero ∧
      ¬ IsCriticalCut benchmarkProblem.demand lamZ benchmarkCutZero := by
  intro hne lamMin M r0 z lamZ
  have hlamMin : lamMin = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := Finset.inf'_le
        (fun a : Arrow BenchmarkHom ↦ benchmarkProblem.cap a.2.2)
        (Finset.mem_univ (⟨1, 0, arc10⟩ : Arrow BenchmarkHom))
      norm_num [benchmarkProblem, benchmarkCap, arc10] at hle; exact hle
    · rw [Finset.le_inf'_iff]; rintro ⟨u, v, _⟩ _
      dsimp only [benchmarkProblem, benchmarkCap]; split_ifs <;> norm_num
  have hD : totalSupply benchmarkProblem.demand = 10 := totalSupply_benchmarkDemand
  have hM : M = 10 := by dsimp only [M]; rw [hD, hlamMin]; norm_num
  have hr0 : r0 = 7 / 60 := benchmarkProblem_joint_nonvacuity.2.2.2.2.1
  have hz : z = 1 / 60 := by dsimp only [z]; rw [hr0, hM]; norm_num
  have hz_pos : 0 < z := by linarith
  have hcap_zero :
      twoPoleCutCap benchmarkProblem.demand lamZ (properCutToTwoPole benchmarkCutZero) =
        29 / 20 := by
    rw [twoPoleCutCap_eq_totalSupply_add _ _ (mem_source_properCutToTwoPole _)
      (notMem_sink_properCutToTwoPole _), toLeft_properCutToTwoPole, hD, arrowSum_benchmarkHom,
      sum_fin3_subset, benchmarkCutZero_left]
    dsimp only [lamZ, benchmarkProblem]; rw [hz]; norm_num [benchmarkCap, benchmarkDemand]
  have hcap_ge : ∀ S : Finset (Fin 3 ⊕ Bool), Sum.inr false ∈ S → Sum.inr true ∉ S →
      29 / 20 ≤ twoPoleCutCap benchmarkProblem.demand lamZ S ∧
        (twoPoleCutCap benchmarkProblem.demand lamZ S = 29 / 20 →
          S.toLeft = benchmarkCutZero.left) := by
    intro S hs ht
    rw [twoPoleCutCap_eq_totalSupply_add _ _ hs ht, hD, arrowSum_benchmarkHom, sum_fin3_subset,
      benchmarkCutZero_left]
    dsimp only [lamZ, benchmarkProblem]; rw [hz]
    rcases finset_fin3_cases S.toLeft with h | h | h | h | h | h | h | h <;>
      rw [h] <;> norm_num [benchmarkCap, benchmarkDemand]
  have hmin_eq : twoPoleMinCutCap benchmarkProblem.demand lamZ = 29 / 20 := by
    refine le_antisymm ?_ ?_
    · linarith [twoPoleMinCutCap_le benchmarkProblem.demand lamZ
        (mem_source_properCutToTwoPole benchmarkCutZero)
        (notMem_sink_properCutToTwoPole benchmarkCutZero), hcap_zero]
    · obtain ⟨S₀, hs₀, ht₀, heq₀, _⟩ :=
        exists_twoPoleCutCap_eq_twoPoleMinCutCap benchmarkProblem.demand lamZ
      linarith [(hcap_ge S₀ hs₀ ht₀).1, heq₀]
  have hr_zero : cutRatio benchmarkDemand benchmarkCap benchmarkCutZero = 10 / 87 := by
    rw [cutRatio_def, cutDeficiency_def, sum_fin3_subset, cutCapacity_def, ProperCut.right_def,
      arrowSum_benchmarkHom, benchmarkCutZero_left]
    norm_num [benchmarkDemand, benchmarkCap]
  have hnot_crit_orig :
      ¬ IsCriticalCut benchmarkProblem.demand benchmarkProblem.cap benchmarkCutZero := by
    intro hcrit
    have hle := hcrit.le_of_cutCapacity_pos (cutCapacity_benchmarkCap_pos benchmarkCutZeroOne)
    dsimp only [benchmarkProblem] at hle
    rw [cutRatio_benchmarkCutZeroOne, hr_zero] at hle; norm_num at hle
  have hnot_crit_z :
      ¬ IsCriticalCut benchmarkProblem.demand lamZ benchmarkCutZero := by
    intro hcrit
    have hpos : 0 < cutCapacity lamZ benchmarkCutZeroOne := by
      rw [show lamZ = fun u v (e : BenchmarkHom u v) ↦ z * benchmarkCap e from rfl,
        cutCapacity_const_mul]
      exact mul_pos hz_pos (cutCapacity_benchmarkCap_pos benchmarkCutZeroOne)
    have hle := hcrit.le_of_cutCapacity_pos hpos
    rw [cutRatio_def, cutRatio_def, cutDeficiency_def, cutDeficiency_def, sum_fin3_subset,
      sum_fin3_subset, cutCapacity_def, cutCapacity_def, ProperCut.right_def, ProperCut.right_def,
      arrowSum_benchmarkHom, arrowSum_benchmarkHom, benchmarkCutZero_left] at hle
    have hl01 : benchmarkCutZeroOne.left = {0, 1} := rfl
    rw [hl01] at hle; dsimp only [lamZ, benchmarkProblem] at hle; rw [hz] at hle
    norm_num [benchmarkDemand, benchmarkCap] at hle
  refine ⟨hz_pos, hM, hz, by linarith [hmin_eq, hD], by linarith [hcap_zero, hmin_eq], ?_,
    hnot_crit_orig, hnot_crit_z⟩
  exact fun S hs ht heq ↦ (hcap_ge S hs ht).2 (heq.trans hmin_eq)

end Benchmark

/-! ### Concrete 3-Vertex Symmetric Digraph Witness -/

section SymmetricWitness

/-- Simple complete symmetric arrow family on `Fin 3`, having a unique directed arc from `u` to `v`
whenever `u ≠ v`. -/
abbrev SymmetricBenchmarkHom (u v : Fin 3) : Type :=
  PLift (u ≠ v)

/-- Symmetric positive capacities on `SymmetricBenchmarkHom`: `10` between `0` and `1`, `20`
between `1` and `2`, and `15` between `0` and `2`. -/
noncomputable def symmetricBenchmarkCap : TauCeti.Assignment SymmetricBenchmarkHom ℝ :=
  fun u v _ ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 10
    else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 20
    else 15

/-- Concrete 3-vertex witness for `IsSymmetricDigraph`: `SymmetricBenchmarkHom` with capacities
`symmetricBenchmarkCap` has a non-loop arc, strictly positive capacities, an involutive
capacity-preserving arc reversal, and equal cut capacities under cut reversal. -/
theorem exists_symmetricDigraph_fin3 :
    HasNonLoopArc SymmetricBenchmarkHom ∧
      (∀ {u v} (e : SymmetricBenchmarkHom u v), 0 < symmetricBenchmarkCap e) ∧
      IsSymmetricDigraph symmetricBenchmarkCap ∧
      ∀ C : ProperCut (Fin 3),
        cutCapacity symmetricBenchmarkCap C.flip = cutCapacity symmetricBenchmarkCap C := by
  have harc : HasNonLoopArc SymmetricBenchmarkHom :=
    (hasNonLoopArc_iff _).2 ⟨0, 1, by decide, ⟨⟨by decide⟩⟩⟩
  have hpos : ∀ {u v} (e : SymmetricBenchmarkHom u v), 0 < symmetricBenchmarkCap e := by
    intro u v _; dsimp only [symmetricBenchmarkCap]; split_ifs <;> norm_num
  have hsym : IsSymmetricDigraph symmetricBenchmarkCap := by
    refine (isSymmetricDigraph_iff _).2 ⟨fun u w ↦
      { toFun := fun e ↦ ⟨e.down.symm⟩
        invFun := fun e ↦ ⟨e.down.symm⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl },
      fun _ ↦ rfl, fun {u w} _ ↦ ?_⟩
    fin_cases u <;> fin_cases w <;> simp [symmetricBenchmarkCap]
  exact ⟨harc, hpos, hsym, cutCapacity_flip_of_isSymmetricDigraph hsym⟩

end SymmetricWitness

/-! ### Sharp Repair of Parametric Two-Pole Critical-Cut Selection -/

section PerturbationRepair

/-- Whenever `0 < eps` does not exceed any positive gap `maxCutRatio d lam - cutRatio d lam C` on
positive-capacity proper cuts, the two-pole minimum `s`–`t` cut at scaled capacity
`(maxCutRatio d lam - eps) * lam` has capacity strictly below `totalSupply d`, and every attaining
two-pole minimum `s`–`t` cut projects to a critical cut of `(d, lam)`. -/
theorem twoPoleMinCut_isCriticalCut_of_sub_eps
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    {d : V → ℝ} (hd : ∑ v, d v = 0) {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) (harc : HasNonLoopArc Q)
    {eps : ℝ} (heps : 0 < eps)
    (hgap : ∀ C : ProperCut V, 0 < cutCapacity lam C →
      cutRatio d lam C < maxCutRatio d lam →
      eps ≤ maxCutRatio d lam - cutRatio d lam C) :
    let lamZ : TauCeti.Assignment Q ℝ :=
      fun _ _ e ↦ (maxCutRatio d lam - eps) * lam e
    twoPoleMinCutCap d lamZ < totalSupply d ∧
      ∀ S : Finset (V ⊕ Bool), Sum.inr false ∈ S → Sum.inr true ∉ S →
        twoPoleCutCap d lamZ S = twoPoleMinCutCap d lamZ →
        ∃ C₀ : ProperCut V, C₀.left = S.toLeft ∧ IsCriticalCut d lam C₀ := by
  intro lamZ
  have hlamZ_eq : lamZ = fun u v (e : Q u v) ↦ (maxCutRatio d lam - eps) * lam e := rfl
  obtain ⟨Cstar, hCstar, hCstar_ratio⟩ :=
    exists_isCriticalCut_of_hasNonLoopArc d (lam := lam) hlam harc
  have hCstar_def : cutDeficiency d Cstar = maxCutRatio d lam * cutCapacity lam Cstar := by
    rw [← hCstar_ratio, cutRatio_def, div_mul_cancel₀ _ hCstar.cutCapacity_pos.ne']
  have hCstar_excess :
      cutDeficiency d Cstar - cutCapacity lamZ Cstar = eps * cutCapacity lam Cstar := by
    rw [hlamZ_eq, cutCapacity_const_mul, hCstar_def]; ring
  have hCstar_pos : 0 < eps * cutCapacity lam Cstar := mul_pos heps hCstar.cutCapacity_pos
  have hlt_supply : twoPoleMinCutCap d lamZ < totalSupply d := by
    linarith [twoPoleMinCutCap_le_properCut hd lamZ Cstar, hCstar_excess, hCstar_pos]
  refine ⟨hlt_supply, fun S hs ht hmin ↦ ?_⟩
  obtain ⟨C₀, hC₀_left, _, hC₀_max⟩ :=
    twoPoleMinCutCap_lt_totalSupply_exists_max_deficient hd lamZ hs ht hmin hlt_supply
  have hC₀_excess_pos : 0 < cutDeficiency d C₀ - cutCapacity lamZ C₀ := by
    linarith [hC₀_max Cstar, hCstar_excess, hCstar_pos]
  have hC₀_cap_ne : cutCapacity lam C₀ ≠ 0 := by
    intro h0
    have hZ0 : cutCapacity lamZ C₀ = 0 := by rw [hlamZ_eq, cutCapacity_const_mul, h0, mul_zero]
    exact hno C₀ ((isFatalCut_iff d lam C₀).2 ⟨by linarith, h0⟩)
  have hC₀_cap_pos : 0 < cutCapacity lam C₀ :=
    lt_of_le_of_ne (cutCapacity_nonneg (fun _ _ e ↦ (hlam e).le) C₀) hC₀_cap_ne.symm
  have hC₀_eq : cutRatio d lam C₀ = maxCutRatio d lam := by
    rcases lt_or_eq_of_le (cutRatio_le_maxCutRatio d lam hC₀_cap_pos) with hlt_r | heq_r
    · exfalso
      have hle_gap := hgap C₀ hC₀_cap_pos hlt_r
      have hle_z : cutRatio d lam C₀ ≤ maxCutRatio d lam - eps := by linarith
      have hd_le : cutDeficiency d C₀ ≤ (maxCutRatio d lam - eps) * cutCapacity lam C₀ :=
        (div_le_iff₀ hC₀_cap_pos).1 (by rwa [← cutRatio_def])
      have hZ_eq : cutCapacity lamZ C₀ = (maxCutRatio d lam - eps) * cutCapacity lam C₀ := by
        rw [hlamZ_eq, cutCapacity_const_mul]
      linarith
    · exact heq_r
  refine ⟨C₀, hC₀_left, (isCriticalCut_iff d lam C₀).2 ⟨hC₀_cap_pos, fun C' hC' ↦ ?_⟩⟩
  rw [hC₀_eq]; exact cutRatio_le_maxCutRatio d lam hC'

/-- For every balanced transshipment network with positive capacities, no fatal cuts, and at least
one non-loop arc, there exists a threshold `δ > 0` such that for every `0 < eps < δ`, every
two-pole minimum `s`–`t` cut at scaled capacity `(minmaxRatio d lam - eps) * lam` projects to a
critical cut of `(d, lam)`. -/
theorem exists_eps_twoPoleMinCut_isCriticalCut
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    {d : V → ℝ} (hd : ∑ v, d v = 0) {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) (harc : HasNonLoopArc Q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ eps : ℝ, 0 < eps → eps < δ →
      let lamZ : TauCeti.Assignment Q ℝ :=
        fun _ _ e ↦ (minmaxRatio d lam - eps) * lam e
      twoPoleMinCutCap d lamZ < totalSupply d ∧
        ∀ S : Finset (V ⊕ Bool), Sum.inr false ∈ S → Sum.inr true ∉ S →
          twoPoleCutCap d lamZ S = twoPoleMinCutCap d lamZ →
          ∃ C₀ : ProperCut V, C₀.left = S.toLeft ∧ IsCriticalCut d lam C₀ := by
  classical
  have hr0 : minmaxRatio d lam = maxCutRatio d lam :=
    minmaxRatio_eq_maxCutRatio_of_no_fatal_cut hd hlam hno
  let subCuts : Finset (ProperCut V) :=
    (posCapCuts lam).filter fun C ↦ cutRatio d lam C < maxCutRatio d lam
  by_cases hsub : subCuts.Nonempty
  · let δ : ℝ := subCuts.inf' hsub fun C ↦ maxCutRatio d lam - cutRatio d lam C
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]; intro C hC; linarith [(Finset.mem_filter.1 hC).2]
    refine ⟨δ, hδ_pos, fun eps heps heps_lt ↦ ?_⟩
    simp only [hr0]
    refine twoPoleMinCut_isCriticalCut_of_sub_eps hd hlam hno harc heps fun C hC_pos hC_lt ↦ ?_
    have hmem : C ∈ subCuts := Finset.mem_filter.2 ⟨(mem_posCapCuts lam C).2 hC_pos, hC_lt⟩
    linarith [Finset.inf'_le (fun C' ↦ maxCutRatio d lam - cutRatio d lam C') hmem]
  · refine ⟨1, zero_lt_one, fun eps heps _ ↦ ?_⟩
    simp only [hr0]
    refine twoPoleMinCut_isCriticalCut_of_sub_eps hd hlam hno harc heps fun C hC_pos hC_lt ↦ ?_
    exact (hsub ⟨C, Finset.mem_filter.2 ⟨(mem_posCapCuts lam C).2 hC_pos, hC_lt⟩⟩).elim

private lemma cutCapacity_le_sum_arrows {V : Type*} {Q : V → V → Type*}
    [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    {lam : TauCeti.Assignment Q ℝ} (hlam : 0 ≤ lam) (C : ProperCut V) :
    cutCapacity lam C ≤ ∑ a : Arrow Q, lam a.2.2 := by
  rw [cutCapacity_def, TauCeti.arrowSum_def, Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  calc
    ∑ u ∈ C.left, ∑ v ∈ C.right, ∑ e : Q u v, lam e ≤
        ∑ u ∈ C.left, ∑ v : V, ∑ e : Q u v, lam e :=
      Finset.sum_le_sum fun u _ ↦
        Finset.sum_le_univ_sum_of_nonneg fun v ↦ Finset.sum_nonneg fun e _ ↦ hlam u v e
    _ ≤ ∑ u : V, ∑ v : V, ∑ e : Q u v, lam e :=
      Finset.sum_le_univ_sum_of_nonneg fun u ↦
        Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ hlam u v e

/-- Explicit polynomial-bit perturbation for integer demands `dInt` (balanced and not identically
zero) and positive integer capacities `lamNat`: taking `eps = 1 / (∑_e lamNat e)^2` ensures
`0 < eps`, `0 ≤ minmaxRatio d lam - eps`, and that every two-pole minimum `s`–`t` cut at scaled
capacity `(minmaxRatio d lam - eps) * lam` projects to a critical cut of `(d, lam)`. -/
theorem twoPoleMinCut_isCriticalCut_of_int
    {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    {dInt : V → ℤ} (hd : ∑ v, dInt v = 0) (hd_ne : ∃ v, dInt v ≠ 0)
    {lamNat : TauCeti.Assignment Q ℕ} (hlam : ∀ {u v} (e : Q u v), 1 ≤ lamNat e)
    (hno : ∀ C : ProperCut V,
      ¬ IsFatalCut (fun v ↦ (dInt v : ℝ)) (fun u v (e : Q u v) ↦ (lamNat e : ℝ)) C)
    (harc : HasNonLoopArc Q) :
    let d : V → ℝ := fun v ↦ (dInt v : ℝ)
    let lam : TauCeti.Assignment Q ℝ := fun _ _ e ↦ (lamNat e : ℝ)
    let capSum : ℝ := ∑ a : Arrow Q, (lamNat a.2.2 : ℝ)
    let eps : ℝ := 1 / capSum ^ 2
    let z : ℝ := minmaxRatio d lam - eps
    0 < eps ∧ 0 ≤ z ∧
      twoPoleMinCutCap d (fun u v (e : Q u v) ↦ z * lam e) < totalSupply d ∧
      ∀ S : Finset (V ⊕ Bool), Sum.inr false ∈ S → Sum.inr true ∉ S →
        twoPoleCutCap d (fun u v (e : Q u v) ↦ z * lam e) S =
          twoPoleMinCutCap d (fun u v (e : Q u v) ↦ z * lam e) →
        ∃ C₀ : ProperCut V, C₀.left = S.toLeft ∧ IsCriticalCut d lam C₀ := by
  intro d lam capSum eps z
  have hd_real : ∑ v, d v = 0 := by dsimp only [d]; rw [← Int.cast_sum, hd, Int.cast_zero]
  have hd_ne_real : ∃ v, d v ≠ 0 := by obtain ⟨v, hv⟩ := hd_ne; exact ⟨v, Int.cast_ne_zero.2 hv⟩
  have hlam_one : ∀ {u v} (e : Q u v), (1 : ℝ) ≤ lam e := fun e ↦ by
    dsimp only [lam]; exact_mod_cast hlam e
  have hlam_pos : ∀ {u v} (e : Q u v), 0 < lam e := fun e ↦ zero_lt_one.trans_le (hlam_one e)
  have hlam_nn : 0 ≤ lam := fun _ _ e ↦ (hlam_pos e).le
  obtain ⟨u₀, v₀, _, ⟨e₀⟩⟩ := (hasNonLoopArc_iff Q).1 harc
  have hcapSum_ge_one : 1 ≤ capSum :=
    (hlam_one e₀).trans <| Finset.single_le_sum (fun a _ ↦ Nat.cast_nonneg (lamNat a.2.2))
      (Finset.mem_univ (⟨u₀, v₀, e₀⟩ : Arrow Q))
  have hcapSum_pos : 0 < capSum := zero_lt_one.trans_le hcapSum_ge_one
  have heps_pos : 0 < eps := div_pos one_pos (sq_pos_of_pos hcapSum_pos)
  have hr0 : minmaxRatio d lam = maxCutRatio d lam :=
    minmaxRatio_eq_maxCutRatio_of_no_fatal_cut hd_real hlam_pos hno
  obtain ⟨Cstar, hCstar, hCstar_ratio⟩ :=
    exists_isCriticalCut_of_hasNonLoopArc d (lam := lam) hlam_pos harc
  have hdef_cast : ∀ C : ProperCut V, cutDeficiency d C = ((∑ v ∈ C.left, dInt v : ℤ) : ℝ) := by
    intro C; rw [cutDeficiency_def, Int.cast_sum]
  have hcap_cast : ∀ C : ProperCut V, cutCapacity lam C =
      ((∑ u ∈ C.left, ∑ v ∈ C.right, ∑ e : Q u v, (lamNat e : ℤ) : ℤ) : ℝ) := by
    intro C; rw [cutCapacity_def, TauCeti.arrowSum_def]; push_cast; rfl
  have hz_nn : 0 ≤ z := by
    have hd_pos : 0 < cutDeficiency d Cstar :=
      hCstar.cutDeficiency_pos_of_ne_zero hd_real hd_ne_real hlam_pos hno
    have hd_int_pos : (0 : ℤ) < ∑ v ∈ Cstar.left, dInt v := by
      rw [hdef_cast] at hd_pos; exact_mod_cast hd_pos
    have hd_ge_one : (1 : ℝ) ≤ cutDeficiency d Cstar := by
      rw [hdef_cast]; exact_mod_cast Int.add_one_le_iff.2 hd_int_pos
    have hcap_le : cutCapacity lam Cstar ≤ capSum := cutCapacity_le_sum_arrows hlam_nn Cstar
    have hsq : capSum ≤ capSum ^ 2 := by nlinarith [hcapSum_ge_one]
    have heps_le : eps ≤ cutRatio d lam Cstar := by
      calc
        eps = 1 / capSum ^ 2 := rfl
        _ ≤ 1 / capSum := one_div_le_one_div_of_le hcapSum_pos hsq
        _ ≤ 1 / cutCapacity lam Cstar := one_div_le_one_div_of_le hCstar.cutCapacity_pos hcap_le
        _ ≤ cutDeficiency d Cstar / cutCapacity lam Cstar :=
          div_le_div_of_nonneg_right hd_ge_one hCstar.cutCapacity_pos.le
        _ = cutRatio d lam Cstar := (cutRatio_def d lam Cstar).symm
    dsimp only [z]; rw [hr0, ← hCstar_ratio]; linarith
  have hgap : ∀ C : ProperCut V, 0 < cutCapacity lam C →
      cutRatio d lam C < maxCutRatio d lam →
      eps ≤ maxCutRatio d lam - cutRatio d lam C := by
    intro C hC_pos hC_lt
    let a : ℤ := ∑ v ∈ Cstar.left, dInt v
    let b : ℤ := ∑ u ∈ Cstar.left, ∑ v ∈ Cstar.right, ∑ e : Q u v, (lamNat e : ℤ)
    let c : ℤ := ∑ v ∈ C.left, dInt v
    let q : ℤ := ∑ u ∈ C.left, ∑ v ∈ C.right, ∑ e : Q u v, (lamNat e : ℤ)
    have ha : cutDeficiency d Cstar = (a : ℝ) := hdef_cast Cstar
    have hb : cutCapacity lam Cstar = (b : ℝ) := hcap_cast Cstar
    have hc : cutDeficiency d C = (c : ℝ) := hdef_cast C
    have hq : cutCapacity lam C = (q : ℝ) := hcap_cast C
    have hb_pos : (0 : ℝ) < b := hb ▸ hCstar.cutCapacity_pos
    have hq_pos : (0 : ℝ) < q := hq ▸ hC_pos
    have hlt_frac : (c : ℝ) / (q : ℝ) < (a : ℝ) / (b : ℝ) := by
      rwa [← hc, ← hq, ← cutRatio_def, ← ha, ← hb, ← cutRatio_def, hCstar_ratio]
    have hlt_mul_int : c * b < a * q := by
      exact_mod_cast (div_lt_div_iff₀ hq_pos hb_pos).1 hlt_frac
    have hge_one : (1 : ℝ) ≤ (a : ℝ) * (q : ℝ) - (c : ℝ) * (b : ℝ) := by
      have h1 : (1 : ℤ) ≤ a * q - c * b := by omega
      exact_mod_cast h1
    have hb_le : (b : ℝ) ≤ capSum := hb ▸ cutCapacity_le_sum_arrows hlam_nn Cstar
    have hq_le : (q : ℝ) ≤ capSum := hq ▸ cutCapacity_le_sum_arrows hlam_nn C
    have hprod_pos : 0 < (b : ℝ) * (q : ℝ) := mul_pos hb_pos hq_pos
    have hprod_le : (b : ℝ) * (q : ℝ) ≤ capSum ^ 2 := by
      rw [sq]; exact mul_le_mul hb_le hq_le hq_pos.le hcapSum_pos.le
    rw [← hCstar_ratio, cutRatio_def, cutRatio_def, ha, hb, hc, hq,
      div_sub_div _ _ hb_pos.ne' hq_pos.ne']
    calc
      eps = 1 / capSum ^ 2 := rfl
      _ ≤ 1 / ((b : ℝ) * (q : ℝ)) := one_div_le_one_div_of_le hprod_pos hprod_le
      _ ≤ ((a : ℝ) * (q : ℝ) - (c : ℝ) * (b : ℝ)) / ((b : ℝ) * (q : ℝ)) :=
        div_le_div_of_nonneg_right hge_one hprod_pos.le
      _ = ((a : ℝ) * (q : ℝ) - (b : ℝ) * (c : ℝ)) / ((b : ℝ) * (q : ℝ)) := by ring
  have hmain := twoPoleMinCut_isCriticalCut_of_sub_eps hd_real hlam_pos hno harc heps_pos hgap
  have hz_eq : z = maxCutRatio d lam - eps := by dsimp only [z]; rw [hr0]
  rw [← hz_eq] at hmain
  exact ⟨heps_pos, hz_nn, hmain.1, hmain.2⟩

end PerturbationRepair

end Papers.arxiv_2011_05481
