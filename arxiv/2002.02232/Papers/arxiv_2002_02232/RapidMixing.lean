module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Crosson, Samuel Slezak,
   "Classical Simulation of High Temperature Quantum Ising Models", arXiv:2002.02232,
   https://arxiv.org/abs/2002.02232, DOI: https://doi.org/10.22331/q-2025-07-09-1788. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.PathCoupling
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2002_02232.PIMC
import CslibFrontier.Foundations.Combinatorics.Janson
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.PMF.Chebyshev
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rapid Mixing of Worldline Heat-Bath PIMC and Partition-Function Approximation

This module formalizes Section 3 (`eq:finalbound`, `eq:finalexpecbound`, `eq:finalcondbound`,
the tightened per-site bound `main.tex:190`, and the main high-temperature threshold
`eq:thresholdTemp`, `main.tex:49, 188`) of Elizabeth Crosson and Samuel Slezak, *Classical
Simulation of High Temperature Quantum Ising Models* (`arXiv:2002.02232`), together with a
rigorous telescoping product estimator reducing high-temperature PIMC partition-function
approximation to rapid mixing and compiling counterexamples documenting two minor statement
discrepancies in the source text.

## Main definitions

* `Papers.arxiv_2002_02232.contractionRate`: the uniform path-coupling contraction rate
  `α = (1 / (2n)) (2 - Δ (exp(4 β J) - 1))` (`main.tex:183`).
* `Papers.arxiv_2002_02232.localContractionRate`: the tightened per-site contraction rate
  `α_loc = (1 / (2n)) (2 - max_i ∑_{j ∈ 𝒩(i)} (exp(4 β |a_{ij}|) - 1))` (`main.tex:190`,
  repaired with `|a_{ij}|`).
* `Papers.arxiv_2002_02232.partitionEstimate`: telescoping empirical product estimator for
  `pimcPartition M β L` along a classical-coupling cooling schedule `s_r = r / m`.

## Main results

* `Papers.arxiv_2002_02232.dist_condWorldlinePMF_le_abs` and
  `Papers.arxiv_2002_02232.dist_condWorldlinePMF_le`: total variation distance bounds
  `‖π_j(· | z) - π_j(· | z')‖_TV ≤ (1/2) (exp(4 β |a_{ij}|) - 1) ≤ (1/2) (exp(4 β J) - 1)`
  (`eq:finalbound`, `main.tex:168-172`).
* `Papers.arxiv_2002_02232.exists_coupling_worldlineHeatBath_local` and
  `Papers.arxiv_2002_02232.exists_coupling_worldlineHeatBath`: one-step path-coupling
  contraction bounds (`eq:finalexpecbound`, `main.tex:175-180, 190`).
* `Papers.arxiv_2002_02232.mixingTime_worldlineHeatBath_le_local`,
  `Papers.arxiv_2002_02232.mixingTime_worldlineHeatBath_le_of_lt_log_threshold`, and
  `Papers.arxiv_2002_02232.mixingTime_worldlineHeatBath_le_of_threshold`: `O(n log(n / ε))`
  rapid mixing bounds under the local-influence condition, the strict logarithmic threshold
  `β < (1 / (4J)) log(2 / Δ + 1)`, and the main threshold `β ≤ 1 / (2 J (Δ + 2))`
  (`eq:thresholdTemp`, `main.tex:49`), including the explicit bound
  `t_mix(ε) ≤ ⌈n (Δ + 1) log(n / ε)⌉₊` and single-replica marginal error `≤ ε`.
* `Papers.arxiv_2002_02232.le_toOuterMeasure_partitionEstimate`: polynomial-sample
  multiplicative `(1 ± ε)` approximation of `pimcPartition M β L` with probability `≥ 1 - η`
  at any inverse temperature satisfying `2 β J (Δ + 2) ≤ 1`.
* `Papers.arxiv_2002_02232.ferromagnetic_unabsoluted_tv_bound_counterexample` and
  `Papers.arxiv_2002_02232.log_threshold_equality_contractionRate_zero`: compiling
  counterexamples for the `## Formalization Notes` in `README.md`.
-/

public section

open Cslib.Probability Cslib.Probability.MarkovChain Cslib.Probability.PMF
open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Papers.arxiv_2002_02232

/-! ### Elementary analytic inequalities -/

/-- For every `u ≥ 0`, `1 - exp (-u) ≤ exp u - 1` (`main.tex:164`). -/
theorem one_sub_exp_neg_le_exp_sub_one {u : ℝ} (hu : 0 ≤ u) :
    1 - Real.exp (-u) ≤ Real.exp u - 1 := by
  have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have h1 : 2 ≤ Real.exp u + Real.exp (-u) := by
    rw [Real.exp_neg]
    have hmul : 2 * Real.exp u ≤ Real.exp u * Real.exp u + 1 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul hpos.le
    calc (2 : ℝ) = (2 * Real.exp u) / Real.exp u := by field_simp
      _ ≤ (Real.exp u * Real.exp u + 1) / Real.exp u := hdiv
      _ = Real.exp u + (Real.exp u)⁻¹ := by field_simp
  have _ := hu
  linarith

/-- If `exp (-u) ≤ r ≤ exp u` with `u ≥ 0`, then `|1 - r| ≤ exp u - 1` (`main.tex:162-164`). -/
theorem abs_one_sub_le_exp_sub_one {u r : ℝ} (hu : 0 ≤ u) (hlo : Real.exp (-u) ≤ r)
    (hhi : r ≤ Real.exp u) : |1 - r| ≤ Real.exp u - 1 := by
  rw [abs_le]
  have h1 := one_sub_exp_neg_le_exp_sub_one hu
  constructor <;> linarith

/-- Elementary logarithm inequality `x / (x + 1) < log (1 + x)` for all `x > 0`
(`main.tex:188`, strict form). -/
theorem div_add_one_lt_log_one_add {x : ℝ} (hx : 0 < x) :
    x / (x + 1) < Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have hne : (1 + x)⁻¹ ≠ 1 := by
    intro h
    have : 1 + x = 1 := inv_eq_one.mp h
    linarith
  have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hpos) hne
  rw [Real.log_inv] at hlt
  have h1 : 1 - (1 + x)⁻¹ = x / (x + 1) := by field_simp; ring
  linarith

/-- Sharp rational upper bound `exp u - 1 ≤ 2 u / (2 - u)` for `0 ≤ u < 2`. -/
theorem exp_sub_one_le_two_mul_div {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u < 2) :
    Real.exp u - 1 ≤ 2 * u / (2 - u) := by
  have hden : 0 < 2 - u := by linarith
  have htwo_pow_le_fact : ∀ k : ℕ, (2 : ℝ) ^ k ≤ ((k + 1).factorial : ℝ) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hk : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 k
      nlinarith
  have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) u
  rw [← Real.exp_eq_exp_ℝ] at hs
  have hle : Real.exp u ≤ 1 + 2 * u / (2 - u) := by
    refine le_of_tendsto hs.tendsto_sum_nat (Filter.Eventually.of_forall fun n ↦ ?_)
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm _ (1 : ℝ)]
      have hterm : ∀ k : ℕ, u ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ u * (u / 2) ^ k := fun k ↦ by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hfact_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hpow_eq : u * (u / 2) ^ k = u ^ (k + 1) / (2 : ℝ) ^ k := by
          rw [div_pow, pow_succ']; ring
        rw [hpow_eq]
        exact div_le_div_of_nonneg_left (pow_nonneg hu0 _) hpos (htwo_pow_le_fact k)
      have hgeom : ∑ k ∈ Finset.range m, (u / 2) ^ k ≤ 2 / (2 - u) := by
        have hr1 : u / 2 ≠ 1 := by linarith
        rw [geom_sum_eq hr1]
        have hpow_nonneg : 0 ≤ (u / 2) ^ m := pow_nonneg (by linarith) m
        have hnum : (u / 2) ^ m - 1 = -(1 - (u / 2) ^ m) := by ring
        have hden' : u / 2 - 1 = -((2 - u) / 2) := by ring
        rw [hnum, hden', neg_div_neg_eq, div_div_eq_mul_div, mul_comm _ (2 : ℝ)]
        exact div_le_div_of_nonneg_right (by linarith) hden.le
      calc 1 + ∑ k ∈ Finset.range m, u ^ (k + 1) / ((k + 1).factorial : ℝ)
          ≤ 1 + ∑ k ∈ Finset.range m, u * (u / 2) ^ k := by
            gcongr with k _
            exact hterm k
        _ = 1 + u * ∑ k ∈ Finset.range m, (u / 2) ^ k := by rw [← Finset.mul_sum]
        _ ≤ 1 + u * (2 / (2 - u)) := by gcongr
        _ = 1 + 2 * u / (2 - u) := by ring
  linarith

/-! ### Path metric diameter and observable expectation bound (`main.tex:106, 129, 183`) -/

/-- The worldline Hamming distance between any two PIMC configurations is at most `n = |V|`. -/
theorem hammingDist_config_le {V : Type*} [Fintype V] {L : ℕ} (z z' : Config V L) :
    (hammingDist z z' : ℝ) ≤ Fintype.card V := by
  exact_mod_cast hammingDist_le_card_fintype

/-- When `L > 0`, the diameter of the worldline Hamming metric is exactly `n = |V|`
(`main.tex:183`). -/
theorem exists_hammingDist_config_eq_card {V : Type*} [Fintype V] {L : ℕ} (hL : 0 < L) :
    ∃ z z' : Config V L, hammingDist z z' = Fintype.card V := by
  refine ⟨fun _ _ ↦ false, fun _ _ ↦ true, ?_⟩
  unfold hammingDist
  rw [Finset.filter_true_of_mem, Finset.card_univ]
  intro i _ h
  have h0 := congr_fun h ⟨0, hL⟩
  simp at h0

/-- Total variation distance bounds differences of expectation values of bounded observables
(`main.tex:106`). -/
theorem abs_expect_sub_expect_le_two_mul_dist {S : Type*} [Fintype S] (p q : PMF S)
    (f : S → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    |∑ x, (p x).toReal * f x - ∑ x, (q x).toReal * f x| ≤ 2 * B * dist p q := by
  rw [← Finset.sum_sub_distrib, Cslib.Probability.PMF.dist_eq]
  have hsum :
      |∑ x, ((p x).toReal * f x - (q x).toReal * f x)| ≤
        B * ∑ x, |(p x).toReal - (q x).toReal| := by
    calc |∑ x, ((p x).toReal * f x - (q x).toReal * f x)|
        ≤ ∑ x, |(p x).toReal * f x - (q x).toReal * f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, B * |(p x).toReal - (q x).toReal| := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← sub_mul, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)
      _ = B * ∑ x, |(p x).toReal - (q x).toReal| := (Finset.mul_sum _ _ _).symm
  linarith

/-! ### Conditional distribution TV bounds (`main.tex:131, 150-173`) -/

section ConditionalBounds

variable {V : Type*} [Fintype V] (M : TransverseIsingModel V)

/-- If `z` and `z'` agree outside worldline `i` and `j ∉ 𝒩(i)`, then the conditional energy
`g_j(w | z)` is unchanged (`main.tex:131`). -/
theorem condEnergy_eq_of_notMem_neighborFinset {L : ℕ} {i j : V} {z z' : Config V L}
    (hdiff : ∀ u, u ≠ i → z u = z' u) (hnot : j ∉ M.neighborFinset i) (w : Worldline L) :
    condEnergy M j w z' = condEnergy M j w z := by
  rw [condEnergy_eq, condEnergy_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hui : u ≠ i := fun heq ↦ hnot (M.mem_neighborFinset_comm.mp (heq ▸ hu))
  rw [hdiff u hui]

/-- If `z` and `z'` agree outside worldline `i` and `j ∉ 𝒩(i)`, then their conditional
distributions on worldline `j` coincide (`main.tex:131`). -/
theorem condWorldlinePMF_eq_of_notMem_neighborFinset {β : ℝ} {L : ℕ} (hβ : 0 ≤ β)
    (hM : M.IsStoquastic) {i j : V} {z z' : Config V L}
    (hdiff : ∀ u, u ≠ i → z u = z' u) (hnot : j ∉ M.neighborFinset i) :
    condWorldlinePMF M β L hβ hM j z = condWorldlinePMF M β L hβ hM j z' := by
  ext w
  rw [condWorldlinePMF_apply, condWorldlinePMF_apply]
  have hw : ∀ w' : Worldline L, condWorldlineWeight M β j z' w' = condWorldlineWeight M β j z w' :=
    fun w' ↦ by
      rw [condWorldlineWeight_eq, condWorldlineWeight_eq,
        condEnergy_eq_of_notMem_neighborFinset M hdiff hnot w']
  have hZ : condWorldlineZ M β j z' = condWorldlineZ M β j z := by
    rw [condWorldlineZ_eq, condWorldlineZ_eq]
    exact Finset.sum_congr rfl fun w' _ ↦ hw w'
  rw [hw w, hZ]

/-- Conditional energy difference for configurations differing on at most worldline `i`
(`main.tex:150`). -/
theorem condEnergy_sub_eq_of_diff_single {L : ℕ} {i j : V} {z z' : Config V L}
    (hdiff : ∀ u, u ≠ i → z u = z' u) (w : Worldline L) :
    condEnergy M j w z' - condEnergy M j w z =
      ∑ k : Fin L, M.a i j * (spinVal (z' i k) - spinVal (z i k)) * spinVal (w k) := by
  classical
  rw [condEnergy_eq, condEnergy_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub :
      (∑ u ∈ M.neighborFinset j, M.a u j * spinVal (z' u k) * spinVal (w k)) -
        (∑ u ∈ M.neighborFinset j, M.a u j * spinVal (z u k) * spinVal (w k)) =
      M.a i j * (spinVal (z' i k) - spinVal (z i k)) * spinVal (w k) := by
    rw [← Finset.sum_sub_distrib]
    by_cases hi : i ∈ M.neighborFinset j
    · rw [Finset.sum_eq_single i]
      · ring
      · intro u _ hui
        rw [hdiff u hui]
        ring
      · intro h; exact absurd hi h
    · have ha0 : M.a i j = 0 := by
        rw [M.a_symm i j]
        exact M.a_eq_zero_of_notMem_neighborFinset hi
      rw [ha0, zero_mul, zero_mul]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hui : u ≠ i := fun heq ↦ hi (heq ▸ hu)
      rw [hdiff u hui]
      ring
  linarith

/-- Uniform bound `|g_j(w | z') - g_j(w | z)| ≤ 2 L |a_{ij}|` (`main.tex:150-154`). -/
theorem abs_condEnergy_sub_le {L : ℕ} {i j : V} {z z' : Config V L}
    (hdiff : ∀ u, u ≠ i → z u = z' u) (w : Worldline L) :
    |condEnergy M j w z' - condEnergy M j w z| ≤ 2 * (L : ℝ) * |M.a i j| := by
  rw [condEnergy_sub_eq_of_diff_single M hdiff w]
  calc |∑ k : Fin L, M.a i j * (spinVal (z' i k) - spinVal (z i k)) * spinVal (w k)|
      ≤ ∑ k : Fin L, |M.a i j * (spinVal (z' i k) - spinVal (z i k)) * spinVal (w k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin L, (2 * |M.a i j|) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_mul, abs_spinVal, mul_one]
        have h2 := abs_spinVal_sub_le_two (z' i k) (z i k)
        have ha : 0 ≤ |M.a i j| := abs_nonneg _
        nlinarith
    _ = 2 * (L : ℝ) * |M.a i j| := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Exponential weight ratio bounds (`main.tex:154`, repaired with `|a_{ij}|`). -/
theorem exp_condEnergy_sub_bounds {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) {i j : V}
    {z z' : Config V L} (hdiff : ∀ u, u ≠ i → z u = z' u) (w : Worldline L) :
    Real.exp (-2 * β * |M.a i j|) ≤
        Real.exp (-(β / L) * (condEnergy M j w z' - condEnergy M j w z)) ∧
      Real.exp (-(β / L) * (condEnergy M j w z' - condEnergy M j w z)) ≤
        Real.exp (2 * β * |M.a i j|) := by
  have hbound : |-(β / L) * (condEnergy M j w z' - condEnergy M j w z)| ≤ 2 * β * |M.a i j| := by
    by_cases hL : L = 0
    · subst hL
      simp only [Nat.cast_zero, div_zero, neg_zero, zero_mul, abs_zero]
      positivity
    · have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
      rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hβ hLpos.le)]
      calc (β / L) * |condEnergy M j w z' - condEnergy M j w z|
          ≤ (β / L) * (2 * (L : ℝ) * |M.a i j|) :=
            mul_le_mul_of_nonneg_left (abs_condEnergy_sub_le M hdiff w) (by positivity)
        _ = 2 * β * |M.a i j| := by field_simp
  have habs := abs_le.mp hbound
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr habs.2⟩

/-- Partition-sum ratio bounds (`main.tex:158`, repaired with `|a_{ij}|`). -/
theorem condWorldlineZ_div_bounds {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    {i j : V} {z z' : Config V L} (hdiff : ∀ u, u ≠ i → z u = z' u) :
    Real.exp (-2 * β * |M.a i j|) ≤ condWorldlineZ M β j z' / condWorldlineZ M β j z ∧
      condWorldlineZ M β j z' / condWorldlineZ M β j z ≤ Real.exp (2 * β * |M.a i j|) := by
  have hZpos : 0 < condWorldlineZ M β j z := condWorldlineZ_pos M hβ hM j z
  have hpoint : ∀ w : Worldline L,
      Real.exp (-2 * β * |M.a i j|) * condWorldlineWeight M β j z w ≤
        condWorldlineWeight M β j z' w ∧
      condWorldlineWeight M β j z' w ≤
        Real.exp (2 * β * |M.a i j|) * condWorldlineWeight M β j z w := fun w ↦ by
    have hsplit : condWorldlineWeight M β j z' w =
        Real.exp (-(β / L) * (condEnergy M j w z' - condEnergy M j w z)) *
          condWorldlineWeight M β j z w := by
      rw [condWorldlineWeight_eq, condWorldlineWeight_eq, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hsplit]
    obtain ⟨hlo, hhi⟩ := exp_condEnergy_sub_bounds M hβ (j := j) hdiff w
    have hw0 := condWorldlineWeight_nonneg M hβ hM j z w
    exact ⟨mul_le_mul_of_nonneg_right hlo hw0, mul_le_mul_of_nonneg_right hhi hw0⟩
  have hlo_sum : Real.exp (-2 * β * |M.a i j|) * condWorldlineZ M β j z ≤
      condWorldlineZ M β j z' := by
    rw [condWorldlineZ_eq, condWorldlineZ_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ ↦ (hpoint w).1
  have hhi_sum : condWorldlineZ M β j z' ≤
      Real.exp (2 * β * |M.a i j|) * condWorldlineZ M β j z := by
    rw [condWorldlineZ_eq, condWorldlineZ_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ ↦ (hpoint w).2
  exact ⟨(le_div_iff₀ hZpos).mpr hlo_sum, (div_le_iff₀ hZpos).mpr hhi_sum⟩

/-- Per-edge total variation distance bound between conditional worldline distributions
(`main.tex:162-169`, repaired with `|a_{ij}|`):
`‖π_j(· | z) - π_j(· | z')‖_TV ≤ (1/2) (exp(4 β |a_{ij}|) - 1)`. -/
theorem dist_condWorldlinePMF_le_abs {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    {i j : V} {z z' : Config V L} (hdiff : ∀ u, u ≠ i → z u = z' u) :
    dist (condWorldlinePMF M β L hβ hM j z) (condWorldlinePMF M β L hβ hM j z') ≤
      (Real.exp (4 * β * |M.a i j|) - 1) / 2 := by
  rw [Cslib.Probability.PMF.dist_eq]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  have hZpos : 0 < condWorldlineZ M β j z := condWorldlineZ_pos M hβ hM j z
  have hZ'pos : 0 < condWorldlineZ M β j z' := condWorldlineZ_pos M hβ hM j z'
  obtain ⟨hZlo, hZhi⟩ := condWorldlineZ_div_bounds M hβ hM (j := j) hdiff
  have hZinv_lo : Real.exp (-2 * β * |M.a i j|) ≤
      condWorldlineZ M β j z / condWorldlineZ M β j z' := by
    have h1 : (Real.exp (2 * β * |M.a i j|))⁻¹ ≤
        (condWorldlineZ M β j z' / condWorldlineZ M β j z)⁻¹ :=
      inv_anti₀ (div_pos hZ'pos hZpos) hZhi
    rwa [inv_div, ← Real.exp_neg, show -(2 * β * |M.a i j|) = -2 * β * |M.a i j| by ring] at h1
  have hZinv_hi : condWorldlineZ M β j z / condWorldlineZ M β j z' ≤
      Real.exp (2 * β * |M.a i j|) := by
    have h1 : (condWorldlineZ M β j z' / condWorldlineZ M β j z)⁻¹ ≤
        (Real.exp (-2 * β * |M.a i j|))⁻¹ :=
      inv_anti₀ (Real.exp_pos _) hZlo
    rwa [inv_div, ← Real.exp_neg, show -(-2 * β * |M.a i j|) = 2 * β * |M.a i j| by ring] at h1
  have hsum_one : ∑ w : Worldline L, (condWorldlinePMF M β L hβ hM j z w).toReal = 1 :=
    sum_toReal (condWorldlinePMF M β L hβ hM j z)
  calc ∑ w : Worldline L,
        |(condWorldlinePMF M β L hβ hM j z w).toReal -
          (condWorldlinePMF M β L hβ hM j z' w).toReal|
      ≤ ∑ w : Worldline L,
          (condWorldlinePMF M β L hβ hM j z w).toReal * (Real.exp (4 * β * |M.a i j|) - 1) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        set r : ℝ := Real.exp (-(β / L) * (condEnergy M j w z' - condEnergy M j w z)) *
          (condWorldlineZ M β j z / condWorldlineZ M β j z')
        have hrel : (condWorldlinePMF M β L hβ hM j z' w).toReal =
            (condWorldlinePMF M β L hβ hM j z w).toReal * r := by
          rw [condWorldlinePMF_apply_toReal, condWorldlinePMF_apply_toReal]
          have hwt : condWorldlineWeight M β j z' w =
              Real.exp (-(β / L) * (condEnergy M j w z' - condEnergy M j w z)) *
                condWorldlineWeight M β j z w := by
            rw [condWorldlineWeight_eq, condWorldlineWeight_eq, ← mul_assoc, ← Real.exp_add]
            congr 2; ring
          rw [hwt]
          dsimp only [r]
          field_simp
        rw [hrel, show (condWorldlinePMF M β L hβ hM j z w).toReal -
            (condWorldlinePMF M β L hβ hM j z w).toReal * r =
            (condWorldlinePMF M β L hβ hM j z w).toReal * (1 - r) by ring,
          abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        obtain ⟨helo, hehi⟩ := exp_condEnergy_sub_bounds M hβ (j := j) hdiff w
        have hrlo : Real.exp (-(4 * β * |M.a i j|)) ≤ r := by
          calc Real.exp (-(4 * β * |M.a i j|))
              = Real.exp (-2 * β * |M.a i j|) * Real.exp (-2 * β * |M.a i j|) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ r := mul_le_mul helo hZinv_lo (Real.exp_pos _).le (Real.exp_pos _).le
        have hrhi : r ≤ Real.exp (4 * β * |M.a i j|) := by
          calc r ≤ Real.exp (2 * β * |M.a i j|) * Real.exp (2 * β * |M.a i j|) :=
                mul_le_mul hehi hZinv_hi (div_nonneg hZpos.le hZ'pos.le) (Real.exp_pos _).le
            _ = Real.exp (4 * β * |M.a i j|) := by
                rw [← Real.exp_add]; congr 1; ring
        exact abs_one_sub_le_exp_sub_one (by positivity) hrlo hrhi
    _ = Real.exp (4 * β * |M.a i j|) - 1 := by
        rw [← Finset.sum_mul, hsum_one, one_mul]

/-- Uniform total variation distance bound (`eq:finalbound`, `main.tex:172`):
`‖π_j(· | z) - π_j(· | z')‖_TV ≤ (1/2) (exp(4 β J) - 1)`. -/
theorem dist_condWorldlinePMF_le {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    {i j : V} {z z' : Config V L} (hdiff : ∀ u, u ≠ i → z u = z' u) :
    dist (condWorldlinePMF M β L hβ hM j z) (condWorldlinePMF M β L hβ hM j z') ≤
      (Real.exp (4 * β * M.maxCoupling) - 1) / 2 := by
  refine (dist_condWorldlinePMF_le_abs M hβ hM hdiff).trans ?_
  gcongr
  exact M.abs_a_le_maxCoupling i j

end ConditionalBounds

/-! ### Path coupling contractions and rapid mixing (`main.tex:128-192`) -/

section RapidMixing

variable {V : Type*} [Fintype V] (M : TransverseIsingModel V)

/-- Total local coupling influence `∑_{j ∈ 𝒩(i)} (exp(4 β |a_{ij}|) - 1)` around qubit `i`
(`main.tex:190`, repaired with `|a_{ij}|`). -/
noncomputable def localInfluence (β : ℝ) (i : V) : ℝ :=
  ∑ j ∈ M.neighborFinset i, (Real.exp (4 * β * |M.a i j|) - 1)

theorem localInfluence_nonneg {β : ℝ} (hβ : 0 ≤ β) (i : V) :
    0 ≤ localInfluence M β i := by
  unfold localInfluence
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have : 1 ≤ Real.exp (4 * β * |M.a i j|) := Real.one_le_exp (by positivity)
  linarith

theorem localInfluence_le_maxDegree_mul {β : ℝ} (hβ : 0 ≤ β) (i : V) :
    localInfluence M β i ≤ (M.maxDegree : ℝ) * (Real.exp (4 * β * M.maxCoupling) - 1) := by
  unfold localInfluence
  have h1 : 0 ≤ Real.exp (4 * β * M.maxCoupling) - 1 := by
    have : 1 ≤ Real.exp (4 * β * M.maxCoupling) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hβ) M.maxCoupling_nonneg)
    linarith
  calc ∑ j ∈ M.neighborFinset i, (Real.exp (4 * β * |M.a i j|) - 1)
      ≤ ∑ _j ∈ M.neighborFinset i, (Real.exp (4 * β * M.maxCoupling) - 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        gcongr
        exact M.abs_a_le_maxCoupling i j
    _ = (M.degree i : ℝ) * (Real.exp (4 * β * M.maxCoupling) - 1) := by
        rw [M.degree_eq_card_neighborFinset, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M.maxDegree : ℝ) * (Real.exp (4 * β * M.maxCoupling) - 1) := by
        gcongr
        exact M.degree_le_maxDegree i

/-- Worst-case local influence `max_i ∑_{j ∈ 𝒩(i)} (exp(4 β |a_{ij}|) - 1)` (`main.tex:190`). -/
noncomputable def maxLocalInfluence (β : ℝ) : ℝ :=
  if h : (Finset.univ : Finset V).Nonempty then
    Finset.univ.sup' h (localInfluence M β)
  else 0

theorem maxLocalInfluence_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ maxLocalInfluence M β := by
  unfold maxLocalInfluence
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (localInfluence_nonneg M hβ i).trans (Finset.le_sup' (localInfluence M β) hi)
  · exact le_rfl

theorem localInfluence_le_maxLocalInfluence (β : ℝ) (i : V) :
    localInfluence M β i ≤ maxLocalInfluence M β := by
  unfold maxLocalInfluence
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' (localInfluence M β) (Finset.mem_univ i)

theorem maxLocalInfluence_le_maxDegree_mul {β : ℝ} (hβ : 0 ≤ β) :
    maxLocalInfluence M β ≤ (M.maxDegree : ℝ) * (Real.exp (4 * β * M.maxCoupling) - 1) := by
  unfold maxLocalInfluence
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    exact fun i _ ↦ localInfluence_le_maxDegree_mul M hβ i
  · have : 1 ≤ Real.exp (4 * β * M.maxCoupling) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hβ) M.maxCoupling_nonneg)
    have hsub : 0 ≤ Real.exp (4 * β * M.maxCoupling) - 1 := by linarith
    exact mul_nonneg (Nat.cast_nonneg _) hsub

/-- Tightened per-site contraction rate
`α_loc = (1 / (2n)) (2 - max_i ∑_{j ∈ 𝒩(i)} (exp(4 β |a_{ij}|) - 1))`
(`main.tex:190`, repaired with `|a_{ij}|`). -/
noncomputable def localContractionRate (β : ℝ) : ℝ :=
  (1 / (2 * (Fintype.card V : ℝ))) * (2 - maxLocalInfluence M β)

/-- Uniform contraction rate `α = (1 / (2n)) (2 - Δ (exp(4 β J) - 1))` (`main.tex:183`). -/
noncomputable def contractionRate (β : ℝ) : ℝ :=
  (1 / (2 * (Fintype.card V : ℝ))) *
    (2 - (M.maxDegree : ℝ) * (Real.exp (4 * β * M.maxCoupling) - 1))

theorem contractionRate_le_localContractionRate {β : ℝ} (hβ : 0 ≤ β) :
    contractionRate M β ≤ localContractionRate M β := by
  unfold contractionRate localContractionRate
  have hle := maxLocalInfluence_le_maxDegree_mul M hβ
  have hpos : 0 ≤ 1 / (2 * (Fintype.card V : ℝ)) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hpos

theorem localContractionRate_le_one [Nonempty V] {β : ℝ} (hβ : 0 ≤ β) :
    localContractionRate M β ≤ 1 := by
  unfold localContractionRate
  have hn1 : (1 : ℝ) ≤ Fintype.card V := mod_cast Fintype.card_pos
  have hinf := maxLocalInfluence_nonneg M hβ
  have h2 : 2 - maxLocalInfluence M β ≤ 2 := by linarith
  calc (1 / (2 * (Fintype.card V : ℝ))) * (2 - maxLocalInfluence M β)
      ≤ (1 / (2 * (Fintype.card V : ℝ))) * 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 1 / (Fintype.card V : ℝ) := by field_simp
    _ ≤ 1 := (div_le_one (by linarith)).mpr hn1

theorem contractionRate_le_one [Nonempty V] {β : ℝ} (hβ : 0 ≤ β) :
    contractionRate M β ≤ 1 :=
  (contractionRate_le_localContractionRate M hβ).trans (localContractionRate_le_one M hβ)

/-- Strict logarithmic threshold implies positive contraction rate (`eq:finalcondbound`,
`main.tex:185`, repaired with strict `<`). -/
theorem contractionRate_pos_of_lt_log_threshold [Nonempty V] {β : ℝ}
    (hΔ : 0 < M.maxDegree) (hJ : 0 < M.maxCoupling)
    (hβ : β < (1 / (4 * M.maxCoupling)) * Real.log (2 / (M.maxDegree : ℝ) + 1)) :
    0 < contractionRate M β := by
  unfold contractionRate
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hΔr : (0 : ℝ) < M.maxDegree := Nat.cast_pos.mpr hΔ
  have harg : 4 * β * M.maxCoupling < Real.log (2 / (M.maxDegree : ℝ) + 1) := by
    have hmul := mul_lt_mul_of_pos_left hβ (by positivity : (0 : ℝ) < 4 * M.maxCoupling)
    have hsimp : 4 * M.maxCoupling * ((1 / (4 * M.maxCoupling)) *
        Real.log (2 / (M.maxDegree : ℝ) + 1)) = Real.log (2 / (M.maxDegree : ℝ) + 1) := by
      field_simp
    linarith
  have hexp : Real.exp (4 * β * M.maxCoupling) < 2 / (M.maxDegree : ℝ) + 1 := by
    calc Real.exp (4 * β * M.maxCoupling)
        < Real.exp (Real.log (2 / (M.maxDegree : ℝ) + 1)) := Real.exp_lt_exp.mpr harg
      _ = 2 / (M.maxDegree : ℝ) + 1 := Real.exp_log (by positivity)
  have hprod : (M.maxDegree : ℝ) * (Real.exp (4 * β * M.maxCoupling) - 1) < 2 := by
    have hsub : Real.exp (4 * β * M.maxCoupling) - 1 < 2 / (M.maxDegree : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_left hsub hΔr
    rwa [mul_div_cancel₀ 2 hΔr.ne'] at hmul
  exact mul_pos (by positivity) (by linarith)

/-- Main high-temperature threshold (`eq:thresholdTemp`, `main.tex:49, 188`, division-free form)
gives the explicit system-size-scaled lower bound `α ≥ 1 / (n (Δ + 1)) > 0`. -/
theorem contractionRate_ge_of_threshold [Nonempty V] {β : ℝ} (hβ : 0 ≤ β)
    (hth : 2 * β * M.maxCoupling * ((M.maxDegree : ℝ) + 2) ≤ 1) :
    1 / ((Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1)) ≤ contractionRate M β := by
  unfold contractionRate
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ2 : (0 : ℝ) < (M.maxDegree : ℝ) + 2 := by positivity
  have hΔ1 : (0 : ℝ) < (M.maxDegree : ℝ) + 1 := by positivity
  set u : ℝ := 4 * β * M.maxCoupling
  have hu0 : 0 ≤ u := mul_nonneg (mul_nonneg (by norm_num) hβ) M.maxCoupling_nonneg
  have hu_le : u ≤ 2 / ((M.maxDegree : ℝ) + 2) := by
    rw [le_div_iff₀ hΔ2]
    dsimp only [u]
    linarith
  have hu2 : u < 2 := lt_of_le_of_lt hu_le (by
    rw [div_lt_iff₀ hΔ2]
    have : (0 : ℝ) ≤ M.maxDegree := Nat.cast_nonneg _
    linarith)
  have hexp_le : Real.exp u - 1 ≤ 2 / ((M.maxDegree : ℝ) + 1) := by
    calc Real.exp u - 1
        ≤ Real.exp (2 / ((M.maxDegree : ℝ) + 2)) - 1 := by gcongr
      _ ≤ 2 * (2 / ((M.maxDegree : ℝ) + 2)) / (2 - 2 / ((M.maxDegree : ℝ) + 2)) :=
          exp_sub_one_le_two_mul_div (by positivity) (by
            rw [div_lt_iff₀ hΔ2]; linarith [Nat.cast_nonneg (α := ℝ) M.maxDegree])
      _ = 2 / ((M.maxDegree : ℝ) + 1) := by
          have hsub : 2 - 2 / ((M.maxDegree : ℝ) + 2) =
              2 * ((M.maxDegree : ℝ) + 1) / ((M.maxDegree : ℝ) + 2) := by
            field_simp [hΔ2.ne']
            ring
          rw [hsub]
          field_simp [hΔ2.ne', hΔ1.ne']
  have hbracket : 2 / ((M.maxDegree : ℝ) + 1) ≤
      2 - (M.maxDegree : ℝ) * (Real.exp u - 1) := by
    have hmul : (M.maxDegree : ℝ) * (Real.exp u - 1) ≤
        (M.maxDegree : ℝ) * (2 / ((M.maxDegree : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
    have hident : 2 - (M.maxDegree : ℝ) * (2 / ((M.maxDegree : ℝ) + 1)) =
        2 / ((M.maxDegree : ℝ) + 1) := by
      field_simp
      ring
    linarith
  calc 1 / ((Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1))
      = (1 / (2 * (Fintype.card V : ℝ))) * (2 / ((M.maxDegree : ℝ) + 1)) := by field_simp
    _ ≤ (1 / (2 * (Fintype.card V : ℝ))) * (2 - (M.maxDegree : ℝ) * (Real.exp u - 1)) :=
        mul_le_mul_of_nonneg_left hbracket (by positivity)

/-- Division form of `eq:thresholdTemp` (`main.tex:49`):
`β ≤ 1 / (2 J (Δ + 2))` implies `2 β J (Δ + 2) ≤ 1`. -/
theorem threshold_mul_le_one_of_le_div {β : ℝ} (hJ : 0 < M.maxCoupling)
    (hβ : β ≤ 1 / (2 * M.maxCoupling * ((M.maxDegree : ℝ) + 2))) :
    2 * β * M.maxCoupling * ((M.maxDegree : ℝ) + 2) ≤ 1 := by
  have hden : 0 < 2 * M.maxCoupling * ((M.maxDegree : ℝ) + 2) := by positivity
  have hmul := (le_div_iff₀ hden).mp hβ
  linarith

/-- One-step path-coupling contraction (tight local-influence form, `main.tex:133, 190`):
for any two configurations at worldline Hamming distance `1`, there is a coupling of one step
of `worldlineHeatBath` contracting the expected Hamming distance by `1 - localContractionRate`. -/
theorem exists_coupling_worldlineHeatBath_local [DecidableEq V] [Nonempty V] {β : ℝ} {L : ℕ}
    (hβ : 0 ≤ β) (hM : M.IsStoquastic) {z z' : Config V L} (hzz' : hammingDist z z' = 1) :
    ∃ ω : PMF (Config V L × Config V L),
      ω.map Prod.fst = worldlineHeatBath M β L hβ hM z ∧
      ω.map Prod.snd = worldlineHeatBath M β L hβ hM z' ∧
      ∑ p, (ω p).toReal * (hammingDist p.1 p.2 : ℝ) ≤
        (1 - localContractionRate M β) * (hammingDist z z' : ℝ) := by
  obtain ⟨i, hine, hi⟩ := hammingDist_eq_one_iff.1 hzz'
  have γspec (j : V) := exists_coupling_toReal_eq_dist
    (condWorldlinePMF M β L hβ hM j z) (condWorldlinePMF M β L hβ hM j z')
  choose γ hγ1 hγ2 hγ3 using γspec
  refine ⟨(uniformOfFintype V).bind fun j ↦
      (γ j).map fun w ↦ (Function.update z j w.1, Function.update z' j w.2), ?_, ?_, ?_⟩
  · rw [PMF.map_bind, worldlineHeatBath_apply]
    congr 1 with j : 1
    rw [PMF.map_comp, worldlineUpdate_eq, ← hγ1 j, PMF.map_comp]
    rfl
  · rw [PMF.map_bind, worldlineHeatBath_apply]
    congr 1 with j : 1
    rw [PMF.map_comp, worldlineUpdate_eq, ← hγ2 j, PMF.map_comp]
    rfl
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hj_bound (j : V) :
      ∑ w, ((γ j) w).toReal *
        (hammingDist (Function.update z j w.1) (Function.update z' j w.2) : ℝ) ≤
      (1 - if z j ≠ z' j then 1 else 0) +
        if j ∈ M.neighborFinset i then (Real.exp (4 * β * |M.a i j|) - 1) / 2 else 0 := by
    have hupd (w : Worldline L × Worldline L) :
        (hammingDist (Function.update z j w.1) (Function.update z' j w.2) : ℝ) =
          (1 - if z j ≠ z' j then 1 else 0) + 1 * if w.1 ≠ w.2 then 1 else 0 := by
      have h' : ((hammingDist (Function.update z j w.1) (Function.update z' j w.2) : ℕ) : ℝ) +
          ((if z j ≠ z' j then 1 else 0 : ℕ) : ℝ) = 1 + ((if w.1 ≠ w.2 then 1 else 0 : ℕ) : ℝ) :=
        mod_cast (hzz' ▸ hammingDist_update_update z z' j w.1 w.2)
      push_cast at h'; linarith
    simp only [hupd]
    rw [sum_affine (γ j) _ 1, one_mul]
    have hev : ∑ w, ((γ j) w).toReal * (if w.1 ≠ w.2 then (1 : ℝ) else 0) =
        ((γ j).toOuterMeasure {w | w.1 ≠ w.2}).toReal := by
      rw [toOuterMeasure_apply_toReal]
      exact Finset.sum_congr rfl fun w _ ↦ by by_cases hw : w.1 ≠ w.2 <;> simp [hw]
    rw [hev, hγ3 j]
    refine add_le_add le_rfl ?_
    split_ifs with hmem
    · exact dist_condWorldlinePMF_le_abs M hβ hM hi
    · rw [condWorldlinePMF_eq_of_notMem_neighborFinset M hβ hM hi hmem, dist_self]
  have h1 : ∑ j : V, (if z j ≠ z' j then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ ite_eq_right (not_not.2 (hi j hji)))
      (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left hine]
  have h2 : ∑ j : V,
      (if j ∈ M.neighborFinset i then (Real.exp (4 * β * |M.a i j|) - 1) / 2 else 0) =
      localInfluence M β i / 2 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
    rfl
  have hunif (j : V) : ((uniformOfFintype V) j).toReal = (Fintype.card V : ℝ)⁻¹ := by
    rw [uniformOfFintype_apply]
    simp
  rw [hzz', Nat.cast_one, mul_one, sum_bind_mul]
  simp only [sum_map_mul]
  calc ∑ j : V, ((uniformOfFintype V) j).toReal * ∑ w, ((γ j) w).toReal *
        (hammingDist (Function.update z j w.1) (Function.update z' j w.2) : ℝ)
      ≤ ∑ j : V, ((uniformOfFintype V) j).toReal *
          ((1 - if z j ≠ z' j then 1 else 0) +
            if j ∈ M.neighborFinset i then (Real.exp (4 * β * |M.a i j|) - 1) / 2 else 0) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hj_bound j) ENNReal.toReal_nonneg
    _ = (Fintype.card V : ℝ)⁻¹ * ∑ j : V, ((1 - if z j ≠ z' j then 1 else 0) +
          if j ∈ M.neighborFinset i then (Real.exp (4 * β * |M.a i j|) - 1) / 2 else 0) := by
        simp only [hunif, Finset.mul_sum]
    _ = (Fintype.card V : ℝ)⁻¹ * (Fintype.card V - 1 + localInfluence M β i / 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
    _ ≤ (Fintype.card V : ℝ)⁻¹ * (Fintype.card V - 1 + maxLocalInfluence M β / 2) := by
        gcongr
        exact localInfluence_le_maxLocalInfluence M β i
    _ = 1 - localContractionRate M β := by
        unfold localContractionRate
        field_simp
        ring

/-- One-step path-coupling contraction (`eq:finalexpecbound`, `main.tex:175-180`):
`E[ρ(X_1, Y_1)] ≤ (1 - α) ρ(z, z') ≤ exp(-α) ρ(z, z')`. -/
theorem exists_coupling_worldlineHeatBath [DecidableEq V] [Nonempty V] {β : ℝ} {L : ℕ}
    (hβ : 0 ≤ β) (hM : M.IsStoquastic) {z z' : Config V L} (hzz' : hammingDist z z' = 1) :
    ∃ ω : PMF (Config V L × Config V L),
      ω.map Prod.fst = worldlineHeatBath M β L hβ hM z ∧
      ω.map Prod.snd = worldlineHeatBath M β L hβ hM z' ∧
      ∑ p, (ω p).toReal * (hammingDist p.1 p.2 : ℝ) ≤
        (1 - contractionRate M β) * (hammingDist z z' : ℝ) ∧
      ∑ p, (ω p).toReal * (hammingDist p.1 p.2 : ℝ) ≤
        Real.exp (-contractionRate M β) * (hammingDist z z' : ℝ) := by
  obtain ⟨ω, h1, h2, h3⟩ := exists_coupling_worldlineHeatBath_local M hβ hM hzz'
  have hle : 1 - localContractionRate M β ≤ 1 - contractionRate M β := by
    linarith [contractionRate_le_localContractionRate M hβ]
  have h4 : ∑ p, (ω p).toReal * (hammingDist p.1 p.2 : ℝ) ≤
      (1 - contractionRate M β) * (hammingDist z z' : ℝ) :=
    h3.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
  have h5 : (1 - contractionRate M β) * (hammingDist z z' : ℝ) ≤
      Real.exp (-contractionRate M β) * (hammingDist z z' : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-contractionRate M β)])
      (Nat.cast_nonneg _)
  exact ⟨ω, h1, h2, h4, h4.trans h5⟩

/-- Distance to stationarity under the tightened per-site contraction rate (`main.tex:190`). -/
theorem distToStationary_worldlineHeatBath_le_local [DecidableEq V] [Nonempty V] {β : ℝ} {L : ℕ}
    (hβ : 0 ≤ β) (hM : M.IsStoquastic) (t : ℕ) :
    (worldlineHeatBath M β L hβ hM).distToStationary (pimcPMF M β L hβ hM) t ≤
      (1 - localContractionRate M β) ^ t * Fintype.card V := by
  have hκ : 0 ≤ 1 - localContractionRate M β := by
    linarith [localContractionRate_le_one M hβ]
  exact (isStationary_worldlineHeatBath M hβ hM).distToStationary_le_of_pathCoupling
    (isPathMetric_hammingDist (β := fun _ : V ↦ Worldline L)) hκ
    (fun _ _ hzz' ↦ exists_coupling_worldlineHeatBath_local M hβ hM hzz')
    (fun z z' ↦ hammingDist_config_le z z') t

/-- Exponential decay of distance to stationarity (`main.tex:124, 183, 190`). -/
theorem distToStationary_worldlineHeatBath_le_exp_local [DecidableEq V] [Nonempty V] {β : ℝ}
    {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic) (t : ℕ) :
    (worldlineHeatBath M β L hβ hM).distToStationary (pimcPMF M β L hβ hM) t ≤
      Real.exp (-(localContractionRate M β * t)) * Fintype.card V := by
  have hκ : 0 ≤ 1 - localContractionRate M β := by
    linarith [localContractionRate_le_one M hβ]
  calc (worldlineHeatBath M β L hβ hM).distToStationary (pimcPMF M β L hβ hM) t
      ≤ (1 - localContractionRate M β) ^ t * Fintype.card V :=
        distToStationary_worldlineHeatBath_le_local M hβ hM t
    _ ≤ (Real.exp (-localContractionRate M β)) ^ t * Fintype.card V := by
        gcongr
        linarith [Real.add_one_le_exp (-localContractionRate M β)]
    _ = Real.exp (-(localContractionRate M β * t)) * Fintype.card V := by
        rw [← Real.exp_nat_mul]
        congr 2
        ring

/-- Rapid mixing bound under the tightened per-site contraction rate (`main.tex:190`). -/
theorem mixingTime_worldlineHeatBath_le_local [DecidableEq V] [Nonempty V] {β : ℝ} {L : ℕ}
    (hβ : 0 ≤ β) (hM : M.IsStoquastic) (hα : 0 < localContractionRate M β)
    {ε : ℝ} (hε : 0 < ε) :
    (worldlineHeatBath M β L hβ hM).mixingTime (pimcPMF M β L hβ hM) ε ≤
      (⌈(Real.log (Fintype.card V) - Real.log ε) / localContractionRate M β⌉₊ : ℕ) :=
  (isStationary_worldlineHeatBath M hβ hM).mixingTime_le_of_pathCoupling
    (isPathMetric_hammingDist (β := fun _ : V ↦ Worldline L))
    (κ := 1 - localContractionRate M β)
    (by linarith [localContractionRate_le_one M hβ]) hα
    (by linarith [Real.add_one_le_exp (-localContractionRate M β)])
    (fun _ _ hzz' ↦ exists_coupling_worldlineHeatBath_local M hβ hM hzz')
    (Nat.cast_pos.2 Fintype.card_pos) (fun z z' ↦ hammingDist_config_le z z') hε

/-- Distance to stationarity under the uniform contraction rate (`main.tex:183`). -/
theorem distToStationary_worldlineHeatBath_le_exp [DecidableEq V] [Nonempty V] {β : ℝ} {L : ℕ}
    (hβ : 0 ≤ β) (hM : M.IsStoquastic) (t : ℕ) :
    (worldlineHeatBath M β L hβ hM).distToStationary (pimcPMF M β L hβ hM) t ≤
      Real.exp (-(contractionRate M β * t)) * Fintype.card V := by
  refine (distToStationary_worldlineHeatBath_le_exp_local M hβ hM t).trans ?_
  gcongr
  exact contractionRate_le_localContractionRate M hβ

/-- Rapid mixing bound under any positive uniform contraction rate (`main.tex:126, 183`). -/
theorem mixingTime_worldlineHeatBath_le [DecidableEq V] [Nonempty V] {β : ℝ} {L : ℕ}
    (hβ : 0 ≤ β) (hM : M.IsStoquastic) (hα : 0 < contractionRate M β)
    {ε : ℝ} (hε : 0 < ε) :
    (worldlineHeatBath M β L hβ hM).mixingTime (pimcPMF M β L hβ hM) ε ≤
      (⌈(Real.log (Fintype.card V) - Real.log ε) / contractionRate M β⌉₊ : ℕ) :=
  (isStationary_worldlineHeatBath M hβ hM).mixingTime_le_of_pathCoupling
    (isPathMetric_hammingDist (β := fun _ : V ↦ Worldline L))
    (κ := 1 - contractionRate M β)
    (by linarith [contractionRate_le_one M hβ]) hα
    (by linarith [Real.add_one_le_exp (-contractionRate M β)])
    (fun _ _ hzz' ↦
      let ⟨ω, h1, h2, h3, _⟩ := exists_coupling_worldlineHeatBath M hβ hM hzz'
      ⟨ω, h1, h2, h3⟩)
    (Nat.cast_pos.2 Fintype.card_pos) (fun z z' ↦ hammingDist_config_le z z') hε

/-- Strict total-variation bound (`d(t) < ε`, matching `main.tex:104`) whenever
`t > (log n - log ε) / α`. -/
theorem distToStationary_worldlineHeatBath_lt_of_gt [DecidableEq V] [Nonempty V] {β : ℝ} {L : ℕ}
    (hβ : 0 ≤ β) (hM : M.IsStoquastic) (hα : 0 < contractionRate M β)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : (Real.log (Fintype.card V) - Real.log ε) / contractionRate M β < t) :
    (worldlineHeatBath M β L hβ hM).distToStationary (pimcPMF M β L hβ hM) t < ε := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hmul : Real.log (Fintype.card V) - Real.log ε < contractionRate M β * t := by
    linarith [(div_lt_iff₀ hα).mp ht]
  refine lt_of_le_of_lt (distToStationary_worldlineHeatBath_le_exp M hβ hM t) ?_
  calc Real.exp (-(contractionRate M β * t)) * Fintype.card V
      = Real.exp (-(contractionRate M β * t) + Real.log (Fintype.card V)) := by
        rw [Real.exp_add, Real.exp_log hn]
    _ < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

/-- Rapid mixing under the strict logarithmic threshold (`eq:finalcondbound`, `main.tex:185`,
repaired with strict `<`). -/
theorem mixingTime_worldlineHeatBath_le_of_lt_log_threshold [DecidableEq V] [Nonempty V]
    {β : ℝ} {L : ℕ} (hβ0 : 0 ≤ β) (hM : M.IsStoquastic)
    (hΔ : 0 < M.maxDegree) (hJ : 0 < M.maxCoupling)
    (hβ : β < (1 / (4 * M.maxCoupling)) * Real.log (2 / (M.maxDegree : ℝ) + 1))
    {ε : ℝ} (hε : 0 < ε) :
    (worldlineHeatBath M β L hβ0 hM).mixingTime (pimcPMF M β L hβ0 hM) ε ≤
      (⌈(Real.log (Fintype.card V) - Real.log ε) / contractionRate M β⌉₊ : ℕ) :=
  mixingTime_worldlineHeatBath_le M hβ0 hM
    (contractionRate_pos_of_lt_log_threshold M hΔ hJ hβ) hε

/-- **Main Rapid Mixing Theorem** (`eq:thresholdTemp`, `main.tex:45-50, 188`, division-free form):
whenever `2 β J (Δ + 2) ≤ 1`, the worldline heat-bath PIMC Markov chain mixes in
`t_mix(ε) ≤ ⌈n (Δ + 1) log(n / ε)⌉₊ = O(n log(n / ε))` steps. -/
theorem mixingTime_worldlineHeatBath_le_of_threshold_mul [DecidableEq V] [Nonempty V]
    {β : ℝ} {L : ℕ} (hβ0 : 0 ≤ β) (hM : M.IsStoquastic)
    (hth : 2 * β * M.maxCoupling * ((M.maxDegree : ℝ) + 2) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    (worldlineHeatBath M β L hβ0 hM).mixingTime (pimcPMF M β L hβ0 hM) ε ≤
      (⌈(Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1) *
        Real.log ((Fintype.card V : ℝ) / ε)⌉₊ : ℕ) := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hαge := contractionRate_ge_of_threshold M hβ0 hth
  have hαpos : 0 < contractionRate M β := lt_of_lt_of_le (by positivity) hαge
  have hmain := mixingTime_worldlineHeatBath_le M (L := L) hβ0 hM hαpos hε
  refine hmain.trans ?_
  rw [ENat.natCast_le_natCast]
  rcases le_or_gt 0 (Real.log (Fintype.card V) - Real.log ε) with hlog | hlog
  · apply Nat.ceil_mono
    rw [Real.log_div hn.ne' hε.ne', div_le_iff₀ hαpos]
    have hmul := mul_le_mul_of_nonneg_left hαge (by positivity :
      0 ≤ (Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1) *
        (Real.log (Fintype.card V) - Real.log ε))
    have hsimp : (Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1) *
        (Real.log (Fintype.card V) - Real.log ε) *
        (1 / ((Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1))) =
        Real.log (Fintype.card V) - Real.log ε := by
      field_simp
    linarith
  · have hzero : ⌈(Real.log (Fintype.card V) - Real.log ε) / contractionRate M β⌉₊ = 0 :=
      Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hlog.le hαpos.le)
    rw [hzero]
    exact Nat.zero_le _

/-- **Main Rapid Mixing Theorem** (`eq:thresholdTemp`, `main.tex:49`, explicit division form):
whenever `0 < J` and `β ≤ 1 / (2 J (Δ + 2))`,
`t_mix(ε) ≤ ⌈n (Δ + 1) log(n / ε)⌉₊`. -/
theorem mixingTime_worldlineHeatBath_le_of_threshold [DecidableEq V] [Nonempty V]
    {β : ℝ} {L : ℕ} (hβ0 : 0 ≤ β) (hM : M.IsStoquastic) (hJ : 0 < M.maxCoupling)
    (hβ : β ≤ 1 / (2 * M.maxCoupling * ((M.maxDegree : ℝ) + 2)))
    {ε : ℝ} (hε : 0 < ε) :
    (worldlineHeatBath M β L hβ0 hM).mixingTime (pimcPMF M β L hβ0 hM) ε ≤
      (⌈(Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1) *
        Real.log ((Fintype.card V : ℝ) / ε)⌉₊ : ℕ) :=
  mixingTime_worldlineHeatBath_le_of_threshold_mul M hβ0 hM
    (threshold_mul_le_one_of_le_div M hJ hβ) hε

/-- **Single-replica marginal sampling bound** (`main.tex:45, 81`): after
`t ≥ n (Δ + 1) log(n / ε)` worldline heat-bath steps from any initial configuration `z₀`,
the single-replica marginal at slice `k` is within total variation distance `ε` of the exact
Trotter marginal `(pimcPMF).map (fun c ↦ replica c k)`. -/
theorem dist_marginal_worldlineHeatBath_le_of_threshold [DecidableEq V] [Nonempty V]
    {β : ℝ} {L : ℕ} (hβ0 : 0 ≤ β) (hM : M.IsStoquastic)
    (hth : 2 * β * M.maxCoupling * ((M.maxDegree : ℝ) + 2) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ}
    (ht : (Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1) *
      Real.log ((Fintype.card V : ℝ) / ε) ≤ t)
    (k : Fin L) (z₀ : Config V L) :
    dist (((worldlineHeatBath M β L hβ0 hM ^ t) z₀).map (fun c ↦ replica c k))
      ((pimcPMF M β L hβ0 hM).map (fun c ↦ replica c k)) ≤ ε := by
  refine (dist_map_le _ _ _).trans ?_
  refine (dist_le_distToStationary (worldlineHeatBath M β L hβ0 hM)
    (pimcPMF M β L hβ0 hM) t z₀).trans ?_
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hαge := contractionRate_ge_of_threshold M hβ0 hth
  have hαt : Real.log ((Fintype.card V : ℝ) / ε) ≤ contractionRate M β * t := by
    have h1 : Real.log ((Fintype.card V : ℝ) / ε) ≤
        (1 / ((Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1))) * t := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have h2 : (1 / ((Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1))) * t ≤
        contractionRate M β * t :=
      mul_le_mul_of_nonneg_right hαge (Nat.cast_nonneg t)
    exact h1.trans h2
  calc (worldlineHeatBath M β L hβ0 hM).distToStationary (pimcPMF M β L hβ0 hM) t
      ≤ Real.exp (-(contractionRate M β * t)) * Fintype.card V :=
        distToStationary_worldlineHeatBath_le_exp M hβ0 hM t
    _ ≤ Real.exp (-Real.log ((Fintype.card V : ℝ) / ε)) * Fintype.card V := by
        gcongr
    _ = ε := by
        rw [Real.exp_neg, Real.exp_log (div_pos hn hε), inv_div]
        field_simp

end RapidMixing

/-! ### Telescoping Partition-Function Approximation (`main.tex:30, 45`) -/

section PartitionApproximation

variable {V : Type*} [Fintype V] [DecidableEq V] (M : TransverseIsingModel V)

/-- Exact decoupled partition function at `s = 0` (`H_z = 0`): for `L > 0`,
`trotterCoshFactor M β L * pimcPartition (M.scaleClassical 0) β L = ∏ j, 2 * cosh (β * Γ_j)`. -/
theorem trotterCoshFactor_mul_pimcPartition_scaleClassical_zero (β : ℝ) {L : ℕ} (hL : 0 < L) :
    trotterCoshFactor M β L * pimcPartition (M.scaleClassical 0) β L =
      ∏ j : V, (2 * Real.cosh (β * M.Γ j)) := by
  have hcf : trotterCoshFactor (M.scaleClassical 0) β L = trotterCoshFactor M β L :=
    trotterCoshFactor_scaleClassical M 0 β L
  have htr := trotterOperator_trace_eq (M.scaleClassical 0) β hL
  rw [hcf] at htr
  have hdiag0 : (M.scaleClassical 0).diagHamiltonian = 0 := by
    rw [(M.scaleClassical 0).diagHamiltonian_eq_diagonal]
    ext z z'
    simp [Matrix.diagonal_apply, TransverseIsingModel.classicalEnergy_scaleClassical]
  have hstep : trotterStep (M.scaleClassical 0) β L =
      NormedSpace.exp (-((β / L : ℝ) : ℂ) • M.transverseHamiltonian) := by
    have htr_eq : (M.scaleClassical 0).transverseHamiltonian = M.transverseHamiltonian :=
      M.transverseHamiltonian_scaleClassical 0
    rw [trotterStep_eq, hdiag0, smul_zero, NormedSpace.exp_zero, one_mul, htr_eq]
  have hpow : trotterOperator (M.scaleClassical 0) β L =
      NormedSpace.exp (-(β : ℂ) • M.transverseHamiltonian) := by
    rw [trotterOperator_eq, hstep, ← Matrix.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    push_cast
    field_simp
  have htr2 : (trotterOperator (M.scaleClassical 0) β L).trace =
      ((∏ j : V, (2 * Real.cosh (β * M.Γ j)) : ℝ) : ℂ) := by
    rw [hpow]
    simp only [Matrix.trace, Matrix.diag]
    simp_rw [exp_transverseHamiltonian_apply]
    have hdiag_term : ∀ z : V → Bool,
        (((∏ j : V, Real.cosh (β * M.Γ j)) *
          ∏ j : V, (Real.tanh (β * M.Γ j)) ^ (if z j ≠ z j then 1 else 0) : ℝ) : ℂ) =
        ((∏ j : V, Real.cosh (β * M.Γ j) : ℝ) : ℂ) := fun z ↦ by
      simp
    simp_rw [hdiag_term]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hce : ((trotterCoshFactor M β L * pimcPartition (M.scaleClassical 0) β L : ℝ) : ℂ) =
      ((∏ j : V, (2 * Real.cosh (β * M.Γ j)) : ℝ) : ℂ) :=
    htr.symm.trans htr2
  exact Complex.ofReal_injective hce

/-- Ratio of PIMC partition functions at adjacent classical-coupling scales `s₁, s₂` as an
expectation under `pimcPMF (M.scaleClassical s₁)` (`main.tex:30, 45`). -/
theorem pimcPartition_ratio_eq_expect {β : ℝ} {L : ℕ} (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (s₁ s₂ : ℝ) :
    pimcPartition (M.scaleClassical s₂) β L / pimcPartition (M.scaleClassical s₁) β L =
      ∑ z : Config V L,
        (pimcPMF (M.scaleClassical s₁) β L hβ (hM.scaleClassical s₁) z).toReal *
          Real.exp (-(β / L) * (s₂ - s₁) * configEnergy M z) := by
  have hZ1 := pimcPartition_pos (M.scaleClassical s₁) hβ (hM.scaleClassical s₁) L
  rw [pimcPartition_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [pimcPMF_apply_toReal, pimcWeight_eq, pimcWeight_eq, configEnergy_scaleClassical,
    configEnergy_scaleClassical]
  have hΓ : ∀ j : V, (M.scaleClassical s₂).Γ j = (M.scaleClassical s₁).Γ j := fun j ↦ by
    rw [M.scaleClassical_Γ, M.scaleClassical_Γ]
  simp_rw [hΓ]
  have hexp : Real.exp (-(β / L) * (s₂ * configEnergy M z)) =
      Real.exp (-(β / L) * (s₁ * configEnergy M z)) *
        Real.exp (-(β / L) * (s₂ - s₁) * configEnergy M z) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

omit [DecidableEq V] in
/-- The high-temperature threshold is preserved for every intermediate model `M.scaleClassical s`
with `s ∈ [0, 1]`. -/
theorem threshold_scaleClassical_of_mem_Icc {β s : ℝ} (hβ : 0 ≤ β) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hth : 2 * β * M.maxCoupling * ((M.maxDegree : ℝ) + 2) ≤ 1) :
    2 * β * (M.scaleClassical s).maxCoupling * (((M.scaleClassical s).maxDegree : ℝ) + 2) ≤ 1 := by
  rw [M.maxCoupling_scaleClassical, abs_of_nonneg hs0]
  have hdeg : ((M.scaleClassical s).maxDegree : ℝ) ≤ M.maxDegree :=
    Nat.cast_le.mpr (M.maxDegree_scaleClassical_le s)
  have hJ := M.maxCoupling_nonneg
  calc 2 * β * (s * M.maxCoupling) * (((M.scaleClassical s).maxDegree : ℝ) + 2)
      ≤ 2 * β * (1 * M.maxCoupling) * ((M.maxDegree : ℝ) + 2) := by
        gcongr
    _ = 2 * β * M.maxCoupling * ((M.maxDegree : ℝ) + 2) := by ring
    _ ≤ 1 := hth

/-- Telescoping partition-function ratio observable at cooling step `m ≥ 1`. -/
noncomputable def coolingRatioObs (β : ℝ) (L m : ℕ) (z : Config V L) : ℝ :=
  Real.exp (-(β / (L * m)) * configEnergy M z)

/-- Stage empirical mean of `coolingRatioObs` across `a` independent samples. -/
noncomputable def coolingStageMean (β : ℝ) (L m a : ℕ) (xs : Fin a → Config V L) : ℝ :=
  (∑ r : Fin a, coolingRatioObs M β L m (xs r)) / a

/-- Full telescoping product estimator for `pimcPartition M β L` across `m` cooling stages and
`a` samples per stage. -/
noncomputable def partitionEstimate (β : ℝ) (L m a : ℕ)
    (xs : Fin m → Fin a → Config V L) : ℝ :=
  pimcPartition (M.scaleClassical 0) β L * ∏ r : Fin m, coolingStageMean M β L m a (xs r)

/-- Joint sampling distribution running `t` steps of `worldlineHeatBath` independently `a` times
at each cooling stage `s_r = r / m` starting from `z₀`. -/
noncomputable def partitionSamplerPMF [Nonempty V] (β : ℝ) (L m t a : ℕ) (hβ : 0 ≤ β)
    (hM : M.IsStoquastic) (z₀ : Config V L) : PMF (Fin m → Fin a → Config V L) :=
  Cslib.Probability.PMF.pi fun r : Fin m ↦
    Cslib.Probability.PMF.pi fun _ : Fin a ↦
      ((worldlineHeatBath (M.scaleClassical ((r : ℝ) / m)) β L hβ
        (hM.scaleClassical _)) ^ t) z₀

/-- **Partition-function approximation from rapid mixing** (`main.tex:30, 45`): at any inverse
temperature satisfying `2 β J (Δ + 2) ≤ 1`, choosing `m ≥ β ((1/2) n Δ J + n B)` cooling stages,
`t ≥ n (Δ + 1) log(12 e² m n / ε)` Markov chain steps per sample, and
`a ≥ 12 e⁴ m / (η ε²)` samples per stage produces a `(1 ± ε)` multiplicative estimate of
`pimcPartition M β L` with probability at least `1 - η`. -/
theorem le_toOuterMeasure_partitionEstimate [Nonempty V] {β : ℝ} {L m t a : ℕ}
    (hβ : 0 ≤ β) (hM : M.IsStoquastic)
    (hth : 2 * β * M.maxCoupling * ((M.maxDegree : ℝ) + 2) ≤ 1)
    (hm : 0 < m)
    (hmE : β * ((1 / 2 : ℝ) * (Fintype.card V : ℝ) * (M.maxDegree : ℝ) * M.maxCoupling +
      (Fintype.card V : ℝ) * M.maxField) ≤ m)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (ht : (Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1) *
      Real.log (12 * Real.exp 2 * (m : ℝ) * (Fintype.card V : ℝ) / ε) ≤ t)
    (ha : 12 * Real.exp 4 * (m : ℝ) ≤ η * ε ^ 2 * (a : ℝ))
    (z₀ : Config V L) :
    1 - η ≤ ((partitionSamplerPMF M β L m t a hβ hM z₀).toOuterMeasure
      {xs | (1 - ε) * pimcPartition M β L ≤ partitionEstimate M β L m a xs ∧
        partitionEstimate M β L m a xs ≤ (1 + ε) * pimcPartition M β L}).toReal := by
  rcases le_or_gt 1 η with hη1 | hη1
  · exact (sub_nonpos.mpr hη1).trans ENNReal.toReal_nonneg
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn0 : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun h ↦ by
    simp only [h, Nat.cast_zero, mul_zero] at ha
    have : 0 < 12 * Real.exp 4 * (m : ℝ) := by positivity
    linarith
  have ha0' : (0 : ℝ) < a := Nat.cast_pos.2 ha0
  set Emax : ℝ := (1 / 2 : ℝ) * (Fintype.card V : ℝ) * (M.maxDegree : ℝ) * M.maxCoupling +
    (Fintype.card V : ℝ) * M.maxField
  -- Step 1: Bound the stage observable `coolingRatioObs ∈ [exp(-1), exp(1)]`.
  have hobs_bounds : ∀ z : Config V L,
      Real.exp (-1) ≤ coolingRatioObs M β L m z ∧ coolingRatioObs M β L m z ≤ Real.exp 1 := by
    intro z
    unfold coolingRatioObs
    have hE : |-(β / (L * m)) * configEnergy M z| ≤ 1 := by
      by_cases hL : L = 0
      · subst hL; simp
      · have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero hL)
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ β / (L * m)), configEnergy_eq]
        have hcE : |∑ k : Fin L, M.classicalEnergy (replica z k)| ≤ (L : ℝ) * Emax := by
          calc |∑ k : Fin L, M.classicalEnergy (replica z k)|
              ≤ ∑ k : Fin L, |M.classicalEnergy (replica z k)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k : Fin L, Emax :=
                Finset.sum_le_sum fun k _ ↦ M.abs_classicalEnergy_le (replica z k)
            _ = (L : ℝ) * Emax := by simp
        calc (β / (L * m)) * |∑ k : Fin L, M.classicalEnergy (replica z k)|
            ≤ (β / (L * m)) * ((L : ℝ) * Emax) :=
              mul_le_mul_of_nonneg_left hcE (by positivity)
          _ = (β * Emax) / m := by field_simp
          _ ≤ 1 := (div_le_one hm0).mpr hmE
    have habs := abs_le.mp hE
    exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩
  -- Step 2: True stage ratios `r k` telescope to `Z(1) / Z(0)`.
  let s : ℕ → ℝ := fun k ↦ (k : ℝ) / m
  let r : Fin m → ℝ := fun k ↦
    pimcPartition (M.scaleClassical (s (k.val + 1))) β L /
      pimcPartition (M.scaleClassical (s k.val)) β L
  let πs : Fin m → PMF (Config V L) := fun k ↦
    pimcPMF (M.scaleClassical (s k.val)) β L hβ (hM.scaleClassical _)
  let μ : Fin m → PMF (Config V L) := fun k ↦
    ((worldlineHeatBath (M.scaleClassical (s k.val)) β L hβ (hM.scaleClassical _)) ^ t) z₀
  have hr_eq : ∀ k : Fin m,
      r k = ∑ z : Config V L, (πs k z).toReal * coolingRatioObs M β L m z := by
    intro k
    dsimp only [r, πs, s]
    rw [pimcPartition_ratio_eq_expect M hβ hM]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    congr 1
    unfold coolingRatioObs
    congr 1
    have hdiff : ((k.val + 1 : ℕ) : ℝ) / m - (k.val : ℝ) / m = 1 / m := by
      push_cast; field_simp; ring
    rw [hdiff]
    ring
  have hr_bounds : ∀ k : Fin m, Real.exp (-1) ≤ r k ∧ r k ≤ Real.exp 1 := fun k ↦ by
    rw [hr_eq k]
    constructor
    · calc Real.exp (-1) = ∑ z : Config V L, (πs k z).toReal * Real.exp (-1) := by
            rw [← Finset.sum_mul, sum_toReal, one_mul]
        _ ≤ ∑ z : Config V L, (πs k z).toReal * coolingRatioObs M β L m z :=
            Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left (hobs_bounds z).1 ENNReal.toReal_nonneg
    · calc ∑ z : Config V L, (πs k z).toReal * coolingRatioObs M β L m z
          ≤ ∑ z : Config V L, (πs k z).toReal * Real.exp 1 :=
            Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_left (hobs_bounds z).2 ENNReal.toReal_nonneg
        _ = Real.exp 1 := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have htel : pimcPartition (M.scaleClassical 0) β L * ∏ k : Fin m, r k = pimcPartition M β L := by
    have hprod : ∏ k : Fin m, r k =
        pimcPartition (M.scaleClassical (s m)) β L /
          pimcPartition (M.scaleClassical (s 0)) β L := by
      have hpos : ∀ j : ℕ, pimcPartition (M.scaleClassical (s j)) β L ≠ 0 := fun j ↦
        (pimcPartition_pos (M.scaleClassical (s j)) hβ (hM.scaleClassical _) L).ne'
      let F : ℕ → ℝ := fun j ↦ pimcPartition (M.scaleClassical (s j)) β L
      have hrange : ∀ n : ℕ, ∏ i ∈ Finset.range n, (F (i + 1) / F i) = F n / F 0 := by
        intro n
        induction n with
        | zero => rw [Finset.prod_range_zero, div_self (hpos 0)]
        | succ n ih =>
          rw [Finset.prod_range_succ, ih]
          have hFn : F n ≠ 0 := hpos n
          field_simp
      calc ∏ k : Fin m, r k
          = ∏ i ∈ Finset.range m, (F (i + 1) / F i) :=
            Fin.prod_univ_eq_prod_range (fun i ↦ F (i + 1) / F i) m
        _ = F m / F 0 := hrange m
    rw [hprod]
    have hs0 : s 0 = 0 := by simp [s]
    have hsm : s m = 1 := by simp [s, hm0.ne']
    rw [hs0, hsm, M.scaleClassical_one, mul_div_cancel₀ _
      (pimcPartition_pos (M.scaleClassical 0) hβ (hM.scaleClassical 0) L).ne']
  -- Step 3: Stage mixing error `dist (μ k) (πs k) ≤ ε / (12 e² m)`.
  set δ : ℝ := ε / (12 * Real.exp 2 * m) with hδdef
  have hδpos : 0 < δ := by positivity
  have hmix : ∀ k : Fin m, dist (μ k) (πs k) ≤ δ := fun k ↦ by
    have hsk0 : 0 ≤ s k.val := by dsimp only [s]; positivity
    have hsk1 : s k.val ≤ 1 := by
      dsimp only [s]
      exact (div_le_one hm0).mpr (Nat.cast_le.mpr k.isLt.le)
    have hthk := threshold_scaleClassical_of_mem_Icc M hβ hsk0 hsk1 hth
    have hαge := contractionRate_ge_of_threshold (M.scaleClassical (s k.val)) hβ hthk
    have hdeg_le : ((M.scaleClassical (s k.val)).maxDegree : ℝ) ≤ M.maxDegree :=
      Nat.cast_le.mpr (M.maxDegree_scaleClassical_le _)
    have hαge' : 1 / ((Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1)) ≤
        contractionRate (M.scaleClassical (s k.val)) β := by
      refine le_trans ?_ hαge
      gcongr
    have hlog_eq : Real.log ((Fintype.card V : ℝ) / δ) =
        Real.log (12 * Real.exp 2 * (m : ℝ) * (Fintype.card V : ℝ) / ε) := by
      congr 1; dsimp only [δ]; field_simp
    have hαt : Real.log ((Fintype.card V : ℝ) / δ) ≤
        contractionRate (M.scaleClassical (s k.val)) β * t := by
      rw [hlog_eq]
      calc Real.log (12 * Real.exp 2 * (m : ℝ) * (Fintype.card V : ℝ) / ε)
          ≤ (1 / ((Fintype.card V : ℝ) * ((M.maxDegree : ℝ) + 1))) * t := by
            rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
            linarith
        _ ≤ contractionRate (M.scaleClassical (s k.val)) β * t :=
            mul_le_mul_of_nonneg_right hαge' (Nat.cast_nonneg t)
    refine (dist_le_distToStationary _ _ t z₀).trans ?_
    let Pk := worldlineHeatBath (M.scaleClassical (s k.val)) β L hβ (hM.scaleClassical _)
    calc Pk.distToStationary (πs k) t
        ≤ Real.exp (-(contractionRate (M.scaleClassical (s k.val)) β * t)) * Fintype.card V :=
          distToStationary_worldlineHeatBath_le_exp _ hβ _ t
      _ ≤ Real.exp (-Real.log ((Fintype.card V : ℝ) / δ)) * Fintype.card V := by gcongr
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log (div_pos hn0 hδpos), inv_div]
          field_simp
  -- Step 4: Stage expectations `p k` are within relative error `ε / (6 m)` of `r k`.
  let p : Fin m → ℝ := fun k ↦ ∑ z : Config V L, (μ k z).toReal * coolingRatioObs M β L m z
  have hp_diff : ∀ k : Fin m, |p k - r k| ≤ ε / (6 * m) * r k := fun k ↦ by
    have hbd := abs_expect_sub_expect_le_two_mul_dist (μ k) (πs k) (coolingRatioObs M β L m)
      (B := Real.exp 1) (fun z ↦ by
        rw [abs_of_nonneg (le_trans (Real.exp_pos (-1)).le (hobs_bounds z).1)]
        exact (hobs_bounds z).2)
    rw [← hr_eq k] at hbd
    have h2e : 2 * Real.exp 1 * δ = ε / (6 * m) * Real.exp (-1) := by
      dsimp only [δ]
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have hexp1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      rw [hexp2, hexp1]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp
      ring
    calc |p k - r k| ≤ 2 * Real.exp 1 * dist (μ k) (πs k) := hbd
      _ ≤ 2 * Real.exp 1 * δ := mul_le_mul_of_nonneg_left (hmix k) (by positivity)
      _ = ε / (6 * m) * Real.exp (-1) := h2e
      _ ≤ ε / (6 * m) * r k := mul_le_mul_of_nonneg_left (hr_bounds k).1 (by positivity)
  -- Step 5: Mean & second-moment Chebyshev bound on the product estimator `W = ∏ coolingStageMean`.
  set P := partitionSamplerPMF M β L m t a hβ hM z₀
  let W : (Fin m → Fin a → Config V L) → ℝ :=
    fun xs ↦ ∏ k : Fin m, coolingStageMean M β L m a (xs k)
  have hmean_stage (k : Fin m) :
      ∑ ys : Fin a → Config V L, ((Cslib.Probability.PMF.pi fun _ : Fin a ↦ μ k) ys).toReal *
        coolingStageMean M β L m a ys = p k := by
    simp only [coolingStageMean, mul_div_assoc', ← Finset.sum_div]
    rw [sum_pi_mul_sum (fun _ : Fin a ↦ μ k) fun _ z ↦ coolingRatioObs M β L m z]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [p]
    field_simp
  have hsq_stage (k : Fin m) :
      ∑ ys : Fin a → Config V L, ((Cslib.Probability.PMF.pi fun _ : Fin a ↦ μ k) ys).toReal *
        coolingStageMean M β L m a ys ^ 2 ≤
      p k ^ 2 + (Real.exp 2) / a := by
    have h2 : ∑ z : Config V L, (μ k z).toReal * coolingRatioObs M β L m z ^ 2 ≤ Real.exp 2 := by
      calc ∑ z : Config V L, (μ k z).toReal * coolingRatioObs M β L m z ^ 2
          ≤ ∑ z : Config V L, (μ k z).toReal * Real.exp 2 := by
            refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have h1 := (hobs_bounds z).2
            have h0 : 0 ≤ coolingRatioObs M β L m z :=
              le_trans (Real.exp_pos _).le (hobs_bounds z).1
            calc coolingRatioObs M β L m z ^ 2 ≤ Real.exp 1 ^ 2 :=
                  pow_le_pow_left₀ h0 h1 2
              _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp 2 := by rw [← Finset.sum_mul, sum_toReal, one_mul]
    simp only [coolingStageMean, div_pow, mul_div_assoc', ← Finset.sum_div]
    rw [sum_pi_mul_sum_sq (μ k) (coolingRatioObs M β L m), Fintype.card_fin]
    have hnum : (a : ℝ) * ∑ z, (μ k z).toReal * coolingRatioObs M β L m z ^ 2 +
        ((a : ℝ) * ((a : ℝ) - 1)) * p k ^ 2 ≤
        (a : ℝ) * Real.exp 2 + (a : ℝ) ^ 2 * p k ^ 2 := by
      have hp2 : 0 ≤ p k ^ 2 := sq_nonneg _
      nlinarith
    calc ((a : ℝ) * ∑ z, (μ k z).toReal * coolingRatioObs M β L m z ^ 2 +
            ((a : ℝ) * ((a : ℝ) - 1)) * p k ^ 2) / (a : ℝ) ^ 2
        ≤ ((a : ℝ) * Real.exp 2 + (a : ℝ) ^ 2 * p k ^ 2) / (a : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = p k ^ 2 + Real.exp 2 / a := by field_simp; ring
  have hEW : ∑ xs, (P xs).toReal * W xs = ∏ k : Fin m, p k := by
    change ∑ xs, ((Cslib.Probability.PMF.pi fun k : Fin m ↦
      Cslib.Probability.PMF.pi fun _ : Fin a ↦ μ k) xs).toReal *
      ∏ k : Fin m, coolingStageMean M β L m a (xs k) = _
    rw [sum_pi_mul_prod]
    exact Finset.prod_congr rfl fun k _ ↦ hmean_stage k
  have hEW2 : ∑ xs, (P xs).toReal * W xs ^ 2 ≤ ∏ k : Fin m, (p k ^ 2 + Real.exp 2 / a) := by
    change ∑ xs, ((Cslib.Probability.PMF.pi fun k : Fin m ↦
      Cslib.Probability.PMF.pi fun _ : Fin a ↦ μ k) xs).toReal *
      (∏ k : Fin m, coolingStageMean M β L m a (xs k)) ^ 2 ≤ _
    simp only [← Finset.prod_pow]
    rw [sum_pi_mul_prod (fun k : Fin m ↦ Cslib.Probability.PMF.pi fun _ : Fin a ↦ μ k)
      (fun k ys ↦ coolingStageMean M β L m a ys ^ 2)]
    exact Finset.prod_le_prod₀
      (fun k _ ↦ Finset.sum_nonneg fun ys _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      fun k _ ↦ hsq_stage k
  -- Step 6: Combine bias and relative variance bounds into Chebyshev's inequality.
  set R : ℝ := ∏ k : Fin m, r k
  set muW : ℝ := ∏ k : Fin m, p k
  have hRpos : 0 < R := Finset.prod_pos fun k _ ↦ lt_of_lt_of_le (Real.exp_pos _) (hr_bounds k).1
  set δb : ℝ := ε / (6 * (m : ℝ))
  have hmδb : (m : ℝ) * δb = ε / 6 := by dsimp only [δb]; field_simp
  have hδb0 : 0 ≤ δb := by dsimp only [δb]; positivity
  have hδb1 : δb ≤ 1 / 6 := by
    dsimp only [δb]
    rw [div_le_iff₀ (by positivity)]
    have hm1 : (1 : ℝ) ≤ m := mod_cast hm
    nlinarith
  have hp_lo (k : Fin m) : (1 - δb) * r k ≤ p k := by linarith [(abs_le.mp (hp_diff k)).1]
  have hp_hi (k : Fin m) : p k ≤ (1 + δb) * r k := by linarith [(abs_le.mp (hp_diff k)).2]
  have hp_pos (k : Fin m) : (5 / 6 : ℝ) * Real.exp (-1) ≤ p k := by
    have h1 : (5 / 6 : ℝ) ≤ 1 - δb := by linarith
    have h2 : Real.exp (-1) ≤ r k := (hr_bounds k).1
    calc (5 / 6 : ℝ) * Real.exp (-1) ≤ (1 - δb) * r k :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
      _ ≤ p k := hp_lo k
  have hmu_lo : (1 - ε / 6) * R ≤ muW := by
    have h1 : 1 - ε / 6 ≤ (1 - δb) ^ m := by
      have := one_add_mul_le_pow (a := -δb) (by linarith) m
      rw [← sub_eq_add_neg] at this
      linarith
    calc (1 - ε / 6) * R ≤ (1 - δb) ^ m * R := mul_le_mul_of_nonneg_right h1 hRpos.le
      _ = ∏ k : Fin m, (1 - δb) * r k := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ muW := Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (by linarith)
          (le_trans (Real.exp_pos _).le (hr_bounds k).1)) fun k _ ↦ hp_lo k
  have hmu_hi : muW ≤ (1 + ε / 3) * R := by
    have h1 : (1 + δb) ^ m ≤ 1 + ε / 3 := by
      have := Cslib.one_add_pow_le_one_add_two_mul hδb0 (N := m) (by linarith)
      linarith
    calc muW ≤ ∏ k : Fin m, (1 + δb) * r k :=
          Finset.prod_le_prod₀ (fun k _ ↦ le_trans (by positivity) (hp_pos k)) fun k _ ↦ hp_hi k
      _ = (1 + δb) ^ m * R := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (1 + ε / 3) * R := mul_le_mul_of_nonneg_right h1 hRpos.le
  have hmu_pos : 0 < muW := lt_of_lt_of_le (mul_pos (by linarith) hRpos) hmu_lo
  set y : ℝ := (36 / 25 : ℝ) * Real.exp 4 / a
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have h8my : 8 * (m : ℝ) * y ≤ η * ε ^ 2 := by
    dsimp only [y]
    have h1 : 8 * (m : ℝ) * ((36 / 25 : ℝ) * Real.exp 4 / a) =
        (288 / 25 : ℝ) * Real.exp 4 * m / a := by ring
    rw [h1, div_le_iff₀ ha0']
    have h2 : (288 / 25 : ℝ) * Real.exp 4 * m ≤ 12 * Real.exp 4 * m := by
      gcongr; norm_num
    linarith
  have hmy : (m : ℝ) * y ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε1 (n := 2)) hη.le
    linarith
  have hfac (k : Fin m) : p k ^ 2 + Real.exp 2 / a ≤ (1 + y) * p k ^ 2 := by
    have hp2_lo : (25 / 36 : ℝ) * Real.exp (-2) ≤ p k ^ 2 := by
      have hsq : ((5 / 6 : ℝ) * Real.exp (-1)) ^ 2 ≤ p k ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hp_pos k) 2
      have heq : ((5 / 6 : ℝ) * Real.exp (-1)) ^ 2 = (25 / 36 : ℝ) * Real.exp (-2) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      linarith
    have hprod : Real.exp 2 / a ≤ y * p k ^ 2 := by
      have hexp4 : Real.exp 4 * Real.exp (-2) = Real.exp 2 := by
        rw [← Real.exp_add]; norm_num
      calc Real.exp 2 / a = ((36 / 25 : ℝ) * Real.exp 4 / a) * ((25 / 36 : ℝ) * Real.exp (-2)) := by
            rw [show ((36 / 25 : ℝ) * Real.exp 4 / a) * ((25 / 36 : ℝ) * Real.exp (-2)) =
              (Real.exp 4 * Real.exp (-2)) / a by ring, hexp4]
        _ ≤ y * p k ^ 2 := mul_le_mul_of_nonneg_left hp2_lo hy0
    linarith
  have hW2 : ∑ xs, (P xs).toReal * W xs ^ 2 ≤ (1 + 2 * (m : ℝ) * y) * muW ^ 2 := by
    refine hEW2.trans ?_
    calc ∏ k : Fin m, (p k ^ 2 + Real.exp 2 / a)
        ≤ ∏ k : Fin m, ((1 + y) * p k ^ 2) :=
          Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k _ ↦ hfac k
      _ = (1 + y) ^ m * muW ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow]
      _ ≤ (1 + 2 * (m : ℝ) * y) * muW ^ 2 := by
          have h := Cslib.one_add_pow_le_one_add_two_mul hy0 (N := m) (by linarith)
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hvar : ∑ xs, (P xs).toReal * (W xs - muW) ^ 2 ≤ 2 * (m : ℝ) * y * muW ^ 2 := by
    have hexp : ∑ xs, (P xs).toReal * (W xs - muW) ^ 2 =
        ∑ xs, (P xs).toReal * W xs ^ 2 - muW ^ 2 := by
      have hterm (xs : Fin m → Fin a → Config V L) :
          (P xs).toReal * (W xs - muW) ^ 2 =
            (P xs).toReal * W xs ^ 2 - 2 * muW * ((P xs).toReal * W xs) +
              muW ^ 2 * (P xs).toReal := by ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_toReal, mul_one, hEW]
      ring
    rw [hexp]
    linarith [hW2]
  have hc : 0 < ε / 2 * muW := by positivity
  have hcheb := sum_mul_ite_le_sum_mul_sq_div P W muW hc
    (fun xs ↦ ε / 2 * muW ≤ |W xs - muW|) fun _ h ↦ h
  have hbad : (P.toOuterMeasure {xs | ε / 2 * muW ≤ |W xs - muW|}).toReal ≤ η := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    refine hcheb.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith [hvar, mul_le_mul_of_nonneg_right h8my (sq_nonneg muW)]
  set Good : Set (Fin m → Fin a → Config V L) :=
    {xs | (1 - ε) * pimcPartition M β L ≤ partitionEstimate M β L m a xs ∧
      partitionEstimate M β L m a xs ≤ (1 + ε) * pimcPartition M β L}
  have hZ0pos : 0 < pimcPartition (M.scaleClassical 0) β L :=
    pimcPartition_pos (M.scaleClassical 0) hβ (hM.scaleClassical 0) L
  have hsub : Goodᶜ ⊆ {xs | ε / 2 * muW ≤ |W xs - muW|} := by
    intro xs hxs
    by_contra hlt
    change ¬ε / 2 * muW ≤ |W xs - muW| at hlt
    rw [not_le, abs_lt] at hlt
    have hεR : 0 ≤ ε * R := mul_nonneg hε.le hRpos.le
    have hWlo : (1 - ε) * R ≤ W xs := by
      have h1 : (1 - ε / 2) * ((1 - ε / 6) * R) ≤ (1 - ε / 2) * muW := by gcongr; linarith
      linarith [hlt.1, mul_nonneg hε.le hεR]
    have hWhi : W xs ≤ (1 + ε) * R := by
      have h1 : (1 + ε / 2) * muW ≤ (1 + ε / 2) * ((1 + ε / 3) * R) := by gcongr
      linarith [hlt.2, mul_le_mul_of_nonneg_right hε1 hεR]
    apply hxs
    change (1 - ε) * pimcPartition M β L ≤ partitionEstimate M β L m a xs ∧
      partitionEstimate M β L m a xs ≤ (1 + ε) * pimcPartition M β L
    unfold partitionEstimate
    rw [← htel]
    constructor
    · calc (1 - ε) * (pimcPartition (M.scaleClassical 0) β L * R)
          = pimcPartition (M.scaleClassical 0) β L * ((1 - ε) * R) := by ring
        _ ≤ pimcPartition (M.scaleClassical 0) β L * W xs :=
            mul_le_mul_of_nonneg_left hWlo hZ0pos.le
    · calc pimcPartition (M.scaleClassical 0) β L * W xs
          ≤ pimcPartition (M.scaleClassical 0) β L * ((1 + ε) * R) :=
            mul_le_mul_of_nonneg_left hWhi hZ0pos.le
        _ = (1 + ε) * (pimcPartition (M.scaleClassical 0) β L * R) := by ring
  have hcompl := toOuterMeasure_toReal_add_compl P Good
  have hmono : (P.toOuterMeasure Goodᶜ).toReal ≤
      (P.toOuterMeasure {xs | ε / 2 * muW ≤ |W xs - muW|}).toReal :=
    toOuterMeasure_toReal_mono _ hsub
  linarith

end PartitionApproximation

/-! ### Source-Note Counterexamples (`## Formalization Notes`) -/

section SourceNoteCounterexamples

/-- Concrete 2-qubit ferromagnetic Ising model (`a 0 1 = a 1 0 = -1`, `b = 0`, `Γ = 1`)
showing that the un-absoluted coupling inequalities in `main.tex:154, 158, 162, 168, 190` fail
for negative couplings (`a_{ij} < 0`) and require `|a_{ij}|`. -/
def ferroTwoQubitModel : TransverseIsingModel (Fin 2) where
  a i j := if i = j then 0 else -1
  b _ := 0
  Γ _ := 1
  a_symm i j := by fin_cases i <;> fin_cases j <;> simp
  a_diag i := by simp

theorem isStoquastic_ferroTwoQubitModel : ferroTwoQubitModel.IsStoquastic := by
  rw [TransverseIsingModel.isStoquastic_iff]
  intro i
  norm_num [ferroTwoQubitModel]

/-- **Counterexample to un-absoluted `a_{ij}` bounds (`main.tex:154, 168`)**: for the 2-qubit
ferromagnetic model (`a_{01} = -1`, `β = 1`, `L = 1`), the literal right-hand side
`(1/2)(exp(4 β a_{01}) - 1)` is strictly negative, so it cannot upper-bound the nonnegative
total variation distance, and `exp(2 β a_{01}) < exp(-2 β a_{01})`. -/
theorem ferromagnetic_unabsoluted_tv_bound_counterexample :
    let M := ferroTwoQubitModel
    let z : Config (Fin 2) 1 := fun _ _ ↦ false
    let z' : Config (Fin 2) 1 := fun i _ ↦ decide (i = 0)
    Real.exp (2 * (1 : ℝ) * M.a 0 1) < Real.exp (-2 * (1 : ℝ) * M.a 0 1) ∧
    (Real.exp (4 * (1 : ℝ) * M.a 0 1) - 1) / 2 <
      dist (condWorldlinePMF M 1 1 zero_le_one isStoquastic_ferroTwoQubitModel 1 z)
        (condWorldlinePMF M 1 1 zero_le_one isStoquastic_ferroTwoQubitModel 1 z') := by
  intro M z z'
  have ha : M.a 0 1 = -1 := by simp [M, ferroTwoQubitModel]
  constructor
  · rw [ha]
    apply Real.exp_lt_exp.mpr
    norm_num
  · have hneg : (Real.exp (4 * (1 : ℝ) * M.a 0 1) - 1) / 2 < 0 := by
      rw [ha]
      have h4 : (4 : ℝ) * (1 : ℝ) * -1 = -4 := by norm_num
      rw [h4]
      have hlt : Real.exp (-4) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by norm_num)
      linarith
    exact lt_of_lt_of_le hneg dist_nonneg

/-- **Boundary counterexample to `eq:finalcondbound` (`main.tex:185`)**: at exact equality
`β = (1 / (4 J)) log(2 / Δ + 1)` on the 2-qubit model (`Δ = 1`, `J = 1`), the contraction rate
`α` vanishes (`contractionRate M β = 0`), so strict `α > 0` requires strict inequality `<`. -/
theorem log_threshold_equality_contractionRate_zero :
    let M := ferroTwoQubitModel
    let β := (1 / (4 * M.maxCoupling)) * Real.log (2 / (M.maxDegree : ℝ) + 1)
    M.maxDegree = 1 ∧ M.maxCoupling = 1 ∧ 0 < β ∧ contractionRate M β = 0 := by
  intro M β
  have hdeg : M.maxDegree = 1 := by
    apply le_antisymm
    · rw [TransverseIsingModel.maxDegree_le_iff]
      intro i
      rw [M.degree_eq_card_neighborFinset]
      fin_cases i
      · have hsub : M.neighborFinset 0 ⊆ {1} := by
          intro j hj
          rw [TransverseIsingModel.mem_neighborFinset] at hj
          fin_cases j <;> simp_all [M, ferroTwoQubitModel]
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : M.neighborFinset 1 ⊆ {0} := by
          intro j hj
          rw [TransverseIsingModel.mem_neighborFinset] at hj
          fin_cases j <;> simp_all [M, ferroTwoQubitModel]
        exact (Finset.card_le_card hsub).trans (by simp)
    · have h1 : (1 : Fin 2) ∈ M.neighborFinset 0 := by
        rw [TransverseIsingModel.mem_neighborFinset]
        norm_num [M, ferroTwoQubitModel]
      have hcard : 1 ≤ M.degree 0 := by
        rw [M.degree_eq_card_neighborFinset]
        exact Finset.one_le_card.mpr ⟨1, h1⟩
      exact hcard.trans (M.degree_le_maxDegree 0)
  have hJ : M.maxCoupling = 1 := by
    apply le_antisymm
    · rw [TransverseIsingModel.maxCoupling_le_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [M, ferroTwoQubitModel]
    · have h01 := M.abs_a_le_maxCoupling 0 1
      have ha : |M.a 0 1| = 1 := by norm_num [M, ferroTwoQubitModel]
      linarith
  have hβpos : 0 < β := by
    dsimp only [β]
    rw [hdeg, hJ]
    have hlog : 0 < Real.log (2 / (1 : ℝ) + 1) := Real.log_pos (by norm_num)
    positivity
  have hrate : contractionRate M β = 0 := by
    unfold contractionRate
    dsimp only [β]
    rw [hdeg, hJ]
    have hexp : Real.exp (4 * ((1 / (4 * (1 : ℝ))) * Real.log (2 / (1 : ℝ) + 1)) * 1) = 3 := by
      have harg : 4 * ((1 / (4 * (1 : ℝ))) * Real.log (2 / (1 : ℝ) + 1)) * 1 = Real.log 3 := by
        have h3 : (2 / (1 : ℝ) + 1) = 3 := by norm_num
        rw [h3]
        ring
      rw [harg, Real.exp_log (by norm_num)]
    rw [Nat.cast_one, hexp]
    norm_num
  exact ⟨hdeg, hJ, hβpos, hrate⟩

end SourceNoteCounterexamples

end Papers.arxiv_2002_02232
