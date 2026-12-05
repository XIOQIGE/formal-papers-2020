module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Gallo, G. Iacobelli, G. Ost, D.Y.
   Takahashi, "Self-Switching Markov Chains: Emerging dominance phenomena", arXiv:2010.13279,
   https://arxiv.org/abs/2010.13279, DOI: https://doi.org/10.1016/j.spa.2021.10.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import Papers.arxiv_2010_13279.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Discrete Potentials and Hitting-Time Analysis for Flat-Potential SSERWs

This module formalizes the discrete potential evaluations across the three SSERW geometries,
reusable finite-box Poisson/superharmonic hitting-time and exit-probability helpers, and the
exact hitting-time and exit-place formulas for the flat-potential self-switching environment
random walk (SSERW) of Gallo, Iacobelli, Ost, and Takahashi, *Self-Switching Markov Chains:
emerging dominance phenomena* (`arXiv:2010.13279`, SPA 2022) under standard Lean axioms:

1. **Discrete Potentials (Section 3.1, `\label{eq:potential}`)**:
   - Explicit evaluation of `nearestNeighborPotential` for the flat-potential walk (linear in `n`),
     the single-well walk (symmetric V-shape / inverted-V around `0`), and the alternating-wells
     walk on `[-2N, 2N]`.
2. **Finite-Box Poisson and Superharmonic Helpers**:
   - Reusable finiteness, Foster–Lyapunov upper bound, Poisson equation uniqueness, and bounded
     harmonic exit-probability characterization on `sserwBox N`.
3. **Flat-Potential Hitting Times and Exit Probabilities (Section 3.3, `\label{eq:timeGR}`)**:
   - Finiteness `flatPotential_meanSetHittingTime_ne_top` for all `θ ∈ [0, 1]` and `x ∈ [-N, N]`.
   - Closed-form expected hitting time from arbitrary starting state `x ∈ [-N, N]` and at `0`
     (`flatPotential_meanSwitchingTime_eq`, `\label{eq:timeGR}`), uniform upper bounds, the
     Gambler's ruin bound on `{0, N}`, and the rightward exit probability
     `flatPotential_hitBeforeProb_right`.

## Main declarations

* `Papers.arxiv_2010_13279.flatPotential_nearestNeighborPotential`
* `Papers.arxiv_2010_13279.singleWell_nearestNeighborPotential_of_nonneg`
* `Papers.arxiv_2010_13279.singleWell_nearestNeighborPotential_of_le_neg_one`
* `Papers.arxiv_2010_13279.alternatingWells_nearestNeighborPotential_of_abs_le`
* `Papers.arxiv_2010_13279.alternatingWells_nearestNeighborPotential_of_gt`
* `Papers.arxiv_2010_13279.alternatingWells_nearestNeighborPotential_of_lt`
* `Papers.arxiv_2010_13279.flatPotentialKernel_nearestNeighborPotential`
* `Papers.arxiv_2010_13279.singleWellKernel_nearestNeighborPotential`
* `Papers.arxiv_2010_13279.alternatingWellsKernel_nearestNeighborPotential`
* `Papers.arxiv_2010_13279.meanSetHittingTime_ne_top_of_superharmonic`
* `Papers.arxiv_2010_13279.toReal_meanSetHittingTime_le_of_superharmonic`
* `Papers.arxiv_2010_13279.eq_toReal_meanSetHittingTime_box`
* `Papers.arxiv_2010_13279.eq_hitBeforeProb_box`
* `Papers.arxiv_2010_13279.box_interior_bounds`
* `Papers.arxiv_2010_13279.flatPotential_meanSetHittingTime_ne_top`
* `Papers.arxiv_2010_13279.flatPotential_meanSwitchingTime_eq`
* `Papers.arxiv_2010_13279.flatPotential_hitBeforeProb_right`

## Source correspondence

* Section 3.1 (`\label{eq:potential}`) in `SSCM_Revised_version.tex` (`arXiv:2010.13279`):
  `flatPotential_nearestNeighborPotential`, `singleWell_nearestNeighborPotential_of_nonneg`,
  `singleWell_nearestNeighborPotential_of_le_neg_one`, the alternating-wells potential
  evaluations, and their kernel specializations (`flatPotentialKernel_nearestNeighborPotential`,
  `singleWellKernel_nearestNeighborPotential`, `alternatingWellsKernel_nearestNeighborPotential`).
* Section 3.3 (`\label{eq:timeGR}`) in `SSCM_Revised_version.tex`:
  `flatPotential_meanSetHittingTime_ne_top`, `flatPotential_toReal_meanSetHittingTime_of_eq_half`,
  `flatPotential_toReal_meanSetHittingTime_of_ne_half`, `flatPotential_meanSwitchingTime_eq`,
  `flatPotential_meanSwitchingTime_eq_of_pos`, and `flatPotential_hitBeforeProb_right`.
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 3.1: Discrete Potentials for Flat, Single-Well, and Alternating-Wells Walks -/

section DiscretePotentials

private lemma log_ratio_symm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Real.log (θ / (1 - θ)) = -Real.log ((1 - θ) / θ) := by
  have h1 : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
  rw [show θ / (1 - θ) = ((1 - θ) / θ)⁻¹ by field_simp [hθ0.ne', h1], Real.log_inv]

private lemma sum_Icc_const_int {a b : ℤ} (hab : a ≤ b + 1) (c : ℝ) :
    ∑ _i ∈ Finset.Icc a b, c = ((b + 1 - a : ℤ) : ℝ) * c := by
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
  congr 1
  have h : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
  exact_mod_cast h

/-- For a flat-potential nearest-neighbor walk on `ℤ` with rightward jump probability `θ` and
leftward jump probability `1 - θ`, the discrete potential `nearestNeighborPotential` is linear:
`V(n) = n * log ((1 - θ) / θ)`. -/
theorem flatPotential_nearestNeighborPotential {Q : ℤ → ℤ → ℝ} {θ : ℝ}
    (hright : ∀ i : ℤ, Q i (i + 1) = θ) (hleft : ∀ i : ℤ, Q i (i - 1) = 1 - θ) (n : ℤ) :
    nearestNeighborPotential Q n = (n : ℝ) * Real.log ((1 - θ) / θ) := by
  rw [nearestNeighborPotential_def]
  split_ifs with h1 h2
  · simp only [hright, hleft, sum_Icc_const_int (by omega : (1 : ℤ) ≤ n + 1)]
    push_cast
    ring
  · simp only [hright, hleft, sum_Icc_const_int (by omega : n + 1 ≤ 0 + 1)]
    push_cast
    ring
  · have hn0 : n = 0 := by omega
    simp [hn0]

/-- On `{n ≥ 0}`, the single-well nearest-neighbor potential equals `n * log ((1 - θ) / θ)`. -/
theorem singleWell_nearestNeighborPotential_of_nonneg {Q : ℤ → ℤ → ℝ} {θ : ℝ}
    (hright_pos : ∀ i : ℤ, 1 ≤ i → Q i (i + 1) = θ)
    (hleft_pos : ∀ i : ℤ, 1 ≤ i → Q i (i - 1) = 1 - θ) {n : ℤ} (hn : 0 ≤ n) :
    nearestNeighborPotential Q n = (n : ℝ) * Real.log ((1 - θ) / θ) := by
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [nearestNeighborPotential_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    have hsum : ∑ i ∈ Finset.Icc (1 : ℤ) n, Real.log (Q i (i - 1) / Q i (i + 1)) =
        ∑ _i ∈ Finset.Icc (1 : ℤ) n, Real.log ((1 - θ) / θ) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        rw [hleft_pos i hi1, hright_pos i hi1]
    rw [hsum, sum_Icc_const_int (by omega)]
    push_cast
    ring

/-- On `{n ≤ -1}`, the single-well nearest-neighbor potential equals `(-n) * log ((1 - θ) / θ)`
(symmetric around `0`, forming a single well for `θ < 1 / 2` and a single peak for `θ > 1 / 2`). -/
theorem singleWell_nearestNeighborPotential_of_le_neg_one {Q : ℤ → ℤ → ℝ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hright_nonpos : ∀ i : ℤ, i ≤ 0 → Q i (i + 1) = 1 - θ)
    (hleft_nonpos : ∀ i : ℤ, i ≤ 0 → Q i (i - 1) = θ) {n : ℤ} (hn : n ≤ -1) :
    nearestNeighborPotential Q n = (-n : ℝ) * Real.log ((1 - θ) / θ) := by
  rw [nearestNeighborPotential_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
  have hsum : ∑ i ∈ Finset.Icc (n + 1) (0 : ℤ), Real.log (Q i (i - 1) / Q i (i + 1)) =
      ∑ _i ∈ Finset.Icc (n + 1) (0 : ℤ), (-Real.log ((1 - θ) / θ)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi0 : i ≤ 0 := (Finset.mem_Icc.mp hi).2
      rw [hleft_nonpos i hi0, hright_nonpos i hi0, log_ratio_symm hθ0 hθ1]
  rw [hsum, sum_Icc_const_int (by omega)]
  push_cast
  ring

/-- On `[-N, N]`, the alternating-wells potential equals `-n * log ((1 - θ) / θ)`. -/
theorem alternatingWells_nearestNeighborPotential_of_abs_le {Q : ℤ → ℤ → ℝ} {N : ℕ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hright_in : ∀ i : ℤ, -(N : ℤ) ≤ i → i ≤ (N : ℤ) → Q i (i + 1) = 1 - θ)
    (hleft_in : ∀ i : ℤ, -(N : ℤ) ≤ i → i ≤ (N : ℤ) → Q i (i - 1) = θ)
    {n : ℤ} (hn_lo : -(N : ℤ) ≤ n) (hn_hi : n ≤ (N : ℤ)) :
    nearestNeighborPotential Q n = -(n : ℝ) * Real.log ((1 - θ) / θ) := by
  rw [nearestNeighborPotential_def]
  split_ifs with h1 h2
  · have hsum : ∑ i ∈ Finset.Icc (1 : ℤ) n, Real.log (Q i (i - 1) / Q i (i + 1)) =
        ∑ _i ∈ Finset.Icc (1 : ℤ) n, (-Real.log ((1 - θ) / θ)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_Icc.mp hi
        rw [hleft_in i (by omega) (by omega), hright_in i (by omega) (by omega),
          log_ratio_symm hθ0 hθ1]
    rw [hsum, sum_Icc_const_int (by omega)]
    push_cast
    ring
  · have hsum : ∑ i ∈ Finset.Icc (n + 1) (0 : ℤ), Real.log (Q i (i - 1) / Q i (i + 1)) =
        ∑ _i ∈ Finset.Icc (n + 1) (0 : ℤ), (-Real.log ((1 - θ) / θ)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_Icc.mp hi
        rw [hleft_in i (by omega) (by omega), hright_in i (by omega) (by omega),
          log_ratio_symm hθ0 hθ1]
    rw [hsum, sum_Icc_const_int (by omega)]
    push_cast
    ring
  · have hn0 : n = 0 := by omega
    simp [hn0]

/-- On `(N, 2N]`, the alternating-wells potential equals `(n - 2N) * log ((1 - θ) / θ)`. -/
theorem alternatingWells_nearestNeighborPotential_of_gt {Q : ℤ → ℤ → ℝ} {N : ℕ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hright_in : ∀ i : ℤ, 1 ≤ i → i ≤ (N : ℤ) → Q i (i + 1) = 1 - θ)
    (hleft_in : ∀ i : ℤ, 1 ≤ i → i ≤ (N : ℤ) → Q i (i - 1) = θ)
    (hright_out : ∀ i : ℤ, (N : ℤ) < i → i ≤ 2 * (N : ℤ) → Q i (i + 1) = θ)
    (hleft_out : ∀ i : ℤ, (N : ℤ) < i → i ≤ 2 * (N : ℤ) → Q i (i - 1) = 1 - θ)
    {n : ℤ} (hn_lo : (N : ℤ) < n) (hn_hi : n ≤ 2 * (N : ℤ)) :
    nearestNeighborPotential Q n = ((n - 2 * (N : ℤ) : ℤ) : ℝ) * Real.log ((1 - θ) / θ) := by
  rw [nearestNeighborPotential_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  have hunion : Finset.Icc (1 : ℤ) n = Finset.Icc (1 : ℤ) (N : ℤ) ∪
      Finset.Icc ((N : ℤ) + 1) n := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) (N : ℤ)) (Finset.Icc ((N : ℤ) + 1) n) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      have := (Finset.mem_Icc.mp hi1).2; have := (Finset.mem_Icc.mp hi2).1; omega
  rw [hunion, Finset.sum_union hdisj]
  have hs1 : ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ), Real.log (Q i (i - 1) / Q i (i + 1)) =
      ∑ _i ∈ Finset.Icc (1 : ℤ) (N : ℤ), (-Real.log ((1 - θ) / θ)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' := Finset.mem_Icc.mp hi
      rw [hleft_in i hi'.1 hi'.2, hright_in i hi'.1 hi'.2, log_ratio_symm hθ0 hθ1]
  have hs2 : ∑ i ∈ Finset.Icc ((N : ℤ) + 1) n, Real.log (Q i (i - 1) / Q i (i + 1)) =
      ∑ _i ∈ Finset.Icc ((N : ℤ) + 1) n, Real.log ((1 - θ) / θ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' := Finset.mem_Icc.mp hi
      rw [hleft_out i (by omega) (by omega), hright_out i (by omega) (by omega)]
  rw [hs1, hs2, sum_Icc_const_int (by omega), sum_Icc_const_int (by omega)]
  push_cast
  ring

/-- On `[-2N, -N)` (with `1 ≤ N`), if `Q` matches the alternating-wells transition law on
`(-2N, -N)` (right `θ`, left `1 - θ`) and `[-N, 0]` (right `1 - θ`, left `θ`), the discrete
potential equals `(n + 2N + 2) * log ((1 - θ) / θ)`. -/
theorem alternatingWells_nearestNeighborPotential_of_lt {Q : ℤ → ℤ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hright_in : ∀ i : ℤ, -(N : ℤ) ≤ i → i ≤ 0 → Q i (i + 1) = 1 - θ)
    (hleft_in : ∀ i : ℤ, -(N : ℤ) ≤ i → i ≤ 0 → Q i (i - 1) = θ)
    (hright_out : ∀ i : ℤ, -2 * (N : ℤ) < i → i < -(N : ℤ) → Q i (i + 1) = θ)
    (hleft_out : ∀ i : ℤ, -2 * (N : ℤ) < i → i < -(N : ℤ) → Q i (i - 1) = 1 - θ)
    {n : ℤ} (hn_lo : -2 * (N : ℤ) ≤ n) (hn_hi : n < -(N : ℤ)) :
    nearestNeighborPotential Q n = ((n + 2 * (N : ℤ) + 2 : ℤ) : ℝ) * Real.log ((1 - θ) / θ) := by
  rw [nearestNeighborPotential_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
  have hunion : Finset.Icc (n + 1) (0 : ℤ) = Finset.Icc (n + 1) (-(N : ℤ) - 1) ∪
      Finset.Icc (-(N : ℤ)) (0 : ℤ) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (n + 1) (-(N : ℤ) - 1)) (Finset.Icc (-(N : ℤ)) (0 : ℤ)) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      have := (Finset.mem_Icc.mp hi1).2; have := (Finset.mem_Icc.mp hi2).1; omega
  rw [hunion, Finset.sum_union hdisj]
  have hs1 : ∑ i ∈ Finset.Icc (n + 1) (-(N : ℤ) - 1), Real.log (Q i (i - 1) / Q i (i + 1)) =
      ∑ _i ∈ Finset.Icc (n + 1) (-(N : ℤ) - 1), Real.log ((1 - θ) / θ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' := Finset.mem_Icc.mp hi
      rw [hleft_out i (by omega) (by omega), hright_out i (by omega) (by omega)]
  have hs2 : ∑ i ∈ Finset.Icc (-(N : ℤ)) (0 : ℤ), Real.log (Q i (i - 1) / Q i (i + 1)) =
      ∑ _i ∈ Finset.Icc (-(N : ℤ)) (0 : ℤ), (-Real.log ((1 - θ) / θ)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' := Finset.mem_Icc.mp hi
      rw [hleft_in i (by omega) (by omega), hright_in i (by omega) (by omega),
        log_ratio_symm hθ0 hθ1]
  rw [hs1, hs2, sum_Icc_const_int (by omega), sum_Icc_const_int (by omega)]
  push_cast
  ring

private noncomputable def kernelStepTransition {M : ℕ}
    (κ : Kernel (sserwBox M × unitInterval) (sserwBox M))
    (θ : unitInterval) (i j : ℤ) : ℝ :=
  if hi : -(M : ℤ) ≤ i ∧ i ≤ (M : ℤ) then
    if hj : -(M : ℤ) ≤ j ∧ j ≤ (M : ℤ) then
      (envKernel κ θ ⟨i, hi⟩).real {⟨j, hj⟩}
    else 0
  else 0

private lemma bernoulli_box_real_step_right {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    {x : sserwBox M} (hx : -(M : ℤ) < (x : ℤ) ∧ (x : ℤ) < (M : ℤ)) :
    (bernoulliMeasure (sserwStepRight hM x) (sserwStepLeft hM x) p).real
        {⟨(x : ℤ) + 1, ⟨by omega, by omega⟩⟩} = (p : ℝ) := by
  have hright_eq : sserwStepRight hM x = ⟨(x : ℤ) + 1, ⟨by omega, by omega⟩⟩ := by
    ext; exact coe_sserwStepRight_of_lt hM hx.2
  have hne : sserwStepRight hM x ≠ sserwStepLeft hM x := by
    intro h
    have hv := congrArg Subtype.val h
    rw [coe_sserwStepRight_of_lt hM hx.2, coe_sserwStepLeft_of_gt hM hx.1] at hv
    omega
  rw [← hright_eq, measureReal_def, bernoulliMeasure_apply p (measurableSet_singleton _)]
  simp [hne.symm]

private lemma bernoulli_box_real_step_left {M : ℕ} (hM : 1 ≤ M) {p : unitInterval}
    {x : sserwBox M} (hx : -(M : ℤ) < (x : ℤ) ∧ (x : ℤ) < (M : ℤ)) :
    (bernoulliMeasure (sserwStepRight hM x) (sserwStepLeft hM x) p).real
        {⟨(x : ℤ) - 1, ⟨by omega, by omega⟩⟩} = 1 - (p : ℝ) := by
  have hleft_eq : sserwStepLeft hM x = ⟨(x : ℤ) - 1, ⟨by omega, by omega⟩⟩ := by
    ext; exact coe_sserwStepLeft_of_gt hM hx.1
  have hne : sserwStepLeft hM x ≠ sserwStepRight hM x := by
    intro h
    have hv := congrArg Subtype.val h
    rw [coe_sserwStepLeft_of_gt hM hx.1, coe_sserwStepRight_of_lt hM hx.2] at hv
    omega
  rw [← hleft_eq, measureReal_def, bernoulliMeasure_apply p (measurableSet_singleton _)]
  simp [hne.symm, unitInterval.coe_symm_eq]

private lemma flat_kernel_step_right {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval)
    {i : ℤ} (hi_lo : -(N : ℤ) < i) (hi_hi : i < (N : ℤ)) :
    kernelStepTransition (flatPotentialKernel hN) θ i (i + 1) = (θ : ℝ) := by
  dsimp only [kernelStepTransition]
  split_ifs
  · rw [envKernel_apply, flatPotentialKernel_apply]
    exact bernoulli_box_real_step_right hN ⟨hi_lo, hi_hi⟩
  all_goals omega

private lemma flat_kernel_step_left {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval)
    {i : ℤ} (hi_lo : -(N : ℤ) < i) (hi_hi : i < (N : ℤ)) :
    kernelStepTransition (flatPotentialKernel hN) θ i (i - 1) = 1 - (θ : ℝ) := by
  dsimp only [kernelStepTransition]
  split_ifs
  · rw [envKernel_apply, flatPotentialKernel_apply]
    exact bernoulli_box_real_step_left hN ⟨hi_lo, hi_hi⟩
  all_goals omega

/-- Kernel-connected discrete potential (`\label{eq:potential}`) for `flatPotentialKernel hN` on
the interior `(-N, N)`. -/
theorem flatPotentialKernel_nearestNeighborPotential {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval)
    {n : ℤ} (hn_lo : -(N : ℤ) < n) (hn_hi : n < (N : ℤ)) :
    nearestNeighborPotential (fun i j ↦
      if hi : -(N : ℤ) ≤ i ∧ i ≤ (N : ℤ) then
        if hj : -(N : ℤ) ≤ j ∧ j ≤ (N : ℤ) then
          (envKernel (flatPotentialKernel hN) θ ⟨i, hi⟩).real {⟨j, hj⟩}
        else 0
      else 0) n = (n : ℝ) * Real.log ((1 - (θ : ℝ)) / (θ : ℝ)) := by
  have hQ_eq : (fun i j : ℤ ↦
      if hi : -(N : ℤ) ≤ i ∧ i ≤ (N : ℤ) then
        if hj : -(N : ℤ) ≤ j ∧ j ≤ (N : ℤ) then
          (envKernel (flatPotentialKernel hN) θ ⟨i, hi⟩).real {⟨j, hj⟩}
        else 0
      else 0) = kernelStepTransition (flatPotentialKernel hN) θ := rfl
  rw [hQ_eq, nearestNeighborPotential_def]
  split_ifs with h1 h2
  · have hsum : ∑ i ∈ Finset.Icc (1 : ℤ) n,
        Real.log (kernelStepTransition (flatPotentialKernel hN) θ i (i - 1) /
          kernelStepTransition (flatPotentialKernel hN) θ i (i + 1)) =
        ∑ _i ∈ Finset.Icc (1 : ℤ) n, Real.log ((1 - (θ : ℝ)) / (θ : ℝ)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_Icc.mp hi
        rw [flat_kernel_step_left hN θ (by omega) (by omega),
          flat_kernel_step_right hN θ (by omega) (by omega)]
    rw [hsum, sum_Icc_const_int (by omega)]; push_cast; ring
  · have hsum : ∑ i ∈ Finset.Icc (n + 1) (0 : ℤ),
        Real.log (kernelStepTransition (flatPotentialKernel hN) θ i (i - 1) /
          kernelStepTransition (flatPotentialKernel hN) θ i (i + 1)) =
        ∑ _i ∈ Finset.Icc (n + 1) (0 : ℤ), Real.log ((1 - (θ : ℝ)) / (θ : ℝ)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_Icc.mp hi
        rw [flat_kernel_step_left hN θ (by omega) (by omega),
          flat_kernel_step_right hN θ (by omega) (by omega)]
    rw [hsum, sum_Icc_const_int (by omega)]; push_cast; ring
  · have hn0 : n = 0 := by omega
    simp [hn0]

private lemma sw_kernel_step_right {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval)
    {i : ℤ} (hi_lo : -(N : ℤ) < i) (hi_hi : i < (N : ℤ)) :
    kernelStepTransition (singleWellKernel hN) θ i (i + 1) =
      (singleWellRightProb i θ : ℝ) := by
  dsimp only [kernelStepTransition]
  split_ifs
  · rw [envKernel_apply, singleWellKernel_apply]
    exact bernoulli_box_real_step_right hN ⟨hi_lo, hi_hi⟩
  all_goals omega

private lemma sw_kernel_step_left {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval)
    {i : ℤ} (hi_lo : -(N : ℤ) < i) (hi_hi : i < (N : ℤ)) :
    kernelStepTransition (singleWellKernel hN) θ i (i - 1) =
      1 - (singleWellRightProb i θ : ℝ) := by
  dsimp only [kernelStepTransition]
  split_ifs
  · rw [envKernel_apply, singleWellKernel_apply]
    exact bernoulli_box_real_step_left hN ⟨hi_lo, hi_hi⟩
  all_goals omega

/-- Kernel-connected discrete potential (`\label{eq:potential}`) for `singleWellKernel hN` on
the interior `(-N, N)`. -/
theorem singleWellKernel_nearestNeighborPotential {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1)
    {n : ℤ} (hn_lo : -(N : ℤ) < n) (hn_hi : n < (N : ℤ)) :
    nearestNeighborPotential (fun i j ↦
      if hi : -(N : ℤ) ≤ i ∧ i ≤ (N : ℤ) then
        if hj : -(N : ℤ) ≤ j ∧ j ≤ (N : ℤ) then
          (envKernel (singleWellKernel hN) θ ⟨i, hi⟩).real {⟨j, hj⟩}
        else 0
      else 0) n =
      if 0 ≤ n then (n : ℝ) * Real.log ((1 - (θ : ℝ)) / (θ : ℝ))
      else (-n : ℝ) * Real.log ((1 - (θ : ℝ)) / (θ : ℝ)) := by
  have hQ_eq : (fun i j : ℤ ↦
      if hi : -(N : ℤ) ≤ i ∧ i ≤ (N : ℤ) then
        if hj : -(N : ℤ) ≤ j ∧ j ≤ (N : ℤ) then
          (envKernel (singleWellKernel hN) θ ⟨i, hi⟩).real {⟨j, hj⟩}
        else 0
      else 0) = kernelStepTransition (singleWellKernel hN) θ := rfl
  rw [hQ_eq]
  by_cases hn0 : 0 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn0 h)]
    by_cases hn_zero : n = 0
    · subst hn_zero; simp
    · rw [nearestNeighborPotential_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      have hsum : ∑ i ∈ Finset.Icc (1 : ℤ) n,
          Real.log (kernelStepTransition (singleWellKernel hN) θ i (i - 1) /
            kernelStepTransition (singleWellKernel hN) θ i (i + 1)) =
          ∑ _i ∈ Finset.Icc (1 : ℤ) n, Real.log ((1 - (θ : ℝ)) / (θ : ℝ)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi' := Finset.mem_Icc.mp hi
          rw [sw_kernel_step_left hN θ (by omega) (by omega),
            sw_kernel_step_right hN θ (by omega) (by omega),
            singleWellRightProb_of_one_le hi'.1]
      rw [hsum, sum_Icc_const_int (by omega)]; push_cast; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), nearestNeighborPotential_def,
      ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    have hsum : ∑ i ∈ Finset.Icc (n + 1) (0 : ℤ),
        Real.log (kernelStepTransition (singleWellKernel hN) θ i (i - 1) /
          kernelStepTransition (singleWellKernel hN) θ i (i + 1)) =
        ∑ _i ∈ Finset.Icc (n + 1) (0 : ℤ), (-Real.log ((1 - (θ : ℝ)) / (θ : ℝ))) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_Icc.mp hi
        rw [sw_kernel_step_left hN θ (by omega) (by omega),
          sw_kernel_step_right hN θ (by omega) (by omega),
          singleWellRightProb_of_le_zero hi'.2, unitInterval.coe_symm_eq,
          show 1 - (1 - (θ : ℝ)) = (θ : ℝ) by ring, log_ratio_symm hθ0 hθ1]
    rw [hsum, sum_Icc_const_int (by omega)]; push_cast; ring

private lemma aw_kernel_step_right {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval)
    {i : ℤ} (hi_lo : -2 * (N : ℤ) < i) (hi_hi : i < 2 * (N : ℤ)) :
    kernelStepTransition (alternatingWellsKernel hN) θ i (i + 1) =
      (alternatingWellsRightProb N i θ : ℝ) := by
  dsimp only [kernelStepTransition]
  split_ifs
  · rw [envKernel_apply, alternatingWellsKernel_apply]
    exact bernoulli_box_real_step_right (by omega : 1 ≤ 2 * N)
      ⟨by simpa [Nat.cast_mul, Nat.cast_ofNat] using hi_lo,
        by simpa [Nat.cast_mul, Nat.cast_ofNat] using hi_hi⟩
  all_goals omega

private lemma aw_kernel_step_left {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval)
    {i : ℤ} (hi_lo : -2 * (N : ℤ) < i) (hi_hi : i < 2 * (N : ℤ)) :
    kernelStepTransition (alternatingWellsKernel hN) θ i (i - 1) =
      1 - (alternatingWellsRightProb N i θ : ℝ) := by
  dsimp only [kernelStepTransition]
  split_ifs
  · rw [envKernel_apply, alternatingWellsKernel_apply]
    exact bernoulli_box_real_step_left (by omega : 1 ≤ 2 * N)
      ⟨by simpa [Nat.cast_mul, Nat.cast_ofNat] using hi_lo,
        by simpa [Nat.cast_mul, Nat.cast_ofNat] using hi_hi⟩
  all_goals omega

/-- Kernel-connected discrete potential (`\label{eq:potential}`) for `alternatingWellsKernel hN`
across all three interior regimes of `[-2N + 1, 2N - 1]`. -/
theorem alternatingWellsKernel_nearestNeighborPotential {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) {n : ℤ}
    (hn_lo : -2 * (N : ℤ) < n) (hn_hi : n < 2 * (N : ℤ)) :
    nearestNeighborPotential (fun i j ↦
      if hi : -(2 * (N : ℤ)) ≤ i ∧ i ≤ 2 * (N : ℤ) then
        if hj : -(2 * (N : ℤ)) ≤ j ∧ j ≤ 2 * (N : ℤ) then
          (envKernel (alternatingWellsKernel hN) θ ⟨i, by exact_mod_cast hi⟩).real
            {⟨j, by exact_mod_cast hj⟩}
        else 0
      else 0) n =
      if -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) then -(n : ℝ) * Real.log ((1 - (θ : ℝ)) / (θ : ℝ))
      else if (N : ℤ) < n then ((n - 2 * (N : ℤ) : ℤ) : ℝ) * Real.log ((1 - (θ : ℝ)) / (θ : ℝ))
      else ((n + 2 * (N : ℤ) + 2 : ℤ) : ℝ) * Real.log ((1 - (θ : ℝ)) / (θ : ℝ)) := by
  have hQ_eq : (fun i j : ℤ ↦
      if hi : -(2 * (N : ℤ)) ≤ i ∧ i ≤ 2 * (N : ℤ) then
        if hj : -(2 * (N : ℤ)) ≤ j ∧ j ≤ 2 * (N : ℤ) then
          (envKernel (alternatingWellsKernel hN) θ ⟨i, by exact_mod_cast hi⟩).real
            {⟨j, by exact_mod_cast hj⟩}
        else 0
      else 0) = kernelStepTransition (alternatingWellsKernel hN) θ := rfl
  rw [hQ_eq]
  have hri : ∀ i : ℤ, -(N : ℤ) ≤ i → i ≤ (N : ℤ) →
      kernelStepTransition (alternatingWellsKernel hN) θ i (i + 1) = 1 - (θ : ℝ) :=
    fun i hi1 hi2 ↦ by
      rw [aw_kernel_step_right hN θ (by omega) (by omega),
        alternatingWellsRightProb_of_mem N ⟨hi1, hi2⟩, unitInterval.coe_symm_eq]
  have hli : ∀ i : ℤ, -(N : ℤ) ≤ i → i ≤ (N : ℤ) →
      kernelStepTransition (alternatingWellsKernel hN) θ i (i - 1) = (θ : ℝ) :=
    fun i hi1 hi2 ↦ by
      rw [aw_kernel_step_left hN θ (by omega) (by omega),
        alternatingWellsRightProb_of_mem N ⟨hi1, hi2⟩, unitInterval.coe_symm_eq]; ring
  have hro_gt : ∀ i : ℤ, (N : ℤ) < i → i < 2 * (N : ℤ) →
      kernelStepTransition (alternatingWellsKernel hN) θ i (i + 1) = (θ : ℝ) :=
    fun i hi1 hi2 ↦ by
      rw [aw_kernel_step_right hN θ (by omega) hi2,
        alternatingWellsRightProb_of_notMem N (by omega)]
  have hlo_gt : ∀ i : ℤ, (N : ℤ) < i → i < 2 * (N : ℤ) →
      kernelStepTransition (alternatingWellsKernel hN) θ i (i - 1) = 1 - (θ : ℝ) :=
    fun i hi1 hi2 ↦ by
      rw [aw_kernel_step_left hN θ (by omega) hi2,
        alternatingWellsRightProb_of_notMem N (by omega)]
  have hro_lt : ∀ i : ℤ, -2 * (N : ℤ) < i → i < -(N : ℤ) →
      kernelStepTransition (alternatingWellsKernel hN) θ i (i + 1) = (θ : ℝ) :=
    fun i hi1 hi2 ↦ by
      rw [aw_kernel_step_right hN θ hi1 (by omega),
        alternatingWellsRightProb_of_notMem N (by omega)]
  have hlo_lt : ∀ i : ℤ, -2 * (N : ℤ) < i → i < -(N : ℤ) →
      kernelStepTransition (alternatingWellsKernel hN) θ i (i - 1) = 1 - (θ : ℝ) :=
    fun i hi1 hi2 ↦ by
      rw [aw_kernel_step_left hN θ hi1 (by omega),
        alternatingWellsRightProb_of_notMem N (by omega)]
  split_ifs with h1 h2
  · exact alternatingWells_nearestNeighborPotential_of_abs_le hθ0 hθ1 hri hli h1.1 h1.2
  · rw [nearestNeighborPotential_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
    have hunion : Finset.Icc (1 : ℤ) n = Finset.Icc (1 : ℤ) (N : ℤ) ∪
        Finset.Icc ((N : ℤ) + 1) n := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) (N : ℤ)) (Finset.Icc ((N : ℤ) + 1) n) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        have := (Finset.mem_Icc.mp hi1).2; have := (Finset.mem_Icc.mp hi2).1; omega
    rw [hunion, Finset.sum_union hdisj]
    have hs1 : ∑ i ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        Real.log (kernelStepTransition (alternatingWellsKernel hN) θ i (i - 1) /
          kernelStepTransition (alternatingWellsKernel hN) θ i (i + 1)) =
        ∑ _i ∈ Finset.Icc (1 : ℤ) (N : ℤ), (-Real.log ((1 - (θ : ℝ)) / (θ : ℝ))) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_Icc.mp hi
        rw [hli i (by omega) hi'.2, hri i (by omega) hi'.2, log_ratio_symm hθ0 hθ1]
    have hs2 : ∑ i ∈ Finset.Icc ((N : ℤ) + 1) n,
        Real.log (kernelStepTransition (alternatingWellsKernel hN) θ i (i - 1) /
          kernelStepTransition (alternatingWellsKernel hN) θ i (i + 1)) =
        ∑ _i ∈ Finset.Icc ((N : ℤ) + 1) n, Real.log ((1 - (θ : ℝ)) / (θ : ℝ)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi' := Finset.mem_Icc.mp hi
        rw [hlo_gt i (by omega) (by omega), hro_gt i (by omega) (by omega)]
    rw [hs1, hs2, sum_Icc_const_int (by omega), sum_Icc_const_int (by omega)]
    push_cast; ring
  · exact alternatingWells_nearestNeighborPotential_of_lt hN hθ0 hθ1
      (fun i hi1 hi2 ↦ hri i hi1 (by omega)) (fun i hi1 hi2 ↦ hli i hi1 (by omega))
      hro_lt hlo_lt (by omega) (by omega)

end DiscretePotentials

/-! ### Finite-Box Poisson and Superharmonic Helpers -/

section BoxPoissonHelpers

/-- If `u : sserwBox N → ℝ` is nonnegative and satisfies `1 + E_x[u(X_1)] ≤ u(x)` outside `A`,
then the expected hitting time of `A` from every `x : sserwBox N` is finite (`≠ ⊤`). -/
theorem meanSetHittingTime_ne_top_of_superharmonic {N : ℕ}
    (κ : Kernel (sserwBox N) (sserwBox N)) [IsMarkovKernel κ] {A : Set (sserwBox N)}
    {u : sserwBox N → ℝ} (hu_nn : ∀ x : sserwBox N, 0 ≤ u x)
    (hstep : ∀ x ∉ A, 1 + ∫ y, u y ∂(κ x) ≤ u x) (x : sserwBox N) :
    κ.meanSetHittingTime A x ≠ ⊤ := by
  let g : sserwBox N → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (u y)
  have hg_step : ∀ y ∉ A, 1 + ∫⁻ z, g z ∂(κ y) ≤ g y := fun y hy ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall hu_nn), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (integral_nonneg hu_nn)]
    exact ENNReal.ofReal_le_ofReal (hstep y hy)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (κ.meanSetHittingTime_le_of_superharmonic MeasurableSet.of_discrete
      (measurable_of_countable g) hg_step x)

/-- Real-valued Foster–Lyapunov upper bound on `sserwBox N`: if `0 ≤ u` and
`1 + E_x[u(X_1)] ≤ u(x)` for `x ∉ A`, then `(κ.meanSetHittingTime A x).toReal ≤ u x`. -/
theorem toReal_meanSetHittingTime_le_of_superharmonic {N : ℕ}
    (κ : Kernel (sserwBox N) (sserwBox N)) [IsMarkovKernel κ] {A : Set (sserwBox N)}
    {u : sserwBox N → ℝ} (hu_nn : ∀ x : sserwBox N, 0 ≤ u x)
    (hstep : ∀ x ∉ A, 1 + ∫ y, u y ∂(κ x) ≤ u x) (x : sserwBox N) :
    (κ.meanSetHittingTime A x).toReal ≤ u x := by
  let g : sserwBox N → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (u y)
  have hg_step : ∀ y ∉ A, 1 + ∫⁻ z, g z ∂(κ y) ≤ g y := fun y hy ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall hu_nn), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (integral_nonneg hu_nn)]
    exact ENNReal.ofReal_le_ofReal (hstep y hy)
  exact ENNReal.toReal_le_of_le_ofReal (hu_nn x)
    (κ.meanSetHittingTime_le_of_superharmonic MeasurableSet.of_discrete
      (measurable_of_countable g) hg_step x)

/-- Poisson-equation characterization of the real-valued expected hitting time on `sserwBox N`:
any function `v` vanishing on `A` and satisfying `v x = 1 + E_x[v(X_1)]` outside `A` equals
`(κ.meanSetHittingTime A x).toReal` whenever expected hitting times are finite. -/
theorem eq_toReal_meanSetHittingTime_box {N : ℕ}
    (κ : Kernel (sserwBox N) (sserwBox N)) [IsMarkovKernel κ] {A : Set (sserwBox N)}
    (hmean : ∀ x : sserwBox N, κ.meanSetHittingTime A x ≠ ⊤)
    {v : sserwBox N → ℝ} (hzero : ∀ x ∈ A, v x = 0)
    (heq : ∀ x ∉ A, v x = 1 + ∫ y, v y ∂(κ x)) (x : sserwBox N) :
    v x = (κ.meanSetHittingTime A x).toReal := by
  have : Nonempty (sserwBox N) := ⟨sserwOrigin N⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun y : sserwBox N ↦ |v y|)
  exact κ.eq_toReal_meanSetHittingTime_of_bounded MeasurableSet.of_discrete hmean
    (measurable_of_countable v) ⟨|v x₀|, hx₀⟩ hzero heq x

/-- Harmonic characterization of `hitBeforeProb B C` on `sserwBox N`: any function `u` equal to `1`
on `B`, `0` on `C`, and harmonic outside `B ∪ C` equals `κ.hitBeforeProb B C` whenever hitting
`B ∪ C` has finite mean. -/
theorem eq_hitBeforeProb_box {N : ℕ}
    (κ : Kernel (sserwBox N) (sserwBox N)) [IsMarkovKernel κ] {B C : Set (sserwBox N)}
    (hBC : Disjoint B C) (hmean : ∀ x : sserwBox N, κ.meanSetHittingTime (B ∪ C) x ≠ ⊤)
    {u : sserwBox N → ℝ} (huB : ∀ x ∈ B, u x = 1) (huC : ∀ x ∈ C, u x = 0)
    (hharm : ∀ x ∉ B ∪ C, u x = ∫ y, u y ∂(κ x)) (x : sserwBox N) :
    u x = κ.hitBeforeProb B C x := by
  have : Nonempty (sserwBox N) := ⟨sserwOrigin N⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun y : sserwBox N ↦ |u y|)
  exact κ.eq_hitBeforeProb_of_bounded MeasurableSet.of_discrete MeasurableSet.of_discrete hBC
    (fun y ↦ κ.hittingAfter_ne_top_of_meanSetHittingTime_ne_top MeasurableSet.of_discrete (hmean y))
    (measurable_of_countable u) ⟨|u x₀|, hx₀⟩ huB huC hharm x

/-- Any `x : sserwBox N` outside `sserwBoundary N = {-N, N}` satisfies strict interior bounds
`-(N : ℤ) < (x : ℤ) < (N : ℤ)`. -/
theorem box_interior_bounds {N : ℕ} {x : sserwBox N} (hx : x ∉ sserwBoundary N) :
    -(N : ℤ) < (x : ℤ) ∧ (x : ℤ) < (N : ℤ) := by
  rw [mem_sserwBoundary_iff, not_or] at hx
  exact ⟨lt_of_le_of_ne x.2.1 (Ne.symm hx.1), lt_of_le_of_ne x.2.2 hx.2⟩

private lemma integral_env_flatPotential {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval)
    (f : sserwBox N → ℝ) (x : sserwBox N) :
    ∫ y, f y ∂(envKernel (flatPotentialKernel hN) θ x) =
      (θ : ℝ) * f (sserwStepRight hN x) + (1 - (θ : ℝ)) * f (sserwStepLeft hN x) := by
  rw [envKernel_apply, flatPotentialKernel_apply, integral_bernoulliMeasure]
  simp [smul_eq_mul]

end BoxPoissonHelpers

/-! ### Section 3.3: Flat-Potential Hitting Time and Exit Probabilities (`\label{eq:timeGR}`) -/

section FlatPotentialHitting

/-- For every `1 ≤ N`, `θ : unitInterval`, and starting state `x : sserwBox N`, the expected
hitting time of `sserwBoundary N = {-N, N}` under the flat-potential walk is finite (`≠ ⊤`). -/
theorem flatPotential_meanSetHittingTime_ne_top {N : ℕ} (hN : 1 ≤ N)
    (θ : unitInterval) (x : sserwBox N) :
    (envKernel (flatPotentialKernel hN) θ).meanSetHittingTime (sserwBoundary N) x ≠ ⊤ := by
  rcases lt_trichotomy (θ : ℝ) (1 / 2 : ℝ) with hlt | heq | hgt
  · have hpos : 0 < 1 - 2 * (θ : ℝ) := by linarith
    refine meanSetHittingTime_ne_top_of_superharmonic _
      (u := fun y ↦ (((y : ℤ) + (N : ℤ) : ℤ) : ℝ) / (1 - 2 * (θ : ℝ))) ?_ ?_ x
    · exact fun y ↦ div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ (y : ℤ) + (N : ℤ) by
        have := y.2.1; omega)) hpos.le
    · intro y hy
      obtain ⟨hlo, hhi⟩ := box_interior_bounds hy
      rw [integral_env_flatPotential, coe_sserwStepRight_of_lt hN hhi,
        coe_sserwStepLeft_of_gt hN hlo]
      push_cast
      rw [mul_div_assoc', mul_div_assoc', ← add_div, one_add_div hpos.ne',
        div_le_div_iff_of_pos_right hpos]
      linarith
  · refine meanSetHittingTime_ne_top_of_superharmonic _
      (u := fun y ↦ (N : ℝ) ^ 2 - ((y : ℤ) : ℝ) ^ 2) ?_ ?_ x
    · intro y
      have hlo : -(N : ℝ) ≤ ((y : ℤ) : ℝ) := by exact_mod_cast y.2.1
      have hhi : ((y : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast y.2.2
      nlinarith
    · intro y hy
      obtain ⟨hlo, hhi⟩ := box_interior_bounds hy
      rw [integral_env_flatPotential, coe_sserwStepRight_of_lt hN hhi,
        coe_sserwStepLeft_of_gt hN hlo, heq]
      push_cast; linarith
  · have hpos : 0 < 2 * (θ : ℝ) - 1 := by linarith
    refine meanSetHittingTime_ne_top_of_superharmonic _
      (u := fun y ↦ (((N : ℤ) - (y : ℤ) : ℤ) : ℝ) / (2 * (θ : ℝ) - 1)) ?_ ?_ x
    · exact fun y ↦ div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ (N : ℤ) - (y : ℤ) by
        have := y.2.2; omega)) hpos.le
    · intro y hy
      obtain ⟨hlo, hhi⟩ := box_interior_bounds hy
      rw [integral_env_flatPotential, coe_sserwStepRight_of_lt hN hhi,
        coe_sserwStepLeft_of_gt hN hlo]
      push_cast
      rw [mul_div_assoc', mul_div_assoc', ← add_div, one_add_div hpos.ne',
        div_le_div_iff_of_pos_right hpos]
      linarith

/-- At `θ = 1 / 2`, the expected hitting time of `sserwBoundary N` from any `x : sserwBox N`
under the flat-potential walk equals `N ^ 2 - x ^ 2`. -/
theorem flatPotential_toReal_meanSetHittingTime_of_eq_half {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ : (θ : ℝ) = 1 / 2) (x : sserwBox N) :
    ((envKernel (flatPotentialKernel hN) θ).meanSetHittingTime (sserwBoundary N) x).toReal =
      (N : ℝ) ^ 2 - ((x : ℤ) : ℝ) ^ 2 := by
  symm
  refine eq_toReal_meanSetHittingTime_box _ (flatPotential_meanSetHittingTime_ne_top hN θ)
    (v := fun y ↦ (N : ℝ) ^ 2 - ((y : ℤ) : ℝ) ^ 2) ?_ ?_ x
  · intro y hy
    rcases mem_sserwBoundary_iff.mp hy with hbot | htop
    · rw [hbot]; push_cast; ring
    · rw [htop]; push_cast; ring
  · intro y hy
    obtain ⟨hlo, hhi⟩ := box_interior_bounds hy
    rw [integral_env_flatPotential, coe_sserwStepRight_of_lt hN hhi,
      coe_sserwStepLeft_of_gt hN hlo, hθ]
    push_cast; ring

private lemma pow_two_mul_sub_ne_zero {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ : (θ : ℝ) ≠ 1 / 2) :
    (1 - (θ : ℝ)) ^ (2 * N) - (θ : ℝ) ^ (2 * N) ≠ 0 := by
  intro h0
  have heq := (pow_left_inj₀ (sub_nonneg.mpr θ.2.2) θ.2.1 (by omega : 2 * N ≠ 0)).mp
    (sub_eq_zero.mp h0)
  apply hθ; linarith

/-- For `(θ : ℝ) ≠ 1 / 2`, the expected hitting time of `sserwBoundary N` from `x : sserwBox N`
under the flat-potential walk equals the exact Gambler's ruin formula on `[-N, N]`. -/
theorem flatPotential_toReal_meanSetHittingTime_of_ne_half {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ : (θ : ℝ) ≠ 1 / 2) (x : sserwBox N) :
    ((envKernel (flatPotentialKernel hN) θ).meanSetHittingTime (sserwBoundary N) x).toReal =
      ((((x : ℤ) + (N : ℤ)).toNat : ℝ) *
          ((1 - (θ : ℝ)) ^ (2 * N) - (θ : ℝ) ^ (2 * N)) -
        2 * (N : ℝ) *
          ((θ : ℝ) ^ ((N : ℤ) - (x : ℤ)).toNat *
              (1 - (θ : ℝ)) ^ ((x : ℤ) + (N : ℤ)).toNat -
            (θ : ℝ) ^ (2 * N))) /
        ((1 - 2 * (θ : ℝ)) * ((1 - (θ : ℝ)) ^ (2 * N) - (θ : ℝ) ^ (2 * N))) := by
  have hden1 : 1 - 2 * (θ : ℝ) ≠ 0 := by intro h; apply hθ; linarith
  have hden2 : (1 - (θ : ℝ)) ^ (2 * N) - (θ : ℝ) ^ (2 * N) ≠ 0 := pow_two_mul_sub_ne_zero hN hθ
  have hden : (1 - 2 * (θ : ℝ)) * ((1 - (θ : ℝ)) ^ (2 * N) - (θ : ℝ) ^ (2 * N)) ≠ 0 :=
    mul_ne_zero hden1 hden2
  symm
  refine eq_toReal_meanSetHittingTime_box _ (flatPotential_meanSetHittingTime_ne_top hN θ)
    (v := fun y ↦ ((((y : ℤ) + (N : ℤ)).toNat : ℝ) *
        ((1 - (θ : ℝ)) ^ (2 * N) - (θ : ℝ) ^ (2 * N)) -
      2 * (N : ℝ) * ((θ : ℝ) ^ ((N : ℤ) - (y : ℤ)).toNat *
        (1 - (θ : ℝ)) ^ ((y : ℤ) + (N : ℤ)).toNat - (θ : ℝ) ^ (2 * N))) /
      ((1 - 2 * (θ : ℝ)) * ((1 - (θ : ℝ)) ^ (2 * N) - (θ : ℝ) ^ (2 * N)))) ?_ ?_ x
  · intro y hy
    rcases mem_sserwBoundary_iff.mp hy with hbot | htop
    · have hk : ((y : ℤ) + (N : ℤ)).toNat = 0 := by omega
      have hm : ((N : ℤ) - (y : ℤ)).toNat = 2 * N := by omega
      rw [hk, hm]; simp
    · have hk : ((y : ℤ) + (N : ℤ)).toNat = 2 * N := by omega
      have hm : ((N : ℤ) - (y : ℤ)).toNat = 0 := by omega
      rw [hk, hm]; simp
  · intro y hy
    obtain ⟨hlo, hhi⟩ := box_interior_bounds hy
    rw [integral_env_flatPotential, coe_sserwStepRight_of_lt hN hhi,
      coe_sserwStepLeft_of_gt hN hlo]
    set k : ℕ := ((y : ℤ) + (N : ℤ)).toNat
    set m : ℕ := ((N : ℤ) - (y : ℤ)).toNat
    have hk_pos : 1 ≤ k := by omega
    have hm_pos : 1 ≤ m := by omega
    rw [show ((y : ℤ) + 1 + (N : ℤ)).toNat = k + 1 by omega,
      show ((N : ℤ) - ((y : ℤ) + 1)).toNat = m - 1 by omega,
      show ((y : ℤ) - 1 + (N : ℤ)).toNat = k - 1 by omega,
      show ((N : ℤ) - ((y : ℤ) - 1)).toNat = m + 1 by omega]
    have hpm : (θ : ℝ) * (θ : ℝ) ^ (m - 1) = (θ : ℝ) ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hqk : (1 - (θ : ℝ)) * (1 - (θ : ℝ)) ^ (k - 1) = (1 - (θ : ℝ)) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hpow_id : (θ : ℝ) * ((θ : ℝ) ^ (m - 1) * (1 - (θ : ℝ)) ^ (k + 1)) +
        (1 - (θ : ℝ)) * ((θ : ℝ) ^ (m + 1) * (1 - (θ : ℝ)) ^ (k - 1)) =
        (θ : ℝ) ^ m * (1 - (θ : ℝ)) ^ k := by
      calc (θ : ℝ) * ((θ : ℝ) ^ (m - 1) * (1 - (θ : ℝ)) ^ (k + 1)) +
            (1 - (θ : ℝ)) * ((θ : ℝ) ^ (m + 1) * (1 - (θ : ℝ)) ^ (k - 1))
          = ((θ : ℝ) * (θ : ℝ) ^ (m - 1)) * ((1 - (θ : ℝ)) ^ k * (1 - (θ : ℝ))) +
              ((θ : ℝ) ^ m * (θ : ℝ)) * ((1 - (θ : ℝ)) * (1 - (θ : ℝ)) ^ (k - 1)) := by
            rw [pow_succ, pow_succ]; ring
        _ = (θ : ℝ) ^ m * (1 - (θ : ℝ)) ^ k := by rw [hpm, hqk]; ring
    let D : ℝ := (1 - 2 * (θ : ℝ)) * ((1 - (θ : ℝ)) ^ (2 * N) - (θ : ℝ) ^ (2 * N))
    have hD : D ≠ 0 := hden
    rw [Nat.cast_add_one k, Nat.cast_sub hk_pos, Nat.cast_one]
    change _ / D = 1 + ((θ : ℝ) * (_ / D) + (1 - (θ : ℝ)) * (_ / D))
    rw [mul_div_assoc', mul_div_assoc', ← add_div, one_add_div hD, div_left_inj₀ hD]
    dsimp only [D]
    linear_combination 2 * (N : ℝ) * hpow_id

/-- Uniform upper bound `2 * N / |1 - 2 * θ|` for the flat-potential expected hitting time of
`sserwBoundary N` from any starting state `x : sserwBox N` when `θ ≠ 1 / 2`. -/
theorem flatPotential_toReal_meanSetHittingTime_le {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ : (θ : ℝ) ≠ 1 / 2) (x : sserwBox N) :
    ((envKernel (flatPotentialKernel hN) θ).meanSetHittingTime (sserwBoundary N) x).toReal ≤
      2 * (N : ℝ) / |1 - 2 * (θ : ℝ)| := by
  rcases lt_or_gt_of_ne hθ with hlt | hgt
  · have hpos : 0 < 1 - 2 * (θ : ℝ) := by linarith
    rw [abs_of_pos hpos]
    refine (toReal_meanSetHittingTime_le_of_superharmonic _
      (u := fun y ↦ (((y : ℤ) + (N : ℤ) : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)))
      (fun y ↦ div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ (y : ℤ) + (N : ℤ) by
        have := y.2.1; omega)) hpos.le)
      (fun y hy ↦ by
        obtain ⟨hlo, hhi⟩ := box_interior_bounds hy
        rw [integral_env_flatPotential, coe_sserwStepRight_of_lt hN hhi,
          coe_sserwStepLeft_of_gt hN hlo]
        push_cast
        rw [mul_div_assoc', mul_div_assoc', ← add_div, one_add_div hpos.ne',
          div_le_div_iff_of_pos_right hpos]
        linarith) x).trans ?_
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have : (((x : ℤ) + (N : ℤ) : ℤ) : ℝ) ≤ (2 * (N : ℤ) : ℝ) := by
      exact_mod_cast (show (x : ℤ) + (N : ℤ) ≤ 2 * (N : ℤ) by have := x.2.2; omega)
    simpa using this
  · have hpos : 0 < 2 * (θ : ℝ) - 1 := by linarith
    rw [abs_of_neg (by linarith), neg_sub]
    refine (toReal_meanSetHittingTime_le_of_superharmonic _
      (u := fun y ↦ (((N : ℤ) - (y : ℤ) : ℤ) : ℝ) / (2 * (θ : ℝ) - 1))
      (fun y ↦ div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ (N : ℤ) - (y : ℤ) by
        have := y.2.2; omega)) hpos.le)
      (fun y hy ↦ by
        obtain ⟨hlo, hhi⟩ := box_interior_bounds hy
        rw [integral_env_flatPotential, coe_sserwStepRight_of_lt hN hhi,
          coe_sserwStepLeft_of_gt hN hlo]
        push_cast
        rw [mul_div_assoc', mul_div_assoc', ← add_div, one_add_div hpos.ne',
          div_le_div_iff_of_pos_right hpos]
        linarith) x).trans ?_
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have : (((N : ℤ) - (x : ℤ) : ℤ) : ℝ) ≤ (2 * (N : ℤ) : ℝ) := by
      exact_mod_cast (show (N : ℤ) - (x : ℤ) ≤ 2 * (N : ℤ) by have := x.2.1; omega)
    simpa using this

/-- Gambler's ruin upper bound on `{0, N}`: for `(θ : ℝ) < 1 / 2` and `1 ≤ (x : ℤ) ≤ N - 1`, the
expected hitting time of `{0, N}` from `x` under the flat-potential walk is at most
`(N - 1) / (1 - 2 * θ)`. -/
theorem flatPotential_toReal_meanSetHittingTime_zero_top_le {N : ℕ} (hN : 1 ≤ N)
    {θ : unitInterval} (hθ : (θ : ℝ) < 1 / 2) {x : sserwBox N}
    (hx1 : 1 ≤ (x : ℤ)) (hxN : (x : ℤ) ≤ (N : ℤ) - 1) :
    ((envKernel (flatPotentialKernel hN) θ).meanSetHittingTime
      {y : sserwBox N | (y : ℤ) = 0 ∨ (y : ℤ) = (N : ℤ)} x).toReal ≤
      ((N - 1 : ℕ) : ℝ) / (1 - 2 * (θ : ℝ)) := by
  let A₀ : Set (sserwBox N) := {y : sserwBox N | (y : ℤ) = 0 ∨ (y : ℤ) = (N : ℤ)}
  have hden : 0 < 1 - 2 * (θ : ℝ) := by linarith
  by_cases hθ0 : (θ : ℝ) = 0
  · have hθ_eq : θ = 0 := Subtype.ext hθ0
    have hdet : ∀ (k : ℕ) (y : sserwBox N), (y : ℤ) = (k : ℤ) → k ≤ N - 1 →
        (envKernel (flatPotentialKernel hN) 0).meanSetHittingTime A₀ y = (k : ℝ≥0∞) := by
      intro k
      induction k with
      | zero =>
        intro y hy _
        simpa using (envKernel (flatPotentialKernel hN) 0).meanSetHittingTime_eq_zero_of_mem
          MeasurableSet.of_discrete (show y ∈ A₀ by simp [A₀, hy])
      | succ k ih =>
        intro y hy hk
        have hy_not : y ∉ A₀ := by simp only [A₀, Set.mem_ofPred_eq, hy]; omega
        rw [(envKernel (flatPotentialKernel hN) 0).meanSetHittingTime_eq_one_add_lintegral
          MeasurableSet.of_discrete hy_not, envKernel_apply, flatPotentialKernel_apply,
          bernoulliMeasure_zero, lintegral_dirac' (a := sserwStepLeft hN y)
          (measurable_of_countable _),
          ih (sserwStepLeft hN y) (by rw [coe_sserwStepLeft_of_gt hN (by omega)]; omega)
            (by omega), Nat.cast_add, Nat.cast_one, add_comm]
    rw [hθ_eq, hdet (x : ℤ).toNat x (by omega) (by omega)]
    simp only [ENNReal.toReal_natCast, Set.Icc.coe_zero, mul_zero, sub_zero, div_one]
    exact_mod_cast (show (x : ℤ).toNat ≤ N - 1 by omega)
  · have hθ_pos : 0 < (θ : ℝ) := lt_of_le_of_ne θ.2.1 (Ne.symm hθ0)
    have h1θ_pos : 0 < 1 - (θ : ℝ) := by linarith
    let r : ℝ := (1 - (θ : ℝ)) / (θ : ℝ)
    have hr1 : 1 < r := (one_lt_div hθ_pos).mpr (by linarith)
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hr_ne : r ≠ 0 := hr0.ne'
    have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr1
    let C : ℝ := max ((N : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ^ 2)
      ((2 - 2 * (θ : ℝ)) / (1 - 2 * (θ : ℝ)) * (r ^ N / (r - 1)))
    have hC_pos : 0 < C := lt_of_lt_of_le
      (div_pos (mul_pos (by positivity) h1θ_pos) (sq_pos_of_pos hden)) (le_max_left _ _)
    let u : sserwBox N → ℝ := fun y ↦
      if (y : ℤ) = 0 ∨ (y : ℤ) = (N : ℤ) then 0
      else if 1 ≤ (y : ℤ) then ((y : ℤ) : ℝ) / (1 - 2 * (θ : ℝ))
      else ((y : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) + C * (1 - r ^ (y : ℤ))
    have hu_nn : ∀ y : sserwBox N, 0 ≤ u y := fun y ↦ by
      dsimp only [u]
      split_ifs with h0 h1
      · exact le_rfl
      · exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ (y : ℤ) by omega)) hden.le
      · have hy_neg : (y : ℤ) ≤ -1 := by omega
        have hy_lo_bound := y.2.1
        set m : ℕ := (-(y : ℤ)).toNat
        have hm1 : 1 ≤ m := by omega
        have hmN : m ≤ N := by omega
        have hry : r ^ (y : ℤ) = (r ^ m)⁻¹ := by
          rw [show (y : ℤ) = -(m : ℤ) by omega, zpow_neg, zpow_natCast]
        have hrm_ge : r ≤ r ^ m := by
          conv_lhs => rw [← pow_one r]
          exact pow_le_pow_right₀ hr1.le hm1
        have hry_le : r ^ (y : ℤ) ≤ (θ : ℝ) / (1 - (θ : ℝ)) := by
          rw [hry]
          have hinv : (r ^ m)⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 hrm_ge
          have hr_inv : r⁻¹ = (θ : ℝ) / (1 - (θ : ℝ)) := by dsimp only [r]; rw [inv_div]
          linarith
        have h1_ry : (1 - 2 * (θ : ℝ)) / (1 - (θ : ℝ)) ≤ 1 - r ^ (y : ℤ) := by
          have hid : 1 - (θ : ℝ) / (1 - (θ : ℝ)) = (1 - 2 * (θ : ℝ)) / (1 - (θ : ℝ)) := by
            field_simp [h1θ_pos.ne']; ring
          linarith
        have hC_ge1 : (N : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ^ 2 ≤ C := le_max_left _ _
        have hterm1 : (N : ℝ) / (1 - 2 * (θ : ℝ)) ≤ C * (1 - r ^ (y : ℤ)) := by
          have hprod : (N : ℝ) / (1 - 2 * (θ : ℝ)) =
              ((N : ℝ) * (1 - (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ^ 2) *
                ((1 - 2 * (θ : ℝ)) / (1 - (θ : ℝ))) := by
            field_simp [hden.ne', h1θ_pos.ne']
          rw [hprod]
          exact mul_le_mul hC_ge1 h1_ry (div_nonneg hden.le h1θ_pos.le) hC_pos.le
        have hneg_y : -((y : ℤ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (show -(y : ℤ) ≤ (N : ℤ) by omega)
        have hterm2 : -((y : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) ≤ (N : ℝ) / (1 - 2 * (θ : ℝ)) :=
          div_le_div_of_nonneg_right hneg_y hden.le
        have hdiv_neg : ((y : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) =
            -(-((y : ℤ) : ℝ) / (1 - 2 * (θ : ℝ))) := by ring
        linarith
    have hstep : ∀ y ∉ A₀,
        1 + ∫ z, u z ∂(envKernel (flatPotentialKernel hN) θ y) ≤ u y := fun y hy ↦ by
      have hy' : ¬ ((y : ℤ) = 0 ∨ (y : ℤ) = (N : ℤ)) := hy
      have hy_lo_bound := y.2.1
      have hy_hi_bound := y.2.2
      have hhi : (y : ℤ) < (N : ℤ) := lt_of_le_of_ne hy_hi_bound (fun h ↦ hy' (Or.inr h))
      rw [integral_env_flatPotential]
      by_cases hy_bot : (y : ℤ) = -(N : ℤ)
      · have hN0 : N ≠ 0 := by omega
        have hy_val : u y =
            (-(N : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) + C * (1 - r ^ (-(N : ℤ))) := by
          simp [u, hy_bot, hN0, (show ¬ (1 ≤ -(N : ℤ)) by omega)]
        have hu_step : ∀ z : sserwBox N, (z : ℤ) = -(N : ℤ) + 1 →
            u z = ((-(N : ℤ) + 1 : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) +
              C * (1 - r ^ (-(N : ℤ) + 1)) := fun z hz ↦ by
          dsimp only [u]
          rw [hz]
          by_cases hN1 : N = 1
          · subst hN1; simp
          · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
        rw [hy_val, hu_step _ (by rw [coe_sserwStepRight_of_lt hN hhi, hy_bot]),
          hu_step _ (coe_sserwStepLeft_bot hN hy_bot)]
        have hC_ge2 : (2 - 2 * (θ : ℝ)) / (1 - 2 * (θ : ℝ)) * (r ^ N / (r - 1)) ≤ C :=
          le_max_right _ _
        have hpow_inv : r ^ N * r ^ (-(N : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero N hr_ne)]
        have hprod : (2 - 2 * (θ : ℝ)) / (1 - 2 * (θ : ℝ)) ≤
            C * (r ^ (-(N : ℤ) + 1) - r ^ (-(N : ℤ))) := by
          have hmul := mul_le_mul_of_nonneg_right hC_ge2 hr_sub_pos.le
          have hsimp : (2 - 2 * (θ : ℝ)) / (1 - 2 * (θ : ℝ)) * (r ^ N / (r - 1)) * (r - 1) =
              (2 - 2 * (θ : ℝ)) / (1 - 2 * (θ : ℝ)) * r ^ N := by
            rw [mul_assoc, div_mul_cancel₀ _ hr_sub_pos.ne']
          rw [hsimp] at hmul
          have hmul2 := mul_le_mul_of_nonneg_right hmul (zpow_nonneg hr0.le (-(N : ℤ)))
          rw [mul_assoc ((2 - 2 * (θ : ℝ)) / (1 - 2 * (θ : ℝ))), hpow_inv, mul_one] at hmul2
          have hid : C * (r ^ (-(N : ℤ) + 1) - r ^ (-(N : ℤ))) =
              C * (r - 1) * r ^ (-(N : ℤ)) := by
            rw [zpow_add_one₀ hr_ne]; ring
          linarith
        have hlin_part : 1 + (((-(N : ℤ) + 1 : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) -
            (-(N : ℤ) : ℝ) / (1 - 2 * (θ : ℝ))) =
            (2 - 2 * (θ : ℝ)) / (1 - 2 * (θ : ℝ)) := by
          push_cast; rw [← sub_div, one_add_div hden.ne']; congr 1; ring
        linarith
      · have hlo : -(N : ℤ) < (y : ℤ) := lt_of_le_of_ne hy_lo_bound (Ne.symm hy_bot)
        by_cases hy1 : 1 ≤ (y : ℤ)
        · have hy_pos : u y = ((y : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) := by simp [u, hy', hy1]
          have hr_val :
              u (sserwStepRight hN y) ≤ (((y : ℤ) + 1 : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) := by
            dsimp only [u]; rw [coe_sserwStepRight_of_lt hN hhi]
            split_ifs with h1 h2
            · exact div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ (y : ℤ) + 1 by omega)) hden.le
            · exact le_rfl
            · omega
          have hl_val :
              u (sserwStepLeft hN y) = (((y : ℤ) - 1 : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) := by
            dsimp only [u]; rw [coe_sserwStepLeft_of_gt hN hlo]
            split_ifs with h1 h2
            · rcases h1 with h1a | h1b
              · rw [h1a]; simp
              · omega
            · rfl
            · omega
          rw [hy_pos, hl_val]
          have hcomb : 1 + ((θ : ℝ) * ((((y : ℤ) + 1 : ℤ) : ℝ) / (1 - 2 * (θ : ℝ))) +
              (1 - (θ : ℝ)) * ((((y : ℤ) - 1 : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)))) =
              ((y : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) := by
            push_cast
            rw [mul_div_assoc', mul_div_assoc', ← add_div, one_add_div hden.ne']
            congr 1; ring
          nlinarith [θ.2.1]
        · have hy_val : u y = ((y : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) + C * (1 - r ^ (y : ℤ)) := by
            simp [u, hy', hy1]
          have hr_val : u (sserwStepRight hN y) ≤
              (((y : ℤ) + 1 : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) + C * (1 - r ^ ((y : ℤ) + 1)) := by
            dsimp only [u]; rw [coe_sserwStepRight_of_lt hN hhi]
            split_ifs with h1 h2
            · have hy0 : (y : ℤ) + 1 = 0 := by omega
              rw [hy0]; simp
            · omega
            · exact le_rfl
          have hl_val : u (sserwStepLeft hN y) =
              (((y : ℤ) - 1 : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) + C * (1 - r ^ ((y : ℤ) - 1)) := by
            dsimp only [u]; rw [coe_sserwStepLeft_of_gt hN hlo]
            split_ifs with h1 h2
            · omega
            · omega
            · rfl
          rw [hy_val, hl_val]
          have hr_mul : (θ : ℝ) * r = 1 - (θ : ℝ) := by dsimp only [r]; field_simp [hθ_pos.ne']
          have hharm : (θ : ℝ) * (C * (1 - r ^ ((y : ℤ) + 1))) +
              (1 - (θ : ℝ)) * (C * (1 - r ^ ((y : ℤ) - 1))) = C * (1 - r ^ (y : ℤ)) := by
            rw [zpow_add_one₀ hr_ne, zpow_sub_one₀ hr_ne]
            calc (θ : ℝ) * (C * (1 - r ^ (y : ℤ) * r)) +
                  (1 - (θ : ℝ)) * (C * (1 - r ^ (y : ℤ) * r⁻¹))
                = C * (1 - ((θ : ℝ) * r) * r ^ (y : ℤ) -
                    (1 - (θ : ℝ)) * r⁻¹ * r ^ (y : ℤ)) := by ring
              _ = C * (1 - (1 - (θ : ℝ)) * r ^ (y : ℤ) -
                    ((θ : ℝ) * r) * r⁻¹ * r ^ (y : ℤ)) := by rw [hr_mul]
              _ = C * (1 - r ^ (y : ℤ)) := by
                    have hinv : ((θ : ℝ) * r) * r⁻¹ = (θ : ℝ) := by
                      rw [mul_assoc, mul_inv_cancel₀ hr_ne, mul_one]
                    rw [hinv]; ring
          have hlin : 1 + ((θ : ℝ) * ((((y : ℤ) + 1 : ℤ) : ℝ) / (1 - 2 * (θ : ℝ))) +
              (1 - (θ : ℝ)) * ((((y : ℤ) - 1 : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)))) =
              ((y : ℤ) : ℝ) / (1 - 2 * (θ : ℝ)) := by
            push_cast
            rw [mul_div_assoc', mul_div_assoc', ← add_div, one_add_div hden.ne']
            congr 1; ring
          nlinarith [θ.2.1]
    refine (toReal_meanSetHittingTime_le_of_superharmonic _ hu_nn hstep x).trans ?_
    have hx_not : ¬ ((x : ℤ) = 0 ∨ (x : ℤ) = (N : ℤ)) := by omega
    simp only [u, ite_eq_right_iff.mpr (fun h ↦ absurd h hx_not),
      ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h)]
    refine div_le_div_of_nonneg_right ?_ hden.le
    exact_mod_cast (show (x : ℤ) ≤ ((N - 1 : ℕ) : ℤ) by omega)

/-- **Flat-potential mean switching time (`\label{eq:timeGR}`, Section 3.3)** for all
`θ : unitInterval` (including `θ = 0` and `θ = 1`): equals `N ^ 2` when `θ = 1 / 2`, and
`N * (θ ^ N - (1 - θ) ^ N) / ((2 * θ - 1) * (θ ^ N + (1 - θ) ^ N))` when `θ ≠ 1 / 2`. -/
theorem flatPotential_meanSwitchingTime_eq {N : ℕ} (hN : 1 ≤ N) (θ : unitInterval) :
    meanSwitchingTime (flatPotentialKernel hN) (sserwOrigin N) (sserwBoundary N) θ =
      if (θ : ℝ) = 1 / 2 then (N : ℝ) ^ 2
      else (N : ℝ) * ((θ : ℝ) ^ N - (1 - (θ : ℝ)) ^ N) /
        ((2 * (θ : ℝ) - 1) * ((θ : ℝ) ^ N + (1 - (θ : ℝ)) ^ N)) := by
  rw [meanSwitchingTime_apply]
  split_ifs with hθ
  · rw [flatPotential_toReal_meanSetHittingTime_of_eq_half hN hθ, coe_sserwOrigin]; simp
  · rw [flatPotential_toReal_meanSetHittingTime_of_ne_half hN hθ, coe_sserwOrigin]
    rw [show ((0 : ℤ) + (N : ℤ)).toNat = N by omega,
      show ((N : ℤ) - (0 : ℤ)).toNat = N by omega]
    set p : ℝ := (θ : ℝ)
    set q : ℝ := 1 - p
    have hdiff : q ^ N - p ^ N ≠ 0 := fun h0 ↦ hθ (by
      have := (pow_left_inj₀ (sub_nonneg.mpr θ.2.2) θ.2.1 (by omega : N ≠ 0)).mp
        (sub_eq_zero.mp h0)
      linarith)
    have hsum : p ^ N + q ^ N ≠ 0 := fun h0 ↦ by
      have hp0 : p ^ N = 0 := by linarith [pow_nonneg θ.2.1 N, pow_nonneg (sub_nonneg.mpr θ.2.2) N]
      have hq0 : q ^ N = 0 := by linarith [pow_nonneg θ.2.1 N, pow_nonneg (sub_nonneg.mpr θ.2.2) N]
      have hp : p = 0 := eq_zero_of_pow_eq_zero hp0
      have hq : q = 0 := eq_zero_of_pow_eq_zero hq0
      dsimp only [q] at hq; linarith
    have h2N : q ^ (2 * N) - p ^ (2 * N) = (q ^ N - p ^ N) * (p ^ N + q ^ N) := by
      rw [two_mul, pow_add, pow_add]; ring
    have hp2N : p ^ (2 * N) = p ^ N * p ^ N := by rw [two_mul, pow_add]
    have hnum : (N : ℝ) * ((q ^ N - p ^ N) * (p ^ N + q ^ N)) -
        2 * (N : ℝ) * (p ^ N * q ^ N - p ^ (2 * N)) = (N : ℝ) * (q ^ N - p ^ N) ^ 2 := by
      rw [hp2N]; ring
    rw [h2N, hnum]
    field_simp [hdiff, hsum, (show 1 - 2 * p ≠ 0 by intro h; apply hθ; linarith),
      (show 2 * p - 1 ≠ 0 by intro h; apply hθ; linarith)]
    ring

/-- **Ratio form of `\eqref{eq:timeGR}`** for `0 < θ` and `θ ≠ 1 / 2`:
`m_N(θ) = N / (1 - 2θ) - (2N / (1 - 2θ)) / (((1 - θ) / θ) ^ N + 1)`. -/
theorem flatPotential_meanSwitchingTime_eq_of_pos {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ : (θ : ℝ) ≠ 1 / 2) :
    meanSwitchingTime (flatPotentialKernel hN) (sserwOrigin N) (sserwBoundary N) θ =
      (N : ℝ) / (1 - 2 * (θ : ℝ)) -
        (2 * (N : ℝ) / (1 - 2 * (θ : ℝ))) / (((1 - (θ : ℝ)) / (θ : ℝ)) ^ N + 1) := by
  rw [flatPotential_meanSwitchingTime_eq hN θ, ite_eq_right_iff.mpr (fun h ↦ absurd h hθ), div_pow]
  set p : ℝ := (θ : ℝ)
  set q : ℝ := 1 - p
  have hpN : p ^ N ≠ 0 := pow_ne_zero N hθ0.ne'
  have h1 : 1 - 2 * p ≠ 0 := by intro h; apply hθ; linarith
  have h2 : 2 * p - 1 ≠ 0 := by intro h; apply hθ; linarith
  have hp_pos : 0 < p ^ N := pow_pos hθ0 N
  have hq_nn : 0 ≤ q ^ N := pow_nonneg (sub_nonneg.mpr θ.2.2) N
  have hsum : p ^ N + q ^ N ≠ 0 := by linarith
  have hfrac : ((q ^ N / p ^ N) + 1)⁻¹ = p ^ N / (p ^ N + q ^ N) := by
    rw [inv_eq_iff_eq_inv]; field_simp [hpN, hsum]; ring
  rw [div_eq_mul_inv (2 * (N : ℝ) / (1 - 2 * p)) (q ^ N / p ^ N + 1), hfrac]
  field_simp [h1, h2, hsum]
  ring

/-- Probability that the flat-potential walk with rightward jump probability `1 - θ`
(`unitInterval.symm θ`) started at `0` hits `N` before `-N` (`0 < θ < 1`):
`(1 + (θ / (1 - θ)) ^ N)⁻¹`. -/
theorem flatPotential_hitBeforeProb_right {N : ℕ} (hN : 1 ≤ N) {θ : unitInterval}
    (hθ0 : 0 < (θ : ℝ)) (hθ1 : (θ : ℝ) < 1) :
    (envKernel (flatPotentialKernel hN) (unitInterval.symm θ)).hitBeforeProb
        {⟨(N : ℤ), ⟨by omega, by omega⟩⟩} {⟨-(N : ℤ), ⟨by omega, by omega⟩⟩}
        (sserwOrigin N) =
      (1 + ((θ : ℝ) / (1 - (θ : ℝ))) ^ N)⁻¹ := by
  let B : Set (sserwBox N) := {⟨(N : ℤ), ⟨by omega, by omega⟩⟩}
  let C : Set (sserwBox N) := {⟨-(N : ℤ), ⟨by omega, by omega⟩⟩}
  have hBC : Disjoint B C := Set.disjoint_singleton.mpr fun h ↦ by
    have := congrArg Subtype.val h; dsimp at this; omega
  have hBC_eq : B ∪ C = sserwBoundary N := by
    ext y; simp only [B, C, Set.mem_union, Set.mem_singleton_iff, mem_sserwBoundary_iff,
      Subtype.ext_iff]; tauto
  have hmean : ∀ y : sserwBox N,
      (envKernel (flatPotentialKernel hN) (unitInterval.symm θ)).meanSetHittingTime
        (B ∪ C) y ≠ ⊤ := by
    rw [hBC_eq]; exact flatPotential_meanSetHittingTime_ne_top hN (unitInterval.symm θ)
  by_cases hθ : (θ : ℝ) = 1 / 2
  · let u : sserwBox N → ℝ := fun y ↦ (((y : ℤ) + (N : ℤ) : ℤ) : ℝ) / (2 * (N : ℝ))
    have hu : u (sserwOrigin N) =
        (envKernel (flatPotentialKernel hN) (unitInterval.symm θ)).hitBeforeProb B C
          (sserwOrigin N) := by
      refine eq_hitBeforeProb_box _ hBC hmean ?_ ?_ ?_ (sserwOrigin N)
      · intro y hy; rw [Set.mem_singleton_iff.mp hy]; dsimp only [u]; push_cast
        field_simp [(show (N : ℝ) ≠ 0 by positivity)]; ring
      · intro y hy; rw [Set.mem_singleton_iff.mp hy]; dsimp only [u]; simp
      · intro y hy
        rw [hBC_eq] at hy
        obtain ⟨hlo, hhi⟩ := box_interior_bounds hy
        rw [integral_env_flatPotential]
        dsimp only [u]
        rw [coe_sserwStepRight_of_lt hN hhi, coe_sserwStepLeft_of_gt hN hlo,
          unitInterval.coe_symm_eq, hθ]
        push_cast; field_simp [(show (N : ℝ) ≠ 0 by positivity)]; ring
    rw [← hu]
    dsimp only [u]
    rw [coe_sserwOrigin, hθ]
    norm_num [one_pow]
    field_simp [(show (N : ℝ) ≠ 0 by positivity)]
  · set r : ℝ := (θ : ℝ) / (1 - (θ : ℝ))
    have hr_pos : 0 < r := div_pos hθ0 (sub_pos.mpr hθ1)
    have hr_ne1 : r ≠ 1 := fun h1 ↦ hθ (by
      have := (div_eq_one_iff_eq (sub_pos.mpr hθ1).ne').mp h1; linarith)
    have hr2N : 1 - r ^ (2 * N) ≠ 0 := fun h0 ↦ hr_ne1
      ((pow_left_inj₀ zero_le_one hr_pos.le (by omega : 2 * N ≠ 0)).mp
        (by simpa only [one_pow] using sub_eq_zero.mp h0)).symm
    let u : sserwBox N → ℝ := fun y ↦
      (1 - r ^ ((y : ℤ) + (N : ℤ)).toNat) / (1 - r ^ (2 * N))
    have hu : u (sserwOrigin N) =
        (envKernel (flatPotentialKernel hN) (unitInterval.symm θ)).hitBeforeProb B C
          (sserwOrigin N) := by
      refine eq_hitBeforeProb_box _ hBC hmean ?_ ?_ ?_ (sserwOrigin N)
      · intro y hy; rw [Set.mem_singleton_iff.mp hy]; dsimp only [u]
        rw [show ((N : ℤ) + (N : ℤ)).toNat = 2 * N by omega, div_self hr2N]
      · intro y hy; rw [Set.mem_singleton_iff.mp hy]; dsimp only [u]
        rw [show (-(N : ℤ) + (N : ℤ)).toNat = 0 by omega]; simp
      · intro y hy
        rw [hBC_eq] at hy
        obtain ⟨hlo, hhi⟩ := box_interior_bounds hy
        rw [integral_env_flatPotential]
        dsimp only [u]
        rw [coe_sserwStepRight_of_lt hN hhi, coe_sserwStepLeft_of_gt hN hlo,
          unitInterval.coe_symm_eq]
        set k : ℕ := ((y : ℤ) + (N : ℤ)).toNat
        have hk1 : 1 ≤ k := by omega
        rw [show ((y : ℤ) + 1 + (N : ℤ)).toNat = k + 1 by omega,
          show ((y : ℤ) - 1 + (N : ℤ)).toNat = k - 1 by omega]
        have hrk : r * r ^ (k - 1) = r ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hr_mul : (1 - (θ : ℝ)) * r = (θ : ℝ) := by
          dsimp only [r]; field_simp [(sub_pos.mpr hθ1).ne']
        have hharm : (1 - (θ : ℝ)) * r ^ (k + 1) + (θ : ℝ) * r ^ (k - 1) = r ^ k := by
          calc (1 - (θ : ℝ)) * r ^ (k + 1) + (θ : ℝ) * r ^ (k - 1)
              = ((1 - (θ : ℝ)) * r) * r ^ k + (θ : ℝ) * r ^ (k - 1) := by rw [pow_succ]; ring
            _ = (θ : ℝ) * r ^ k + ((1 - (θ : ℝ)) * r) * r ^ (k - 1) := by rw [hr_mul]
            _ = (θ : ℝ) * r ^ k + (1 - (θ : ℝ)) * (r * r ^ (k - 1)) := by ring
            _ = r ^ k := by rw [hrk]; ring
        field_simp [hr2N]
        linear_combination hharm
    rw [← hu]
    dsimp only [u]
    rw [coe_sserwOrigin, show ((0 : ℤ) + (N : ℤ)).toNat = N by omega]
    have hrN : 1 - r ^ N ≠ 0 := fun h0 ↦ hr_ne1
      ((pow_left_inj₀ zero_le_one hr_pos.le (by omega : N ≠ 0)).mp
        (by simpa only [one_pow] using sub_eq_zero.mp h0)).symm
    have hfac : 1 - r ^ (2 * N) = (1 - r ^ N) * (1 + r ^ N) := by rw [two_mul, pow_add]; ring
    rw [hfac, div_mul_eq_div_div, div_self hrN, one_div]

end FlatPotentialHitting

end Papers.arxiv_2010_13279

end
