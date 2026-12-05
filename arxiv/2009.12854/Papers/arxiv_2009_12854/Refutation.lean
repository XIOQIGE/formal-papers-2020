module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of a meromorphic
   function and its linear difference polynomial sharing two sets with finite weight",
   arXiv:2009.12854, https://arxiv.org/abs/2009.12854. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
public import PaperLib.Analysis.Nevanlinna.Counting
public import Papers.arxiv_2009_12854.Defs

import Papers.arxiv_2009_12854.Lemma28Witness
import Papers.arxiv_2009_12854.Lemma28Disproof
import Mathlib.Analysis.Complex.Exponential

/-!
# Infinite-Order Counterexamples and Non-Vacuity for Theorem 1.1

Formal infinite-order counterexamples under standard Lean axioms showing that the uniqueness
conclusion of `Theorem 1.1` from `main.tex`
(`arXiv:2009.12854v1`) fails at `n = 2m + 3 = 5` without the finite Nevanlinna order hypothesis,
even under both `IsPolyParamsCorrected` and `IsPolyParams` with all roots of `P(z)` simple,
together with a joint non-vacuity witness for the full finite-order standing hypotheses.

## Main declarations

* `Papers.arxiv_2009_12854.theorem_1_1_without_finite_order_disproof`: exhibits a `k = 0`
  infinite-order entire transcendental witness (`lem28Fn`, `L(z, f) = f(z + \pi i)`) satisfying
  both `IsPolyParamsCorrected` and `IsPolyParams`, simple roots of `polyP`, `SatisfiesSumOne`,
  and sharing `(S, 3)` and `(\infty, 0)` while `f \not\equiv L`.
* `Papers.arxiv_2009_12854.theorem_1_1_without_finite_order_disproof_higher_order`: higher-order
  (`k = 1`, `Fin 2`) witness with distinct shifts `cL 0 = \pi i`, `cL 1 = 3\pi i` and coefficients
  `1/2, 1/2` summing to `1` for the same entire transcendental function `lem28Fn`.
* `Papers.arxiv_2009_12854.theorem_1_1_standing_hypotheses_nonvacuous`: exhibits a concrete
  transcendental finite-order witness (`Complex.exp`) jointly satisfying `IsPolyParams`,
  `IsPolyParamsCorrected`, `SatisfiesSumOne`, distinct shifts, and all sharing hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Lines 135--138: `Theorem 1.1`.
-/

public section

open Filter Function MeromorphicOn Polynomial Real Set Topology ValueDistribution

namespace Papers.arxiv_2009_12854

/-! ### Private Helpers -/

private lemma lem28_sharesValue_top_zero : SharesValue lem28Fn lem28Shift ⊤ 0 := by
  rw [sharesValue_iff]
  intro z
  simp [valueMultiplicity_top_eq_poleMultiplicity,
    poleMultiplicity_eq_zero_of_analyticAt (differentiable_lem28Fn.analyticAt z),
    poleMultiplicity_eq_zero_of_analyticAt (differentiable_lem28Shift.analyticAt z)]

private lemma lem28_not_eventuallyEq_shift : ¬ lem28Fn =ᶠ[codiscrete ℂ] lem28Shift := by
  intro heq
  obtain ⟨z₀, hf0, hL0, _, _⟩ := lem28_exists_zero_point
  have hnhds : lem28Fn =ᶠ[𝓝[≠] z₀] lem28Shift :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp heq z₀
  have hcont : lem28Fn z₀ = lem28Shift z₀ :=
    tendsto_nhds_unique
      ((differentiable_lem28Fn z₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((differentiable_lem28Shift z₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        hnhds.symm)
  rw [hf0, hL0] at hcont
  norm_num at hcont

private lemma lem28Fn_add_three_pi_mul_I (z : ℂ) :
    lem28Fn (z + 3 * ↑Real.pi * Complex.I) = lem28Shift z := by
  rw [lem28Fn_def, lem28Shift_def,
    show z + 3 * ↑Real.pi * Complex.I =
        (z + ↑Real.pi * Complex.I) + 2 * ↑Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-! ### Infinite-Order Counterexamples and Joint Non-Vacuity -/

/-- Infinite-order counterexample for a single-shift (`k = 0`) linear difference polynomial:
under both `IsPolyParamsCorrected` and `IsPolyParams` with all roots of `polyP` simple and
`n = 2m + 3 = 5`, the transcendental entire function `lem28Fn` and `L(z, f) = f(z + \pi i)` share
`(S, 3)` and `(\infty, 0)` while failing to agree on a codiscrete set. -/
theorem theorem_1_1_without_finite_order_disproof :
    ∃ (a b c d : ℂ) (n m : ℕ) (bL : Fin 1 → ℂ → ℂ) (cL : Fin 1 → ℂ) (f : ℂ → ℂ),
      IsPolyParamsCorrected a b c d n m ∧ IsPolyParams a b c d n m ∧ 2 * m + 3 ≤ n ∧
        (∀ z : ℂ, (polyP a b c d n m).eval z = 0 →
          (polyP a b c d n m).rootMultiplicity z = 1) ∧
        Meromorphic f ∧ IsTranscendental f ∧ IsLinearDiffCoeffs f bL ∧ SatisfiesSumOne bL ∧
        SharesSet f (evalLinearDiffPoly bL cL f)
          {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP a b c d n m).eval z = 0} 3 ∧
        SharesValue f (evalLinearDiffPoly bL cL f) ⊤ 0 ∧
        ¬ f =ᶠ[codiscrete ℂ] evalLinearDiffPoly bL cL f := by
  let bL : Fin 1 → ℂ → ℂ := ![fun _ ↦ 1]
  let cL : Fin 1 → ℂ := ![↑Real.pi * Complex.I]
  have hbL : IsLinearDiffCoeffs lem28Fn bL := by
    rw [isLinearDiffCoeffs_def]
    refine ⟨fun j ↦ ?_, fun h0 ↦ ?_⟩
    · fin_cases j
      exact isSmallFunction_const isTranscendental_lem28Fn 1
    · obtain ⟨_, hz⟩ := Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 0)
      simp [bL] at hz
  have hsum : SatisfiesSumOne bL := by
    rw [satisfiesSumOne_def]
    exact Eventually.of_forall fun _ ↦ by simp [bL]
  have hL_eq : evalLinearDiffPoly bL cL lem28Fn = lem28Shift :=
    funext fun z ↦ by simp [evalLinearDiffPoly_zero_order, bL, cL, lem28Shift_eq]
  refine ⟨(lem28ParamA : ℂ), 10 / 3, 5, 2, 5, 1, bL, cL, lem28Fn,
    isPolyParamsCorrected_lem28, isPolyParams_lem28, by decide,
    fun z hz ↦ (lem28_polyP_simple_zero hz).2,
    meromorphic_of_differentiable differentiable_lem28Fn, isTranscendental_lem28Fn, hbL, hsum,
    ?_, ?_, ?_⟩
  · rw [hL_eq]
    exact lem28_sharesSet_top.mono le_top
  · rw [hL_eq]
    exact lem28_sharesValue_top_zero
  · rw [hL_eq]
    exact lem28_not_eventuallyEq_shift

/-- Higher-order (`k = 1`, `Fin 2`) infinite-order counterexample with distinct shifts
`cL 0 = \pi i`, `cL 1 = 3\pi i` and constant coefficients `1/2, 1/2` summing to `1`: under both
`IsPolyParamsCorrected` and `IsPolyParams` with all roots of `polyP` simple and `n = 2m + 3 = 5`,
`lem28Fn` and `L(z, lem28Fn)` share `(S, 3)` and `(\infty, 0)` while failing to agree. -/
theorem theorem_1_1_without_finite_order_disproof_higher_order :
    ∃ (a b c d : ℂ) (n m : ℕ) (bL : Fin 2 → ℂ → ℂ) (cL : Fin 2 → ℂ) (f : ℂ → ℂ),
      IsPolyParamsCorrected a b c d n m ∧ IsPolyParams a b c d n m ∧ 2 * m + 3 ≤ n ∧
        (∀ z : ℂ, (polyP a b c d n m).eval z = 0 →
          (polyP a b c d n m).rootMultiplicity z = 1) ∧
        Meromorphic f ∧ IsTranscendental f ∧
        IsLinearDiffCoeffs f bL ∧ SatisfiesSumOne bL ∧ cL 0 ≠ cL 1 ∧
        SharesSet f (evalLinearDiffPoly bL cL f)
          {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP a b c d n m).eval z = 0} 3 ∧
        SharesValue f (evalLinearDiffPoly bL cL f) ⊤ 0 ∧
        ¬ f =ᶠ[codiscrete ℂ] evalLinearDiffPoly bL cL f := by
  let bL : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1 / 2, fun _ ↦ 1 / 2]
  let cL : Fin 2 → ℂ := ![↑Real.pi * Complex.I, 3 * ↑Real.pi * Complex.I]
  have hbL : IsLinearDiffCoeffs lem28Fn bL := by
    rw [isLinearDiffCoeffs_def]
    refine ⟨fun j ↦ ?_, fun h0 ↦ ?_⟩
    · fin_cases j <;> exact isSmallFunction_const isTranscendental_lem28Fn (1 / 2)
    · obtain ⟨_, hz⟩ := Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 0)
      simp [bL] at hz
  have hsum : SatisfiesSumOne bL := by
    rw [satisfiesSumOne_def]
    refine Eventually.of_forall fun _ ↦ ?_
    simp [bL, Fin.sum_univ_two]
    norm_num
  have hcdiff : cL 0 ≠ cL 1 := by
    intro h
    have him := congrArg Complex.im h
    have h1 : (cL 0).im = Real.pi := by dsimp [cL]; simp
    have h2 : (cL 1).im = 3 * Real.pi := by dsimp [cL]; simp
    rw [h1, h2] at him
    linarith [Real.pi_pos]
  have hL_eq : evalLinearDiffPoly bL cL lem28Fn = lem28Shift := by
    ext z
    rw [evalLinearDiffPoly_def, Fin.sum_univ_two]
    dsimp [bL, cL]
    rw [lem28Shift_eq, lem28Fn_add_three_pi_mul_I]
    ring
  refine ⟨(lem28ParamA : ℂ), 10 / 3, 5, 2, 5, 1, bL, cL, lem28Fn,
    isPolyParamsCorrected_lem28, isPolyParams_lem28, by decide,
    fun z hz ↦ (lem28_polyP_simple_zero hz).2,
    meromorphic_of_differentiable differentiable_lem28Fn, isTranscendental_lem28Fn,
    hbL, hsum, hcdiff, ?_, ?_, ?_⟩
  · rw [hL_eq]
    exact lem28_sharesSet_top.mono le_top
  · rw [hL_eq]
    exact lem28_sharesValue_top_zero
  · rw [hL_eq]
    exact lem28_not_eventuallyEq_shift

/-- Joint non-vacuity of the standing hypotheses: exhibits a transcendental entire function of
finite Nevanlinna order (`Complex.exp`), a `k = 1` admissible linear difference polynomial with
distinct shifts and coefficients summing to `1`, and polynomial parameters jointly satisfying both
`IsPolyParams` and `IsPolyParamsCorrected` together with all sharing hypotheses. -/
theorem theorem_1_1_standing_hypotheses_nonvacuous :
    ∃ (a b c d : ℂ) (n m : ℕ) (bL : Fin 2 → ℂ → ℂ) (cL : Fin 2 → ℂ) (f : ℂ → ℂ),
      IsPolyParams a b c d n m ∧ IsPolyParamsCorrected a b c d n m ∧ 2 * m + 3 ≤ n ∧
        Meromorphic f ∧ IsTranscendental f ∧ IsFiniteNevanlinnaOrder f ∧
        IsLinearDiffCoeffs f bL ∧ SatisfiesSumOne bL ∧ cL 0 ≠ cL 1 ∧
        SharesSet f (evalLinearDiffPoly bL cL f)
          {w | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ (polyP a b c d n m).eval z = 0} 3 ∧
        SharesValue f (evalLinearDiffPoly bL cL f) ⊤ 0 := by
  have hp : IsPolyParams 1 (10 / 3) 5 2 5 1 := by
    rw [isPolyParams_def]
    refine ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, fun ω hω ↦ ?_⟩
    have hω' := lem28_omegaRoot_eq_neg_one hω
    subst hω'
    rw [gammaVal_def]
    norm_num
  have hpc : IsPolyParamsCorrected 1 (10 / 3) 5 2 5 1 := by
    rw [isPolyParamsCorrected_def]
    refine ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, fun ω hω ↦ ?_⟩
    have hω' := lem28_omegaRoot_eq_neg_one hω
    subst hω'
    rw [gammaValCorrected_def]
    norm_num
  let bL : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1 / 2, fun _ ↦ 1 / 2]
  let cL : Fin 2 → ℂ := ![0, 2 * ↑Real.pi * Complex.I]
  have hbL : IsLinearDiffCoeffs Complex.exp bL := by
    rw [isLinearDiffCoeffs_def]
    refine ⟨fun j ↦ ?_, fun h0 ↦ ?_⟩
    · fin_cases j <;> exact isSmallFunction_const isTranscendental_exp (1 / 2)
    · obtain ⟨_, hz⟩ := Filter.Eventually.exists (mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 0)
      simp [bL] at hz
  have hsum : SatisfiesSumOne bL := by
    rw [satisfiesSumOne_def]
    refine Eventually.of_forall fun _ ↦ ?_
    simp [bL, Fin.sum_univ_two]
    norm_num
  have hcdiff : cL 0 ≠ cL 1 := by
    dsimp [cL]
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hL_eq : evalLinearDiffPoly bL cL Complex.exp = Complex.exp := by
    ext z
    rw [evalLinearDiffPoly_def, Fin.sum_univ_two]
    dsimp [bL, cL]
    simp only [add_zero, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    ring
  refine ⟨1, 10 / 3, 5, 2, 5, 1, bL, cL, Complex.exp, hp, hpc, by decide,
    meromorphic_of_differentiable Complex.differentiable_exp, isTranscendental_exp,
    isFiniteNevanlinnaOrder_cexp, hbL, hsum, hcdiff, ?_, ?_⟩
  · rw [hL_eq, sharesSet_def]
  · rw [hL_eq, sharesValue_def]

end Papers.arxiv_2009_12854
