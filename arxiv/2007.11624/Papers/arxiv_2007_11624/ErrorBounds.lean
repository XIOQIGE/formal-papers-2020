module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Meister, Simon C. Benjamin, Earl T.
   Campbell, "Tailoring Term Truncations for Electronic Structure Calculations Using a Linear
   Combination of Unitaries", arXiv:2007.11624, https://arxiv.org/abs/2007.11624, DOI:
   https://doi.org/10.22331/q-2022-02-02-637. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_11624.Circuit
public import Papers.arxiv_2007_11624.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Error Bounds for Single and Repeated Time Steps: Lemmas 4 and 5 (`arXiv:2007.11624`)

This module formalizes Section 2.4 ("Error bounds", `main.tex:231–245`) and Lemmas 4–5 of
Appendix B (`lemma:delta_L`, `lemma:error_repetitions`, `main.tex:1085–1135`) of
Meister, Benjamin, and Campbell (`arXiv:2007.11624`):

- Exact partial-order Taylor truncation bound (`norm_timeEvolution_sub_truncatedEvolution_le` and
  `norm_timeEvolution_sub_truncatedEvolution_timeStepInfty_le`):
  `‖U(t) - U_{L_vec}(t)‖ ≤ exp(t Λ) - s_{L_vec}(t)` for all `t ≥ 0` and all truncations `L_vec`,
  giving `‖U(t_∞) - U_{L_vec}(t_∞)‖ ≤ ε_{L_vec} = 2 - s_{L_vec}(t_∞)`.
- **Lemma 4** (`lemma:delta_L`, `main.tex:1085–1122`):
  - Exact algebraic expansion (`amplifiedOp_sub_unitary_eq`, `main.tex:1113–1114`).
  - Sharp small-error bound `δ_{L_vec}(t_∞) ≤ ε_{L_vec} + 4 ε_{L_vec}²` for `ε_{L_vec} ≤ 1 / 3`
    (`lemma_delta_L_of_le_one_third`) and universal quadratic-remainder bound
    `δ_{L_vec}(t_∞) ≤ ε_{L_vec} + 15 ε_{L_vec}²` for all Hamiltonians and truncations
    (`lemma_delta_L`), matching Section 2.4 (`main.tex:240`) and the proof conclusion
    `δ_n ≤ ε_n + O(ε_n²)` (`main.tex:1119`).
  - Formalization note counterexample (`lemma_delta_L_literal_counterexample`): for the 1-term
    unitary Hamiltonian `H = I` on `ℂ²` at `n = 0`, `ε_0 = 1 < δ_0(t_∞)`, showing that the
    `+ O(ε_{L_vec}²)` remainder stated in Section 2.4 and the proof of Lemma 4 cannot be dropped
    from the literal inequality `δ_{L_vec}(t_∞) ≤ ε_{L_vec}` in `main.tex:1088`.
- **Lemma 5** (`lemma:error_repetitions`, `main.tex:1124–1135`):
  - Exact multi-step bound `‖U(t_∞)^r - Ã_{L_vec}(t_∞)^r‖ ≤ r δ_{L_vec}(t_∞)` with zero
    higher-order remainder (`lemma_error_repetitions`, `lemma_error_repetitions_totalTime`),
    derived via the contraction bound `‖Ã_{L_vec}‖ ≤ 1` from `Circuit.lean`.
  - General operator bound `‖U^r - A^r‖ ≤ (1 + ‖U - A‖)^r - 1` (`lemma_error_repetitions_general`)
    for arbitrary non-contractive approximations `A`.
-/

public section

namespace Papers.arxiv_2007_11624

open scoped BigOperators

section TruncationError

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {L : ℕ}

/-- Norm of the dropped tail of the Hamiltonian `H - ∑_{ℓ < m} α_ℓ h_ℓ` is bounded by
`Λ - Λ(m)`. -/
theorem norm_hamiltonian_sub_partialSumOp_le (H : LCUHamiltonian ℋ L) (m : ℕ) :
    ‖H.hamiltonian - H.partialSumOp m‖ ≤ H.totalWeight - H.partialWeight m := by
  rw [H.hamiltonian_eq, H.partialSumOp_eq, H.totalWeight_eq, H.partialWeight_eq,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  split_ifs
  · simp
  · simp only [sub_zero, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (H.coeff_pos ℓ))]
    exact mul_le_of_le_one_right (le_of_lt (H.coeff_pos ℓ)) (H.norm_term_le_one ℓ)

/-- Termwise operator error at Taylor order `k`:
`‖H^k - orderedPartialProd H τ k‖ ≤ Λ^k - weightProd H τ k` for every `k : ℕ` and every
partial-order truncation `τ`. -/
theorem norm_pow_hamiltonian_sub_orderedPartialProd_le (H : LCUHamiltonian ℋ L)
    (τ : Truncation L) (k : ℕ) :
    ‖H.hamiltonian ^ k - H.orderedPartialProd τ k‖ ≤ H.totalWeight ^ k - H.weightProd τ k := by
  induction k with
  | zero =>
    simp [LCUHamiltonian.orderedPartialProd_zero]
  | succ k ih =>
    rw [pow_succ, LCUHamiltonian.orderedPartialProd_succ, pow_succ, H.weightProd_succ]
    have hdecomp : H.hamiltonian ^ k * H.hamiltonian -
        H.orderedPartialProd τ k ∘L H.partialSumOp (τ.entry k) =
        (H.hamiltonian ^ k - H.orderedPartialProd τ k) ∘L H.hamiltonian +
          H.orderedPartialProd τ k ∘L (H.hamiltonian - H.partialSumOp (τ.entry k)) := by
      change (H.hamiltonian ^ k) ∘L H.hamiltonian -
          H.orderedPartialProd τ k ∘L H.partialSumOp (τ.entry k) = _
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      abel
    rw [hdecomp]
    have h1 : ‖(H.hamiltonian ^ k - H.orderedPartialProd τ k) ∘L H.hamiltonian‖ ≤
        (H.totalWeight ^ k - H.weightProd τ k) * H.totalWeight :=
      le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
        (mul_le_mul ih H.norm_hamiltonian_le_totalWeight (norm_nonneg _)
          (sub_nonneg.mpr (H.weightProd_le_pow τ k)))
    have h2 : ‖H.orderedPartialProd τ k ∘L (H.hamiltonian - H.partialSumOp (τ.entry k))‖ ≤
        H.weightProd τ k * (H.totalWeight - H.partialWeight (τ.entry k)) :=
      le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
        (mul_le_mul (H.norm_orderedPartialProd_le τ k)
          (norm_hamiltonian_sub_partialSumOp_le H (τ.entry k)) (norm_nonneg _)
          (H.weightProd_nonneg τ k))
    calc
      ‖(H.hamiltonian ^ k - H.orderedPartialProd τ k) ∘L H.hamiltonian +
          H.orderedPartialProd τ k ∘L (H.hamiltonian - H.partialSumOp (τ.entry k))‖
          ≤ ‖(H.hamiltonian ^ k - H.orderedPartialProd τ k) ∘L H.hamiltonian‖ +
            ‖H.orderedPartialProd τ k ∘L (H.hamiltonian - H.partialSumOp (τ.entry k))‖ :=
        norm_add_le _ _
      _ ≤ (H.totalWeight ^ k - H.weightProd τ k) * H.totalWeight +
            H.weightProd τ k * (H.totalWeight - H.partialWeight (τ.entry k)) := add_le_add h1 h2
      _ = H.totalWeight ^ k * H.totalWeight -
            H.weightProd τ k * H.partialWeight (τ.entry k) := by ring

/-- **Lemma 4 Step 1 (`main.tex:1098–1108, 1121`)**:
For any `t ≥ 0` and any generalized truncation `τ`, the Taylor truncation error satisfies
`‖U(t) - U_{L_vec}(t)‖ ≤ exp(t Λ) - s_{L_vec}(t)`. -/
theorem norm_timeEvolution_sub_truncatedEvolution_le (H : LCUHamiltonian ℋ L)
    (τ : Truncation L) {t : ℝ} (ht : 0 ≤ t) :
    ‖H.timeEvolution t - H.truncatedEvolution τ t‖ ≤
      Real.exp (t * H.totalWeight) - H.normConst τ t := by
  have hexp_hasSum : HasSum
      (fun k : ℕ ↦ (((-Complex.I * (t : ℂ)) ^ k) / (k.factorial : ℂ)) • H.hamiltonian ^ k)
      (H.timeEvolution t) := by
    rw [H.timeEvolution_eq_exp]
    have h0 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
      ((-(Complex.I * (t : ℂ))) • H.hamiltonian)
    refine h0.congr_fun fun k ↦ ?_
    rw [smul_pow, smul_smul, ← neg_mul, div_eq_inv_mul]
  have htrunc_hasSum : HasSum
      (fun k : ℕ ↦
        (((-Complex.I * (t : ℂ)) ^ k) / (k.factorial : ℂ)) • H.orderedPartialProd τ k)
      (H.truncatedEvolution τ t) := by
    rw [H.truncatedEvolution_eq_sum_range τ t le_rfl]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    have hgt : τ.activeOrder < k := by omega
    simp [H.orderedPartialProd_eq_zero_of_gt_activeOrder τ hgt]
  have hdiff_hasSum : HasSum
      (fun k : ℕ ↦ (((-Complex.I * (t : ℂ)) ^ k) / (k.factorial : ℂ)) •
        (H.hamiltonian ^ k - H.orderedPartialProd τ k))
      (H.timeEvolution t - H.truncatedEvolution τ t) := by
    have hsub := hexp_hasSum.sub htrunc_hasSum
    refine hsub.congr_fun fun k ↦ ?_
    rw [smul_sub]
  have hreal_exp : HasSum (fun k : ℕ ↦ (t * H.totalWeight) ^ k / (k.factorial : ℝ))
      (Real.exp (t * H.totalWeight)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (t * H.totalWeight)
  have hreal_trunc : HasSum (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) * H.weightProd τ k)
      (H.normConst τ t) := by
    rw [H.normConst_eq_sum_range τ t le_rfl]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    have hgt : τ.activeOrder < k := by omega
    simp [H.weightProd_eq_zero_of_gt_activeOrder τ hgt]
  have hreal_diff : HasSum
      (fun k : ℕ ↦ (t ^ k / (k.factorial : ℝ)) * (H.totalWeight ^ k - H.weightProd τ k))
      (Real.exp (t * H.totalWeight) - H.normConst τ t) := by
    have hsub := hreal_exp.sub hreal_trunc
    refine hsub.congr_fun fun k ↦ ?_
    rw [mul_pow, mul_div_right_comm, mul_sub]
  have hterm_le : ∀ k : ℕ,
      ‖(((-Complex.I * (t : ℂ)) ^ k) / (k.factorial : ℂ)) •
          (H.hamiltonian ^ k - H.orderedPartialProd τ k)‖ ≤
        (t ^ k / (k.factorial : ℝ)) * (H.totalWeight ^ k - H.weightProd τ k) := by
    intro k
    rw [norm_smul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_pow_hamiltonian_sub_orderedPartialProd_le H τ k)
      (div_nonneg (pow_nonneg ht k) (Nat.cast_nonneg _))
  have hnorm_summable : Summable (fun k : ℕ ↦
      ‖(((-Complex.I * (t : ℂ)) ^ k) / (k.factorial : ℂ)) •
        (H.hamiltonian ^ k - H.orderedPartialProd τ k)‖) :=
    hreal_diff.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  calc
    ‖H.timeEvolution t - H.truncatedEvolution τ t‖
        = ‖∑' k : ℕ, (((-Complex.I * (t : ℂ)) ^ k) / (k.factorial : ℂ)) •
            (H.hamiltonian ^ k - H.orderedPartialProd τ k)‖ := by rw [hdiff_hasSum.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖(((-Complex.I * (t : ℂ)) ^ k) / (k.factorial : ℂ)) •
            (H.hamiltonian ^ k - H.orderedPartialProd τ k)‖ :=
          norm_tsum_le_tsum_norm hnorm_summable
    _ ≤ ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) * (H.totalWeight ^ k - H.weightProd τ k) :=
          hnorm_summable.tsum_le_tsum hterm_le hreal_diff.summable
    _ = Real.exp (t * H.totalWeight) - H.normConst τ t := hreal_diff.tsum_eq

/-- At `t_∞ = log(2) / Λ`, the unamplified truncation error satisfies
`‖U(t_∞) - U_{L_vec}(t_∞)‖ ≤ ε_{L_vec}` (`main.tex:1107`). -/
theorem norm_timeEvolution_sub_truncatedEvolution_timeStepInfty_le (H : LCUHamiltonian ℋ L)
    (hL : 0 < L) (τ : Truncation L) :
    ‖H.timeEvolution H.timeStepInfty - H.truncatedEvolution τ H.timeStepInfty‖ ≤
      H.errorBound τ := by
  have h := norm_timeEvolution_sub_truncatedEvolution_le H τ (le_of_lt (H.timeStepInfty_pos hL))
  rw [H.timeStepInfty_mul_totalWeight hL, Real.exp_log (by norm_num), ← H.errorBound_eq] at h
  exact h

end TruncationError

section LemmaDeltaL

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {L : ℕ}

/-- Exact algebraic expansion underlying Lemma 4 (`main.tex:1111–1114`):
for any unitary `U`, any operator `V`, and `s ≠ 0`, writing `ε = 2 - s` and `E = U† (V - U)`,
`U† (Ã(V, s) - U) = -(ε² (3 - ε) / s³) · 1 + ((3 s² - 8) / s³) E - (4 / s³) E†
  - (4 / s³) (E² + E E† + E† E + E E† E)`. -/
theorem amplifiedOp_sub_unitary_eq {U : ℋ →L[ℂ] ℋ} (hU : U ∈ unitary (ℋ →L[ℂ] ℋ))
    (V : ℋ →L[ℂ] ℋ) {s : ℝ} (hs : s ≠ 0) :
    let ε := 2 - s
    let E := ContinuousLinearMap.adjoint U ∘L (V - U)
    ContinuousLinearMap.adjoint U ∘L (LCUHamiltonian.amplifiedOp V s - U) =
      -((ε ^ 2 * (3 - ε) / s ^ 3 : ℝ) : ℂ) • (1 : ℋ →L[ℂ] ℋ) +
        (((3 * s ^ 2 - 8) / s ^ 3 : ℝ) : ℂ) • E -
        ((4 / s ^ 3 : ℝ) : ℂ) • ContinuousLinearMap.adjoint E -
        ((4 / s ^ 3 : ℝ) : ℂ) •
          (E ∘L E + E ∘L ContinuousLinearMap.adjoint E +
            ContinuousLinearMap.adjoint E ∘L E +
            E ∘L ContinuousLinearMap.adjoint E ∘L E) := by
  intro ε E
  have hUU : ContinuousLinearMap.adjoint U ∘L U = 1 := (Unitary.mem_iff.mp hU).1
  have hUU' : U ∘L ContinuousLinearMap.adjoint U = 1 := (Unitary.mem_iff.mp hU).2
  have hUV : ContinuousLinearMap.adjoint U ∘L V = 1 + E := by
    simp only [E, ContinuousLinearMap.comp_sub, hUU, add_sub_cancel]
  have honeL : ∀ X : ℋ →L[ℂ] ℋ, 1 ∘L X = X := fun X ↦ one_mul X
  have honeR : ∀ X : ℋ →L[ℂ] ℋ, X ∘L 1 = X := fun X ↦ mul_one X
  have hV'U : ContinuousLinearMap.adjoint V ∘L U = 1 + ContinuousLinearMap.adjoint E := by
    have h := congrArg ContinuousLinearMap.adjoint hUV
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_one] using h
  have hV'V : ContinuousLinearMap.adjoint V ∘L V =
      (1 + ContinuousLinearMap.adjoint E) ∘L (1 + E) := by
    calc
      ContinuousLinearMap.adjoint V ∘L V
          = ContinuousLinearMap.adjoint V ∘L (U ∘L ContinuousLinearMap.adjoint U) ∘L V := by
            rw [hUU', honeL]
      _ = (ContinuousLinearMap.adjoint V ∘L U) ∘L (ContinuousLinearMap.adjoint U ∘L V) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (1 + ContinuousLinearMap.adjoint E) ∘L (1 + E) := by rw [hV'U, hUV]
  have htriple : ContinuousLinearMap.adjoint U ∘L (V ∘L ContinuousLinearMap.adjoint V ∘L V) =
      1 + (2 : ℂ) • E + ContinuousLinearMap.adjoint E +
        (E ∘L E + E ∘L ContinuousLinearMap.adjoint E +
          ContinuousLinearMap.adjoint E ∘L E +
          E ∘L ContinuousLinearMap.adjoint E ∘L E) := by
    have h1 : ContinuousLinearMap.adjoint U ∘L (V ∘L ContinuousLinearMap.adjoint V ∘L V) =
        (ContinuousLinearMap.adjoint U ∘L V) ∘L (ContinuousLinearMap.adjoint V ∘L V) := by
      simp only [ContinuousLinearMap.comp_assoc]
    rw [h1, hUV, hV'V]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, honeL, honeR, two_smul]
    abel
  have hc0 : ((3 / s : ℝ) : ℂ) - ((4 / s ^ 3 : ℝ) : ℂ) - 1 =
      -((ε ^ 2 * (3 - ε) / s ^ 3 : ℝ) : ℂ) := by
    have hs3 : (s : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hs)
    simp only [ε]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hs, hs3]
    ring
  have hc1 : ((3 / s : ℝ) : ℂ) - (2 : ℂ) * ((4 / s ^ 3 : ℝ) : ℂ) =
      (((3 * s ^ 2 - 8) / s ^ 3 : ℝ) : ℂ) := by
    have hs3 : (s : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hs)
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hs, hs3]
    ring
  rw [LCUHamiltonian.amplifiedOp_eq]
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul, hUV, hUU, htriple]
  set Q := E ∘L E + E ∘L ContinuousLinearMap.adjoint E +
    ContinuousLinearMap.adjoint E ∘L E +
    E ∘L ContinuousLinearMap.adjoint E ∘L E
  have hlhs :
      ((3 / s : ℝ) : ℂ) • ((1 : ℋ →L[ℂ] ℋ) + E) -
        ((4 / s ^ 3 : ℝ) : ℂ) • (1 + (2 : ℂ) • E + ContinuousLinearMap.adjoint E + Q) - 1 =
      (((3 / s : ℝ) : ℂ) - ((4 / s ^ 3 : ℝ) : ℂ) - 1) • (1 : ℋ →L[ℂ] ℋ) +
        (((3 / s : ℝ) : ℂ) - (2 : ℂ) * ((4 / s ^ 3 : ℝ) : ℂ)) • E -
        ((4 / s ^ 3 : ℝ) : ℂ) • ContinuousLinearMap.adjoint E -
        ((4 / s ^ 3 : ℝ) : ℂ) • Q := by
    module
  rw [hlhs, hc0, hc1, neg_smul]

/-- **Lemma 4 (small-error regime, `lemma:delta_L`, `main.tex:238–240, 1085–1122`)**:
Whenever `ε_{L_vec} ≤ 1 / 3` (equivalently `s_{L_vec}(t_∞) ≥ 5 / 3`),
`δ_{L_vec}(t_∞) ≤ ε_{L_vec} + 4 ε_{L_vec}²`. -/
theorem lemma_delta_L_of_le_one_third (H : LCUHamiltonian ℋ L) (hL : 0 < L) (τ : Truncation L)
    (hε : H.errorBound τ ≤ 1 / 3) :
    H.stepError τ ≤ H.errorBound τ + 4 * H.errorBound τ ^ 2 := by
  set U := H.timeEvolution H.timeStepInfty
  set V := H.truncatedEvolution τ H.timeStepInfty
  set s := H.normConst τ H.timeStepInfty
  set ε := H.errorBound τ
  have hU_unit : U ∈ unitary (ℋ →L[ℂ] ℋ) := H.timeEvolution_mem_unitary _
  have hε_eq : ε = 2 - s := H.errorBound_eq τ
  have hε_nonneg : 0 ≤ ε := H.errorBound_nonneg hL τ
  have hs_ge : (5 / 3 : ℝ) ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hE_le : ‖ContinuousLinearMap.adjoint U ∘L (V - U)‖ ≤ ε := by
    have hnorm : ‖ContinuousLinearMap.adjoint U ∘L (V - U)‖ ≤ ‖V - U‖ := by
      refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
      have hU' : ‖ContinuousLinearMap.adjoint U‖ ≤ 1 := by
        rw [LinearIsometryEquiv.norm_map]
        exact H.norm_timeEvolution_le_one _
      exact mul_le_of_le_one_left (norm_nonneg _) hU'
    have htrunc := norm_timeEvolution_sub_truncatedEvolution_timeStepInfty_le H hL τ
    rw [norm_sub_rev] at htrunc
    exact le_trans hnorm htrunc
  set E := ContinuousLinearMap.adjoint U ∘L (V - U)
  have hstep_eq : H.stepError τ = ‖ContinuousLinearMap.adjoint U ∘L
      (LCUHamiltonian.amplifiedOp V s - U)‖ := by
    rw [H.stepError_eq, norm_sub_rev]
    apply le_antisymm
    · have hUU' : U ∘L ContinuousLinearMap.adjoint U = 1 := (Unitary.mem_iff.mp hU_unit).2
      have honeL : ∀ X : ℋ →L[ℂ] ℋ, 1 ∘L X = X := fun X ↦ one_mul X
      calc
        ‖LCUHamiltonian.amplifiedOp V s - U‖
            = ‖U ∘L (ContinuousLinearMap.adjoint U ∘L (LCUHamiltonian.amplifiedOp V s - U))‖ := by
              rw [← ContinuousLinearMap.comp_assoc, hUU', honeL]
        _ ≤ ‖U‖ * ‖ContinuousLinearMap.adjoint U ∘L (LCUHamiltonian.amplifiedOp V s - U)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖ContinuousLinearMap.adjoint U ∘L (LCUHamiltonian.amplifiedOp V s - U)‖ :=
              mul_le_of_le_one_left (norm_nonneg _) (H.norm_timeEvolution_le_one _)
    · calc
        ‖ContinuousLinearMap.adjoint U ∘L (LCUHamiltonian.amplifiedOp V s - U)‖
            ≤ ‖ContinuousLinearMap.adjoint U‖ * ‖LCUHamiltonian.amplifiedOp V s - U‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖LCUHamiltonian.amplifiedOp V s - U‖ := by
              rw [LinearIsometryEquiv.norm_map]
              exact mul_le_of_le_one_left (norm_nonneg _) (H.norm_timeEvolution_le_one _)
  rw [hstep_eq, amplifiedOp_sub_unitary_eq hU_unit V (ne_of_gt hs_pos)]
  rw [show 2 - s = ε from hε_eq.symm]
  have hE'_norm : ‖ContinuousLinearMap.adjoint E‖ = ‖E‖ := LinearIsometryEquiv.norm_map _ E
  have hQ_le : ‖E ∘L E + E ∘L ContinuousLinearMap.adjoint E +
      ContinuousLinearMap.adjoint E ∘L E + E ∘L ContinuousLinearMap.adjoint E ∘L E‖ ≤
      3 * ε ^ 2 + ε ^ 3 := by
    have h1 : ‖E ∘L E‖ ≤ ε ^ 2 := by
      refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
      nlinarith [norm_nonneg E]
    have h2 : ‖E ∘L ContinuousLinearMap.adjoint E‖ ≤ ε ^ 2 := by
      refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
      rw [hE'_norm]; nlinarith [norm_nonneg E]
    have h3 : ‖ContinuousLinearMap.adjoint E ∘L E‖ ≤ ε ^ 2 := by
      refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
      rw [hE'_norm]; nlinarith [norm_nonneg E]
    have h4 : ‖E ∘L ContinuousLinearMap.adjoint E ∘L E‖ ≤ ε ^ 3 := by
      refine le_trans (ContinuousLinearMap.opNorm_comp_le _ _) ?_
      refine le_trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
        (norm_nonneg E)) ?_
      rw [hE'_norm]
      have hsq : ‖E‖ * ‖E‖ ≤ ε ^ 2 := by nlinarith [norm_nonneg E]
      nlinarith [norm_nonneg E, sq_nonneg ε]
    have htri := norm_add_le
      (E ∘L E + E ∘L ContinuousLinearMap.adjoint E + ContinuousLinearMap.adjoint E ∘L E)
      (E ∘L ContinuousLinearMap.adjoint E ∘L E)
    have htri2 := norm_add_le
      (E ∘L E + E ∘L ContinuousLinearMap.adjoint E) (ContinuousLinearMap.adjoint E ∘L E)
    have htri3 := norm_add_le (E ∘L E) (E ∘L ContinuousLinearMap.adjoint E)
    linarith
  have hc0_nonneg : 0 ≤ ε ^ 2 * (3 - ε) / s ^ 3 := by
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg ε) (by linarith)
    · positivity
  have hc1_nonneg : 0 ≤ (3 * s ^ 2 - 8) / s ^ 3 := by
    apply div_nonneg
    · nlinarith
    · positivity
  have hc2_nonneg : 0 ≤ 4 / s ^ 3 := by positivity
  have hnorm_sum :
      ‖-((ε ^ 2 * (3 - ε) / s ^ 3 : ℝ) : ℂ) • (1 : ℋ →L[ℂ] ℋ) +
          (((3 * s ^ 2 - 8) / s ^ 3 : ℝ) : ℂ) • E -
          ((4 / s ^ 3 : ℝ) : ℂ) • ContinuousLinearMap.adjoint E -
          ((4 / s ^ 3 : ℝ) : ℂ) •
            (E ∘L E + E ∘L ContinuousLinearMap.adjoint E +
              ContinuousLinearMap.adjoint E ∘L E +
              E ∘L ContinuousLinearMap.adjoint E ∘L E)‖ ≤
      ε ^ 2 * (3 - ε) / s ^ 3 +
        ((3 * s ^ 2 - 8) / s ^ 3) * ε +
        (4 / s ^ 3) * ε +
        (4 / s ^ 3) * (3 * ε ^ 2 + ε ^ 3) := by
    have h1 : ‖-((ε ^ 2 * (3 - ε) / s ^ 3 : ℝ) : ℂ) • (1 : ℋ →L[ℂ] ℋ)‖ ≤
        ε ^ 2 * (3 - ε) / s ^ 3 := by
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc0_nonneg]
      exact mul_le_of_le_one_right hc0_nonneg ContinuousLinearMap.norm_id_le
    have h2 : ‖(((3 * s ^ 2 - 8) / s ^ 3 : ℝ) : ℂ) • E‖ ≤ ((3 * s ^ 2 - 8) / s ^ 3) * ε := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc1_nonneg]
      exact mul_le_mul_of_nonneg_left hE_le hc1_nonneg
    have h3 : ‖((4 / s ^ 3 : ℝ) : ℂ) • ContinuousLinearMap.adjoint E‖ ≤ (4 / s ^ 3) * ε := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc2_nonneg, hE'_norm]
      exact mul_le_mul_of_nonneg_left hE_le hc2_nonneg
    have h4 : ‖((4 / s ^ 3 : ℝ) : ℂ) •
        (E ∘L E + E ∘L ContinuousLinearMap.adjoint E +
          ContinuousLinearMap.adjoint E ∘L E +
          E ∘L ContinuousLinearMap.adjoint E ∘L E)‖ ≤ (4 / s ^ 3) * (3 * ε ^ 2 + ε ^ 3) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc2_nonneg]
      exact mul_le_mul_of_nonneg_left hQ_le hc2_nonneg
    have ht1 := norm_sub_le
      (-((ε ^ 2 * (3 - ε) / s ^ 3 : ℝ) : ℂ) • (1 : ℋ →L[ℂ] ℋ) +
        (((3 * s ^ 2 - 8) / s ^ 3 : ℝ) : ℂ) • E -
        ((4 / s ^ 3 : ℝ) : ℂ) • ContinuousLinearMap.adjoint E)
      (((4 / s ^ 3 : ℝ) : ℂ) •
        (E ∘L E + E ∘L ContinuousLinearMap.adjoint E +
          ContinuousLinearMap.adjoint E ∘L E +
          E ∘L ContinuousLinearMap.adjoint E ∘L E))
    have ht2 := norm_sub_le
      (-((ε ^ 2 * (3 - ε) / s ^ 3 : ℝ) : ℂ) • (1 : ℋ →L[ℂ] ℋ) +
        (((3 * s ^ 2 - 8) / s ^ 3 : ℝ) : ℂ) • E)
      (((4 / s ^ 3 : ℝ) : ℂ) • ContinuousLinearMap.adjoint E)
    have ht3 := norm_add_le
      (-((ε ^ 2 * (3 - ε) / s ^ 3 : ℝ) : ℂ) • (1 : ℋ →L[ℂ] ℋ))
      ((((3 * s ^ 2 - 8) / s ^ 3 : ℝ) : ℂ) • E)
    linarith
  have hcoeff_sum : (3 * s ^ 2 - 8) / s ^ 3 + 4 / s ^ 3 ≤ 1 := by
    rw [← add_div, div_le_one (pow_pos hs_pos 3)]
    have : s ^ 3 - (3 * s ^ 2 - 8 + 4) = (2 - s) ^ 2 * (s + 1) := by ring
    nlinarith [sq_nonneg (2 - s)]
  have hlin : ((3 * s ^ 2 - 8) / s ^ 3) * ε + (4 / s ^ 3) * ε ≤ ε := by
    calc
      ((3 * s ^ 2 - 8) / s ^ 3) * ε + (4 / s ^ 3) * ε
          = ((3 * s ^ 2 - 8) / s ^ 3 + 4 / s ^ 3) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hcoeff_sum hε_nonneg
      _ = ε := one_mul ε
  have hquad : ε ^ 2 * (3 - ε) / s ^ 3 + (4 / s ^ 3) * (3 * ε ^ 2 + ε ^ 3) ≤ 4 * ε ^ 2 := by
    have hs3 : (125 / 27 : ℝ) ≤ s ^ 3 := by nlinarith
    have hnum : ε ^ 2 * (3 - ε) + 4 * (3 * ε ^ 2 + ε ^ 3) = (15 + 3 * ε) * ε ^ 2 := by ring
    have hcomb : ε ^ 2 * (3 - ε) / s ^ 3 + (4 / s ^ 3) * (3 * ε ^ 2 + ε ^ 3) =
        ((15 + 3 * ε) / s ^ 3) * ε ^ 2 := by
      field_simp [ne_of_gt hs_pos]
      ring
    rw [hcomb]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
    rw [div_le_iff₀ (pow_pos hs_pos 3)]
    nlinarith
  linarith

/-- **Lemma 4 (universal quadratic-remainder bound, `lemma:delta_L`,
`main.tex:238–240, 1085–1122`)**:
For every LCU Hamiltonian `H` with `L > 0` and every truncation `τ`,
`δ_{L_vec}(t_∞) ≤ ε_{L_vec} + 15 ε_{L_vec}²` (matching Section 2.4 `main.tex:240` and the proof
conclusion `δ_n ≤ ε_n + O(ε_n²)` at `main.tex:1119`). -/
theorem lemma_delta_L (H : LCUHamiltonian ℋ L) (hL : 0 < L) (τ : Truncation L) :
    H.stepError τ ≤ H.errorBound τ + 15 * H.errorBound τ ^ 2 := by
  by_cases hε : H.errorBound τ ≤ 1 / 3
  · have h := lemma_delta_L_of_le_one_third H hL τ hε
    nlinarith [sq_nonneg (H.errorBound τ)]
  · push Not at hε
    have hs_pos : 0 < H.normConst τ H.timeStepInfty :=
      lt_of_lt_of_le zero_lt_one (H.one_le_normConst_timeStepInfty hL τ)
    have hamp_le : ‖LCUHamiltonian.amplifiedOp (H.truncatedEvolution τ H.timeStepInfty)
        (H.normConst τ H.timeStepInfty)‖ ≤ 1 :=
      norm_amplifiedOp_le_one _ hs_pos
        (H.norm_truncatedEvolution_le_normConst τ (le_of_lt (H.timeStepInfty_pos hL)))
    have hstep_le : H.stepError τ ≤ 2 := by
      rw [H.stepError_eq]
      exact le_trans (norm_sub_le _ _) (by linarith [H.norm_timeEvolution_le_one H.timeStepInfty])
    nlinarith

/-- **Formalization note counterexample for Lemma 4 (`lemma:delta_L`, `main.tex:1085–1090`)**:
Without the `+ O(ε_{L_vec}²)` remainder stated in Section 2.4 (`main.tex:240`) and derived in the
proof (`main.tex:1119`), the literal inequality `δ_{L_vec}(t_∞) ≤ ε_{L_vec}` displayed at
`main.tex:1088` fails even on a non-scalar 2-term Hamiltonian `H = I + Z` acting on `ℂ²`
(`L = 2`, distinct unitaries `I ≠ Z`) with the non-empty first-order full truncation
`τ = Truncation.full 2 1` (`τ.entry 0 = 2 > 0`, `τ.cost = 2 > 0`, small error
`ε_1 = 1 - log 2 < 1 / 3`), where `ε_1 ≈ 0.3069 < 0.3362 ≈ δ_1(t_∞)`. -/
theorem lemma_delta_L_literal_counterexample :
    ∃ (H : LCUHamiltonian (EuclideanSpace ℂ (Fin 2)) 2) (τ : Truncation 2),
      H.term 0 ≠ H.term 1 ∧ 0 < τ.entry 0 ∧ 0 < τ.cost ∧ H.errorBound τ < 1 / 3 ∧
      H.errorBound τ < H.stepError τ := by
  let Z : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 ![v.ofLp 0, -v.ofLp 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm, neg_add_rev]
        map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  have hZ_sa : ContinuousLinearMap.adjoint Z = Z := by
    symm
    refine (ContinuousLinearMap.eq_adjoint_iff Z Z).mpr fun x y ↦ ?_
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Z, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_neg_left, inner_neg_right]
  have hZ_u : Z ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [Unitary.mem_iff]
    change ContinuousLinearMap.adjoint Z ∘L Z = 1 ∧ Z ∘L ContinuousLinearMap.adjoint Z = 1
    rw [hZ_sa]
    have hsq : Z ∘L Z = 1 := by ext v i; fin_cases i <;> simp [Z]
    exact ⟨hsq, hsq⟩
  let H : LCUHamiltonian (EuclideanSpace ℂ (Fin 2)) 2 :=
    { coeff := ![1, 1]
      coeff_pos := fun i ↦ by fin_cases i <;> norm_num
      term := ![1, Z]
      term_mem_unitary := fun i ↦ by
        fin_cases i
        · exact Submonoid.one_mem _
        · exact hZ_u
      hamiltonian_selfAdjoint := by
        change ContinuousLinearMap.adjoint
          (∑ ℓ : Fin 2, ((![(1 : ℝ), 1] ℓ : ℝ) : ℂ) • ![1, Z] ℓ) =
          ∑ ℓ : Fin 2, ((![(1 : ℝ), 1] ℓ : ℝ) : ℂ) • ![1, Z] ℓ
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_add, map_smulₛₗ, Complex.conj_ofReal, ContinuousLinearMap.adjoint_one, hZ_sa] }
  let τ : Truncation 2 := Truncation.full 2 1
  have hterm_ne : H.term 0 ≠ H.term 1 := by
    intro heq
    have hv := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (f (Cslib.Quantum.ket (1 : Fin 2))).ofLp 1) heq
    simp [H, Z, Cslib.Quantum.ket_apply] at hv
    norm_num at hv
  have hτ0 : 0 < τ.entry 0 := by
    change 0 < (Truncation.full 2 1).entry 0
    simp [Truncation.full_entry]
  have hτcost : 0 < τ.cost := by
    change 0 < (Truncation.full 2 1).cost
    simp [Truncation.cost_full]
  have hΛ : H.totalWeight = 2 := by
    rw [LCUHamiltonian.totalWeight_eq]
    simp [H, Fin.sum_univ_two]
    norm_num
  have ht : H.timeStepInfty = Real.log 2 / 2 := by
    rw [LCUHamiltonian.timeStepInfty_eq, hΛ]
  have hs : H.normConst τ H.timeStepInfty = 1 + Real.log 2 := by
    rw [H.normConst_full 1 H.timeStepInfty, Finset.sum_range_succ,
      Finset.sum_range_one, ht, hΛ]
    norm_num
  have hε : H.errorBound τ = 1 - Real.log 2 := by
    rw [H.errorBound_eq, hs]
    ring
  have hε_lt : H.errorBound τ < 1 / 3 := by
    rw [hε]
    linarith [Real.log_two_gt_d9]
  refine ⟨H, τ, hterm_ne, hτ0, hτcost, hε_lt, ?_⟩
  let e0 : EuclideanSpace ℂ (Fin 2) := Cslib.Quantum.ket (0 : Fin 2)
  have he0_norm : ‖e0‖ = 1 := Cslib.Quantum.norm_ket 0
  have hH_e0 : H.hamiltonian e0 = (2 : ℂ) • e0 := by
    ext i
    fin_cases i <;>
      simp [LCUHamiltonian.hamiltonian_eq, H, Z, e0, Cslib.Quantum.ket_apply, Fin.sum_univ_two]
    ring
  have hUexact_e0 : H.timeEvolution H.timeStepInfty e0 =
      Complex.exp (-(Complex.I * (Real.log 2 : ℂ))) • e0 := by
    set A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (-(Complex.I * (H.timeStepInfty : ℂ))) • H.hamiltonian
    set μ : ℂ := -(Complex.I * (Real.log 2 : ℂ))
    have hA_e0 : A e0 = μ • e0 := by
      simp only [A, μ, smul_apply, hH_e0, smul_smul, ht]
      congr 1
      push_cast
      ring
    have hApow : ∀ k : ℕ, (A ^ k) e0 = (μ ^ k) • e0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change A ((A ^ k) e0) = _
        rw [ih, map_smul, hA_e0, smul_smul, pow_succ]
    have hsum1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • (A ^ k)) e0)
        ((NormedSpace.exp A) e0) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map
        (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2)) e0)
        (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2)) e0).continuous
    have hsum2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • (A ^ k)) e0)
        (Complex.exp μ • e0) := by
      have hsc := (NormedSpace.expSeries_div_hasSum_exp μ).smul_const e0
      rw [← Complex.exp_eq_exp_ℂ] at hsc
      refine hsc.congr_fun fun k ↦ ?_
      simp only [smul_apply, hApow, smul_smul]
      congr 1
      rw [div_eq_inv_mul]
    rw [H.timeEvolution_eq_exp]
    exact hsum1.unique hsum2
  have hU1_eq : H.truncatedEvolution τ H.timeStepInfty =
      1 + (-(Complex.I * (H.timeStepInfty : ℂ))) • H.hamiltonian := by
    rw [H.truncatedEvolution_full (by norm_num) 1 H.timeStepInfty, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [Nat.factorial, pow_one]
  have hU1_e0 : H.truncatedEvolution τ H.timeStepInfty e0 =
      ((1 : ℂ) - Complex.I * (Real.log 2 : ℂ)) • e0 := by
    rw [hU1_eq, add_apply, smul_apply, hH_e0, smul_smul, ht]
    change e0 + (-(Complex.I * ↑(Real.log 2 / 2)) * 2) • e0 = _
    rw [show e0 + (-(Complex.I * ↑(Real.log 2 / 2)) * 2) • e0 =
        (1 + -(Complex.I * ↑(Real.log 2 / 2)) * 2) • e0 by rw [add_smul, one_smul]]
    congr 1
    push_cast
    ring
  have hH_adj : ContinuousLinearMap.adjoint H.hamiltonian = H.hamiltonian :=
    H.isSelfAdjoint_hamiltonian
  have hU1_adj_e0 : ContinuousLinearMap.adjoint (H.truncatedEvolution τ H.timeStepInfty) e0 =
      ((1 : ℂ) + Complex.I * (Real.log 2 : ℂ)) • e0 := by
    rw [hU1_eq, map_add, ContinuousLinearMap.adjoint_one, map_smulₛₗ, hH_adj, add_apply,
      smul_apply, hH_e0, smul_smul, ht]
    change e0 + ((starRingEnd ℂ) (-(Complex.I * ↑(Real.log 2 / 2))) * 2) • e0 = _
    rw [show e0 + ((starRingEnd ℂ) (-(Complex.I * ↑(Real.log 2 / 2))) * 2) • e0 =
        (1 + (starRingEnd ℂ) (-(Complex.I * ↑(Real.log 2 / 2))) * 2) • e0 by
      rw [add_smul, one_smul]]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  set t : ℝ := Real.log 2
  set s : ℝ := 1 + t
  set c : ℝ := 3 / s - 4 * (1 + t ^ 2) / s ^ 3
  have hamp_e0 : LCUHamiltonian.amplifiedOp (H.truncatedEvolution τ H.timeStepInfty)
      (H.normConst τ H.timeStepInfty) e0 =
      ((c : ℂ) * ((1 : ℂ) - Complex.I * (t : ℂ))) • e0 := by
    rw [LCUHamiltonian.amplifiedOp_eq, hs]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, hU1_e0, map_smul,
      hU1_adj_e0, smul_smul]
    rw [← sub_smul]
    congr 1
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    simp only [c, s, t]
    push_cast
    ring_nf
    simp only [Complex.I_sq, hI3]
    ring
  have hstep_ge : ‖Complex.exp (-(Complex.I * (t : ℂ))) -
      (c : ℂ) * ((1 : ℂ) - Complex.I * (t : ℂ))‖ ≤ H.stepError τ := by
    have hle := ContinuousLinearMap.le_opNorm
      (H.timeEvolution H.timeStepInfty -
        LCUHamiltonian.amplifiedOp (H.truncatedEvolution τ H.timeStepInfty)
          (H.normConst τ H.timeStepInfty)) e0
    rw [he0_norm, mul_one, ← H.stepError_eq] at hle
    rw [sub_apply, hUexact_e0, hamp_e0, ← sub_smul, norm_smul, he0_norm, mul_one] at hle
    exact hle
  have hnorm_sq : ‖Complex.exp (-(Complex.I * (t : ℂ))) -
      (c : ℂ) * ((1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 =
      (Real.cos t - c) ^ 2 + (Real.sin t - c * t) ^ 2 := by
    have hexp_eq : Complex.exp (-(Complex.I * (t : ℂ))) =
        (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := by
      have harg : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    rw [hexp_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.one_re, Complex.one_im, Complex.sub_im, Complex.mul_im,
      zero_mul, mul_zero, one_mul, mul_one, sub_zero, zero_sub, add_zero, zero_add]
    ring
  have ht_lo : (0.6931 : ℝ) < t := by
    dsimp only [t]; linarith [Real.log_two_gt_d9]
  have ht_hi : t < (0.6932 : ℝ) := by
    dsimp only [t]; linarith [Real.log_two_lt_d9]
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hc_lt : c < (0.552 : ℝ) := by
    have hpoly : 3 * s ^ 2 - 4 * (1 + t ^ 2) < (0.552 : ℝ) * s ^ 3 := by
      have hs_eq : s = 1 + t := rfl
      rw [hs_eq]
      nlinarith [sq_nonneg (t - 0.6931)]
    have hc_eq : c = (3 * s ^ 2 - 4 * (1 + t ^ 2)) / s ^ 3 := by
      dsimp only [c]
      field_simp [ne_of_gt hs_pos]
    rw [hc_eq, div_lt_iff₀ (pow_pos hs_pos 3)]
    exact hpoly
  have hcos_lb : (0.207 : ℝ) < Real.cos t - c := by
    have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
    nlinarith
  have hsin_lb : (0.254 : ℝ) < Real.sin t - c * t := by
    have hsin := Real.sin_gt_sub_cube (show 0 < t by linarith)
    nlinarith
  have hsq_gt : (1 - t) ^ 2 <
      ‖Complex.exp (-(Complex.I * (t : ℂ))) -
        (c : ℂ) * ((1 : ℂ) - Complex.I * (t : ℂ))‖ ^ 2 := by
    rw [hnorm_sq]
    nlinarith
  rw [hε]
  have hε_nn : 0 ≤ 1 - t := by linarith
  have hnorm_nn : 0 ≤ ‖Complex.exp (-(Complex.I * (t : ℂ))) -
      (c : ℂ) * ((1 : ℂ) - Complex.I * (t : ℂ))‖ := norm_nonneg _
  have hlt_norm : 1 - t < ‖Complex.exp (-(Complex.I * (t : ℂ))) -
      (c : ℂ) * ((1 : ℂ) - Complex.I * (t : ℂ))‖ := by nlinarith
  exact lt_of_lt_of_le hlt_norm hstep_ge

end LemmaDeltaL

section LemmaRepetitions

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {L : ℕ}

omit [CompleteSpace ℋ] in
private theorem norm_pow_le_one_of_norm_le_one {U : ℋ →L[ℂ] ℋ} (hU : ‖U‖ ≤ 1) (r : ℕ) :
    ‖U ^ r‖ ≤ 1 := by
  induction r with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ k ihk =>
    rw [pow_succ]
    exact le_trans (norm_mul_le _ _) (by nlinarith [norm_nonneg (U ^ k), norm_nonneg U])

omit [CompleteSpace ℋ] in
/-- Exact telescoping error bound for powers of contractions:
if `‖U‖ ≤ 1` and `‖A‖ ≤ 1`, then `‖U^r - A^r‖ ≤ r * ‖U - A‖` for every `r : ℕ`. -/
theorem norm_pow_sub_pow_le_mul_of_norm_le_one {U A : ℋ →L[ℂ] ℋ} (hU : ‖U‖ ≤ 1) (hA : ‖A‖ ≤ 1)
    (r : ℕ) : ‖U ^ r - A ^ r‖ ≤ (r : ℝ) * ‖U - A‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hdecomp : U ^ (r + 1) - A ^ (r + 1) = (U - A) * U ^ r + A * (U ^ r - A ^ r) := by
      rw [pow_succ', pow_succ']
      noncomm_ring
    rw [hdecomp]
    have h1 : ‖(U - A) * U ^ r‖ ≤ ‖U - A‖ :=
      le_trans (norm_mul_le _ _)
        (mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one_of_norm_le_one hU r))
    have h2 : ‖A * (U ^ r - A ^ r)‖ ≤ (r : ℝ) * ‖U - A‖ := by
      refine le_trans (norm_mul_le _ _) ?_
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hA) ih
    push_cast
    linarith [norm_add_le ((U - A) * U ^ r) (A * (U ^ r - A ^ r))]

/-- **Lemma 5 (exact contraction form, `lemma:error_repetitions`, `main.tex:1124–1135`)**:
For every LCU Hamiltonian `H` with `L > 0`, every truncation `τ`, and every `r : ℕ`,
`‖U(t_∞)^r - Ã_{L_vec}(t_∞)^r‖ ≤ r * δ_{L_vec}(t_∞)` holds exactly (with zero higher-order
remainder, because `‖Ã_{L_vec}(t_∞)‖ ≤ 1` by `norm_amplifiedOp_le_one`). -/
theorem lemma_error_repetitions (H : LCUHamiltonian ℋ L) (hL : 0 < L) (τ : Truncation L) (r : ℕ) :
    ‖H.timeEvolution H.timeStepInfty ^ r -
      (LCUHamiltonian.amplifiedOp (H.truncatedEvolution τ H.timeStepInfty)
        (H.normConst τ H.timeStepInfty)) ^ r‖ ≤ (r : ℝ) * H.stepError τ := by
  have hs_pos : 0 < H.normConst τ H.timeStepInfty :=
    lt_of_lt_of_le zero_lt_one (H.one_le_normConst_timeStepInfty hL τ)
  have hamp_le : ‖LCUHamiltonian.amplifiedOp (H.truncatedEvolution τ H.timeStepInfty)
      (H.normConst τ H.timeStepInfty)‖ ≤ 1 :=
    norm_amplifiedOp_le_one _ hs_pos
      (H.norm_truncatedEvolution_le_normConst τ (le_of_lt (H.timeStepInfty_pos hL)))
  rw [H.stepError_eq]
  exact norm_pow_sub_pow_le_mul_of_norm_le_one (H.norm_timeEvolution_le_one _) hamp_le r

/-- **Lemma 5 for total simulation time `τ_tot = r * t_∞` (`main.tex:240–244`)**:
`U(r * t_∞) = U(t_∞)^r`, so `‖U(r * t_∞) - Ã_{L_vec}(t_∞)^r‖ ≤ r * δ_{L_vec}(t_∞)`. -/
theorem lemma_error_repetitions_totalTime (H : LCUHamiltonian ℋ L) (hL : 0 < L)
    (τ : Truncation L) (r : ℕ) :
    ‖H.timeEvolution ((r : ℝ) * H.timeStepInfty) -
      (LCUHamiltonian.amplifiedOp (H.truncatedEvolution τ H.timeStepInfty)
        (H.normConst τ H.timeStepInfty)) ^ r‖ ≤ (r : ℝ) * H.stepError τ := by
  let _ : NormedAlgebra ℚ (ℋ →L[ℂ] ℋ) := NormedAlgebra.restrictScalars ℚ ℂ (ℋ →L[ℂ] ℋ)
  have hpow : H.timeEvolution ((r : ℝ) * H.timeStepInfty) =
      H.timeEvolution H.timeStepInfty ^ r := by
    rw [H.timeEvolution_eq_exp, H.timeEvolution_eq_exp, ← NormedSpace.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    push_cast
    ring
  rw [hpow]
  exact lemma_error_repetitions H hL τ r

omit [CompleteSpace ℋ] in
/-- **Lemma 5 (general non-contractive operator form, `main.tex:1128–1135`)**:
For any operator `U` with `‖U‖ ≤ 1`, any operator `A`, and any `r : ℕ`,
`‖U^r - A^r‖ ≤ (1 + ‖U - A‖)^r - 1` (which equals `r * ‖U - A‖ + O(‖U - A‖²)`). -/
theorem lemma_error_repetitions_general {U A : ℋ →L[ℂ] ℋ} (hU : ‖U‖ ≤ 1) (r : ℕ) :
    ‖U ^ r - A ^ r‖ ≤ (1 + ‖U - A‖) ^ r - 1 := by
  set δ := ‖U - A‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hA : ‖A‖ ≤ 1 + δ := by
    have h1 : ‖A‖ = ‖U - (U - A)‖ := by rw [sub_sub_cancel]
    rw [h1]
    linarith [norm_sub_le U (U - A)]
  induction r with
  | zero => simp
  | succ r ih =>
    have hdecomp : U ^ (r + 1) - A ^ (r + 1) = U ^ r * (U - A) + (U ^ r - A ^ r) * A := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    rw [hdecomp]
    have hUr : ‖U ^ r‖ ≤ 1 := norm_pow_le_one_of_norm_le_one hU r
    have h1 : ‖U ^ r * (U - A)‖ ≤ δ :=
      le_trans (norm_mul_le _ _) (mul_le_of_le_one_left hδ hUr)
    have h2 : ‖(U ^ r - A ^ r) * A‖ ≤ ((1 + δ) ^ r - 1) * (1 + δ) :=
      le_trans (norm_mul_le _ _)
        (mul_le_mul ih hA (norm_nonneg A) (by
          have : (1 : ℝ) ≤ (1 + δ) ^ r := one_le_pow₀ (by linarith)
          linarith))
    have hpow : (1 + δ) ^ (r + 1) - 1 = δ + ((1 + δ) ^ r - 1) * (1 + δ) := by
      rw [pow_succ]; ring
    linarith [norm_add_le (U ^ r * (U - A)) ((U ^ r - A ^ r) * A)]

end LemmaRepetitions

end Papers.arxiv_2007_11624

end
