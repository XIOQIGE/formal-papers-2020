module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katerina Papagiannouli, "A Lepski\u{i}-type
   stopping rule for the covariance estimation of multi-dimensional L\'evy processes",
   arXiv:2011.12697, https://arxiv.org/abs/2011.12697. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12697.Defs
public import Papers.arxiv_2011_12697.UniformCharFun
public import Papers.arxiv_2011_12697.LepskiStopping
public import Papers.arxiv_2011_12697.TruncatedCharFun

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Section 4: Stochastic Error Decomposition, Counterexamples, and Repaired Bounds

Formalization of Lemma `\label{stochasticerror}` (`L573-600`) and Eq.
`\label{stochasticdecomposition}` (`L585`) of Katerina Papagiannouli, *A Lepskiĭ-type stopping rule
for the covariance estimation of multi-dimensional Lévy processes* (`arXiv:2011.12697`), under
standard Lean axioms. The data-dependent truncated characteristic bound (`\label{stochastictcf}`)
and high-probability Corollary `\label{whbstocherror}` (`L606-614`) live in
`WhbStochasticError.lean`.

## Main declarations

* Exact logarithmic ratio identity (`stochasticdecomposition_eq`) and logarithmic linearization
  (`abs_log_norm_one_add_le_two_mul`, `stochasticError_abs_le_on_favorable`,
  `stochasticError_abs_le_stochasticBoundTrue_on_favorable`).
* Counterexamples to literal `L595` (`stochasticerror_step_counterexample`), `n = 1`
  (`stochasticerror_n_one_counterexample`), the union `ℰ ∪ ℰ̃` for `2 ≤ n` on the large
  loci (`stochasticerror_union_counterexample`), and the diagonal max-inverse claim `L629`
  (`truncatedCharFun_max_inv_counterexample`), together with the repaired expectation bound
  `lemma_stochasticerror_repaired` on `ℰ ∩ ℰ̃`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12697

/-! ### 1. Section 4.0 Stochastic Decomposition, Counterexamples, and Repaired Bounds -/

/-- Exact logarithmic decomposition identity (`\label{stochasticdecomposition}`, `L585-589`) on the
joint nonvanishing locus of `φ` and `empiricalCharFun2D`. -/
theorem stochasticdecomposition_eq {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (U : ℝ)
    (hφAnti : φ (antiDiagVec U) ≠ 0) (hφDiag : φ (diagVec U) ≠ 0)
    (hpAnti : empiricalCharFun2D Y (antiDiagVec U) ≠ 0)
    (hpDiag : empiricalCharFun2D Y (diagVec U) ≠ 0) :
    stochasticError Y φ U = ((n : ℝ) / (2 * U ^ 2)) *
      (Real.log ‖1 + (empiricalCharFun2D Y (antiDiagVec U) - φ (antiDiagVec U)) /
          φ (antiDiagVec U)‖ -
        Real.log ‖1 + (empiricalCharFun2D Y (diagVec U) - φ (diagVec U)) /
          φ (diagVec U)‖) := by
  have h1 : 1 + (empiricalCharFun2D Y (antiDiagVec U) - φ (antiDiagVec U)) /
      φ (antiDiagVec U) = empiricalCharFun2D Y (antiDiagVec U) / φ (antiDiagVec U) := by
    field_simp [hφAnti]; ring
  have h2 : 1 + (empiricalCharFun2D Y (diagVec U) - φ (diagVec U)) /
      φ (diagVec U) = empiricalCharFun2D Y (diagVec U) / φ (diagVec U) := by
    field_simp [hφDiag]; ring
  rw [stochasticError_def]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hpAnti, hpDiag⟩ h), h1, h2,
    norm_div, norm_div, norm_div, norm_div,
    Real.log_div (norm_pos_iff.mpr hφAnti).ne' (norm_pos_iff.mpr hφDiag).ne',
    Real.log_div (norm_pos_iff.mpr hpAnti).ne' (norm_pos_iff.mpr hpDiag).ne',
    Real.log_div (norm_pos_iff.mpr hpAnti).ne' (norm_pos_iff.mpr hφAnti).ne',
    Real.log_div (norm_pos_iff.mpr hpDiag).ne' (norm_pos_iff.mpr hφDiag).ne']
  ring

/-- Counterexample refuting the literal `L595` bound `|log‖1 + z₁‖ - log‖1 + z₂‖| ≤ ‖z₁‖ + ‖z₂‖`
for `‖z₁‖, ‖z₂‖ ≤ 1 / 2`: at `z₁ = -1 / 2` and `z₂ = 0`, the left-hand side is `log 2 > 1 / 2`. -/
theorem stochasticerror_step_counterexample :
    ∃ z₁ z₂ : ℂ, ‖z₁‖ ≤ 1 / 2 ∧ ‖z₂‖ ≤ 1 / 2 ∧
      ‖z₁‖ + ‖z₂‖ < |Real.log ‖1 + z₁‖ - Real.log ‖1 + z₂‖| := by
  refine ⟨-(1 / 2 : ℂ), 0, by norm_num, by norm_num, ?_⟩
  have hlog2 : 1 / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hnorm : ‖(1 : ℂ) + -(1 / 2 : ℂ)‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [add_zero, norm_one, Real.log_one, sub_zero, hnorm, Real.log_inv, abs_neg,
    abs_of_pos (lt_trans (by norm_num) hlog2)]
  simpa using hlog2

/-- Exact logarithmic bound `|log ‖1 + z‖| ≤ 2 * ‖z‖` on the disk `‖z‖ ≤ 1 / 2`, repairing
`L595`. -/
theorem abs_log_norm_one_add_le_two_mul {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    |Real.log ‖(1 : ℂ) + z‖| ≤ 2 * ‖z‖ := by
  have h1mz_pos : 0 < 1 - ‖z‖ := by linarith
  have hlo : 1 - ‖z‖ ≤ ‖(1 : ℂ) + z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-z)
    simpa [sub_neg_eq_add, norm_one, norm_neg] using htri
  have hnorm_pos : 0 < ‖(1 : ℂ) + z‖ := lt_of_lt_of_le h1mz_pos hlo
  have hhi : ‖(1 : ℂ) + z‖ ≤ 1 + ‖z‖ := (norm_add_le 1 z).trans_eq (by rw [norm_one])
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hlog1 : Real.log (1 - ‖z‖) ≤ Real.log ‖(1 : ℂ) + z‖ := Real.log_le_log h1mz_pos hlo
    have hinv : Real.log ((1 - ‖z‖)⁻¹) ≤ (1 - ‖z‖)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1mz_pos)
    rw [Real.log_inv] at hinv
    have hfrac : (1 - ‖z‖)⁻¹ - 1 ≤ 2 * ‖z‖ := by
      have heq : (1 - ‖z‖)⁻¹ - 1 = ‖z‖ / (1 - ‖z‖) := by
        field_simp [h1mz_pos.ne']; ring
      rw [heq, div_le_iff₀ h1mz_pos]
      nlinarith [norm_nonneg z]
    linarith
  · have hlog2 : Real.log ‖(1 : ℂ) + z‖ ≤ Real.log (1 + ‖z‖) := Real.log_le_log hnorm_pos hhi
    have h1 := Real.log_le_sub_one_of_pos (by linarith [norm_nonneg z] : 0 < 1 + ‖z‖)
    linarith [norm_nonneg z]

/-- Counterexample refuting literal `\label{stochasticerror}` (`L576`) at `n = 1` (even when `ℰ`
holds everywhere and the threshold condition holds): `√(1 * log 1) = 0`, while the integral of
`|H_1(π/3)|` on `ℰ ∪ ℰ̃ = Set.univ` is strictly positive. -/
theorem stochasticerror_n_one_counterexample (C κ δ γ : ℝ) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
    let fairBool : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let Y : Fin 1 → Bool → EuclideanSpace ℝ (Fin 2) := fun _ b ↦ if b then x₁ else x₀
    let U : ℝ := Real.pi / 3
    IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure fairBool ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ ∧
      iIndepFun Y fairBool ∧ (∀ j, HasLaw (Y j) μ₀ fairBool) ∧
      U ≠ 0 ∧
      thresholdKappa κ δ 1 U * (Real.sqrt 1)⁻¹ ≤
        min ‖charFun μ₀ (diagVec U)‖ ‖charFun μ₀ (antiDiagVec U)‖ ∧
      C * U ^ (-2 : ℤ) * Real.sqrt ((1 : ℝ) * Real.log (1 : ℕ)) * (logWeight δ U)⁻¹ *
          max (‖charFun μ₀ (diagVec U)‖⁻¹) (‖charFun μ₀ (antiDiagVec U)‖⁻¹) <
        ∫ ω in favorableEventDiag κ δ (charFun μ₀) Y ∪
            favorableEventAntiDiag κ δ (charFun μ₀) Y,
          |stochasticError (fun k ↦ Y k ω) (charFun μ₀) U| ∂fairBool := by
  intro x₀ x₁ μ₀ fairBool Y U
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by simp only [μ₀, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact ENNReal.add_halves 1⟩
  have hfb_prob : IsProbabilityMeasure fairBool :=
    ⟨by simp only [fairBool, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact ENNReal.add_halves 1⟩
  have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ :=
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  let g : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then x₁ else x₀
  have hg : Measurable g := measurable_of_finite g
  have hY_law : ∀ j : Fin 1, HasLaw (Y j) μ₀ fairBool := fun j ↦
    ⟨hg.aemeasurable, by
      have hmap : Measure.map (Y j) fairBool = Measure.map g fairBool := rfl
      rw [hmap]; dsimp only [fairBool]
      rw [Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
        Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg, Measure.map_dirac' hg]
      simp [g, μ₀]⟩
  have hcf_diag : ∀ V : ℝ, charFun μ₀ (diagVec V) = Complex.exp ((V : ℂ) * Complex.I) := fun V ↦ by
    rw [charFun_apply]; dsimp only [μ₀]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      show ⟪x₀, diagVec V⟫ = V by rw [real_inner_comm, inner_diagVec]; simp [x₀],
      show ⟪x₁, diagVec V⟫ = V by rw [real_inner_comm, inner_diagVec]; simp [x₁]]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul]
    push_cast; ring
  have hcf_anti : charFun μ₀ (antiDiagVec U) = (1 / 2 : ℂ) := by
    rw [charFun_apply]; dsimp only [μ₀]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      show ⟪x₀, antiDiagVec U⟫ = U by rw [real_inner_comm, inner_antiDiagVec]; simp [x₀],
      show ⟪x₁, antiDiagVec U⟫ = -U by rw [real_inner_comm, inner_antiDiagVec]; simp [x₁]]
    have hcos : Complex.exp ((U : ℂ) * Complex.I) + Complex.exp ((-U : ℝ) * Complex.I) = 1 := by
      have he : Complex.exp ((U : ℂ) * Complex.I) + Complex.exp (-(U : ℂ) * Complex.I) =
          ((2 * Real.cos U : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos]
      have hUcos : (2 * Real.cos U : ℝ) = 1 := by simp [U, Real.cos_pi_div_three]
      rw [hUcos, Complex.ofReal_one] at he
      simpa using he
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul]
    push_cast at hcos ⊢
    linear_combination (1 / 2 : ℂ) * hcos
  have hev_univ : favorableEventDiag κ δ (charFun μ₀) Y ∪
      favorableEventAntiDiag κ δ (charFun μ₀) Y = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun b ↦ Or.inl ?_
    rw [mem_favorableEventDiag_iff]; intro V
    have hemp : empiricalCharFun2D (fun k ↦ Y k b) (diagVec V) = charFun μ₀ (diagVec V) := by
      rw [empiricalCharFun2D_def, hcf_diag, Fin.sum_univ_one]
      have h0 : ⟪diagVec V, Y 0 b⟫ = V := by
        rw [inner_diagVec]; dsimp only [Y]; cases b <;> simp [x₀, x₁]
      simp [h0]
    rw [hemp, sub_self, norm_zero]
    simp [Real.log_one]
  have hsto_pos : ∀ b : Bool, |stochasticError (fun k ↦ Y k b) (charFun μ₀) U| =
      ((1 : ℝ) / (2 * U ^ 2)) * Real.log 2 := fun b ↦ by
    have hemp_anti : ‖empiricalCharFun2D (fun k ↦ Y k b) (antiDiagVec U)‖ = 1 := by
      rw [empiricalCharFun2D_def, Fin.sum_univ_one]
      simp only [Nat.cast_one, inv_one, one_mul, Complex.norm_exp_ofReal_mul_I]
    have hemp_diag : ‖empiricalCharFun2D (fun k ↦ Y k b) (diagVec U)‖ = 1 := by
      rw [empiricalCharFun2D_def, Fin.sum_univ_one]
      simp only [Nat.cast_one, inv_one, one_mul, Complex.norm_exp_ofReal_mul_I]
    have hpAnti_ne : empiricalCharFun2D (fun k ↦ Y k b) (antiDiagVec U) ≠ 0 := by
      rw [← norm_pos_iff, hemp_anti]; exact zero_lt_one
    have hpDiag_ne : empiricalCharFun2D (fun k ↦ Y k b) (diagVec U) ≠ 0 := by
      rw [← norm_pos_iff, hemp_diag]; exact zero_lt_one
    rw [stochasticError_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hpAnti_ne, hpDiag_ne⟩ h),
      norm_div, norm_div, hemp_anti, hemp_diag, div_one, Real.log_one, sub_zero,
      hcf_anti, hcf_diag, Complex.norm_exp_ofReal_mul_I, div_one,
      show ‖(1 / 2 : ℂ)‖ = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hU : 0 < U := by dsimp only [U]; positivity
    have hpos : 0 < (-((1 : ℕ) / (2 * U ^ 2))) * -Real.log 2 := by rw [neg_mul_neg]; positivity
    rw [abs_of_pos hpos]
    push_cast; ring
  have hU_ne : U ≠ 0 := by dsimp only [U]; positivity
  have hY_indep : iIndepFun Y fairBool := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    rcases Finset.eq_empty_or_nonempty S with rfl | hne
    · simp only [Finset.notMem_empty, Set.iInter_false, Set.iInter_univ, measure_univ,
        Finset.prod_empty]
    · have hS : S = {0} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨hne, fun x _ ↦ Subsingleton.elim x 0⟩
      subst hS; simp
  refine ⟨hμ₀_prob, hfb_prob, hInt, hY_indep, hY_law, hU_ne, ?_, ?_⟩
  · rw [thresholdKappa_def]; simp only [Nat.cast_one, Real.log_one, Real.sqrt_zero, mul_zero,
      zero_mul, Real.sqrt_one, inv_one]
    exact le_min (norm_nonneg _) (norm_nonneg _)
  · rw [hev_univ, setIntegral_univ]
    simp only [Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, zero_mul, hsto_pos]
    rw [integral_const, probReal_univ, one_smul]
    have hU : 0 < U := by dsimp only [U]; positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity

private lemma exists_pow_four_mul_succ_log_div_lt {B ε₀ : ℝ} (hB : 0 ≤ B) (hε₀ : 0 < ε₀) :
    ∃ k : ℕ, 1 ≤ k ∧ let n : ℕ := 2 ^ (4 * k + 1)
      2 ≤ n ∧ B * Real.sqrt (Real.log n / n) < ε₀ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * B / ε₀)
  let k : ℕ := max 1 m
  have hk1 : 1 ≤ k := le_max_left _ _
  have h2B : 2 * B < ε₀ * (2 ^ k : ℝ) := by
    have hk_lt : (2 * B / ε₀) < (2 ^ k : ℝ) :=
      hm.trans_le (by exact_mod_cast (le_max_right 1 m).trans (Nat.lt_two_pow_self (n := k)).le)
    simpa [mul_comm ε₀ _] using (div_lt_iff₀ hε₀).mp hk_lt
  let n : ℕ := 2 ^ (4 * k + 1)
  have hn2 : 2 ≤ n := Nat.le_self_pow (by omega) 2
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hn_cast : (n : ℝ) = 2 * ((2 ^ k : ℝ) ^ 4) := by
    dsimp only [n]
    push_cast
    rw [pow_succ', ← pow_mul]
    ring
  have hlog_le : Real.log n ≤ 5 * (2 ^ k : ℝ) := by
    have heq : Real.log n = ((4 * k + 1 : ℕ) : ℝ) * Real.log 2 := by
      dsimp only [n]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hk_pow : (k : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have h4k : ((4 * k + 1 : ℕ) : ℝ) ≤ 5 * (k : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
    have h1 : Real.log n ≤ ((4 * k + 1 : ℕ) : ℝ) := by
      rw [heq]; exact mul_le_of_le_one_right (by positivity) hlog2
    linarith
  have h2k_pos : (0 : ℝ) < 2 ^ k := by positivity
  have h2k_ge2 : (2 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.le_self_pow (by omega) 2
  have hdiv_le : Real.log n / (n : ℝ) ≤ (2 / (2 ^ k : ℝ)) ^ 2 := by
    have hlog_le' : Real.log (2 * (2 ^ k : ℝ) ^ 4) ≤ 5 * (2 ^ k : ℝ) := by rwa [← hn_cast]
    rw [hn_cast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : 5 * (2 ^ k : ℝ) * (2 ^ k : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 * (2 * (2 ^ k : ℝ) ^ 4) := by
      have : 5 ≤ 8 * (2 ^ k : ℝ) := by linarith
      calc 5 * (2 ^ k : ℝ) * (2 ^ k : ℝ) ^ 2 = 5 * (2 ^ k : ℝ) ^ 3 := by ring
        _ ≤ (8 * (2 ^ k : ℝ)) * (2 ^ k : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = (2 : ℝ) ^ 2 * (2 * (2 ^ k : ℝ) ^ 4) := by ring
    exact (mul_le_mul_of_nonneg_right hlog_le' (by positivity)).trans h5
  have hsqrt_le : Real.sqrt (Real.log n / n) ≤ 2 / (2 ^ k : ℝ) :=
    (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨k, hk1, hn2, (mul_le_mul_of_nonneg_left hsqrt_le hB).trans_lt ?_⟩
  rwa [show B * (2 / (2 ^ k : ℝ)) = 2 * B / (2 ^ k : ℝ) by ring, div_lt_iff₀ h2k_pos]

/-- Counterexample refuting literal `\label{stochasticerror}` (`L576`) on the union `ℰ ∪ ℰ̃` for
`2 ≤ n`, even when `diagVec U ∈ largeLocusDiag` and `antiDiagVec U ∈ largeLocusAntiDiag` and
the empirical characteristic function is nonzero everywhere on a positive-probability atom `ω*`.
-/
theorem stochasticerror_union_counterexample {C κ δ γ : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (n : ℕ) (U : ℝ) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure μ₀ ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
          IsProbabilityMeasure μ ∧
        ∃ (Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)),
        iIndepFun Y μ ∧ (∀ j, HasLaw (Y j) μ₀ μ) ∧ 2 ≤ n ∧ U ≠ 0 ∧
        diagVec U ∈ largeLocusDiag κ δ n (charFun μ₀) ∧
        antiDiagVec U ∈ largeLocusAntiDiag κ δ n (charFun μ₀) ∧
        favorableEventDiag κ δ (charFun μ₀) Y ∪
            favorableEventAntiDiag κ δ (charFun μ₀) Y = Set.univ ∧
        C * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
            max (‖charFun μ₀ (diagVec U)‖⁻¹) (‖charFun μ₀ (antiDiagVec U)‖⁻¹) <
          ∫ ω in favorableEventDiag κ δ (charFun μ₀) Y ∪
              favorableEventAntiDiag κ δ (charFun μ₀) Y,
            |stochasticError (fun k ↦ Y k ω) (charFun μ₀) U| ∂μ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 1 / 2]
  let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁, x₂]
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 4 : ℝ≥0∞) • Measure.dirac x₁ +
      (1 / 4 : ℝ≥0∞) • Measure.dirac x₂
  have h14_add : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
    rw [one_div, one_div, show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) by rfl,
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add,
      show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by rfl, ← ENNReal.coe_inv (by norm_num)]
    congr 1; norm_num
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, add_assoc, h14_add]
    exact ENNReal.add_halves 1⟩
  have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ :=
    (((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have hcf_diag : ∀ V : ℝ, charFun μ₀ (diagVec V) = Complex.exp ((V : ℂ) * Complex.I) := fun V ↦ by
    rw [charFun_apply]; dsimp only [μ₀]
    rw [integral_add_measure
        (((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
          ((integrable_dirac (by simp)).smul_measure (by simp)))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac,
      show ⟪x₀, diagVec V⟫ = V by rw [real_inner_comm, inner_diagVec]; simp [x₀]; ring,
      show ⟪x₁, diagVec V⟫ = V by rw [real_inner_comm, inner_diagVec]; simp [x₁],
      show ⟪x₂, diagVec V⟫ = V by rw [real_inner_comm, inner_diagVec]; simp [x₂]]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul]
    push_cast; ring
  have hcf_anti : ∀ V : ℝ,
      charFun μ₀ (antiDiagVec V) = (((1 + Real.cos V) / 2 : ℝ) : ℂ) := fun V ↦ by
    rw [charFun_apply]; dsimp only [μ₀]
    rw [integral_add_measure
        (((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
          ((integrable_dirac (by simp)).smul_measure (by simp)))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac,
      show ⟪x₀, antiDiagVec V⟫ = 0 by rw [real_inner_comm, inner_antiDiagVec]; simp [x₀],
      show ⟪x₁, antiDiagVec V⟫ = V by rw [real_inner_comm, inner_antiDiagVec]; simp [x₁],
      show ⟪x₂, antiDiagVec V⟫ = -V by rw [real_inner_comm, inner_antiDiagVec]; simp [x₂]]
    have hcos : Complex.exp ((V : ℂ) * Complex.I) + Complex.exp ((-V : ℝ) * Complex.I) =
        ((2 * Real.cos V : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos]
      simp
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    push_cast at hcos ⊢
    linear_combination (1 / 4 : ℂ) * hcos
  obtain ⟨k, _, hn2, hk_lt⟩ := exists_pow_four_mul_succ_log_div_lt
    (B := (3 * κ / 4) * (logWeight δ 2)⁻¹)
    (by have := (logWeight_pos δ 2).le; positivity) (by norm_num : (0 : ℝ) < 3 / 8)
  let m : ℕ := 2 ^ (4 * k)
  let n : ℕ := 2 ^ (4 * k + 1)
  have hn_eq : n = 2 * m := by dsimp only [n, m]; rw [pow_succ']
  have hn1 : 1 ≤ n := by omega
  let Ω := Fin n → Fin 3
  let μ_pts : Measure (Fin 3) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac 2
  have hμ_pts_prob : IsProbabilityMeasure μ_pts := ⟨by
    simp only [μ_pts, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, add_assoc, h14_add]
    exact ENNReal.add_halves 1⟩
  let μ : Measure Ω := Measure.pi fun _ : Fin n ↦ μ_pts
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ pts (ω j)
  have hY_indep : iIndepFun Y μ := (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ pts)
    (fun _ ↦ measurable_of_finite _)
  have hpts_meas : Measurable pts := measurable_of_finite _
  have hpts_map : μ_pts.map pts = μ₀ := by
    dsimp only [μ_pts]
    rw [Measure.map_add _ _ hpts_meas, Measure.map_add _ _ hpts_meas,
      Measure.map_smul _ hpts_meas.aemeasurable, Measure.map_smul _ hpts_meas.aemeasurable,
      Measure.map_smul _ hpts_meas.aemeasurable, Measure.map_dirac' hpts_meas,
      Measure.map_dirac' hpts_meas, Measure.map_dirac' hpts_meas]
    simp [pts, μ₀]
  have hY_law : ∀ j : Fin n, HasLaw (Y j) μ₀ μ := fun j ↦
    ⟨(hpts_meas.comp (measurable_pi_apply j)).aemeasurable, by
      change Measure.map (pts ∘ fun ω : Ω ↦ ω j) μ = μ₀
      rw [← Measure.map_map hpts_meas (measurable_pi_apply j),
        (measurePreserving_eval (fun _ : Fin n ↦ μ_pts) j).map_eq, hpts_map]⟩
  have hev_univ : favorableEventDiag κ δ (charFun μ₀) Y ∪
      favorableEventAntiDiag κ δ (charFun μ₀) Y = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun ω ↦ Or.inl ?_
    rw [mem_favorableEventDiag_iff]; intro V
    have hdiag_pt : ∀ j : Fin n, ⟪diagVec V, Y j ω⟫ = V := fun j ↦ by
      rw [inner_diagVec]; dsimp only [Y]
      have hmem : ω j = 0 ∨ ω j = 1 ∨ ω j = 2 := by
        rcases ω j with ⟨v, hv⟩; interval_cases v <;> simp [Fin.ext_iff]
      rcases hmem with h | h | h
      · simp [h, pts, x₀]; ring
      · simp [h, pts, x₁]
      · simp [h, pts, x₂]
    have hemp : empiricalCharFun2D (fun j ↦ Y j ω) (diagVec V) = charFun μ₀ (diagVec V) := by
      rw [empiricalCharFun2D_def, hcf_diag]
      have hsum : (∑ j : Fin n, Complex.exp ((⟪diagVec V, Y j ω⟫ : ℂ) * Complex.I)) =
          (n : ℂ) * Complex.exp ((V : ℂ) * Complex.I) := by
        simp_rw [hdiag_pt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    rw [hemp, sub_self, norm_zero]
    have := (logWeight_pos δ V).le; have := Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
    positivity
  let R : ℝ := max C 0 * (Real.pi / 2) ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) *
    (logWeight δ 2)⁻¹ * (8 / 3)
  have hR_nn : 0 ≤ R := by dsimp only [R]; have := (logWeight_pos δ 2).le; positivity
  let ε : ℝ := min (1 / 16 : ℝ) (Real.exp (-((8 * R * (4 : ℝ) ^ n) / (n : ℝ) + 2)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε_le : ε ≤ 1 / 16 := min_le_left _ _
  have hε_lt8 : ε < 1 / 8 := lt_of_le_of_lt hε_le (by norm_num)
  let U : ℝ := Real.pi / 2 + ε
  have hU_gt : Real.pi / 2 < U := by dsimp only [U]; linarith
  have hU_lt2 : U < 2 := by dsimp only [U]; linarith [Real.pi_lt_d2]
  have hU_pos : 0 < U := lt_trans (half_pos Real.pi_pos) hU_gt
  have hw_inv_le : (logWeight δ U)⁻¹ ≤ (logWeight δ 2)⁻¹ :=
    inv_anti₀ (logWeight_pos δ 2) (logWeight_antitoneOn hδ.le hU_pos.le (by norm_num) hU_lt2.le)
  have hsin_lt : Real.sin ε < 1 / 8 := (Real.sin_le hε_pos.le).trans_lt hε_lt8
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε_pos
    (hε_lt8.trans (by linarith [Real.pi_gt_three]))
  have hcos_eq : Real.cos U = -Real.sin ε := by
    dsimp only [U]; rw [add_comm, Real.cos_add_pi_div_two]
  have hcf_anti_norm : 3 / 8 < ‖charFun μ₀ (antiDiagVec U)‖ := by
    rw [hcf_anti, Complex.norm_real, hcos_eq]
    have hpos : 0 < (1 + -Real.sin ε) / 2 := by linarith
    rw [Real.norm_of_nonneg hpos.le]; linarith
  have hlarge_diag : diagVec U ∈ largeLocusDiag κ δ n (charFun μ₀) := by
    rw [mem_largeLocusDiag_iff, mem_diagonalSet_iff]; refine ⟨⟨U, rfl⟩, ?_⟩
    rw [diagVec_apply, hcf_diag, Complex.norm_exp_ofReal_mul_I]
    have h1 : (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
        (3 * κ / 4) * (logWeight δ 2)⁻¹ * Real.sqrt (Real.log n / n) := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw_inv_le (by positivity)) (Real.sqrt_nonneg _)
    exact (h1.trans_lt hk_lt).trans (by norm_num)
  have hlarge_anti : antiDiagVec U ∈ largeLocusAntiDiag κ δ n (charFun μ₀) := by
    rw [mem_largeLocusAntiDiag_iff, mem_antiDiagonalSet_iff]; refine ⟨⟨U, rfl⟩, ?_⟩
    rw [antiDiagVec_apply_zero]
    have h1 : (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
        (3 * κ / 4) * (logWeight δ 2)⁻¹ * Real.sqrt (Real.log n / n) := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw_inv_le (by positivity)) (Real.sqrt_nonneg _)
    exact (h1.trans_lt hk_lt).trans hcf_anti_norm
  let ωs : Ω := fun j ↦ if j.val < m then (1 : Fin 3) else 2
  have hμ_ωs : μ.real {ωs} = (1 / 4 : ℝ) ^ n := by
    have hset : ({ωs} : Set Ω) = Set.univ.pi (fun j ↦ ({ωs j} : Set (Fin 3))) := by
      ext ω
      exact ⟨fun h j _ ↦ by rw [Set.mem_singleton_iff.mp h]; exact Set.mem_singleton _,
        fun h ↦ Set.mem_singleton_iff.mpr
          (funext fun j ↦ Set.mem_singleton_iff.mp (h j (Set.mem_univ j)))⟩
    have hpts_14 : ∀ j : Fin n, μ_pts {ωs j} = 1 / 4 := fun j ↦ by
      dsimp only [ωs, μ_pts]; split_ifs with hj <;> simp [Measure.dirac_apply']
    rw [Measure.real_def, hset, Measure.pi_pi, Finset.prod_congr rfl fun j _ ↦ hpts_14 j,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    simp
  have hemp_anti_ωs : empiricalCharFun2D (fun j ↦ Y j ωs) (antiDiagVec U) = (Real.cos U : ℂ) := by
    let g : Fin n → ℂ := fun j ↦ Complex.exp ((⟪antiDiagVec U, Y j ωs⟫ : ℂ) * Complex.I)
    have h_split : ∑ j : Fin n, g j =
        (∑ j : Fin n, if j.val < m then Complex.exp ((U : ℂ) * Complex.I) else 0) +
          (∑ j : Fin n, if ¬ j.val < m then Complex.exp ((-U : ℝ) * Complex.I) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g, Y, ωs]; by_cases hj : j.val < m
      · simp [hj, pts, x₁]
      · simp [hj, pts, x₂]
    have hcard1 : (Finset.univ.filter fun j : Fin n ↦ j.val < m).card = m := by
      have heq : (Finset.univ.filter fun j : Fin n ↦ j.val < m) =
          Finset.univ.map ⟨fun k : Fin m ↦ ⟨k.val, by omega⟩,
            fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Finset.univ.filter fun j : Fin n ↦ ¬ j.val < m).card = m := by
      have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.val < m)
          (Finset.univ.filter fun j : Fin n ↦ ¬ j.val < m) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : (Finset.univ.filter fun j : Fin n ↦ j.val < m) ∪
          (Finset.univ.filter fun j : Fin n ↦ ¬ j.val < m) = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ em _⟩
      have hcard_univ : (Finset.univ : Finset (Fin n)).card = 2 * m := by
        rw [Finset.card_univ, Fintype.card_fin, hn_eq]
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, hcard_univ, hcard1] at hsum
      omega
    have hsum_eq : ∑ j : Fin n, g j = (m : ℂ) * (2 * (Real.cos U : ℂ)) := by
      rw [h_split, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, hcard1, hcard2, nsmul_eq_mul, nsmul_eq_mul, ← mul_add,
        show Complex.exp ((U : ℂ) * Complex.I) + Complex.exp ((-U : ℝ) * Complex.I) =
          2 * (Real.cos U : ℂ) by
          rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos]
          simp]
    rw [empiricalCharFun2D_def, hsum_eq, hn_eq]; push_cast
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [m]; positivity)
    field_simp [hm_ne]
  have hpAnti_ne : empiricalCharFun2D (fun j ↦ Y j ωs) (antiDiagVec U) ≠ 0 := by
    rw [hemp_anti_ωs]; exact Complex.ofReal_ne_zero.mpr (by rw [hcos_eq]; linarith)
  have hemp_diag_ωs : ‖empiricalCharFun2D (fun j ↦ Y j ωs) (diagVec U)‖ = 1 := by
    have hpt : ∀ j : Fin n, ⟪diagVec U, Y j ωs⟫ = U := fun j ↦ by
      rw [inner_diagVec]; dsimp only [Y]
      have hmem : ωs j = 1 ∨ ωs j = 2 := by dsimp only [ωs]; split_ifs <;> simp
      rcases hmem with h | h <;> simp [h, pts, x₁, x₂]
    rw [empiricalCharFun2D_def]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul,
      Complex.norm_exp_ofReal_mul_I]
  have hpDiag_ne : empiricalCharFun2D (fun j ↦ Y j ωs) (diagVec U) ≠ 0 :=
    norm_pos_iff.mp (by rw [hemp_diag_ωs]; exact zero_lt_one)
  have hlog_neg2 : -2 < Real.log (3 / 8) := by
    have hexp : Real.exp (-2) < 3 / 8 := by
      have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [Real.exp_neg, show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; simp]
      have h4 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
      exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr h4 |>.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp
  have hlog_eps : (8 * R * (4 : ℝ) ^ n) / (n : ℝ) + 2 ≤ -Real.log ε := by
    have h1 : Real.log ε ≤ -((8 * R * (4 : ℝ) ^ n) / (n : ℝ) + 2) := by
      simpa [Real.log_exp] using Real.log_le_log hε_pos (min_le_right _ _)
    linarith
  have hsto_ωs : R * (4 : ℝ) ^ n < |stochasticError (fun j ↦ Y j ωs) (charFun μ₀) U| := by
    rw [stochasticError_def]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hpAnti_ne, hpDiag_ne⟩ h),
      norm_div, norm_div, hcf_diag, Complex.norm_exp_ofReal_mul_I, div_one,
      hemp_anti_ωs, hemp_diag_ωs, div_one, Complex.norm_real, hcos_eq, Real.norm_eq_abs,
      abs_neg, abs_of_pos hsin_pos]
    have hnorm_anti : ‖charFun μ₀ (antiDiagVec U)‖ = (1 - Real.sin ε) / 2 := by
      rw [hcf_anti, Complex.norm_real, hcos_eq]
      exact Real.norm_of_nonneg (by linarith)
    have hdiff_gt : (8 * R * (4 : ℝ) ^ n) / (n : ℝ) <
        Real.log ‖charFun μ₀ (antiDiagVec U)‖ - Real.log (Real.sin ε) := by
      have h1 : Real.log (3 / 8) ≤ Real.log ‖charFun μ₀ (antiDiagVec U)‖ :=
        Real.log_le_log (by norm_num) hcf_anti_norm.le
      have h2 : Real.log (Real.sin ε) ≤ Real.log ε :=
        Real.log_le_log hsin_pos (Real.sin_le hε_pos.le)
      linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hU2_le : 2 * U ^ 2 ≤ 8 := by nlinarith [hU_pos, hU_lt2]
    have hpref_ge : (n : ℝ) / 8 ≤ (n : ℝ) / (2 * U ^ 2) :=
      div_le_div_of_nonneg_left hn_pos.le (by positivity) hU2_le
    have hprod_gt : R * (4 : ℝ) ^ n <
        ((n : ℝ) / (2 * U ^ 2)) * (Real.log ‖charFun μ₀ (antiDiagVec U)‖ - Real.log (Real.sin ε)) :=
      calc R * (4 : ℝ) ^ n = ((n : ℝ) / 8) * ((8 * R * (4 : ℝ) ^ n) / (n : ℝ)) := by
            field_simp [hn_pos.ne']
        _ ≤ ((n : ℝ) / (2 * U ^ 2)) * ((8 * R * (4 : ℝ) ^ n) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hpref_ge (by positivity)
        _ < ((n : ℝ) / (2 * U ^ 2)) *
              (Real.log ‖charFun μ₀ (antiDiagVec U)‖ - Real.log (Real.sin ε)) :=
            mul_lt_mul_of_pos_left hdiff_gt (by positivity)
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (n : ℝ) / (2 * U ^ 2)),
      abs_of_pos (lt_of_le_of_lt (by positivity) hdiff_gt)]
    exact hprod_gt
  have hrhs_le_R : C * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
      max (‖charFun μ₀ (diagVec U)‖⁻¹) (‖charFun μ₀ (antiDiagVec U)‖⁻¹) ≤ R := by
    have hU_inv_le : U ^ (-2 : ℤ) ≤ (Real.pi / 2) ^ (-2 : ℤ) := by
      simp only [zpow_neg, zpow_ofNat]
      exact inv_anti₀ (pow_pos (half_pos Real.pi_pos) 2) (pow_le_pow_left₀ (half_pos Real.pi_pos).le
        hU_gt.le 2)
    have hmax_le : max (‖charFun μ₀ (diagVec U)‖⁻¹) (‖charFun μ₀ (antiDiagVec U)‖⁻¹) ≤ 8 / 3 := by
      rw [hcf_diag, Complex.norm_exp_ofReal_mul_I, inv_one]
      refine max_le (by norm_num) ?_
      exact ((inv_anti₀ (by norm_num) hcf_anti_norm.le)).trans_eq (by norm_num)
    have hsqrt_nn : 0 ≤ Real.sqrt ((n : ℝ) * Real.log n) := Real.sqrt_nonneg _
    have hc1 := mul_le_mul (le_max_left C 0) hU_inv_le (by rw [zpow_neg]; positivity)
      (le_max_right C 0)
    have hc2 := mul_le_mul_of_nonneg_right hc1 hsqrt_nn
    have hc3 := mul_le_mul hc2 hw_inv_le (inv_nonneg.mpr (logWeight_pos δ U).le) (by positivity)
    have hlog2_nn : 0 ≤ (logWeight δ 2)⁻¹ := inv_nonneg.mpr (logWeight_pos δ 2).le
    have hpi_nn : 0 ≤ (Real.pi / 2) ^ (-2 : ℤ) := by rw [zpow_neg]; positivity
    exact mul_le_mul hc3 hmax_le (le_max_of_le_left (inv_nonneg.mpr (norm_nonneg _)))
      (by positivity)
  have hint_gt : R < ∫ ω in Set.univ, |stochasticError (fun j ↦ Y j ω) (charFun μ₀) U| ∂μ := by
    rw [setIntegral_univ]
    let g : Ω → ℝ := ({ωs} : Set Ω).indicator fun _ ↦
      |stochasticError (fun j ↦ Y j ωs) (charFun μ₀) U|
    have hg_int : Integrable g μ := (integrable_const _).indicator (measurableSet_singleton ωs)
    have hf_int : Integrable (fun ω : Ω ↦ |stochasticError (fun j ↦ Y j ω) (charFun μ₀) U|) μ :=
      Integrable.of_finite
    have hg_le : ∀ ω, g ω ≤ |stochasticError (fun j ↦ Y j ω) (charFun μ₀) U| := fun ω ↦ by
      dsimp only [g]
      by_cases hω : ω = ωs
      · subst hω; simp [Set.indicator_of_mem]
      · rw [Set.indicator_of_notMem hω]; exact abs_nonneg _
    have hg_val : ∫ ω, g ω ∂μ = (1 / 4 : ℝ) ^ n *
        |stochasticError (fun j ↦ Y j ωs) (charFun μ₀) U| := by
      dsimp only [g]
      rw [integral_indicator_const _ (measurableSet_singleton ωs), hμ_ωs, smul_eq_mul]
    have hlt_prod : R < (1 / 4 : ℝ) ^ n * |stochasticError (fun j ↦ Y j ωs) (charFun μ₀) U| := by
      have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      calc R = (1 / 4 : ℝ) ^ n * (R * (4 : ℝ) ^ n) := by
            rw [one_div, inv_pow]; field_simp [h4_pos.ne']
        _ < (1 / 4 : ℝ) ^ n * |stochasticError (fun j ↦ Y j ωs) (charFun μ₀) U| :=
            mul_lt_mul_of_pos_left hsto_ωs (by positivity)
    exact hlt_prod.trans_le (hg_val.symm.trans_le (integral_mono hg_int hf_int hg_le))
  refine ⟨n, U, μ₀, hμ₀_prob, hInt, Ω, inferInstance, μ, hμ_prob, Y, hY_indep, hY_law, hn2,
    hU_pos.ne', hlarge_diag, hlarge_anti, hev_univ, ?_⟩
  rw [hev_univ]; exact hrhs_le_R.trans_lt hint_gt

/-- Pointwise bound for `stochasticError` on `ℰ ∩ ℰ̃` (`favorableEventDiag ∩
favorableEventAntiDiag`): whenever `2 ≤ n`, `0 < κ`, `U ≠ 0`, and
`thresholdKappa κ δ n U * (√n)⁻¹ ≤ min ‖φ u‖ ‖φ ũ‖`, both empirical characteristic values are
nonzero, `repairedStochasticError = stochasticError`, and
`|stochasticError| ≤ (κ/2) U⁻² √(n log n) w(U)⁻¹ max(‖φ u‖⁻¹, ‖φ ũ‖⁻¹)`. -/
theorem stochasticError_abs_le_on_favorable {Ω : Type*} {κ δ : ℝ} (hκ : 0 < κ) {n : ℕ}
    (hn : 2 ≤ n) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} {ω : Ω}
    (hω : ω ∈ favorableEventDiag κ δ φ Y ∩ favorableEventAntiDiag κ δ φ Y)
    {U : ℝ} (hU : U ≠ 0)
    (hthr : thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ ≤
      min ‖φ (diagVec U)‖ ‖φ (antiDiagVec U)‖) :
    empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) ≠ 0 ∧
      empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) ≠ 0 ∧
      repairedStochasticError (fun k ↦ Y k ω) φ U =
        stochasticError (fun k ↦ Y k ω) φ U ∧
      |stochasticError (fun k ↦ Y k ω) φ U| ≤
        (κ / 2) * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
          max (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hw_pos : 0 < logWeight δ U := logWeight_pos δ U
  have hthr_pos : 0 < thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ :=
    mul_pos (thresholdKappa_pos hκ δ hn U) (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos))
  have hφDiag_pos : 0 < ‖φ (diagVec U)‖ := lt_of_lt_of_le hthr_pos (hthr.trans (min_le_left _ _))
  have hφAnti_pos : 0 < ‖φ (antiDiagVec U)‖ :=
    lt_of_lt_of_le hthr_pos (hthr.trans (min_le_right _ _))
  have hφDiag_ne : φ (diagVec U) ≠ 0 := norm_pos_iff.mp hφDiag_pos
  have hφAnti_ne : φ (antiDiagVec U) ≠ 0 := norm_pos_iff.mp hφAnti_pos
  have hthr_eq : thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ =
      (κ / 2) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ := by
    rw [thresholdKappa_def, Real.sqrt_div hlog_pos.le]; ring
  let pD := empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U)
  let pA := empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U)
  let zD : ℂ := (pD - φ (diagVec U)) / φ (diagVec U)
  let zA : ℂ := (pA - φ (antiDiagVec U)) / φ (antiDiagVec U)
  have hfavD : ‖pD - φ (diagVec U)‖ ≤
      (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ :=
    (mem_favorableEventDiag_iff.mp hω.1) U
  have hfavA : ‖pA - φ (antiDiagVec U)‖ ≤
      (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ :=
    (mem_favorableEventAntiDiag_iff.mp hω.2) U
  have hzD_le : ‖zD‖ ≤ 1 / 2 := by
    rw [show zD = (pD - φ (diagVec U)) / φ (diagVec U) from rfl, norm_div, div_le_iff₀ hφDiag_pos]
    have : ‖pD - φ (diagVec U)‖ ≤ (1 / 2 : ℝ) * (thresholdKappa κ δ n U * (Real.sqrt n)⁻¹) := by
      rw [hthr_eq]; linarith
    exact this.trans (mul_le_mul_of_nonneg_left (hthr.trans (min_le_left _ _)) (by norm_num))
  have hzA_le : ‖zA‖ ≤ 1 / 2 := by
    rw [show zA = (pA - φ (antiDiagVec U)) / φ (antiDiagVec U) from rfl, norm_div,
      div_le_iff₀ hφAnti_pos]
    have : ‖pA - φ (antiDiagVec U)‖ ≤ (1 / 2 : ℝ) * (thresholdKappa κ δ n U * (Real.sqrt n)⁻¹) := by
      rw [hthr_eq]; linarith
    exact this.trans (mul_le_mul_of_nonneg_left (hthr.trans (min_le_right _ _)) (by norm_num))
  have hpD_ne : pD ≠ 0 := by
    have h1 : 1 - ‖zD‖ ≤ ‖(1 : ℂ) + zD‖ := by
      simpa [sub_neg_eq_add, norm_one, norm_neg] using norm_sub_norm_le (1 : ℂ) (-zD)
    have h1z : (1 : ℂ) + zD = pD / φ (diagVec U) := by dsimp only [zD]; field_simp [hφDiag_ne]; ring
    rw [h1z] at h1
    have hge : (1 / 2 : ℝ) ≤ ‖pD / φ (diagVec U)‖ := by linarith
    exact fun hzero ↦ by rw [hzero, zero_div, norm_zero] at hge; linarith
  have hpA_ne : pA ≠ 0 := by
    have h1 : 1 - ‖zA‖ ≤ ‖(1 : ℂ) + zA‖ := by
      simpa [sub_neg_eq_add, norm_one, norm_neg] using norm_sub_norm_le (1 : ℂ) (-zA)
    have h1z : (1 : ℂ) + zA = pA / φ (antiDiagVec U) := by
      dsimp only [zA]; field_simp [hφAnti_ne]; ring
    rw [h1z] at h1
    have hge : (1 / 2 : ℝ) ≤ ‖pA / φ (antiDiagVec U)‖ := by linarith
    exact fun hzero ↦ by rw [hzero, zero_div, norm_zero] at hge; linarith
  have hrep_eq := repairedStochasticError_eq_stochasticError (fun k ↦ Y k ω) φ U
    hφAnti_ne hφDiag_ne hpA_ne hpD_ne
  refine ⟨hpA_ne, hpD_ne, hrep_eq, ?_⟩
  rw [stochasticdecomposition_eq (fun k ↦ Y k ω) φ U hφAnti_ne hφDiag_ne hpA_ne hpD_ne, abs_mul,
    abs_of_pos (by positivity : 0 < (n : ℝ) / (2 * U ^ 2))]
  have hlog_bd : |Real.log ‖1 + zA‖ - Real.log ‖1 + zD‖| ≤ 2 * ‖zA‖ + 2 * ‖zD‖ :=
    (abs_sub _ _).trans (add_le_add (abs_log_norm_one_add_le_two_mul hzA_le)
      (abs_log_norm_one_add_le_two_mul hzD_le))
  have h_sum_z : ‖zA‖ + ‖zD‖ ≤
      ((κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹) *
        (2 * max (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹)) := by
    have hzD_norm : ‖zD‖ ≤
        ((κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹) * (‖φ (diagVec U)‖)⁻¹ := by
      dsimp only [zD]; rw [norm_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hfavD (inv_nonneg.mpr hφDiag_pos.le)
    have hzA_norm : ‖zA‖ ≤
        ((κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹) * (‖φ (antiDiagVec U)‖)⁻¹ := by
      dsimp only [zA]; rw [norm_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hfavA (inv_nonneg.mpr hφAnti_pos.le)
    have hmax : (‖φ (antiDiagVec U)‖)⁻¹ + (‖φ (diagVec U)‖)⁻¹ ≤
        2 * max (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹) := by
      linarith [le_max_left (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹),
        le_max_right (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹)]
    calc ‖zA‖ + ‖zD‖ ≤ ((κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹) *
          ((‖φ (antiDiagVec U)‖)⁻¹ + (‖φ (diagVec U)‖)⁻¹) := by linarith
      _ ≤ ((κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹) *
            (2 * max (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹)) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
  have hcalc : ((n : ℝ) / (2 * U ^ 2)) * (2 * ‖zA‖ + 2 * ‖zD‖) ≤
      (κ / 2) * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
        max (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹) := by
    have h1 := mul_le_mul_of_nonneg_left h_sum_z (show 0 ≤ (n : ℝ) / U ^ 2 by positivity)
    rw [show ((n : ℝ) / (2 * U ^ 2)) * (2 * ‖zA‖ + 2 * ‖zD‖) =
      ((n : ℝ) / U ^ 2) * (‖zA‖ + ‖zD‖) by ring]
    refine h1.trans_eq ?_
    rw [Real.sqrt_div hlog_pos.le, Real.sqrt_mul hn_pos.le, zpow_neg, zpow_two]
    have hsn := (Real.sqrt_pos.mpr hn_pos).ne'
    calc ((n : ℝ) / U ^ 2) * (((κ / 4) * (Real.sqrt (Real.log n) / Real.sqrt n) *
          (logWeight δ U)⁻¹) * (2 * max (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹)))
        = (κ / 2) * (U ^ 2)⁻¹ * ((((n : ℝ) / Real.sqrt n)) * Real.sqrt (Real.log n)) *
            (logWeight δ U)⁻¹ * max (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹) := by ring
      _ = _ := by
            rw [show (n : ℝ) / Real.sqrt n = Real.sqrt n by
              rw [div_eq_iff hsn, Real.mul_self_sqrt hn_pos.le]]
            ring
  exact (mul_le_mul_of_nonneg_left hlog_bd (by positivity)).trans hcalc

/-- Pointwise `stochasticBoundTrue` form of `stochasticError_abs_le_on_favorable` when
`‖φ (diagVec U)‖ ≤ ‖φ (antiDiagVec U)‖`. -/
theorem stochasticError_abs_le_stochasticBoundTrue_on_favorable {Ω : Type*} {κ δ : ℝ}
    (hκ : 0 < κ) {n : ℕ} (hn : 2 ≤ n) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} {ω : Ω}
    (hω : ω ∈ favorableEventDiag κ δ φ Y ∩ favorableEventAntiDiag κ δ φ Y)
    {U : ℝ} (hU : U ≠ 0)
    (hthr : thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ ≤ ‖φ (diagVec U)‖)
    (hle : ‖φ (diagVec U)‖ ≤ ‖φ (antiDiagVec U)‖) :
    |repairedStochasticError (fun k ↦ Y k ω) φ U| ≤ stochasticBoundTrue (κ / 2) δ n φ U ∧
      |stochasticError (fun k ↦ Y k ω) φ U| ≤ stochasticBoundTrue (κ / 2) δ n φ U := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hthr_pos : 0 < thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ :=
    mul_pos (thresholdKappa_pos hκ δ hn U) (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos))
  have hφD_pos : 0 < ‖φ (diagVec U)‖ := lt_of_lt_of_le hthr_pos hthr
  have hres := stochasticError_abs_le_on_favorable hκ hn hω hU (le_min hthr (hthr.trans hle))
  have hmax : max (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹) = (‖φ (diagVec U)‖)⁻¹ :=
    max_eq_left ((inv_le_inv₀ (lt_of_lt_of_le hφD_pos hle) hφD_pos).mpr hle)
  have hsto : |stochasticError (fun k ↦ Y k ω) φ U| ≤ stochasticBoundTrue (κ / 2) δ n φ U := by
    rw [stochasticBoundTrue_def, ← hmax]; exact hres.2.2.2
  exact ⟨hres.2.2.1.symm ▸ hsto, hsto⟩

/-- Counterexample refuting the literal claim `1 / |φ̃_n(u)| ∨ 1 / |φ̃_n(ũ)| = 1 / |φ̃_n(u)|`
(`EstimationAdaptiveLep.tex:629`):
1. For any Gaussian Lévy triplet with `τ.cov 0 1 < 0` in `InLevyCoJumpClass 4 1`,
   `‖trueCharFun τ n (diagVec U)‖⁻¹ < ‖trueCharFun τ n (antiDiagVec U)‖⁻¹` for all `n ≥ 1`, `U ≠ 0`.
2. For all `κ > 0`, `δ > 0`, and `γ : ℝ`, there is a `(2 + γ)`-integrable law `μ₀`, `n ≥ 2`, and
   `U ≠ 0` on the joint large locus `𝒜₂ × 𝒜̃₂` such that on a positive-probability subset of
   `ℰ ∩ ℰ̃`, `(‖truncatedCharFun κ δ (Y · ω) (diagVec U)‖)⁻¹ <`
   `max (‖truncatedCharFun κ δ (Y · ω) (diagVec U)‖⁻¹)`
   `(‖truncatedCharFun κ δ (Y · ω) (antiDiagVec U)‖⁻¹)`.
-/
theorem truncatedCharFun_max_inv_counterexample :
    (∃ (M r : ℝ) (τ : LevyTriplet 2),
      InLevyCoJumpClass M r τ ∧ τ.cov 0 1 < 0 ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ {U : ℝ}, U ≠ 0 →
        (‖trueCharFun τ n (diagVec U)‖)⁻¹ <
          max ((‖trueCharFun τ n (diagVec U)‖)⁻¹)
            ((‖trueCharFun τ n (antiDiagVec U)‖)⁻¹)) ∧
    (∀ {κ δ : ℝ}, 0 < κ → 0 < δ → ∀ (γ : ℝ),
      ∃ (n : ℕ) (U : ℝ) (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))),
        IsProbabilityMeasure μ₀ ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
          IsProbabilityMeasure μ ∧
          ∃ (Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)),
            iIndepFun Y μ ∧ (∀ j, HasLaw (Y j) μ₀ μ) ∧ 2 ≤ n ∧ U ≠ 0 ∧
            diagVec U ∈ largeLocusDiag κ δ n (charFun μ₀) ∧
            antiDiagVec U ∈ largeLocusAntiDiag κ δ n (charFun μ₀) ∧
            0 < μ.real (favorableEventDiag κ δ (charFun μ₀) Y ∩
              favorableEventAntiDiag κ δ (charFun μ₀) Y ∩
              {ω | (‖truncatedCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖)⁻¹ <
                max ((‖truncatedCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖)⁻¹)
                  ((‖truncatedCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U)‖)⁻¹)})) := by
  refine ⟨?_, ?_⟩
  · let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
    have hQ_herm : Q.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    have hQ_psd : Q.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hQ_herm, fun x ↦ ?_⟩
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Q,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : x 0 * (2 * x 0 + -1 * x 1) + x 1 * (-1 * x 0 + 2 * x 1) =
          (x 0 - x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by ring
      rw [hsq]; positivity
    let τ : LevyTriplet 2 := LevyTriplet.gaussian 0 Q hQ_psd
    have hcovInf : covRowInfNorm Q < 4 := by
      rw [covRowInfNorm_def]
      have h0 : |Q 0 0 + Q 0 1| = 1 := by norm_num [Q]
      have h1 : |Q 1 0 + Q 1 1| = 1 := by norm_num [Q]
      rw [h0, h1]; norm_num
    refine ⟨4, 1, τ, inLevyCoJumpClass_gaussian hQ_psd (by norm_num) zero_le_one (by norm_num)
      hcovInf, by norm_num [τ, Q], fun {n} hn {U} hU ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hU2 : 0 < U ^ 2 := sq_pos_iff.mpr hU
    have hqd : (diagVec U).ofLp ⬝ᵥ Q.mulVec (diagVec U).ofLp = 2 * U ^ 2 := by
      rw [diagVec_quadForm_eq_covSum, covSum_def]; norm_num [Q]
    have hqa : (antiDiagVec U).ofLp ⬝ᵥ Q.mulVec (antiDiagVec U).ofLp = 6 * U ^ 2 := by
      rw [antiDiagVec_quadForm_eq]; norm_num [Q]
    have hlt_norm : ‖trueCharFun τ n (antiDiagVec U)‖ < ‖trueCharFun τ n (diagVec U)‖ := by
      rw [norm_trueCharFun_gaussian 0 Q hQ_psd hn, norm_trueCharFun_gaussian 0 Q hQ_psd hn,
        hqd, hqa, Real.exp_lt_exp]
      exact neg_lt_neg (div_lt_div_of_pos_right (by linarith) (by positivity))
    have hlt_inv : (‖trueCharFun τ n (diagVec U)‖)⁻¹ < (‖trueCharFun τ n (antiDiagVec U)‖)⁻¹ :=
      (inv_lt_inv₀ (norm_trueCharFun_pos τ n _) (norm_trueCharFun_pos τ n _)).mpr hlt_norm
    exact lt_of_lt_of_le hlt_inv (le_max_right _ _)
  · intro κ δ hκ hδ γ
    let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
    have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
      simp only [μ₀, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.add_halves 1⟩
    have hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ :=
      ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp))
    have hcf_diag : ∀ V : ℝ, charFun μ₀ (diagVec V) = Complex.exp ((V : ℂ) * Complex.I) :=
      fun V ↦ by
        rw [charFun_apply]; dsimp only [μ₀]
        rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
            ((integrable_dirac (by simp)).smul_measure (by simp)),
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
          show ⟪x₀, diagVec V⟫ = V by rw [real_inner_comm, inner_diagVec]; simp [x₀],
          show ⟪x₁, diagVec V⟫ = V by rw [real_inner_comm, inner_diagVec]; simp [x₁]]
        simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul]
        push_cast; ring
    have hcf_anti : ∀ V : ℝ, charFun μ₀ (antiDiagVec V) = ((Real.cos V : ℝ) : ℂ) := fun V ↦ by
      rw [charFun_apply]; dsimp only [μ₀]
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
          ((integrable_dirac (by simp)).smul_measure (by simp)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        show ⟪x₀, antiDiagVec V⟫ = V by rw [real_inner_comm, inner_antiDiagVec]; simp [x₀],
        show ⟪x₁, antiDiagVec V⟫ = -V by rw [real_inner_comm, inner_antiDiagVec]; simp [x₁]]
      have hcos : Complex.exp ((V : ℂ) * Complex.I) + Complex.exp ((-V : ℝ) * Complex.I) =
          ((2 * Real.cos V : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos]; simp
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul]
      push_cast at hcos ⊢; linear_combination (1 / 2 : ℂ) * hcos
    obtain ⟨k, _, hn2, hk_lt⟩ := exists_pow_four_mul_succ_log_div_lt
      (B := (3 * κ / 4) * (logWeight δ 2)⁻¹)
      (by have := (logWeight_pos δ 2).le; positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    let m : ℕ := 2 ^ (4 * k)
    let n : ℕ := m + m
    have hn_eq : n = 2 ^ (4 * k + 1) := by dsimp only [n, m]; rw [pow_succ']; ring
    have hn2' : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    let Ω := Fin n → Bool
    let μb : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true
    have hμb_prob : IsProbabilityMeasure μb := ⟨by
      simp only [μb, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.add_halves 1⟩
    let μ : Measure Ω := Measure.pi fun _ : Fin n ↦ μb
    let g : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then x₁ else x₀
    let Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ g (ω j)
    have hY_indep : iIndepFun Y μ :=
      (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ g) fun _ ↦ measurable_of_finite _
    have hg_meas : Measurable g := measurable_of_finite g
    have hg_map : μb.map g = μ₀ := by
      dsimp only [μb]
      rw [Measure.map_add _ _ hg_meas, Measure.map_smul _ hg_meas.aemeasurable,
        Measure.map_smul _ hg_meas.aemeasurable, Measure.map_dirac' hg_meas,
        Measure.map_dirac' hg_meas]
      simp [g, μ₀]
    have hY_law : ∀ j : Fin n, HasLaw (Y j) μ₀ μ := fun j ↦
      ⟨(hg_meas.comp (measurable_pi_apply j)).aemeasurable, by
        change Measure.map (g ∘ fun ω : Ω ↦ ω j) μ = μ₀
        rw [← Measure.map_map hg_meas (measurable_pi_apply j),
          (measurePreserving_eval (fun _ : Fin n ↦ μb) j).map_eq, hg_map]⟩
    let U : ℝ := Real.pi / 3
    have hU_pos : 0 < U := by dsimp only [U]; positivity
    have hU_lt2 : U < 2 := by dsimp only [U]; linarith [Real.pi_lt_four]
    have hw_inv_le : (logWeight δ U)⁻¹ ≤ (logWeight δ 2)⁻¹ :=
      inv_anti₀ (logWeight_pos δ 2) (logWeight_antitoneOn hδ.le hU_pos.le (by norm_num) hU_lt2.le)
    have hcos_U : Real.cos U = 1 / 2 := Real.cos_pi_div_three
    have hcf_anti_norm : ‖charFun μ₀ (antiDiagVec U)‖ = 1 / 2 := by
      rw [hcf_anti, Complex.norm_real, hcos_U, Real.norm_of_nonneg (by norm_num)]
    have hcf_diag_norm : ‖charFun μ₀ (diagVec U)‖ = 1 := by
      rw [hcf_diag, Complex.norm_exp_ofReal_mul_I]
    have hthr_le : (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ < 1 / 2 := by
      have h1 : (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
          (3 * κ / 4) * (logWeight δ 2)⁻¹ * Real.sqrt (Real.log n / n) := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw_inv_le (by positivity)) (Real.sqrt_nonneg _)
      exact h1.trans_lt (hn_eq ▸ hk_lt)
    have hlarge_diag : diagVec U ∈ largeLocusDiag κ δ n (charFun μ₀) := by
      rw [mem_largeLocusDiag_iff, mem_diagonalSet_iff]
      exact ⟨⟨U, rfl⟩, by rw [diagVec_apply, hcf_diag_norm]; exact hthr_le.trans (by norm_num)⟩
    have hlarge_anti : antiDiagVec U ∈ largeLocusAntiDiag κ δ n (charFun μ₀) := by
      rw [mem_largeLocusAntiDiag_iff, mem_antiDiagonalSet_iff]
      exact ⟨⟨U, rfl⟩, by rw [antiDiagVec_apply_zero, hcf_anti_norm]; exact hthr_le⟩
    let ωs : Ω := fun j ↦ decide (¬ j.val < m)
    have hemp_diag : ∀ V : ℝ,
        empiricalCharFun2D (fun j ↦ Y j ωs) (diagVec V) = charFun μ₀ (diagVec V) := fun V ↦ by
      rw [empiricalCharFun2D_def, hcf_diag]
      have hpt : ∀ j : Fin n, ⟪diagVec V, Y j ωs⟫ = V := fun j ↦ by
        rw [inner_diagVec]; dsimp only [Y, g]
        cases ωs j <;> simp [x₀, x₁]
      have hsum : (∑ j : Fin n, Complex.exp ((⟪diagVec V, Y j ωs⟫ : ℂ) * Complex.I)) =
          (n : ℂ) * Complex.exp ((V : ℂ) * Complex.I) := by
        simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    have hemp_anti : ∀ V : ℝ,
        empiricalCharFun2D (fun j ↦ Y j ωs) (antiDiagVec V) = charFun μ₀ (antiDiagVec V) :=
      fun V ↦ by
        rw [empiricalCharFun2D_def, hcf_anti]
        have hsplit : (∑ j : Fin n, Complex.exp ((⟪antiDiagVec V, Y j ωs⟫ : ℂ) * Complex.I)) =
            (∑ i : Fin m,
              Complex.exp ((⟪antiDiagVec V, Y (Fin.castAdd m i) ωs⟫ : ℂ) * Complex.I)) +
            (∑ i : Fin m,
              Complex.exp ((⟪antiDiagVec V, Y (Fin.natAdd m i) ωs⟫ : ℂ) * Complex.I)) :=
          Fin.sum_univ_add (fun j : Fin (m + m) ↦
            Complex.exp ((⟪antiDiagVec V, Y j ωs⟫ : ℂ) * Complex.I))
        have hleft : ∀ i : Fin m, ⟪antiDiagVec V, Y (Fin.castAdd m i) ωs⟫ = V := fun i ↦ by
          have hb : ωs (Fin.castAdd m i) = false := by
            dsimp only [ωs]; simp [i.isLt]
          rw [inner_antiDiagVec]; dsimp only [Y, g]; rw [hb]; simp [x₀]
        have hright : ∀ i : Fin m, ⟪antiDiagVec V, Y (Fin.natAdd m i) ωs⟫ = -V := fun i ↦ by
          have hb : ωs (Fin.natAdd m i) = true := by
            dsimp only [ωs]; simp
          rw [inner_antiDiagVec]; dsimp only [Y, g]; rw [hb]; simp [x₁]
        have hsum1 : (∑ i : Fin m,
            Complex.exp ((⟪antiDiagVec V, Y (Fin.castAdd m i) ωs⟫ : ℂ) * Complex.I)) =
            (m : ℂ) * Complex.exp ((V : ℂ) * Complex.I) := by
          simp_rw [hleft, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum2 : (∑ i : Fin m,
            Complex.exp ((⟪antiDiagVec V, Y (Fin.natAdd m i) ωs⟫ : ℂ) * Complex.I)) =
            (m : ℂ) * Complex.exp ((-V : ℝ) * Complex.I) := by
          simp_rw [hright, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hcos : Complex.exp ((V : ℂ) * Complex.I) + Complex.exp ((-V : ℝ) * Complex.I) =
            ((2 * Real.cos V : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos]; simp
        have hn_cast : (n : ℂ) = 2 * (m : ℂ) := by dsimp only [n]; push_cast; ring
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        rw [hsplit, hsum1, hsum2, ← mul_add, hcos, hn_cast, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        field_simp [hm_ne]
    have hωs_favD : ωs ∈ favorableEventDiag κ δ (charFun μ₀) Y := by
      rw [mem_favorableEventDiag_iff]; intro V
      rw [hemp_diag V, sub_self, norm_zero]
      have := (logWeight_pos δ V).le
      have := Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
      positivity
    have hωs_favA : ωs ∈ favorableEventAntiDiag κ δ (charFun μ₀) Y := by
      rw [mem_favorableEventAntiDiag_iff]; intro V
      rw [hemp_anti V, sub_self, norm_zero]
      have := (logWeight_pos δ V).le
      have := Real.log_nonneg (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
      positivity
    have hthr_half : thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ ≤ 1 / 2 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      have hw_pos : 0 < logWeight δ U := logWeight_pos δ U
      have heq : thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ =
          (κ / 2) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ := by
        rw [thresholdKappa_def, Real.sqrt_div hlog_nn]; ring
      have hle_three : (κ / 2) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ ≤
          (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
          (inv_nonneg.mpr hw_pos.le)
      exact heq.trans_le (hle_three.trans hthr_le.le)
    have hωs_lt : (‖truncatedCharFun κ δ (fun k ↦ Y k ωs) (diagVec U)‖)⁻¹ <
        max ((‖truncatedCharFun κ δ (fun k ↦ Y k ωs) (diagVec U)‖)⁻¹)
          ((‖truncatedCharFun κ δ (fun k ↦ Y k ωs) (antiDiagVec U)‖)⁻¹) := by
      have hD_inv : (‖truncatedCharFun κ δ (fun k ↦ Y k ωs) (diagVec U)‖)⁻¹ = 1 := by
        rw [← norm_inv, inv_truncatedCharFun, truncatedInvCharFun_def]
        dsimp only; rw [diagVec_apply, hemp_diag U, hcf_diag_norm,
          ite_eq_left_iff.mpr fun h ↦ absurd (hthr_half.trans (by norm_num)) h,
          norm_inv, hcf_diag_norm, inv_one]
      have hA_inv : (‖truncatedCharFun κ δ (fun k ↦ Y k ωs) (antiDiagVec U)‖)⁻¹ = 2 := by
        rw [← norm_inv, inv_truncatedCharFun, truncatedInvCharFun_def]
        dsimp only; rw [antiDiagVec_apply_zero, hemp_anti U, hcf_anti_norm,
          ite_eq_left_iff.mpr fun h ↦ absurd hthr_half h, norm_inv, hcf_anti_norm]
        norm_num
      rw [hD_inv, hA_inv]; norm_num
    have hμ_ωs : 0 < μ.real {ωs} := by
      have hset : ({ωs} : Set Ω) = Set.univ.pi (fun j ↦ ({ωs j} : Set Bool)) := by
        ext ω
        exact ⟨fun h j _ ↦ by rw [Set.mem_singleton_iff.mp h]; exact Set.mem_singleton _,
          fun h ↦ Set.mem_singleton_iff.mpr
            (funext fun j ↦ Set.mem_singleton_iff.mp (h j (Set.mem_univ j)))⟩
      have hpts_12 : ∀ j : Fin n, μb {ωs j} = 1 / 2 := fun j ↦ by
        dsimp only [μb]; cases ωs j <;> simp [Measure.dirac_apply']
      rw [Measure.real_def, hset, Measure.pi_pi, Finset.prod_congr rfl fun j _ ↦ hpts_12 j,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
      norm_num
    have hsub : {ωs} ⊆ favorableEventDiag κ δ (charFun μ₀) Y ∩
        favorableEventAntiDiag κ δ (charFun μ₀) Y ∩
        {ω | (‖truncatedCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖)⁻¹ <
          max ((‖truncatedCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖)⁻¹)
            ((‖truncatedCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U)‖)⁻¹)} := by
      rintro ω hω; rw [Set.mem_singleton_iff.mp hω]
      exact ⟨⟨hωs_favD, hωs_favA⟩, hωs_lt⟩
    refine ⟨n, U, μ₀, hμ₀_prob, hInt, Ω, inferInstance, μ, inferInstance, Y, hY_indep, hY_law,
      hn2', hU_pos.ne', hlarge_diag, hlarge_anti, hμ_ωs.trans_le (measureReal_mono hsub)⟩

/-- Measurability of `ω ↦ empiricalCharFun2D (fun k ↦ Z k ω) u` for measurable `Z`. -/
theorem measurable_empiricalCharFun2D_at {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} (hZ : ∀ j, Measurable (Z j))
    (u : EuclideanSpace ℝ (Fin 2)) :
    Measurable fun ω ↦ empiricalCharFun2D (fun k ↦ Z k ω) u := by
  have heq : (fun ω ↦ empiricalCharFun2D (fun k ↦ Z k ω) u) = fun ω ↦
      (n : ℂ)⁻¹ * ∑ j : Fin n, Complex.exp ((⟪u, Z j ω⟫ : ℂ) * Complex.I) :=
    funext fun ω ↦ empiricalCharFun2D_def _ _
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_id)).mul continuous_const)).measurable).comp (hZ j)

/-- Measurability of `ω ↦ stochasticError (fun k ↦ Z k ω) φ U` for measurable `Z`. -/
theorem measurable_stochasticError {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} (hZ : ∀ j, Measurable (Z j))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (U : ℝ) :
    Measurable fun ω ↦ stochasticError (fun k ↦ Z k ω) φ U := by
  have heq : (fun ω ↦ stochasticError (fun k ↦ Z k ω) φ U) = fun ω ↦
      (-((n : ℝ) / (2 * U ^ 2))) *
        (Real.log ‖φ (antiDiagVec U) / φ (diagVec U)‖ -
          if empiricalCharFun2D (fun k ↦ Z k ω) (antiDiagVec U) ≠ 0 ∧
              empiricalCharFun2D (fun k ↦ Z k ω) (diagVec U) ≠ 0 then
            Real.log ‖empiricalCharFun2D (fun k ↦ Z k ω) (antiDiagVec U) /
              empiricalCharFun2D (fun k ↦ Z k ω) (diagVec U)‖
          else 0) :=
    funext fun ω ↦ stochasticError_def _ _ _
  rw [heq]
  have hpA := measurable_empiricalCharFun2D_at hZ (antiDiagVec U)
  have hpD := measurable_empiricalCharFun2D_at hZ (diagVec U)
  have hcond : MeasurableSet {ω | empiricalCharFun2D (fun k ↦ Z k ω) (antiDiagVec U) ≠ 0 ∧
      empiricalCharFun2D (fun k ↦ Z k ω) (diagVec U) ≠ 0} :=
    (hpA (measurableSet_singleton 0).compl).inter (hpD (measurableSet_singleton 0).compl)
  refine measurable_const.mul (measurable_const.sub (Measurable.ite hcond ?_ measurable_const))
  exact Real.measurable_log.comp (continuous_norm.measurable.comp (hpA.div hpD))

/-- Repaired Lemma `\label{stochasticerror}` (`L573-600`) on `ℰ ∩ ℰ̃`:
for `2 ≤ n`, `0 < κ`, `U ≠ 0`, and `thresholdKappa κ δ n U * (√n)⁻¹ ≤ min ‖φ u‖ ‖φ ũ‖`,
`∫ ω in ℰ ∩ ℰ̃, |H_n(U)| ∂μ ≤ (κ / 2) U⁻² √(n log n) w(U)⁻¹ max(‖φ u‖⁻¹, ‖φ ũ‖⁻¹)`. -/
theorem lemma_stochasticerror_repaired {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    {κ δ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 2 ≤ n)
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} (hY_law : ∀ j, HasLaw (Y j) μ₀ μ)
    {U : ℝ} (hU : U ≠ 0)
    (hthr : thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ ≤
      min ‖charFun μ₀ (diagVec U)‖ ‖charFun μ₀ (antiDiagVec U)‖) :
    ∫ ω in favorableEventDiag κ δ (charFun μ₀) Y ∩
        favorableEventAntiDiag κ δ (charFun μ₀) Y,
      |stochasticError (fun k ↦ Y k ω) (charFun μ₀) U| ∂μ ≤
      (κ / 2) * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
        max (‖charFun μ₀ (diagVec U)‖⁻¹) (‖charFun μ₀ (antiDiagVec U)‖⁻¹) := by
  have : IsProbabilityMeasure μ₀ := by
    rw [← (hY_law ⟨0, by omega⟩).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hY_law ⟨0, by omega⟩).aemeasurable).mpr
      inferInstance
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ↦ (hY_law j).aemeasurable.mk (Y j)
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ (hY_law j).aemeasurable.measurable_mk
  have hZ_ae : ∀ᵐ ω ∂μ, ∀ j : Fin n, Y j ω = Z j ω :=
    ae_all_iff.mpr fun j ↦ (hY_law j).aemeasurable.ae_eq_mk
  let φ := charFun μ₀
  let S := favorableEventDiag κ δ φ Y ∩ favorableEventAntiDiag κ δ φ Y
  let S_Z := favorableEventDiag κ δ φ Z ∩ favorableEventAntiDiag κ δ φ Z
  have hS_Z_meas : MeasurableSet S_Z :=
    (measurableSet_favorableEventDiag κ δ continuous_charFun hZ_meas).inter
      (measurableSet_favorableEventAntiDiag κ δ continuous_charFun hZ_meas)
  have hS_ae : (S : Set Ω) =ᵐ[μ] S_Z := by
    refine hZ_ae.mono fun ω hω ↦ ?_
    have hfun : (fun k ↦ Y k ω) = (fun k ↦ Z k ω) := funext hω
    simp [S, S_Z, mem_favorableEventDiag_iff, mem_favorableEventAntiDiag_iff, hfun]
  have hf_ae : (fun ω ↦ |stochasticError (fun k ↦ Y k ω) φ U|) =ᵐ[μ.restrict S_Z]
      fun ω ↦ |stochasticError (fun k ↦ Z k ω) φ U| :=
    ae_restrict_of_ae (hZ_ae.mono fun ω hω ↦ by simp [funext hω])
  let B : ℝ := (κ / 2) * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
    max (‖φ (diagVec U)‖⁻¹) (‖φ (antiDiagVec U)‖⁻¹)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; have := zpow_neg_two_nonneg U; have := (logWeight_pos δ U).le; positivity
  have hZ_int : IntegrableOn (fun ω ↦ |stochasticError (fun k ↦ Z k ω) φ U|) S_Z μ := by
    have : IsFiniteMeasure (μ.restrict S_Z) := inferInstance
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp
        (measurable_stochasticError hZ_meas φ U)).aestronglyMeasurable) B ?_
    refine (ae_restrict_mem hS_Z_meas).mono fun ω hω ↦ ?_
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (stochasticError_abs_le_on_favorable hκ hn hω hU hthr).2.2.2
  have h_res_eq : μ.restrict S = μ.restrict S_Z := Measure.restrict_congr_set hS_ae
  calc ∫ ω in S, |stochasticError (fun k ↦ Y k ω) φ U| ∂μ
      = ∫ ω in S_Z, |stochasticError (fun k ↦ Y k ω) φ U| ∂μ := by rw [h_res_eq]
    _ = ∫ ω in S_Z, |stochasticError (fun k ↦ Z k ω) φ U| ∂μ := integral_congr_ae hf_ae
    _ ≤ ∫ _ in S_Z, B ∂μ := by
          refine setIntegral_mono_on hZ_int (integrableOn_const (hs := (measure_lt_top μ S_Z).ne))
            hS_Z_meas fun ω hω ↦ (stochasticError_abs_le_on_favorable hκ hn hω hU hthr).2.2.2
    _ = μ.real S_Z * B := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right measureReal_le_one hB_nn
    _ = B := one_mul B

end Papers.arxiv_2011_12697
