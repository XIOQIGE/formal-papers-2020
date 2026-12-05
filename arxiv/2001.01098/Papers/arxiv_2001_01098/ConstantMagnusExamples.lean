module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2001_01098.MagnusRecursion

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2001_01098.MatrixItoFormula
import Papers.arxiv_2001_01098.OneDimItoIBP
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Constant-Coefficient Stochastic Magnus Expansion Examples (`q = 1`)

Formalization of the constant-coefficient explicit stochastic Magnus expansion examples from
Kamm, Pagliarani, and Pascucci, *On the stochastic Magnus expansion and its application to SPDEs*
(`arXiv:2001.01098v5`), under standard Lean axioms:

1. **Constant `A₀`, zero drift `B ≡ 0` (`q = 1`)**:
   `constZeroDriftSol_ae_integral_eq`, `magnusTerm_constZeroDrift_one`,
   `magnusTerm_constZeroDrift_two`, `magnusTerm_constZeroDrift_of_ge_three`.
2. **Constant `A₀` and `B₀` (`\label{sec:ABconstant}`, `\label{eq:ab_const_y3}`)**:
   `magnusTerm_constAB_one`, `magnusTerm_constAB_two`, `magnusTerm_constAB_three`.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  - Example (lines 1567–1577): `constZeroDriftSol_ae_integral_eq`,
    `magnusTerm_constZeroDrift_one`, `magnusTerm_constZeroDrift_two`,
    `magnusTerm_constZeroDrift_of_ge_three`.
  - Section 3.1 (`\label{sec:ABconstant}`, `\label{eq:ab_const_y3}`):
    `magnusTerm_constAB_one`, `magnusTerm_constAB_two`, `magnusTerm_constAB_three`.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-! ### 1. Constant-Coefficient Bivariate Magnus Terms (`q = 1`) -/

section ConstantBivTerms

private lemma ae_magnusBivTerm_one_zero_const {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T (fun _ _ _ ↦ A₀) B 1 0 t ω = (W 0 t ω) • A₀ := by
  have := hW.isProbabilityMeasure
  let hW0 := hW.coord_isFilteredPreBrownianReal 0
  have hA : ∀ j : Fin 1, IsBoundedProgMatrixProcess ℱ P T (fun _ _ ↦ A₀) :=
    fun _ ↦ isBoundedProgMatrixProcess_const T A₀
  have hB0 : IsBoundedProgMatrixProcess ℱ P T (0 : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :=
    isBoundedProgMatrixProcess_const T 0
  have hσ_lbi (a b : Fin d) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ (if s ≤ T then progToPredMatrix ℱ (fun _ _ ↦ A₀) s ω else 0) a b) := by
    simpa [magnusSigmaProc_def, magnusSigmaAlg_one_zero] using
      locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB0 1 0 0 a b
  have hM := ae_matLocalItoIntegral_smul_const_on_Iic hW hc T
    (σ := fun _ s ω ↦ if s ≤ T then progToPredMatrix ℱ (fun _ _ ↦ A₀) s ω else 0) hσ_lbi
    (f := (1 : ℝ≥0 → Ω → ℝ))
    ((locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr stronglyMeasurable_const) A₀
    (.of_forall fun ω ↦ by
      filter_upwards [(progToPredMatrix_const_ae (ℱ := ℱ) A₀ ω).filter_mono
          (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Iic] with s hs hst
      simp [Set.mem_Iic.mp hst, hs])
  filter_upwards [hM, hW0.localItoIntegral_one_indist (hc 0)] with ω hMω h1 t ht
  rw [magnusBivTerm_one_zero_eq, hMω t ht, h1 t]

private lemma ae_magnusBivTerm_zero_one_const {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A : Fin 1 → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (B₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T A (fun _ _ ↦ B₀) 0 1 t ω = (t : ℝ) • B₀ := by
  filter_upwards [magnusBivTerm_zero_one_ae hW hc T A (fun _ _ ↦ B₀)] with ω hω t ht
  rw [hω t ht]; ext a b
  rw [matTimeIntegral_apply, setIntegral_Iic_const, Matrix.smul_apply, smul_eq_mul]

private lemma ae_magnusBivTerm_zero_two_const {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A : Fin 1 → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (B₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T A (fun _ _ ↦ B₀) 0 2 t ω = 0 := by
  filter_upwards [magnusBivTerm_zero_two_ae hW hc T A (fun _ _ ↦ B₀),
    ae_magnusBivTerm_zero_one_const hW hc T A B₀] with ω h02 h01 t ht
  rw [h02 t ht, matTimeIntegral_congr_ae (M₂ := 0) ((ae_restrict_mem measurableSet_Iic).mono
    fun s hs ↦ by rw [h01 s (hs.trans ht), matComm_smul_right, matComm_self, smul_zero]; rfl),
    matTimeIntegral_zero, smul_zero]

private lemma ae_magnusBivTerm_two_zero_const {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsBoundedProgMatrixProcess ℱ P T B) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      magnusBivTerm hW T (fun _ _ _ ↦ A₀) B 2 0 t ω = (-(2⁻¹ : ℝ) * (t : ℝ)) • (A₀ ^ 2) := by
  have := hW.isProbabilityMeasure
  have hA : ∀ j : Fin 1, IsBoundedProgMatrixProcess ℱ P T (fun _ _ ↦ A₀) :=
    fun _ ↦ isBoundedProgMatrixProcess_const T A₀
  have hM0 := ae_matLocalItoIntegral_zero_on_Iic hW hc T
    (locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB 2 0 0) (by
      filter_upwards [ae_magnusBivTerm_one_zero_const hW hc T A₀ B,
        ae_continuous_magnusBivTerm hW hc T hA hB 1 0] with ω h10 hc10
      filter_upwards [(progToPredMatrix_const_ae (ℱ := ℱ) A₀ ω).filter_mono
          (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Iic] with s hAs hs
      rw [magnusSigmaProc_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h,
        magnusSigmaAlg_two_zero_eq, hAs, predictableLeftSample_eq_of_continuous hc10 s,
        h10 s hs, matComm_smul_left, matComm_self, smul_zero, smul_zero])
  filter_upwards [hM0] with ω hMω t ht
  rw [magnusBivTerm_eq hW T (fun _ _ _ ↦ A₀) B (by omega),
    magnusBivTerm_eq_on_Iic hW T (fun _ _ _ ↦ A₀) B 2 0 ht, hMω t ht, add_zero]
  have hμ : (fun s : ℝ≥0 ↦ magnusMuAlg
      (fun j' k' ↦ magnusBivTerm hW T (fun _ _ _ ↦ A₀) B j' k' s ω)
      (fun _ : Fin 1 ↦ A₀) (B s ω) 2 0) = fun _ ↦ -(2⁻¹ : ℝ) • (A₀ ^ 2) := by
    funext s; rw [magnusMuAlg_def]
    simp [magnusSOpPt_zero, bernoulli_zero, magnusQAlg_two_zero_eq]
  rw [hμ]; ext a b
  rw [matTimeIntegral_apply, Matrix.smul_apply, smul_eq_mul, setIntegral_Iic_const]
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

private lemma ae_magnusBivTerm_one_one_const {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A₀ B₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) 1 1 t ω =
      ((2⁻¹ : ℝ) * (t : ℝ) * W 0 t ω - ∫ s in Iic t, W 0 s ω ∂nnvolume) • matComm A₀ B₀ := by
  have := hW.isProbabilityMeasure
  let hW0 := hW.coord_isFilteredPreBrownianReal 0
  have hA : ∀ j : Fin 1, IsBoundedProgMatrixProcess ℱ P T (fun _ _ ↦ A₀) :=
    fun _ ↦ isBoundedProgMatrixProcess_const T A₀
  have hB : IsBoundedProgMatrixProcess ℱ P T (fun _ _ ↦ B₀) :=
    isBoundedProgMatrixProcess_const T B₀
  have hf_t : LocallyBrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ (2⁻¹ : ℝ) * (s : ℝ)) :=
    locallyBrownianIntegrable_of_ae_continuous
      (isStronglyPredictable_deterministic_of_continuous
        (continuous_const.mul NNReal.continuous_coe))
      (.of_forall fun _ ↦ continuous_const.mul NNReal.continuous_coe)
  have hM11 := ae_matLocalItoIntegral_smul_const_on_Iic hW hc T
    (locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB 1 1 0) hf_t (matComm A₀ B₀) (by
      filter_upwards [ae_magnusBivTerm_zero_one_const hW hc T (fun _ _ _ ↦ A₀) B₀,
        ae_continuous_magnusBivTerm hW hc T hA hB 0 1] with ω h01 hc01
      filter_upwards [(progToPredMatrix_const_ae (ℱ := ℱ) A₀ ω).filter_mono
          (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Iic] with s hAs hs
      rw [magnusSigmaProc_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h,
        magnusSigmaAlg_one_one_eq, hAs, predictableLeftSample_eq_of_continuous hc01 s,
        h01 s hs, matComm_smul_left, matComm_anticomm B₀ A₀, smul_neg, smul_neg, neg_smul,
        neg_neg, smul_smul])
  have hmul := hW0.localItoIntegral_const_mul_indist (hc 0) (2⁻¹ : ℝ)
    (locallyBrownianIntegrable_of_ae_continuous
      (isStronglyPredictable_deterministic_of_continuous NNReal.continuous_coe)
      (.of_forall fun _ ↦ NNReal.continuous_coe))
  filter_upwards [ae_magnusBivTerm_one_zero_const hW hc T A₀ (fun _ _ ↦ B₀), hM11, hmul,
    ito_t_dW_eq hW0 (hc 0)] with ω h10 hM11ω hmulω hitω t ht
  rw [magnusBivTerm_eq hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) (by omega),
    magnusBivTerm_eq_on_Iic hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) 1 1 ht,
    hM11ω t ht, hmulω t, hitω t]
  have hμ : matTimeIntegral (fun s ↦ magnusMuAlg
      (fun j' k' ↦ magnusBivTerm hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) j' k' s ω)
      (fun _ : Fin 1 ↦ A₀) B₀ 1 1) t =
      (-(2⁻¹ : ℝ) * ∫ s in Iic t, W 0 s ω ∂nnvolume) • matComm A₀ B₀ := by
    rw [matTimeIntegral_congr_ae (M₂ := fun s ↦ (-(2⁻¹ : ℝ) * W 0 s ω) • matComm A₀ B₀)
        ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
          rw [magnusMuAlg_def]
          simp only [one_ne_zero, ↓reduceIte, Nat.reduceAdd, tsub_self, Finset.sum_range_succ,
            Finset.range_one, Finset.sum_singleton, bernoulli_zero, Rat.cast_one,
            Nat.factorial_zero, Nat.cast_one, ne_eq, not_false_eq_true, div_self, magnusSOpPt_zero,
            and_true, smul_zero, bernoulli_one, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat,
            Nat.factorial_one, div_one, magnusSOpPt_one_zero_eq, h10 s (hs.trans ht), Fin.isValue,
            matComm_smul_left, smul_smul, zero_add, Order.lt_two_iff, Std.le_refl, sub_zero,
            neg_mul, neg_smul]
          rw [← neg_smul]; congr 1; ring)]
    ext a b
    simp only [matTimeIntegral_apply, Matrix.smul_apply, smul_eq_mul, integral_mul_const,
      integral_const_mul]
  rw [hμ, ← add_smul]; congr 1; ring

end ConstantBivTerms

/-! ### 2. Example: Constant `A₀`, `B ≡ 0`, `q = 1` -/

section ConstZeroDriftExample

private lemma adPow_eq_zero_of_matComm_zero {d : ℕ} {A M : Matrix (Fin d) (Fin d) ℝ}
    (h : matComm A M = 0) : ∀ k : ℕ, adPow ℝ A (k + 1) M = 0
  | 0 => by simp [adPow_succ, adPow_zero, adOp_apply, h]
  | k + 1 => by
      rw [adPow_succ, ContinuousLinearMap.comp_apply, adPow_eq_zero_of_matComm_zero h k, map_zero]

private lemma dExpOp_eq_of_matComm_zero {d : ℕ} {A M : Matrix (Fin d) (Fin d) ℝ}
    (h : matComm A M = 0) : dExpOp ℝ A M = M := by
  rw [dExpOp_apply_eq_tsum, tsum_eq_single 0]
  · simp [adPow_zero]
  · intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Nat.succ_eq_add_one, adPow_eq_zero_of_matComm_zero h m, smul_zero]

private lemma expAd_eq_of_matComm_zero {d : ℕ} {A M : Matrix (Fin d) (Fin d) ℝ}
    (h : matComm A M = 0) : expAd ℝ A M = M := by
  rw [expAd_apply_eq_tsum, tsum_eq_single 0]
  · simp [adPow_zero]
  · intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Nat.succ_eq_add_one, adPow_eq_zero_of_matComm_zero h m, smul_zero]

private lemma ddExpOp_self_eq_sq_of_matComm_zero {d : ℕ} {A M : Matrix (Fin d) (Fin d) ℝ}
    (h : matComm A M = 0) : ddExpOp ℝ A M M = M ^ 2 := by
  rw [ddExpOp_apply, dExpOp_eq_of_matComm_zero h]
  have hzero : ∀ τ : ℝ, τ • matComm (dExpOp ℝ (τ • A) M) (expAd ℝ (τ • A) M) = 0 := fun τ ↦ by
    have hτ : matComm (τ • A) M = 0 := by rw [matComm_smul_left, h, smul_zero]
    rw [dExpOp_eq_of_matComm_zero hτ, expAd_eq_of_matComm_zero hτ, matComm_self, smul_zero]
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℝ))
      fun τ _ ↦ by simpa using hzero τ,
    intervalIntegral.integral_zero, add_zero, sq]

/-- Explicit closed-form SDE integral equation for the constant-coefficient zero-drift linear SDE
`dX_t = A₀ X_t dW_t`, `X_0 = I_d`: `X_t = exp((-(1/2) t) • A₀² + W_t • A₀)`. -/
theorem constZeroDriftSol_ae_integral_eq {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    let X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ :=
      fun t ω ↦ NormedSpace.exp ((-(2⁻¹ : ℝ) * (t : ℝ)) • (A₀ ^ 2) + (W 0 t ω) • A₀)
    (∀ t ≤ T, Measurable[ℱ t] (X t)) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = 1 + matLocalItoIntegral hW
        (fun _ s ω' ↦ if s ≤ T then progToPredMatrix ℱ (fun _ _ ↦ A₀) s ω' *
          predictableLeftSample (fun u ω'' ↦ X (min u T) ω'') s ω' else 0) t ω) := by
  intro X
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  have := hW.isProbabilityMeasure
  let hW0 := hW.coord_isFilteredPreBrownianReal 0
  let Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun t ω ↦ (-(2⁻¹ : ℝ) * (t : ℝ)) • (A₀ ^ 2) + (W 0 t ω) • A₀
  have hY_ad : Adapted ℱ Y := fun t ↦ measurable_const.add ((hW0.adapted t).smul_const A₀)
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) :=
    (hc 0).mono fun _ hcω ↦
      ((continuous_const.mul NNReal.continuous_coe).smul continuous_const).add
        (hcω.smul continuous_const)
  have hσ_lbi (j : Fin 1) (a b : Fin d) :
      LocallyBrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ A₀ a b) :=
    (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr stronglyMeasurable_const
  have hμ_int : ∀ᵐ ω ∂P, IntegrableOn (fun _ : ℝ≥0 ↦ -(2⁻¹ : ℝ) • (A₀ ^ 2)) (Iic T) nnvolume :=
    .of_forall fun _ ↦
      integrableOn_const (hs := by rw [TauCeti.nnvolume_Iic]; exact ENNReal.coe_ne_top)
  have hY_semi : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = Y 0 ω + matTimeIntegral (fun _ ↦ -(2⁻¹ : ℝ) • (A₀ ^ 2)) t +
        matLocalItoIntegral hW (fun _ _ _ ↦ A₀) t ω := by
    have hM := ae_matLocalItoIntegral_smul_const_on_Iic hW hc T (σ := fun _ _ _ ↦ A₀)
      (fun a b ↦ hσ_lbi 0 a b) (f := (1 : ℝ≥0 → Ω → ℝ))
      ((locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr stronglyMeasurable_const)
      A₀ (.of_forall fun _ ↦ .of_forall fun _ ↦ by simp)
    filter_upwards [hM, hW0.localItoIntegral_one_indist (hc 0), hW0.eval_zero_ae_eq_zero]
      with ω hMω h1 h0 t ht
    rw [hMω t ht, h1 t]
    have htime : matTimeIntegral (fun _ : ℝ≥0 ↦ -(2⁻¹ : ℝ) • (A₀ ^ 2)) t =
        (-(2⁻¹ : ℝ) * (t : ℝ)) • (A₀ ^ 2) := by
      ext a b; rw [matTimeIntegral_apply, setIntegral_Iic_const]
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [htime]; simp only [Y, NNReal.coe_zero, mul_zero, zero_smul, h0, zero_add]
  have hcomm_A (s : ℝ≥0) (ω : Ω) : matComm (Y s ω) A₀ = 0 := by
    simp only [Y, matComm_def, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, sq, mul_assoc,
      sub_self]
  have hcomm_A2 (s : ℝ≥0) (ω : Ω) : matComm (Y s ω) (-(2⁻¹ : ℝ) • A₀ ^ 2) = 0 := by
    rw [matComm_smul_right, show matComm (Y s ω) (A₀ ^ 2) = 0 by
      simp only [Y, matComm_def, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, sq, mul_assoc,
        sub_self], smul_zero]
  have hexp_cont : Continuous (NormedSpace.exp : Matrix (Fin d) (Fin d) ℝ → _) :=
    (NormedSpace.contDiff_exp (k := 1) ℝ).continuous
  refine ⟨fun t _ ↦ hexp_cont.measurable.comp (hY_ad t),
    hY_cont.mono fun _ hcω ↦ (hexp_cont.comp hcω).continuousOn, ?_⟩
  let σ₁ : Fin 1 → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun _ s ω' ↦ dExpOp ℝ (predictableLeftSample Y s ω') A₀ *
      NormedSpace.exp (predictableLeftSample Y s ω')
  let σ₂ : Fin 1 → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun _ s ω' ↦
    if s ≤ T then progToPredMatrix ℱ (fun _ _ ↦ A₀) s ω' *
      predictableLeftSample (fun u ω'' ↦ X (min u T) ω'') s ω' else 0
  have hσ₁_lbi (a b : Fin d) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ₁ 0 s ω a b) := by
    have hσ₁_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ₁ 0 s ω a b) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (((continuous_apply b).comp (continuous_apply a)).comp
        ((continuous_dExpOp_comp continuous_id continuous_const).mul
          hexp_cont)).comp_stronglyMeasurable
        (isStronglyPredictable_predictableLeftSample fun t ↦ (hY_ad t).stronglyMeasurable)
    refine locallyBrownianIntegrable_of_ae_continuous hσ₁_pred (hY_cont.mono fun ω hcω ↦ ?_)
    rw [show (fun s ↦ σ₁ 0 s ω a b) =
        fun s ↦ (dExpOp ℝ (Y s ω) A₀ * NormedSpace.exp (Y s ω)) a b from
      funext fun s ↦ by simp only [σ₁, predictableLeftSample_eq_of_continuous hcω s]]
    exact ((continuous_apply b).comp (continuous_apply a)).comp
      ((continuous_dExpOp_comp hcω continuous_const).mul (hexp_cont.comp hcω))
  have hσ₂_lbi (a b : Fin d) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ₂ 0 s ω a b) := by
    have hAp := isStronglyPredictable_progToPredMatrix (ℱ := ℱ) (M := fun _ _ ↦ A₀)
      (fun _ ↦ measurable_const)
    have hXp := isStronglyPredictable_predictableLeftSample
      (X := fun u ω' ↦ X (min u T) ω') fun t ↦
      (hexp_cont.measurable.comp ((hY_ad (min t T)).mono (ℱ.mono (min_le_left t T))
        le_rfl)).stronglyMeasurable
    have hpred : IsStronglyPredictable ℱ (fun s ω ↦ σ₂ 0 s ω a b) := by
      have heq : (fun s ω ↦ σ₂ 0 s ω a b) = fun s ω ↦ if s ≤ T then
          (progToPredMatrix ℱ (fun _ _ ↦ A₀) s ω *
            predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω) a b else 0 := by
        ext s ω; simp only [σ₂]; split_ifs <;> rfl
      have hmul_pred : IsStronglyPredictable ℱ (fun s ω ↦
          (progToPredMatrix ℱ (fun _ _ ↦ A₀) s ω *
            predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω) a b) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact ((continuous_apply b).comp (continuous_apply a)).comp_stronglyMeasurable (hAp.mul hXp)
      rw [heq]; exact isStronglyPredictable_ite_le_Iic T hmul_pred
    refine ⟨hpred, ?_⟩
    filter_upwards [hY_cont] with ω hcω S
    have : IsFiniteMeasure ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
      rw [comap_volume_restrict_Ioc_eq_nnvolume S, ← nnvolume_restrict_Iic_eq_Ioc]
      exact isFiniteMeasure_nnvolume_restrict_Iic S
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((continuous_const (y := A₀)).mul (hexp_cont.comp hcω)).continuousOn (s := Icc 0 T))
    refine (memLp_top_of_bound (((hpred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (max K 0) ?_).mono_exponent
      le_top
    rw [comap_volume_restrict_Ioc_eq_nnvolume S]
    filter_upwards [(progToPredMatrix_const_ae (ℱ := ℱ) A₀ ω).filter_mono
      (ae_mono Measure.restrict_le_self)] with s hAs
    by_cases hs : s ≤ T
    · simp only [Function.comp_apply, Function.uncurry, id_eq, σ₂, hs, ↓reduceIte, hAs]
      have hXc : Continuous (fun u ↦ X (min u T) ω) :=
        hexp_cont.comp (hcω.comp (continuous_id.min continuous_const))
      rw [predictableLeftSample_eq_of_continuous hXc s]
      dsimp only [X]
      rw [min_eq_left hs]
      exact (Matrix.norm_apply_le_l2_opNorm _ a b).trans
        ((hK s ⟨zero_le, hs⟩).trans (le_max_left K 0))
    · simp only [Function.comp_apply, Function.uncurry, id_eq, σ₂, hs, ↓reduceIte,
        Matrix.zero_apply, norm_zero, le_max_right]
  have hM_eq (a b : Fin d) := ae_localItoIntegral_eq_on_Iic hW0 (hc 0) T (hσ₁_lbi a b)
    (hσ₂_lbi a b) (by
      filter_upwards [hY_cont] with ω hcω
      filter_upwards [(progToPredMatrix_const_ae (ℱ := ℱ) A₀ ω).filter_mono
          (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Iic] with s hAs hs
      have hsT : s ≤ T := Set.mem_Iic.mp hs
      have hXc : Continuous (fun u ↦ X (min u T) ω) :=
        hexp_cont.comp (hcω.comp (continuous_id.min continuous_const))
      simp only [σ₁, σ₂, hsT, ↓reduceIte, hAs, predictableLeftSample_eq_of_continuous hcω s,
        predictableLeftSample_eq_of_continuous hXc s, dExpOp_eq_of_matComm_zero (hcomm_A s ω)]
      dsimp only [X]; rw [min_eq_left hsT])
  filter_upwards [ito_formula_exp_matrix hW hc (T := T) hY_ad hY_cont hσ_lbi hμ_int hY_semi,
    hW0.eval_zero_ae_eq_zero,
    ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦ hM_eq a b]
    with ω hitoω h0 hMω t ht
  have hres := hitoω t ht
  have hdrift0 : matTimeIntegral (fun s ↦ (dExpOp ℝ (Y s ω) (-(2⁻¹ : ℝ) • A₀ ^ 2) +
      (2⁻¹ : ℝ) • ∑ _ : Fin 1, ddExpOp ℝ (Y s ω) A₀ A₀) * NormedSpace.exp (Y s ω)) t = 0 := by
    rw [show (fun s ↦ (dExpOp ℝ (Y s ω) (-(2⁻¹ : ℝ) • A₀ ^ 2) +
        (2⁻¹ : ℝ) • ∑ _ : Fin 1, ddExpOp ℝ (Y s ω) A₀ A₀) * NormedSpace.exp (Y s ω)) = 0 by
      ext s a b
      rw [Fin.sum_univ_one, dExpOp_eq_of_matComm_zero (hcomm_A2 s ω),
        ddExpOp_self_eq_sq_of_matComm_zero (hcomm_A s ω), neg_smul, neg_add_cancel, zero_mul]; rfl,
      matTimeIntegral_zero]
  rw [show NormedSpace.exp (Y 0 ω) = 1 by simp [Y, h0], hdrift0, zero_add] at hres
  have hMmat : matLocalItoIntegral hW σ₁ t ω = matLocalItoIntegral hW σ₂ t ω := by
    ext a b; simp only [matLocalItoIntegral_apply, multiLocalItoIntegral_apply, Fin.sum_univ_one]
    exact hMω a b t ht
  rw [← hMmat]; exact eq_add_of_sub_eq' hres

/-- Order-1 stochastic Magnus term for constant `A₀`, `B ≡ 0`, `q = 1`: `Y^{(1)}_t = W_t • A₀`. -/
theorem magnusTerm_constZeroDrift_one {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, magnusTerm hW T (fun _ _ _ ↦ A₀) 0 1 t ω = (W 0 t ω) • A₀ := by
  have := hW.isProbabilityMeasure
  filter_upwards [ae_magnusTerm_eq_biv_zero_of_B_zero hW hc T
      (fun _ ↦ isBoundedProgMatrixProcess_const T A₀) 1,
    ae_magnusBivTerm_one_zero_const hW hc T A₀ 0] with ω h1 h2 t ht
  rw [h1 t ht, h2 t ht]

/-- Order-2 stochastic Magnus term for constant `A₀`, `B ≡ 0`, `q = 1`:
`Y^{(2)}_t = (-(1/2) t) • A₀²`. -/
theorem magnusTerm_constZeroDrift_two {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      magnusTerm hW T (fun _ _ _ ↦ A₀) 0 2 t ω = (-(2⁻¹ : ℝ) * (t : ℝ)) • (A₀ ^ 2) := by
  have := hW.isProbabilityMeasure
  filter_upwards [ae_magnusTerm_eq_biv_zero_of_B_zero hW hc T
      (fun _ ↦ isBoundedProgMatrixProcess_const T A₀) 2,
    ae_magnusBivTerm_two_zero_const hW hc T A₀ (B := 0) (isBoundedProgMatrixProcess_const T 0)]
    with ω h1 h2 t ht
  rw [h1 t ht, h2 t ht]

private lemma magnusSOpPt_eq_zero_of_commute {d : ℕ} {Y : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ}
    {p₁ : ℕ} (hp₁ : 1 ≤ p₁) {M : Matrix (Fin d) (Fin d) ℝ}
    (hcomm : ∀ j, 1 ≤ j → j ≤ p₁ → matComm (Y j 0) M = 0) (i : ℕ) :
    magnusSOpPt Y p₁ 0 i M = 0 := by
  induction i generalizing p₁ with
  | zero => simp [magnusSOpPt_zero, show p₁ ≠ 0 by omega]
  | succ i ih =>
    rw [magnusSOpPt_succ]
    refine Finset.sum_eq_zero fun j₁ hj₁ ↦ Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_range] at hj₁ hk₁
    obtain rfl : k₁ = 0 := by omega
    split_ifs with h0
    · rfl
    · by_cases hrem : 1 ≤ p₁ - j₁
      · rw [ih hrem (fun j h1 h2 ↦ hcomm j h1 (by omega)), map_zero]
      · rw [show p₁ - j₁ = 0 by omega]
        cases i with
        | zero => simp [magnusSOpPt_zero, adOp_apply, hcomm j₁ (by omega) (by omega)]
        | succ m => rw [magnusSOpPt_eq_zero_of_lt Y (by omega), map_zero]

/-- All order `n ≥ 3` stochastic Magnus terms vanish for constant `A₀`, `B ≡ 0`, `q = 1`. -/
theorem magnusTerm_constZeroDrift_of_ge_three {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ n ≥ 3, ∀ᵐ ω ∂P, ∀ t ≤ T, magnusTerm hW T (fun _ _ _ ↦ A₀) 0 n t ω = 0 := by
  have := hW.isProbabilityMeasure
  have hA : ∀ j : Fin 1, IsBoundedProgMatrixProcess ℱ P T (fun _ _ ↦ A₀) :=
    fun _ ↦ isBoundedProgMatrixProcess_const T A₀
  have hB0 : IsBoundedProgMatrixProcess ℱ P T (0 : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :=
    isBoundedProgMatrixProcess_const T 0
  have hbiv : ∀ n ≥ 3, ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T (fun _ _ _ ↦ A₀) 0 n 0 t ω = 0 := by
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro hn
      have hcomm : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ j, 1 ≤ j → j < n →
          matComm (magnusBivTerm hW T (fun _ _ _ ↦ A₀) 0 j 0 s ω) A₀ = 0 ∧
            matComm (magnusBivTerm hW T (fun _ _ _ ↦ A₀) 0 j 0 s ω) (A₀ ^ 2) = 0 := by
        filter_upwards [ae_magnusBivTerm_one_zero_const hW hc T A₀ 0,
          ae_magnusBivTerm_two_zero_const hW hc T A₀ (B := 0) hB0,
          ae_all_iff.mpr fun j : ℕ ↦ ae_all_iff.mpr fun hj3 : 3 ≤ j ↦
            ae_all_iff.mpr fun hjn : j < n ↦ ih j hjn hj3] with ω h1 h2 hih s hs j hj1 hjn
        by_cases hj1' : j = 1
        · subst hj1'; rw [h1 s hs]
          exact ⟨by simp [matComm_smul_left], by simp [matComm_def, sq, mul_assoc]⟩
        · by_cases hj2' : j = 2
          · subst hj2'; rw [h2 s hs]
            exact ⟨by simp [matComm_def, sq, mul_assoc], by simp [matComm_def, sq, mul_assoc]⟩
          · rw [hih j (by omega) hjn s hs]; simp
      have hσ0 := ae_matLocalItoIntegral_zero_on_Iic hW hc T
        (locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB0 n 0 0) (by
          filter_upwards [hcomm, ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦
            ae_continuous_magnusBivTerm hW hc T hA hB0 j k] with ω hcω hcont
          filter_upwards [(progToPredMatrix_const_ae (ℱ := ℱ) A₀ ω).filter_mono
              (ae_mono Measure.restrict_le_self),
            ae_restrict_mem measurableSet_Iic] with s hAs hs
          rw [magnusSigmaProc_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h,
            magnusSigmaAlg_of_pos _ _ (by omega : 0 < n) 0 0, hAs]
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [magnusSOpPt_eq_zero_of_commute (by omega) (fun j h1 h2 ↦ by
              rw [predictableLeftSample_eq_of_continuous (hcont j 0) s]
              exact (hcω s hs j h1 (by omega)).1) i, smul_zero])
      filter_upwards [hcomm, hσ0] with ω hcω hMω t ht
      rw [magnusBivTerm_eq hW T (fun _ _ _ ↦ A₀) 0 (by omega),
        magnusBivTerm_eq_on_Iic hW T (fun _ _ _ ↦ A₀) 0 n 0 ht, hMω t ht, add_zero,
        matTimeIntegral_congr_ae (M₂ := 0) ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ ?_),
        matTimeIntegral_zero]
      have hsT : s ≤ T := hs.trans ht
      rw [magnusMuAlg_def]; dsimp only [Pi.zero_apply]
      simp only [↓reduceIte, show ¬ (n < 2) by omega, Fin.sum_univ_one, zero_sub, neg_eq_zero]
      rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [Finset.sum_eq_zero fun q₁ hq₁ ↦ ?_, smul_zero]
        rw [Finset.mem_Icc] at hq₁
        by_cases hq2 : q₁ = 2
        · subst hq2
          rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one, Nat.sub_zero,
            magnusQAlg_two_zero_eq]
          exact magnusSOpPt_eq_zero_of_commute (by omega)
            (fun j h1 h2 ↦ (hcω s hsT j h1 (by omega)).2) i
        · rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one, Nat.sub_zero]
          have hQ0 : magnusQAlg (fun j' k' ↦ magnusBivTerm hW T (fun _ _ _ ↦ A₀) 0 j' k' s ω)
              (fun _ : Fin 1 ↦ A₀) q₁ 0 0 = 0 := by
            rw [magnusQAlg_def]
            refine Finset.sum_eq_zero fun i₁ hi₁ ↦ Finset.sum_eq_zero fun i₂ hi₂ ↦
              Finset.sum_eq_zero fun h₁ hh₁ ↦ Finset.sum_eq_zero fun h₂ hh₂ ↦
                Finset.sum_eq_zero fun p₁ hp₁ ↦ Finset.sum_eq_zero fun p₂ hp₂ ↦
                  Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
            rw [Finset.mem_Icc] at hi₁ hh₁; rw [Finset.mem_range] at hi₂ hh₂ hp₁ hp₂
            obtain ⟨rfl, rfl, rfl⟩ : i₂ = 0 ∧ h₂ = 0 ∧ p₂ = 0 := ⟨by omega, by omega, by omega⟩
            have hsig0 (c : ℕ) (hc2 : 2 ≤ c) (hcn : c ≤ q₁) :
                magnusSigmaAlg (fun j' k' ↦ magnusBivTerm hW T (fun _ _ _ ↦ A₀) 0 j' k' s ω)
                  (fun _ : Fin 1 ↦ A₀) c 0 0 = 0 := by
              rw [magnusSigmaAlg_of_pos _ _ (by omega) 0 0]
              exact Finset.sum_eq_zero fun r _ ↦ by
                rw [magnusSOpPt_eq_zero_of_commute (by omega)
                  (fun j h1 h2 ↦ (hcω s hsT j h1 (by omega)).1) r, smul_zero]
            by_cases hh1 : 2 ≤ h₁
            · rw [hsig0 h₁ hh1 (by omega)]; simp
            · by_cases hi1h1 : 2 ≤ i₁ - h₁
              · rw [hsig0 (i₁ - h₁) hi1h1 (by omega)]; simp
              · have hh1' : h₁ = 1 := by omega
                subst hh1'
                rw [show i₁ - 1 = 1 by omega, magnusSigmaAlg_one_zero]
                by_cases hp1 : 1 ≤ p₁
                · rw [magnusSOpPt_eq_zero_of_commute hp1
                    (fun j h1 h2 ↦ (hcω s hsT j h1 (by omega)).1) m₁]; simp
                · rw [magnusSOpPt_eq_zero_of_commute (by omega : 1 ≤ q₁ - i₁ - p₁)
                    (fun j h1 h2 ↦ (hcω s hsT j h1 (by omega)).1) m₂]; simp
          rw [hQ0, magnusSOpPt_zero_right], smul_zero]
  intro n hn
  filter_upwards [ae_magnusTerm_eq_biv_zero_of_B_zero hW hc T hA n, hbiv n hn] with ω h1 h2 t ht
  rw [h1 t ht, h2 t ht]

end ConstZeroDriftExample

/-! ### 3. Section 3.1: Constant `A₀` and `B₀` (`q = 1`) -/

section ConstABExample

/-- Order-1 stochastic Magnus term for constant `A₀, B₀` (`\label{sec:ABconstant}`):
`Y^{(1)}_t = t • B₀ + W_t • A₀`. -/
theorem magnusTerm_constAB_one {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A₀ B₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      magnusTerm hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) 1 t ω =
        (t : ℝ) • B₀ + (W 0 t ω) • A₀ := by
  filter_upwards [ae_magnusBivTerm_zero_one_const hW hc T (fun _ _ _ ↦ A₀) B₀,
    ae_magnusBivTerm_one_zero_const hW hc T A₀ (fun _ _ ↦ B₀)] with ω h01 h10 t ht
  rw [magnusTerm_def, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
    h01 t ht, h10 t ht]

/-- Order-2 stochastic Magnus term for constant `A₀, B₀` (`\label{sec:ABconstant}`):
`Y^{(2)}_t = ((1/2) t W_t - ∫₀ᵗ W_s ds) • [A₀, B₀] - ((1/2) t) • A₀²`. -/
theorem magnusTerm_constAB_two {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A₀ B₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      magnusTerm hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) 2 t ω =
        ((2⁻¹ : ℝ) * (t : ℝ) * W 0 t ω - ∫ s in Iic t, W 0 s ω ∂nnvolume) • matComm A₀ B₀ -
          ((2⁻¹ : ℝ) * (t : ℝ)) • (A₀ ^ 2) := by
  have := hW.isProbabilityMeasure
  filter_upwards [ae_magnusBivTerm_zero_two_const hW hc T (fun _ _ _ ↦ A₀) B₀,
    ae_magnusBivTerm_one_one_const hW hc T A₀ B₀,
    ae_magnusBivTerm_two_zero_const hW hc T A₀ (isBoundedProgMatrixProcess_const T B₀)]
    with ω h02 h11 h20 t ht
  rw [magnusTerm_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [show (2 - 0 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl, Nat.sub_self,
    h02 t ht, h11 t ht, h20 t ht, zero_add, neg_mul, neg_smul, sub_eq_add_neg]

private lemma bernoulli_two_real : (bernoulli 2 : ℝ) / ((2 : ℕ).factorial : ℝ) = (12⁻¹ : ℝ) := by
  rw [bernoulli_two]; norm_num

/-- Order-3 stochastic Magnus term for constant `A₀, B₀` (`\label{sec:ABconstant}`,
`\label{eq:ab_const_y3}`). -/
theorem magnusTerm_constAB_three {d : ℕ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0)
    (A₀ B₀ : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      magnusTerm hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) 3 t ω =
        ((2⁻¹ : ℝ) * (∫ s in Iic t, W 0 s ω ^ 2 ∂nnvolume) -
          (2⁻¹ : ℝ) * W 0 t ω * (∫ s in Iic t, W 0 s ω ∂nnvolume) +
          (12⁻¹ : ℝ) * (t : ℝ) * W 0 t ω ^ 2) • matComm (matComm B₀ A₀) A₀ +
        ((∫ s in Iic t, (s : ℝ) * W 0 s ω ∂nnvolume) -
          (2⁻¹ : ℝ) * (t : ℝ) * (∫ s in Iic t, W 0 s ω ∂nnvolume) -
          (12⁻¹ : ℝ) * (t : ℝ) ^ 2 * W 0 t ω) • matComm (matComm B₀ A₀) B₀ := by
  have := hW.isProbabilityMeasure
  let hW0 := hW.coord_isFilteredPreBrownianReal 0
  have hA : ∀ j : Fin 1, IsBoundedProgMatrixProcess ℱ P T (fun _ _ ↦ A₀) :=
    fun _ ↦ isBoundedProgMatrixProcess_const T A₀
  have hB : IsBoundedProgMatrixProcess ℱ P T (fun _ _ ↦ B₀) :=
    isBoundedProgMatrixProcess_const T B₀
  have hY10 := ae_magnusBivTerm_one_zero_const hW hc T A₀ (fun _ _ ↦ B₀)
  have hY01 := ae_magnusBivTerm_zero_one_const hW hc T (fun _ _ _ ↦ A₀) B₀
  have hY02 := ae_magnusBivTerm_zero_two_const hW hc T (fun _ _ _ ↦ A₀) B₀
  have hY20 := ae_magnusBivTerm_two_zero_const hW hc T A₀ hB
  have hY11 := ae_magnusBivTerm_one_one_const hW hc T A₀ B₀
  have hM30 := ae_matLocalItoIntegral_zero_on_Iic hW hc T
    (locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB 3 0 0) (by
      filter_upwards [hY10, hY20, ae_continuous_magnusBivTerm hW hc T hA hB 1 0,
        ae_continuous_magnusBivTerm hW hc T hA hB 2 0] with ω h10 h20 hc10 hc20
      filter_upwards [(progToPredMatrix_const_ae (ℱ := ℱ) A₀ ω).filter_mono
          (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Iic] with s hAs hs
      rw [magnusSigmaProc_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h,
        magnusSigmaAlg_three_zero_eq, hAs, predictableLeftSample_eq_of_continuous hc10 s,
        predictableLeftSample_eq_of_continuous hc20 s, h10 s hs, h20 s hs]
      simp [matComm_def, sq, mul_assoc])
  have hM03 := ae_matLocalItoIntegral_zero_on_Iic hW hc T
    (locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB 0 3 0)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ by simp [magnusSigmaProc_def])
  have hf_s2 : LocallyBrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ) ^ 2) :=
    locallyBrownianIntegrable_of_ae_continuous
      (isStronglyPredictable_deterministic_of_continuous (NNReal.continuous_coe.pow 2))
      (.of_forall fun _ ↦ NNReal.continuous_coe.pow 2)
  have hM12 := ae_matLocalItoIntegral_smul_const_on_Iic hW hc T
    (locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB 1 2 0)
    (hf_s2.const_mul (-(12⁻¹ : ℝ))) (matComm (matComm B₀ A₀) B₀) (by
      filter_upwards [hY01, hY02, ae_continuous_magnusBivTerm hW hc T hA hB 0 1,
        ae_continuous_magnusBivTerm hW hc T hA hB 0 2] with ω h01 h02 hc01 hc02
      filter_upwards [(progToPredMatrix_const_ae (ℱ := ℱ) A₀ ω).filter_mono
          (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Iic] with s hAs hs
      rw [magnusSigmaProc_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h,
        magnusSigmaAlg_one_two_eq, hAs, predictableLeftSample_eq_of_continuous hc01 s,
        predictableLeftSample_eq_of_continuous hc02 s, h01 s hs, h02 s hs,
        matComm_zero_left, smul_zero, zero_add, matComm_smul_left, matComm_smul_left,
        matComm_smul_right, matComm_anticomm B₀ (matComm B₀ A₀)]
      simp only [smul_neg, smul_smul]
      rw [← neg_smul]; congr 1; ring)
  let g_sW : ℝ≥0 → Ω → ℝ := fun s ω ↦ (s : ℝ) * predictableLeftSample (W 0) s ω
  let g_intW : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ u in Iic s, predictableLeftSample (W 0) u ω ∂nnvolume
  have hWp := isStronglyPredictable_predictableLeftSample_real hW0.adapted
  have hWc := ae_continuous_predictableLeftSample_real (hc 0)
  have hlbi_sW : LocallyBrownianIntegrable ℱ P g_sW :=
    locallyBrownianIntegrable_of_ae_continuous
      ((isStronglyPredictable_deterministic_of_continuous NNReal.continuous_coe).mul hWp)
      (hWc.mono fun _ hcω ↦ NNReal.continuous_coe.mul hcω)
  have hlbi_intW : LocallyBrownianIntegrable ℱ P g_intW :=
    locallyBrownianIntegrable_of_ae_continuous (isStronglyPredictable_integral_Iic hWp)
      (hWc.mono fun _ hcω ↦ continuous_integral_Iic_of_continuous hcω)
  have hM21 := ae_matLocalItoIntegral_smul_const_on_Iic hW hc T
    (locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB 2 1 0)
    ((hlbi_sW.const_mul (6⁻¹ : ℝ)).add (hlbi_intW.const_mul (-(2⁻¹ : ℝ))))
    (matComm (matComm B₀ A₀) A₀) (by
      filter_upwards [hY10, hY01, hY11, hc 0, ae_continuous_magnusBivTerm hW hc T hA hB 1 0,
        ae_continuous_magnusBivTerm hW hc T hA hB 0 1,
        ae_continuous_magnusBivTerm hW hc T hA hB 1 1] with ω h10 h01 h11 hc0 hc10 hc01 hc11
      filter_upwards [(progToPredMatrix_const_ae (ℱ := ℱ) A₀ ω).filter_mono
          (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Iic] with s hAs hs
      have hint_eq : g_intW s ω = ∫ u in Iic s, W 0 u ω ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Iic fun u _ ↦
          predictableLeftSample_eq_of_continuous hc0 u
      rw [magnusSigmaProc_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h,
        magnusSigmaAlg_two_one_eq, hAs, predictableLeftSample_eq_of_continuous hc10 s,
        predictableLeftSample_eq_of_continuous hc01 s,
        predictableLeftSample_eq_of_continuous hc11 s, h10 s hs, h01 s hs, h11 s hs]
      simp only [matComm_smul_left, matComm_smul_right, matComm_self, matComm_zero_right,
        smul_zero, zero_add]
      rw [matComm_anticomm A₀ B₀, matComm_neg_left, matComm_anticomm A₀ (matComm B₀ A₀)]
      simp only [smul_neg, smul_smul]
      rw [← neg_smul, ← neg_smul, ← add_smul]
      congr 1
      simp only [g_sW, predictableLeftSample_eq_of_continuous hc0 s, hint_eq]
      ring)
  filter_upwards [hY10, hY01, hY20, hY11, hY02, hM30, hM03, hM12, hM21,
    hW0.localItoIntegral_const_mul_indist (hc 0) (-(12⁻¹ : ℝ)) hf_s2,
    hW0.localItoIntegral_add_indist (hc 0) (hlbi_sW.const_mul (6⁻¹ : ℝ))
      (hlbi_intW.const_mul (-(2⁻¹ : ℝ))),
    hW0.localItoIntegral_const_mul_indist (hc 0) (6⁻¹ : ℝ) hlbi_sW,
    hW0.localItoIntegral_const_mul_indist (hc 0) (-(2⁻¹ : ℝ)) hlbi_intW,
    ito_t_sq_dW_eq hW0 (hc 0), ito_tW_dW_eq hW0 (hc 0), ito_intW_dW_eq hW0 (hc 0), hc 0]
    with ω h10 h01 h20 h11 h02 hM30ω hM03ω hM12ω hM21ω hl12 hl21a hl21_1 hl21_2
      hits2 hitW hintW hc0 t ht
  rw [magnusTerm_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [show (3 - 0 : ℕ) = 3 from rfl, show (3 - 1 : ℕ) = 2 from rfl,
    show (3 - 2 : ℕ) = 1 from rfl, Nat.sub_self]
  have hY03 : magnusBivTerm hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) 0 3 t ω = 0 := by
    rw [magnusBivTerm_eq hW T _ _ (by omega), magnusBivTerm_eq_on_Iic hW T _ _ 0 3 ht,
      hM03ω t ht, add_zero, matTimeIntegral_congr_ae (M₂ := 0)
        ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
          rw [magnusMuAlg_def]
          simp [Finset.sum_range_succ, magnusSOpPt_zero, magnusSOpPt_zero_two_one,
            magnusSOpPt_zero_two_two, h01 s (hs.trans ht), h02 s (hs.trans ht),
            matComm_smul_left, matComm_self, smul_zero, matComm_zero_right]),
      matTimeIntegral_zero]
  have hY30 : magnusBivTerm hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) 3 0 t ω = 0 := by
    rw [magnusBivTerm_eq hW T _ _ (by omega), magnusBivTerm_eq_on_Iic hW T _ _ 3 0 ht,
      hM30ω t ht, add_zero, matTimeIntegral_congr_ae (M₂ := 0)
        ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
          rw [magnusMuAlg_three_zero_eq, h10 s (hs.trans ht)]
          simp [matComm_def, sq, mul_assoc]),
      matTimeIntegral_zero]
  have hY12 : magnusBivTerm hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) 1 2 t ω =
      ((∫ s in Iic t, (s : ℝ) * W 0 s ω ∂nnvolume) -
        (2⁻¹ : ℝ) * (t : ℝ) * (∫ s in Iic t, W 0 s ω ∂nnvolume) -
        (12⁻¹ : ℝ) * (t : ℝ) ^ 2 * W 0 t ω) • matComm (matComm B₀ A₀) B₀ := by
    rw [magnusBivTerm_eq hW T _ _ (by omega), magnusBivTerm_eq_on_Iic hW T _ _ 1 2 ht,
      hM12ω t ht, hl12 t, hits2 t]
    have hμ : matTimeIntegral (fun s ↦ magnusMuAlg
        (fun j' k' ↦ magnusBivTerm hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) j' k' s ω)
        (fun _ : Fin 1 ↦ A₀) B₀ 1 2) t =
        ((3⁻¹ : ℝ) * (∫ s in Iic t, (s : ℝ) * W 0 s ω ∂nnvolume) -
          (2⁻¹ : ℝ) * ((t : ℝ) * (∫ s in Iic t, W 0 s ω ∂nnvolume) -
            ∫ s in Iic t, (s : ℝ) * W 0 s ω ∂nnvolume)) • matComm (matComm B₀ A₀) B₀ := by
      rw [matTimeIntegral_congr_ae (M₂ := fun s ↦ ((3⁻¹ : ℝ) * ((s : ℝ) * W 0 s ω) -
            (2⁻¹ : ℝ) * (∫ u in Iic s, W 0 u ω ∂nnvolume)) • matComm (matComm B₀ A₀) B₀)
          ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
            have hsT := hs.trans ht
            rw [magnusMuAlg_def]
            simp only [show (2 : ℕ) ≠ 0 by omega, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
              show (1 + 2 : ℕ) = 3 from rfl, show (2 - 1 : ℕ) = 1 from rfl, Finset.sum_range_succ,
              Finset.sum_range_zero, magnusSOpPt_zero, magnusSOpPt_one_one_one,
              magnusSOpPt_one_one_two, bernoulli_one, bernoulli_two_real, Nat.factorial_one,
              Nat.cast_one, div_one, one_ne_zero, and_false, smul_zero, zero_add, add_zero,
              h10 s hsT, h01 s hsT, h11 s hsT, matComm_smul_left, matComm_smul_right, matComm_self,
              matComm_zero_right]
            rw [matComm_anticomm A₀ B₀, matComm_neg_left, matComm_neg_right,
              matComm_anticomm B₀ (matComm B₀ A₀)]
            ext a b
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
              Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
            ring)]
      ext a b
      simp only [matTimeIntegral_apply, Matrix.smul_apply, smul_eq_mul, integral_mul_const]
      rw [integral_sub
        (f := fun s : ℝ≥0 ↦ (3⁻¹ : ℝ) * ((s : ℝ) * W 0 s ω))
        (g := fun s : ℝ≥0 ↦ (2⁻¹ : ℝ) * ∫ u in Iic s, W 0 u ω ∂nnvolume)
        (integrableOn_Iic_of_continuous ((NNReal.continuous_coe.mul hc0).const_mul (3⁻¹ : ℝ)) t)
        (integrableOn_Iic_of_continuous
          ((continuous_integral_Iic_of_continuous hc0).const_mul (2⁻¹ : ℝ)) t),
        integral_const_mul, integral_const_mul, fubini_integral_Iic hc0 t]
    rw [hμ, ← add_smul]; congr 1; ring
  have hY21 : magnusBivTerm hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) 2 1 t ω =
      ((2⁻¹ : ℝ) * (∫ s in Iic t, W 0 s ω ^ 2 ∂nnvolume) -
        (2⁻¹ : ℝ) * W 0 t ω * (∫ s in Iic t, W 0 s ω ∂nnvolume) +
        (12⁻¹ : ℝ) * (t : ℝ) * W 0 t ω ^ 2) • matComm (matComm B₀ A₀) A₀ := by
    rw [magnusBivTerm_eq hW T _ _ (by omega), magnusBivTerm_eq_on_Iic hW T _ _ 2 1 ht,
      hM21ω t ht, show hW0.localItoIntegral
        (fun s ω' ↦ (6⁻¹ : ℝ) * g_sW s ω' + -(2⁻¹ : ℝ) * g_intW s ω') t ω =
        (6⁻¹ : ℝ) * ((1 / 2 : ℝ) * (t : ℝ) * W 0 t ω ^ 2 -
          (1 / 2 : ℝ) * (∫ s in Iic t, W 0 s ω ^ 2 ∂nnvolume) - (1 / 4 : ℝ) * (t : ℝ) ^ 2) -
        (2⁻¹ : ℝ) * (W 0 t ω * (∫ u in Iic t, W 0 u ω ∂nnvolume) -
          ∫ u in Iic t, W 0 u ω ^ 2 ∂nnvolume) by
        have ha := hl21a t; simp only [Pi.add_apply] at ha
        rw [show (fun s ω' ↦ (6⁻¹ : ℝ) * g_sW s ω' + -(2⁻¹ : ℝ) * g_intW s ω') =
          (fun s ω' ↦ (6⁻¹ : ℝ) * g_sW s ω') + fun s ω' ↦ -(2⁻¹ : ℝ) * g_intW s ω' from rfl,
          ha, hl21_1 t, hl21_2 t, hitW t, hintW t]; ring]
    have hμ : matTimeIntegral (fun s ↦ magnusMuAlg
        (fun j' k' ↦ magnusBivTerm hW T (fun _ _ _ ↦ A₀) (fun _ _ ↦ B₀) j' k' s ω)
        (fun _ : Fin 1 ↦ A₀) B₀ 2 1) t =
        ((12⁻¹ : ℝ) * (∫ s in Iic t, W 0 s ω ^ 2 ∂nnvolume) + (24⁻¹ : ℝ) * (t : ℝ) ^ 2) •
          matComm (matComm B₀ A₀) A₀ := by
      rw [matTimeIntegral_congr_ae (M₂ := fun s ↦ ((12⁻¹ : ℝ) * W 0 s ω ^ 2 +
            (12⁻¹ : ℝ) * (s : ℝ)) • matComm (matComm B₀ A₀) A₀)
          ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
            have hsT := hs.trans ht
            rw [magnusMuAlg_def]
            simp only [one_ne_zero, show ¬ (2 < 2) by omega, ↓reduceIte,
              show (2 + 1 : ℕ) = 3 from rfl, show (2 + 1 - 1 : ℕ) = 2 from rfl, Nat.sub_self,
              Nat.sub_zero, Fin.sum_univ_one, Finset.Icc_self, Finset.sum_singleton,
              Finset.sum_range_succ, Finset.sum_range_zero, magnusSOpPt_zero,
              magnusSOpPt_zero_one_eq, magnusSOpPt_two_zero_one, magnusSOpPt_two_zero_two,
              magnusSOpPt_eq_zero_of_lt _ (p₁ := 0) (p₂ := 0) (i := 1) Nat.zero_lt_one,
              magnusQAlg_two_zero_eq, magnusQAlg_two_one_eq, bernoulli_zero, bernoulli_one,
              bernoulli_two_real, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
              one_smul, OfNat.ofNat_ne_zero, and_false, false_and, and_self, smul_zero, zero_add,
              add_zero, h10 s hsT, h01 s hsT, h20 s hsT, Rat.cast_one]
            ext a b
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
              matComm_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq]
            ring)]
      ext a b
      simp only [matTimeIntegral_apply, Matrix.smul_apply, smul_eq_mul, integral_mul_const]
      have hint1 : IntegrableOn (fun s : ℝ≥0 ↦ (12⁻¹ : ℝ) * W 0 s ω ^ 2) (Iic t) nnvolume :=
        integrableOn_Iic_of_continuous (continuous_const.mul (hc0.pow 2)) t
      have hint2 : IntegrableOn (fun s : ℝ≥0 ↦ (12⁻¹ : ℝ) * (s : ℝ)) (Iic t) nnvolume :=
        integrableOn_Iic_of_continuous (continuous_const.mul NNReal.continuous_coe) t
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, setIntegral_Iic_coe]
      ring
    rw [hμ, ← add_smul]; congr 1; ring
  rw [hY03, zero_add, hY12, hY21, hY30, add_zero, add_comm]

end ConstABExample

end Papers.arxiv_2001_01098

end
end
