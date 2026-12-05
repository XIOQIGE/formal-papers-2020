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

public import Papers.arxiv_2001_01098.ParametricFlowRegularity

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.BrownianMotion.BesselProcess
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2001_01098.MaximalInequalities
import Papers.arxiv_2001_01098.ParametricFlowSDE
import Papers.arxiv_2001_01098.ParametricLinearSDE
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Moment, Hölder, and Derivative Estimates for `paramFlow`

Establishes the uniform `L^{2p}` (`1 ≤ p`, real) running-maximum and space-time Hölder moment
estimates for the bivariate Picard stochastic flow `paramFlow` (`paramFlow_sub_one_moment_le`,
`paramFlow_holder_moment_le`), documents and refutes the literal origin exponent in
`\eqref{eq:derestimates_Xepsdel}` (`derestimates_Xepsdel_literal_false`), proves the sharp uniform
`O(t^p)` derivative moment bound (`paramFlowDeriv_moment_le`), and exposes explicit norm-only
moment constants (`paramFlowSubOneConstNat`, `paramFlowDerivConstNat`) for Theorem 1.1 Part (iii)
(`arXiv:2001.01098v5`).

## Main declarations

- `Papers.arxiv_2001_01098.picardSeriesConst`
- `Papers.arxiv_2001_01098.paramFlowSubOneConstNat`
- `Papers.arxiv_2001_01098.paramFlow_sub_one_moment_le_nat`
- `Papers.arxiv_2001_01098.paramFlow_sub_one_moment_le`
- `Papers.arxiv_2001_01098.paramFlow_holder_moment_le`

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`, Lemma 2.10
  `\label{lem:preliminary}`, lines 1733–1754).

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

/-! ### 1. Algebraic, Series, and `L^{2m}` Picard Coefficient Helpers -/

private lemma matrixFrobNorm_tsum_le {α : Type*} {d : ℕ} {f : α → Matrix (Fin d) (Fin d) ℂ}
    (hf : Summable f) (hfn : Summable (fun a ↦ Matrix.matrixFrobNorm (f a))) :
    Matrix.matrixFrobNorm (∑' a, f a) ≤ ∑' a, Matrix.matrixFrobNorm (f a) :=
  le_of_tendsto_of_tendsto (Matrix.continuous_matrixFrobNorm.continuousAt.tendsto.comp hf.hasSum)
    hfn.hasSum (.of_forall fun F ↦ by
      classical
      induction F using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        dsimp only [Function.comp_apply] at ih ⊢; rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Matrix.matrixFrobNorm_add_le _ _).trans (add_le_add le_rfl ih))

private lemma frobNorm_le_dim_mul_of_entries {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {M : Matrix (Fin d) (Fin d) 𝕜} {C : ℝ} (hC : 0 ≤ C) (hM : ∀ a b : Fin d, ‖M a b‖ ≤ C) :
    Matrix.matrixFrobNorm M ≤ (d : ℝ) * C := by
  have hsq : Matrix.matrixFrobNorm M ^ 2 ≤ ((d : ℝ) * C) ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq]; exact (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hM a b) 2).trans_eq (by simp; ring)
  nlinarith [Matrix.matrixFrobNorm_nonneg M, mul_nonneg (Nat.cast_nonneg d) hC]

private lemma sSup_frob_Icc_nonneg {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {f : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜} {t : ℝ≥0} (hf : ContinuousOn f (Icc 0 t)) :
    0 ≤ sSup ((fun s ↦ Matrix.matrixFrobNorm (f s)) '' Icc 0 t) :=
  (Matrix.matrixFrobNorm_nonneg _).trans (le_csSup (isCompact_Icc.image_of_continuousOn
    (Matrix.continuous_matrixFrobNorm.comp_continuousOn hf)).bddAbove
    ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)

private lemma add_pow_two_mul_le (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) * (x ^ (2 * m) + y ^ (2 * m)) := by
  refine (pow_le_pow_left₀ (add_nonneg hx hy) (by linarith [le_max_left x y, le_max_right x y] :
    x + y ≤ 2 * max x y) (2 * m)).trans ((mul_pow _ _ _).le.trans (mul_le_mul_of_nonneg_left (by
    rcases le_total x y with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;>
      linarith [pow_nonneg hx (2 * m), pow_nonneg hy (2 * m)]) (by positivity)))

private lemma finset_sum_pow_le' {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ s, f i) ^ n ≤ (s.card : ℝ) ^ (n - 1) * ∑ i ∈ s, f i ^ n := by
  by_cases hs : s.Nonempty
  · have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    have hconv := (convexOn_pow n).map_sum_le (t := s) (w := fun _ ↦ (1 : ℝ) / s.card)
      (p := f) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hc.ne']) hf
    simp only [smul_eq_mul, ← Finset.mul_sum, mul_pow, one_div, inv_pow] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hc.le n)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hc.ne'), one_mul, ← mul_assoc,
      show (s.card : ℝ) ^ n * (s.card : ℝ)⁻¹ = (s.card : ℝ) ^ (n - 1) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]; field_simp [hc.ne']] at hmul
    exact hmul
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp [zero_pow (by omega : n ≠ 0)]

private lemma pow_pred_eq_inv_mul {h : ℝ} (hh : h ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    h ^ (n - 1) = h⁻¹ * h ^ n := by
  conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']; field_simp [hh]

private lemma norm_pow_sub_pow_le {x y : ℂ} {h : ℝ} (hx : ‖x‖ ≤ h) (hy : ‖y‖ ≤ h) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * h ^ (n - 1) * ‖x - y‖ := by
  have hh0 : 0 ≤ h := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show x ^ n * x - y ^ n * y =
      (x ^ n - y ^ n) * x + y ^ n * (x - y) from by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    rcases n with _ | n'; · simp
    refine (add_le_add (mul_le_mul (by simpa only [Nat.add_sub_cancel] using ih) hx
      (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right ((norm_pow y _).le.trans
      (pow_le_pow_left₀ (norm_nonneg _) hy _)) (norm_nonneg _))).trans_eq ?_
    rw [pow_succ (h : ℝ) n']; push_cast; ring

private lemma norm_biv_monomial_sub_le {ε δ ε' δ' : ℂ} {h : ℝ}
    (hε : ‖ε‖ ≤ h) (hδ : ‖δ‖ ≤ h) (hε' : ‖ε'‖ ≤ h) (hδ' : ‖δ'‖ ≤ h) (a b : ℕ) :
    ‖ε ^ a * δ ^ b - ε' ^ a * δ' ^ b‖ ≤
      ((a : ℝ) + (b : ℝ)) * h ^ (a + b - 1) * (‖ε - ε'‖ + ‖δ - δ'‖) := by
  have hh0 : 0 ≤ h := (norm_nonneg ε).trans hε
  rw [show ε ^ a * δ ^ b - ε' ^ a * δ' ^ b =
    (ε ^ a - ε' ^ a) * δ ^ b + ε' ^ a * (δ ^ b - δ' ^ b) from by ring]
  refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
  have h1 : ‖ε ^ a - ε' ^ a‖ * ‖δ ^ b‖ ≤ (a : ℝ) * h ^ (a + b - 1) * (‖ε - ε'‖ + ‖δ - δ'‖) := by
    rcases a with _ | a'; · simp
    have ha := norm_pow_sub_pow_le hε hε' (a' + 1); simp only [Nat.add_sub_cancel] at ha
    refine (mul_le_mul ha ((norm_pow δ b).le.trans (pow_le_pow_left₀ (norm_nonneg _) hδ b))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [show a' + 1 + b - 1 = a' + b by omega, pow_add]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (by positivity)).trans_eq' (by push_cast; ring)
  have h2 : ‖ε' ^ a‖ * ‖δ ^ b - δ' ^ b‖ ≤ (b : ℝ) * h ^ (a + b - 1) * (‖ε - ε'‖ + ‖δ - δ'‖) := by
    rcases b with _ | b'; · simp
    have hb := norm_pow_sub_pow_le hδ hδ' (b' + 1); simp only [Nat.add_sub_cancel] at hb
    refine (mul_le_mul ((norm_pow ε' a).le.trans (pow_le_pow_left₀ (norm_nonneg _) hε' a)) hb
      (norm_nonneg _) (by positivity)).trans ?_
    rw [show a + (b' + 1) - 1 = a + b' by omega, pow_add]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
      (by positivity)).trans_eq' (by push_cast; ring)
  exact (add_le_add h1 h2).trans_eq (by ring)

private lemma summable_pow_div_factorial_rpow' {X : ℝ} (hX : 0 ≤ X) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun a : ℕ ↦ X ^ a / ((a.factorial : ℝ) ^ (1 / (k : ℝ)))) := by
  let N := Nat.ceil ((2 * X) ^ k); let u (a : ℕ) := X ^ a / ((a.factorial : ℝ) ^ (1 / (k : ℝ)))
  have hstep (a : ℕ) (ha : N ≤ a) : u (a + 1) ≤ (1 / 2 : ℝ) * u a := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have ha1 : (2 * X) ^ k ≤ (a : ℝ) + 1 :=
      (Nat.le_ceil _).trans (by linarith [show (N : ℝ) ≤ a by exact_mod_cast ha])
    have h2X : 2 * X ≤ ((a : ℝ) + 1) ^ (1 / (k : ℝ)) :=
      (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne',
        Real.rpow_one] : ((2 * X) ^ k) ^ (1 / (k : ℝ)) = 2 * X) ▸
        Real.rpow_le_rpow (by positivity) ha1 (by positivity)
    have hfac : (((a + 1).factorial : ℝ) ^ (1 / (k : ℝ))) =
        ((a : ℝ) + 1) ^ (1 / (k : ℝ)) * (a.factorial : ℝ) ^ (1 / (k : ℝ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      push_cast; rfl
    rw [show u (a + 1) = (X / ((a : ℝ) + 1) ^ (1 / (k : ℝ))) * u a by
      dsimp [u]; rw [pow_succ, hfac]; ring]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by positivity)
  have hbound (j : ℕ) : u (N + j) ≤ u N * (1 / 2 : ℝ) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, pow_succ]; exact (hstep (N + j) (Nat.le_add_right N j)).trans
        ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq (by ring))
  rw [← summable_nat_add_iff N]; exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun j ↦ by simpa only [add_comm N j] using hbound j) (summable_geometric_two.mul_left (u N))

private lemma integrable_pow_two_mul_of_memLp_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_lp : MemLp f (2 * m : ℕ) P) :
    Integrable (fun ω ↦ f ω ^ (2 * m)) P := by
  have hp0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_of_nonneg (hf_nn _)] using
    hf_lp.integrable_norm_rpow hp0 (ENNReal.natCast_ne_top _)

private lemma eLpNorm_toReal_eq_integral_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_aem : AEStronglyMeasurable f P) (hf_int : Integrable (fun ω ↦ f ω ^ (2 * m)) P) :
    (eLpNorm f (2 * m : ℕ) P).toReal = (∫ ω, f ω ^ (2 * m) ∂P) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
  have hp0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ ((2 * m : ℕ) : ℝ) ∂P = ENNReal.ofReal (∫ ω, f ω ^ (2 * m) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall fun ω ↦ pow_nonneg (hf_nn ω) _)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hf_nn ω), ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (hf_nn ω)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 (ENNReal.natCast_ne_top _) hf_aem,
    ENNReal.toReal_natCast, hlint, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ pow_nonneg (hf_nn ω) _)]

private lemma integral_pow_le_mul_of_ae_bd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (m : ℕ) {Y G : Ω → ℝ} {c K : ℝ} (hc0 : 0 ≤ c)
    (hY_aem : AEStronglyMeasurable Y P) (hG_int : Integrable (fun ω ↦ G ω ^ (2 * m)) P)
    (hG_le : ∫ ω, G ω ^ (2 * m) ∂P ≤ K) (hY_bd : ∀ᵐ ω ∂P, 0 ≤ Y ω ∧ Y ω ≤ c * G ω) :
    Integrable (fun ω ↦ Y ω ^ (2 * m)) P ∧ ∫ ω, Y ω ^ (2 * m) ∂P ≤ c ^ (2 * m) * K := by
  have hdom : Integrable (fun ω ↦ (c * G ω) ^ (2 * m)) P := by
    simpa only [mul_pow] using hG_int.const_mul (c ^ (2 * m))
  have hint := hdom.mono' ((continuous_pow (2 * m)).comp_aestronglyMeasurable hY_aem)
    (hY_bd.mono fun ω ⟨h0, hbd⟩ ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg h0 _)]; exact pow_le_pow_left₀ h0 hbd _)
  refine ⟨hint, (integral_mono_ae hint hdom (hY_bd.mono fun ω ⟨h0, hbd⟩ ↦
    pow_le_pow_left₀ h0 hbd _)).trans ?_⟩
  simp only [mul_pow, integral_const_mul]; exact mul_le_mul_of_nonneg_left hG_le (by positivity)

private lemma summable_biv_picard_term {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {ω : Ω}
    (hsum : ∀ R : ℝ, 0 ≤ R → Summable (fun p : ℕ × ℕ ↦ R ^ (p.1 + p.2) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 r ω)) '' Icc 0 T)))
    (hcont : ∀ a b : ℕ, Continuous (fun r ↦ picardBivCoeff hW T A B a b r ω))
    (z₁ z₂ : ℂ) (t : ℝ≥0) :
    Summable (fun k : ℕ × ℕ ↦ (z₁ ^ k.1 * z₂ ^ k.2) •
      (picardBivCoeff hW T A B k.1 k.2 (min t T) ω).map Complex.ofRealHom) := by
  refine Summable.of_norm_bounded (hsum (max ‖z₁‖ ‖z₂‖) (by positivity)) fun k ↦
    (Matrix.l2_opNorm_le_matrixFrobNorm _).trans ?_
  rw [Matrix.matrixFrobNorm_smul, norm_mul, norm_pow, norm_pow, frobNorm_ofReal_matrix, pow_add]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity))
    (le_csSup (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp
      (hcont k.1 k.2))).bddAbove ⟨min t T, ⟨zero_le, min_le_right _ _⟩, rfl⟩)
    (Matrix.matrixFrobNorm_nonneg _) (by positivity)

private lemma eLpNorm_sSup_picardBivCoeff_shift_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ≥0} (ht : t ≤ T) (aOff bOff : ℕ) (p : ℕ × ℕ)
    (hp_nz : 1 ≤ p.1 + aOff + (p.2 + bOff)) :
    let expInv : ℝ := 1 / ((2 * m : ℕ) : ℝ)
    let C1 := picardDiffConst m d q P T A; let C2 := picardDriftConst m P T B
    let T1 : ℝ := max (T : ℝ) 1
    (eLpNorm (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm
      (picardBivCoeff hW T A B (p.1 + aOff) (p.2 + bOff) r ω)) '' Icc 0 t))
      (2 * m : ℕ) P).toReal ≤
      (t : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) ^ (1 / 2 : ℝ) *
        (C1 ^ expInv * T1 ^ (1 / 2 : ℝ)) ^ aOff * (C2 ^ expInv * T1) ^ bOff) *
        ((C1 ^ expInv * T1 ^ (1 / 2 : ℝ)) ^ p.1 / ((p.1.factorial : ℝ) ^ expInv) *
          ((C2 ^ expInv * T1) ^ p.2 / ((p.2.factorial : ℝ) ^ expInv))) := by
  have := hW.isProbabilityMeasure; intro expInv C1 C2 T1; set a := p.1 + aOff; set b := p.2 + bOff
  have hC1 := picardDiffConst_nonneg hm d q P T A; have hC2 := picardDriftConst_nonneg m P T B
  have hT1 : 1 ≤ T1 := le_max_right _ _
  have ht_T1 : (t : ℝ) ≤ T1 := (NNReal.coe_le_coe.mpr ht).trans (le_max_left _ _)
  let S (ω : Ω) :=
    sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B a b r ω)) '' Icc 0 t)
  obtain ⟨hint, hbd⟩ := integral_pow_sSup_frobNorm_picardBivCoeff_le hW hc hA hB a b hm ht
  have haesm : AEStronglyMeasurable S P := aestronglyMeasurable_sSup_frob_Icc
    (fun r _ ↦ ((isStronglyPredictable_picardBivCoeff hW hc hA hB a b).stronglyAdapted r).mono
      (ℱ.le r) |>.measurable)
    ((ae_continuous_picardBivCoeff hW hc hA hB a b).mono fun _ hω ↦ hω.continuousOn)
  rw [eLpNorm_toReal_eq_integral_rpow hm (sSup_frobNorm_picard_nonneg hW a b t) haesm hint]
  have hle_m : m ≤ m * a + 2 * m * b := by nlinarith [hp_nz]
  have ht_pow : (t : ℝ) ^ (m * a + 2 * m * b) ≤ (t : ℝ) ^ m * T1 ^ (m * a + 2 * m * b) := by
    rw [show m * a + 2 * m * b = m + (m * a + 2 * m * b - m) by omega, pow_add]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ t.coe_nonneg ht_T1 _).trans
      (pow_le_pow_right₀ hT1 (Nat.le_add_left _ m))) (pow_nonneg t.coe_nonneg _)
  have hfac :
      ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) ≤ (a.factorial : ℝ) * (b.factorial : ℝ) :=
    mul_le_mul (by exact_mod_cast Nat.factorial_le (Nat.le_add_right p.1 aOff))
      (by exact_mod_cast Nat.factorial_le (Nat.le_add_right p.2 bOff))
      (by positivity) (by positivity)
  have hpow_back (x : ℝ) (hx : 0 ≤ x) : (x ^ expInv) ^ (2 * m) = x := by
    rw [← Real.rpow_natCast (x ^ expInv), ← Real.rpow_mul hx,
      show expInv * ((2 * m : ℕ) : ℝ) = 1 from by dsimp [expInv]; field_simp, Real.rpow_one]
  have hpow_half (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ (2 * m) = x ^ m := by
    rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)), ← Real.rpow_mul hx,
      show (1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) = (m : ℝ) from by push_cast; ring, Real.rpow_natCast]
  have hpow_comm (x : ℝ) (k : ℕ) : (x ^ k) ^ (2 * m) = (x ^ (2 * m)) ^ k := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  let RHS : ℝ := (t : ℝ) ^ (1 / 2 : ℝ) * ((d : ℝ) ^ (1 / 2 : ℝ) *
    (C1 ^ expInv * T1 ^ (1 / 2 : ℝ)) ^ aOff * (C2 ^ expInv * T1) ^ bOff) *
    ((C1 ^ expInv * T1 ^ (1 / 2 : ℝ)) ^ p.1 / ((p.1.factorial : ℝ) ^ expInv) *
      ((C2 ^ expInv * T1) ^ p.2 / ((p.2.factorial : ℝ) ^ expInv)))
  have hbd2 : ∫ ω, S ω ^ (2 * m) ∂P ≤ RHS ^ (2 * m) := by
    refine hbd.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_pow
      (by positivity)) (by positivity)).trans ((div_le_div_of_nonneg_left (by positivity)
      (by positivity) hfac).trans_eq ?_))
    dsimp only [RHS]; simp only [mul_pow, div_pow, hpow_comm]
    rw [hpow_back C1 hC1, hpow_back C2 hC2, hpow_back _ (Nat.cast_nonneg p.1.factorial),
      hpow_back _ (Nat.cast_nonneg p.2.factorial), hpow_half _ t.coe_nonneg,
      hpow_half _ (Nat.cast_nonneg d), hpow_half T1 (by positivity)]
    simp only [a, b, pow_add, pow_mul T1 m _, pow_mul T1 (2 * m) _]; ring
  refine (Real.rpow_le_rpow (integral_nonneg fun ω ↦ pow_nonneg (sSup_frobNorm_picard_nonneg
    hW a b t ω) _) hbd2 (by positivity : (0 : ℝ) ≤ expInv)).trans_eq ?_
  rw [← Real.rpow_natCast RHS (2 * m), ← Real.rpow_mul (by positivity),
    show ((2 * m : ℕ) : ℝ) * expInv = 1 from by dsimp [expInv]; field_simp, Real.rpow_one]

private lemma memLp_and_integral_pow_tsum_nonneg_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {f : ℕ × ℕ → Ω → ℝ}
    (hf_nn : ∀ q ω, 0 ≤ f q ω) (hf_lp : ∀ q, MemLp (f q) (2 * m : ℕ) P)
    {c : ℕ × ℕ → ℝ} (hc_sum : Summable c)
    (h_le : ∀ q, (eLpNorm (f q) (2 * m : ℕ) P).toReal ≤ c q) :
    (∀ᵐ ω ∂P, Summable (fun q ↦ f q ω)) ∧ MemLp (fun ω ↦ ∑' q, f q ω) (2 * m : ℕ) P ∧
      Integrable (fun ω ↦ (∑' q, f q ω) ^ (2 * m)) P ∧
      ∫ ω, (∑' q, f q ω) ^ (2 * m) ∂P ≤ (∑' q, c q) ^ (2 * m) := by
  have hp0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
  have h1p : Fact ((1 : ℝ≥0∞) ≤ (2 * m : ℕ)) := ⟨by exact_mod_cast (by omega : 1 ≤ 2 * m)⟩
  let Flp (q : ℕ × ℕ) : Lp ℝ (2 * m : ℕ) P := (hf_lp q).toLp (f q)
  have hsum_lp : Summable Flp := Summable.of_norm ((Summable.of_nonneg_of_le
    (fun _ ↦ ENNReal.toReal_nonneg) h_le hc_sum).congr fun q ↦
    (Lp.norm_toLp (f q) (hf_lp q)).symm)
  let Glp : Lp ℝ (2 * m : ℕ) P := ∑' q, Flp q
  let s (k : ℕ) : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range k
  have hLk_ae (S : Finset (ℕ × ℕ)) : ⇑(∑ q ∈ S, Flp q) =ᵐ[P] fun ω ↦ ∑ q ∈ S, f q ω := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero ℝ (2 * m : ℕ) P
    | insert a S ha ih =>
      filter_upwards [Lp.coeFn_add (Flp a) (∑ q ∈ S, Flp q), (hf_lp a).coeFn_toLp, ih] with
        ω h1 h2 h3
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; change (⇑(Flp a + ∑ q ∈ S, Flp q)) ω = _
      rw [h1, Pi.add_apply, h2, h3]
  have hs_cof : Tendsto s atTop atTop := tendsto_atTop_atTop.mpr fun A ↦
    ⟨max (A.sup Prod.fst) (A.sup Prod.snd) + 1, fun k hk ⟨a, b⟩ hab ↦ Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((Finset.le_sup (f := Prod.fst) hab).trans_lt (by omega)),
       Finset.mem_range.mpr ((Finset.le_sup (f := Prod.snd) hab).trans_lt (by omega))⟩⟩
  have heLp_tendsto : Tendsto (fun k ↦
      eLpNorm (fun ω ↦ (∑ q ∈ s k, f q ω) - Glp ω) (2 * m : ℕ) P) atTop (𝓝 0) := by
    have heq (k : ℕ) : eLpNorm (fun ω ↦ (∑ q ∈ s k, f q ω) - Glp ω) (2 * m : ℕ) P =
        ENNReal.ofReal ‖(∑ q ∈ s k, Flp q) - Glp‖ := by
      have hsub : (fun ω ↦ (∑ q ∈ s k, f q ω) - Glp ω) =ᵐ[P] ⇑((∑ q ∈ s k, Flp q) - Glp) := by
        filter_upwards [hLk_ae (s k), Lp.coeFn_sub (∑ q ∈ s k, Flp q) Glp] with ω h1 h2
        rw [h2, Pi.sub_apply, h1]
      rw [eLpNorm_congr_ae hsub, Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
    have hnorm : Tendsto (fun k ↦ ‖(∑ q ∈ s k, Flp q) - Glp‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp
        ((sub_self Glp) ▸ ((hsum_lp.hasSum.comp hs_cof).sub (tendsto_const_nhds (x := Glp))))
    simp_rw [heq]
    exact ENNReal.ofReal_zero ▸ ((ENNReal.continuous_ofReal.tendsto 0).comp hnorm :
      Tendsto (fun k ↦ ENNReal.ofReal ‖(∑ q ∈ s k, Flp q) - Glp‖) atTop (𝓝 (ENNReal.ofReal 0)))
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 heLp_tendsto).exists_seq_tendsto_ae
  have hae : ∀ᵐ ω ∂P, Summable (fun q ↦ f q ω) ∧ ∑' q, f q ω = Glp ω := by
    filter_upwards [hφ_ae] with ω hω
    have hbd (A : Finset (ℕ × ℕ)) : ∑ q ∈ A, f q ω ≤ Glp ω := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hs_cof A)
      exact ge_of_tendsto hω ((eventually_ge_atTop N).mono fun j hj ↦
        Finset.sum_le_sum_of_subset_of_nonneg (hN _ (hj.trans (hφ_mono.id_le j)))
          fun _ _ _ ↦ hf_nn _ _)
    have hsum_ω := summable_of_sum_le (fun q ↦ hf_nn q ω) hbd
    exact ⟨hsum_ω, tendsto_nhds_unique ((hsum_ω.hasSum.comp hs_cof).comp hφ_mono.tendsto_atTop) hω⟩
  have hS_lp : MemLp (fun ω ↦ ∑' q, f q ω) (2 * m : ℕ) P :=
    (Lp.memLp Glp).ae_eq (hae.mono fun _ h ↦ h.2.symm)
  have hS_nn (ω : Ω) : 0 ≤ ∑' q, f q ω := tsum_nonneg fun q ↦ hf_nn q ω
  have hS_int := integrable_pow_two_mul_of_memLp_nonneg hm hS_nn hS_lp
  refine ⟨hae.mono fun _ h ↦ h.1, hS_lp, hS_int, ?_⟩
  have hnorm_Glp : ‖Glp‖ ≤ ∑' q, c q := le_of_tendsto
    (continuous_norm.continuousAt.tendsto.comp hsum_lp.hasSum) (.of_forall fun F ↦
      (norm_sum_le F Flp).trans ((Finset.sum_le_sum fun q _ ↦ by
        rw [Lp.norm_toLp (f q) (hf_lp q)]; exact h_le q).trans
        (hc_sum.sum_le_tsum F fun q _ ↦ ENNReal.toReal_nonneg.trans (h_le q))))
  have hnorm_eq : ‖Glp‖ = (∫ ω, (∑' q, f q ω) ^ (2 * m) ∂P) ^ (1 / ((2 * m : ℕ) : ℝ)) := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hae.mono fun _ h ↦ h.2.symm),
      eLpNorm_toReal_eq_integral_rpow hm hS_nn hS_lp.aestronglyMeasurable hS_int]
  have hpow_le := pow_le_pow_left₀ (norm_nonneg Glp) hnorm_Glp (2 * m)
  rwa [hnorm_eq, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (integral_nonneg fun ω ↦
    pow_nonneg (hS_nn ω) _), one_div_mul_cancel (by positivity : ((2 * m : ℕ) : ℝ) ≠ 0),
    Real.rpow_one] at hpow_le

/-- Norm-only shifted Picard series constant `K(m, d, q, T, normA, normB, h, M₀, aOff, bOff)`
depending solely on `(m, d, q, T, normA, normB, h, M₀, aOff, bOff)`. -/
def picardSeriesConst (m d q : ℕ) (T : ℝ≥0) (normA : Fin q → ℝ) (normB h M0 : ℝ)
    (aOff bOff : ℕ) : ℝ :=
  let expInv : ℝ := 1 / ((2 * m : ℕ) : ℝ)
  let C1 : ℝ := (2 : ℝ) ^ (2 * m) * ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
    ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * (m * (2 * m - 1) : ℝ) ^ m *
    ∑ j : Fin q, max (normA j) 0 ^ (2 * m)
  let C2 : ℝ := (2 : ℝ) ^ (2 * m) * max normB 0 ^ (2 * m)
  let T1 : ℝ := max (T : ℝ) 1
  let X1 : ℝ := (2 * max h 0) * C1 ^ expInv * T1 ^ (1 / 2 : ℝ)
  let X2 : ℝ := (2 * max h 0) * C2 ^ expInv * T1
  (∑' k : ℕ × ℕ, max M0 0 * (d : ℝ) ^ (1 / 2 : ℝ) *
    (C1 ^ expInv * T1 ^ (1 / 2 : ℝ)) ^ aOff * (C2 ^ expInv * T1) ^ bOff *
    (X1 ^ k.1 / ((k.1.factorial : ℝ) ^ expInv) *
      (X2 ^ k.2 / ((k.2.factorial : ℝ) ^ expInv)))) ^ (2 * m)

private lemma summable_picardSeriesTerm {m : ℕ} (hm : 1 ≤ m) (d q : ℕ) (T : ℝ≥0)
    (normA : Fin q → ℝ) (normB h M0 : ℝ) (aOff bOff : ℕ) :
    let expInv : ℝ := 1 / ((2 * m : ℕ) : ℝ)
    let C1 : ℝ := (2 : ℝ) ^ (2 * m) * ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
      ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * (m * (2 * m - 1) : ℝ) ^ m *
      ∑ j : Fin q, max (normA j) 0 ^ (2 * m)
    let C2 : ℝ := (2 : ℝ) ^ (2 * m) * max normB 0 ^ (2 * m)
    let T1 : ℝ := max (T : ℝ) 1
    let X1 : ℝ := (2 * max h 0) * C1 ^ expInv * T1 ^ (1 / 2 : ℝ)
    let X2 : ℝ := (2 * max h 0) * C2 ^ expInv * T1
    Summable fun k : ℕ × ℕ ↦ max M0 0 * (d : ℝ) ^ (1 / 2 : ℝ) *
      (C1 ^ expInv * T1 ^ (1 / 2 : ℝ)) ^ aOff * (C2 ^ expInv * T1) ^ bOff *
      (X1 ^ k.1 / ((k.1.factorial : ℝ) ^ expInv) *
        (X2 ^ k.2 / ((k.2.factorial : ℝ) ^ expInv))) := by
  intro expInv C1 C2 T1 X1 X2
  have hC1 : 0 ≤ C1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (by positivity)) (by positivity)) (pow_nonneg (div_nonneg (by positivity) (by linarith)) _))
      (pow_nonneg (by nlinarith) _)) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (le_max_right _ _) _)
  have hC2 : 0 ≤ C2 := mul_nonneg (by positivity) (pow_nonneg (le_max_right _ _) _)
  exact ((summable_pow_div_factorial_rpow' (X := X1) (by positivity) (k := 2 * m)
    (by omega)).mul_of_nonneg (summable_pow_div_factorial_rpow' (X := X2) (by positivity)
    (k := 2 * m) (by omega)) (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _

/-- `picardSeriesConst` is nonnegative. -/
theorem picardSeriesConst_nonneg (m d q : ℕ) (T : ℝ≥0) (normA : Fin q → ℝ)
    (normB h M0 : ℝ) (aOff bOff : ℕ) :
    0 ≤ picardSeriesConst m d q T normA normB h M0 aOff bOff := by
  dsimp only [picardSeriesConst]
  exact (even_two_mul m).pow_nonneg _

/-- `picardSeriesConst` is monotone nondecreasing in `(normA, normB)`. -/
theorem picardSeriesConst_mono {m : ℕ} (hm : 1 ≤ m) (d q : ℕ) (T : ℝ≥0)
    {normA₁ normA₂ : Fin q → ℝ} {normB₁ normB₂ : ℝ}
    (hA : ∀ j, normA₁ j ≤ normA₂ j) (hB : normB₁ ≤ normB₂) (h M0 : ℝ) (aOff bOff : ℕ) :
    picardSeriesConst m d q T normA₁ normB₁ h M0 aOff bOff ≤
      picardSeriesConst m d q T normA₂ normB₂ h M0 aOff bOff := by
  dsimp only [picardSeriesConst]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpref_nn : 0 ≤ (2 : ℝ) ^ (2 * m) * ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
      ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * (m * (2 * m - 1) : ℝ) ^ m :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (by positivity)) (pow_nonneg (div_nonneg (by positivity) (by linarith)) _))
      (pow_nonneg (by nlinarith) _)
  have hC1_nn : 0 ≤ ((2 : ℝ) ^ (2 * m) * ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
      ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * (m * (2 * m - 1) : ℝ) ^ m *
      ∑ j : Fin q, max (normA₁ j) 0 ^ (2 * m)) :=
    mul_nonneg hpref_nn (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (le_max_right _ _) _)
  have hC1 : ((2 : ℝ) ^ (2 * m) * ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
      ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * (m * (2 * m - 1) : ℝ) ^ m *
      ∑ j : Fin q, max (normA₁ j) 0 ^ (2 * m)) ≤
      (2 : ℝ) ^ (2 * m) * ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
      ((2 * m : ℝ) / (2 * m - 1)) ^ (2 * m) * (m * (2 * m - 1) : ℝ) ^ m *
      ∑ j : Fin q, max (normA₂ j) 0 ^ (2 * m) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (hA j)) _) hpref_nn
  have hC2_nn : 0 ≤ (2 : ℝ) ^ (2 * m) * max normB₁ 0 ^ (2 * m) :=
    mul_nonneg (by positivity) (pow_nonneg (le_max_right _ _) _)
  have hC2 : (2 : ℝ) ^ (2 * m) * max normB₁ 0 ^ (2 * m) ≤
      (2 : ℝ) ^ (2 * m) * max normB₂ 0 ^ (2 * m) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hB) _)
      (by positivity)
  have hr1 := Real.rpow_le_rpow hC1_nn hC1 (by positivity : (0 : ℝ) ≤ 1 / ((2 * m : ℕ) : ℝ))
  have hr2 := Real.rpow_le_rpow hC2_nn hC2 (by positivity : (0 : ℝ) ≤ 1 / ((2 * m : ℕ) : ℝ))
  have hr1_nn := Real.rpow_nonneg hC1_nn (1 / ((2 * m : ℕ) : ℝ))
  have hr2_nn := Real.rpow_nonneg hC2_nn (1 / ((2 * m : ℕ) : ℝ))
  refine pow_le_pow_left₀ (tsum_nonneg fun _ ↦ by positivity)
    ((summable_picardSeriesTerm hm d q T normA₁ normB₁ h M0 aOff bOff).tsum_le_tsum (fun k ↦ ?_)
      (summable_picardSeriesTerm hm d q T normA₂ normB₂ h M0 aOff bOff)) _
  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hr1 (by positivity)) _)
    (by positivity))
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hr2 (by positivity)) _)
    (by positivity) (by positivity))
    (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 (by positivity))
        (by positivity)) _) (by positivity))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 (by positivity))
          (by positivity)) _) (by positivity)) (by positivity) (by positivity))
    (by positivity) (by positivity)

/-- Reduces a `2p`-th moment bound (`p ≥ 1` real) to the ceiling integer exponent `2 * ⌈p⌉`
on a probability space via `eLpNorm` exponent monotonicity. -/
theorem integral_rpow_two_mul_le_of_nat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (hp : 1 ≤ p) {Y : Ω → ℝ}
    (hY_nn : ∀ ω, 0 ≤ Y ω) (hY_aem : AEStronglyMeasurable Y P)
    (hY_int : Integrable (fun ω ↦ Y ω ^ (2 * Nat.ceil p)) P) {M : ℝ} (hM_nn : 0 ≤ M)
    (hY_le : ∫ ω, Y ω ^ (2 * Nat.ceil p) ∂P ≤ M) :
    Integrable (fun ω ↦ Y ω ^ (2 * p)) P ∧
      ∫ ω, Y ω ^ (2 * p) ∂P ≤ M ^ (p / (Nat.ceil p : ℝ)) := by
  let m : ℕ := Nat.ceil p
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by linarith)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hpm : p ≤ m := Nat.le_ceil p
  have hY_lp : MemLp Y (2 * m : ℕ) P := memLp_two_mul_of_integrable_pow hm1 hY_nn hY_aem hY_int
  let q : ℝ≥0∞ := ENNReal.ofReal (2 * p)
  have hq_pos : 0 < q := ENNReal.ofReal_pos.mpr (by linarith)
  have hq_ne_top : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = 2 * p := ENNReal.toReal_ofReal (by linarith)
  have hq_le : q ≤ (2 * m : ℕ) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  have hY_int_p : Integrable (fun ω ↦ Y ω ^ (2 * p)) P := by
    simpa only [hq_toReal, Real.norm_of_nonneg (hY_nn _)] using
      (hY_lp.mono_exponent hq_le).integrable_norm_rpow hq_pos.ne' hq_ne_top
  refine ⟨hY_int_p, (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM_nn _)).mp ?_⟩
  have heLp_le : eLpNorm Y q P ≤ eLpNorm Y (2 * m : ℕ) P := by
    simpa [measure_univ] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq_le hY_aem
  have heLp_m_eq : eLpNorm Y (2 * m : ℕ) P ^ ((2 * m : ℕ) : ℝ) =
      ENNReal.ofReal (∫ ω, Y ω ^ (2 * m) ∂P) := by
    have hm0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * m ≠ 0)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 (ENNReal.natCast_ne_top _) hY_aem,
      ENNReal.toReal_natCast, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by positivity : ((2 * m : ℕ) : ℝ) ≠ 0), ENNReal.rpow_one,
      ofReal_integral_eq_lintegral_ofReal hY_int (.of_forall fun ω ↦ pow_nonneg (hY_nn ω) _)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hY_nn ω), ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (hY_nn ω)]
  have heLp_q_eq : eLpNorm Y q P ^ (2 * p) = ENNReal.ofReal (∫ ω, Y ω ^ (2 * p) ∂P) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_pos.ne' hq_ne_top hY_aem, hq_toReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : 2 * p ≠ 0), ENNReal.rpow_one,
      ofReal_integral_eq_lintegral_ofReal hY_int_p
        (.of_forall fun ω ↦ Real.rpow_nonneg (hY_nn ω) _)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hY_nn ω), ENNReal.ofReal_rpow_of_nonneg (hY_nn ω) (by linarith)]
  calc ENNReal.ofReal (∫ ω, Y ω ^ (2 * p) ∂P)
      = eLpNorm Y q P ^ (2 * p) := heLp_q_eq.symm
    _ ≤ eLpNorm Y (2 * m : ℕ) P ^ (2 * p) := ENNReal.rpow_le_rpow heLp_le (by linarith)
    _ = (eLpNorm Y (2 * m : ℕ) P ^ ((2 * m : ℕ) : ℝ)) ^ (p / (m : ℝ)) := by
        rw [← ENNReal.rpow_mul]; congr 1; push_cast; field_simp
    _ = ENNReal.ofReal (∫ ω, Y ω ^ (2 * m) ∂P) ^ (p / (m : ℝ)) := by rw [heLp_m_eq]
    _ ≤ ENNReal.ofReal M ^ (p / (m : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hY_le) (by positivity)
    _ = ENNReal.ofReal (M ^ (p / (m : ℝ))) :=
        ENNReal.ofReal_rpow_of_nonneg hM_nn (by positivity)

private lemma picard_shifted_series_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) (aOff bOff : ℕ) (omitZero : Bool)
    (h_nz : omitZero = false → 1 ≤ aOff + bOff)
    {M : ℕ × ℕ → ℝ} (hM_nn : ∀ k, 0 ≤ M k) {M0 : ℝ} (hM0 : 0 ≤ M0)
    (hM_bd : ∀ k, M k ≤ M0 * (2 : ℝ) ^ (k.1 + k.2)) :
    let coeff (k : ℕ × ℕ) : ℝ :=
      if omitZero = true ∧ k = (0, 0) then 0 else M k * h ^ (k.1 + k.2)
    let G (t : ℝ≥0) (ω : Ω) : ℝ := ∑' k : ℕ × ℕ, coeff k * sSup ((fun r ↦
      Matrix.matrixFrobNorm (picardBivCoeff hW T A B (k.1 + aOff) (k.2 + bOff) r ω)) '' Icc 0 t)
    let K : ℝ := picardSeriesConst p d q T (fun j ↦ procFrobSupNorm P T (A j))
      (procFrobSupNorm P T B) h M0 aOff bOff
    ∀ t ≤ T,
      (∀ᵐ ω ∂P, Summable (fun k : ℕ × ℕ ↦ coeff k * sSup ((fun r ↦ Matrix.matrixFrobNorm
        (picardBivCoeff hW T A B (k.1 + aOff) (k.2 + bOff) r ω)) '' Icc 0 t))) ∧
      Integrable (fun ω ↦ G t ω ^ (2 * p)) P ∧ ∫ ω, G t ω ^ (2 * p) ∂P ≤ K * (t : ℝ) ^ p := by
  have := hW.isProbabilityMeasure; intro coeff G K t ht
  let expInv : ℝ := 1 / ((2 * p : ℕ) : ℝ)
  let C1 := picardDiffConst p d q P T A; let C2 := picardDriftConst p P T B
  let T1 : ℝ := max (T : ℝ) 1
  have hC1 := picardDiffConst_nonneg hp d q P T A; have hC2 := picardDriftConst_nonneg p P T B
  let X1 : ℝ := (2 * h) * C1 ^ expInv * T1 ^ (1 / 2 : ℝ); let X2 : ℝ := (2 * h) * C2 ^ expInv * T1
  let c0 (k : ℕ × ℕ) : ℝ := M0 * (d : ℝ) ^ (1 / 2 : ℝ) *
    (C1 ^ expInv * T1 ^ (1 / 2 : ℝ)) ^ aOff * (C2 ^ expInv * T1) ^ bOff *
    (X1 ^ k.1 / ((k.1.factorial : ℝ) ^ expInv) * (X2 ^ k.2 / ((k.2.factorial : ℝ) ^ expInv)))
  have hc0_sum : Summable c0 := ((summable_pow_div_factorial_rpow' (X := X1) (by positivity)
    (k := 2 * p) (by omega)).mul_of_nonneg (summable_pow_div_factorial_rpow' (X := X2)
    (by positivity) (k := 2 * p) (by omega)) (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)).mul_left _
  have hK_eq : (∑' k, c0 k) ^ (2 * p) = K := by
    dsimp only [K, picardSeriesConst, c0, C1, C2, X1, X2, expInv, T1]
    simp only [picardDiffConst_def, picardDriftConst_def, max_eq_left hh.le, max_eq_left hM0,
      max_eq_left (procFrobSupNorm_nonneg P T _)]
  let S (k : ℕ × ℕ) (ω : Ω) := sSup ((fun r ↦ Matrix.matrixFrobNorm
    (picardBivCoeff hW T A B (k.1 + aOff) (k.2 + bOff) r ω)) '' Icc 0 t)
  let f (k : ℕ × ℕ) (ω : Ω) : ℝ := coeff k * S k ω
  let c (k : ℕ × ℕ) : ℝ := (t : ℝ) ^ (1 / 2 : ℝ) * c0 k
  have hf_nn (k : ℕ × ℕ) (ω : Ω) : 0 ≤ f k ω := by
    by_cases hk : omitZero = true ∧ k = (0, 0)
    · simp only [f, coeff, hk, and_self, ↓reduceIte, zero_mul, le_rfl]
    · simp only [f, coeff, hk, ↓reduceIte]
      exact mul_nonneg (mul_nonneg (hM_nn k) (pow_nonneg hh.le _))
        (sSup_frobNorm_picard_nonneg hW _ _ t ω)
  have hf_lp (k : ℕ × ℕ) : MemLp (f k) (2 * p : ℕ) P :=
    (memLp_two_mul_of_integrable_pow hp (sSup_frobNorm_picard_nonneg hW _ _ t)
      (aestronglyMeasurable_sSup_frob_Icc (fun r _ ↦ ((isStronglyPredictable_picardBivCoeff hW
        hc hA hB (k.1 + aOff) (k.2 + bOff)).stronglyAdapted r).mono (ℱ.le r) |>.measurable)
        ((ae_continuous_picardBivCoeff hW hc hA hB _ _).mono fun _ hω ↦ hω.continuousOn))
      (integral_pow_sSup_frobNorm_picardBivCoeff_le hW hc hA hB _ _ hp ht).1).const_mul _
  have h_le (k : ℕ × ℕ) : (eLpNorm (f k) (2 * p : ℕ) P).toReal ≤ c k := by
    by_cases hk : omitZero = true ∧ k = (0, 0)
    · simp only [f, coeff, hk, and_self, ↓reduceIte, zero_mul]
      rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, eLpNorm_zero, ENNReal.toReal_zero]
      dsimp only [c, c0]; positivity
    · have hk1 : 1 ≤ k.1 + aOff + (k.2 + bOff) := by
        cases ho : omitZero
        · exact (h_nz ho).trans (by omega)
        · rcases k with ⟨a, b⟩; by_contra hno; exact hk ⟨ho, by ext <;> omega⟩
      have hc_nn : 0 ≤ coeff k := by
        simp only [coeff, hk, ↓reduceIte]; exact mul_nonneg (hM_nn k) (pow_nonneg hh.le _)
      have hcoeff_bd : coeff k ≤ M0 * (2 * h) ^ k.1 * (2 * h) ^ k.2 := by
        simp only [coeff, hk, ↓reduceIte]
        exact (mul_le_mul_of_nonneg_right (hM_bd k) (by positivity)).trans_eq
          (by rw [pow_add, pow_add, mul_pow, mul_pow]; ring)
      change (eLpNorm (coeff k • S k) (2 * p : ℕ) P).toReal ≤ c k
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal hc_nn,
        ENNReal.toReal_ofReal hc_nn]
      refine (mul_le_mul hcoeff_bd (eLpNorm_sSup_picardBivCoeff_shift_le hW hc hA hB hp ht
        aOff bOff k hk1) ENNReal.toReal_nonneg (by positivity)).trans_eq ?_
      dsimp [c, c0, X1, X2]; simp_rw [mul_pow]; ring
  obtain ⟨hae_fsum, _, hF_int, hF_le⟩ :=
    memLp_and_integral_pow_tsum_nonneg_le hp hf_nn hf_lp (hc0_sum.mul_left _) h_le
  refine ⟨hae_fsum, hF_int, hF_le.trans_eq ?_⟩
  rw [show ∑' k, c k = (t : ℝ) ^ (1 / 2 : ℝ) * ∑' k, c0 k from tsum_mul_left, mul_pow,
    ← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul t.coe_nonneg,
    show (1 / 2 : ℝ) * ((2 * p : ℕ) : ℝ) = (p : ℝ) by push_cast; ring, Real.rpow_natCast, hK_eq]
  ring

/-- General `L^{2m}` (`1 ≤ m`) running-supremum estimate for shifted bivariate Picard power series
with explicit norm-only constant `picardSeriesConst`. -/
theorem integral_pow_sSup_frob_picard_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) (aOff bOff : ℕ) (omitZero : Bool)
    (h_nz : omitZero = false → 1 ≤ aOff + bOff)
    {M : ℕ × ℕ → ℝ} (hM_nn : ∀ k, 0 ≤ M k) {M0 : ℝ} (hM0 : 0 ≤ M0)
    (hM_bd : ∀ k, M k ≤ M0 * (2 : ℝ) ^ (k.1 + k.2))
    (U : ℂ → ℂ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) (c_scale : ℂ → ℂ → ℝ) (mFn : ℕ × ℕ → ℂ)
    (hU_meas : ∀ ε δ : ℂ, ∀ r ≤ T, Measurable (U ε δ r))
    (hU_cont : ∀ ε δ : ℂ, ∀ᵐ ω ∂P, ContinuousOn (fun u ↦ U ε δ u ω) (Icc 0 T))
    (hU_eq : ∀ ε δ : ℂ, ‖ε‖ ≤ h → ‖δ‖ ≤ h → ∀ᵐ ω ∂P, ∀ u ≤ T, U ε δ u ω = ∑' k : ℕ × ℕ,
      (if omitZero = true ∧ k = (0, 0) then 0 else mFn k * ε ^ k.1 * δ ^ k.2) •
        (picardBivCoeff hW T A B (k.1 + aOff) (k.2 + bOff) u ω).map Complex.ofRealHom)
    (hc_nn : ∀ ε δ : ℂ, 0 ≤ c_scale ε δ)
    (hm_bd : ∀ ε δ : ℂ, ‖ε‖ ≤ h → ‖δ‖ ≤ h → ∀ k : ℕ × ℕ, ¬ (omitZero = true ∧ k = (0, 0)) →
      ‖mFn k * ε ^ k.1 * δ ^ k.2‖ ≤ c_scale ε δ * (M k * h ^ (k.1 + k.2))) :
    let κ : ℝ := picardSeriesConst p d q T (fun j ↦ procFrobSupNorm P T (A j))
      (procFrobSupNorm P T B) h M0 aOff bOff + 1
    ∀ t ≤ T, ∀ ε δ : ℂ, ‖ε‖ ≤ h → ‖δ‖ ≤ h →
      Integrable (fun ω ↦ sSup ((fun u ↦ Matrix.matrixFrobNorm (U ε δ u ω)) '' Icc 0 t) ^
        (2 * p)) P ∧
      ∫ ω, sSup ((fun u ↦ Matrix.matrixFrobNorm (U ε δ u ω)) '' Icc 0 t) ^ (2 * p) ∂P ≤
        κ * (t : ℝ) ^ p * c_scale ε δ ^ (2 * p) := by
  have := hW.isProbabilityMeasure; intro κ t ht ε δ hε hδ
  have hSer := picard_shifted_series_moment_le hW hc hA hB hp hh aOff bOff omitZero
    h_nz hM_nn hM0 hM_bd
  obtain ⟨hae_fsum, hF_int, hF_le⟩ := hSer t ht
  let S (k : ℕ × ℕ) (ω : Ω) := sSup ((fun r ↦ Matrix.matrixFrobNorm
    (picardBivCoeff hW T A B (k.1 + aOff) (k.2 + bOff) r ω)) '' Icc 0 t)
  let coeff (k : ℕ × ℕ) : ℝ :=
    if omitZero = true ∧ k = (0, 0) then 0 else M k * h ^ (k.1 + k.2)
  have hae_cont := ae_continuous_picardBivCoeff hW hc hA hB
  have hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun u ↦ U ε δ u ω) (Icc 0 t) :=
    (hU_cont ε δ).mono fun _ hω ↦ hω.mono (Icc_subset_Icc_right ht)
  have hY_bd : ∀ᵐ ω ∂P, 0 ≤ sSup ((fun u ↦ Matrix.matrixFrobNorm (U ε δ u ω)) '' Icc 0 t) ∧
      sSup ((fun u ↦ Matrix.matrixFrobNorm (U ε δ u ω)) '' Icc 0 t) ≤
        c_scale ε δ * ∑' k : ℕ × ℕ, coeff k * S k ω := by
    filter_upwards [hae_fsum, hY_cont, hU_eq ε δ hε hδ,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ hae_cont a b] with ω hfω hyc hueq hpc
    refine ⟨sSup_frob_Icc_nonneg hyc, csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le, rfl⟩⟩ ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    let term (k : ℕ × ℕ) : Matrix (Fin d) (Fin d) ℂ :=
      (if omitZero = true ∧ k = (0, 0) then 0 else mFn k * ε ^ k.1 * δ ^ k.2) •
        (picardBivCoeff hW T A B (k.1 + aOff) (k.2 + bOff) u ω).map Complex.ofRealHom
    have hterm_bd (k : ℕ × ℕ) :
        Matrix.matrixFrobNorm (term k) ≤ c_scale ε δ * (coeff k * S k ω) := by
      by_cases hk : omitZero = true ∧ k = (0, 0)
      · simp [term, coeff, hk]
      · simp only [term, coeff, hk, ↓reduceIte, Matrix.matrixFrobNorm_smul, frobNorm_ofReal_matrix]
        have hS_bd : Matrix.matrixFrobNorm (picardBivCoeff hW T A B (k.1 + aOff) (k.2 + bOff) u ω) ≤
            S k ω := le_csSup (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp
          (hpc (k.1 + aOff) (k.2 + bOff)))).bddAbove ⟨u, hu, rfl⟩
        exact (mul_le_mul (hm_bd ε δ hε hδ k hk) hS_bd (Matrix.matrixFrobNorm_nonneg _)
          (mul_nonneg (hc_nn ε δ) (mul_nonneg (hM_nn k) (pow_nonneg hh.le _)))).trans_eq
          (by ring)
    have hfn_sum := Summable.of_nonneg_of_le (fun _ ↦ Matrix.matrixFrobNorm_nonneg _) hterm_bd
      (hfω.mul_left _)
    have hm_sum : Summable term :=
      Summable.of_norm_bounded hfn_sum fun k ↦ Matrix.l2_opNorm_le_matrixFrobNorm _
    dsimp only; rw [hueq u (hu.2.trans ht)]
    exact (matrixFrobNorm_tsum_le hm_sum hfn_sum).trans
      ((hfn_sum.tsum_le_tsum hterm_bd (hfω.mul_left _)).trans_eq tsum_mul_left)
  obtain ⟨hY_int, hY_le⟩ := integral_pow_le_mul_of_ae_bd p (hc_nn ε δ)
    (aestronglyMeasurable_sSup_frob_Icc (fun r hr ↦ hU_meas ε δ r (hr.trans ht)) hY_cont)
    hF_int hF_le hY_bd
  refine ⟨hY_int, hY_le.trans ?_⟩; rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [κ]; linarith)
    (pow_nonneg t.coe_nonneg _)) (pow_nonneg (hc_nn ε δ) _)

/-! ### 2. Running-Maximum `L^{2p}` Bound for `X^{ε,δ} - I_d` -/

/-- Explicit norm-only constant for the integer-exponent running-maximum deviation estimate
`paramFlow_sub_one_moment_le_nat`. -/
def paramFlowSubOneConstNat (m d q : ℕ) (T : ℝ≥0) (normA : Fin q → ℝ) (normB h : ℝ) : ℝ :=
  picardSeriesConst m d q T normA normB h h⁻¹ 0 0 + 1

/-- `paramFlowSubOneConstNat` is strictly positive. -/
theorem paramFlowSubOneConstNat_pos (m d q : ℕ) (T : ℝ≥0) (normA : Fin q → ℝ) (normB h : ℝ) :
    0 < paramFlowSubOneConstNat m d q T normA normB h :=
  add_pos_of_nonneg_of_pos (picardSeriesConst_nonneg m d q T normA normB h h⁻¹ 0 0) zero_lt_one

/-- `paramFlowSubOneConstNat` is monotone nondecreasing in `(normA, normB)`. -/
theorem paramFlowSubOneConstNat_mono {m : ℕ} (hm : 1 ≤ m) (d q : ℕ) (T : ℝ≥0)
    {normA₁ normA₂ : Fin q → ℝ} {normB₁ normB₂ : ℝ} (hA : ∀ j, normA₁ j ≤ normA₂ j)
    (hB : normB₁ ≤ normB₂) (h : ℝ) :
    paramFlowSubOneConstNat m d q T normA₁ normB₁ h ≤
      paramFlowSubOneConstNat m d q T normA₂ normB₂ h := by
  dsimp only [paramFlowSubOneConstNat]
  exact add_le_add (picardSeriesConst_mono hm d q T hA hB h h⁻¹ 0 0) le_rfl

/-- Integer-exponent `L^{2m}` (`1 ≤ m`) running-maximum deviation bound with explicit norm-only
constant `paramFlowSubOneConstNat`. -/
theorem paramFlow_sub_one_moment_le_nat {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h) :
    ∀ t ≤ T, ∀ ε δ : ℂ, ‖ε‖ ≤ h → ‖δ‖ ≤ h →
      Integrable (fun ω ↦ sSup ((fun u ↦
        Matrix.matrixFrobNorm (paramFlow hW T A B ε δ u ω - 1)) '' Icc 0 t) ^ (2 * m)) P ∧
      ∫ ω, sSup ((fun u ↦ Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ u ω - 1)) '' Icc 0 t) ^ (2 * m) ∂P ≤
        paramFlowSubOneConstNat m d q T (fun j ↦ procFrobSupNorm P T (A j))
          (procFrobSupNorm P T B) h * (t : ℝ) ^ m * (‖ε‖ + ‖δ‖) ^ (2 * m) := by
  have hae_reg := ae_summable_and_continuous_paramFlow hW hc hA hB
  exact integral_pow_sSup_frob_picard_sum_le hW hc hA hB hm hh 0 0 true (fun hno ↦ by simp at hno)
    (M := fun _ ↦ h⁻¹) (fun _ ↦ by positivity) (M0 := h⁻¹) (by positivity)
    (fun _ ↦ le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    (fun ε δ u ω ↦ paramFlow hW T A B ε δ u ω - 1) (fun ε δ ↦ ‖ε‖ + ‖δ‖) (fun _ ↦ 1)
    (fun ε δ r _ ↦ ((measurable_paramFlow hW hc hA hB ε δ r).mono (ℱ.le r) le_rfl).sub
      measurable_const)
    (fun ε δ ↦ hae_reg.mono fun ω hω ↦ ((hω.2.2.1.comp (continuous_id.prodMk
      (continuous_const (y := WithLp.toLp 2 (ε, δ))))).sub continuous_const).continuousOn)
    (fun ε δ _ _ ↦ hae_reg.mono fun ω hreg u hu ↦ by
      let term (k : ℕ × ℕ) : Matrix (Fin d) (Fin d) ℂ := (ε ^ k.1 * δ ^ k.2) •
        (picardBivCoeff hW T A B k.1 k.2 u ω).map Complex.ofRealHom
      have h00 : term (0, 0) = 1 := by simp [term, picardBivCoeff_zero_zero]
      have hsum : Summable term := by
        simpa only [term, min_eq_left hu] using summable_biv_picard_term hW hreg.1 hreg.2.1 ε δ u
      rw [paramFlow_def]; simp_rw [min_eq_left hu]
      rw [← h00, ← tsum_ite_eq (0, 0) (fun _ ↦ term (0, 0)), ← hsum.tsum_sub
        (summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk ↦ by simp at hk; simp [hk])]
      exact tsum_congr fun k ↦ by by_cases hk : k = (0, 0) <;> simp [hk, h00, term])
    (fun ε δ ↦ by positivity) fun ε δ hε hδ k hk ↦ by
      have hk' : k ≠ (0, 0) := fun heq ↦ hk ⟨rfl, heq⟩
      rw [one_mul, norm_mul, norm_pow, norm_pow]
      have hnz : 1 ≤ k.1 + k.2 := by
        rcases k with ⟨a, b⟩; by_contra hno; apply hk'; ext <;> omega
      rw [← pow_pred_eq_inv_mul hh.ne' hnz]; rcases k with ⟨_ | a', b⟩
      · rcases b with _ | b'; · exact absurd rfl hk'
        simp only [pow_zero, one_mul, pow_succ', zero_add, Nat.add_sub_cancel]
        exact mul_le_mul (le_add_of_nonneg_left (norm_nonneg ε))
          (pow_le_pow_left₀ (norm_nonneg _) hδ b') (by positivity) (by positivity)
      · rw [pow_succ', show a' + 1 + b - 1 = a' + b by omega, pow_add]
        exact (mul_le_mul (le_add_of_nonneg_right (norm_nonneg δ)) (mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) hε a') (pow_le_pow_left₀ (norm_nonneg _) hδ b)
          (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq' (by ring)

/-- Uniform `L^{2p}` (`1 ≤ p`, real) running-maximum deviation bound `\eqref{eq:estimates_Xepsdel}`
in Lemma 2.10: for `t ≤ T` and `‖ε‖, ‖δ‖ ≤ h`,
`E[(sup_{u ∈ [0, t]} ‖X^{ε,δ}_u - I_d‖_F)^{2p}] ≤ κ t^p (‖ε‖ + ‖δ‖)^{2p}`. -/
theorem paramFlow_sub_one_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) {p : ℝ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ≤ T, ∀ ε δ : ℂ, ‖ε‖ ≤ h → ‖δ‖ ≤ h →
      Integrable (fun ω ↦ sSup ((fun u ↦
        Matrix.matrixFrobNorm (paramFlow hW T A B ε δ u ω - 1)) '' Icc 0 t) ^ (2 * p)) P ∧
      ∫ ω, sSup ((fun u ↦ Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ u ω - 1)) '' Icc 0 t) ^ (2 * p) ∂P ≤
        κ * (t : ℝ) ^ p * (‖ε‖ + ‖δ‖) ^ (2 * p) := by
  have := hW.isProbabilityMeasure
  let m : ℕ := Nat.ceil p
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by linarith)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  let κ₀ : ℝ := paramFlowSubOneConstNat m d q T (fun j ↦ procFrobSupNorm P T (A j))
    (procFrobSupNorm P T B) h
  have hκ₀ : 0 < κ₀ := paramFlowSubOneConstNat_pos m d q T _ _ h
  refine ⟨κ₀ ^ (p / (m : ℝ)), Real.rpow_pos_of_pos hκ₀ _, fun t ht ε δ hε hδ ↦ ?_⟩
  obtain ⟨hint, hle⟩ := paramFlow_sub_one_moment_le_nat hW hc hA hB hm1 hh t ht ε δ hε hδ
  have hae_reg := ae_summable_and_continuous_paramFlow hW hc hA hB
  let Y (ω : Ω) : ℝ :=
    sSup ((fun u ↦ Matrix.matrixFrobNorm (paramFlow hW T A B ε δ u ω - 1)) '' Icc 0 t)
  have hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun u ↦ paramFlow hW T A B ε δ u ω - 1) (Icc 0 t) :=
    hae_reg.mono fun ω hω ↦ ((hω.2.2.1.comp (continuous_id.prodMk
      (continuous_const (y := WithLp.toLp 2 (ε, δ))))).sub continuous_const).continuousOn
  have hY_nn (ω : Ω) : 0 ≤ Y ω := by
    by_cases hbd : BddAbove
        ((fun u ↦ Matrix.matrixFrobNorm (paramFlow hW T A B ε δ u ω - 1)) '' Icc 0 t)
    · exact (Matrix.matrixFrobNorm_nonneg _).trans (le_csSup hbd ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
    · dsimp only [Y]; rw [Real.sSup_of_not_bddAbove hbd]
  have hY_aem : AEStronglyMeasurable Y P := aestronglyMeasurable_sSup_frob_Icc
    (fun r _ ↦ ((measurable_paramFlow hW hc hA hB ε δ r).mono (ℱ.le r) le_rfl).sub
      measurable_const) hY_cont
  obtain ⟨hint_p, hle_p⟩ := integral_rpow_two_mul_le_of_nat hp hY_nn hY_aem hint
    (by positivity) hle
  refine ⟨hint_p, hle_p.trans_eq ?_⟩
  have ht_pow : ((t : ℝ) ^ m) ^ (p / (m : ℝ)) = (t : ℝ) ^ p := by
    rw [← Real.rpow_natCast (t : ℝ) m, ← Real.rpow_mul t.coe_nonneg]; congr 1; field_simp
  have hnorm_pow : ((‖ε‖ + ‖δ‖) ^ (2 * m)) ^ (p / (m : ℝ)) = (‖ε‖ + ‖δ‖) ^ (2 * p) := by
    rw [← Real.rpow_natCast (‖ε‖ + ‖δ‖) (2 * m), ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; field_simp
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hκ₀.le (by positivity),
    show (Nat.ceil p : ℝ) = (m : ℝ) from rfl, ht_pow, hnorm_pow]

/-! ### 3. Space-Time Hölder Moment Estimate `\eqref{eq:estimates_holder_eps_delta}` -/

private lemma paramFlow_param_diff_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ≤ T, ∀ ε δ ε' δ' : ℂ,
      ‖ε‖ ≤ h → ‖δ‖ ≤ h → ‖ε'‖ ≤ h → ‖δ'‖ ≤ h →
      Integrable (fun ω ↦ Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ t ω - paramFlow hW T A B ε' δ' t ω) ^ (2 * p)) P ∧
      ∫ ω, Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ t ω - paramFlow hW T A B ε' δ' t ω) ^ (2 * p) ∂P ≤
        κ * (‖ε - ε'‖ + ‖δ - δ'‖) ^ (2 * p) := by
  have := hW.isProbabilityMeasure
  let K : ℝ := picardSeriesConst p d q T (fun j ↦ procFrobSupNorm P T (A j))
    (procFrobSupNorm P T B) h h⁻¹ 0 0
  have hK : 0 ≤ K := picardSeriesConst_nonneg p d q T _ _ h h⁻¹ 0 0
  have hSer := picard_shifted_series_moment_le hW hc hA hB hp hh 0 0 true
    (fun hno ↦ by simp at hno) (M := fun k ↦ ((k.1 : ℝ) + k.2) * h⁻¹) (fun _ ↦ by positivity)
    (M0 := h⁻¹) (by positivity) fun k ↦
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (k.1 + k.2).lt_two_pow_self.le)
        (by positivity)).trans_eq (mul_comm _ _)
  refine ⟨K * (T : ℝ) ^ p + 1, by positivity, fun t ht ε δ ε' δ' hε hδ hε' hδ' ↦ ?_⟩
  obtain ⟨hae_fsum, hF_int, hF_le⟩ := hSer t ht
  let S (k : ℕ × ℕ) (ω : Ω) :=
    sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B k.1 k.2 r ω)) '' Icc 0 t)
  let coeff (k : ℕ × ℕ) : ℝ :=
    if true = true ∧ k = (0, 0) then 0 else ((k.1 : ℝ) + k.2) * h⁻¹ * h ^ (k.1 + k.2)
  have hae_reg := ae_summable_and_continuous_paramFlow hW hc hA hB
  have hY_bd : ∀ᵐ ω ∂P, 0 ≤ Matrix.matrixFrobNorm
      (paramFlow hW T A B ε δ t ω - paramFlow hW T A B ε' δ' t ω) ∧
      Matrix.matrixFrobNorm (paramFlow hW T A B ε δ t ω - paramFlow hW T A B ε' δ' t ω) ≤
        (‖ε - ε'‖ + ‖δ - δ'‖) * ∑' k : ℕ × ℕ, coeff k * S k ω := by
    filter_upwards [hae_fsum, hae_reg] with ω hfω hreg
    refine ⟨Matrix.matrixFrobNorm_nonneg _, ?_⟩
    let term₁ (k : ℕ × ℕ) : Matrix (Fin d) (Fin d) ℂ := (ε ^ k.1 * δ ^ k.2) •
      (picardBivCoeff hW T A B k.1 k.2 (min t T) ω).map Complex.ofRealHom
    let term₂ (k : ℕ × ℕ) : Matrix (Fin d) (Fin d) ℂ := (ε' ^ k.1 * δ' ^ k.2) •
      (picardBivCoeff hW T A B k.1 k.2 (min t T) ω).map Complex.ofRealHom
    have hterm_bd (k : ℕ × ℕ) : Matrix.matrixFrobNorm (term₁ k - term₂ k) ≤
        (‖ε - ε'‖ + ‖δ - δ'‖) * (coeff k * S k ω) := by
      rw [show term₁ k - term₂ k = (ε ^ k.1 * δ ^ k.2 - ε' ^ k.1 * δ' ^ k.2) •
        (picardBivCoeff hW T A B k.1 k.2 (min t T) ω).map Complex.ofRealHom from by
          dsimp [term₁, term₂]; rw [sub_smul],
        Matrix.matrixFrobNorm_smul, frobNorm_ofReal_matrix, min_eq_left ht]
      by_cases hk : k = (0, 0)
      · subst hk; simp [coeff]
      · simp only [coeff, hk, and_false, ↓reduceIte]
        have hS_bd : Matrix.matrixFrobNorm (picardBivCoeff hW T A B k.1 k.2 t ω) ≤ S k ω :=
          le_csSup (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp
            (hreg.2.1 k.1 k.2))).bddAbove ⟨t, right_mem_Icc.mpr zero_le, rfl⟩
        have hnz : 1 ≤ k.1 + k.2 := by
          rcases k with ⟨a, b⟩; by_contra hno; apply hk; ext <;> omega
        exact ((mul_le_mul (norm_biv_monomial_sub_le hε hδ hε' hδ' k.1 k.2) hS_bd
          (Matrix.matrixFrobNorm_nonneg _) (by positivity)).trans_eq
          (by rw [pow_pred_eq_inv_mul hh.ne' hnz]; ring))
    have hsum_fn := Summable.of_nonneg_of_le (fun _ ↦ Matrix.matrixFrobNorm_nonneg _) hterm_bd
      (hfω.mul_left _)
    have hm₁ := summable_biv_picard_term hW hreg.1 hreg.2.1 ε δ t
    have hm₂ := summable_biv_picard_term hW hreg.1 hreg.2.1 ε' δ' t
    rw [paramFlow_def, paramFlow_def, ← hm₁.tsum_sub hm₂]
    exact (matrixFrobNorm_tsum_le (hm₁.sub hm₂) hsum_fn).trans
      ((hsum_fn.tsum_le_tsum hterm_bd (hfω.mul_left _)).trans_eq tsum_mul_left)
  obtain ⟨hY_int, hY_le⟩ := integral_pow_le_mul_of_ae_bd p (by positivity)
    (Matrix.continuous_matrixFrobNorm.measurable.comp (((measurable_paramFlow hW hc hA hB ε δ
      t).mono (ℱ.le t) le_rfl).sub ((measurable_paramFlow hW hc hA hB ε' δ' t).mono (ℱ.le t)
      le_rfl))).aestronglyMeasurable hF_int hF_le hY_bd
  refine ⟨hY_int, hY_le.trans ?_⟩; rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.coe_nonneg
    (NNReal.coe_le_coe.mpr ht) p) hK).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)

private lemma measurable_matItoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {H : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ j a b, BrownianIntegrable ℱ P (fun u ω ↦ H j u ω a b)) (r : ℝ≥0) :
    Measurable (matItoIntegral hW H r) :=
  measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ by
    simp_rw [matItoIntegral_apply]
    exact ((hW.isStronglyPredictable_indepMultiIto hc (fun j ↦ hH j a b)).stronglyAdapted r
      |>.mono (ℱ.le r)).measurable

private lemma integral_pow_two_mul_mat_ito_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {H : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ j a b, BrownianIntegrable ℱ P (fun u ω ↦ H j u ω a b))
    {m : ℕ} (hm : 1 ≤ m) {s t : ℝ≥0} (hst : s ≤ t) {C : Fin q → ℝ} {G : Ω → ℝ}
    (hG_int : Integrable (fun ω ↦ G ω ^ (2 * m)) P)
    (hH_bd : ∀ j, ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc s t)).prod P),
      Matrix.matrixFrobNorm (H j p.1 p.2) ≤ C j * G p.2) :
    Integrable (fun ω ↦ Matrix.matrixFrobNorm
      (matItoIntegral hW H t ω - matItoIntegral hW H s ω) ^ (2 * m)) P ∧
    ∫ ω, Matrix.matrixFrobNorm
        (matItoIntegral hW H t ω - matItoIntegral hW H s ω) ^ (2 * m) ∂P ≤
      ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) * (m * (2 * m - 1) : ℝ) ^ m *
        (∑ j : Fin q, C j ^ (2 * m)) * (∫ ω, G ω ^ (2 * m) ∂P) * ((t : ℝ) - (s : ℝ)) ^ m := by
  have := hW.isProbabilityMeasure; have := isFiniteMeasure_nnvolume_Ioc t
  have hfin_Ioc : IsFiniteMeasure (nnvolume.restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let I_jab (j : Fin q) (a b : Fin d) (r : ℝ≥0) (ω : Ω) : ℝ :=
    (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun u ω' ↦ H j u ω' a b) r ω
  let D_jab (j : Fin q) (a b : Fin d) (ω : Ω) : ℝ := I_jab j a b t ω - I_jab j a b s ω
  have hdom_j (j : Fin q) : Integrable (fun p : ℝ≥0 × Ω ↦ (C j * G p.2) ^ (2 * m))
      ((nnvolume.restrict (Ioc s t)).prod P) :=
    ((integrable_const (1 : ℝ)).mul_prod (hG_int.const_mul (C j ^ (2 * m)))).congr
      (.of_forall fun p ↦ by dsimp only; rw [one_mul, mul_pow])
  have hInt_jab (j : Fin q) (a b : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦
      (H j p.1 p.2 a b) ^ (2 * m)) ((nnvolume.restrict (Ioc s t)).prod P) := by
    refine (hdom_j j).mono' ((((hH j a b).1.mono
      ℱ.predictable_le_prod).aestronglyMeasurable).pow (2 * m)) ((hH_bd j).mono fun p hp ↦ ?_)
    rw [Real.norm_of_nonneg ((even_two_mul m).pow_nonneg _), ← (even_two_mul m).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (((Real.norm_eq_abs _ ▸
      Matrix.norm_apply_le_l2_opNorm (H j p.1 p.2) a b : |H j p.1 p.2 a b| ≤ _).trans
      (Matrix.l2_opNorm_le_matrixFrobNorm _)).trans hp) (2 * m)
  have hmax_jab (j : Fin q) (a b : Fin d) := integral_pow_two_mul_itoIntegral_sub_le
    (hW.coord_isFilteredPreBrownianReal j) (hc j) (hH j a b) hm hst (hInt_jab j a b)
  have hint_b (j : Fin q) (a : Fin d) :=
    integrable_finsetSum Finset.univ fun b _ ↦ (hmax_jab j a b).1
  have hint_a (j : Fin q) := integrable_finsetSum Finset.univ fun a _ ↦ hint_b j a
  let dom (ω : Ω) : ℝ := ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
    ∑ j : Fin q, ∑ a : Fin d, ∑ b : Fin d, D_jab j a b ω ^ (2 * m)
  have hdom_int : Integrable dom P :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hint_a j).const_mul _
  let diff (ω : Ω) := matItoIntegral hW H t ω - matItoIntegral hW H s ω
  have hpw (ω : Ω) : Matrix.matrixFrobNorm (diff ω) ^ (2 * m) ≤ dom ω := by
    have hsq : Matrix.matrixFrobNorm (diff ω) ^ 2 =
        ∑ idx : Fin d × Fin d, (∑ j : Fin q, D_jab j idx.1 idx.2 ω) ^ 2 := by
      rw [Matrix.matrixFrobNorm_sq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show diff ω a b = ∑ j : Fin q, D_jab j a b ω from by
        simp only [diff, Matrix.sub_apply, matItoIntegral_apply, indepMultiIto_apply,
          ← Finset.sum_sub_distrib]; rfl, Real.norm_eq_abs, sq_abs]
    have hsum_ab (a b : Fin d) : (∑ j : Fin q, D_jab j a b ω) ^ (2 * m) ≤
        (q : ℝ) ^ (2 * m - 1) * ∑ j : Fin q, D_jab j a b ω ^ (2 * m) := by
      refine (((even_two_mul m).pow_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
        (Finset.abs_sum_le_sum_abs _ _) _)).trans ?_
      simpa only [Finset.card_univ, Fintype.card_fin, (even_two_mul m).pow_abs] using
        finset_sum_pow_le' (n := 2 * m) Finset.univ (fun j ↦ |D_jab j a b ω|)
          (fun _ _ ↦ abs_nonneg _) (by omega)
    calc Matrix.matrixFrobNorm (diff ω) ^ (2 * m)
        = (Matrix.matrixFrobNorm (diff ω) ^ 2) ^ m := by rw [← pow_mul]
      _ ≤ ((d * d : ℕ) : ℝ) ^ (m - 1) *
            ∑ idx : Fin d × Fin d, ((∑ j : Fin q, D_jab j idx.1 idx.2 ω) ^ 2) ^ m := by
          rw [hsq]; simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
            finset_sum_pow_le' (n := m) Finset.univ (fun idx : Fin d × Fin d ↦
              (∑ j : Fin q, D_jab j idx.1 idx.2 ω) ^ 2) (fun _ _ ↦ sq_nonneg _) hm
      _ = ((d * d : ℕ) : ℝ) ^ (m - 1) *
            ∑ a : Fin d, ∑ b : Fin d, (∑ j : Fin q, D_jab j a b ω) ^ (2 * m) := by
          rw [Fintype.sum_prod_type]; simp_rw [← pow_mul]
      _ ≤ ((d * d : ℕ) : ℝ) ^ (m - 1) * ∑ a : Fin d, ∑ b : Fin d,
            ((q : ℝ) ^ (2 * m - 1) * ∑ j : Fin q, D_jab j a b ω ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
            Finset.sum_le_sum fun b _ ↦ hsum_ab a b) (by positivity)
      _ = dom ω := by
          dsimp only [dom]; simp_rw [← Finset.mul_sum, ← mul_assoc]
          exact congrArg _ ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm)
  have hint_lhs : Integrable (fun ω ↦ Matrix.matrixFrobNorm (diff ω) ^ (2 * m)) P :=
    hdom_int.mono' ((Matrix.continuous_matrixFrobNorm.measurable.comp
      ((measurable_matItoIntegral hW hc hH t).sub
        (measurable_matItoIntegral hW hc hH s))).pow_const (2 * m)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (Matrix.matrixFrobNorm_nonneg _) _)]; exact hpw ω)
  refine ⟨hint_lhs, ?_⟩
  have hdom_eq : ∫ ω, dom ω ∂P = ((d * d : ℕ) : ℝ) ^ (m - 1) * (q : ℝ) ^ (2 * m - 1) *
      ∑ j : Fin q, ∑ a : Fin d, ∑ b : Fin d, ∫ ω, D_jab j a b ω ^ (2 * m) ∂P := by
    dsimp only [dom]; rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hint_a j]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [integral_finsetSum Finset.univ fun a _ ↦ hint_b j a]
    exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum Finset.univ fun b _ ↦ (hmax_jab j a b).1
  have hj_le (j : Fin q) : ∑ a : Fin d, ∑ b : Fin d, ∫ ω, D_jab j a b ω ^ (2 * m) ∂P ≤
      C j ^ (2 * m) * ((m * (2 * m - 1) : ℝ) ^ m * (∫ ω, G ω ^ (2 * m) ∂P) *
        ((t : ℝ) - (s : ℝ)) ^ m) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hts_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    have h_entry_sum : (∑ a : Fin d, ∑ b : Fin d, ∫ u in Ioc s t, ∫ ω, H j u ω a b ^ (2 * m) ∂P
        ∂nnvolume) = ∫ p : ℝ≥0 × Ω, (∑ a : Fin d, ∑ b : Fin d, H j p.1 p.2 a b ^ (2 * m))
        ∂((nnvolume.restrict (Ioc s t)).prod P) := by
      simp_rw [← integral_prod _ (hInt_jab j _ _),
        ← integral_finsetSum Finset.univ fun b _ ↦ hInt_jab j _ b]
      rw [← integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ hInt_jab j a b]
    have h_frob_le (p : ℝ≥0 × Ω) : ∑ a : Fin d, ∑ b : Fin d, H j p.1 p.2 a b ^ (2 * m) ≤
        Matrix.matrixFrobNorm (H j p.1 p.2) ^ (2 * m) := by
      let x (idx : Fin d × Fin d) : ℝ := H j p.1 p.2 idx.1 idx.2 ^ 2
      have hterm (idx : Fin d × Fin d) :
          x idx ^ m ≤ x idx * (∑ k : Fin d × Fin d, x k) ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg (H j p.1 p.2 k.1 k.2))
            (Finset.mem_univ idx)) (m - 1)) (sq_nonneg _)
      rw [show (∑ a : Fin d, ∑ b : Fin d, H j p.1 p.2 a b ^ (2 * m)) =
          ∑ idx : Fin d × Fin d, x idx ^ m from by
            rw [Fintype.sum_prod_type]; simp_rw [x, ← pow_mul]]
      refine (Finset.sum_le_sum fun idx _ ↦ hterm idx).trans_eq ?_
      rw [← Finset.sum_mul, ← pow_succ', show m - 1 + 1 = m by omega, Fintype.sum_prod_type,
        show (∑ a : Fin d, ∑ b : Fin d, x (a, b)) = Matrix.matrixFrobNorm (H j p.1 p.2) ^ 2 by
          rw [Matrix.matrixFrobNorm_sq]; simp [x], ← pow_mul]
    have hdom_eval : ∫ p : ℝ≥0 × Ω, (C j * G p.2) ^ (2 * m)
        ∂((nnvolume.restrict (Ioc s t)).prod P) =
        ((t : ℝ) - (s : ℝ)) * C j ^ (2 * m) * ∫ ω, G ω ^ (2 * m) ∂P := by
      rw [integral_prod _ (hdom_j j)]
      simp_rw [mul_pow, integral_const_mul, integral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply_univ, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hst]; ring
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ (hmax_jab j a b).2).trans ?_
    simp_rw [← Finset.mul_sum, h_entry_sum]
    refine (mul_le_mul_of_nonneg_left ((integral_mono_ae (integrable_finsetSum Finset.univ
      fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ hInt_jab j a b) (hdom_j j)
      ((hH_bd j).mono fun p hp ↦ (h_frob_le p).trans (pow_le_pow_left₀
        (Matrix.matrixFrobNorm_nonneg _) hp _))).trans_eq hdom_eval)
      (mul_nonneg (pow_nonneg (by nlinarith) _) (pow_nonneg hts_nn _))).trans_eq ?_
    rw [show ((t : ℝ) - (s : ℝ)) ^ m = ((t : ℝ) - (s : ℝ)) ^ (m - 1) * ((t : ℝ) - (s : ℝ)) by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]]
    ring
  exact (integral_mono hint_lhs hdom_int hpw).trans (hdom_eq.le.trans ((mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun j _ ↦ hj_le j).trans_eq (by rw [← Finset.sum_mul]))
    (by positivity)).trans_eq (by ring)))

private lemma integrable_pow_two_mul_add_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} (m : ℕ) (U V : Ω → Matrix (Fin d) (Fin d) ℂ)
    {W : Ω → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_eq : ∀ᵐ ω ∂P, W ω = U ω + V ω)
    (hU_int : Integrable (fun ω ↦ Matrix.matrixFrobNorm (U ω) ^ (2 * m)) P)
    (hV_int : Integrable (fun ω ↦ Matrix.matrixFrobNorm (V ω) ^ (2 * m)) P) {A B : ℝ}
    (hA : ∫ ω, Matrix.matrixFrobNorm (U ω) ^ (2 * m) ∂P ≤ A)
    (hB : ∫ ω, Matrix.matrixFrobNorm (V ω) ^ (2 * m) ∂P ≤ B) :
    Integrable (fun ω ↦ Matrix.matrixFrobNorm (W ω) ^ (2 * m)) P ∧
    ∫ ω, Matrix.matrixFrobNorm (W ω) ^ (2 * m) ∂P ≤ (2 : ℝ) ^ (2 * m) * (A + B) := by
  have hpw : ∀ᵐ ω ∂P, Matrix.matrixFrobNorm (W ω) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) *
      (Matrix.matrixFrobNorm (U ω) ^ (2 * m) + Matrix.matrixFrobNorm (V ω) ^ (2 * m)) :=
    hW_eq.mono fun ω hω ↦ by
      rw [hω]; exact (pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
        (Matrix.matrixFrobNorm_add_le _ _) _).trans
        (add_pow_two_mul_le m (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _))
  have hint : Integrable (fun ω ↦ Matrix.matrixFrobNorm (W ω) ^ (2 * m)) P :=
    ((hU_int.add hV_int).const_mul ((2 : ℝ) ^ (2 * m))).mono'
      ((Matrix.continuous_matrixFrobNorm.measurable.comp hW_meas).pow_const
        (2 * m)).aestronglyMeasurable
      (hpw.mono fun ω hbd ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (Matrix.matrixFrobNorm_nonneg _) _)]; exact hbd)
  refine ⟨hint, (integral_mono_ae hint ((hU_int.add hV_int).const_mul _) hpw).trans ?_⟩
  rw [integral_const_mul]; simp only [Pi.add_apply]; rw [integral_add hU_int hV_int]
  exact mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)

private lemma paramFlow_time_diff_moment_le_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ ε' δ' : ℂ, ‖ε'‖ ≤ h → ‖δ'‖ ≤ h →
      Integrable (fun ω ↦ Matrix.matrixFrobNorm
        (paramFlow hW T A B ε' δ' t ω - paramFlow hW T A B ε' δ' s ω) ^ (2 * p)) P ∧
      ∫ ω, Matrix.matrixFrobNorm
        (paramFlow hW T A B ε' δ' t ω - paramFlow hW T A B ε' δ' s ω) ^ (2 * p) ∂P ≤
        κ * ((t : ℝ) - (s : ℝ)) ^ p := by
  have := hW.isProbabilityMeasure
  let GT (ω : Ω) : ℝ := ∑' k : ℕ × ℕ, h ^ (k.1 + k.2) *
    sSup ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B k.1 k.2 r ω)) '' Icc 0 T)
  obtain ⟨hae_GT_sum, hGT_lp⟩ :=
    memLp_tsum_sSup_frobNorm_picardBivCoeff hW hc hA hB hp le_rfl hh.le
  have hGT_nn (ω : Ω) : 0 ≤ GT ω :=
    tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hh.le _) (sSup_frobNorm_picard_nonneg hW k.1 k.2 T ω)
  have hGT_int := integrable_pow_two_mul_of_memLp_nonneg hp hGT_nn hGT_lp
  have hB_nn := procFrobSupNorm_nonneg P T B; let Kmom : ℝ := ∫ ω, GT ω ^ (2 * p) ∂P
  have hKmom_nn : 0 ≤ Kmom := integral_nonneg fun ω ↦ pow_nonneg (hGT_nn ω) _
  let Kdrift : ℝ := ((d : ℝ) * h * procFrobSupNorm P T B) ^ (2 * p) * (T : ℝ) ^ p * Kmom
  let Cito : ℝ := 2 * (2 : ℝ) ^ (2 * p) * ((d * d : ℕ) : ℝ) ^ (p - 1) * (q : ℝ) ^ (2 * p - 1) *
    (p * (2 * p - 1) : ℝ) ^ p * (∑ j : Fin q, (h * procFrobSupNorm P T (A j)) ^ (2 * p)) * Kmom
  let κ : ℝ := (2 : ℝ) ^ (2 * p) * (Kdrift + Cito) + 1
  have hCito_nn : 0 ≤ Cito := mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (pow_nonneg (by nlinarith [(by exact_mod_cast hp : (1 : ℝ) ≤ p)]) _))
    (Finset.sum_nonneg fun j _ ↦ pow_nonneg (mul_nonneg hh.le
      (procFrobSupNorm_nonneg P T (A j))) _)) hKmom_nn
  have hKdrift_nn : 0 ≤ Kdrift := by positivity
  refine ⟨κ, by positivity, fun s t hst ht ε' δ' hε' hδ' ↦ ?_⟩
  let X := paramFlow hW T A B ε' δ'
  have hae_reg := ae_summable_and_continuous_paramFlow hW hc hA hB
  have hX_ad : ∀ u ≤ T, Measurable[ℱ u] (X u) := fun u _ ↦ measurable_paramFlow hW hc hA hB ε' δ' u
  have hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun u ↦ X u ω) (Icc 0 T) := hae_reg.mono fun ω hω ↦
    (hω.2.2.1.comp (continuous_id.prodMk
      (continuous_const (y := WithLp.toLp 2 (ε', δ'))))).continuousOn
  have hae_X_bd : ∀ᵐ ω ∂P, ∀ u ≤ T, Matrix.matrixFrobNorm (X u ω) ≤ GT ω := by
    filter_upwards [hae_GT_sum, hae_reg] with ω hGsum hreg u hu
    let term (k : ℕ × ℕ) : Matrix (Fin d) (Fin d) ℂ := (ε' ^ k.1 * δ' ^ k.2) •
      (picardBivCoeff hW T A B k.1 k.2 (min u T) ω).map Complex.ofRealHom
    have hterm_bd (k : ℕ × ℕ) : Matrix.matrixFrobNorm (term k) ≤ h ^ (k.1 + k.2) * sSup
        ((fun r ↦ Matrix.matrixFrobNorm (picardBivCoeff hW T A B k.1 k.2 r ω)) '' Icc 0 T) := by
      dsimp [term]; rw [Matrix.matrixFrobNorm_smul, norm_mul, norm_pow, norm_pow,
        frobNorm_ofReal_matrix, min_eq_left hu, pow_add]
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hε' k.1)
        (pow_le_pow_left₀ (norm_nonneg _) hδ' k.2) (by positivity) (by positivity))
        (le_csSup (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp
          (hreg.2.1 k.1 k.2))).bddAbove ⟨u, ⟨zero_le, hu⟩, rfl⟩)
        (Matrix.matrixFrobNorm_nonneg _) (by positivity)
    have hfn_sum :=
      Summable.of_nonneg_of_le (fun _ ↦ Matrix.matrixFrobNorm_nonneg _) hterm_bd hGsum
    rw [show X u ω = ∑' k, term k from paramFlow_def hW T A B ε' δ' u ω]
    exact (matrixFrobNorm_tsum_le (summable_biv_picard_term hW hreg.1 hreg.2.1 ε' δ' u)
      hfn_sum).trans (hfn_sum.tsum_le_tsum hterm_bd hGsum)
  let X_pred := predictableLeftSample (fun u ω ↦ X (min u T) ω)
  have hX_pred_sp : IsStronglyPredictable ℱ X_pred := isStronglyPredictable_predictableLeftSample
    fun u ↦ ((hX_ad (min u T) (min_le_right u T)).mono (ℱ.mono (min_le_left u T))
      le_rfl).stronglyMeasurable
  have hX_pred_eq : ∀ᵐ ω ∂P, ∀ u ∈ Icc 0 T, X_pred u ω = X u ω :=
    hX_cont.mono fun ω hcω u hu ↦ by
      have hc_cap : Continuous (fun v : ℝ≥0 ↦ X (min v T) ω) := hcω.comp_continuous
        (continuous_id.min continuous_const) fun v ↦ ⟨zero_le, min_le_right v T⟩
      dsimp only [X_pred]; rw [predictableLeftSample_eq_of_continuous hc_cap u, min_eq_left hu.2]
  have hX_pred_cont := (hX_cont.and hX_pred_eq).mono fun ω ⟨hcω, heq⟩ ↦ hcω.congr heq
  have hX_pred_sup_int : Integrable
      (fun ω ↦ sSup ((fun u ↦ Matrix.matrixFrobNorm (X_pred u ω)) '' Icc 0 T) ^ 2) P := by
    obtain ⟨hX_lp, _, _⟩ :=
      paramFlow_memLp_partialSum_tendsto hW hc hA hB (m := 1) le_rfl le_rfl ε' δ'
    exact (by simpa using (memLp_two_iff_integrable_sq hX_lp.aestronglyMeasurable).mp hX_lp :
      Integrable (fun ω ↦ sSup ((fun u ↦ Matrix.matrixFrobNorm (X u ω)) '' Icc 0 T) ^ 2) P).congr
      (hX_pred_eq.mono fun ω heq ↦ by
        dsimp only; congr 2; exact Set.image_congr fun u hu ↦ by rw [heq u hu])
  have hbi_diff (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖) (j : Fin q) (a b : Fin d) :
      BrownianIntegrable ℱ P (fun u ω ↦ φ (paramDiffIntegrand ℱ T A ε' X j u ω a b)) := by
    have hbi_cl : BrownianIntegrable ℱ P (fun u ω ↦
        φ ((ε' • (clampedPredMatrix ℱ P T (A j) u ω).map Complex.ofRealHom * X_pred u ω) a b)) :=
      by simpa only [show (⇑(algebraMap ℝ ℂ) : ℝ → ℂ) = ⇑Complex.ofRealHom from by ext x; simp]
        using brownianIntegrable_clamped_mul_clm T (hA j) hX_pred_sp hX_pred_cont
          hX_pred_sup_int ε' φ hφ a b
    have hloc := locallyBrownianIntegrable_paramDiff_clm hA ε' hX_ad hX_cont φ hφ j a b
    refine ⟨hloc.1, fun S ↦ (hbi_cl.2 S).ae_eq ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hmset := measurableSet_eq_fun (hbi_cl.1.mono ℱ.predictable_le_prod).measurable
      (hloc.1.mono ℱ.predictable_le_prod).measurable
    refine (Measure.ae_prod_iff_ae_ae hmset).mpr ((Measure.ae_ae_comm hmset).mpr ?_)
    filter_upwards [ae_progToPred_eq_clamped_and_self (hA j)] with ω hω
    rw [ae_restrict_iff' measurableSet_Icc] at hω
    rw [timeMeasure_def, ← nnvolume_def, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hω] with u hu _
    dsimp only [Function.uncurry]; rw [paramDiffIntegrand_def]; by_cases huT : u ≤ T
    · simp only [huT, ↓reduceIte]; obtain ⟨h1, h2⟩ := hu ⟨zero_le, huT⟩; rw [h2, ← h1]
    · simp [huT, (frobNorm_clampedPredMatrix_le ℱ P T (A j) u ω).2 (not_le.mp huT)]
  let Hre_mat (j : Fin q) (u : ℝ≥0) (ω) := (paramDiffIntegrand ℱ T A ε' X j u ω).map Complex.re
  let Him_mat (j : Fin q) (u : ℝ≥0) (ω) := (paramDiffIntegrand ℱ T A ε' X j u ω).map Complex.im
  have hbi_re (j : Fin q) (a b : Fin d) :
      BrownianIntegrable ℱ P (fun u ω ↦ Hre_mat j u ω a b) := by
    simpa only [Hre_mat, Matrix.map_apply, ← Complex.reCLM_apply] using
      hbi_diff Complex.reCLM Complex.abs_re_le_norm j a b
  have hbi_im (j : Fin q) (a b : Fin d) :
      BrownianIntegrable ℱ P (fun u ω ↦ Him_mat j u ω a b) := by
    simpa only [Him_mat, Matrix.map_apply, ← Complex.imCLM_apply] using
      hbi_diff Complex.imCLM Complex.abs_im_le_norm j a b
  let I_re := matItoIntegral hW Hre_mat; let I_im := matItoIntegral hW Him_mat
  let itoMat (r : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℂ :=
    (I_re r ω).map Complex.ofRealHom + Complex.I • (I_im r ω).map Complex.ofRealHom
  have hito_eq : ∀ᵐ ω ∂P, ∀ r : ℝ≥0,
      matLocalItoIntegralComplex hW (paramDiffIntegrand ℱ T A ε' X) r ω = itoMat r ω := by
    filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
      (hW.multiLocalItoIntegral_eq_indepMultiIto_indist hc (fun j ↦ hbi_re j a b)).and
      (hW.multiLocalItoIntegral_eq_indepMultiIto_indist hc (fun j ↦ hbi_im j a b))] with ω h r
    ext a b; simp only [matLocalItoIntegralComplex_apply, itoMat, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, smul_eq_mul, I_re, I_im,
      matItoIntegral_apply]; have hre := (h a b).1 r; have him := (h a b).2 r
    change (multiLocalItoIntegral hW (fun j u ω' ↦ Hre_mat j u ω' a b) r ω : ℂ) +
        Complex.I * (multiLocalItoIntegral hW (fun j u ω' ↦ Him_mat j u ω' a b) r ω : ℂ) = _
    rw [hre, him]
  have hae_diff_bd (j : Fin q) : ∀ᵐ q' : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc s t)).prod P),
      Matrix.matrixFrobNorm (paramDiffIntegrand ℱ T A ε' X j q'.1 q'.2) ≤
        (h * procFrobSupNorm P T (A j)) * GT q'.2 := by
    have hle_m :
        ((nnvolume.restrict (Ioc s t)).prod P) ≤ ((nnvolume.restrict (Icc 0 T)).prod P) :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans
        (Icc_subset_Icc zero_le ht)) le_rfl) le_rfl
    have hnull :
        ((nnvolume.restrict (Ioc s t)).prod P) ((Ioc s t)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self]; simp
    filter_upwards [(progToPredMatrix_ae_eq_prod P T
        (isBoundedProgMatrixProcess_def ℱ P T (A j) ▸ hA j).1).filter_mono (ae_mono hle_m),
      (clampedPredMatrix_ae_eq_prod (hA j)).filter_mono (ae_mono hle_m),
      Measure.quasiMeasurePreserving_snd.ae hX_cont,
      Measure.quasiMeasurePreserving_snd.ae hae_X_bd, compl_mem_ae_iff.mpr hnull]
      with ⟨u, ω⟩ hp_eq hc_eq hcX hXbd hmem
    dsimp only [Function.uncurry] at hp_eq hc_eq hcX hXbd ⊢
    have huT : u ≤ T := (by by_contra hnot; exact hmem ⟨hnot, trivial⟩ : u ∈ Ioc s t).2.trans ht
    have hc_cap : Continuous (fun v : ℝ≥0 ↦ X (min v T) ω) := hcX.comp_continuous
      (continuous_id.min continuous_const) fun v ↦ ⟨zero_le, min_le_right v T⟩
    simp only [paramDiffIntegrand_def, huT, ↓reduceIte]
    rw [hp_eq, ← hc_eq, predictableLeftSample_eq_of_continuous hc_cap u,
      min_eq_left huT, Matrix.smul_mul, Matrix.matrixFrobNorm_smul]
    exact (mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans (mul_le_mul
      ((frobNorm_ofReal_matrix _).symm ▸ (frobNorm_clampedPredMatrix_le ℱ P T (A j) u ω).1)
      (hXbd u huT) (Matrix.matrixFrobNorm_nonneg _) (procFrobSupNorm_nonneg P T (A j))))
      (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε'
        (procFrobSupNorm_nonneg P T (A j))) (hGT_nn ω)).trans_eq' (mul_assoc _ _ _))
  obtain ⟨hint_re, hbd_re⟩ := integral_pow_two_mul_mat_ito_sub_le hW hc hbi_re hp hst hGT_int
    fun j ↦ (hae_diff_bd j).mono fun q' hq' ↦ (frobNorm_re_le _).trans hq'
  obtain ⟨hint_im, hbd_im⟩ := integral_pow_two_mul_mat_ito_sub_le hW hc hbi_im hp hst hGT_int
    fun j ↦ (hae_diff_bd j).mono fun q' hq' ↦ (frobNorm_im_le _).trans hq'
  have hito_meas (r : ℝ≥0) : Measurable (itoMat r) :=
    (continuous_map_ofRealMatrix.measurable.comp (measurable_matItoIntegral hW hc hbi_re r)).add
      ((continuous_const_smul Complex.I).measurable.comp
        (continuous_map_ofRealMatrix.measurable.comp (measurable_matItoIntegral hW hc hbi_im r)))
  obtain ⟨hito_int, hito_mom⟩ :
      Integrable (fun ω ↦ Matrix.matrixFrobNorm (itoMat t ω - itoMat s ω) ^ (2 * p)) P ∧
      ∫ ω, Matrix.matrixFrobNorm (itoMat t ω - itoMat s ω) ^ (2 * p) ∂P ≤
        Cito * ((t : ℝ) - (s : ℝ)) ^ p := by
    obtain ⟨hi, hle⟩ := integrable_pow_two_mul_add_le p
      (fun ω ↦ (I_re t ω - I_re s ω).map Complex.ofRealHom)
      (fun ω ↦ Complex.I • (I_im t ω - I_im s ω).map Complex.ofRealHom)
      ((hito_meas t).sub (hito_meas s)) (.of_forall fun ω ↦ by ext a b; simp [itoMat]; ring)
      (by simpa only [frobNorm_ofReal_matrix] using hint_re)
      (by simpa only [Matrix.matrixFrobNorm_smul, Complex.norm_I, one_mul,
        frobNorm_ofReal_matrix] using hint_im)
      (by simpa only [frobNorm_ofReal_matrix] using hbd_re)
      (by simpa only [Matrix.matrixFrobNorm_smul, Complex.norm_I, one_mul,
        frobNorm_ofReal_matrix] using hbd_im)
    exact ⟨hi, hle.trans_eq (by dsimp only [Cito, Kmom]; ring)⟩
  let driftDiff (ω : Ω) : Matrix (Fin d) (Fin d) ℂ :=
    matTimeIntegral (fun r ↦ δ' • (B r ω).map Complex.ofRealHom * X r ω) t -
      matTimeIntegral (fun r ↦ δ' • (B r ω).map Complex.ofRealHom * X r ω) s
  have hB_meas : Measurable (Function.uncurry (clampedPredMatrix ℱ P T B)) :=
    ((isStronglyPredictable_clampedPredMatrix P T
      (isBoundedProgMatrixProcess_def ℱ P T B ▸ hB).1).mono ℱ.predictable_le_prod).measurable
  have hae_drift : ∀ᵐ ω ∂P, Matrix.matrixFrobNorm (driftDiff ω) ≤
      (d : ℝ) * h * procFrobSupNorm P T B * ((t : ℝ) - (s : ℝ)) * GT ω := by
    filter_upwards [ae_progToPred_eq_clamped_and_self hB, hX_cont, hae_X_bd] with ω hBeq hcX hXbd
    let M (r : ℝ≥0) := δ' • (clampedPredMatrix ℱ P T B r ω).map Complex.ofRealHom * X r ω
    have hM_bd (r : ℝ≥0) (hr : r ≤ T) :
        Matrix.matrixFrobNorm (M r) ≤ h * procFrobSupNorm P T B * GT ω := by
      dsimp only [M]; rw [Matrix.smul_mul, Matrix.matrixFrobNorm_smul]
      exact (mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans (mul_le_mul
        ((frobNorm_ofReal_matrix _).symm ▸ (frobNorm_clampedPredMatrix_le ℱ P T B r ω).1)
        (hXbd r hr) (Matrix.matrixFrobNorm_nonneg _) hB_nn)) (norm_nonneg δ')).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ' hB_nn)
          (hGT_nn ω)).trans_eq' (mul_assoc _ _ _))
    have hBeq_Iic :
        (fun r ↦ δ' • (B r ω).map Complex.ofRealHom * X r ω) =ᵐ[nnvolume.restrict (Iic t)] M := by
      rw [ae_restrict_iff' measurableSet_Icc] at hBeq
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iic]
      exact hBeq.mono fun r hr hrt ↦ by dsimp only [M]; rw [(hr ⟨zero_le, hrt.trans ht⟩).2]
    have hint_t (a b : Fin d) : IntegrableOn (fun r ↦ M r a b) (Iic t) nnvolume := by
      have := isFiniteMeasure_nnvolume_Iic t
      have hM_meas : AEMeasurable M (nnvolume.restrict (Iic t)) :=
        (continuous_mul.measurable.comp_aemeasurable ((((continuous_const_smul δ').comp
          continuous_map_ofRealMatrix).measurable.comp_aemeasurable (hB_meas.comp
          (measurable_id.prodMk measurable_const)).aemeasurable).prodMk ((hcX.mono (fun _ hr ↦
          ⟨zero_le, hr.trans ht⟩ : Iic t ⊆ Icc 0 T)).aemeasurable measurableSet_Iic)))
      exact (integrable_const (h * procFrobSupNorm P T B * GT ω)).mono'
        (((continuous_apply b).comp (continuous_apply a : Continuous
          (fun N : Matrix (Fin d) (Fin d) ℂ ↦ N a))).measurable.comp_aemeasurable
          hM_meas).aestronglyMeasurable ((ae_restrict_mem measurableSet_Iic).mono fun r hr ↦
          ((Matrix.norm_apply_le_l2_opNorm (M r) a b).trans
            (Matrix.l2_opNorm_le_matrixFrobNorm _)).trans (hM_bd r (hr.trans ht)))
    have h_entry (a b : Fin d) :
        ‖driftDiff ω a b‖ ≤ h * procFrobSupNorm P T B * GT ω * ((t : ℝ) - (s : ℝ)) := by
      have hint_Ioc := (hint_t a b).mono_set (Ioc_subset_Iic_self (a := s) (b := t))
      have hsplit : Iic t = Iic s ∪ Ioc s t := by
        ext r; simp only [mem_union, mem_Iic, mem_Ioc]
        exact ⟨fun h ↦ (le_or_gt r s).imp id (⟨·, h⟩), fun h ↦ h.elim (·.trans hst) (·.2)⟩
      rw [show driftDiff ω a b = ∫ r in Ioc s t, M r a b ∂nnvolume by
        dsimp only [driftDiff]; rw [matTimeIntegral_congr_ae hBeq_Iic, matTimeIntegral_congr_ae
          (hBeq_Iic.filter_mono (ae_mono (Measure.restrict_mono (Iic_subset_Iic.mpr hst)
            le_rfl))), Matrix.sub_apply, matTimeIntegral_apply, matTimeIntegral_apply, hsplit,
          setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            ((hint_t a b).mono_set (Iic_subset_Iic.mpr hst)) hint_Ioc, add_sub_cancel_left]]
      have := isFiniteMeasure_nnvolume_Ioc t
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hint_Ioc.norm
        ((integrable_const _).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left zero_le)
          le_rfl)) ((ae_restrict_mem measurableSet_Ioc).mono fun r hrm ↦
          ((Matrix.norm_apply_le_l2_opNorm (M r) a b).trans
            (Matrix.l2_opNorm_le_matrixFrobNorm _)).trans (hM_bd r (hrm.2.trans ht)))).trans_eq
        ?_)
      rw [setIntegral_const, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal,
        NNReal.coe_sub hst, smul_eq_mul, mul_comm]
    exact (frobNorm_le_dim_mul_of_entries (mul_nonneg (mul_nonneg (mul_nonneg hh.le hB_nn)
      (hGT_nn ω)) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))) h_entry).trans_eq (by ring)
  have hae_split : ∀ᵐ ω ∂P, X t ω - X s ω = driftDiff ω + (itoMat t ω - itoMat s ω) := by
    filter_upwards [(paramFlow_isParamLinearSDESolution hW hc hA hB ε' δ').ae_integral_eq,
      hito_eq] with ω hsol hito
    have ht_eq := hsol t ht; have hs_eq := hsol s (hst.trans ht)
    rw [hito t] at ht_eq; rw [hito s] at hs_eq; dsimp only [driftDiff, X]; rw [ht_eq, hs_eq]; abel
  have hdrift_aem : AEStronglyMeasurable (fun ω ↦ Matrix.matrixFrobNorm (driftDiff ω)) P :=
    ((Matrix.continuous_matrixFrobNorm.measurable.comp (((hX_ad t ht).mono (ℱ.le t) le_rfl).sub
      ((hX_ad s (hst.trans ht)).mono (ℱ.le s) le_rfl) |>.sub
      ((hito_meas t).sub (hito_meas s)))).aestronglyMeasurable).congr (hae_split.mono
      fun ω hω ↦ by simp only [Function.comp_apply, Pi.sub_apply, hω, add_sub_cancel_right])
  have hts_nn : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  obtain ⟨hdrift_int, hdrift_le⟩ := integral_pow_le_mul_of_ae_bd p (by positivity) hdrift_aem
    hGT_int (le_refl Kmom) (hae_drift.mono fun ω hbd ↦ ⟨Matrix.matrixFrobNorm_nonneg _, hbd⟩)
  have hdrift_mom : ∫ ω, Matrix.matrixFrobNorm (driftDiff ω) ^ (2 * p) ∂P ≤
      Kdrift * ((t : ℝ) - (s : ℝ)) ^ p := by
    refine hdrift_le.trans ?_; rw [mul_pow]
    have hts2 : ((t : ℝ) - (s : ℝ)) ^ (2 * p) ≤ (T : ℝ) ^ p * ((t : ℝ) - (s : ℝ)) ^ p := by
      rw [two_mul, pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hts_nn
        (by linarith [s.coe_nonneg, NNReal.coe_le_coe.mpr ht]) p) (pow_nonneg hts_nn p)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts2 (by positivity))
      hKmom_nn).trans_eq (by dsimp only [Kdrift]; ring)
  obtain ⟨hY_int, hY_le⟩ := integrable_pow_two_mul_add_le p driftDiff
    (fun ω ↦ itoMat t ω - itoMat s ω) (((hX_ad t ht).mono (ℱ.le t) le_rfl).sub
      ((hX_ad s (hst.trans ht)).mono (ℱ.le s) le_rfl))
    hae_split hdrift_int hito_int hdrift_mom hito_mom
  refine ⟨hY_int, hY_le.trans ?_⟩
  dsimp only [κ]; rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hts_nn p)

private lemma paramFlow_holder_moment_le_nat {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) {p : ℕ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s t : ℝ≥0, s ≤ T → t ≤ T → ∀ ε δ ε' δ' : ℂ,
      ‖ε‖ ≤ h → ‖δ‖ ≤ h → ‖ε'‖ ≤ h → ‖δ'‖ ≤ h →
      Integrable (fun ω ↦ Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ t ω - paramFlow hW T A B ε' δ' s ω) ^ (2 * p)) P ∧
      ∫ ω, Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ t ω - paramFlow hW T A B ε' δ' s ω) ^ (2 * p) ∂P ≤
        κ * (|(t : ℝ) - (s : ℝ)| ^ p + (‖ε - ε'‖ + ‖δ - δ'‖) ^ (2 * p)) := by
  obtain ⟨κ₁, hκ₁, hpar⟩ := paramFlow_param_diff_moment_le hW hc hA hB hp hh
  obtain ⟨κ₂, hκ₂, htim⟩ := paramFlow_time_diff_moment_le_of_le hW hc hA hB hp hh
  refine ⟨(2 : ℝ) ^ (2 * p) * (κ₁ + κ₂), by positivity,
    fun s t hs ht ε δ ε' δ' hε hδ hε' hδ' ↦ ?_⟩
  let X := paramFlow hW T A B; obtain ⟨hp_int, hp_le⟩ := hpar t ht ε δ ε' δ' hε hδ hε' hδ'
  have ht_pair : Integrable (fun ω ↦ Matrix.matrixFrobNorm (X ε' δ' t ω - X ε' δ' s ω) ^ (2 * p))
      P ∧ ∫ ω, Matrix.matrixFrobNorm (X ε' δ' t ω - X ε' δ' s ω) ^ (2 * p) ∂P ≤
        κ₂ * |(t : ℝ) - (s : ℝ)| ^ p := by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
      exact htim s t hst ht ε' δ' hε' hδ'
    · obtain ⟨hi, hle⟩ := htim t s hts hs ε' δ' hε' hδ'
      simp_rw [show ∀ ω, Matrix.matrixFrobNorm (X ε' δ' t ω - X ε' δ' s ω) =
          Matrix.matrixFrobNorm (X ε' δ' s ω - X ε' δ' t ω)
        from fun ω ↦ by rw [← neg_sub, Matrix.matrixFrobNorm_neg]]
      rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hts)), neg_sub]; exact ⟨hi, hle⟩
  obtain ⟨hint, hle⟩ := integrable_pow_two_mul_add_le p
    (fun ω ↦ X ε δ t ω - X ε' δ' t ω) (fun ω ↦ X ε' δ' t ω - X ε' δ' s ω)
    (((measurable_paramFlow hW hc hA hB ε δ t).mono (ℱ.le t) le_rfl).sub
      ((measurable_paramFlow hW hc hA hB ε' δ' s).mono (ℱ.le s) le_rfl))
    (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply, X]; abel) hp_int ht_pair.1 hp_le ht_pair.2
  have h1 : κ₁ * (‖ε - ε'‖ + ‖δ - δ'‖) ^ (2 * p) + κ₂ * |(t : ℝ) - (s : ℝ)| ^ p ≤
      (κ₁ + κ₂) * (|(t : ℝ) - (s : ℝ)| ^ p + (‖ε - ε'‖ + ‖δ - δ'‖) ^ (2 * p)) := by
    linarith [mul_nonneg hκ₁.le (pow_nonneg (abs_nonneg _) p : 0 ≤ |(t : ℝ) - (s : ℝ)| ^ p),
      mul_nonneg hκ₂.le
        (pow_nonneg (by positivity) (2 * p) : 0 ≤ (‖ε - ε'‖ + ‖δ - δ'‖) ^ (2 * p))]
  exact ⟨hint, hle.trans ((mul_le_mul_of_nonneg_left h1
    (pow_nonneg zero_le_two (2 * p))).trans_eq (mul_assoc _ _ _).symm)⟩

/-- Space-time `L^{2p}` (`1 ≤ p`, real) Hölder moment estimate
(`\eqref{eq:estimates_holder_eps_delta}`) in Lemma 2.10: for `s, t ≤ T` and
`‖ε‖, ‖δ‖, ‖ε'‖, ‖δ'‖ ≤ h`,
`E[‖X^{ε,δ}_t - X^{ε',δ'}_s‖_F^{2p}] ≤ κ (|t - s|^p + (‖ε - ε'‖ + ‖δ - δ'‖)^{2p})`. -/
theorem paramFlow_holder_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) {p : ℝ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s t : ℝ≥0, s ≤ T → t ≤ T → ∀ ε δ ε' δ' : ℂ,
      ‖ε‖ ≤ h → ‖δ‖ ≤ h → ‖ε'‖ ≤ h → ‖δ'‖ ≤ h →
      Integrable (fun ω ↦ Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ t ω - paramFlow hW T A B ε' δ' s ω) ^ (2 * p)) P ∧
      ∫ ω, Matrix.matrixFrobNorm
        (paramFlow hW T A B ε δ t ω - paramFlow hW T A B ε' δ' s ω) ^ (2 * p) ∂P ≤
        κ * (|(t : ℝ) - (s : ℝ)| ^ p + (‖ε - ε'‖ + ‖δ - δ'‖) ^ (2 * p)) := by
  have := hW.isProbabilityMeasure
  let m : ℕ := Nat.ceil p
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by linarith)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  obtain ⟨κ₀, hκ₀, hnat⟩ := paramFlow_holder_moment_le_nat hW hc hA hB hm1 hh
  refine ⟨2 * κ₀ ^ (p / (m : ℝ)), by positivity, fun s t hs ht ε δ ε' δ' hε hδ hε' hδ' ↦ ?_⟩
  obtain ⟨hint, hle⟩ := hnat s t hs ht ε δ ε' δ' hε hδ hε' hδ'
  let Y (ω : Ω) : ℝ := Matrix.matrixFrobNorm
    (paramFlow hW T A B ε δ t ω - paramFlow hW T A B ε' δ' s ω)
  have hY_aem : AEStronglyMeasurable Y P := (Matrix.continuous_matrixFrobNorm.measurable.comp
    (((measurable_paramFlow hW hc hA hB ε δ t).mono (ℱ.le t) le_rfl).sub
      ((measurable_paramFlow hW hc hA hB ε' δ' s).mono (ℱ.le s) le_rfl))).aestronglyMeasurable
  obtain ⟨hint_p, hle_p⟩ := integral_rpow_two_mul_le_of_nat hp
    (fun _ ↦ Matrix.matrixFrobNorm_nonneg _) hY_aem hint (by positivity) hle
  refine ⟨hint_p, hle_p.trans ?_⟩
  let a : ℝ := |(t : ℝ) - (s : ℝ)| ^ m
  let b : ℝ := (‖ε - ε'‖ + ‖δ - δ'‖) ^ (2 * m)
  have ha : 0 ≤ a := pow_nonneg (abs_nonneg _) _
  have hb : 0 ≤ b := pow_nonneg (by positivity) _
  have hsum : (a + b) ^ (p / (m : ℝ)) ≤ 2 * (a ^ (p / (m : ℝ)) + b ^ (p / (m : ℝ))) := by
    have h2 : (a + b) ^ (p / (m : ℝ)) ≤ (2 * max a b) ^ (p / (m : ℝ)) :=
      Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b])
        (by positivity)
    have h2r : (2 : ℝ) ^ (p / (m : ℝ)) ≤ 2 := by
      calc (2 : ℝ) ^ (p / (m : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one hm_pos).mpr (Nat.le_ceil p))
        _ = 2 := Real.rpow_one 2
    have hmax : max a b ^ (p / (m : ℝ)) ≤ a ^ (p / (m : ℝ)) + b ^ (p / (m : ℝ)) := by
      rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]]
      · exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
      · exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
    calc (a + b) ^ (p / (m : ℝ))
        ≤ (2 : ℝ) ^ (p / (m : ℝ)) * max a b ^ (p / (m : ℝ)) :=
            h2.trans_eq (Real.mul_rpow zero_le_two (le_max_iff.mpr (Or.inl ha)))
      _ ≤ 2 * (a ^ (p / (m : ℝ)) + b ^ (p / (m : ℝ))) :=
            mul_le_mul h2r hmax (Real.rpow_nonneg (le_max_iff.mpr (Or.inl ha)) _) zero_le_two
  have ha_eq : a ^ (p / (m : ℝ)) = |(t : ℝ) - (s : ℝ)| ^ p := by
    dsimp only [a]; rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; field_simp
  have hb_eq : b ^ (p / (m : ℝ)) = (‖ε - ε'‖ + ‖δ - δ'‖) ^ (2 * p) := by
    dsimp only [b]; rw [← Real.rpow_natCast _ (2 * m), ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; field_simp
  rw [show (Nat.ceil p : ℝ) = (m : ℝ) from rfl, Real.mul_rpow hκ₀.le (add_nonneg ha hb)]
  refine (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hκ₀.le _)).trans_eq ?_
  rw [ha_eq, hb_eq]; ring

end Papers.arxiv_2001_01098

end
end
