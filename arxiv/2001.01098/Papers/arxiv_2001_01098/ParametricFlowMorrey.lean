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

public import Papers.arxiv_2001_01098.BallMorrey
public import Papers.arxiv_2001_01098.ParametricFlowEstimates

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.BrownianMotion.BesselProcess
import Papers.arxiv_2001_01098.ParametricFlowRegularity
import Papers.arxiv_2001_01098.ParametricFlowSDE
import Papers.arxiv_2001_01098.ParametricLinearSDE

/-!
# Derivative Moment Bounds, Counterexample, and Morrey Ball Estimate for `paramFlow`

Documents and refutes the literal origin exponent in `\eqref{eq:derestimates_Xepsdel}`
(`derestimates_Xepsdel_literal_false`), proves the sharp uniform `O(t^p)` (`1 ≤ p`, real)
derivative moment bound (`paramFlowDeriv_moment_le`), and deduces the Morrey `p = 3` ball `L^2`
expectation estimate (`integral_sq_sSup_frobNorm_paramFlow_sub_one_ball_le`) with explicit
norm-only constant `magnusConvBallConst` for Theorem 1.1 Part (iii) (`arXiv:2001.01098v5`).

## Main declarations

- `Papers.arxiv_2001_01098.paramFlowDerivConstNat`
- `Papers.arxiv_2001_01098.paramFlowDeriv_moment_le_nat`
- `Papers.arxiv_2001_01098.paramFlowDeriv_moment_le`
- `Papers.arxiv_2001_01098.derestimates_Xepsdel_literal_false`
- `Papers.arxiv_2001_01098.magnusConvBallConst`
- `Papers.arxiv_2001_01098.magnusConvBallConst_pos`
- `Papers.arxiv_2001_01098.magnusConvBallConst_mono`
- `Papers.arxiv_2001_01098.integral_sq_sSup_frobNorm_paramFlow_sub_one_ball_le`

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`, Lemma 2.10
  `\eqref{eq:derestimates_Xepsdel}`, lines 1755–1764, and proof of `\label{th:convergence}`
  Part (iii), lines 1926–2016).

## Source notes

- **Origin-exponent repair for `\eqref{eq:derestimates_Xepsdel}` (`magnus_final.tex:1758-1763`)**:
  The literal published right-hand side `κ t^p (|ε| + |δ|)^p` vanishes at `(ε, δ) = (0, 0)`, which
  is false (`derestimates_Xepsdel_literal_false` on `piGluedWienerProcess (Fin 1)` with `d = 1`,
  `q = 1`, `A ≡ 1`, `B ≡ 0`, `T = 1`, `p = 1`). Replacing it by `κ t^p` yields the sharp uniform
  estimate `paramFlowDeriv_moment_le` valid on all of `|ε|, |δ| ≤ h` including the origin.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

/-! ### 1. Sharp Derivative `L^{2p}` Moment Bounds and Counterexample -/

/-- Explicit norm-only constant for the integer-exponent derivative moment estimate
`paramFlowDeriv_moment_le_nat`. -/
def paramFlowDerivConstNat (m d q : ℕ) (T : ℝ≥0) (normA : Fin q → ℝ) (normB h : ℝ) : ℝ :=
  (picardSeriesConst m d q T normA normB h 2 1 0 + 1) +
    (picardSeriesConst m d q T normA normB h 2 0 1 + 1)

/-- `paramFlowDerivConstNat` is strictly positive. -/
theorem paramFlowDerivConstNat_pos (m d q : ℕ) (T : ℝ≥0) (normA : Fin q → ℝ) (normB h : ℝ) :
    0 < paramFlowDerivConstNat m d q T normA normB h :=
  add_pos (add_pos_of_nonneg_of_pos (picardSeriesConst_nonneg m d q T normA normB h 2 1 0)
    zero_lt_one) (add_pos_of_nonneg_of_pos (picardSeriesConst_nonneg m d q T normA normB h 2 0 1)
    zero_lt_one)

/-- `paramFlowDerivConstNat` is monotone nondecreasing in `(normA, normB)`. -/
theorem paramFlowDerivConstNat_mono {m : ℕ} (hm : 1 ≤ m) (d q : ℕ) (T : ℝ≥0)
    {normA₁ normA₂ : Fin q → ℝ} {normB₁ normB₂ : ℝ} (hA : ∀ j, normA₁ j ≤ normA₂ j)
    (hB : normB₁ ≤ normB₂) (h : ℝ) :
    paramFlowDerivConstNat m d q T normA₁ normB₁ h ≤
      paramFlowDerivConstNat m d q T normA₂ normB₂ h := by
  dsimp only [paramFlowDerivConstNat]
  exact add_le_add (add_le_add (picardSeriesConst_mono hm d q T hA hB h 2 1 0) le_rfl)
    (add_le_add (picardSeriesConst_mono hm d q T hA hB h 2 0 1) le_rfl)

private lemma paramFlowDeriv_component_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B)
    {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h) (isEps : Bool) :
    let F := if isEps then paramFlowEpsDeriv hW T A B else paramFlowDelDeriv hW T A B
    let aOff : ℕ := if isEps then 1 else 0
    let bOff : ℕ := if isEps then 0 else 1
    let κ : ℝ := picardSeriesConst m d q T (fun j ↦ procFrobSupNorm P T (A j))
      (procFrobSupNorm P T B) h 2 aOff bOff + 1
    ∀ t ≤ T, ∀ ε δ : ℂ, ‖ε‖ ≤ h → ‖δ‖ ≤ h →
      Integrable (fun ω ↦ sSup ((fun s ↦ Matrix.matrixFrobNorm (F ε δ s ω)) '' Icc 0 t) ^
        (2 * m)) P ∧
      ∫ ω, sSup ((fun s ↦ Matrix.matrixFrobNorm (F ε δ s ω)) '' Icc 0 t) ^ (2 * m) ∂P ≤
        κ * (t : ℝ) ^ m := by
  intro F aOff bOff κ t ht ε δ hε hδ
  let mFn (k : ℕ × ℕ) : ℂ := if isEps then (k.1 : ℂ) + 1 else (k.2 : ℂ) + 1
  have hae_reg := ae_summable_and_continuous_paramFlow hW hc hA hB
  have hmFn_bd (k : ℕ × ℕ) : ‖mFn k‖ ≤ (2 : ℝ) ^ (k.1 + k.2 + 1) := by
    have hnb (n : ℕ) : ‖((n : ℂ) + 1)‖ ≤ (2 : ℝ) ^ (n + 1) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
      exact_mod_cast (n + 1).lt_two_pow_self.le
    cases isEps <;> simpa [mFn] using (hnb _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hbd := integral_pow_sSup_frob_picard_sum_le hW hc hA hB hm hh aOff bOff false
    (fun _ ↦ by cases isEps <;> simp [aOff, bOff]) (M := fun k ↦ (2 : ℝ) ^ (k.1 + k.2 + 1))
    (fun _ ↦ by positivity) (M0 := 2) (by positivity) (fun k ↦ (pow_succ' (2 : ℝ) _).le)
    F (fun _ _ ↦ 1) mFn
    (fun ε δ r _ ↦ by
      cases isEps
      · exact (measurable_paramFlowDelDeriv hW hc hA hB ε δ r).mono (ℱ.le r) le_rfl
      · exact (measurable_paramFlowEpsDeriv hW hc hA hB ε δ r).mono (ℱ.le r) le_rfl)
    (fun ε δ ↦ hae_reg.mono fun ω hω ↦ by
      cases isEps
      · exact (hω.2.2.2.2.1.comp (continuous_id.prodMk
          (continuous_const (y := WithLp.toLp 2 (ε, δ))))).continuousOn
      · exact (hω.2.2.2.1.comp (continuous_id.prodMk
          (continuous_const (y := WithLp.toLp 2 (ε, δ))))).continuousOn)
    (fun ε δ _ _ ↦ .of_forall fun ω u hu ↦ by
      cases isEps <;> simp [F, paramFlowDelDeriv_def, paramFlowEpsDeriv_def, mFn, aOff, bOff,
        min_eq_left hu])
    (fun _ _ ↦ zero_le_one) fun ε δ hε hδ k _ ↦ by
      rw [one_mul, norm_mul, norm_mul, norm_pow, norm_pow, pow_add h, ← mul_assoc]
      exact mul_le_mul (mul_le_mul (hmFn_bd k) (pow_le_pow_left₀ (norm_nonneg _) hε _)
        (by positivity) (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) hδ _)
        (by positivity) (by positivity)
  simpa only [one_pow, mul_one] using hbd t ht ε δ hε hδ

/-- Integer-exponent `L^{2m}` (`1 ≤ m`) sharp uniform derivative moment estimate with explicit
norm-only constant `paramFlowDerivConstNat`. -/
theorem paramFlowDeriv_moment_le_nat {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h) :
    ∀ t ≤ T, ∀ ε δ : ℂ, ‖ε‖ ≤ h → ‖δ‖ ≤ h →
      Integrable (fun ω ↦ sSup ((fun s ↦ Matrix.matrixFrobNorm
        (paramFlowEpsDeriv hW T A B ε δ s ω)) '' Icc 0 t) ^ (2 * m)) P ∧
      Integrable (fun ω ↦ sSup ((fun s ↦ Matrix.matrixFrobNorm
        (paramFlowDelDeriv hW T A B ε δ s ω)) '' Icc 0 t) ^ (2 * m)) P ∧
      ∫ ω, (sSup ((fun s ↦ Matrix.matrixFrobNorm
          (paramFlowEpsDeriv hW T A B ε δ s ω)) '' Icc 0 t) ^ (2 * m) +
        sSup ((fun s ↦ Matrix.matrixFrobNorm
          (paramFlowDelDeriv hW T A B ε δ s ω)) '' Icc 0 t) ^ (2 * m)) ∂P ≤
        paramFlowDerivConstNat m d q T (fun j ↦ procFrobSupNorm P T (A j))
          (procFrobSupNorm P T B) h * (t : ℝ) ^ m := by
  intro t ht ε δ hε hδ
  have hEps := paramFlowDeriv_component_moment_le hW hc hA hB hm hh true t ht ε δ hε hδ
  have hDel := paramFlowDeriv_component_moment_le hW hc hA hB hm hh false t ht ε δ hε hδ
  simp only [↓reduceIte, Bool.false_eq_true] at hEps hDel
  refine ⟨hEps.1, hDel.1, ?_⟩; rw [integral_add hEps.1 hDel.1]
  exact (add_le_add hEps.2 hDel.2).trans_eq (add_mul _ _ _).symm

/-- Sharp uniform repair of `\eqref{eq:derestimates_Xepsdel}` in Lemma 2.10 for real `p ≥ 1`:
for all `0 < h`, `t ≤ T`, and `‖ε‖, ‖δ‖ ≤ h` (including `(ε, δ) = (0, 0)`),
`E[(sup_{s ≤ t} ‖∂_ε X_s‖_F)^{2p} + (sup_{s ≤ t} ‖∂_δ X_s‖_F)^{2p}] ≤ κ t^p`. -/
theorem paramFlowDeriv_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) {p : ℝ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 < h) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ≤ T, ∀ ε δ : ℂ, ‖ε‖ ≤ h → ‖δ‖ ≤ h →
      Integrable (fun ω ↦ sSup ((fun s ↦ Matrix.matrixFrobNorm
        (paramFlowEpsDeriv hW T A B ε δ s ω)) '' Icc 0 t) ^ (2 * p)) P ∧
      Integrable (fun ω ↦ sSup ((fun s ↦ Matrix.matrixFrobNorm
        (paramFlowDelDeriv hW T A B ε δ s ω)) '' Icc 0 t) ^ (2 * p)) P ∧
      ∫ ω, (sSup ((fun s ↦ Matrix.matrixFrobNorm
          (paramFlowEpsDeriv hW T A B ε δ s ω)) '' Icc 0 t) ^ (2 * p) +
        sSup ((fun s ↦ Matrix.matrixFrobNorm
          (paramFlowDelDeriv hW T A B ε δ s ω)) '' Icc 0 t) ^ (2 * p)) ∂P ≤
        κ * (t : ℝ) ^ p := by
  have := hW.isProbabilityMeasure
  let m : ℕ := Nat.ceil p
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by linarith)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  let κ₁ : ℝ := picardSeriesConst m d q T (fun j ↦ procFrobSupNorm P T (A j))
    (procFrobSupNorm P T B) h 2 1 0 + 1
  let κ₂ : ℝ := picardSeriesConst m d q T (fun j ↦ procFrobSupNorm P T (A j))
    (procFrobSupNorm P T B) h 2 0 1 + 1
  have hκ₁ : 0 < κ₁ := add_pos_of_nonneg_of_pos (picardSeriesConst_nonneg _ _ _ _ _ _ _ _ _ _)
    zero_lt_one
  have hκ₂ : 0 < κ₂ := add_pos_of_nonneg_of_pos (picardSeriesConst_nonneg _ _ _ _ _ _ _ _ _ _)
    zero_lt_one
  refine ⟨κ₁ ^ (p / (m : ℝ)) + κ₂ ^ (p / (m : ℝ)),
    add_pos (Real.rpow_pos_of_pos hκ₁ _) (Real.rpow_pos_of_pos hκ₂ _),
    fun t ht ε δ hε hδ ↦ ?_⟩
  have hEps := paramFlowDeriv_component_moment_le hW hc hA hB hm1 hh true t ht ε δ hε hδ
  have hDel := paramFlowDeriv_component_moment_le hW hc hA hB hm1 hh false t ht ε δ hε hδ
  simp only [↓reduceIte, Bool.false_eq_true] at hEps hDel
  have hae_reg := ae_summable_and_continuous_paramFlow hW hc hA hB
  let Y₁ (ω : Ω) : ℝ :=
    sSup ((fun s ↦ Matrix.matrixFrobNorm (paramFlowEpsDeriv hW T A B ε δ s ω)) '' Icc 0 t)
  let Y₂ (ω : Ω) : ℝ :=
    sSup ((fun s ↦ Matrix.matrixFrobNorm (paramFlowDelDeriv hW T A B ε δ s ω)) '' Icc 0 t)
  have hY₁_nn (ω : Ω) : 0 ≤ Y₁ ω := by
    by_cases hbd : BddAbove
        ((fun s ↦ Matrix.matrixFrobNorm (paramFlowEpsDeriv hW T A B ε δ s ω)) '' Icc 0 t)
    · exact (Matrix.matrixFrobNorm_nonneg _).trans (le_csSup hbd ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
    · dsimp only [Y₁]; rw [Real.sSup_of_not_bddAbove hbd]
  have hY₂_nn (ω : Ω) : 0 ≤ Y₂ ω := by
    by_cases hbd : BddAbove
        ((fun s ↦ Matrix.matrixFrobNorm (paramFlowDelDeriv hW T A B ε δ s ω)) '' Icc 0 t)
    · exact (Matrix.matrixFrobNorm_nonneg _).trans (le_csSup hbd ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
    · dsimp only [Y₂]; rw [Real.sSup_of_not_bddAbove hbd]
  have hY₁_aem : AEStronglyMeasurable Y₁ P := aestronglyMeasurable_sSup_frob_Icc
    (fun r _ ↦ (measurable_paramFlowEpsDeriv hW hc hA hB ε δ r).mono (ℱ.le r) le_rfl)
    (hae_reg.mono fun ω hω ↦ (hω.2.2.2.1.comp (continuous_id.prodMk
      (continuous_const (y := WithLp.toLp 2 (ε, δ))))).continuousOn)
  have hY₂_aem : AEStronglyMeasurable Y₂ P := aestronglyMeasurable_sSup_frob_Icc
    (fun r _ ↦ (measurable_paramFlowDelDeriv hW hc hA hB ε δ r).mono (ℱ.le r) le_rfl)
    (hae_reg.mono fun ω hω ↦ (hω.2.2.2.2.1.comp (continuous_id.prodMk
      (continuous_const (y := WithLp.toLp 2 (ε, δ))))).continuousOn)
  obtain ⟨hi₁, hbd₁⟩ := integral_rpow_two_mul_le_of_nat hp hY₁_nn hY₁_aem hEps.1
    (by positivity) hEps.2
  obtain ⟨hi₂, hbd₂⟩ := integral_rpow_two_mul_le_of_nat hp hY₂_nn hY₂_aem hDel.1
    (by positivity) hDel.2
  have ht_pow : ((t : ℝ) ^ m) ^ (p / (m : ℝ)) = (t : ℝ) ^ p := by
    rw [← Real.rpow_natCast (t : ℝ) m, ← Real.rpow_mul t.coe_nonneg]; congr 1; field_simp
  rw [show (Nat.ceil p : ℝ) = (m : ℝ) from rfl,
    Real.mul_rpow hκ₁.le (pow_nonneg t.coe_nonneg _), ht_pow] at hbd₁
  rw [show (Nat.ceil p : ℝ) = (m : ℝ) from rfl,
    Real.mul_rpow hκ₂.le (pow_nonneg t.coe_nonneg _), ht_pow] at hbd₂
  refine ⟨hi₁, hi₂, ?_⟩; rw [integral_add hi₁ hi₂]
  exact (add_le_add hbd₁ hbd₂).trans_eq (add_mul _ _ _).symm

/-- Counterexample refuting the literal origin factor `(‖ε‖ + ‖δ‖)^p` in
`\eqref{eq:derestimates_Xepsdel}` (`magnus_final.tex:1758-1763`): for `W = piGluedWienerProcess
(Fin 1)` under `P = piGluedWienerMeasure (Fin 1)` with `d = 1, q = 1, T = 1, A ≡ 1, B ≡ 0, p = 1,
t = 1`, at `ε = δ = 0` the left-hand side expectation is `≥ ∫ ω, (W 0 1 ω)^2 ∂P = 1 > 0`, whereas
the literal right-hand side `κ * 1^1 * (‖0‖ + ‖0‖)^1` vanishes for every `κ > 0`. -/
theorem derestimates_Xepsdel_literal_false :
    let P := piGluedWienerMeasure (Fin 1)
    let W := piGluedWienerProcess (Fin 1)
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 1 → ℕ → C(unitInterval, ℝ))) :=
      Filtration.natural (fun u ω (i : Fin 1) ↦ W i u ω) fun u ↦
        (Measurable.of_eval fun i ↦
          (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
    let hW : IsFilteredIndepPreBrownian ℱ W P :=
      isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
    let A : Fin 1 → ℝ≥0 → (Fin 1 → ℕ → C(unitInterval, ℝ)) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ _ _ ↦ 1
    let B : ℝ≥0 → (Fin 1 → ℕ → C(unitInterval, ℝ)) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    (∀ j : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      (∀ j : Fin 1, IsBoundedProgMatrixProcess ℱ P 1 (A j)) ∧
      IsBoundedProgMatrixProcess ℱ P 1 B ∧
      Integrable (fun ω ↦ sSup ((fun s ↦
        Matrix.matrixFrobNorm (paramFlowEpsDeriv hW 1 A B 0 0 s ω) ^ (2 * 1) +
        Matrix.matrixFrobNorm (paramFlowDelDeriv hW 1 A B 0 0 s ω) ^ (2 * 1)) '' Icc 0 1)) P ∧
      1 ≤ ∫ ω, sSup ((fun s ↦
        Matrix.matrixFrobNorm (paramFlowEpsDeriv hW 1 A B 0 0 s ω) ^ (2 * 1) +
        Matrix.matrixFrobNorm (paramFlowDelDeriv hW 1 A B 0 0 s ω) ^ (2 * 1)) '' Icc 0 1) ∂P ∧
      ∀ κ : ℝ, 0 < κ → ¬ (∫ ω, sSup ((fun s ↦
        Matrix.matrixFrobNorm (paramFlowEpsDeriv hW 1 A B 0 0 s ω) ^ (2 * 1) +
        Matrix.matrixFrobNorm (paramFlowDelDeriv hW 1 A B 0 0 s ω) ^ (2 * 1)) '' Icc 0 1) ∂P ≤
        κ * ((1 : ℝ≥0) : ℝ) ^ (1 : ℕ) * (‖(0 : ℂ)‖ + ‖(0 : ℂ)‖) ^ (1 : ℕ)) := by
  intro P W ℱ hW A B; have := hW.isProbabilityMeasure
  have hc : ∀ j : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ (isIndepBrownian_piGluedWienerProcess (Fin 1)).ae_continuous j
  have hA : ∀ j : Fin 1, IsBoundedProgMatrixProcess ℱ P 1 (A j) := fun j ↦
    (IsBoundedProgMatrixProcess.of_forall_le (ℱ := ℱ) (P := P) (T := 1) (fun _ ↦ measurable_const)
      (K := 1) fun _ _ _ ↦ by simp [A, Matrix.matrixFrobNorm_eq_frobenius_norm,
        Matrix.frobenius_norm_one]).1
  have hB_and := IsBoundedProgMatrixProcess.of_forall_le (ℱ := ℱ) (P := P) (T := 1) (M := B)
    (fun _ ↦ measurable_const) (K := 0) fun _ _ _ ↦ by simp [B]
  have hB := hB_and.1; have hB_norm0 : procFrobSupNorm P 1 B = 0 :=
    le_antisymm (hB_and.2.trans_eq (max_self 0)) (procFrobSupNorm_nonneg P 1 B)
  have htsum0 (c : ℕ × ℕ → ℂ) (f : ℕ × ℕ → Matrix (Fin 1) (Fin 1) ℂ) :
      (∑' k : ℕ × ℕ, (c k * (0 : ℂ) ^ k.1 * (0 : ℂ) ^ k.2) • f k) = c (0, 0) • f (0, 0) :=
    (tsum_eq_single (0, 0) fun k hk ↦ by
      rcases eq_or_ne k.1 0 with h1 | h1 <;> [simp [zero_pow fun h2 ↦ hk (Prod.ext h1 h2)];
        simp [zero_pow h1]]).trans (by simp)
  have hEps_eq (s : ℝ≥0) (ω) : paramFlowEpsDeriv hW 1 A B 0 0 s ω =
      (picardBivCoeff hW 1 A B 1 0 (min s 1) ω).map Complex.ofRealHom := by
    rw [paramFlowEpsDeriv_def]; exact (htsum0 _ _).trans (by simp)
  have hDel_eq (s : ℝ≥0) (ω) : paramFlowDelDeriv hW 1 A B 0 0 s ω = 0 := by
    rw [paramFlowDelDeriv_def]
    have h01 : picardBivCoeff hW 1 A B 0 1 (min s 1) ω = 0 := by
      rw [picardBivCoeff_zero_succ]
      have hc0 (r : ℝ≥0) : clampedPredMatrix ℱ P 1 B r ω = 0 := Matrix.ext fun i j ↦
        norm_le_zero_iff.mp (((Matrix.norm_apply_le_l2_opNorm _ i j).trans
          (Matrix.l2_opNorm_le_matrixFrobNorm _)).trans
          ((frobNorm_clampedPredMatrix_le ℱ P 1 B r ω).1.trans_eq hB_norm0))
      simp_rw [hc0, Matrix.zero_mul]; ext i j; simp [matTimeIntegral_apply]
    exact (htsum0 _ _).trans (by simp [h01, show (0 : Matrix (Fin 1) (Fin 1) ℝ).map
      Complex.ofRealHom = 0 by ext i j; simp])
  obtain ⟨hEps_int, _, _⟩ := paramFlowDeriv_moment_le_nat hW hc hA hB (m := 1) le_rfl (h := 1)
    zero_lt_one 1 le_rfl 0 0 (by simp) (by simp)
  have hcont_eps := ae_continuous_picardBivCoeff hW hc hA hB 1 0
  let S_sq (ω) := sSup ((fun s ↦
    Matrix.matrixFrobNorm (paramFlowEpsDeriv hW 1 A B 0 0 s ω) ^ (2 * 1) +
    Matrix.matrixFrobNorm (paramFlowDelDeriv hW 1 A B 0 0 s ω) ^ (2 * 1)) '' Icc 0 1)
  let S_lin (ω) :=
    sSup ((fun s ↦ Matrix.matrixFrobNorm (paramFlowEpsDeriv hW 1 A B 0 0 s ω)) '' Icc 0 1)
  have hS_sq_eq (ω) : S_sq ω = sSup ((fun s ↦
      Matrix.matrixFrobNorm (paramFlowEpsDeriv hW 1 A B 0 0 s ω) ^ 2) '' Icc 0 1) :=
    congrArg sSup (Set.image_congr fun s _ ↦ by simp [hDel_eq])
  have hce_of (ω) (hω : Continuous (fun r ↦ picardBivCoeff hW 1 A B 1 0 r ω)) : ContinuousOn
      (fun s ↦ Matrix.matrixFrobNorm (paramFlowEpsDeriv hW 1 A B 0 0 s ω)) (Icc 0 1) :=
    (Matrix.continuous_matrixFrobNorm.comp (continuous_map_ofRealMatrix.comp
      (hω.comp (continuous_id.min (continuous_const (y := (1 : ℝ≥0))))))).continuousOn.congr
      fun s _ ↦ by dsimp only [Function.comp_apply, id_eq]; rw [hEps_eq]
  have hae_sSup_eq : ∀ᵐ ω ∂P, S_sq ω = S_lin ω ^ 2 := by
    filter_upwards [hcont_eps] with ω hω
    have hce := hce_of ω hω
    have hbd_lin := (isCompact_Icc.image_of_continuousOn hce).bddAbove
    have hbd_sq := (isCompact_Icc.image_of_continuousOn (hce.pow 2)).bddAbove
    refine le_antisymm ?_ ?_
    · rw [hS_sq_eq]; refine csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) (le_csSup hbd_lin ⟨s, hs, rfl⟩) 2
    · have hS_lin_le : S_lin ω ≤ Real.sqrt (S_sq ω) := by
        refine csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le, rfl⟩⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        exact Real.le_sqrt_of_sq_le ((le_csSup hbd_sq ⟨s, hs, rfl⟩).trans_eq (hS_sq_eq ω).symm)
      exact (pow_le_pow_left₀ ((Matrix.matrixFrobNorm_nonneg _).trans
        (le_csSup hbd_lin ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)) hS_lin_le 2).trans_eq
        (Real.sq_sqrt ((hS_sq_eq ω) ▸ (sq_nonneg _).trans (le_csSup hbd_sq
          ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)))
  have hS_sq_int : Integrable S_sq P := (by simpa using hEps_int :
    Integrable (fun ω ↦ S_lin ω ^ 2) P).congr (hae_sSup_eq.mono fun ω hω ↦ hω.symm)
  let H1 : Fin 1 → ℝ≥0 → (Fin 1 → ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun j r ω ↦ (clampedPredMatrix ℱ P 1 (A j) r ω * picardBivCoeff hW 1 A B 0 0 r ω) 0 0
  have hH1_bi : ∀ j : Fin 1, BrownianIntegrable ℱ P (H1 j) := fun j ↦
    brownianIntegrable_clamped_mul 1 (hA j) (isStronglyPredictable_picardBivCoeff hW hc hA hB 0 0)
      ((ae_continuous_picardBivCoeff hW hc hA hB 0 0).mono fun _ h ↦ h.continuousOn)
      (integral_pow_sSup_frobNorm_picardBivCoeff_le hW hc hA hB 0 0 (m := 1) le_rfl le_rfl).1 0 0
  have hZ10_eq (ω) : Matrix.matrixFrobNorm (paramFlowEpsDeriv hW 1 A B 0 0 1 ω) ^ 2 =
      (indepMultiIto hW H1 1 ω) ^ 2 := by
    rw [hEps_eq, min_self, frobNorm_ofReal_matrix, Matrix.matrixFrobNorm_sq,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, picardBivCoeff_succ_zero, matItoIntegral_apply]; rfl
  have hIto_sq_eval : ∫ ω, (indepMultiIto hW H1 1 ω) ^ 2 ∂P = 1 := by
    rw [hW.integral_sq_indepMultiIto hc hH1_bi 1]
    simp_rw [multiItoQuadVar_apply, Fin.sum_univ_one, itoQuadVar_apply]
    have := isFiniteMeasure_nnvolume_Ioc 1
    have hae_one : (fun q' : ℝ≥0 × (Fin 1 → ℕ → C(unitInterval, ℝ)) ↦ (H1 0 q'.1 q'.2) ^ 2)
        =ᵐ[(nnvolume.restrict (Ioc 0 1)).prod P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(clampedPredMatrix_ae_eq_prod (hA 0)).filter_mono (ae_mono
        (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl))]
        with q' hq'
      dsimp only [Function.uncurry] at hq'; simp [H1, hq', A, picardBivCoeff_zero_zero]
    rw [← integral_prod_symm _ ((integrable_const (1 : ℝ)).congr hae_one.symm),
      integral_congr_ae hae_one, integral_const, smul_eq_mul, Measure.real,
      ← Set.univ_prod_univ, Measure.prod_prod]; simp [nnvolume_Ioc]
  have h1_le_int : 1 ≤ ∫ ω, S_sq ω ∂P := by
    rw [← hIto_sq_eval]
    refine integral_mono_ae (hW.memLp_indepMultiIto hc hH1_bi 1).integrable_sq hS_sq_int
      (hcont_eps.mono fun ω hω ↦ ?_)
    dsimp only; rw [← hZ10_eq ω, hS_sq_eq]
    exact le_csSup (isCompact_Icc.image_of_continuousOn ((hce_of ω hω).pow 2)).bddAbove
      ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
  refine ⟨hc, hA, hB, hS_sq_int, h1_le_int, fun κ _ hle ↦ ?_⟩
  simp only [norm_zero, add_zero, pow_one, mul_zero] at hle; linarith

/-! ### 2. Morrey `p = 3` Ball Expectation Estimate with Norm-Only Constant -/

/-- Explicit norm-only constant `C_ball(d, q, T, normA, normB, h)` for the Morrey `p = 3` ball
`L^2` expectation estimate `integral_sq_sSup_frobNorm_paramFlow_sub_one_ball_le`, depending solely
on `(d, q, T, normA, normB, h)` (with `q` implicit in `normA : Fin q → ℝ`). -/
def magnusConvBallConst (d q : ℕ) (T : ℝ≥0) (normA : Fin q → ℝ) (normB h : ℝ) : ℝ :=
  ballExpectationConst h
    (paramFlowSubOneConstNat 3 d q T normA normB h * (2 * h) ^ 6)
    (paramFlowDerivConstNat 3 d q T normA normB h)

/-- `magnusConvBallConst` is strictly positive. -/
theorem magnusConvBallConst_pos (d q : ℕ) (T : ℝ≥0) (normA : Fin q → ℝ) (normB h : ℝ) :
    0 < magnusConvBallConst d q T normA normB h :=
  ballExpectationConst_pos h _ _

/-- `magnusConvBallConst` is monotone nondecreasing in `(normA, normB)`. -/
theorem magnusConvBallConst_mono (d q : ℕ) (T : ℝ≥0) {normA₁ normA₂ : Fin q → ℝ}
    {normB₁ normB₂ : ℝ} (hA : ∀ j, normA₁ j ≤ normA₂ j) (hB : normB₁ ≤ normB₂) (h : ℝ) :
    magnusConvBallConst d q T normA₁ normB₁ h ≤ magnusConvBallConst d q T normA₂ normB₂ h := by
  simp only [magnusConvBallConst, ballExpectationConst_def]
  have hm0 : 0 ≤ 9 * morreyBallConst 3 h ^ 6 :=
    mul_nonneg (by norm_num) (pow_nonneg (morreyBallConst_pos 3 h).le 6)
  refine add_le_add (Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg hm0 measureReal_nonneg) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add
      (max_le_max_right 0 (mul_le_mul_of_nonneg_right
        (paramFlowSubOneConstNat_mono (m := 3) (by decide) d q T hA hB h) (by positivity)))
      (max_le_max_right 0 (paramFlowDerivConstNat_mono (m := 3) (by decide) d q T hA hB h)))
      (mul_nonneg hm0 measureReal_nonneg))
    (by positivity)) le_rfl

/-- Morrey `p = 3` ball `L^2` expectation estimate on `B_h(0) ⊆ ℂ²` for Theorem 1.1 Part (iii):
exhibits a `t`-independent measurable full-measure set `goodΩ` (`P goodΩᶜ = 0`) carrying joint
continuity, entire analyticity, and `X^{ε,δ}_0 = I_d`, together with the explicit norm-only
constant `magnusConvBallConst d q T (fun j ↦ procFrobSupNorm P T (A j)) (procFrobSupNorm P T B) h`
such that for all `t ≤ T`,
`E[(sup_{(ε,δ) ∈ B_h(0)} sup_{s ∈ [0, t]} ‖X^{ε,δ}_s - I_d‖_F)^2] ≤ magnusConvBallConst ... * t`. -/
theorem integral_sq_sSup_frobNorm_paramFlow_sub_one_ball_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) {h : ℝ} (hh : 0 < h) :
    ∃ goodΩ : Set Ω, MeasurableSet goodΩ ∧ P goodΩᶜ = 0 ∧
      (∀ ω ∈ goodΩ,
        Continuous (fun p : ℝ≥0 × WithLp 2 (ℂ × ℂ) ↦
          paramFlow hW T A B (WithLp.ofLp p.2).1 (WithLp.ofLp p.2).2 p.1 ω) ∧
        (∀ s : ℝ≥0, AnalyticOnNhd ℂ (fun z : WithLp 2 (ℂ × ℂ) ↦
          paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω) univ) ∧
        (∀ ε δ : ℂ, paramFlow hW T A B ε δ 0 ω = 1)) ∧
      ∀ t ≤ T,
        Integrable (fun ω ↦ sSup (runningMaxFrob (fun s z ↦
          paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω - 1) t ''
          Metric.ball 0 h) ^ 2) P ∧
        ∫ ω, sSup (runningMaxFrob (fun s z ↦
          paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω - 1) t ''
          Metric.ball 0 h) ^ 2 ∂P ≤
          magnusConvBallConst d q T (fun j ↦ procFrobSupNorm P T (A j))
            (procFrobSupNorm P T B) h * (t : ℝ) := by
  classical
  have := hW.isProbabilityMeasure
  have hMomSub := paramFlow_sub_one_moment_le_nat hW hc hA hB (m := 3) (by decide) hh
  have hMomDer := paramFlowDeriv_moment_le_nat hW hc hA hB (m := 3) (by decide) hh
  let K₁ : ℝ := paramFlowSubOneConstNat 3 d q T (fun j ↦ procFrobSupNorm P T (A j))
    (procFrobSupNorm P T B) h * (2 * h) ^ 6
  let K₂ : ℝ := paramFlowDerivConstNat 3 d q T (fun j ↦ procFrobSupNorm P T (A j))
    (procFrobSupNorm P T B) h
  obtain ⟨badN, hbad_sub, hbad_meas, hbad_null⟩ := exists_measurable_superset_of_null
    (mem_ae_iff.mp ((ae_summable_and_continuous_paramFlow hW hc hA hB).and
      (paramFlow_zero_time hW hc hA hB)))
  let goodΩ : Set Ω := badNᶜ; have hgood_meas : MeasurableSet goodΩ := hbad_meas.compl
  have hgood_null : P goodΩᶜ = 0 := by simpa [goodΩ] using hbad_null
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ goodΩ := mem_ae_iff.mpr hgood_null
  have hreg (ω : Ω) (hω : ω ∈ goodΩ) := not_not.mp fun hnot ↦ hω (hbad_sub hnot)
  have h1 (ω) (hω : ω ∈ goodΩ) := (hreg ω hω).1.2.2.1
  have h6 (ω) (hω : ω ∈ goodΩ) := (hreg ω hω).1.2.2.2.2.2.2.2.2.2
  let g (ω : Ω) (s : ℝ≥0) (z : WithLp 2 (ℂ × ℂ)) : Matrix (Fin d) (Fin d) ℂ :=
    if ω ∈ goodΩ then paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω - 1 else 0
  have hfst_le (z : WithLp 2 (ℂ × ℂ)) (hz : z ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) :
      ‖(WithLp.ofLp z).1‖ ≤ h := ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)).trans
    (mem_ball_zero_iff.mp hz).le
  have hsnd_le (z : WithLp 2 (ℂ × ℂ)) (hz : z ∈ Metric.ball (0 : WithLp 2 (ℂ × ℂ)) h) :
      ‖(WithLp.ofLp z).2‖ ≤ h := ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)).trans
    (mem_ball_zero_iff.mp hz).le
  have hgEps_eq (ω s z) : partialDerivEps (g ω) s z = if ω ∈ goodΩ then
      paramFlowEpsDeriv hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω else 0 := by
    by_cases hω : ω ∈ goodΩ <;> simp only [hω, ↓reduceIte, partialDerivEps_def, g]
    · exact ((h6 ω hω _ _ s).1.sub_const 1).deriv
    · simp
  have hgDel_eq (ω s z) : partialDerivDel (g ω) s z = if ω ∈ goodΩ then
      paramFlowDelDeriv hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω else 0 := by
    by_cases hω : ω ∈ goodΩ <;> simp only [hω, ↓reduceIte, partialDerivDel_def, g]
    · exact ((h6 ω hω _ _ s).2.1.sub_const 1).deriv
    · simp
  refine ⟨goodΩ, hgood_meas, hgood_null, fun ω hω ↦
    ⟨h1 ω hω, (hreg ω hω).1.2.2.2.2.2.1, (hreg ω hω).2⟩, fun t ht ↦ ?_⟩
  have hg_contOn (ω : Ω) :
      ContinuousOn (Function.uncurry (g ω)) (Icc 0 t ×ˢ Metric.ball 0 h) := by
    by_cases hω : ω ∈ goodΩ
    · exact ((h1 ω hω).sub continuous_const).continuousOn.congr fun p _ ↦ by
        simp [Function.uncurry, g, hω]; rfl
    · exact continuousOn_const.congr fun p _ ↦ by simp [Function.uncurry, g, hω]; rfl
  have hg_diff (ω s) (_ : s ∈ Icc 0 t) : DifferentiableOn ℂ (g ω s) (Metric.ball 0 h) := by
    by_cases hω : ω ∈ goodΩ <;> simp only [g, hω, ↓reduceIte]
    · exact (((hreg ω hω).1.2.2.2.2.2.2.2.2.1 s).sub_const 1).differentiableOn
    · exact differentiableOn_const _
  have hgEps_contOn (ω : Ω) :
      ContinuousOn (Function.uncurry (partialDerivEps (g ω))) (Icc 0 t ×ˢ Metric.ball 0 h) := by
    by_cases hω : ω ∈ goodΩ
    · exact (hreg ω hω).1.2.2.2.1.continuousOn.congr fun p _ ↦ by
        simp [Function.uncurry, hgEps_eq, hω]
    · exact continuousOn_const.congr fun p _ ↦ by simp [Function.uncurry, hgEps_eq, hω]; rfl
  have hgDel_contOn (ω : Ω) :
      ContinuousOn (Function.uncurry (partialDerivDel (g ω))) (Icc 0 t ×ˢ Metric.ball 0 h) := by
    by_cases hω : ω ∈ goodΩ
    · exact (hreg ω hω).1.2.2.2.2.1.continuousOn.congr fun p _ ↦ by
        simp [Function.uncurry, hgDel_eq, hω]
    · exact continuousOn_const.congr fun p _ ↦ by simp [Function.uncurry, hgDel_eq, hω]; rfl
  have hg_meas : ∀ s ∈ Icc 0 t, ∀ z ∈ Metric.ball 0 h, Measurable (fun ω ↦ g ω s z) :=
    fun s _ z _ ↦ Measurable.ite hgood_meas (((measurable_paramFlow hW hc hA hB
      (WithLp.ofLp z).1 (WithLp.ofLp z).2 s).mono (ℱ.le s) le_rfl).sub measurable_const)
      measurable_const
  have hsub_ae (z : WithLp 2 (ℂ × ℂ)) : (fun ω ↦ runningMaxFrob (g ω) t z ^ 6) =ᵐ[P]
      fun ω ↦ sSup ((fun u ↦ Matrix.matrixFrobNorm
        (paramFlow hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 u ω - 1)) '' Icc 0 t) ^ 6 :=
    hgood_ae.mono fun ω hω ↦ by dsimp only; simp only [runningMaxFrob_def, g, hω, ↓reduceIte]
  have hder_ae (z : WithLp 2 (ℂ × ℂ)) : (fun ω ↦ runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
      runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) =ᵐ[P] fun ω ↦ sSup ((fun s ↦
        Matrix.matrixFrobNorm (paramFlowEpsDeriv hW T A B (WithLp.ofLp z).1
          (WithLp.ofLp z).2 s ω)) '' Icc 0 t) ^ 6 + sSup ((fun s ↦ Matrix.matrixFrobNorm
        (paramFlowDelDeriv hW T A B (WithLp.ofLp z).1 (WithLp.ofLp z).2 s ω)) '' Icc 0 t) ^ 6 :=
    hgood_ae.mono fun ω hω ↦ by
      dsimp only; simp only [runningMaxFrob_def, hgEps_eq, hgDel_eq, hω, ↓reduceIte]
  have hInt1 : ∀ z ∈ Metric.ball 0 h, Integrable (fun ω ↦ runningMaxFrob (g ω) t z ^ 6) P :=
    fun z hz ↦ (hMomSub t ht (WithLp.ofLp z).1 (WithLp.ofLp z).2
      (hfst_le z hz) (hsnd_le z hz)).1.congr (hsub_ae z).symm
  have hMom1 : ∀ z ∈ Metric.ball 0 h,
      ∫ ω, runningMaxFrob (g ω) t z ^ 6 ∂P ≤ K₁ * (t : ℝ) ^ 3 := fun z hz ↦ by
    rw [integral_congr_ae (hsub_ae z)]
    have hbd :=
      (hMomSub t ht (WithLp.ofLp z).1 (WithLp.ofLp z).2 (hfst_le z hz) (hsnd_le z hz)).2
    rw [show 2 * 3 = 6 from rfl] at hbd
    have hnorm : ‖(WithLp.ofLp z).1‖ + ‖(WithLp.ofLp z).2‖ ≤ 2 * h := by
      linarith [hfst_le z hz, hsnd_le z hz]
    exact (hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm 6)
      (mul_nonneg (paramFlowSubOneConstNat_pos _ _ _ _ _ _ _).le
        (pow_nonneg t.coe_nonneg _)))).trans_eq (by dsimp only [K₁]; ring)
  have hInt2 : ∀ z ∈ Metric.ball 0 h, Integrable (fun ω ↦
      runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
      runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) P := fun z hz ↦
    let h := hMomDer t ht (WithLp.ofLp z).1 (WithLp.ofLp z).2 (hfst_le z hz) (hsnd_le z hz)
    (h.1.add h.2.1).congr (hder_ae z).symm
  have hMom2 : ∀ z ∈ Metric.ball 0 h, ∫ ω, (runningMaxFrob (partialDerivEps (g ω)) t z ^ 6 +
      runningMaxFrob (partialDerivDel (g ω)) t z ^ 6) ∂P ≤ K₂ * (t : ℝ) ^ 3 := fun z hz ↦ by
    rw [integral_congr_ae (hder_ae z)]; simpa only [K₂, show 2 * 3 = 6 from rfl] using
      (hMomDer t ht (WithLp.ofLp z).1 (WithLp.ofLp z).2 (hfst_le z hz) (hsnd_le z hz)).2.2
  have hae_ball : (fun ω ↦ sSup (runningMaxFrob (g ω) t '' Metric.ball 0 h) ^ 2) =ᵐ[P]
      fun ω ↦ sSup (runningMaxFrob (fun s z ↦ paramFlow hW T A B (WithLp.ofLp z).1
        (WithLp.ofLp z).2 s ω - 1) t '' Metric.ball 0 h) ^ 2 := hgood_ae.mono fun ω hω ↦
    congrArg (· ^ 2) (congrArg sSup (Set.image_congr fun z _ ↦ by
      simp only [runningMaxFrob_def, g, hω, ↓reduceIte]))
  exact ⟨(integrable_sq_sSup_runningMaxFrob_ball (g := g) (t := t) (h := h) (K₁ := K₁) (K₂ := K₂)
      hg_contOn hg_diff hgEps_contOn hgDel_contOn hg_meas hInt1 hMom1 hInt2 hMom2 hh).congr
      hae_ball,
    (integral_congr_ae hae_ball).symm.trans_le ((integral_sq_sSup_runningMaxFrob_ball_le (g := g)
      (t := t) (h := h) (K₁ := K₁) (K₂ := K₂) hg_contOn hg_diff hgEps_contOn hgDel_contOn hg_meas
      hInt1 hMom1 hInt2 hMom2 hh).trans_eq rfl)⟩

end Papers.arxiv_2001_01098

end
end
