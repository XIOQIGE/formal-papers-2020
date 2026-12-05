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
public import Papers.arxiv_2011_12697.Concentration
public import Papers.arxiv_2011_12697.UniformCharFun
public import Papers.arxiv_2011_12697.NeumannLemma

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Truncated Empirical Characteristic Function Bounds (Section 2.1)

Section 2.1 (`L334-381`, `L1288-1391`) results for Katerina Papagiannouli, *A Lepskiĭ-type
stopping rule for the covariance estimation of multi-dimensional Lévy processes*
(`arXiv:2011.12697`), building on `NeumannLemma.lean`:

* Small and large characteristic-function loci `smallLocusDiag`, `largeLocusDiag`,
  `largeLocusAntiDiag`.
* Literal errata counterexamples on the small locus `𝒜₁` (`inequality_literal_counterexample`,
  `cor_emptotrue_literal_counterexample`, `lemma_nk_literal_counterexample`,
  `lemma_nk_literal_counterexample_strong`) using a genuine i.i.d. Bernoulli sample.
* Repaired pointwise and high-probability truncation bounds (`inequality_upper_on_favorable`,
  `inequality_on_favorable_large_locus`, `cor_emptotrue_large_locus`,
  `cor_emptotrue_antiDiag_large_locus`, `lemma_nk_large_locus`, `lemma_nk_all_diag`, plus
  anti-diagonal companions).

Uniform moment bounds (`lemma_unk_diag_pow`, `lemma_unk_diag`, `lemma_unk_antiDiag_pow`,
`lemma_unk_antiDiag`) live in `Papers/arxiv-2011.12697/TruncatedMoment.lean`.

## Source correspondence & errata

* `EstimationAdaptiveLep.tex`: Section 2.1, Definition `\label{truncatedest}`, Lemma `\label{nk}`,
  Corollary `\label{emptotrue}`, and Eq. `\label{inequality}` (`L374-379`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12697

/-! ### 1. Small/Large Loci and Literal Errata Counterexamples -/

/-- Small-characteristic-function diagonal locus
`𝒜₁ := {u ∈ 𝒜 : ‖φ u‖ ≤ (3κ/4) √(log n / n) (w(u 0))⁻¹}` (`L1292`). -/
def smallLocusDiag (κ δ : ℝ) (n : ℕ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {u ∈ diagonalSet | ‖φ u‖ ≤ (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹}

lemma smallLocusDiag_def (κ δ : ℝ) (n : ℕ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    smallLocusDiag κ δ n φ =
      {u ∈ diagonalSet |
        ‖φ u‖ ≤ (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹} := by rfl

theorem mem_smallLocusDiag_iff {κ δ : ℝ} {n : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ smallLocusDiag κ δ n φ ↔ u ∈ diagonalSet ∧
      ‖φ u‖ ≤ (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ := Iff.rfl

/-- Large-characteristic-function diagonal locus
`𝒜₂ := {u ∈ 𝒜 : (3κ/4) √(log n / n) (w(u 0))⁻¹ < ‖φ u‖}` (`L1296`). -/
def largeLocusDiag (κ δ : ℝ) (n : ℕ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {u ∈ diagonalSet | (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ < ‖φ u‖}

lemma largeLocusDiag_def (κ δ : ℝ) (n : ℕ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    largeLocusDiag κ δ n φ =
      {u ∈ diagonalSet |
        (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ < ‖φ u‖} := by rfl

theorem mem_largeLocusDiag_iff {κ δ : ℝ} {n : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ largeLocusDiag κ δ n φ ↔ u ∈ diagonalSet ∧
      (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ < ‖φ u‖ := Iff.rfl

/-- Large-characteristic-function anti-diagonal locus
`𝒜̃₂ := {u ∈ 𝒜̃ : (3κ/4) √(log n / n) (w(u 0))⁻¹ < ‖φ u‖}`. -/
def largeLocusAntiDiag (κ δ : ℝ) (n : ℕ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {u ∈ antiDiagonalSet |
    (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ < ‖φ u‖}

lemma largeLocusAntiDiag_def (κ δ : ℝ) (n : ℕ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    largeLocusAntiDiag κ δ n φ =
      {u ∈ antiDiagonalSet |
        (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ < ‖φ u‖} := by rfl

theorem mem_largeLocusAntiDiag_iff {κ δ : ℝ} {n : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ largeLocusAntiDiag κ δ n φ ↔ u ∈ antiDiagonalSet ∧
      (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ < ‖φ u‖ := Iff.rfl

/-- Expansion of `thresholdKappa κ δ n U * (√n)⁻¹` for `1 ≤ n`. -/
lemma thr_eq_of_n_ge_one (κ δ : ℝ) {n : ℕ} (hn : 1 ≤ n) (U : ℝ) :
    thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ =
      (κ / 2) * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ := by
  rw [thresholdKappa_def, Real.sqrt_div (Real.log_nonneg (by exact_mod_cast hn)), div_eq_mul_inv]
  ring

private lemma exists_even_U_threshold_ge_four {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, 4 ≤ thresholdKappa κ δ n (2 * (k : ℝ)) * (Real.sqrt n)⁻¹ := by
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  let c : ℝ := (κ / 2) * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹
  have hc_pos : 0 < c := by positivity
  let p_exp : ℝ := 1 / 2 + δ
  have hp_pos : 0 < p_exp := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp ((4 / c) ^ p_exp⁻¹) / 2)
  have hlog_U : (4 / c) ^ p_exp⁻¹ < Real.log (Real.exp 1 + |2 * (k : ℝ)|) := by
    rw [abs_of_nonneg (by positivity), ← Real.log_exp ((4 / c) ^ p_exp⁻¹)]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_pos 1])
  have hw_inv : 4 / c ≤ (logWeight δ (2 * (k : ℝ)))⁻¹ := by
    rw [logWeight_def, show -(1 / 2 : ℝ) - δ = -p_exp by dsimp only [p_exp]; ring,
      Real.rpow_neg (log_exp_add_abs_pos _).le, inv_inv]
    have hp := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hlog_U hp_pos
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at hp
    exact hp.le
  refine ⟨k, ?_⟩; rw [thresholdKappa_def]
  exact ((by field_simp [hc_pos.ne'] : (4 : ℝ) = c * (4 / c)).trans_le
    (mul_le_mul_of_nonneg_left hw_inv hc_pos.le)).trans_eq (by dsimp only [c]; ring)

private lemma sum_even_odd_fin (r : ℕ) (a b : ℂ) :
    (∑ j : Fin (2 * r), if j.val % 2 = 0 then a else b) = (r : ℂ) * (a + b) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.mul_mod_right, ↓reduceIte,
      show (2 * r + 1) % 2 ≠ 0 by omega, ih]; push_cast; ring

/-- Genuine i.i.d. Bernoulli witness refuting literal `\label{inequality}`, `\label{emptotrue}`,
and `\label{nk}` on the small-characteristic-function locus `𝒜₁`. -/
theorem exists_small_locus_counterexample_witness {δ κ γ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    {r : ℕ} (hr : 1 ≤ r) :
    let n : ℕ := 2 * r
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.pi, 0]
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
    let fairBool : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ ↦ fairBool)
    let Y : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ if ω j then x₁ else x₀
    IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ ∧
      iIndepFun (fun k : Fin n ↦ Y k.val) μ ∧
      (∀ k : Fin n, HasLaw (Y k.val) μ₀ μ) ∧
      ∃ U : ℝ, diagVec U ∈ smallLocusDiag κ δ n (charFun μ₀) ∧
        charFun μ₀ (diagVec U) = 1 ∧
        (∃ ω₀ ∈ favorableEventDiag κ δ (charFun μ₀) (fun k : Fin n ↦ Y k.val),
          ‖truncatedInvCharFun κ δ (fun k : Fin n ↦ Y k.val ω₀) (diagVec U)‖ <
            (1 / 2 : ℝ) * ‖(charFun μ₀ (diagVec U))⁻¹‖) ∧
        (∀ ω : ℕ → Bool,
          (1 / 2 : ℝ) * ‖(charFun μ₀ (diagVec U))⁻¹‖ <
            ‖truncatedInvCharFun κ δ (fun k : Fin n ↦ Y k.val ω) (diagVec U) -
              (charFun μ₀ (diagVec U))⁻¹‖ ∧
          ((9 * κ ^ 2 / 16) *
              (Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                ‖charFun μ₀ (diagVec U)‖ ^ 4) ⊓
              ((1 / 4 : ℝ) * ‖charFun μ₀ (diagVec U)‖ ^ (-2 : ℤ))) <
            ‖truncatedInvCharFun κ δ (fun k : Fin n ↦ Y k.val ω) (diagVec U) -
              (charFun μ₀ (diagVec U))⁻¹‖ ^ 2) := by
  intro n x₀ x₁ μ₀ fairBool μ Y
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by simp only [μ₀, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact ENNReal.add_halves 1⟩
  have hfb_prob : IsProbabilityMeasure fairBool :=
    ⟨by simp only [fairBool, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact ENNReal.add_halves 1⟩
  let g : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then x₁ else x₀
  have hg : Measurable g := measurable_of_finite g
  have hY_law : ∀ k : Fin n, HasLaw (Y k.val) μ₀ μ := fun k ↦
    ⟨hg.comp_aemeasurable (measurable_pi_apply k.val).aemeasurable, by
      change Measure.map (g ∘ fun ω : ℕ → Bool ↦ ω k.val) μ = μ₀
      rw [← Measure.map_map hg (measurable_pi_apply k.val),
        Measure.infinitePi_map_eval (fun _ ↦ fairBool) k.val]
      dsimp only [fairBool]
      rw [Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
        Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg, Measure.map_dirac' hg]
      simp [g, μ₀]⟩
  obtain ⟨k, hk_thr⟩ := exists_even_U_threshold_ge_four hδ hκ (by omega : 2 ≤ n)
  let U : ℝ := 2 * (k : ℝ)
  have h_cf_formula : ∀ V : ℝ, charFun μ₀ (diagVec V) =
      (1 / 2 : ℂ) * (1 + Complex.exp (((V * Real.pi : ℝ) : ℂ) * Complex.I)) := fun V ↦ by
    rw [charFun_apply]; dsimp only [μ₀]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      show ⟪x₀, diagVec V⟫ = 0 by simp [x₀],
      show ⟪x₁, diagVec V⟫ = V * Real.pi by rw [real_inner_comm, inner_diagVec]; simp [x₁]]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul]; push_cast; ring
  have h_cf_U : charFun μ₀ (diagVec U) = 1 := by
    rw [h_cf_formula, show ((U * Real.pi : ℝ) : ℂ) * Complex.I =
        (k : ℂ) * (2 * Real.pi * Complex.I) by dsimp only [U]; push_cast; ring,
      Complex.exp_nat_mul_two_pi_mul_I]; norm_num
  have h_emp_U : ∀ ω, empiricalCharFun2D (fun j : Fin n ↦ Y j.val ω) (diagVec U) = 1 := fun ω ↦ by
    rw [empiricalCharFun2D_def]
    have hterm : ∀ j : Fin n, Complex.exp ((⟪diagVec U, Y j.val ω⟫ : ℂ) * Complex.I) = 1 :=
      fun j ↦ by
        dsimp only [Y]; split_ifs
        · rw [show ⟪diagVec U, x₁⟫ = U * Real.pi by rw [inner_diagVec]; simp [x₁],
            show ((U * Real.pi : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by
              dsimp only [U]; push_cast; ring, Complex.exp_nat_mul_two_pi_mul_I]
        · simp [x₀]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  let ω₀ : ℕ → Bool := fun j ↦ decide (j % 2 = 0)
  have hω₀_fav : ω₀ ∈ favorableEventDiag κ δ (charFun μ₀) (fun k : Fin n ↦ Y k.val) := by
    rw [mem_favorableEventDiag_iff]; intro V
    have h_emp_V : empiricalCharFun2D (fun j : Fin n ↦ Y j.val ω₀) (diagVec V) =
        charFun μ₀ (diagVec V) := by
      rw [empiricalCharFun2D_def, h_cf_formula]
      have hterm : ∀ j : Fin n, Complex.exp ((⟪diagVec V, Y j.val ω₀⟫ : ℂ) * Complex.I) =
          if j.val % 2 = 0 then Complex.exp (((V * Real.pi : ℝ) : ℂ) * Complex.I) else 1 :=
        fun j ↦ by
          dsimp only [Y, ω₀]; by_cases hmod : j.val % 2 = 0
          · simp [hmod, show ⟪diagVec V, x₁⟫ = V * Real.pi by rw [inner_diagVec]; simp [x₁]]
          · simp [hmod, x₀]
      dsimp only [n]; simp_rw [hterm]; rw [sum_even_odd_fin r]; push_cast
      have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hr_ne]; ring
    rw [h_emp_V, sub_self, norm_zero]
    have hw_nn : 0 ≤ (logWeight δ V)⁻¹ := inv_nonneg.mpr (logWeight_pos δ V).le; positivity
  have h_norm_trunc : ∀ ω : ℕ → Bool,
      ‖truncatedInvCharFun κ δ (fun k : Fin n ↦ Y k.val ω) (diagVec U)‖ ≤ 1 / 4 := fun ω ↦ by
    have h_eq : truncatedInvCharFun κ δ (fun k : Fin n ↦ Y k.val ω) (diagVec U) =
        ((thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ : ℝ) : ℂ)⁻¹ := by
      rw [truncatedInvCharFun_def, diagVec_apply, h_emp_U ω, norm_one]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (by linarith)
    rw [h_eq, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have h_diff_ge : ∀ ω : ℕ → Bool,
      (3 / 4 : ℝ) ≤ ‖truncatedInvCharFun κ δ (fun k : Fin n ↦ Y k.val ω) (diagVec U) - 1‖ :=
    fun ω ↦ by
      have htri := norm_sub_norm_le (1 : ℂ)
        (truncatedInvCharFun κ δ (fun k : Fin n ↦ Y k.val ω) (diagVec U))
      rw [norm_one, norm_sub_rev] at htri; linarith [h_norm_trunc ω]
  refine ⟨hμ₀_prob, inferInstance,
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    (iIndepFun_infinitePi (X := fun _ ↦ g) fun _ ↦ measurable_of_finite _).precomp
      Fin.val_injective,
    hY_law, U, mem_smallLocusDiag_iff.mpr ⟨mem_diagonalSet_iff.mpr ⟨U, rfl⟩, by
      rw [diagVec_apply, h_cf_U, norm_one]
      linarith [(thr_eq_of_n_ge_one κ δ (by omega : 1 ≤ n) U) ▸ hk_thr]⟩,
    h_cf_U, ⟨ω₀, hω₀_fav, by rw [h_cf_U, inv_one, norm_one]; linarith [h_norm_trunc ω₀]⟩,
    fun ω ↦ ⟨by rw [h_cf_U, inv_one, norm_one]; linarith [h_diff_ge ω], by
      rw [h_cf_U, inv_one, norm_one, one_pow, one_zpow, mul_one]
      have h1 := pow_le_pow_left₀ (by norm_num) (h_diff_ge ω) 2; norm_num at h1
      linarith [min_le_right ((9 * κ ^ 2 / 16) *
        (Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ / 1)) (1 / 4 : ℝ)]⟩⟩

/-- Counterexample to the literal lower bound `(1/2) * ‖(φ u)⁻¹‖ ≤ ‖1 / φ̃_n(u)‖` in Eq.
`\label{inequality}` (`L377`) across all `u ∈ 𝒜` on `favorableEventDiag`, even when
`κ ≥ 4(√(32p) + β)`. -/
theorem inequality_literal_counterexample :
    ¬ (∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₀]
      {γ : ℝ}, 0 < γ → Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ →
      ∀ {δ p β κ : ℝ}, 0 < δ → 1 / 2 ≤ p → 0 < β → 4 * (Real.sqrt (32 * p) + β) ≤ κ →
        ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
            iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
            ∀ ω ∈ favorableEventDiag κ δ (charFun μ₀) Y,
              ∀ U : ℝ, charFun μ₀ (diagVec U) ≠ 0 →
                (1 / 2 : ℝ) * ‖(charFun μ₀ (diagVec U))⁻¹‖ ≤
                  ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖) := by
  intro h
  let κ : ℝ := 4 * (Real.sqrt (32 * 1) + 1)
  obtain ⟨_, _, hInt, hIndep, hLaw, U, _, hcf1, ⟨ω₀, hω₀, hlt⟩, _⟩ :=
    exists_small_locus_counterexample_witness (δ := 1) (κ := κ) (γ := 1)
      zero_lt_one (by dsimp only [κ]; positivity) (r := 1) le_rfl
  linarith [h _ zero_lt_one hInt (δ := 1) (p := 1) (β := 1) (κ := κ)
    zero_lt_one (by norm_num) zero_lt_one le_rfl (n := 2 * 1) (by omega) hIndep hLaw
    ω₀ hω₀ U (by rw [hcf1]; exact one_ne_zero)]

private lemma counterexample_on_diag_universal
    {P : ℝ → ℝ → ∀ {n : ℕ}, (Fin n → EuclideanSpace ℝ (Fin 2)) →
      (EuclideanSpace ℝ (Fin 2) → ℂ) → ℝ → Prop}
    (hP : ∀ {κ δ : ℝ} {r : ℕ}, 0 < κ → 0 < δ → 1 ≤ r →
      let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.pi, 0]
      let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
        (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
      ∃ U : ℝ, charFun μ₀ (diagVec U) ≠ 0 ∧ ∀ ω : ℕ → Bool,
        P κ δ (n := 2 * r) (fun k ↦ if ω k.val then x₁ else 0) (charFun μ₀) U) :
    ¬ (∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₀]
      {γ : ℝ}, 0 < γ → Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ →
      ∀ {δ p β κ : ℝ}, 0 < δ → 1 / 2 ≤ p → 0 < β → 4 * (Real.sqrt (32 * p) + β) ≤ κ →
        ∃ C > (0 : ℝ), ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
            iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
              μ.real {ω | ∃ U : ℝ, charFun μ₀ (diagVec U) ≠ 0 ∧
                P κ δ (fun k ↦ Y k ω) (charFun μ₀) U} ≤ C * (n : ℝ) ^ (-p)) := by
  intro h
  let κ : ℝ := 4 * (Real.sqrt (32 * 1) + 1)
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.pi, 0]
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  obtain ⟨hμ₀, _, hInt, _, _, _, _, _, _, _⟩ := exists_small_locus_counterexample_witness
    (δ := 1) (κ := κ) (γ := 1) zero_lt_one hκ (r := 1) le_rfl
  obtain ⟨C, _, hbd⟩ := h μ₀ (γ := 1) zero_lt_one hInt (δ := 1) (p := 1) (β := 1) (κ := κ)
    zero_lt_one (by norm_num) zero_lt_one le_rfl
  let r : ℕ := max 1 (Nat.ceil C + 1)
  obtain ⟨_, _, _, hIndep, hLaw, _, _, _, _, _⟩ := exists_small_locus_counterexample_witness
    (δ := 1) (κ := κ) (γ := 1) zero_lt_one hκ (r := r) (le_max_left _ _)
  obtain ⟨U, hU_ne, hU_all⟩ := hP hκ zero_lt_one (le_max_left 1 (Nat.ceil C + 1))
  have h_upper := hbd (n := 2 * r) (by omega) hIndep hLaw
  have h_univ : {ω : ℕ → Bool | ∃ U' : ℝ, charFun μ₀ (diagVec U') ≠ 0 ∧
      P κ 1 (fun k : Fin (2 * r) ↦ if ω k.val then x₁ else 0) (charFun μ₀) U'} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦ ⟨U, hU_ne, hU_all ω⟩
  rw [h_univ, probReal_univ, Real.rpow_neg_one, ← div_eq_mul_inv] at h_upper
  have hC_lt : C < ((2 * r : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil C
    have h2 : (Nat.ceil C + 1 : ℝ) ≤ r := by exact_mod_cast le_max_right 1 (Nat.ceil C + 1)
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast le_max_left 1 (Nat.ceil C + 1)
    push_cast; linarith
  linarith [(div_lt_one (by positivity : (0 : ℝ) < ((2 * r : ℕ) : ℝ))).mpr hC_lt]

/-- Counterexample to literal Corollary `\label{emptotrue}` (`L370`) on the unrestricted diagonal
`𝒜`, even when `κ ≥ 4(√(32p) + β)`. -/
theorem cor_emptotrue_literal_counterexample :
    ¬ (∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₀]
      {γ : ℝ}, 0 < γ → Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ →
      ∀ {δ p β κ : ℝ}, 0 < δ → 1 / 2 ≤ p → 0 < β → 4 * (Real.sqrt (32 * p) + β) ≤ κ →
        ∃ C > (0 : ℝ), ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
            iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
              μ.real {ω | ∃ U : ℝ, charFun μ₀ (diagVec U) ≠ 0 ∧
                (1 / 2 : ℝ) * ‖(charFun μ₀ (diagVec U))⁻¹‖ <
                  ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U) -
                    (charFun μ₀ (diagVec U))⁻¹‖} ≤ C * (n : ℝ) ^ (-p)) :=
  counterexample_on_diag_universal (P := fun κ δ {n} xvec φ U ↦
      (1 / 2 : ℝ) * ‖(φ (diagVec U))⁻¹‖ <
        ‖truncatedInvCharFun κ δ xvec (diagVec U) - (φ (diagVec U))⁻¹‖)
    fun hκ hδ hr ↦ by
      obtain ⟨_, _, _, _, _, U, _, hcf1, _, h_all⟩ :=
        exists_small_locus_counterexample_witness (γ := 1) hδ hκ hr
      exact ⟨U, by rw [hcf1]; exact one_ne_zero, fun ω ↦ (h_all ω).1⟩

/-- Counterexample to literal Lemma `\label{nk}` (`L350`) on the unrestricted diagonal `𝒜` even
under the strengthened threshold `κ ≥ 4(√(32p) + β)`. -/
theorem lemma_nk_literal_counterexample_strong :
    ¬ (∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₀]
      {γ : ℝ}, 0 < γ → Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ →
      ∀ {δ p β κ : ℝ}, 0 < δ → 1 / 2 ≤ p → 0 < β → 4 * (Real.sqrt (32 * p) + β) ≤ κ →
        ∃ C > (0 : ℝ), ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
            iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
              μ.real {ω | ∃ U : ℝ, charFun μ₀ (diagVec U) ≠ 0 ∧
                ((9 * κ ^ 2 / 16) *
                    (Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                      ‖charFun μ₀ (diagVec U)‖ ^ 4) ⊓
                    ((1 / 4 : ℝ) * ‖charFun μ₀ (diagVec U)‖ ^ (-2 : ℤ))) <
                  ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U) -
                    (charFun μ₀ (diagVec U))⁻¹‖ ^ 2} ≤ C * (n : ℝ) ^ (-p)) :=
  counterexample_on_diag_universal (P := fun κ δ {n} xvec φ U ↦
      ((9 * κ ^ 2 / 16) *
          (Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ / ‖φ (diagVec U)‖ ^ 4) ⊓
          ((1 / 4 : ℝ) * ‖φ (diagVec U)‖ ^ (-2 : ℤ))) <
        ‖truncatedInvCharFun κ δ xvec (diagVec U) - (φ (diagVec U))⁻¹‖ ^ 2)
    fun hκ hδ hr ↦ by
      obtain ⟨_, _, _, _, _, U, _, hcf1, _, h_all⟩ :=
        exists_small_locus_counterexample_witness (γ := 1) hδ hκ hr
      exact ⟨U, by rw [hcf1]; exact one_ne_zero, fun ω ↦ (h_all ω).2⟩

/-- Counterexample to literal Lemma `\label{nk}` (`L347-351`) with `κ ≥ 2(√(32p) + β)` on the
unrestricted diagonal `𝒜`. -/
theorem lemma_nk_literal_counterexample :
    ¬ (∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₀]
      {γ : ℝ}, 0 < γ → Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀ →
      ∀ {δ p β κ : ℝ}, 0 < δ → 1 / 2 ≤ p → 0 < β → 2 * (Real.sqrt (32 * p) + β) ≤ κ →
        ∃ C > (0 : ℝ), ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
            iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
              μ.real {ω | ∃ U : ℝ, charFun μ₀ (diagVec U) ≠ 0 ∧
                ((9 * κ ^ 2 / 16) *
                    (Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                      ‖charFun μ₀ (diagVec U)‖ ^ 4) ⊓
                    ((1 / 4 : ℝ) * ‖charFun μ₀ (diagVec U)‖ ^ (-2 : ℤ))) <
                  ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U) -
                    (charFun μ₀ (diagVec U))⁻¹‖ ^ 2} ≤ C * (n : ℝ) ^ (-p)) :=
  fun h ↦ lemma_nk_literal_counterexample_strong fun μ₀ _ γ hγ hInt δ p β κ hδ hp hβ hκ ↦
    h μ₀ hγ hInt hδ hp hβ (by linarith [Real.sqrt_nonneg (32 * p)])

/-! ### 2. Repaired Pointwise and High-Probability Truncation Bounds -/

/-- Upper bound `‖truncatedInvCharFun κ δ xvec u‖ ≤ (thresholdKappa κ δ n (u 0) * (√n)⁻¹)⁻¹`. -/
lemma norm_truncatedInvCharFun_le_thr_inv {κ δ : ℝ} {n : ℕ}
    (xvec : Fin n → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2))
    (hthr : 0 < thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹) :
    ‖truncatedInvCharFun κ δ xvec u‖ ≤ (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹)⁻¹ := by
  rw [truncatedInvCharFun_def]; dsimp only; split_ifs with hc
  · rw [norm_inv]; exact (inv_le_inv₀ (lt_of_lt_of_le hthr hc) hthr).mpr hc
  · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hthr.le]

private lemma thr_nn_of_fav {κ δ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {xvec : Fin n → EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {u : EuclideanSpace ℝ (Fin 2)}
    (hfav : ‖empiricalCharFun2D xvec u - φ u‖ ≤
      (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹) :
    0 ≤ thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹ := by
  rw [thr_eq_of_n_ge_one κ δ hn]
  linarith [norm_nonneg (empiricalCharFun2D xvec u - φ u)]

private lemma truncatedInvCharFun_norm_le_of_close_mul {κ δ M : ℝ} (hM : 0 ≤ M)
    {n : ℕ} {xvec : Fin n → EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {u : EuclideanSpace ℝ (Fin 2)}
    (hthr_nn : 0 ≤ thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹) (hφ : φ u ≠ 0)
    (hclose : ‖empiricalCharFun2D xvec u - φ u‖ ≤
      M * (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹)) :
    ‖truncatedInvCharFun κ δ xvec u‖ ≤ (M + 1) * ‖(φ u)⁻¹‖ := by
  set thr : ℝ := thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹
  have hφ_pos : 0 < ‖φ u‖ := norm_pos_iff.mpr hφ
  have htri : ‖φ u‖ ≤ ‖empiricalCharFun2D xvec u‖ + ‖empiricalCharFun2D xvec u - φ u‖ := by
    have := norm_add_le (empiricalCharFun2D xvec u) (φ u - empiricalCharFun2D xvec u)
    rwa [add_sub_cancel, norm_sub_rev] at this
  have h_inv_bd : ∀ x : ℝ, 0 < x → ‖φ u‖ ≤ (M + 1) * x → x⁻¹ ≤ (M + 1) * ‖(φ u)⁻¹‖ :=
    fun x hx hle ↦ by
      rw [norm_inv]
      exact ((inv_le_inv₀ hx (by positivity)).mpr ((div_le_iff₀ (by linarith)).mpr
        (hle.trans_eq (mul_comm _ _)))).trans_eq (by field_simp [hφ_pos.ne'])
  rw [truncatedInvCharFun_def]; dsimp only; split_ifs with hcond
  · rw [norm_inv]
    exact h_inv_bd _ (by nlinarith [mul_le_mul_of_nonneg_left hcond hM])
      (by nlinarith [mul_le_mul_of_nonneg_left hcond hM])
  · push Not at hcond; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hthr_nn]
    exact h_inv_bd thr (lt_of_le_of_lt (norm_nonneg _) hcond) (by nlinarith)

private lemma truncatedInvCharFun_sub_norm_lt_of_close_large_mul {κ δ M : ℝ}
    (hM : 0 < M) {n : ℕ} {xvec : Fin n → EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {u : EuclideanSpace ℝ (Fin 2)}
    (hthr_nn : 0 ≤ thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹)
    (hlarge : (M + 1) * (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹) < ‖φ u‖)
    (hclose : ‖empiricalCharFun2D xvec u - φ u‖ ≤
      M * (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹)) :
    ‖truncatedInvCharFun κ δ xvec u - (φ u)⁻¹‖ < M * ‖(φ u)⁻¹‖ ∧
      ‖truncatedInvCharFun κ δ xvec u - (φ u)⁻¹‖ ≤
        M * (M + 1) * (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹) / ‖φ u‖ ^ 2 := by
  set thr : ℝ := thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹
  have hφ_pos : 0 < ‖φ u‖ := lt_of_le_of_lt (mul_nonneg (by positivity) hthr_nn) hlarge
  have htri : ‖φ u‖ - ‖empiricalCharFun2D xvec u‖ ≤ ‖empiricalCharFun2D xvec u - φ u‖ := by
    have := norm_sub_norm_le (φ u) (empiricalCharFun2D xvec u); rwa [norm_sub_rev] at this
  have hemp_gt : thr < ‖empiricalCharFun2D xvec u‖ := by linarith
  have hemp_pos : 0 < ‖empiricalCharFun2D xvec u‖ := lt_of_le_of_lt hthr_nn hemp_gt
  have hM1 : (0 : ℝ) < M + 1 := by linarith
  have hemp_ge_phi : ‖φ u‖ / (M + 1) ≤ ‖empiricalCharFun2D xvec u‖ := by
    nlinarith [div_mul_cancel₀ ‖φ u‖ hM1.ne']
  have h_trunc : truncatedInvCharFun κ δ xvec u = (empiricalCharFun2D xvec u)⁻¹ := by
    rw [truncatedInvCharFun_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hemp_gt.le hnot
  rw [h_trunc, inv_sub_inv (norm_pos_iff.mp hemp_pos) (norm_pos_iff.mp hφ_pos), norm_div, norm_mul,
    mul_comm ‖empiricalCharFun2D xvec u‖ ‖φ u‖, norm_sub_rev]
  have h_den : ‖φ u‖ ^ 2 / (M + 1) ≤ ‖φ u‖ * ‖empiricalCharFun2D xvec u‖ :=
    (mul_le_mul_of_nonneg_left hemp_ge_phi hφ_pos.le).trans_eq' (by ring)
  refine ⟨?_, ?_⟩
  · rw [div_lt_iff₀ (mul_pos hφ_pos hemp_pos), norm_inv]
    exact ((hclose.trans_lt (by nlinarith [div_mul_cancel₀ (M * ‖φ u‖) hM1.ne'] :
      M * thr < M * ‖φ u‖ / (M + 1))).trans_eq (by field_simp [hφ_pos.ne', hM1.ne'])).trans_le
        (mul_le_mul_of_nonneg_left h_den (by positivity))
  · rw [div_le_div_iff₀ (mul_pos hφ_pos hemp_pos) (sq_pos_of_pos hφ_pos)]
    exact ((mul_le_mul_of_nonneg_right hclose (sq_nonneg _)).trans_eq
      (by field_simp [hM1.ne'])).trans (mul_le_mul_of_nonneg_left h_den (by positivity))

/-- General all-frequency truncation error bound when `‖φ̂_n(u) - φ u‖ ≤ M * thr`. -/
lemma truncatedInvCharFun_sub_norm_le_of_close_all_mul {κ δ M : ℝ} (hκ : 0 ≤ κ)
    (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) {xvec : Fin n → EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {u : EuclideanSpace ℝ (Fin 2)} (hφ : φ u ≠ 0)
    (hclose : ‖empiricalCharFun2D xvec u - φ u‖ ≤
      M * (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹)) :
    ‖truncatedInvCharFun κ δ xvec u - (φ u)⁻¹‖ ≤
      min ((M + 2) * (M + 1) * (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹) / ‖φ u‖ ^ 2)
        ((M + 2) * ‖(φ u)⁻¹‖) := by
  set thr : ℝ := thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹
  have hthr_nn : 0 ≤ thr := by
    dsimp only [thr]; rw [thr_eq_of_n_ge_one κ δ hn]
    have hw := (logWeight_pos δ (u 0)).le; positivity
  have hφ_pos : 0 < ‖φ u‖ := norm_pos_iff.mpr hφ
  by_cases hlarge : (M + 1) * thr < ‖φ u‖
  · obtain ⟨h1, h2⟩ := truncatedInvCharFun_sub_norm_lt_of_close_large_mul hM hthr_nn hlarge hclose
    exact le_min (h2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        hthr_nn) (sq_nonneg _)))
      (h1.le.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  · push Not at hlarge
    have h_bd2 : ‖truncatedInvCharFun κ δ xvec u - (φ u)⁻¹‖ ≤ (M + 2) * ‖(φ u)⁻¹‖ :=
      (norm_sub_le _ _).trans (by
        linarith [truncatedInvCharFun_norm_le_of_close_mul hM.le hthr_nn hφ hclose])
    refine le_min ?_ h_bd2
    exact (h_bd2.trans_eq (by rw [norm_inv, mul_one])).trans
      ((mul_le_mul_of_nonneg_left ((one_le_div hφ_pos).mpr hlarge) (by positivity)).trans_eq
        (by ring))

private lemma close_half_of_fav {κ δ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {xvec : Fin n → EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {u : EuclideanSpace ℝ (Fin 2)}
    (hfav : ‖empiricalCharFun2D xvec u - φ u‖ ≤
      (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹) :
    ‖empiricalCharFun2D xvec u - φ u‖ ≤
      (1 / 2 : ℝ) * (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹) := by
  rw [thr_eq_of_n_ge_one κ δ hn]; linarith

/-- Repaired upper bound of Eq. `\label{inequality}` (`L377`): on `favorableEventDiag`, the upper
inequality `‖1 / φ̃_n(u)‖ ≤ (3/2) ‖1 / φ(u)‖` holds for EVERY `u ∈ 𝒜` with `φ u ≠ 0`. -/
theorem inequality_upper_on_favorable {Ω : Type*} {κ δ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)}
    {ω : Ω} (hω : ω ∈ favorableEventDiag κ δ φ Y) {U : ℝ} (hφ : φ (diagVec U) ≠ 0) :
    ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖ ≤
      (3 / 2 : ℝ) * ‖(φ (diagVec U))⁻¹‖ := by
  have hfav : ‖empiricalCharFun2D (fun k ↦ Y k ω) (diagVec U) - φ (diagVec U)‖ ≤
      (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ ((diagVec U) 0))⁻¹ := by
    simpa [diagVec_apply] using (mem_favorableEventDiag_iff.mp hω) U
  exact (truncatedInvCharFun_norm_le_of_close_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (thr_nn_of_fav hn hfav) hφ (close_half_of_fav hn hfav)).trans_eq (by ring)

/-- Anti-diagonal counterpart of `inequality_upper_on_favorable`. -/
theorem inequality_upper_antiDiag_on_favorable {Ω : Type*} {κ δ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)}
    {ω : Ω} (hω : ω ∈ favorableEventAntiDiag κ δ φ Y) {U : ℝ} (hφ : φ (antiDiagVec U) ≠ 0) :
    ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U)‖ ≤
      (3 / 2 : ℝ) * ‖(φ (antiDiagVec U))⁻¹‖ := by
  have hfav : ‖empiricalCharFun2D (fun k ↦ Y k ω) (antiDiagVec U) - φ (antiDiagVec U)‖ ≤
      (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ ((antiDiagVec U) 0))⁻¹ := by
    simpa [antiDiagVec_apply_zero] using (mem_favorableEventAntiDiag_iff.mp hω) U
  exact (truncatedInvCharFun_norm_le_of_close_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (thr_nn_of_fav hn hfav) hφ (close_half_of_fav hn hfav)).trans_eq (by ring)

private lemma close_and_large_half {κ δ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {xvec : Fin n → EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {u : EuclideanSpace ℝ (Fin 2)}
    (hlarge : (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ < ‖φ u‖)
    (hfav : ‖empiricalCharFun2D xvec u - φ u‖ ≤
      (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹) :
    ‖truncatedInvCharFun κ δ xvec u - (φ u)⁻¹‖ < (1 / 2 : ℝ) * ‖(φ u)⁻¹‖ ∧
      ‖truncatedInvCharFun κ δ xvec u - (φ u)⁻¹‖ ≤
        (3 * κ / 8) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ / ‖φ u‖ ^ 2 := by
  have hres := truncatedInvCharFun_sub_norm_lt_of_close_large_mul (by norm_num : (0 : ℝ) < 1 / 2)
    (thr_nn_of_fav hn hfav) (by rw [thr_eq_of_n_ge_one κ δ hn]; linarith)
    (close_half_of_fav hn hfav)
  exact ⟨hres.1, hres.2.trans_eq (by rw [thr_eq_of_n_ge_one κ δ hn]; ring)⟩

private lemma inequality_of_large_close {κ δ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {xvec : Fin n → EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {u : EuclideanSpace ℝ (Fin 2)}
    (hlarge : (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ < ‖φ u‖)
    (hfav : ‖empiricalCharFun2D xvec u - φ u‖ ≤
      (κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹) :
    (1 / 2 : ℝ) * ‖(φ u)⁻¹‖ ≤ ‖truncatedInvCharFun κ δ xvec u‖ ∧
      ‖truncatedInvCharFun κ δ xvec u‖ ≤ (3 / 2 : ℝ) * ‖(φ u)⁻¹‖ := by
  have hthr_nn := thr_nn_of_fav hn hfav
  have hφ : φ u ≠ 0 := by
    have hthr' : 0 ≤ (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (u 0))⁻¹ := by
      have := hthr_nn; rw [thr_eq_of_n_ge_one κ δ hn] at this; linarith
    exact norm_pos_iff.mp (lt_of_le_of_lt hthr' hlarge)
  have hlt := (close_and_large_half hn hlarge hfav).1
  have htri := norm_sub_norm_le (φ u)⁻¹ (truncatedInvCharFun κ δ xvec u)
  rw [norm_sub_rev] at htri
  exact ⟨by linarith, by
    linarith [truncatedInvCharFun_norm_le_of_close_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hthr_nn hφ (close_half_of_fav hn hfav)]⟩

/-- Repaired two-sided Eq. `\label{inequality}` (`L377`): on `favorableEventDiag`, both bounds
`(1/2) ‖(φ u)⁻¹‖ ≤ ‖1 / φ̃_n(u)‖ ≤ (3/2) ‖(φ u)⁻¹‖` hold on the large locus `𝒜₂`. -/
theorem inequality_on_favorable_large_locus {Ω : Type*} {κ δ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)}
    {ω : Ω} (hω : ω ∈ favorableEventDiag κ δ φ Y) {U : ℝ}
    (hU : diagVec U ∈ largeLocusDiag κ δ n φ) :
    (1 / 2 : ℝ) * ‖(φ (diagVec U))⁻¹‖ ≤
        ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖ ∧
      ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U)‖ ≤
        (3 / 2 : ℝ) * ‖(φ (diagVec U))⁻¹‖ :=
  inequality_of_large_close hn (mem_largeLocusDiag_iff.mp hU).2
    (by simpa [diagVec_apply] using (mem_favorableEventDiag_iff.mp hω) U)

/-- Anti-diagonal counterpart of `inequality_on_favorable_large_locus`. -/
theorem inequality_antiDiag_on_favorable_large_locus {Ω : Type*} {κ δ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)}
    {ω : Ω} (hω : ω ∈ favorableEventAntiDiag κ δ φ Y) {U : ℝ}
    (hU : antiDiagVec U ∈ largeLocusAntiDiag κ δ n φ) :
    (1 / 2 : ℝ) * ‖(φ (antiDiagVec U))⁻¹‖ ≤
        ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U)‖ ∧
      ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (antiDiagVec U)‖ ≤
        (3 / 2 : ℝ) * ‖(φ (antiDiagVec U))⁻¹‖ :=
  inequality_of_large_close hn (mem_largeLocusAntiDiag_iff.mp hU).2
    (by simpa [antiDiagVec_apply_zero] using (mem_favorableEventAntiDiag_iff.mp hω) U)

/-- Repaired Corollary `\label{emptotrue}` (`L370`) on the large diagonal locus `𝒜₂` with
threshold `κ ≥ 4(√(32p) + β)`:
`ℙ[∃ u ∈ 𝒜₂, |1/φ̃_n(u) - 1/φ(u)| > (1/2) |1/φ(u)|] ≤ C n^{-p}`. -/
theorem cor_emptotrue_large_locus {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ p β κ : ℝ} (hδ : 0 < δ) (hp : 1 / 2 ≤ p) (hβ : 0 < β)
    (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        μ.real {ω | ∃ u ∈ largeLocusDiag κ δ n (charFun μ₀),
          (1 / 2 : ℝ) * ‖(charFun μ₀ u)⁻¹‖ <
            ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) u - (charFun μ₀ u)⁻¹‖} ≤
          C * (n : ℝ) ^ (-p) := by
  obtain ⟨C, hC_pos, hbd⟩ := lemma_set hγ hInt hδ hp hβ hκ
  refine ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦
    (measureReal_mono ?_).trans (hbd hn hY_indep hY_law).1⟩
  rintro ω ⟨u, hu, hgt⟩ hfav
  obtain ⟨U, rfl⟩ := mem_diagonalSet_iff.mp (mem_largeLocusDiag_iff.mp hu).1
  exact absurd (close_and_large_half hn (mem_largeLocusDiag_iff.mp hu).2
    (by simpa [diagVec_apply] using (mem_favorableEventDiag_iff.mp hfav) U)).1
    (not_lt.mpr hgt.le)

/-- Repaired anti-diagonal Corollary `\label{emptotrue}` (`L370`, `L380`) on `𝒜̃₂` with threshold
`κ ≥ 4(√(32p) + β)`. -/
theorem cor_emptotrue_antiDiag_large_locus {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ p β κ : ℝ} (hδ : 0 < δ) (hp : 1 / 2 ≤ p) (hβ : 0 < β)
    (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        μ.real {ω | ∃ u ∈ largeLocusAntiDiag κ δ n (charFun μ₀),
          (1 / 2 : ℝ) * ‖(charFun μ₀ u)⁻¹‖ <
            ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) u - (charFun μ₀ u)⁻¹‖} ≤
          C * (n : ℝ) ^ (-p) := by
  obtain ⟨C, hC_pos, hbd⟩ := lemma_set hγ hInt hδ hp hβ hκ
  refine ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦
    (measureReal_mono ?_).trans (hbd hn hY_indep hY_law).2⟩
  rintro ω ⟨u, hu, hgt⟩ hfav
  obtain ⟨U, rfl⟩ := mem_antiDiagonalSet_iff.mp (mem_largeLocusAntiDiag_iff.mp hu).1
  exact absurd (close_and_large_half hn (mem_largeLocusAntiDiag_iff.mp hu).2
    (by simpa [antiDiagVec_apply_zero] using (mem_favorableEventAntiDiag_iff.mp hfav) U)).1
    (not_lt.mpr hgt.le)

/-- Squared truncation error minimum bound from linear rate and inverse-norm bounds. -/
lemma sq_sub_norm_le_min_of_bounds {δ c₁ c₂ c₂_sq U : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {z φ : ℂ}
    (h1 : ‖z - φ⁻¹‖ ≤ c₁ * Real.sqrt (Real.log n / n) * (logWeight δ U)⁻¹ / ‖φ‖ ^ 2)
    (h2 : ‖z - φ⁻¹‖ ≤ c₂ * ‖φ⁻¹‖) (hc₂ : c₂ ^ 2 = c₂_sq) :
    ‖z - φ⁻¹‖ ^ 2 ≤
      (c₁ ^ 2 * (Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ / ‖φ‖ ^ 4)) ⊓
        (c₂_sq * ‖φ‖ ^ (-2 : ℤ)) := by
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  refine le_min ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_) ?_
  · rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), zpow_neg, zpow_two, inv_pow,
      div_eq_mul_inv]; ring
  · have hp := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, hc₂, norm_inv, inv_pow] at hp; rwa [zpow_neg, zpow_two, ← sq]

/-- Repaired Lemma `\label{nk}` (`L347-351`) on the large diagonal locus `𝒜₂` with
`κ ≥ 4(√(32p) + β)`: the literal constants `9κ²/16` and `1/4` hold on `𝒜₂`. -/
theorem lemma_nk_large_locus {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ₀] {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ p β κ : ℝ} (hδ : 0 < δ) (hp : 1 / 2 ≤ p) (hβ : 0 < β)
    (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        μ.real {ω | ∃ U : ℝ, diagVec U ∈ largeLocusDiag κ δ n (charFun μ₀) ∧
          ((9 * κ ^ 2 / 16) *
              (Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                ‖charFun μ₀ (diagVec U)‖ ^ 4) ⊓
              ((1 / 4 : ℝ) * ‖charFun μ₀ (diagVec U)‖ ^ (-2 : ℤ))) <
            ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U) -
              (charFun μ₀ (diagVec U))⁻¹‖ ^ 2} ≤ C * (n : ℝ) ^ (-p) := by
  obtain ⟨C, hC_pos, hbd⟩ := lemma_set hγ hInt hδ hp hβ hκ
  refine ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦
    (measureReal_mono ?_).trans (hbd hn hY_indep hY_law).1⟩
  rintro ω ⟨U, hU, hgt⟩ hfav
  obtain ⟨h1, h2⟩ := close_and_large_half hn (mem_largeLocusDiag_iff.mp hU).2
    (by simpa [diagVec_apply] using (mem_favorableEventDiag_iff.mp hfav) U)
  rw [diagVec_apply] at h2
  have hsq := (sq_sub_norm_le_min_of_bounds (δ := δ) (c₁ := 3 * κ / 8) (c₂ := 1 / 2)
    (c₂_sq := 1 / 4) hn h2 h1.le (by norm_num)).trans
    (min_le_min (mul_le_mul_of_nonneg_right
      (show (3 * κ / 8) ^ 2 ≤ 9 * κ ^ 2 / 16 by nlinarith [sq_nonneg κ]) (by positivity)) le_rfl)
  exact absurd hsq (not_le.mpr hgt)

/-- Repaired Lemma `\label{nk}` (`L347-351`) on ALL of `𝒜` (where `φ(u) ≠ 0`): with
`κ ≥ 4(√(32p) + β)`, the sharp all-diagonal constants are `225 κ² / 64` and `25 / 4`. -/
theorem lemma_nk_all_diag {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ₀]
    {γ : ℝ} (hγ : 0 < γ)
    (hInt : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (2 + γ)) μ₀)
    {δ p β κ : ℝ} (hδ : 0 < δ) (hp : 1 / 2 ≤ p) (hβ : 0 < β)
    (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {n : ℕ}, 1 ≤ n → ∀ {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
      iIndepFun Y μ → (∀ j, HasLaw (Y j) μ₀ μ) →
        μ.real {ω | ∃ U : ℝ, charFun μ₀ (diagVec U) ≠ 0 ∧
          ((225 * κ ^ 2 / 64) *
              (Real.log n * (logWeight δ U) ^ (-2 : ℤ) * (n : ℝ)⁻¹ /
                ‖charFun μ₀ (diagVec U)‖ ^ 4) ⊓
              ((25 / 4 : ℝ) * ‖charFun μ₀ (diagVec U)‖ ^ (-2 : ℤ))) <
            ‖truncatedInvCharFun κ δ (fun k ↦ Y k ω) (diagVec U) -
              (charFun μ₀ (diagVec U))⁻¹‖ ^ 2} ≤ C * (n : ℝ) ^ (-p) := by
  have hκ_nn : 0 ≤ κ := by linarith [Real.sqrt_nonneg (32 * p)]
  obtain ⟨C, hC_pos, hbd⟩ := lemma_set hγ hInt hδ hp hβ hκ
  refine ⟨C, hC_pos, fun {Ω} _ μ _ n hn Y hY_indep hY_law ↦
    (measureReal_mono ?_).trans (hbd hn hY_indep hY_law).1⟩
  rintro ω ⟨U, hφ, hgt⟩ hfav
  have hpt := truncatedInvCharFun_sub_norm_le_of_close_all_mul hκ_nn (by norm_num : (0 : ℝ) < 1 / 2)
    hn hφ (close_half_of_fav hn
      (by simpa [diagVec_apply] using (mem_favorableEventDiag_iff.mp hfav) U))
  rw [diagVec_apply, thr_eq_of_n_ge_one κ δ hn] at hpt
  have hsq := sq_sub_norm_le_min_of_bounds (δ := δ) (c₁ := 15 * κ / 8) (c₂ := 5 / 2)
    (c₂_sq := 25 / 4) hn ((hpt.trans (min_le_left _ _)).trans_eq (by ring))
    ((hpt.trans (min_le_right _ _)).trans_eq (by ring)) (by norm_num)
  rw [show (15 * κ / 8) ^ 2 = 225 * κ ^ 2 / 64 by ring] at hsq
  exact absurd hsq (not_le.mpr hgt)

end Papers.arxiv_2011_12697
