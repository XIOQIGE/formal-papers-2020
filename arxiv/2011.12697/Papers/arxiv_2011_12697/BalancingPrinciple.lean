module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katerina Papagiannouli, "A Lepskiĭ-type
   stopping rule for the covariance estimation of multi-dimensional Lévy processes",
   arXiv:2011.12697, https://arxiv.org/abs/2011.12697. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12697.Defs
public import Papers.arxiv_2011_12697.LepskiStopping
public import Papers.arxiv_2011_12697.Concentration
public import Papers.arxiv_2011_12697.UniformCharFun
public import Papers.arxiv_2011_12697.TruncatedCharFun
public import Papers.arxiv_2011_12697.StochasticError

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-!
# Section 5: Balancing Principle, Counterexamples, and Repaired Convergence Bounds

Formalization of Section 5 (`\label{sec:bp}`) of Katerina Papagiannouli, *A Lepskiĭ-type
stopping rule for the covariance estimation of multi-dimensional Lévy processes*
(`arXiv:2011.12697`), under standard Lean axioms. Main declarations cover `\label{ubal}`
(`balancingFreqHeuristic_eq_balance_at_threshold`), modulus/continuity and the `\label{as2}`
antitonicity counterexample (`exists_truncatedCharFun_not_antitone`), `\label{bound}`
(`bound_factor_counterexample`), `\label{stochange}` and `\label{stobalance}` disproof/repair
(`stobalance_literal_counterexample`, `stobalance_repaired`), counterexamples to `\label{uhat}`
(`literalBalancingIndex_counterexample`) and constant `5` in `\label{result1}`
(`result1_const_five_counterexample`), repaired deterministic/probabilistic and end-to-end
`spectralCovEst` bounds (`theorem_result1_repaired`, `theorem_result1_oracle_comparison`,
`theorem_result1_oracle_comparison_eq`, `theorem_result1_probabilistic`,
`theorem_result1_probabilistic_oracle`, `theorem_result1_spectralCovEst`), and non-vacuity
witnesses (`nonvacuity_balancing_principle`, `nonvacuity_balancing_spectralCovEst`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12697

private lemma zpow_neg_two_nonneg (x : ℝ) : 0 ≤ x ^ (-2 : ℤ) := by
  rw [zpow_neg]; exact inv_nonneg.mpr (sq_nonneg x)

private lemma mem_filter_iff_bp {α : Type*} {s : Finset α} {p : α → Prop}
    {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

/-! ### 1. Heuristic Balancing Frequency (`\label{ubal}`) -/

/-- Exact formula for `stochasticBoundEmp C κ δ Y U` at the truncation threshold. -/
theorem stochasticBoundEmp_eq_at_threshold {C κ δ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 2 ≤ n)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) {U : ℝ} (hU : U ≠ 0)
    (hthr : ‖truncatedCharFun κ δ Y (diagVec U)‖ =
      thresholdKappa κ δ n U * (Real.sqrt n)⁻¹) :
    stochasticBoundEmp C κ δ Y U = (4 * C * (n : ℝ)) / (κ * U ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hw := (logWeight_pos δ U).ne'
  have hsn := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsl := (Real.sqrt_pos.mpr (Real.log_pos hn1)).ne'
  rw [stochasticBoundEmp_def, hthr, thresholdKappa_def, Real.sqrt_mul hn_pos.le, zpow_neg]
  field_simp [hκ.ne', hU, hw, hsn, hsl]
  rw [Real.sq_sqrt hn_pos.le]; ring

/-- Characterization of `U_bal` (`\label{ubal}`): at the threshold,
`stochasticBoundEmp C κ δ Y U = detErrorEnvelope M r U ↔ U = balancingFreqHeuristic C κ M r n`. -/
theorem balancingFreqHeuristic_eq_balance_at_threshold {C κ δ M r : ℝ}
    (hC : 0 < C) (hκ : 0 < κ) (hM : 0 < M) (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) {U : ℝ} (hU : 0 < U)
    (hthr : ‖truncatedCharFun κ δ Y (diagVec U)‖ =
      thresholdKappa κ δ n U * (Real.sqrt n)⁻¹) :
    stochasticBoundEmp C κ δ Y U = detErrorEnvelope M r U ↔
      U = balancingFreqHeuristic C κ M r n := by
  rw [stochasticBoundEmp_eq_at_threshold hκ hn Y hU.ne' hthr, detErrorEnvelope_def,
    balancingFreqHeuristic_def]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hUr_pos : 0 < U ^ (2 - r) := Real.rpow_pos_of_pos hU _
  have hden_pos : 0 < κ * (2 : ℝ) ^ (r / 2) * M := by positivity
  let A : ℝ := (4 * C) / (κ * (2 : ℝ) ^ (r / 2) * M)
  have hA_pos : 0 < A := div_pos (by positivity) hden_pos
  have hU_split : U ^ (2 : ℕ) = U ^ (2 - r) * U ^ r := by
    rw [← Real.rpow_natCast U 2, ← Real.rpow_add hU]; simp
  have hpow_iff :
      (4 * C * (n : ℝ)) / (κ * U ^ 2) = M * (2 : ℝ) ^ (r / 2) / U ^ (2 - r) ↔
        U ^ r = A * (n : ℝ) := by
    rw [div_eq_div_iff (by positivity) hUr_pos.ne', hU_split]
    constructor <;> intro h
    · have h1 := mul_right_cancel₀ hUr_pos.ne' (by rw [h]; ring :
        4 * C * (n : ℝ) * U ^ (2 - r) = (κ * (2 : ℝ) ^ (r / 2) * M * U ^ r) * U ^ (2 - r))
      dsimp only [A]; field_simp [hden_pos.ne']; linarith
    · have h1 : A * (n : ℝ) * (κ * (2 : ℝ) ^ (r / 2) * M) = 4 * C * (n : ℝ) := by
        dsimp only [A]; field_simp [hden_pos.ne']
      rw [← h1, h]; ring
  rw [hpow_iff]
  constructor <;> intro h
  · calc U = (U ^ r) ^ (1 / r) := by rw [← Real.rpow_mul hU.le, mul_one_div_cancel hr.ne',
        Real.rpow_one]
      _ = A ^ (1 / r) * (n : ℝ) ^ (1 / r) := by rw [h, Real.mul_rpow hA_pos.le hn_pos.le]
  · rw [h, ← Real.mul_rpow hA_pos.le hn_pos.le, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hr.ne', Real.rpow_one]

/-! ### 2. Truncated Characteristic Modulus, Continuity, and Envelopes -/

/-- Exact maximum formula for `‖truncatedCharFun κ δ Y u‖` when `0 < κ` and `2 ≤ n`. -/
theorem norm_truncatedCharFun_eq_max {κ : ℝ} (hκ : 0 < κ) (δ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖truncatedCharFun κ δ Y u‖ =
      max ‖empiricalCharFun2D Y u‖ (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hthr : 0 < thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹ :=
    mul_pos (thresholdKappa_pos hκ δ hn (u 0)) (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos))
  rw [truncatedCharFun_def, truncatedInvCharFun_def, norm_inv]; dsimp only
  split_ifs with h
  · rw [norm_inv, inv_inv, max_eq_left h]
  · push Not at h
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hthr.le, inv_inv, max_eq_right h.le]

/-- Lower threshold bound `thresholdKappa κ δ n (u 0) * (√n)⁻¹ ≤ ‖truncatedCharFun κ δ Y u‖`. -/
theorem thresholdKappa_le_norm_truncatedCharFun {κ : ℝ} (hκ : 0 < κ) (δ : ℝ) {n : ℕ}
    (hn : 2 ≤ n) (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹ ≤ ‖truncatedCharFun κ δ Y u‖ := by
  rw [norm_truncatedCharFun_eq_max hκ δ hn]; exact le_max_right _ _

/-- Dominance `‖empiricalCharFun2D Y u‖ ≤ ‖truncatedCharFun κ δ Y u‖` for `0 < κ`, `2 ≤ n`. -/
theorem norm_empiricalCharFun2D_le_norm_truncatedCharFun {κ : ℝ} (hκ : 0 < κ) (δ : ℝ) {n : ℕ}
    (hn : 2 ≤ n) (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖empiricalCharFun2D Y u‖ ≤ ‖truncatedCharFun κ δ Y u‖ := by
  rw [norm_truncatedCharFun_eq_max hκ δ hn]; exact le_max_left _ _

/-- Strict positivity of `‖truncatedCharFun κ δ Y u‖` for `0 < κ` and `2 ≤ n`. -/
theorem norm_truncatedCharFun_pos {κ : ℝ} (hκ : 0 < κ) (δ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    0 < ‖truncatedCharFun κ δ Y u‖ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  exact lt_of_lt_of_le
    (mul_pos (thresholdKappa_pos hκ δ hn (u 0)) (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)))
    (thresholdKappa_le_norm_truncatedCharFun hκ δ hn Y u)

private lemma continuous_logWeight (δ : ℝ) : Continuous (logWeight δ) := by
  rw [show logWeight δ = fun U ↦ (Real.log (Real.exp 1 + |U|)) ^ (-(1 / 2 : ℝ) - δ) from
    funext (logWeight_def δ)]
  exact ((continuous_const.add continuous_abs).log fun U ↦
    (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (abs_nonneg U)).ne').rpow_const fun U ↦
      Or.inl (log_exp_add_abs_pos U).ne'

private lemma continuous_diagVec : Continuous diagVec := by
  rw [show diagVec = fun U : ℝ ↦ WithLp.toLp 2 (![U, U] : Fin 2 → ℝ) from funext diagVec_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_id)

/-- Continuity of `u ↦ ‖truncatedCharFun κ δ Y u‖` on `ℝ²` when `0 < κ` and `2 ≤ n`. -/
theorem continuous_norm_truncatedCharFun_vec {κ : ℝ} (hκ : 0 < κ) (δ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖truncatedCharFun κ δ Y u‖ := by
  rw [show (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖truncatedCharFun κ δ Y u‖) =
      fun u ↦ max ‖empiricalCharFun2D Y u‖ (thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹) from
    funext (norm_truncatedCharFun_eq_max hκ δ hn Y)]
  have hemp : Continuous (empiricalCharFun2D Y) := by
    rw [show empiricalCharFun2D Y = fun u ↦
        (n : ℂ)⁻¹ * ∑ j : Fin n, Complex.exp ((⟪u, Y j⟫ : ℂ) * Complex.I) from
      funext (empiricalCharFun2D_def Y)]
    fun_prop
  have hthr : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦
      thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹ := by
    simp_rw [thresholdKappa_def]
    have hu0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    exact (continuous_const.mul
      (((continuous_logWeight δ).comp hu0).inv₀ fun u ↦ (logWeight_pos δ (u 0)).ne')).mul
      continuous_const
  exact hemp.norm.max hthr

/-- Continuity of `U ↦ ‖truncatedCharFun κ δ Y (diagVec U)‖` on `ℝ` (`0 < κ`, `2 ≤ n`). -/
theorem continuous_norm_truncatedCharFun {κ : ℝ} (hκ : 0 < κ) (δ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Continuous fun U : ℝ ↦ ‖truncatedCharFun κ δ Y (diagVec U)‖ :=
  (continuous_norm_truncatedCharFun_vec hκ δ hn Y).comp continuous_diagVec

/-- Counterexample disproving antitonicity in item 4 of Prop. `\label{as2}` (`L849`): for
`Y = ![0, (1, 0)]`, `n = 2`, `κ = 1/10`, `δ = 1`, standard Gaussian `τ`, and `U₁ = π < 2π = U₂`
(above `oracleStart` and `empOracleStart`), `‖φ̃_n(U₁, U₁)‖ < ‖φ̃_n(U₂, U₂)‖`. -/
theorem exists_truncatedCharFun_not_antitone :
    ∃ (κ δ : ℝ) (n : ℕ) (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (τ : LevyTriplet 2)
      (U₁ U₂ : ℝ),
      0 < κ ∧ 0 < δ ∧ 2 ≤ n ∧ 0 < U₁ ∧
      oracleStart (trueCharFun τ n) ≤ U₁ ∧ empOracleStart Y (1 / 2) ≤ U₁ ∧ U₁ < U₂ ∧
      ‖truncatedCharFun κ δ Y (diagVec U₁)‖ < ‖truncatedCharFun κ δ Y (diagVec U₂)‖ := by
  let Y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]]
  let τ : LevyTriplet 2 := LevyTriplet.gaussian 0 1 Matrix.PosSemidef.one
  have hy10 : Y 1 0 = 1 := rfl
  have hy11 : Y 1 1 = 0 := rfl
  have hemp1 : empiricalCharFun2D Y (diagVec Real.pi) = 0 := by
    rw [empiricalCharFun2D_def, Fin.sum_univ_two, show ⟪diagVec Real.pi, Y 0⟫ = 0 by simp [Y],
      show ⟪diagVec Real.pi, Y 1⟫ = Real.pi by rw [inner_diagVec, hy10, hy11]; ring]
    simp [Complex.exp_pi_mul_I]
  have hemp2 : empiricalCharFun2D Y (diagVec (2 * Real.pi)) = 1 := by
    rw [empiricalCharFun2D_def, Fin.sum_univ_two, show ⟪diagVec (2 * Real.pi), Y 0⟫ = 0 by simp [Y],
      show ⟪diagVec (2 * Real.pi), Y 1⟫ = 2 * Real.pi by rw [inner_diagVec, hy10, hy11]; ring]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]; norm_num
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have htrue_le : ‖trueCharFun τ 2 (diagVec Real.pi)‖ ≤ 1 / 2 := by
    simp only [trueCharFun_def, charFun_levyKhintchineSemigroup, τ,
      levyKhintchineExponent_gaussian, inner_zero_left, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [diagVec_quadForm_eq_covSum, covSum_def]
    have hnn : ((1 / (2 : ℝ)).toNNReal : ℝ) = 1 / 2 := Real.coe_toNNReal _ (by norm_num)
    have hexp_eq : (((1 / (2 : ℕ) : ℝ).toNNReal : ℝ) : ℂ) *
        -(((1 / 2 * ((1 + 0 + 0 + 1 : ℝ) * Real.pi ^ 2) : ℝ) : ℂ)) =
        ((-(Real.pi ^ 2 / 2) : ℝ) : ℂ) := by simp only [Nat.cast_ofNat]; push_cast [hnn]; ring
    rw [show ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 + (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1) =
        (1 + 0 + 0 + 1 : ℝ) by norm_num, hexp_eq, Complex.norm_exp_ofReal]
    have h1 := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three] : -(Real.pi ^ 2 / 2) ≤ -1)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) he2.le).trans_eq (by norm_num)
    exact h1.trans h2
  have horacle_le : oracleStart (trueCharFun τ 2) ≤ Real.pi := by
    rw [oracleStart_def]; exact csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ⟨Real.pi_pos, htrue_le⟩
  have hempOracle_le : empOracleStart Y (1 / 2) ≤ Real.pi := by
    rw [empOracleStart_def]
    exact csInf_le ⟨0, fun _ hx ↦ hx.1.le⟩ ⟨Real.pi_pos, by rw [hemp1, norm_zero]; norm_num⟩
  have hlt_one : ‖truncatedCharFun (1 / 10) 1 Y (diagVec Real.pi)‖ < 1 := by
    rw [norm_truncatedCharFun_eq_max (by norm_num) 1 (by decide : 2 ≤ 2), hemp1, norm_zero,
      max_eq_right (mul_nonneg (thresholdKappa_nonneg (by norm_num) 1 2 _) (by positivity)),
      diagVec_apply, thresholdKappa_def, logWeight_def]
    have hlog_pos := log_exp_add_abs_pos Real.pi
    have hinv_w : (Real.log (Real.exp 1 + |Real.pi|) ^ (-(1 / 2 : ℝ) - 1))⁻¹ =
        (Real.log (Real.exp 1 + |Real.pi|)) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_neg hlog_pos.le]; congr 1; norm_num
    have he_lt : Real.exp 1 + |Real.pi| < Real.exp 3 := by
      have hpow : (8 : ℝ) < (Real.exp 1) ^ 3 :=
        (pow_lt_pow_left₀ he2 (by norm_num) (by decide : 3 ≠ 0)).trans_eq' (by norm_num)
      have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by simp [← Real.exp_nat_mul]
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_four]
    have hlog_lt3 : Real.log (Real.exp 1 + |Real.pi|) < 3 := by
      simpa [Real.log_exp] using Real.log_lt_log (by positivity) he_lt
    have hpow_lt6 : (Real.log (Real.exp 1 + |Real.pi|)) ^ (3 / 2 : ℝ) < 6 := by
      have h1 := Real.rpow_le_rpow hlog_pos.le hlog_lt3.le (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hsq : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (6 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
      exact lt_of_le_of_lt h1 (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq)
    have hsqrt_log2 : Real.sqrt (Real.log (2 : ℕ)) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt
        (by simpa [Real.log_exp] using Real.log_lt_log (by norm_num) he2 : Real.log (2 : ℕ) < 1).le
    have hinv_sqrt2 : (Real.sqrt (2 : ℕ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
    rw [hinv_w]
    calc ((1 / 10 : ℝ) / 2) * Real.sqrt (Real.log (2 : ℕ)) *
          (Real.log (Real.exp 1 + |Real.pi|)) ^ (3 / 2 : ℝ) * (Real.sqrt (2 : ℕ))⁻¹
        ≤ (1 / 20) * (Real.log (Real.exp 1 + |Real.pi|)) ^ (3 / 2 : ℝ) * 1 := by
          gcongr; exact (mul_le_mul_of_nonneg_left hsqrt_log2 (by norm_num)).trans_eq (by norm_num)
      _ < (1 / 20) * 6 * 1 := by gcongr
      _ < 1 := by norm_num
  have hge_one : 1 ≤ ‖truncatedCharFun (1 / 10) 1 Y (diagVec (2 * Real.pi))‖ :=
    (by rw [hemp2, norm_one] : (1 : ℝ) ≤ ‖empiricalCharFun2D Y (diagVec (2 * Real.pi))‖).trans
      (norm_empiricalCharFun2D_le_norm_truncatedCharFun (by norm_num) 1 (by decide : 2 ≤ 2) Y _)
  exact ⟨1 / 10, 1, 2, Y, τ, Real.pi, 2 * Real.pi, by norm_num, one_pos, le_rfl, Real.pi_pos,
    horacle_le, hempOracle_le, by linarith [Real.pi_pos], hlt_one.trans_le hge_one⟩

/-- Nonnegativity of `detErrorEnvelope M r U` for `0 ≤ M` and `0 ≤ U`. -/
theorem detErrorEnvelope_nonneg {M r U : ℝ} (hM : 0 ≤ M) (hU : 0 ≤ U) :
    0 ≤ detErrorEnvelope M r U := by rw [detErrorEnvelope_def]; positivity

/-- Antitonicity of `detErrorEnvelope M r` on `(0, ∞)` when `0 ≤ M` and `r ≤ 2`. -/
theorem detErrorEnvelope_antitoneOn {M r : ℝ} (hM : 0 ≤ M) (hr : r ≤ 2) :
    AntitoneOn (detErrorEnvelope M r) (Set.Ioi 0) := by
  intro u hu v hv huv
  rw [detErrorEnvelope_def, detErrorEnvelope_def]
  exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hu _)
    (Real.rpow_le_rpow hu.le huv (sub_nonneg.mpr hr))

/-- Continuity of `detErrorEnvelope M r` on `(0, ∞)`. -/
theorem continuousOn_detErrorEnvelope (M r : ℝ) :
    ContinuousOn (detErrorEnvelope M r) (Set.Ioi 0) := by
  rw [show detErrorEnvelope M r = fun U ↦ M * (2 : ℝ) ^ (r / 2) / U ^ (2 - r) from
    funext (detErrorEnvelope_def M r)]
  exact ContinuousOn.div continuousOn_const
    (continuousOn_id.rpow_const fun U hU ↦ Or.inl hU.ne')
    (fun U hU ↦ (Real.rpow_pos_of_pos hU _).ne')

/-- Monotonicity of `monotoneStochasticBound s uStart` on `[uStart, ∞)` under compact
boundedness. -/
theorem monotoneStochasticBound_monotoneOn_of_bddAbove_Icc {s : ℝ → ℝ} {uStart : ℝ}
    (hBdd : ∀ u ∈ Set.Ici uStart, BddAbove (s '' Set.Icc uStart u)) :
    MonotoneOn (monotoneStochasticBound s uStart) (Set.Ici uStart) := by
  intro u hu v hv huv
  rw [monotoneStochasticBound_def, monotoneStochasticBound_def]
  exact csSup_le_csSup (hBdd v hv) ⟨s uStart, uStart, ⟨le_rfl, hu⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_right huv))

/-- Monotonicity of `monotoneStochasticBound s uStart` on `[uStart, ∞)` when bounded above. -/
theorem monotoneStochasticBound_monotoneOn {s : ℝ → ℝ} {uStart : ℝ}
    (hBdd : BddAbove (s '' Set.Ici uStart)) :
    MonotoneOn (monotoneStochasticBound s uStart) (Set.Ici uStart) :=
  monotoneStochasticBound_monotoneOn_of_bddAbove_Icc fun _ _ ↦
    hBdd.mono (Set.image_mono Set.Icc_subset_Ici_self)

/-- Monotonicity of `monotoneStochasticBound s uStart` on `[uStart, uEnd]` when bounded above. -/
theorem monotoneStochasticBound_monotoneOn_Icc {s : ℝ → ℝ} {uStart uEnd : ℝ}
    (hBdd : BddAbove (s '' Set.Icc uStart uEnd)) :
    MonotoneOn (monotoneStochasticBound s uStart) (Set.Icc uStart uEnd) := by
  intro u hu v hv huv
  rw [monotoneStochasticBound_def, monotoneStochasticBound_def]
  exact csSup_le_csSup (hBdd.mono (Set.image_mono (Set.Icc_subset_Icc_right hv.2)))
    ⟨s uStart, uStart, ⟨le_rfl, hu.1⟩, rfl⟩ (Set.image_mono (Set.Icc_subset_Icc_right huv))

/-- Dominance `s u ≤ monotoneStochasticBound s uStart u` for `uStart ≤ u`. -/
theorem le_monotoneStochasticBound {s : ℝ → ℝ} {uStart u : ℝ} (hu : uStart ≤ u)
    (hBdd : BddAbove (s '' Set.Icc uStart u)) :
    s u ≤ monotoneStochasticBound s uStart u := by
  rw [monotoneStochasticBound_def]; exact le_csSup hBdd ⟨u, ⟨hu, le_rfl⟩, rfl⟩

/-- Nonnegativity of `stochasticBoundEmp C κ δ Y U` when `0 ≤ C`. -/
theorem stochasticBoundEmp_nonneg {C : ℝ} (hC : 0 ≤ C) (κ δ : ℝ) {n : ℕ}
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (U : ℝ) :
    0 ≤ stochasticBoundEmp C κ δ Y U := by
  rw [stochasticBoundEmp_def]
  have h1 := zpow_neg_two_nonneg U; have h2 := (logWeight_pos δ U).le; positivity

/-- Upper bound `stochasticBoundEmp C κ δ Y U ≤ (4 * C * n) / (κ * U ^ 2)` for `U ≠ 0`. -/
theorem stochasticBoundEmp_le_threshold_envelope {C κ δ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) {n : ℕ}
    (hn : 2 ≤ n) (Y : Fin n → EuclideanSpace ℝ (Fin 2)) {U : ℝ} (hU : U ≠ 0) :
    stochasticBoundEmp C κ δ Y U ≤ (4 * C * (n : ℝ)) / (κ * U ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hw_pos := logWeight_pos δ U
  have hsn := Real.sqrt_pos.mpr hn_pos
  have hsl := (Real.sqrt_pos.mpr (Real.log_pos hn1)).ne'
  have hthr_pos : 0 < thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ :=
    mul_pos (thresholdKappa_pos hκ δ hn U) (inv_pos.mpr hsn)
  have hnorm_ge : thresholdKappa κ δ n U * (Real.sqrt n)⁻¹ ≤
      ‖truncatedCharFun κ δ Y (diagVec U)‖ := by
    simpa [diagVec_apply] using thresholdKappa_le_norm_truncatedCharFun hκ δ hn Y (diagVec U)
  rw [stochasticBoundEmp_def]
  have h1 := zpow_neg_two_nonneg U
  have hpref : 0 ≤ 2 * C * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) *
      (logWeight δ U)⁻¹ := by positivity
  calc _ ≤ 2 * C * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
          (thresholdKappa κ δ n U * (Real.sqrt n)⁻¹)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hthr_pos hnorm_ge) hpref
    _ = (4 * C * (n : ℝ)) / (κ * U ^ 2) := by
        rw [thresholdKappa_def, Real.sqrt_mul hn_pos.le, zpow_neg]
        field_simp [hκ.ne', hU, hw_pos.ne', hsn.ne', hsl]; rw [Real.sq_sqrt hn_pos.le]; ring

/-- Global boundedness of `stochasticBoundEmp C κ δ Y` on `[uStart, ∞)` when `0 < uStart`. -/
theorem bddAbove_stochasticBoundEmp {C κ δ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) {n : ℕ} (hn : 2 ≤ n)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) {uStart : ℝ} (huStart : 0 < uStart) :
    BddAbove (stochasticBoundEmp C κ δ Y '' Set.Ici uStart) := by
  refine ⟨(4 * C * (n : ℝ)) / (κ * uStart ^ 2), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  refine (stochasticBoundEmp_le_threshold_envelope hC hκ hn Y
    (lt_of_lt_of_le huStart hv).ne').trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [Set.mem_Ici.mp hv]) hv) hκ.le)

/-- Unconditional monotonicity of `monotoneStochasticBound (stochasticBoundEmp C κ δ Y) uStart`
on `[uStart, ∞)` when `0 < uStart`, `0 ≤ C`, `0 < κ`, and `2 ≤ n`. -/
theorem monotoneStochasticBound_stochasticBoundEmp_monotoneOn {C κ δ : ℝ} (hC : 0 ≤ C)
    (hκ : 0 < κ) {n : ℕ} (hn : 2 ≤ n) (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    {uStart : ℝ} (huStart : 0 < uStart) :
    MonotoneOn (monotoneStochasticBound (stochasticBoundEmp C κ δ Y) uStart) (Set.Ici uStart) :=
  monotoneStochasticBound_monotoneOn (bddAbove_stochasticBoundEmp hC hκ hn Y huStart)

/-! ### 3. Balancing Oracle Bound and Rate Equivalence (`\ref{stochange}`, `\ref{stobalance}`) -/

/-- Generalized balancing oracle bound: when `d uBal ≤ s uBal ≤ c * d uBal` (`1 ≤ c`),
`s uBal ≤ c * (s u + d u)` and `s uBal + d uBal ≤ (c + 1) * (s u + d u)` on `[uStart, uEnd]`. -/
theorem balancing_oracle_min_bound_of_ratio {s d : ℝ → ℝ} {uStart uBal uEnd c : ℝ}
    (hu1 : uStart ≤ uBal) (hu2 : uBal ≤ uEnd)
    (hs_mono : MonotoneOn s (Set.Icc uStart uEnd))
    (hd_anti : AntitoneOn d (Set.Icc uStart uEnd))
    (hs0 : 0 ≤ s uStart) (hd0 : 0 ≤ d uEnd) (hc : 1 ≤ c)
    (hd_le : d uBal ≤ s uBal) (hs_le : s uBal ≤ c * d uBal)
    {u : ℝ} (hu : u ∈ Set.Icc uStart uEnd) :
    s uBal ≤ c * (s u + d u) ∧ s uBal + d uBal ≤ (c + 1) * (s u + d u) := by
  have hsu : 0 ≤ s u := hs0.trans (hs_mono ⟨le_rfl, hu1.trans hu2⟩ hu hu.1)
  have hdu : 0 ≤ d u := hd0.trans (hd_anti hu ⟨hu1.trans hu2, le_rfl⟩ hu.2)
  rcases le_total u uBal with hle | hge
  · have hdu_ge := hd_anti hu ⟨hu1, hu2⟩ hle; exact ⟨by nlinarith, by nlinarith⟩
  · have hsu_ge := hs_mono ⟨hu1, hu2⟩ hu hge; exact ⟨by nlinarith, by nlinarith⟩

/-- Balancing oracle inequality (`L796-806`): when `s uBal = d uBal`, for every
`u ∈ [uStart, uEnd]`, `s uBal ≤ s u + d u` and `s uBal + d uBal ≤ 2 * (s u + d u)`. -/
theorem balancing_oracle_min_bound {s d : ℝ → ℝ} {uStart uBal uEnd : ℝ}
    (hu1 : uStart ≤ uBal) (hu2 : uBal ≤ uEnd)
    (hs_mono : MonotoneOn s (Set.Icc uStart uEnd))
    (hd_anti : AntitoneOn d (Set.Icc uStart uEnd))
    (hs0 : 0 ≤ s uStart) (hd0 : 0 ≤ d uEnd) (hbal : s uBal = d uBal)
    {u : ℝ} (hu : u ∈ Set.Icc uStart uEnd) :
    s uBal ≤ s u + d u ∧ s uBal + d uBal ≤ 2 * (s u + d u) := by
  simpa [one_add_one_eq_two] using balancing_oracle_min_bound_of_ratio hu1 hu2 hs_mono hd_anti
    hs0 hd0 le_rfl hbal.symm.le (by linarith) hu

/-- Reciprocal modulus comparison `\label{inequality}` (`L377`) from complex approximation. -/
theorem norm_inv_truncatedCharFun_between_of_dist_le (κ δ : ℝ) {n : ℕ}
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (u : EuclideanSpace ℝ (Fin 2))
    (hdist : ‖truncatedInvCharFun κ δ Y u - (φ u)⁻¹‖ ≤ (1 / 2) * ‖(φ u)⁻¹‖) :
    (1 / 2) * ‖φ u‖⁻¹ ≤ ‖truncatedCharFun κ δ Y u‖⁻¹ ∧
      ‖truncatedCharFun κ δ Y u‖⁻¹ ≤ (3 / 2) * ‖φ u‖⁻¹ := by
  rw [← inv_truncatedCharFun κ δ Y u] at hdist
  have h1 : ‖(φ u)⁻¹‖ - ‖(truncatedCharFun κ δ Y u)⁻¹‖ ≤
      ‖(truncatedCharFun κ δ Y u)⁻¹ - (φ u)⁻¹‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le (φ u)⁻¹ (truncatedCharFun κ δ Y u)⁻¹
  have h2 := norm_sub_norm_le (truncatedCharFun κ δ Y u)⁻¹ (φ u)⁻¹
  simp only [norm_inv] at h1 h2 hdist; exact ⟨by linarith, by linarith⟩

/-- Nonnegativity of `stochasticBoundTrue C δ n φ U` when `0 ≤ C`. -/
theorem stochasticBoundTrue_nonneg {C : ℝ} (hC : 0 ≤ C) (δ : ℝ) (n : ℕ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (U : ℝ) :
    0 ≤ stochasticBoundTrue C δ n φ U := by
  rw [stochasticBoundTrue_def]
  have h1 := zpow_neg_two_nonneg U; have h2 := (logWeight_pos δ U).le; positivity

private lemma stochasticBoundTrue_le_emp {C κ δ : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {U : ℝ}
    (h_lo : (1 / 2) * ‖φ (diagVec U)‖⁻¹ ≤ ‖truncatedCharFun κ δ Y (diagVec U)‖⁻¹) :
    stochasticBoundTrue C δ n φ U ≤ stochasticBoundEmp C κ δ Y U := by
  have h1 := zpow_neg_two_nonneg U; have h2 := (logWeight_pos δ U).le
  rw [stochasticBoundTrue_def, stochasticBoundEmp_def]
  nlinarith [mul_le_mul_of_nonneg_left h_lo (by positivity :
    0 ≤ 2 * C * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹)]

private lemma stochasticBoundEmp_le_three_true {C κ δ : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {U : ℝ}
    (h_hi : ‖truncatedCharFun κ δ Y (diagVec U)‖⁻¹ ≤ (3 / 2) * ‖φ (diagVec U)‖⁻¹) :
    stochasticBoundEmp C κ δ Y U ≤ 3 * stochasticBoundTrue C δ n φ U := by
  have h1 := zpow_neg_two_nonneg U; have h2 := (logWeight_pos δ U).le
  rw [stochasticBoundEmp_def, stochasticBoundTrue_def]
  nlinarith [mul_le_mul_of_nonneg_left h_hi (by positivity :
    0 ≤ 2 * C * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹)]

/-- Rate equivalence `\ref{stochange}` (`L859`): from `(1/2) * ‖φ‖⁻¹ ≤ ‖φ̃_n‖⁻¹ ≤ (3/2) * ‖φ‖⁻¹`,
`s_n U ≤ s̃_n U` (hence `(1/2) s_n U ≤ s̃_n U`) and `s̃_n U ≤ 3 * s_n U`. -/
theorem stochasticBoundEmp_between_stochasticBoundTrue {C κ δ : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {U : ℝ}
    (h_lo : (1 / 2) * ‖φ (diagVec U)‖⁻¹ ≤ ‖truncatedCharFun κ δ Y (diagVec U)‖⁻¹)
    (h_hi : ‖truncatedCharFun κ δ Y (diagVec U)‖⁻¹ ≤ (3 / 2) * ‖φ (diagVec U)‖⁻¹) :
    stochasticBoundTrue C δ n φ U ≤ stochasticBoundEmp C κ δ Y U ∧
      (1 / 2) * stochasticBoundTrue C δ n φ U ≤ stochasticBoundEmp C κ δ Y U ∧
      stochasticBoundEmp C κ δ Y U ≤ 3 * stochasticBoundTrue C δ n φ U := by
  have hle := stochasticBoundTrue_le_emp hC Y h_lo
  have htrue_nonneg := stochasticBoundTrue_nonneg hC δ n φ U
  exact ⟨hle, by linarith, stochasticBoundEmp_le_three_true hC Y h_hi⟩

/-- Repaired Prop. `\label{as2}` (`L838`, `L855-861`): derives `|ChatU - C12| ≤ s̃_n U + dU`
and the factored `2 C (...)` bound `(\ref{bound})` when `1/2 ≤ C` and `0 ≤ dU`. -/
theorem prop_as2_repaired {C κ δ : ℝ} (hC : 0 ≤ C) {n : ℕ}
    {Y : Fin n → EuclideanSpace ℝ (Fin 2)} {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {U : ℝ}
    {ChatU C12 dU : ℝ}
    (hbound : |ChatU - C12| ≤ stochasticBoundTrue C δ n φ U + dU)
    (h_lo : (1 / 2) * ‖φ (diagVec U)‖⁻¹ ≤ ‖truncatedCharFun κ δ Y (diagVec U)‖⁻¹) :
    |ChatU - C12| ≤ stochasticBoundEmp C κ δ Y U + dU ∧
      (1 / 2 ≤ C → 0 ≤ dU →
        |ChatU - C12| ≤
          2 * C * (U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
            (‖truncatedCharFun κ δ Y (diagVec U)‖)⁻¹ + dU)) := by
  have hmain : |ChatU - C12| ≤ stochasticBoundEmp C κ δ Y U + dU :=
    hbound.trans (add_le_add (stochasticBoundTrue_le_emp hC Y h_lo) le_rfl)
  refine ⟨hmain, fun hC_half hdU ↦ ?_⟩
  rw [stochasticBoundEmp_def] at hmain
  have hd_le : dU ≤ 2 * C * dU := by nlinarith
  linarith

/-- Counterexample showing the factored inequality `(\ref{bound})` (`L809`, `L838`) fails when
`0 < C < 1 / 2`: `|ChatU - C12| ≤ stochasticBoundEmp C κ δ Y U + dU` holds, yet the factored RHS
`2 * C * (... + dU)` is strictly smaller than `|ChatU - C12|`. -/
theorem bound_factor_counterexample :
    ∃ (C κ δ : ℝ) (n : ℕ) (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (U ChatU C12 dU : ℝ),
      0 < C ∧ C < 1 / 2 ∧ 0 < κ ∧ 0 < δ ∧ 2 ≤ n ∧ U ≠ 0 ∧ 0 ≤ dU ∧
      |ChatU - C12| ≤ stochasticBoundEmp C κ δ Y U + dU ∧
      2 * C * (U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
        (‖truncatedCharFun κ δ Y (diagVec U)‖)⁻¹ + dU) < |ChatU - C12| := by
  let Y : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hsto_nn : 0 ≤ stochasticBoundEmp (1 / 4) 1 1 Y 1 :=
    stochasticBoundEmp_nonneg (by norm_num) 1 1 Y 1
  have hsto_le : stochasticBoundEmp (1 / 4) 1 1 Y 1 ≤ 2 :=
    (stochasticBoundEmp_le_threshold_envelope (by norm_num : (0 : ℝ) ≤ 1 / 4) one_pos
      (by decide : 2 ≤ 2) Y one_ne_zero).trans_eq (by norm_num)
  refine ⟨1 / 4, 1, 1, 2, Y, 1, 100, 0, 100, by norm_num, by norm_num, one_pos, one_pos, le_rfl,
    one_ne_zero, by norm_num, by rw [sub_zero, abs_of_pos (by norm_num)]; linarith, ?_⟩
  have hfac : 2 * (1 / 4 : ℝ) * ((1 : ℝ) ^ (-2 : ℤ) *
      Real.sqrt (((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ)) *
      (logWeight 1 1)⁻¹ * (‖truncatedCharFun 1 1 Y (diagVec 1)‖)⁻¹ + 100) =
      stochasticBoundEmp (1 / 4) 1 1 Y 1 + 50 := by
    rw [stochasticBoundEmp_def]; ring
  rw [hfac, sub_zero, abs_of_pos (by norm_num)]; linarith

/-- Counterexample disproving literal `L870` of `(\ref{stobalance})`, which claims
`6 * inf_U (s_n U + d U) ≤ 6 * s_n U_bal` despite omitting `+ d U_bal`. -/
theorem stobalance_literal_counterexample :
    ∃ (s_n sTilde d : ℝ → ℝ) (uStart uBal uEnd : ℝ),
      uStart ≤ uBal ∧ uBal ≤ uEnd ∧
      MonotoneOn s_n (Set.Icc uStart uEnd) ∧ MonotoneOn sTilde (Set.Icc uStart uEnd) ∧
      AntitoneOn d (Set.Icc uStart uEnd) ∧ 0 ≤ s_n uStart ∧ 0 ≤ d uEnd ∧ 0 < d uBal ∧
      sTilde uBal = d uBal ∧
      (∀ u ∈ Set.Icc uStart uEnd, (1 / 2) * s_n u ≤ sTilde u ∧ sTilde u ≤ 3 * s_n u) ∧
      6 * s_n uBal < 6 * sInf ((fun u ↦ s_n u + d u) '' Set.Icc uStart uEnd) := by
  let s_n : ℝ → ℝ := fun u ↦ u
  let d : ℝ → ℝ := fun u ↦ 4 / u
  have hinf : 4 ≤ sInf ((fun u ↦ s_n u + d u) '' Set.Icc 1 3) := by
    refine le_csInf ⟨s_n 2 + d 2, 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩; have hu_pos : 0 < u := by linarith [hu.1]
    change 4 ≤ u + 4 / u
    rw [← sub_nonneg, show u + 4 / u - 4 = (u - 2) ^ 2 / u by field_simp [hu_pos.ne']; ring]
    positivity
  refine ⟨s_n, s_n, d, 1, 2, 3, by norm_num, by norm_num, (fun _ _ _ _ huv ↦ huv),
    (fun _ _ _ _ huv ↦ huv), (fun u hu _ _ huv ↦ div_le_div_of_nonneg_left (by norm_num)
      (by linarith [hu.1]) huv), by norm_num [s_n], by norm_num [d], by norm_num [d],
    by norm_num [s_n, d], fun u hu ↦ ⟨by dsimp only [s_n]; linarith [hu.1],
      by dsimp only [s_n]; linarith [hu.1]⟩, by linarith [show s_n 2 = 2 by rfl]⟩

/-- Repaired balancing equivalence (`\ref{stobalance}`, `L865-872`): when `s̃_n uBal = d uBal`
and `(1/2) * s_n ≤ s̃_n ≤ 3 * s_n` on `[uStart, uEnd]`,
`s̃_n uBal ≤ 6 * inf (s_n + d) ≤ 6 * (s_n uBal + d uBal) ≤ 24 * s_n uBal`. -/
theorem stobalance_repaired {s_n sTilde d : ℝ → ℝ} {uStart uBal uEnd : ℝ}
    (hu1 : uStart ≤ uBal) (hu2 : uBal ≤ uEnd)
    (hsTilde_mono : MonotoneOn sTilde (Set.Icc uStart uEnd))
    (hd_anti : AntitoneOn d (Set.Icc uStart uEnd))
    (hsTilde0 : 0 ≤ sTilde uStart) (hd0 : 0 ≤ d uEnd) (hbal : sTilde uBal = d uBal)
    (hcomp : ∀ u ∈ Set.Icc uStart uEnd, (1 / 2) * s_n u ≤ sTilde u ∧ sTilde u ≤ 3 * s_n u) :
    (∀ u ∈ Set.Icc uStart uEnd, sTilde uBal ≤ 6 * (s_n u + d u)) ∧
      sTilde uBal ≤ 6 * sInf ((fun u ↦ s_n u + d u) '' Set.Icc uStart uEnd) ∧
      6 * sInf ((fun u ↦ s_n u + d u) '' Set.Icc uStart uEnd) ≤ 6 * (s_n uBal + d uBal) ∧
      6 * (s_n uBal + d uBal) ≤ 24 * s_n uBal := by
  have huS : uStart ∈ Set.Icc uStart uEnd := ⟨le_rfl, hu1.trans hu2⟩
  have huB : uBal ∈ Set.Icc uStart uEnd := ⟨hu1, hu2⟩
  have huE : uEnd ∈ Set.Icc uStart uEnd := ⟨hu1.trans hu2, le_rfl⟩
  have hpt : ∀ u ∈ Set.Icc uStart uEnd, sTilde uBal ≤ 6 * (s_n u + d u) := fun u hu ↦ by
    have h1 := (balancing_oracle_min_bound hu1 hu2 hsTilde_mono hd_anti hsTilde0 hd0 hbal hu).1
    have hdu := hd0.trans (hd_anti hu huE hu.2)
    have hsu := hsTilde0.trans (hsTilde_mono huS huB hu1); linarith [(hcomp u hu).2]
  have hbdd : BddBelow ((fun u ↦ s_n u + d u) '' Set.Icc uStart uEnd) := ⟨0, by
    rintro _ ⟨u, hu, rfl⟩
    have hst := hsTilde0.trans (hsTilde_mono huS hu hu.1)
    have hdu := hd0.trans (hd_anti hu huE hu.2); linarith [(hcomp u hu).2]⟩
  have hdiv : sTilde uBal / 6 ≤ sInf ((fun u ↦ s_n u + d u) '' Set.Icc uStart uEnd) :=
    le_csInf ⟨s_n uBal + d uBal, uBal, huB, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; linarith [hpt u hu])
  exact ⟨hpt, by linarith, by linarith [csInf_le hbdd ⟨uBal, huB, rfl⟩],
    by linarith [(hcomp uBal huB).2, hbal]⟩

/-! ### 4. Balancing Principle Index (`\ref{uhat}`) and Theorem `\label{result1}` -/

/-- `repairedBalancingIndex` never exceeds `K`. -/
theorem repairedBalancingIndex_le (K : ℕ) (Chat sTilde : ℕ → ℝ) :
    repairedBalancingIndex K Chat sTilde ≤ K := by
  rw [repairedBalancingIndex_def]; dsimp only
  split_ifs with hne
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (mem_filter_iff_bp.mp (Finset.min'_mem _ hne)).1)
  · exact le_rfl

/-- Any `j ≤ K` passing `∀ m ∈ Icc j K, |Chat m - Chat j| ≤ 4 * sTilde m` bounds `jHat`. -/
theorem repairedBalancingIndex_le_of_forall {K : ℕ} {Chat sTilde : ℕ → ℝ} {j : ℕ} (hj : j ≤ K)
    (hfor : ∀ m ∈ Finset.Icc j K, |Chat m - Chat j| ≤ 4 * sTilde m) :
    repairedBalancingIndex K Chat sTilde ≤ j := by
  rw [repairedBalancingIndex_def]; dsimp only
  split_ifs with hne
  · exact Finset.min'_le _ j
      (mem_filter_iff_bp.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hfor⟩)
  · exact (hne ⟨j,
      mem_filter_iff_bp.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hfor⟩⟩).elim

/-- Every `m ∈ [jHat, K]` satisfies `|Chat m - Chat jHat| ≤ 4 * sTilde m` when `0 ≤ sTilde K`. -/
theorem repairedBalancingIndex_spec {K : ℕ} {Chat sTilde : ℕ → ℝ} (hK : 0 ≤ sTilde K) :
    ∀ m ∈ Finset.Icc (repairedBalancingIndex K Chat sTilde) K,
      |Chat m - Chat (repairedBalancingIndex K Chat sTilde)| ≤ 4 * sTilde m := by
  rw [repairedBalancingIndex_def]; dsimp only
  split_ifs with hne
  · exact (mem_filter_iff_bp.mp (Finset.min'_mem _ hne)).2
  · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨hKm, hmK⟩
    rw [le_antisymm hmK hKm, sub_self, abs_zero]; linarith

/-- Counterexample disproving literal `\label{uhat}` (`literalBalancingIndex`) and Theorem
`\label{result1}` (`L878`): all Prop. `\label{as2}` and balancing assumptions hold, yet the
literal index equals `0` and incurs error strictly larger than `6 * s̃_n(bal)`. -/
theorem literalBalancingIndex_counterexample :
    ∃ (K n : ℕ) (C δ M r C12 : ℝ) (U Chat phiTilde : ℕ → ℝ) (bal : ℕ),
      K = 1 ∧ 2 ≤ n ∧ 0 < C ∧ 0 < δ ∧ 0 < M ∧ 0 < r ∧ r < 2 ∧ bal ≤ K ∧
      StrictMonoOn U (Set.Iic K) ∧ (∀ i ≤ K, 0 < U i) ∧
      (∀ i ≤ K, 0 < phiTilde i ∧ phiTilde i ≤ 1) ∧
      (∀ {i j}, i ≤ j → j ≤ K → phiTilde j ≤ phiTilde i) ∧
      let sTilde := fun i ↦ 2 * C * (U i) ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) *
        (logWeight δ (U i))⁻¹ * (phiTilde i)⁻¹
      let d := detErrorEnvelope M r
      (∀ {i j}, i ≤ j → j ≤ K → sTilde i ≤ sTilde j) ∧
      (∀ {i j}, i ≤ j → j ≤ K → d (U j) ≤ d (U i)) ∧ sTilde bal = d (U bal) ∧
      (∀ i ≤ K, |Chat i - C12| ≤ sTilde i + d (U i)) ∧
      literalBalancingIndex K C δ n U Chat phiTilde = 0 ∧
      6 * sTilde bal < |Chat (literalBalancingIndex K C δ n U Chat phiTilde) - C12| := by
  let U : ℕ → ℝ := fun i ↦ if i = 0 then 10 else 1000
  let phiTilde : ℕ → ℝ := fun i ↦ if i = 0 then 1 else (1 : ℝ) / 10 ^ 7
  let γ : ℝ := Real.sqrt (((2 : ℕ) : ℝ) * Real.log (2 : ℕ))
  let sTilde : ℕ → ℝ := fun i ↦
    2 * 1 * (U i) ^ (-2 : ℤ) * γ * (logWeight 1 (U i))⁻¹ * (phiTilde i)⁻¹
  let M : ℝ := sTilde 1 * (1000 : ℝ) ^ (3 / 2 : ℝ) / (2 : ℝ) ^ ((1 / 2 : ℝ) / 2)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hsTilde1_ge : 20 * γ ≤ sTilde 1 := by
    have hinv_ge : 1 ≤ (logWeight 1 (U 1))⁻¹ :=
      one_le_inv₀ (logWeight_pos _ _) |>.mpr (logWeight_le_one zero_le_one _)
    have hs1_eq : sTilde 1 = 20 * γ * (logWeight 1 (U 1))⁻¹ := by
      dsimp only [sTilde]; rw [show U 1 = 1000 from rfl, show phiTilde 1 = (1 : ℝ) / 10 ^ 7 from
        rfl, show (1000 : ℝ) ^ (-2 : ℤ) = 1 / 1000000 by norm_num]; ring
    rw [hs1_eq]; nlinarith
  have hsTilde0_lt : sTilde 0 < γ := by
    have hlog_pos : 0 < Real.log (Real.exp 1 + 10) := by simpa using log_exp_add_abs_pos (10 : ℝ)
    have hinv_w0 : (logWeight 1 10)⁻¹ = (Real.log (Real.exp 1 + 10)) ^ (3 / 2 : ℝ) := by
      rw [logWeight_def, abs_of_nonneg (by norm_num), ← Real.rpow_neg hlog_pos.le,
        show -(-(1 / 2 : ℝ) - 1) = (3 / 2 : ℝ) by norm_num]
    have hs0_eq : sTilde 0 = (γ / 50) * (Real.log (Real.exp 1 + 10)) ^ (3 / 2 : ℝ) := by
      dsimp only [sTilde]; rw [show U 0 = 10 from rfl, show phiTilde 0 = 1 from rfl, hinv_w0,
        show (10 : ℝ) ^ (-2 : ℤ) = 1 / 100 by norm_num, inv_one, mul_one]; ring
    have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : (16 : ℝ) < (Real.exp 1) ^ 4 :=
      (pow_lt_pow_left₀ he2 (by norm_num) (by decide : 4 ≠ 0)).trans_eq' (by norm_num)
    have hexp4 : Real.exp 4 = (Real.exp 1) ^ 4 := by simp [← Real.exp_nat_mul]
    have hlog_lt4 : Real.log (Real.exp 1 + 10) < 4 := by
      simpa [Real.log_exp] using
        Real.log_lt_log (by positivity) (by linarith : Real.exp 1 + 10 < Real.exp 4)
    have hpow_le8 : (Real.log (Real.exp 1 + 10)) ^ (3 / 2 : ℝ) ≤ 8 :=
      (Real.rpow_le_rpow hlog_pos.le hlog_lt4.le (by norm_num)).trans_eq (by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num)
    rw [hs0_eq]; nlinarith
  have hsTilde0_nonneg : 0 ≤ sTilde 0 := by
    dsimp only [sTilde]
    have := zpow_neg_two_nonneg (U 0); have := (logWeight_pos 1 (U 0)).le; positivity
  have hsTilde1_pos : 0 < sTilde 1 := lt_of_lt_of_le (by positivity) hsTilde1_ge
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let d : ℝ → ℝ := detErrorEnvelope M (1 / 2)
  have hd_bal : sTilde 1 = d (U 1) := by
    dsimp only [d, M]; rw [detErrorEnvelope_def, show U 1 = 1000 from rfl,
      show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num]
    field_simp [(Real.rpow_pos_of_pos two_pos _).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1000) _).ne']
  have hd_zero : d (U 0) = 1000 * sTilde 1 := by
    dsimp only [d, M]; rw [detErrorEnvelope_def, show U 0 = 10 from rfl,
      show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num]
    have h10 : (10 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hdiv : (1000 : ℝ) ^ (3 / 2 : ℝ) / (10 : ℝ) ^ (3 / 2 : ℝ) = 1000 := by
      rw [← Real.div_rpow (by norm_num) (by norm_num),
        show (1000 : ℝ) / 10 = (10 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc _ = sTilde 1 * ((1000 : ℝ) ^ (3 / 2 : ℝ) / (10 : ℝ) ^ (3 / 2 : ℝ)) := by
          field_simp [(Real.rpow_pos_of_pos two_pos _).ne', h10]
      _ = 1000 * sTilde 1 := by rw [hdiv]; ring
  let Chat : ℕ → ℝ := fun i ↦ if i = 0 then d (U 0) else 0
  have hlit_eq : literalBalancingIndex 1 1 1 2 U Chat phiTilde = 0 := by
    rw [literalBalancingIndex_def]; dsimp only
    split_ifs with hne
    · refine Nat.eq_zero_of_le_zero ?_
      have hm_mem := mem_filter_iff_bp.mp (Finset.max'_mem _ hne)
      have hm_lt : Finset.max' _ hne < 2 := Finset.mem_range.mp hm_mem.1
      have hm_ne1 : Finset.max' _ hne ≠ 1 := fun heq ↦ by
        have h01 := hm_mem.2 0 (by rw [heq]; decide); rw [heq] at h01
        have hChat01 : |Chat 0 - Chat 1| = 1000 * sTilde 1 := by
          simp only [Chat, ite_true, one_ne_zero, ite_false, sub_zero, hd_zero]
          exact abs_of_pos (by positivity)
        have hrhs : (8 * 1 * γ / (U 0) ^ 2) * (logWeight 1 (U 0) / phiTilde 0) ≤ 8 * γ / 100 := by
          rw [show U 0 = 10 from rfl, show phiTilde 0 = 1 from rfl, div_one]
          nlinarith [logWeight_le_one zero_le_one (10 : ℝ)]
        have h_bad : 1000 * sTilde 1 ≤ 8 * γ / 100 := by rw [← hChat01]; exact h01.trans hrhs
        linarith [h_bad, hsTilde1_ge, hγ_pos]
      omega
    · rfl
  have hU_pos : ∀ i ≤ 1, 0 < U i := fun i hi ↦ by interval_cases i <;> norm_num [U]
  refine ⟨1, 2, 1, 1, M, 1 / 2, 0, U, Chat, phiTilde, 1, rfl, le_rfl, one_pos, one_pos, hM_pos,
    by norm_num, by norm_num, le_rfl, ?_, hU_pos, ?_, ?_, ?_, ?_, hd_bal, ?_, hlit_eq, ?_⟩
  · intro i hi j hj hij
    have hj1 : j ≤ 1 := Set.mem_Iic.mp hj; have hi1 : i ≤ 1 := Set.mem_Iic.mp hi
    (interval_cases i <;> interval_cases j); norm_num [U]
  · intro i hi; interval_cases i <;> norm_num [phiTilde]
  · intro i j hij hj; interval_cases j <;> have hi1 : i ≤ 1 := hij.trans (by assumption) <;>
      interval_cases i <;> norm_num [phiTilde]
  · intro i j hij hj; change sTilde i ≤ sTilde j; interval_cases j
    · rw [Nat.le_zero.mp hij]
    · interval_cases i <;> linarith [hsTilde0_lt, hsTilde1_ge, hγ_pos]
  · intro i j hij hj
    refine detErrorEnvelope_antitoneOn hM_pos.le (by norm_num : (1 / 2 : ℝ) ≤ 2)
      (hU_pos i (hij.trans hj)) (hU_pos j hj) ?_
    interval_cases j <;> have hi1 : i ≤ 1 := hij.trans (by assumption) <;>
      interval_cases i <;> norm_num [U]
  · intro i hi; change |Chat i - 0| ≤ sTilde i + d (U i); interval_cases i
    · simp only [Chat, ite_true, sub_zero, hd_zero]; rw [abs_of_pos (by positivity)]
      linarith [hsTilde0_nonneg]
    · simp only [Chat, one_ne_zero, ite_false, sub_zero, abs_zero]; linarith [hd_bal, hsTilde1_pos]
  · rw [hlit_eq]; change 6 * sTilde 1 < |Chat 0 - 0|
    simp only [Chat, ite_true, sub_zero, hd_zero]; rw [abs_of_pos (by positivity)]; linarith

/-- Counterexample disproving the constant `5` in Theorem `\label{result1}` (`L878`, `L891`),
giving `|Chat jHat - C12| = 6 * s̃_n (U bal) > 5 * s̃_n (U bal)`. -/
theorem result1_const_five_counterexample :
    ∃ (K : ℕ) (C12 : ℝ) (U Chat : ℕ → ℝ) (sTilde d : ℝ → ℝ) (bal : ℕ),
      K = 1 ∧ bal = 1 ∧ bal ≤ K ∧ U 0 < U 1 ∧
      MonotoneOn sTilde (Set.Ici 0) ∧ AntitoneOn d (Set.Ioi 0) ∧
      (∀ i ≤ K, 0 ≤ sTilde (U i) ∧ 0 ≤ d (U i)) ∧ sTilde (U bal) = d (U bal) ∧
      (∀ i ≤ K, |Chat i - C12| ≤ sTilde (U i) + d (U i)) ∧
      repairedBalancingIndex K Chat (fun i ↦ sTilde (U i)) = 0 ∧
      |Chat (repairedBalancingIndex K Chat (fun i ↦ sTilde (U i))) - C12| = 6 * sTilde (U bal) ∧
      5 * sTilde (U bal) < |Chat (repairedBalancingIndex K Chat (fun i ↦ sTilde (U i))) - C12| := by
  let U : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 6
  let sTilde : ℝ → ℝ := fun u ↦ (u + 4) / 10
  let d : ℝ → ℝ := detErrorEnvelope (6 / Real.sqrt 2) 1
  let Chat : ℕ → ℝ := fun i ↦ if i = 0 then 6 else 2
  have hd_eq : ∀ u : ℝ, d u = 6 / u := fun u ↦ by
    dsimp only [d]; rw [detErrorEnvelope_def, show (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 from
      (Real.sqrt_eq_rpow 2).symm, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
  have hj0 : repairedBalancingIndex 1 Chat (fun i ↦ sTilde (U i)) = 0 :=
    Nat.eq_zero_of_le_zero (repairedBalancingIndex_le_of_forall (by decide) fun m hm ↦ by
      rcases Finset.mem_Icc.mp hm with ⟨hm0, hm1⟩; interval_cases m <;> norm_num [Chat, sTilde, U])
  refine ⟨1, 0, U, Chat, sTilde, d, 1, rfl, rfl, le_rfl, by norm_num [U],
    (fun u _ v _ huv ↦ by dsimp only [sTilde]; linarith),
    detErrorEnvelope_antitoneOn (by positivity) (by norm_num),
    fun i hi ↦ by interval_cases i <;> rw [hd_eq] <;> norm_num [sTilde, U],
    by rw [hd_eq]; norm_num [sTilde, U],
    fun i hi ↦ by interval_cases i <;> rw [hd_eq] <;> norm_num [Chat, sTilde, U],
    hj0, by rw [hj0]; norm_num [Chat, sTilde, U], by rw [hj0]; norm_num [Chat, sTilde, U]⟩

/-- Pairwise compatibility bound `(\ref{ba})` (`L826-833`): for `bal ≤ β ≤ α ≤ K`,
`|Chat α - Chat β| ≤ 4 * s̃_n (U α)`. -/
theorem balancing_pair_bound {K : ℕ} {U Chat : ℕ → ℝ} {C12 : ℝ} {sTilde d : ℝ → ℝ}
    (hbound : ∀ i ≤ K, |Chat i - C12| ≤ sTilde (U i) + d (U i))
    (hs_mono : ∀ {i j}, i ≤ j → j ≤ K → sTilde (U i) ≤ sTilde (U j))
    (hd_anti : ∀ {i j}, i ≤ j → j ≤ K → d (U j) ≤ d (U i))
    {bal : ℕ} (hbal : d (U bal) ≤ sTilde (U bal))
    {β α : ℕ} (hbalβ : bal ≤ β) (hβα : β ≤ α) (hαK : α ≤ K) :
    |Chat α - Chat β| ≤ 4 * sTilde (U α) := by
  have htri : |Chat α - Chat β| ≤ |Chat α - C12| + |Chat β - C12| := by
    simpa [sub_sub_sub_cancel_right] using abs_sub (Chat α - C12) (Chat β - C12)
  have hα := hbound α hαK; have hβ := hbound β (hβα.trans hαK)
  have hsβα := hs_mono hβα hαK; have hsbalα := hs_mono (hbalβ.trans hβα) hαK
  have hdα := hd_anti (hbalβ.trans hβα) hαK; have hdβ := hd_anti hbalβ (hβα.trans hαK)
  linarith

/-- Repaired deterministic Theorem `\label{result1}` (`L874-895`): `jHat ≤ bal` and
`|Chat jHat - C12| ≤ 6 * s̃_n (U bal)` whenever `d (U bal) ≤ s̃_n (U bal)`. -/
theorem theorem_result1_repaired {K : ℕ} {U Chat : ℕ → ℝ} {C12 : ℝ} {sTilde d : ℝ → ℝ}
    (hbound : ∀ i ≤ K, |Chat i - C12| ≤ sTilde (U i) + d (U i))
    (hs_nonneg : ∀ i ≤ K, 0 ≤ sTilde (U i))
    (hs_mono : ∀ {i j}, i ≤ j → j ≤ K → sTilde (U i) ≤ sTilde (U j))
    (hd_anti : ∀ {i j}, i ≤ j → j ≤ K → d (U j) ≤ d (U i))
    {bal : ℕ} (hbal_le : bal ≤ K) (hbal : d (U bal) ≤ sTilde (U bal)) :
    let jHat := repairedBalancingIndex K Chat (fun i ↦ sTilde (U i))
    jHat ≤ bal ∧ |Chat jHat - C12| ≤ 6 * sTilde (U bal) := by
  intro jHat
  have hj_le : jHat ≤ bal := repairedBalancingIndex_le_of_forall hbal_le fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hbalm, hmK⟩
    exact balancing_pair_bound hbound hs_mono hd_anti hbal le_rfl hbalm hmK
  have hpair := repairedBalancingIndex_spec (hs_nonneg K le_rfl) bal
    (Finset.mem_Icc.mpr ⟨hj_le, hbal_le⟩)
  have hbal_err : |Chat bal - C12| ≤ 2 * sTilde (U bal) := by linarith [hbound bal hbal_le]
  have htri : |Chat jHat - C12| ≤ |Chat bal - Chat jHat| + |Chat bal - C12| := by
    simpa [abs_sub_comm] using abs_sub_le (Chat jHat) (Chat bal) C12
  exact ⟨hj_le, by linarith⟩

private lemma theorem_result1_oracle_of_le_mul {K : ℕ} {U Chat : ℕ → ℝ} {C12 c : ℝ}
    {sTilde d : ℝ → ℝ} (hbound : ∀ i ≤ K, |Chat i - C12| ≤ sTilde (U i) + d (U i))
    (hs_nonneg : ∀ i ≤ K, 0 ≤ sTilde (U i))
    (hs_mono : ∀ {i j}, i ≤ j → j ≤ K → sTilde (U i) ≤ sTilde (U j))
    (hd_nonneg : ∀ i ≤ K, 0 ≤ d (U i))
    (hd_anti : ∀ {i j}, i ≤ j → j ≤ K → d (U j) ≤ d (U i))
    (hc : 1 ≤ c) {bal : ℕ} (hbal_le : bal ≤ K) (hbal : d (U bal) ≤ sTilde (U bal))
    (hbal_grid : sTilde (U bal) ≤ c * d (U bal)) :
    let jHat := repairedBalancingIndex K Chat (fun i ↦ sTilde (U i))
    ∀ i ≤ K, |Chat jHat - C12| ≤ 6 * c * (sTilde (U i) + d (U i)) := by
  intro jHat i hi
  have hres := (theorem_result1_repaired hbound hs_nonneg hs_mono hd_anti hbal_le hbal).2
  have hsi := hs_nonneg i hi; have hdi := hd_nonneg i hi
  rcases le_total i bal with hibal | hbali
  · have := hd_anti hibal hbal_le; nlinarith
  · have := hs_mono hbali hi; nlinarith

/-- Near-oracle comparison when `s̃_n (U bal) ≤ 2 * d (U bal)`: for all `i ≤ K`,
`|Chat jHat - C12| ≤ 12 * (s̃_n (U i) + d (U i))`. -/
theorem theorem_result1_oracle_comparison {K : ℕ} {U Chat : ℕ → ℝ} {C12 : ℝ} {sTilde d : ℝ → ℝ}
    (hbound : ∀ i ≤ K, |Chat i - C12| ≤ sTilde (U i) + d (U i))
    (hs_nonneg : ∀ i ≤ K, 0 ≤ sTilde (U i))
    (hs_mono : ∀ {i j}, i ≤ j → j ≤ K → sTilde (U i) ≤ sTilde (U j))
    (hd_nonneg : ∀ i ≤ K, 0 ≤ d (U i)) (hd_anti : ∀ {i j}, i ≤ j → j ≤ K → d (U j) ≤ d (U i))
    {bal : ℕ} (hbal_le : bal ≤ K) (hbal : d (U bal) ≤ sTilde (U bal))
    (hbal_grid : sTilde (U bal) ≤ 2 * d (U bal)) :
    let jHat := repairedBalancingIndex K Chat (fun i ↦ sTilde (U i))
    ∀ i ≤ K, |Chat jHat - C12| ≤ 12 * (sTilde (U i) + d (U i)) := by
  have h := theorem_result1_oracle_of_le_mul hbound hs_nonneg hs_mono hd_nonneg hd_anti
    (by norm_num : (1 : ℝ) ≤ 2) hbal_le hbal hbal_grid
  norm_num at h; exact h

/-- Sharp oracle comparison under exact balancing `s̃_n (U bal) = d (U bal)`: for all `i ≤ K`,
`|Chat jHat - C12| ≤ 6 * (s̃_n (U i) + d (U i))`. -/
theorem theorem_result1_oracle_comparison_eq {K : ℕ} {U Chat : ℕ → ℝ} {C12 : ℝ}
    {sTilde d : ℝ → ℝ} (hbound : ∀ i ≤ K, |Chat i - C12| ≤ sTilde (U i) + d (U i))
    (hs_nonneg : ∀ i ≤ K, 0 ≤ sTilde (U i))
    (hs_mono : ∀ {i j}, i ≤ j → j ≤ K → sTilde (U i) ≤ sTilde (U j))
    (hd_nonneg : ∀ i ≤ K, 0 ≤ d (U i)) (hd_anti : ∀ {i j}, i ≤ j → j ≤ K → d (U j) ≤ d (U i))
    {bal : ℕ} (hbal_le : bal ≤ K) (hbal_eq : sTilde (U bal) = d (U bal)) :
    let jHat := repairedBalancingIndex K Chat (fun i ↦ sTilde (U i))
    ∀ i ≤ K, |Chat jHat - C12| ≤ 6 * (sTilde (U i) + d (U i)) := by
  simpa using theorem_result1_oracle_of_le_mul hbound hs_nonneg hs_mono hd_nonneg hd_anti
    le_rfl hbal_le hbal_eq.symm.le (by linarith)

/-- Boundedness of `stochasticBoundTrue C δ n φ` on `[uStart, uEnd]` when `0 < uStart`, `φ` is
continuous, and `φ (diagVec v) ≠ 0` on `[uStart, uEnd]`. -/
theorem bddAbove_stochasticBoundTrue_Icc_of_continuous {C δ : ℝ} {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ_cont : Continuous φ) {uStart uEnd : ℝ}
    (huStart : 0 < uStart) (hφ_ne : ∀ v ∈ Set.Icc uStart uEnd, φ (diagVec v) ≠ 0) :
    BddAbove (stochasticBoundTrue C δ n φ '' Set.Icc uStart uEnd) := by
  have hpow : ContinuousOn (fun U : ℝ ↦ U ^ (-2 : ℤ)) (Set.Icc uStart uEnd) :=
    ContinuousOn.zpow₀ continuousOn_id (-2) fun U hU ↦ Or.inl (lt_of_lt_of_le huStart hU.1).ne'
  have hw : ContinuousOn (fun U : ℝ ↦ (logWeight δ U)⁻¹) (Set.Icc uStart uEnd) :=
    (continuous_logWeight δ).continuousOn.inv₀ fun U _ ↦ (logWeight_pos δ U).ne'
  have hφ : ContinuousOn (fun U : ℝ ↦ (‖φ (diagVec U)‖)⁻¹) (Set.Icc uStart uEnd) :=
    (hφ_cont.comp continuous_diagVec).norm.continuousOn.inv₀ fun U hU ↦
      (norm_pos_iff.mpr (hφ_ne U hU)).ne'
  have hcont_on : ContinuousOn (stochasticBoundTrue C δ n φ) (Set.Icc uStart uEnd) := by
    rw [show stochasticBoundTrue C δ n φ = fun U ↦
        C * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
          (‖φ (diagVec U)‖)⁻¹ from funext (stochasticBoundTrue_def C δ n φ)]
    exact (((continuousOn_const.mul hpow).mul continuousOn_const).mul hw).mul hφ
  exact (isCompact_Icc.image_of_continuousOn hcont_on).bddAbove

private lemma probabilistic_sStar_det {K n : ℕ} (hn : 2 ≤ n) {C κ δ C12 uStart : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ) (huStart : 0 < uStart) {U : ℕ → ℝ} (hU0 : uStart ≤ U 0)
    (hU_mono : ∀ {i j}, i ≤ j → j ≤ K → U i ≤ U j) {Y : Fin n → EuclideanSpace ℝ (Fin 2)}
    {Chat : ℕ → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {d : ℝ → ℝ}
    (hd_anti : ∀ {i j}, i ≤ j → j ≤ K → d (U j) ≤ d (U i)) {bal : ℕ} (hbal_le : bal ≤ K)
    (hbal_true : d (U bal) ≤ stochasticBoundTrue C δ n φ (U bal))
    (hbound : ∀ i ≤ K, |Chat i - C12| ≤ stochasticBoundTrue C δ n φ (U i) + d (U i))
    (htcf : ∀ i ≤ K,
      (1 / 2) * ‖φ (diagVec (U i))‖⁻¹ ≤ ‖truncatedCharFun κ δ Y (diagVec (U i))‖⁻¹) :
    let sStar : ℝ → ℝ := monotoneStochasticBound (stochasticBoundEmp C κ δ Y) uStart
    let jHat : ℕ := repairedBalancingIndex K Chat (fun i ↦ sStar (U i))
    jHat ≤ bal ∧ |Chat jHat - C12| ≤ 6 * sStar (U bal) := by
  intro sStar jHat
  have hBdd := bddAbove_stochasticBoundEmp (δ := δ) hC hκ hn Y huStart
  have hs_mono := monotoneStochasticBound_monotoneOn hBdd
  have hUi : ∀ i ≤ K, uStart ≤ U i := fun i hi ↦ hU0.trans (hU_mono (Nat.zero_le i) hi)
  have hle : ∀ i ≤ K, stochasticBoundTrue C δ n φ (U i) ≤ sStar (U i) := fun i hi ↦
    (stochasticBoundTrue_le_emp hC Y (htcf i hi)).trans (le_monotoneStochasticBound (hUi i hi)
      (hBdd.mono (Set.image_mono Set.Icc_subset_Ici_self)))
  exact theorem_result1_repaired
    (fun i hi ↦ (hbound i hi).trans (add_le_add (hle i hi) le_rfl))
    (fun i hi ↦ (stochasticBoundTrue_nonneg hC δ n φ (U i)).trans (hle i hi))
    (fun hij hj ↦ hs_mono (hUi _ (hij.trans hj)) (hUi _ hj) (hU_mono hij hj))
    hd_anti hbal_le (hbal_true.trans (hle bal hbal_le))

/-- High-probability repaired Theorem `\label{result1}`: on any event `E` with `μ.real Eᶜ ≤ a`,
`jHat ≤ bal` and `|Chat jHat - C12| ≤ 6 * s̃_n*(U bal)` with probability at least `1 - a`. -/
theorem theorem_result1_probabilistic
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K n : ℕ} (hn : 2 ≤ n) {C κ δ C12 uStart a : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (huStart : 0 < uStart) {U : ℕ → ℝ} (hU0 : uStart ≤ U 0)
    (hU_mono : ∀ {i j}, i ≤ j → j ≤ K → U i ≤ U j) {Y : Ω → Fin n → EuclideanSpace ℝ (Fin 2)}
    {Chat : Ω → ℕ → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {d : ℝ → ℝ}
    (hd_anti : ∀ {i j}, i ≤ j → j ≤ K → d (U j) ≤ d (U i)) {bal : ℕ} (hbal_le : bal ≤ K)
    (hbal_true : d (U bal) ≤ stochasticBoundTrue C δ n φ (U bal))
    {E : Set Ω} (hE_meas : MeasurableSet E) (hE_tail : μ.real Eᶜ ≤ a)
    (hE_bound : ∀ ω ∈ E, ∀ i ≤ K,
      |Chat ω i - C12| ≤ stochasticBoundTrue C δ n φ (U i) + d (U i))
    (hE_tcf : ∀ ω ∈ E, ∀ i ≤ K,
      (1 / 2) * ‖φ (diagVec (U i))‖⁻¹ ≤ ‖truncatedCharFun κ δ (Y ω) (diagVec (U i))‖⁻¹) :
    let sStar : Ω → ℝ → ℝ := fun ω u ↦
      monotoneStochasticBound (stochasticBoundEmp C κ δ (Y ω)) uStart u
    let jHat : Ω → ℕ := fun ω ↦ repairedBalancingIndex K (Chat ω) (fun i ↦ sStar ω (U i))
    1 - a ≤ μ.real {ω | jHat ω ≤ bal ∧ |Chat ω (jHat ω) - C12| ≤ 6 * sStar ω (U bal)} := by
  intro sStar jHat
  have hsub : E ⊆ {ω | jHat ω ≤ bal ∧ |Chat ω (jHat ω) - C12| ≤ 6 * sStar ω (U bal)} :=
    fun ω hω ↦ probabilistic_sStar_det hn hC hκ huStart hU0 hU_mono hd_anti hbal_le hbal_true
      (hE_bound ω hω) (hE_tcf ω hω)
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_compl hE_meas] at hE_tail; linarith [probReal_univ (μ := μ)]

/-- High-probability oracle comparison for `theorem_result1_probabilistic`:
`|Chat jHat - C12| ≤ 18 * monotoneStochasticBound s_n uStart (U bal)` with probability `≥ 1 - a`.
-/
theorem theorem_result1_probabilistic_oracle
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K n : ℕ} (hn : 2 ≤ n) {C κ δ C12 uStart a : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (huStart : 0 < uStart) {U : ℕ → ℝ} (hU0 : uStart ≤ U 0)
    (hU_mono : ∀ {i j}, i ≤ j → j ≤ K → U i ≤ U j) {Y : Ω → Fin n → EuclideanSpace ℝ (Fin 2)}
    {Chat : Ω → ℕ → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℂ} {d : ℝ → ℝ}
    (hd_anti : ∀ {i j}, i ≤ j → j ≤ K → d (U j) ≤ d (U i)) {bal : ℕ} (hbal_le : bal ≤ K)
    (hbal_true : d (U bal) ≤ stochasticBoundTrue C δ n φ (U bal))
    (hTrue_bdd : BddAbove (stochasticBoundTrue C δ n φ '' Set.Icc uStart (U bal)))
    {E : Set Ω} (hE_meas : MeasurableSet E) (hE_tail : μ.real Eᶜ ≤ a)
    (hE_bound : ∀ ω ∈ E, ∀ i ≤ K,
      |Chat ω i - C12| ≤ stochasticBoundTrue C δ n φ (U i) + d (U i))
    (hE_tcf_lo : ∀ ω ∈ E, ∀ i ≤ K,
      (1 / 2) * ‖φ (diagVec (U i))‖⁻¹ ≤ ‖truncatedCharFun κ δ (Y ω) (diagVec (U i))‖⁻¹)
    (hE_tcf_hi : ∀ ω ∈ E, ∀ v ∈ Set.Icc uStart (U bal),
      ‖truncatedCharFun κ δ (Y ω) (diagVec v)‖⁻¹ ≤ (3 / 2) * ‖φ (diagVec v)‖⁻¹) :
    let sStar : Ω → ℝ → ℝ := fun ω u ↦
      monotoneStochasticBound (stochasticBoundEmp C κ δ (Y ω)) uStart u
    let sTrueStar : ℝ → ℝ := monotoneStochasticBound (stochasticBoundTrue C δ n φ) uStart
    let jHat : Ω → ℕ := fun ω ↦ repairedBalancingIndex K (Chat ω) (fun i ↦ sStar ω (U i))
    1 - a ≤ μ.real {ω | jHat ω ≤ bal ∧ |Chat ω (jHat ω) - C12| ≤ 18 * sTrueStar (U bal)} := by
  intro sStar sTrueStar jHat
  have hsub : E ⊆ {ω | jHat ω ≤ bal ∧ |Chat ω (jHat ω) - C12| ≤ 18 * sTrueStar (U bal)} := by
    intro ω hω
    have hdet := probabilistic_sStar_det hn hC hκ huStart hU0 hU_mono hd_anti hbal_le hbal_true
      (hE_bound ω hω) (hE_tcf_lo ω hω)
    have hUbal : uStart ≤ U bal := hU0.trans (hU_mono (Nat.zero_le bal) hbal_le)
    have hstar_le : sStar ω (U bal) ≤ 3 * sTrueStar (U bal) := by
      dsimp only [sStar, sTrueStar]; rw [monotoneStochasticBound_def, monotoneStochasticBound_def]
      refine csSup_le ⟨stochasticBoundEmp C κ δ (Y ω) (U bal), U bal, ⟨hUbal, le_rfl⟩, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (stochasticBoundEmp_le_three_true hC (Y ω) (hE_tcf_hi ω hω v hv)).trans
        (mul_le_mul_of_nonneg_left (le_csSup hTrue_bdd ⟨v, hv, rfl⟩) (by norm_num))
    exact ⟨hdet.1, hdet.2.trans (by linarith)⟩
  refine le_trans ?_ (measureReal_mono hsub)
  rw [measureReal_compl hE_meas] at hE_tail; linarith [probReal_univ (μ := μ)]

/-- Concrete `K = 3` non-vacuity witness for `theorem_result1_repaired` and
`theorem_result1_oracle_comparison_eq`: `jHat = 1 < 2 = bal` with strictly near-oracle error. -/
theorem nonvacuity_balancing_principle :
    ∃ (C12 : ℝ) (U Chat : ℕ → ℝ) (sTilde d : ℝ → ℝ) (bal : ℕ),
      bal = 2 ∧ bal ≤ 3 ∧
      (∀ i ≤ 3, |Chat i - C12| ≤ sTilde (U i) + d (U i)) ∧
      (∀ i ≤ 3, 0 ≤ sTilde (U i) ∧ 0 ≤ d (U i)) ∧
      (∀ {i j}, i ≤ j → j ≤ 3 → sTilde (U i) ≤ sTilde (U j)) ∧
      (∀ {i j}, i ≤ j → j ≤ 3 → d (U j) ≤ d (U i)) ∧ sTilde (U bal) = d (U bal) ∧
      repairedBalancingIndex 3 Chat (fun i ↦ sTilde (U i)) = 1 ∧
      repairedBalancingIndex 3 Chat (fun i ↦ sTilde (U i)) < bal ∧
      |Chat (repairedBalancingIndex 3 Chat (fun i ↦ sTilde (U i))) - C12| < 6 * sTilde (U bal) ∧
      (∀ i ≤ 3, |Chat (repairedBalancingIndex 3 Chat (fun i ↦ sTilde (U i))) - C12| <
        6 * (sTilde (U i) + d (U i))) := by
  let U : ℕ → ℝ := fun i ↦ (i : ℝ) + 1
  let sTilde : ℝ → ℝ := fun u ↦ u ^ 2 / 3
  let d : ℝ → ℝ := fun u ↦ 9 / u
  let Chat : ℕ → ℝ := fun i ↦ if i = 0 then 9 else if i = 1 then 1 else 0
  have hj_le1 : repairedBalancingIndex 3 Chat (fun i ↦ sTilde (U i)) ≤ 1 :=
    repairedBalancingIndex_le_of_forall (by decide) fun m hm ↦ by
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hm3⟩; interval_cases m <;> norm_num [Chat, sTilde, U]
  have hj_ne0 : repairedBalancingIndex 3 Chat (fun i ↦ sTilde (U i)) ≠ 0 := fun h0 ↦ by
    have hspec := repairedBalancingIndex_spec (Chat := Chat) (sTilde := fun i ↦ sTilde (U i))
      (K := 3) (by norm_num [sTilde, U]) 1 (by rw [h0]; decide)
    rw [h0] at hspec; norm_num [Chat, sTilde, U] at hspec
  have hj_eq1 : repairedBalancingIndex 3 Chat (fun i ↦ sTilde (U i)) = 1 := by omega
  refine ⟨0, U, Chat, sTilde, d, 2, rfl, by decide,
    (fun i hi ↦ by interval_cases i <;> norm_num [Chat, sTilde, U, d]),
    (fun i hi ↦ by interval_cases i <;> norm_num [sTilde, U, d]),
    (fun {i j} hij _ ↦ div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by dsimp only [U]; gcongr) 2) (by norm_num)),
    (fun {i j} hij _ ↦ div_le_div_of_nonneg_left (by norm_num)
      (by dsimp only [U]; positivity) (by dsimp only [U]; gcongr)),
    (by norm_num [sTilde, d, U]), hj_eq1, (by rw [hj_eq1]; decide),
    (by rw [hj_eq1]; norm_num [Chat, sTilde, U]),
    (fun i hi ↦ by rw [hj_eq1]; interval_cases i <;> norm_num [Chat, sTilde, d, U])⟩

/-- End-to-end Theorem `\label{result1}` (`L874-895`) for the spectral covariance estimator
`spectralCovEst` on `InLevyCoJumpClass M r τ`: wires Sections 2–5 (`lemma_set_inter_of_moment_le`,
`repaired_errordecomposition`, `deterministicError_abs_le_detErrorEnvelope`,
`stochasticError_abs_le_stochasticBoundTrue_on_favorable`, `inequality_on_favorable_large_locus`,
and `theorem_result1_probabilistic` / `theorem_result1_probabilistic_oracle`) to conclude both the
empirical and theoretical adaptive oracle bounds with probability `≥ 1 - C_tail n^{-p}`. -/
theorem theorem_result1_spectralCovEst {M₂ δ p β κ : ℝ} (hM₂_nn : 0 ≤ M₂) (hδ : 0 < δ)
    (hp : 1 / 2 ≤ p) (hβ : 0 < β) (hκ : 4 * (Real.sqrt (32 * p) + β) ≤ κ) :
    ∃ C_tail > (0 : ℝ), ∀ {M r : ℝ} {τ : LevyTriplet 2}, InLevyCoJumpClass M r τ →
      ∀ {K n : ℕ}, 2 ≤ n →
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
          (levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal) →
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2
          ∂(levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal) ≤ M₂) →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)},
          iIndepFun Y μ →
          (∀ j, HasLaw (Y j) (levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal) μ) →
          ∀ {U : ℕ → ℝ} {uStart : ℝ}, 1 ≤ uStart → uStart ≤ U 0 →
            (∀ {i j}, i ≤ j → j ≤ K → U i ≤ U j) →
            ∀ {bal : ℕ}, bal ≤ K →
              (∀ i ≤ K, diagVec (U i) ∈ largeLocusDiag κ δ n (trueCharFun τ n)) →
              (∀ v ∈ Set.Icc uStart (U bal),
                diagVec v ∈ largeLocusDiag κ δ n (trueCharFun τ n)) →
              (∀ i ≤ K,
                ‖trueCharFun τ n (diagVec (U i))‖ ≤ ‖trueCharFun τ n (antiDiagVec (U i))‖) →
              detErrorEnvelope M r (U bal) ≤
                stochasticBoundTrue (κ / 2) δ n (trueCharFun τ n) (U bal) →
              let Chat : Ω → ℕ → ℝ := fun ω i ↦ spectralCovEst (fun k ↦ Y k ω) (U i)
              let sStar : Ω → ℝ → ℝ := fun ω u ↦
                monotoneStochasticBound
                  (stochasticBoundEmp (κ / 2) κ δ (fun k ↦ Y k ω)) uStart u
              let sTrueStar : ℝ → ℝ :=
                monotoneStochasticBound
                  (stochasticBoundTrue (κ / 2) δ n (trueCharFun τ n)) uStart
              let jHat : Ω → ℕ :=
                fun ω ↦ repairedBalancingIndex K (Chat ω) (fun i ↦ sStar ω (U i))
              1 - C_tail * (n : ℝ) ^ (-p) ≤
                  μ.real {ω | jHat ω ≤ bal ∧ |Chat ω (jHat ω) - τ.cov 0 1| ≤ 6 * sStar ω (U bal)} ∧
                1 - C_tail * (n : ℝ) ^ (-p) ≤
                  μ.real {ω | jHat ω ≤ bal ∧
                    |Chat ω (jHat ω) - τ.cov 0 1| ≤ 18 * sTrueStar (U bal)} := by
  obtain ⟨C_tail, hC_tail, htail_bd⟩ := lemma_set_inter_of_moment_le hM₂_nn hδ hp hβ hκ
  refine ⟨C_tail, hC_tail, ?_⟩
  intro M r τ hτ K n hn hsq_int hsq_le Ω _ μ _ Y hY_indep hY_law U uStart huStart hU0 hU_mono
    bal hbal_le hLarge_grid hLarge_Icc hnorm_le hbal_true Chat sStar sTrueStar jHat
  have hn1 : 1 ≤ n := by omega
  have hκ_pos : 0 < κ := by have := Real.sqrt_nonneg (32 * p); linarith
  have huStart_pos : 0 < uStart := lt_of_lt_of_le zero_lt_one huStart
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal
  let φ : EuclideanSpace ℝ (Fin 2) → ℂ := trueCharFun τ n
  let Z : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ↦ (hY_law j).aemeasurable.mk (Y j)
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ (hY_law j).aemeasurable.measurable_mk
  have hZ_ae : ∀ᵐ ω ∂μ, ∀ j : Fin n, Y j ω = Z j ω :=
    ae_all_iff.mpr fun j ↦ (hY_law j).aemeasurable.ae_eq_mk
  let E_Y : Set Ω := favorableEventDiag κ δ φ Y ∩ favorableEventAntiDiag κ δ φ Y
  let E_Z : Set Ω := favorableEventDiag κ δ φ Z ∩ favorableEventAntiDiag κ δ φ Z
  have hE_Z_meas : MeasurableSet E_Z :=
    (measurableSet_favorableEventDiag κ δ (continuous_trueCharFun τ n) hZ_meas).inter
      (measurableSet_favorableEventAntiDiag κ δ (continuous_trueCharFun τ n) hZ_meas)
  have hE_compl_ae : (E_Zᶜ : Set Ω) =ᵐ[μ] E_Yᶜ := by
    refine hZ_ae.mono fun ω hω ↦ ?_
    have hfun : (fun k ↦ Y k ω) = (fun k ↦ Z k ω) := funext hω
    simp [E_Y, E_Z, mem_favorableEventDiag_iff, mem_favorableEventAntiDiag_iff, hfun]
  have hφ_eq : φ = charFun μ₀ := funext (trueCharFun_def τ n)
  have hE_Z_tail : μ.real E_Zᶜ ≤ C_tail * (n : ℝ) ^ (-p) := by
    rw [Measure.real_def, measure_congr hE_compl_ae, ← Measure.real_def]
    have hbd := htail_bd hsq_int hsq_le hn1 hY_indep hY_law
    rw [← hφ_eq] at hbd
    exact hbd
  have hE_bound : ∀ ω ∈ E_Z, ∀ i ≤ K,
      |spectralCovEst (fun k ↦ Z k ω) (U i) - τ.cov 0 1| ≤
        stochasticBoundTrue (κ / 2) δ n φ (U i) + detErrorEnvelope M r (U i) := by
    intro ω hω i hi
    have hUi_ge1 : 1 ≤ U i := huStart.trans (hU0.trans (hU_mono (Nat.zero_le i) hi))
    have hlarge := (mem_largeLocusDiag_iff.mp (hLarge_grid i hi)).2
    rw [diagVec_apply] at hlarge
    have hthr_le : thresholdKappa κ δ n (U i) * (Real.sqrt n)⁻¹ ≤
        (3 * κ / 4) * Real.sqrt (Real.log n / n) * (logWeight δ (U i))⁻¹ := by
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      have hw_nn : 0 ≤ (logWeight δ (U i))⁻¹ := inv_nonneg.mpr (logWeight_pos δ (U i)).le
      rw [thresholdKappa_def, Real.sqrt_div hlog_nn]
      have hsq_nn : 0 ≤ Real.sqrt (Real.log n) / Real.sqrt n := by positivity
      calc (κ / 2) * Real.sqrt (Real.log n) * (logWeight δ (U i))⁻¹ * (Real.sqrt n)⁻¹
          = (κ / 2) * (Real.sqrt (Real.log n) / Real.sqrt n) * (logWeight δ (U i))⁻¹ := by ring
        _ ≤ (3 * κ / 4) * (Real.sqrt (Real.log n) / Real.sqrt n) * (logWeight δ (U i))⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hsq_nn) hw_nn
    have hsto := (stochasticError_abs_le_stochasticBoundTrue_on_favorable hκ_pos hn hω
      (by linarith : U i ≠ 0) (hthr_le.trans hlarge.le) (hnorm_le i hi)).1
    have hdet := (deterministicError_abs_le_detErrorEnvelope hτ hn1 hUi_ge1).2
    exact (repaired_errordecomposition τ (fun k ↦ Z k ω) (U i)).trans (add_le_add hsto hdet)
  have hE_tcf_lo : ∀ ω ∈ E_Z, ∀ i ≤ K,
      (1 / 2) * ‖φ (diagVec (U i))‖⁻¹ ≤
        ‖truncatedCharFun κ δ (fun k ↦ Z k ω) (diagVec (U i))‖⁻¹ := by
    intro ω hω i hi
    have h := (inequality_on_favorable_large_locus hn1 hω.1 (hLarge_grid i hi)).1
    simpa [← inv_truncatedCharFun, norm_inv] using h
  have hE_tcf_hi : ∀ ω ∈ E_Z, ∀ v ∈ Set.Icc uStart (U bal),
      ‖truncatedCharFun κ δ (fun k ↦ Z k ω) (diagVec v)‖⁻¹ ≤ (3 / 2) * ‖φ (diagVec v)‖⁻¹ := by
    intro ω hω v hv
    have h := (inequality_on_favorable_large_locus hn1 hω.1 (hLarge_Icc v hv)).2
    simpa [← inv_truncatedCharFun, norm_inv] using h
  have hd_anti : ∀ {i j}, i ≤ j → j ≤ K →
      detErrorEnvelope M r (U j) ≤ detErrorEnvelope M r (U i) := fun {i j} hij hj ↦
    detErrorEnvelope_antitoneOn (inLevyCoJumpClass_pos hτ).le
      (inLevyCoJumpClass_r_lt_two hτ).le
      (lt_of_lt_of_le huStart_pos (hU0.trans (hU_mono (Nat.zero_le i) (hij.trans hj))))
      (lt_of_lt_of_le huStart_pos (hU0.trans (hU_mono (Nat.zero_le j) hj)))
      (hU_mono hij hj)
  have hTrue_bdd : BddAbove (stochasticBoundTrue (κ / 2) δ n φ '' Set.Icc uStart (U bal)) :=
    bddAbove_stochasticBoundTrue_Icc_of_continuous (continuous_trueCharFun τ n) huStart_pos
      (fun v _ ↦ trueCharFun_ne_zero τ n _)
  have hprob1 := theorem_result1_probabilistic hn (C := κ / 2) (by linarith : 0 ≤ κ / 2) hκ_pos
    huStart_pos hU0 hU_mono hd_anti hbal_le hbal_true hE_Z_meas hE_Z_tail hE_bound hE_tcf_lo
  have hprob2 := theorem_result1_probabilistic_oracle hn (C := κ / 2) (by linarith : 0 ≤ κ / 2)
    hκ_pos huStart_pos hU0 hU_mono hd_anti hbal_le hbal_true hTrue_bdd hE_Z_meas hE_Z_tail
    hE_bound hE_tcf_lo hE_tcf_hi
  let ChatZ : Ω → ℕ → ℝ := fun ω i ↦ spectralCovEst (fun k ↦ Z k ω) (U i)
  let sStarZ : Ω → ℝ → ℝ := fun ω u ↦
    monotoneStochasticBound (stochasticBoundEmp (κ / 2) κ δ (fun k ↦ Z k ω)) uStart u
  let jHatZ : Ω → ℕ := fun ω ↦ repairedBalancingIndex K (ChatZ ω) (fun i ↦ sStarZ ω (U i))
  have h_eq1 : {ω | jHatZ ω ≤ bal ∧ |ChatZ ω (jHatZ ω) - τ.cov 0 1| ≤ 6 * sStarZ ω (U bal)} =ᵐ[μ]
      {ω | jHat ω ≤ bal ∧ |Chat ω (jHat ω) - τ.cov 0 1| ≤ 6 * sStar ω (U bal)} := by
    refine hZ_ae.mono fun ω hω ↦ ?_
    have hfun : (fun k ↦ Z k ω) = (fun k ↦ Y k ω) := (funext hω).symm
    simp only [Set.mem_ofPred_eq, jHatZ, ChatZ, sStarZ, jHat, Chat, sStar, hfun]
  have h_eq2 : {ω | jHatZ ω ≤ bal ∧ |ChatZ ω (jHatZ ω) - τ.cov 0 1| ≤ 18 * sTrueStar (U bal)} =ᵐ[μ]
      {ω | jHat ω ≤ bal ∧ |Chat ω (jHat ω) - τ.cov 0 1| ≤ 18 * sTrueStar (U bal)} := by
    refine hZ_ae.mono fun ω hω ↦ ?_
    have hfun : (fun k ↦ Z k ω) = (fun k ↦ Y k ω) := (funext hω).symm
    simp only [Set.mem_ofPred_eq, jHatZ, ChatZ, sStarZ, jHat, Chat, sStar, hfun]
  refine ⟨?_, ?_⟩
  · have h1 :
        μ.real {ω | jHatZ ω ≤ bal ∧ |ChatZ ω (jHatZ ω) - τ.cov 0 1| ≤ 6 * sStarZ ω (U bal)} =
        μ.real {ω | jHat ω ≤ bal ∧ |Chat ω (jHat ω) - τ.cov 0 1| ≤ 6 * sStar ω (U bal)} := by
      rw [Measure.real_def, Measure.real_def, measure_congr h_eq1]
    exact hprob1.trans_eq h1
  · have h2 :
        μ.real {ω | jHatZ ω ≤ bal ∧ |ChatZ ω (jHatZ ω) - τ.cov 0 1| ≤ 18 * sTrueStar (U bal)} =
        μ.real {ω | jHat ω ≤ bal ∧ |Chat ω (jHat ω) - τ.cov 0 1| ≤ 18 * sTrueStar (U bal)} := by
      rw [Measure.real_def, Measure.real_def, measure_congr h_eq2]
    exact hprob2.trans_eq h2

/-- Non-vacuity witness for `theorem_result1_spectralCovEst`: exhibits explicit model and
threshold parameters `(M, r, M₂, δ, p, β, κ)` and a correlated Gaussian Lévy triplet `τ`
(`τ.cov 0 1 = 1 ≠ 0`, `InLevyCoJumpClass 4 1 τ`) together with a finite sample size `n ≥ 2` and
grid `U = ![1, 2]` (`K = 1, bal = 1`) satisfying every hypothesis of
`theorem_result1_spectralCovEst`, yielding probability `≥ 1 / 2` for both adaptive oracle
inequalities. -/
theorem nonvacuity_balancing_spectralCovEst :
    ∃ (M r M₂ δ p β κ : ℝ) (τ : LevyTriplet 2) (K n bal : ℕ) (U : ℕ → ℝ) (uStart : ℝ),
      InLevyCoJumpClass M r τ ∧ τ.cov 0 1 ≠ 0 ∧ 0 ≤ M₂ ∧ 0 < δ ∧ 1 / 2 ≤ p ∧ 0 < β ∧
      4 * (Real.sqrt (32 * p) + β) ≤ κ ∧ 2 ≤ n ∧ 1 ≤ uStart ∧ uStart ≤ U 0 ∧
      (∀ {i j}, i ≤ j → j ≤ K → U i ≤ U j) ∧ bal ≤ K ∧
      (∀ i ≤ K, diagVec (U i) ∈ largeLocusDiag κ δ n (trueCharFun τ n)) ∧
      (∀ v ∈ Set.Icc uStart (U bal), diagVec v ∈ largeLocusDiag κ δ n (trueCharFun τ n)) ∧
      (∀ i ≤ K, ‖trueCharFun τ n (diagVec (U i))‖ ≤ ‖trueCharFun τ n (antiDiagVec (U i))‖) ∧
      detErrorEnvelope M r (U bal) ≤
        stochasticBoundTrue (κ / 2) δ n (trueCharFun τ n) (U bal) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
        IsProbabilityMeasure μ ∧
        ∃ (Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)),
          iIndepFun Y μ ∧
          (∀ j, HasLaw (Y j) (levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal) μ) ∧
          Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
            (levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal) ∧
          (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2
            ∂(levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal) ≤ M₂) ∧
          let Chat : Ω → ℕ → ℝ := fun ω i ↦ spectralCovEst (fun k ↦ Y k ω) (U i)
          let sStar : Ω → ℝ → ℝ := fun ω u ↦
            monotoneStochasticBound
              (stochasticBoundEmp (κ / 2) κ δ (fun k ↦ Y k ω)) uStart u
          let sTrueStar : ℝ → ℝ :=
            monotoneStochasticBound (stochasticBoundTrue (κ / 2) δ n (trueCharFun τ n)) uStart
          let jHat : Ω → ℕ :=
            fun ω ↦ repairedBalancingIndex K (Chat ω) (fun i ↦ sStar ω (U i))
          (1 / 2 : ℝ) ≤ μ.real {ω | jHat ω ≤ bal ∧
            |Chat ω (jHat ω) - τ.cov 0 1| ≤ 6 * sStar ω (U bal)} ∧
          (1 / 2 : ℝ) ≤ μ.real {ω | jHat ω ≤ bal ∧
            |Chat ω (jHat ω) - τ.cov 0 1| ≤ 18 * sTrueStar (U bal)} := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  have hQ_herm : Q.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ_psd : Q.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hQ_herm, fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Q,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  let τ : LevyTriplet 2 := LevyTriplet.gaussian 0 Q hQ_psd
  have hcovInf : covRowInfNorm Q < 4 := by
    rw [covRowInfNorm_def]
    have h0 : |Q 0 0 + Q 0 1| = 3 := by norm_num [Q]
    have h1 : |Q 1 0 + Q 1 1| = 3 := by norm_num [Q]
    rw [h0, h1]; norm_num
  have hτ : InLevyCoJumpClass 4 1 τ :=
    inLevyCoJumpClass_gaussian hQ_psd (by norm_num) zero_le_one (by norm_num) hcovInf
  have hκ_cond : 4 * (Real.sqrt (32 * (1 / 2 : ℝ)) + 1) ≤ 20 := by
    rw [show (32 * (1 / 2 : ℝ)) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  obtain ⟨C_tail, hC_tail, hSpec⟩ := theorem_result1_spectralCovEst (M₂ := 4) (δ := 1)
    (p := 1 / 2) (β := 1) (κ := 20) (by norm_num) one_pos le_rfl one_pos hκ_cond
  let n : ℕ := max (2 ^ 24) (Nat.ceil ((2 * C_tail) ^ 2) + 1)
  have hn24 : 2 ^ 24 ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2 ^ 24).trans hn24
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn24_real : (2 : ℝ) ^ 24 ≤ (n : ℝ) := by exact_mod_cast hn24
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal
  let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / (n : ℝ)) • Q
  have hS_psd : S.PosSemidef := hQ_psd.smul (by positivity)
  have hμ₀_eq : μ₀ = multivariateGaussian 0 S := by
    dsimp only [μ₀, τ, S]
    rw [levyKhintchineSemigroup_gaussian, smul_zero, Real.coe_toNNReal _ (by positivity)]
  have hmp_eval : ∀ i : Fin 2, MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i)
      (multivariateGaussian 0 S) (gaussianReal 0 (S i i).toNNReal) := fun i ↦
    measurePreserving_eval_multivariateGaussian hS_psd
  have hcoord_int : ∀ i : Fin 2,
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x i) ^ 2) (multivariateGaussian 0 S) :=
    fun i ↦ ((hmp_eval i).integrable_comp (continuous_pow 2).aestronglyMeasurable).mpr
      (memLp_id_gaussianReal 2).integrable_sq
  have h_sq_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) =
      fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 := funext fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsq_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ₀ := by
    rw [hμ₀_eq, h_sq_eq]; exact (hcoord_int 0).add (hcoord_int 1)
  have hcoord_mean : ∀ i : Fin 2,
      ∫ x : EuclideanSpace ℝ (Fin 2), x i ∂(multivariateGaussian 0 S) = 0 := fun i ↦ by
    have him := integral_map (μ := multivariateGaussian 0 S)
      (φ := fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) (f := fun t : ℝ ↦ t)
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.aemeasurable
      continuous_id.aestronglyMeasurable
    rw [← him, (hmp_eval i).map_eq, integral_id_gaussianReal]
  have hcoord_sq_int : ∀ i : Fin 2,
      ∫ x : EuclideanSpace ℝ (Fin 2), (x i) ^ 2 ∂(multivariateGaussian 0 S) = S i i := fun i ↦ by
    have hvar := variance_eval_multivariateGaussian hS_psd (μ := 0) i
    rw [variance_eq_integral
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.aemeasurable,
      hcoord_mean i] at hvar
    simpa using hvar
  have hsq_le : ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ∂μ₀ ≤ 4 := by
    rw [hμ₀_eq, h_sq_eq, integral_add (hcoord_int 0) (hcoord_int 1), hcoord_sq_int 0,
      hcoord_sq_int 1]
    have hS00 : S 0 0 = 2 / (n : ℝ) := by dsimp only [S]; simp [Q]; ring
    have hS11 : S 1 1 = 2 / (n : ℝ) := by dsimp only [S]; simp [Q]; ring
    rw [hS00, hS11]
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h2n : 2 / (n : ℝ) ≤ 2 := div_le_self (by norm_num) hn_ge1
    linarith
  let U : ℕ → ℝ := fun i ↦ (i : ℝ) + 1
  have hU_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ 1 → U i ≤ U j := fun {i j} hij _ ↦ by
    dsimp only [U]; gcongr
  have hnorm_le : ∀ V : ℝ, ‖trueCharFun τ n (diagVec V)‖ ≤ ‖trueCharFun τ n (antiDiagVec V)‖ :=
    fun V ↦ by
      rw [norm_trueCharFun_gaussian 0 Q hQ_psd hn1, norm_trueCharFun_gaussian 0 Q hQ_psd hn1,
        Real.exp_le_exp]
      have hqd : (diagVec V).ofLp ⬝ᵥ Q.mulVec (diagVec V).ofLp = 6 * V ^ 2 := by
        rw [diagVec_quadForm_eq_covSum, covSum_def]; norm_num [Q]
      have hqa : (antiDiagVec V).ofLp ⬝ᵥ Q.mulVec (antiDiagVec V).ofLp = 2 * V ^ 2 := by
        rw [antiDiagVec_quadForm_eq]; norm_num [Q]
      rw [hqd, hqa]
      exact neg_le_neg (div_le_div_of_nonneg_right (by linarith [sq_nonneg V]) (by positivity))
  have hLarge_Icc : ∀ v ∈ Set.Icc (1 : ℝ) (U 1),
      diagVec v ∈ largeLocusDiag 20 1 n (trueCharFun τ n) := fun v hv ↦ by
    have hv1 : 1 ≤ v := hv.1
    have hv2 : v ≤ 2 := by have h2 := hv.2; dsimp only [U] at h2; norm_num at h2; exact h2
    have hv_pos : 0 < v := by linarith
    have hw_inv_le : (logWeight 1 v)⁻¹ ≤ (logWeight 1 2)⁻¹ :=
      inv_anti₀ (logWeight_pos 1 2) (logWeight_antitoneOn zero_le_one hv_pos.le (by norm_num) hv2)
    have hlog_lt3 : Real.log (Real.exp 1 + |2|) < 3 := by
      have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : (8 : ℝ) < (Real.exp 1) ^ 3 :=
        (pow_lt_pow_left₀ he2 (by norm_num) (by decide : 3 ≠ 0)).trans_eq' (by norm_num)
      have hexp3 : Real.exp 3 = (Real.exp 1) ^ 3 := by simp [← Real.exp_nat_mul]
      have he_lt : Real.exp 1 + |(2 : ℝ)| < Real.exp 3 := by
        rw [abs_of_pos (by norm_num)]; linarith
      simpa [Real.log_exp] using Real.log_lt_log (by positivity) he_lt
    have hw2_lt6 : (logWeight 1 2)⁻¹ < 6 := by
      have hlog_pos := log_exp_add_abs_pos (2 : ℝ)
      have hinv_w : (logWeight 1 2)⁻¹ = (Real.log (Real.exp 1 + |2|)) ^ (3 / 2 : ℝ) := by
        rw [logWeight_def, ← Real.rpow_neg hlog_pos.le]; congr 1; norm_num
      have h1 := Real.rpow_le_rpow hlog_pos.le hlog_lt3.le (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hsq : ((3 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (6 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hinv_w]; exact lt_of_le_of_lt h1 (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq)
    let u : ℝ := Real.sqrt (Real.sqrt n)
    have hu_ge64 : 64 ≤ u := by
      refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
      have h24 : (2 : ℝ) ^ 24 = 16777216 := by norm_num
      norm_num; linarith [hn24_real, h24]
    have hu_pos : 0 < u := by linarith
    have hu4 : u ^ 4 = (n : ℝ) := by
      have h1 : u ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (Real.sqrt n) ^ 2 := by rw [h1]
        _ = n := Real.sq_sqrt hn_pos.le
    have hlog_n_le : Real.log n ≤ 4 * u := by
      rw [← hu4, Real.log_pow]; have := Real.log_le_sub_one_of_pos hu_pos; push_cast; linarith
    have hdiv_le : Real.log n / (n : ℝ) ≤ (1 / 256 : ℝ) ^ 2 := by
      have h4u3 : 4 / u ^ 3 ≤ (1 / 256 : ℝ) ^ 2 := by
        have hu3 : (64 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_ge64 3
        rw [div_le_iff₀ (by positivity)]
        calc 4 = (1 / 256 : ℝ) ^ 2 * (64 : ℝ) ^ 3 := by norm_num
          _ ≤ (1 / 256 : ℝ) ^ 2 * u ^ 3 := by gcongr
      calc Real.log n / (n : ℝ) ≤ (4 * u) / (n : ℝ) :=
            div_le_div_of_nonneg_right hlog_n_le (by positivity)
        _ = (4 * u) / u ^ 4 := by rw [hu4]
        _ = 4 / u ^ 3 := by field_simp [hu_pos.ne']
        _ ≤ (1 / 256 : ℝ) ^ 2 := h4u3
    have hsqrt_le : Real.sqrt (Real.log n / n) ≤ 1 / 256 :=
      (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq (by norm_num))
    have hlhs_lt : (3 * 20 / 4 : ℝ) * Real.sqrt (Real.log n / n) *
        (logWeight 1 ((diagVec v) 0))⁻¹ < 1 / 2 := by
      have h15 : (3 * 20 / 4 : ℝ) = 15 := by norm_num
      rw [diagVec_apply, h15]
      calc (15 : ℝ) * Real.sqrt (Real.log n / n) * (logWeight 1 v)⁻¹
          ≤ (15 : ℝ) * (1 / 256) * (logWeight 1 2)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) hw_inv_le
              (inv_nonneg.mpr (logWeight_pos 1 v).le) (by positivity)
        _ < (15 : ℝ) * (1 / 256) * 6 := by gcongr
        _ < 1 / 2 := by norm_num
    have hnorm_ge : 1 / 2 ≤ ‖trueCharFun τ n (diagVec v)‖ := by
      rw [norm_trueCharFun_gaussian 0 Q hQ_psd hn1]
      have hqd : (diagVec v).ofLp ⬝ᵥ Q.mulVec (diagVec v).ofLp = 6 * v ^ 2 := by
        rw [diagVec_quadForm_eq_covSum, covSum_def]; norm_num [Q]
      have hv_sq : v ^ 2 ≤ 4 := by nlinarith
      have hexp_ge : -(1 / 2 : ℝ) ≤ -(6 * v ^ 2 / (2 * (n : ℝ))) := by
        rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]
        nlinarith
      calc (1 / 2 : ℝ) = (-(1 / 2 : ℝ)) + 1 := by norm_num
        _ ≤ Real.exp (-(1 / 2 : ℝ)) := Real.add_one_le_exp _
        _ ≤ Real.exp (-(6 * v ^ 2 / (2 * (n : ℝ)))) := Real.exp_le_exp.mpr hexp_ge
        _ = _ := by rw [hqd]
    exact mem_largeLocusDiag_iff.mpr ⟨mem_diagonalSet_iff.mpr ⟨v, rfl⟩, hlhs_lt.trans_le hnorm_ge⟩
  have hLarge_grid : ∀ i ≤ 1, diagVec (U i) ∈ largeLocusDiag 20 1 n (trueCharFun τ n) :=
    fun i hi ↦ hLarge_Icc (U i)
      ⟨by dsimp only [U]; exact le_add_of_nonneg_of_le (Nat.cast_nonneg i) le_rfl,
        hU_mono hi le_rfl⟩
  have hbal_true : detErrorEnvelope 4 1 (U 1) ≤
      stochasticBoundTrue (20 / 2) 1 n (trueCharFun τ n) (U 1) := by
    have hU1 : U 1 = 2 := by norm_num [U]
    have hdet_lt3 : detErrorEnvelope 4 1 (U 1) < 3 := by
      rw [detErrorEnvelope_def, hU1, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hsq : (4 * Real.sqrt 2 / 2) ^ 2 < 3 ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hw_ge1 : 1 ≤ (logWeight 1 (U 1))⁻¹ :=
      one_le_inv₀ (logWeight_pos _ _) |>.mpr (logWeight_le_one zero_le_one _)
    have hφ_ge1 : 1 ≤ (‖trueCharFun τ n (diagVec (U 1))‖)⁻¹ := by
      refine one_le_inv₀ (norm_trueCharFun_pos τ n _) |>.mpr ?_
      rw [norm_trueCharFun_gaussian 0 Q hQ_psd hn1, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (div_nonneg (hQ_psd.dotProduct_mulVec_nonneg _) (by positivity))
    have hsqrt_ge : 4096 ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hlog1 : 1 ≤ Real.log n := by
        have he_lt : Real.exp 1 < (n : ℝ) :=
          (lt_trans Real.exp_one_lt_d9 (by norm_num)).trans_le hn24_real
        simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1) he_lt).le
      calc (4096 : ℝ) ^ 2 = (2 : ℝ) ^ 24 := by norm_num
        _ ≤ (n : ℝ) := hn24_real
        _ ≤ (n : ℝ) * Real.log n := le_mul_of_one_le_right hn_pos.le hlog1
    have hsto_ge : 10240 ≤ stochasticBoundTrue (20 / 2) 1 n (trueCharFun τ n) (U 1) := by
      rw [stochasticBoundTrue_def, hU1]
      have hpref : (5 / 2 : ℝ) * 4096 ≤
          (20 / 2 : ℝ) * (2 : ℝ) ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) := by
        calc (5 / 2 : ℝ) * 4096 = (20 / 2 : ℝ) * (2 : ℝ) ^ (-2 : ℤ) * 4096 := by norm_num
          _ ≤ (20 / 2 : ℝ) * (2 : ℝ) ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) := by gcongr
      calc (10240 : ℝ) = ((5 / 2 : ℝ) * 4096) * 1 * 1 := by norm_num
        _ ≤ ((20 / 2 : ℝ) * (2 : ℝ) ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n)) *
              (logWeight 1 2)⁻¹ * (‖trueCharFun τ n (diagVec 2)‖)⁻¹ := by
            gcongr
            · exact mul_nonneg (by positivity) (inv_nonneg.mpr (logWeight_pos 1 2).le)
            · rw [← hU1]; exact hw_ge1
            · rw [← hU1]; exact hφ_ge1
    exact hdet_lt3.le.trans (by linarith)
  let Ω := Fin n → EuclideanSpace ℝ (Fin 2)
  let μ : Measure Ω := Measure.pi fun _ : Fin n ↦ μ₀
  let Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2) := fun j ω ↦ ω j
  have hY_indep : iIndepFun Y μ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hY_law : ∀ j : Fin n, HasLaw (Y j) μ₀ μ := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ μ₀) j).map_eq⟩
  obtain ⟨hp1, hp2⟩ := hSpec hτ hn2 hsq_int hsq_le hY_indep hY_law (U := U) (uStart := 1) le_rfl
    (by norm_num [U]) hU_mono (bal := 1) le_rfl hLarge_grid hLarge_Icc (fun i _ ↦ hnorm_le (U i))
    hbal_true
  have h_half_le : (1 / 2 : ℝ) ≤ 1 - C_tail * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h2C_lt : (2 * C_tail) ^ 2 < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr
        ((Nat.lt_succ_self (Nat.ceil ((2 * C_tail) ^ 2))).trans_le (le_max_right (2 ^ 24) _)))
    have h2C_sqrt : 2 * C_tail ≤ Real.sqrt n := Real.le_sqrt_of_sq_le h2C_lt.le
    have hinv : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt n)⁻¹ := by
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    rw [hinv]
    have htail_le : C_tail * (Real.sqrt n)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]; linarith
    linarith
  refine ⟨4, 1, 4, 1, 1 / 2, 1, 20, τ, 1, n, 1, U, 1, hτ, by norm_num [τ, Q], by norm_num,
    one_pos, le_rfl, one_pos, hκ_cond, hn2, le_rfl, by norm_num [U], hU_mono, le_rfl,
    hLarge_grid, hLarge_Icc, (fun i _ ↦ hnorm_le (U i)), hbal_true,
    Ω, inferInstance, μ, inferInstance, Y, hY_indep, hY_law, hsq_int, hsq_le,
    h_half_le.trans hp1, h_half_le.trans hp2⟩

end Papers.arxiv_2011_12697
