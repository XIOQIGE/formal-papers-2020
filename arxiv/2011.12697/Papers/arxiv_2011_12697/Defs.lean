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

public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shared Definitions for Adaptive Lévy Covariance Estimation

Core mathematical definitions and canonical-carrier bridges for Katerina Papagiannouli,
*A Lepskiĭ-type stopping rule for the covariance estimation of multi-dimensional Lévy processes*
(`arXiv:2011.12697`).

## Main declarations

* Diagonal subsets `diagVec`, `antiDiagVec`, `diagonalSet`, `antiDiagonalSet`
  (`\label{diagonalset}`).
* Weight function `logWeight` (`\label{weight}`) and quasi-monotonicity `IsQuasiMonotoneCharFun`
  (`\label{quasimonoton}`).
* Empirical characteristic function `empiricalCharFun2D`, normalized empirical process
  `normalizedEmpiricalCharFun`, and truncated inverse characteristic function `truncatedInvCharFun`
  (`\label{truncatedest}`).
* Canonical Lévy model bridge: `covSum`, `covRowInfNorm`, `InLevyCoJumpClass` (`\label{class}`),
  `levyJumpCosIntegral`, `spectralCovEst`, `deterministicError`, `stochasticError` (`\label{st}`).
* Minimax rates `minimaxRate`, `optimalFreq`, Lepski stopping indices `lepskiStoppingIndex1`,
  `lepskiStoppingIndex2`, `HasOptimalStoppingAssumption` (`\label{ass2}`), stochastic bounds
  `stochasticBoundTrue`, `stochasticBoundEmp`, `monotoneStochasticBound`, oracle starts
  `oracleStart`, `empOracleStart`, and balancing rules `balancingFreqHeuristic`,
  `literalBalancingIndex`, `repairedBalancingIndex`.

## Source correspondence

* `EstimationAdaptiveLep.tex`: Eq. (1.1)-(1.2), Def. `\label{diagonalset}`, Eq. `\label{normcf}`,
  Def. `\label{weight}`, Assum. `\label{quasimonoton}`, Def. `\label{truncatedest}`,
  Def. `\label{class}`, Eq. `\label{biasvar}`-`\label{optimal}`, Def. `\label{def:def1}`,
  Assum. `\label{ass2}`, Def. `\label{def2}`, Eq. `\label{boundT}`-`\label{oracleU}`,
  Eq. `\label{supse}`, Def. `\label{uoracledata}`, Eq. `\label{sto}`-`\label{uhat}`.

## Formalization notes

* Minor statement discrepancies in `EstimationAdaptiveLep.tex` (e.g., Eq. `\label{normcf}` missing
  factor `n` on the expectation, Eq. `\label{uhat}` weight exponent and max/min orientation,
  joint vs. separate nonvanishing indicators in `\label{st}`) are recorded alongside both literal
  and repaired definitions here and logged in `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2011_12697

/-! ### 1. Diagonal Subsets, Weight Function, and Quasi-Monotonicity -/

/-- The diagonal vector `(U, U) ∈ ℝ²` in `EuclideanSpace ℝ (Fin 2)`. -/
def diagVec (U : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![U, U]

lemma diagVec_def (U : ℝ) :
    diagVec U = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![U, U] := by rfl

@[simp]
theorem diagVec_apply (U : ℝ) (i : Fin 2) : diagVec U i = U := by
  fin_cases i <;> rfl

/-- The anti-diagonal vector `(U, -U) ∈ ℝ²` in `EuclideanSpace ℝ (Fin 2)`. -/
def antiDiagVec (U : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![U, -U]

lemma antiDiagVec_def (U : ℝ) :
    antiDiagVec U = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![U, -U] := by rfl

@[simp]
theorem antiDiagVec_apply_zero (U : ℝ) : antiDiagVec U 0 = U := by rfl

@[simp]
theorem antiDiagVec_apply_one (U : ℝ) : antiDiagVec U 1 = -U := by rfl

/-- The diagonal subset `𝒜 := {(U, U) : U ∈ ℝ} ⊆ ℝ²` (`\label{diagonalset}`). -/
def diagonalSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range diagVec

lemma diagonalSet_def : diagonalSet = Set.range diagVec := by rfl

@[simp]
theorem mem_diagonalSet_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ diagonalSet ↔ ∃ U : ℝ, u = diagVec U := by
  simp [diagonalSet_def, eq_comm]

/-- The anti-diagonal subset `𝒜̃ := {(U, -U) : U ∈ ℝ} ⊆ ℝ²` (`\label{diagonalset}`). -/
def antiDiagonalSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range antiDiagVec

lemma antiDiagonalSet_def : antiDiagonalSet = Set.range antiDiagVec := by rfl

@[simp]
theorem mem_antiDiagonalSet_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ antiDiagonalSet ↔ ∃ U : ℝ, u = antiDiagVec U := by
  simp [antiDiagonalSet_def, eq_comm]

@[simp]
theorem inner_diagVec (U : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪diagVec U, x⟫ = U * (x 0 + x 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, diagVec_apply]
  ring

@[simp]
theorem inner_antiDiagVec (U : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪antiDiagVec U, x⟫ = U * (x 0 - x 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, antiDiagVec_apply_zero, antiDiagVec_apply_one]
  ring

/-- Logarithmic weight function `w(U) := (log (exp 1 + |U|))^(-(1/2 + δ))` (`\label{weight}`). -/
def logWeight (δ U : ℝ) : ℝ :=
  (Real.log (Real.exp 1 + |U|)) ^ (-(1 / 2 : ℝ) - δ)

lemma logWeight_def (δ U : ℝ) :
    logWeight δ U = (Real.log (Real.exp 1 + |U|)) ^ (-(1 / 2 : ℝ) - δ) := by rfl

@[simp]
theorem logWeight_neg (δ U : ℝ) : logWeight δ (-U) = logWeight δ U := by
  simp [logWeight_def]

@[simp]
theorem logWeight_zero (δ : ℝ) : logWeight δ 0 = 1 := by
  simp [logWeight_def]

/-- Lower bound `1 ≤ log (e + |U|)` for all `U : ℝ`. -/
theorem one_le_log_exp_add_abs (U : ℝ) : 1 ≤ Real.log (Real.exp 1 + |U|) := by
  have hexp : Real.exp 1 ≤ Real.exp 1 + |U| := le_add_of_nonneg_right (abs_nonneg U)
  have h1 : Real.log (Real.exp 1) ≤ Real.log (Real.exp 1 + |U|) :=
    Real.log_le_log (Real.exp_pos 1) hexp
  simpa using h1

/-- Strict positivity of `log (e + |U|)` for all `U : ℝ`. -/
theorem log_exp_add_abs_pos (U : ℝ) : 0 < Real.log (Real.exp 1 + |U|) :=
  lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_abs U)

/-- Strict positivity of the weight `logWeight δ U`. -/
theorem logWeight_pos (δ U : ℝ) : 0 < logWeight δ U :=
  Real.rpow_pos_of_pos (log_exp_add_abs_pos U) _

/-- Upper bound `logWeight δ U ≤ 1` when `0 ≤ δ`. -/
theorem logWeight_le_one {δ : ℝ} (hδ : 0 ≤ δ) (U : ℝ) : logWeight δ U ≤ 1 := by
  rw [logWeight_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_log_exp_add_abs U) (by linarith)

/-- `logWeight δ` is antitone on `[0, ∞)` when `0 ≤ δ`. -/
theorem logWeight_antitoneOn {δ : ℝ} (hδ : 0 ≤ δ) :
    AntitoneOn (logWeight δ) (Set.Ici (0 : ℝ)) := by
  intro u hu v hv huv
  rw [logWeight_def, logWeight_def]
  have hlog : Real.log (Real.exp 1 + |u|) ≤ Real.log (Real.exp 1 + |v|) := by
    refine Real.log_le_log (by positivity) ?_
    rw [abs_of_nonneg hu, abs_of_nonneg hv]
    linarith
  exact Real.rpow_le_rpow_of_nonpos (log_exp_add_abs_pos u) hlog (by linarith)

/-- Quasi-monotonicity of a characteristic function `φ` (`\label{quasimonoton}`): there exist
`g : ℝ → ℝ` non-decreasing on `(-∞, 0]` and non-increasing on `[0, ∞)` and `0 < C₁ ≤ C₂`
bounding `‖φ (U, ±U)‖` between `C₁ * g U` and `C₂ * g U`. -/
def IsQuasiMonotoneCharFun (φ : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∃ (g : ℝ → ℝ) (C₁ C₂ : ℝ),
    0 < C₁ ∧ 0 < C₂ ∧
    MonotoneOn g (Set.Iic 0) ∧ AntitoneOn g (Set.Ici 0) ∧
    (∀ U : ℝ, C₁ * g U ≤ ‖φ (diagVec U)‖ ∧ ‖φ (diagVec U)‖ ≤ C₂ * g U) ∧
    (∀ U : ℝ, C₁ * g U ≤ ‖φ (antiDiagVec U)‖ ∧ ‖φ (antiDiagVec U)‖ ≤ C₂ * g U)

lemma isQuasiMonotoneCharFun_def (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsQuasiMonotoneCharFun φ =
      (∃ (g : ℝ → ℝ) (C₁ C₂ : ℝ),
        0 < C₁ ∧ 0 < C₂ ∧
        MonotoneOn g (Set.Iic 0) ∧ AntitoneOn g (Set.Ici 0) ∧
        (∀ U : ℝ, C₁ * g U ≤ ‖φ (diagVec U)‖ ∧ ‖φ (diagVec U)‖ ≤ C₂ * g U) ∧
        (∀ U : ℝ, C₁ * g U ≤ ‖φ (antiDiagVec U)‖ ∧ ‖φ (antiDiagVec U)‖ ≤ C₂ * g U)) := by rfl

@[simp]
theorem isQuasiMonotoneCharFun_iff {φ : EuclideanSpace ℝ (Fin 2) → ℂ} :
    IsQuasiMonotoneCharFun φ ↔
      ∃ (g : ℝ → ℝ) (C₁ C₂ : ℝ),
        0 < C₁ ∧ 0 < C₂ ∧
        MonotoneOn g (Set.Iic 0) ∧ AntitoneOn g (Set.Ici 0) ∧
        (∀ U : ℝ, C₁ * g U ≤ ‖φ (diagVec U)‖ ∧ ‖φ (diagVec U)‖ ≤ C₂ * g U) ∧
        (∀ U : ℝ, C₁ * g U ≤ ‖φ (antiDiagVec U)‖ ∧ ‖φ (antiDiagVec U)‖ ≤ C₂ * g U) :=
  Iff.rfl

/-! ### 2. Empirical and Truncated Characteristic Functions -/

/-- Empirical characteristic function `φ̂_n(u) := (1/n) ∑_{j=0}^{n-1} exp(i ⟨u, Y_j⟩)` of an
`n`-sample `Y : Fin n → EuclideanSpace ℝ (Fin 2)`. -/
def empiricalCharFun2D {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (n : ℂ)⁻¹ * ∑ j : Fin n, Complex.exp ((⟪u, Y j⟫ : ℂ) * Complex.I)

lemma empiricalCharFun2D_def {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    empiricalCharFun2D Y u =
      (n : ℂ)⁻¹ * ∑ j : Fin n, Complex.exp ((⟪u, Y j⟫ : ℂ) * Complex.I) := by rfl

@[simp]
theorem empiricalCharFun2D_zero_sample (Y : Fin 0 → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) : empiricalCharFun2D Y u = 0 := by
  simp [empiricalCharFun2D_def]

@[simp]
theorem empiricalCharFun2D_zero_freq {n : ℕ} (hn : n ≠ 0)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) : empiricalCharFun2D Y 0 = 1 := by
  simp [empiricalCharFun2D_def, hn]

/-- Pointwise bound `‖empiricalCharFun2D Y u‖ ≤ 1`. -/
theorem norm_empiricalCharFun2D_le_one {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) : ‖empiricalCharFun2D Y u‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [empiricalCharFun2D_def, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ j : Fin n, Complex.exp ((⟪u, Y j⟫ : ℂ) * Complex.I)‖ ≤ (n : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ j : Fin n, ‖Complex.exp ((⟪u, Y j⟫ : ℂ) * Complex.I)‖ = 1 := fun j ↦
        Complex.norm_exp_ofReal_mul_I _
      simp [h1]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc ((n : ℝ)⁻¹) * ‖∑ j : Fin n, Complex.exp ((⟪u, Y j⟫ : ℂ) * Complex.I)‖
        ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'

/-- Normalized empirical characteristic process `C_n(u) := √n (φ̂_n(u) - φ(u))`
(with centering factor corrected from Eq. `\label{normcf}`, matching `\label{ecf}`). -/
def normalizedEmpiricalCharFun {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (u : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Real.sqrt n : ℂ) * (empiricalCharFun2D Y u - φ u)

lemma normalizedEmpiricalCharFun_def {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (u : EuclideanSpace ℝ (Fin 2)) :
    normalizedEmpiricalCharFun Y φ u =
      (Real.sqrt n : ℂ) * (empiricalCharFun2D Y u - φ u) := by rfl

/-- Weighted supremum norm `‖f‖_{L_∞(w)} := ⨆ U : ℝ, ‖f (U, U)‖ * w(U)` on the diagonal. -/
def weightedDiagSupNorm (δ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) : ℝ :=
  ⨆ U : ℝ, ‖f (diagVec U)‖ * logWeight δ U

lemma weightedDiagSupNorm_def (δ : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    weightedDiagSupNorm δ f = ⨆ U : ℝ, ‖f (diagVec U)‖ * logWeight δ U := by rfl

/-- Threshold scale `κ_n(U) := (κ / 2) * √(log n) * (w(U))⁻¹` (`\label{truncatedest}`). -/
def thresholdKappa (κ δ : ℝ) (n : ℕ) (U : ℝ) : ℝ :=
  (κ / 2) * Real.sqrt (Real.log n) * (logWeight δ U)⁻¹

lemma thresholdKappa_def (κ δ : ℝ) (n : ℕ) (U : ℝ) :
    thresholdKappa κ δ n U = (κ / 2) * Real.sqrt (Real.log n) * (logWeight δ U)⁻¹ := by rfl

/-- Nonnegativity of `thresholdKappa κ δ n U` when `0 ≤ κ`. -/
theorem thresholdKappa_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (δ : ℝ) (n : ℕ) (U : ℝ) :
    0 ≤ thresholdKappa κ δ n U := by
  rw [thresholdKappa_def]
  have hw := (logWeight_pos δ U).le
  positivity

/-- Strict positivity of `thresholdKappa κ δ n U` when `0 < κ` and `2 ≤ n`. -/
theorem thresholdKappa_pos {κ : ℝ} (hκ : 0 < κ) (δ : ℝ) {n : ℕ} (hn : 2 ≤ n) (U : ℝ) :
    0 < thresholdKappa κ δ n U := by
  rw [thresholdKappa_def]
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hw := logWeight_pos δ U
  positivity

/-- Truncated reciprocal empirical characteristic function `1 / φ̃_n(u)` from Def.
`\label{truncatedest}`, returning `(φ̂_n(u))⁻¹` when `‖φ̂_n(u)‖ ≥ κ_n(U) n^{-1/2}` and
`(κ_n(U) n^{-1/2})⁻¹` otherwise. -/
def truncatedInvCharFun (κ δ : ℝ) {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let thr := thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹
  if thr ≤ ‖empiricalCharFun2D Y u‖ then
    (empiricalCharFun2D Y u)⁻¹
  else
    ((thr : ℂ)⁻¹)

lemma truncatedInvCharFun_def (κ δ : ℝ) {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    truncatedInvCharFun κ δ Y u =
      let thr := thresholdKappa κ δ n (u 0) * (Real.sqrt n)⁻¹
      if thr ≤ ‖empiricalCharFun2D Y u‖ then (empiricalCharFun2D Y u)⁻¹ else ((thr : ℂ)⁻¹) := by
  rfl

/-- Truncated characteristic value `φ̃_n(u) := (truncatedInvCharFun κ δ Y u)⁻¹`. -/
def truncatedCharFun (κ δ : ℝ) {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (truncatedInvCharFun κ δ Y u)⁻¹

lemma truncatedCharFun_def (κ δ : ℝ) {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    truncatedCharFun κ δ Y u = (truncatedInvCharFun κ δ Y u)⁻¹ := by rfl

@[simp]
theorem inv_truncatedCharFun (κ δ : ℝ) {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    (truncatedCharFun κ δ Y u)⁻¹ = truncatedInvCharFun κ δ Y u := by
  rw [truncatedCharFun_def, inv_inv]

/-- Neumann's pointwise hard-threshold reciprocal empirical characteristic function
`1(‖φ̂_n(u)‖ ≥ n^{-1/2}) / φ̂_n(u)` (Section 2.1, Neumann 1997 Lemma 2.1). -/
def neumannTruncInvCharFun {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if (Real.sqrt n)⁻¹ ≤ ‖empiricalCharFun2D Y u‖ then (empiricalCharFun2D Y u)⁻¹ else 0

lemma neumannTruncInvCharFun_def {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    neumannTruncInvCharFun Y u =
      if (Real.sqrt n)⁻¹ ≤ ‖empiricalCharFun2D Y u‖ then (empiricalCharFun2D Y u)⁻¹ else 0 := by rfl

/-! ### 3. Statistical Model, Co-Jump Class, and Estimators -/

/-- Sum `C_sum := ∑_{i, j} C_{ij}` of all entries of a `2 × 2` covariance matrix `C`
(Section 4.1.1). -/
def covSum (C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  C 0 0 + C 0 1 + C 1 0 + C 1 1

lemma covSum_def (C : Matrix (Fin 2) (Fin 2) ℝ) :
    covSum C = C 0 0 + C 0 1 + C 1 0 + C 1 1 := by rfl

/-- Diagonal quadratic form equals `covSum C * U ^ 2`. -/
theorem diagVec_quadForm_eq_covSum (C : Matrix (Fin 2) (Fin 2) ℝ) (U : ℝ) :
    (diagVec U).ofLp ⬝ᵥ C.mulVec (diagVec U).ofLp = covSum C * U ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, diagVec_apply, covSum_def]
  ring

/-- Anti-diagonal quadratic form formula on `antiDiagVec U`. -/
theorem antiDiagVec_quadForm_eq (C : Matrix (Fin 2) (Fin 2) ℝ) (U : ℝ) :
    (antiDiagVec U).ofLp ⬝ᵥ C.mulVec (antiDiagVec U).ofLp =
      (C 0 0 - C 0 1 - C 1 0 + C 1 1) * U ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, antiDiagVec_apply_zero,
    antiDiagVec_apply_one]
  ring

/-- Polarization identity isolating `4 * C 0 1 * U ^ 2` for symmetric matrices. -/
theorem diagVec_sub_antiDiagVec_quadForm {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : C.IsSymm) (U : ℝ) :
    (diagVec U).ofLp ⬝ᵥ C.mulVec (diagVec U).ofLp -
        (antiDiagVec U).ofLp ⬝ᵥ C.mulVec (antiDiagVec U).ofLp =
      4 * C 0 1 * U ^ 2 := by
  have h10 : C 1 0 = C 0 1 := by
    simpa using hSymm.apply 0 1
  rw [diagVec_quadForm_eq_covSum, antiDiagVec_quadForm_eq, covSum_def, h10]
  ring

/-- Matrix row-sum quantity `‖C‖_∞ = max(|C¹¹ + C¹²|, |C²¹ + C²²|)` as defined in Def.
`\label{class}`. -/
def covRowInfNorm (C : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  max |C 0 0 + C 0 1| |C 1 0 + C 1 1|

lemma covRowInfNorm_def (C : Matrix (Fin 2) (Fin 2) ℝ) :
    covRowInfNorm C = max |C 0 0 + C 0 1| |C 1 0 + C 1 1| := by rfl

/-- Nonparametric class `ℒ_M^r` (`\label{class}`) on a canonical `ProbabilityTheory.LevyTriplet 2`:
`‖C‖_∞ + ∫ (1 ∧ |x₁ x₂|^{r/2}) dF(x) < M`. -/
def InLevyCoJumpClass (M r : ℝ) (τ : LevyTriplet 2) : Prop :=
  0 < M ∧ 0 ≤ r ∧ r < 2 ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)))
      τ.levyMeasure ∧
    covRowInfNorm τ.cov +
      ∫ x : EuclideanSpace ℝ (Fin 2), min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)) ∂τ.levyMeasure < M

lemma inLevyCoJumpClass_def (M r : ℝ) (τ : LevyTriplet 2) :
    InLevyCoJumpClass M r τ =
      (0 < M ∧ 0 ≤ r ∧ r < 2 ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)))
          τ.levyMeasure ∧
        covRowInfNorm τ.cov +
          ∫ x : EuclideanSpace ℝ (Fin 2),
            min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)) ∂τ.levyMeasure < M) := by
  rfl

@[simp]
theorem inLevyCoJumpClass_iff {M r : ℝ} {τ : LevyTriplet 2} :
    InLevyCoJumpClass M r τ ↔
      0 < M ∧ 0 ≤ r ∧ r < 2 ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)))
          τ.levyMeasure ∧
        covRowInfNorm τ.cov +
          ∫ x : EuclideanSpace ℝ (Fin 2), min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)) ∂τ.levyMeasure < M :=
  Iff.rfl

/-- Jump cosine integral `h(u) := 2 ∫ (1 - cos ⟨u, x⟩) dF(x)` (`\label{smalljumps}`). -/
def levyJumpCosIntegral (F : Measure (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * ∫ x : EuclideanSpace ℝ (Fin 2), (1 - Real.cos ⟪u, x⟫) ∂F

lemma levyJumpCosIntegral_def (F : Measure (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) :
    levyJumpCosIntegral F u = 2 * ∫ x : EuclideanSpace ℝ (Fin 2), (1 - Real.cos ⟪u, x⟫) ∂F := by rfl

/-- High-frequency characteristic function `φ_n(u) := charFun (levyKhintchineSemigroup τ (1/n)) u`
at time step `1 / n`. -/
def trueCharFun (τ : LevyTriplet 2) (n : ℕ) (u : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  charFun (levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal) u

lemma trueCharFun_def (τ : LevyTriplet 2) (n : ℕ) (u : EuclideanSpace ℝ (Fin 2)) :
    trueCharFun τ n u = charFun (levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal) u := by rfl

/-- Spectral covariance estimator `Ĉ^{12}_n(U)` (Section 3.1). -/
def spectralCovEst {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (U : ℝ) : ℝ :=
  let pAnti := empiricalCharFun2D Y (antiDiagVec U)
  let pDiag := empiricalCharFun2D Y (diagVec U)
  ((n : ℝ) / (2 * U ^ 2)) *
    ((if pAnti ≠ 0 then Real.log ‖pAnti‖ else 0) -
      (if pDiag ≠ 0 then Real.log ‖pDiag‖ else 0))

lemma spectralCovEst_def {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (U : ℝ) :
    spectralCovEst Y U =
      let pAnti := empiricalCharFun2D Y (antiDiagVec U)
      let pDiag := empiricalCharFun2D Y (diagVec U)
      ((n : ℝ) / (2 * U ^ 2)) *
        ((if pAnti ≠ 0 then Real.log ‖pAnti‖ else 0) -
          (if pDiag ≠ 0 then Real.log ‖pDiag‖ else 0)) := by rfl

/-- Deterministic estimation bias `D(U) := (n / (2U²)) (log |φ_n(ũ)| - log |φ_n(u)|) - C^{12}`
(`\label{errordecomposition}`). -/
def deterministicError (τ : LevyTriplet 2) (n : ℕ) (U : ℝ) : ℝ :=
  ((n : ℝ) / (2 * U ^ 2)) *
      (Real.log ‖trueCharFun τ n (antiDiagVec U)‖ -
        Real.log ‖trueCharFun τ n (diagVec U)‖) - τ.cov 0 1

lemma deterministicError_def (τ : LevyTriplet 2) (n : ℕ) (U : ℝ) :
    deterministicError τ n U =
      ((n : ℝ) / (2 * U ^ 2)) *
          (Real.log ‖trueCharFun τ n (antiDiagVec U)‖ -
            Real.log ‖trueCharFun τ n (diagVec U)‖) - τ.cov 0 1 := by rfl

/-- Stochastic error `H_n(U)` (`\label{st}`). -/
def stochasticError {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (U : ℝ) : ℝ :=
  let pAnti := empiricalCharFun2D Y (antiDiagVec U)
  let pDiag := empiricalCharFun2D Y (diagVec U)
  (-((n : ℝ) / (2 * U ^ 2))) *
    (Real.log ‖φ (antiDiagVec U) / φ (diagVec U)‖ -
      (if pAnti ≠ 0 ∧ pDiag ≠ 0 then Real.log ‖pAnti / pDiag‖ else 0))

lemma stochasticError_def {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (U : ℝ) :
    stochasticError Y φ U =
      let pAnti := empiricalCharFun2D Y (antiDiagVec U)
      let pDiag := empiricalCharFun2D Y (diagVec U)
      (-((n : ℝ) / (2 * U ^ 2))) *
        (Real.log ‖φ (antiDiagVec U) / φ (diagVec U)‖ -
          (if pAnti ≠ 0 ∧ pDiag ≠ 0 then Real.log ‖pAnti / pDiag‖ else 0)) := by rfl

/-- Minimax rate `w_n` (`\label{rates}`): `n^{-1/2}` for `r ≤ 1` and `(n log n)^{(r-2)/2}` for
`r > 1`. -/
def minimaxRate (r : ℝ) (n : ℕ) : ℝ :=
  if r ≤ 1 then (n : ℝ) ^ (-(1 / 2 : ℝ))
  else ((n : ℝ) * Real.log n) ^ ((r - 2) / 2)

lemma minimaxRate_def (r : ℝ) (n : ℕ) :
    minimaxRate r n =
      if r ≤ 1 then (n : ℝ) ^ (-(1 / 2 : ℝ)) else ((n : ℝ) * Real.log n) ^ ((r - 2) / 2) := by rfl

/-- Minimax-optimal frequency parameter `U_n` (`\label{optimal}`). -/
def optimalFreq (M r : ℝ) (n : ℕ) : ℝ :=
  if r ≤ 1 then Real.sqrt n
  else Real.sqrt ((r - 1) * (n : ℝ) * Real.log n) / Real.sqrt M

lemma optimalFreq_def (M r : ℝ) (n : ℕ) :
    optimalFreq M r n =
      if r ≤ 1 then Real.sqrt n
      else Real.sqrt ((r - 1) * (n : ℝ) * Real.log n) / Real.sqrt M := by rfl

/-! ### 4. Lepskiĭ Stopping Rule and Balancing Principle -/

/-- Classical Lepskiĭ stopping index `ĵ` (`\label{def:def1}`). -/
def lepskiStoppingIndex1 (K : ℕ) (C : ℝ) (U : ℕ → ℝ) (Chat : ℕ → ℝ) (s_n : ℝ → ℝ) : ℕ :=
  let _ := Classical.propDecidable
  let S := (Finset.range K).filter fun j ↦
    ∃ k ≤ j, |Chat (j + 1) - Chat k| ≤ C * s_n (U (j + 1))
  if h : S.Nonempty then min (S.min' h) K else K

lemma lepskiStoppingIndex1_def (K : ℕ) (C : ℝ) (U : ℕ → ℝ) (Chat : ℕ → ℝ) (s_n : ℝ → ℝ) :
    lepskiStoppingIndex1 K C U Chat s_n =
      let _ := Classical.propDecidable
      let S := (Finset.range K).filter fun j ↦
        ∃ k ≤ j, |Chat (j + 1) - Chat k| ≤ C * s_n (U (j + 1))
      if h : S.Nonempty then min (S.min' h) K else K := by rfl

/-- Optimal-rate Lepskiĭ stopping assumption (`\label{ass2}`): existence of an optimal stopping
index `j ≤ K`, constant `A > 0`, and non-decreasing rate sequence `w_n`. -/
def HasOptimalStoppingAssumption (K : ℕ) (C12 A : ℝ) (Chat : ℕ → ℝ) (w_n : ℕ → ℝ) : Prop :=
  0 < A ∧
    (∀ k, 0 < w_n k) ∧
    Monotone w_n ∧
    ∃ j ≤ K, ∀ i ∈ Finset.Icc j K, |Chat i - C12| ≤ A * w_n i

lemma hasOptimalStoppingAssumption_def (K : ℕ) (C12 A : ℝ) (Chat : ℕ → ℝ) (w_n : ℕ → ℝ) :
    HasOptimalStoppingAssumption K C12 A Chat w_n =
      (0 < A ∧ (∀ k, 0 < w_n k) ∧ Monotone w_n ∧
        ∃ j ≤ K, ∀ i ∈ Finset.Icc j K, |Chat i - C12| ≤ A * w_n i) := by rfl

@[simp]
theorem hasOptimalStoppingAssumption_iff {K : ℕ} {C12 A : ℝ} {Chat w_n : ℕ → ℝ} :
    HasOptimalStoppingAssumption K C12 A Chat w_n ↔
      0 < A ∧ (∀ k, 0 < w_n k) ∧ Monotone w_n ∧
        ∃ j ≤ K, ∀ i ∈ Finset.Icc j K, |Chat i - C12| ≤ A * w_n i := Iff.rfl

/-- Alternative Lepskiĭ stopping index `j*` (`\label{def2}`). -/
def lepskiStoppingIndex2 (K : ℕ) (A : ℝ) (Chat w_n : ℕ → ℝ) : ℕ :=
  let _ := Classical.propDecidable
  let S := (Finset.range K).filter fun j ↦
    ∀ k ∈ Finset.Icc (j + 1) K, |Chat j - Chat k| ≤ 2 * A * w_n k
  if h : S.Nonempty then min (S.min' h) K else K

lemma lepskiStoppingIndex2_def (K : ℕ) (A : ℝ) (Chat w_n : ℕ → ℝ) :
    lepskiStoppingIndex2 K A Chat w_n =
      let _ := Classical.propDecidable
      let S := (Finset.range K).filter fun j ↦
        ∀ k ∈ Finset.Icc (j + 1) K, |Chat j - Chat k| ≤ 2 * A * w_n k
      if h : S.Nonempty then min (S.min' h) K else K := by rfl

/-- Theoretical stochastic error upper bound `s_n(U)` (`\label{boundT}`). -/
def stochasticBoundTrue (C δ : ℝ) (n : ℕ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (U : ℝ) : ℝ :=
  C * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
    (‖φ (diagVec U)‖)⁻¹

lemma stochasticBoundTrue_def (C δ : ℝ) (n : ℕ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (U : ℝ) :
    stochasticBoundTrue C δ n φ U =
      C * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
        (‖φ (diagVec U)‖)⁻¹ := by rfl

/-- Data-driven stochastic error upper bound `s̃_n(U)` (`\label{boundE}`, `\label{sto}`). -/
def stochasticBoundEmp (C κ δ : ℝ) {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (U : ℝ) : ℝ :=
  2 * C * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
    (‖truncatedCharFun κ δ Y (diagVec U)‖)⁻¹

lemma stochasticBoundEmp_def (C κ δ : ℝ) {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (U : ℝ) :
    stochasticBoundEmp C κ δ Y U =
      2 * C * U ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) * (logWeight δ U)⁻¹ *
        (‖truncatedCharFun κ δ Y (diagVec U)‖)⁻¹ := by rfl

/-- Monotone hull `s_n*(u) := sup_{U_start ≤ v ≤ u} s_n(v)` (`\label{supse}`). -/
def monotoneStochasticBound (s : ℝ → ℝ) (uStart u : ℝ) : ℝ :=
  sSup (s '' Set.Icc uStart u)

lemma monotoneStochasticBound_def (s : ℝ → ℝ) (uStart u : ℝ) :
    monotoneStochasticBound s uStart u = sSup (s '' Set.Icc uStart u) := by rfl

/-- Theoretical oracle start `U_start^{oracle} := inf {U > 0 : |φ_n(U, U)| ≤ 1/2}`
(`\label{oracleU}`). -/
def oracleStart (φ : EuclideanSpace ℝ (Fin 2) → ℂ) : ℝ :=
  sInf {U : ℝ | 0 < U ∧ ‖φ (diagVec U)‖ ≤ 1 / 2}

lemma oracleStart_def (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    oracleStart φ = sInf {U : ℝ | 0 < U ∧ ‖φ (diagVec U)‖ ≤ 1 / 2} := by rfl

/-- Data-driven oracle start `Û_start^{oracle} := inf {U > 0 : |φ̂_n(U, U)| ≤ c}`
(`\label{uoracledata}`). -/
def empOracleStart {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (c : ℝ) : ℝ :=
  sInf {U : ℝ | 0 < U ∧ ‖empiricalCharFun2D Y (diagVec U)‖ ≤ c}

lemma empOracleStart_def {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    empOracleStart Y c = sInf {U : ℝ | 0 < U ∧ ‖empiricalCharFun2D Y (diagVec U)‖ ≤ c} := by rfl

/-- Deterministic error bound `d(U) := M * 2^{r/2} / U^{2-r}` (`\label{det}`). -/
def detErrorEnvelope (M r U : ℝ) : ℝ :=
  M * (2 : ℝ) ^ (r / 2) / U ^ (2 - r)

lemma detErrorEnvelope_def (M r U : ℝ) :
    detErrorEnvelope M r U = M * (2 : ℝ) ^ (r / 2) / U ^ (2 - r) := by rfl

/-- Heuristic balancing parameter `U_bal` (`\label{ubal}`). -/
def balancingFreqHeuristic (C κ M r : ℝ) (n : ℕ) : ℝ :=
  ((4 * C) / (κ * (2 : ℝ) ^ (r / 2) * M)) ^ (1 / r) * (n : ℝ) ^ (1 / r)

lemma balancingFreqHeuristic_def (C κ M r : ℝ) (n : ℕ) :
    balancingFreqHeuristic C κ M r n =
      ((4 * C) / (κ * (2 : ℝ) ^ (r / 2) * M)) ^ (1 / r) * (n : ℝ) ^ (1 / r) := by rfl

/-- Literal balancing principle grid index from Eq. `\label{uhat}` (for counterexample audit). -/
def literalBalancingIndex (K : ℕ) (C δ : ℝ) (n : ℕ) (U Chat phiTilde : ℕ → ℝ) : ℕ :=
  let _ := Classical.propDecidable
  let γ := Real.sqrt ((n : ℝ) * Real.log n)
  let S := (Finset.range (K + 1)).filter fun i ↦
    ∀ j ≤ i, |Chat j - Chat i| ≤ (8 * C * γ / (U j) ^ 2) * (logWeight δ (U j) / phiTilde j)
  if h : S.Nonempty then S.max' h else 0

lemma literalBalancingIndex_def (K : ℕ) (C δ : ℝ) (n : ℕ) (U Chat phiTilde : ℕ → ℝ) :
    literalBalancingIndex K C δ n U Chat phiTilde =
      let _ := Classical.propDecidable
      let γ := Real.sqrt ((n : ℝ) * Real.log n)
      let S := (Finset.range (K + 1)).filter fun i ↦
        ∀ j ≤ i, |Chat j - Chat i| ≤ (8 * C * γ / (U j) ^ 2) * (logWeight δ (U j) / phiTilde j)
      if h : S.Nonempty then S.max' h else 0 := by rfl

/-- Repaired balancing principle grid index: smallest grid index `i ≤ K` compatible with all
larger indices `j ∈ {i, ..., K}` under the monotone stochastic bound `s̃_n*(U_j)`
(correcting `max / j ≤ i` to `min / i ≤ j`, `(w(U_j))⁻¹`, and monotone hull). -/
def repairedBalancingIndex (K : ℕ) (Chat sTilde : ℕ → ℝ) : ℕ :=
  let _ := Classical.propDecidable
  let S := (Finset.range (K + 1)).filter fun i ↦
    ∀ j ∈ Finset.Icc i K, |Chat j - Chat i| ≤ 4 * sTilde j
  if h : S.Nonempty then S.min' h else K

lemma repairedBalancingIndex_def (K : ℕ) (Chat sTilde : ℕ → ℝ) :
    repairedBalancingIndex K Chat sTilde =
      let _ := Classical.propDecidable
      let S := (Finset.range (K + 1)).filter fun i ↦
        ∀ j ∈ Finset.Icc i K, |Chat j - Chat i| ≤ 4 * sTilde j
      if h : S.Nonempty then S.min' h else K := by rfl

end Papers.arxiv_2011_12697
