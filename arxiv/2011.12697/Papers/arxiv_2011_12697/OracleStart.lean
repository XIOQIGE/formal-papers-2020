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
public import Papers.arxiv_2011_12697.BalancingPrinciple

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Characteristic Decay Classes and Oracle Start (`\label{uoracle}`)

Formalization of quasi-monotonicity Remarks (a)-(c) (`\label{quasimonoton}`) and Section 4.1
oracle start, stochastic monotonicity, monotone hull, and data-driven oracle start for Katerina
Papagiannouli, *A Lepskiĭ-type stopping rule for the covariance estimation of multi-dimensional
Lévy processes* (`arXiv:2011.12697`), under standard Lean axioms.

## Source correspondence & errata

* `EstimationAdaptiveLep.tex`:
  * Section 2: Assumption `\label{quasimonoton}` Remarks (a)-(c) (`L244-265`). Note that a
    single envelope `g` on both `𝒜` and `𝒜̃` holds for diagonal Gaussian covariance `C¹² = 0`
    and compound Poisson triplets, whereas any Gaussian triplet with `C¹² ≠ 0` violates
    `IsQuasiMonotoneCharFun`.
  * Section 4.1: Eq. `\label{smalljumps}`, `\label{sjineq}`, Lemma `\label{uoracle}`, Lemma
    `\label{stomonoton}` (documenting typos in `L704`, `L709`, `L713` and proving both the
    explicit decay ratio and endpoint inequality), Corollary `\label{supse}` (counterexample for
    general Lévy triplets in `InLevyCoJumpClass` and positive theorem for Gaussian triplets),
    and Definition `\label{uoracledata}` / Lemma `\label{whpstochasticerror}` (counterexamples
    for `τ = 0` and compound Poisson triplets, specification `empOracleStart_spec_of_exists`,
    and repaired exponential high-probability bound via `lemma_bernstein`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2011_12697

/-! ### 1. Quasi-Monotonicity Remarks (`\label{quasimonoton}`) -/

/-- Remark (a) of `\label{quasimonoton}` (`L246-250`) for Gaussian triplets:
if `covSum Q ≤ C`, then `exp (-(C * U² / (2n))) ≤ ‖trueCharFun (gaussian b Q hQ) n (diagVec U)‖`
for all `U : ℝ`. -/
theorem remark_quasimonoton_gaussian_diag (b : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.PosSemidef) {n : ℕ} (hn : 1 ≤ n) {C : ℝ}
    (hC : covSum Q ≤ C) (U : ℝ) :
    Real.exp (-(C * U ^ 2 / (2 * (n : ℝ)))) ≤
      ‖trueCharFun (LevyTriplet.gaussian b Q hQ) n (diagVec U)‖ := by
  rw [norm_trueCharFun_gaussian b Q hQ hn (diagVec U), diagVec_quadForm_eq_covSum]
  exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (sq_nonneg U)) (by positivity)))

/-- Quasi-monotonicity (Assumption `\label{quasimonoton}`) holds for every Gaussian Lévy triplet
whose off-diagonal covariance vanishes (`Q 0 1 = 0`). -/
theorem isQuasiMonotoneCharFun_gaussian_of_cov_offDiag_zero
    (b : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.PosSemidef)
    (h01 : Q 0 1 = 0) {n : ℕ} (hn : 1 ≤ n) :
    IsQuasiMonotoneCharFun (trueCharFun (LevyTriplet.gaussian b Q hQ) n) := by
  have h10 : Q 1 0 = 0 := by simpa [h01] using hQ.isHermitian.apply 0 1
  have hcs_nn : 0 ≤ covSum Q := by
    have hnn := hQ.dotProduct_mulVec_nonneg (diagVec 1).ofLp
    rwa [star_trivial, diagVec_quadForm_eq_covSum, one_pow, mul_one] at hnn
  let g : ℝ → ℝ := fun U ↦ Real.exp (-(covSum Q * U ^ 2 / (2 * (n : ℝ))))
  have hmono : MonotoneOn g (Set.Iic 0) := fun u hu v hv huv ↦ Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by rw [abs_of_nonpos hu, abs_of_nonpos hv]; exact neg_le_neg huv)) hcs_nn)
      (by positivity)))
  have hanti : AntitoneOn g (Set.Ici 0) := fun u hu v hv huv ↦ Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by rw [abs_of_nonneg hu, abs_of_nonneg hv]; exact huv)) hcs_nn)
      (by positivity)))
  rw [isQuasiMonotoneCharFun_iff]
  refine ⟨g, 1, 1, one_pos, one_pos, hmono, hanti, fun U ↦ ?_, fun U ↦ ?_⟩
  · rw [norm_trueCharFun_gaussian b Q hQ hn, diagVec_quadForm_eq_covSum, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · rw [norm_trueCharFun_gaussian b Q hQ hn, antiDiagVec_quadForm_eq, one_mul]
    dsimp only [g]; rw [covSum_def, h01, h10]; ring_nf; exact ⟨le_rfl, le_rfl⟩

/-- Every Gaussian Lévy triplet with nonzero off-diagonal covariance (`Q 0 1 ≠ 0`) fails
`IsQuasiMonotoneCharFun`, because the diagonal and anti-diagonal moduli decay at distinct
quadratic rates. -/
theorem not_isQuasiMonotoneCharFun_gaussian_of_cov_offDiag_ne_zero
    (b : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.PosSemidef)
    (h01 : Q 0 1 ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsQuasiMonotoneCharFun (trueCharFun (LevyTriplet.gaussian b Q hQ) n) := by
  intro hqm; rw [isQuasiMonotoneCharFun_iff] at hqm
  rcases hqm with ⟨g, C₁, C₂, hC₁, hC₂, _, _, hdiag, hanti⟩
  have hratio_gen : ∀ {x y z : ℝ}, 0 < y → C₁ * z ≤ y → x ≤ C₂ * z → x / y ≤ C₂ / C₁ :=
    fun {x y z} hy hy_lo hx_hi ↦ (div_le_iff₀ hy).mpr (calc
      x ≤ C₂ * z := hx_hi
      _ ≤ C₂ * (y / C₁) := mul_le_mul_of_nonneg_left ((le_div_iff₀' hC₁).mpr hy_lo) hC₂.le
      _ = C₂ / C₁ * y := by ring)
  have hSymm : Q.IsSymm := Matrix.ext fun i j ↦ by simpa using hQ.isHermitian.apply i j
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp_bound : ∀ U : ℝ, Real.exp |2 * Q 0 1 * U ^ 2 / (n : ℝ)| ≤ C₂ / C₁ := fun U ↦ by
    have hpol := diagVec_sub_antiDiagVec_quadForm hSymm U
    have hd := norm_trueCharFun_gaussian b Q hQ hn (diagVec U)
    have ha := norm_trueCharFun_gaussian b Q hQ hn (antiDiagVec U)
    have hr1 : Real.exp (-(2 * Q 0 1 * U ^ 2 / (n : ℝ))) ≤ C₂ / C₁ := by
      have hdiv := hratio_gen (norm_trueCharFun_pos _ _ _) (hanti U).1 (hdiag U).2
      rw [hd, ha, ← Real.exp_sub] at hdiv
      refine (Real.exp_le_exp.mpr ?_).trans hdiv; field_simp [hn_pos.ne']; linarith
    have hr2 : Real.exp (2 * Q 0 1 * U ^ 2 / (n : ℝ)) ≤ C₂ / C₁ := by
      have hdiv := hratio_gen (norm_trueCharFun_pos _ _ _) (hdiag U).1 (hanti U).2
      rw [hd, ha, ← Real.exp_sub] at hdiv
      refine (Real.exp_le_exp.mpr ?_).trans hdiv; field_simp [hn_pos.ne']; linarith
    rcases le_total 0 (2 * Q 0 1 * U ^ 2 / (n : ℝ)) with hp | hn'
    · rwa [abs_of_nonneg hp]
    · rwa [abs_of_nonpos hn']
  have hpos_val : 0 < |2 * Q 0 1| / (n : ℝ) := div_pos (abs_pos.mpr (by positivity)) hn_pos
  let t : ℝ := max 0 ((Real.log (C₂ / C₁) + 1) / (|2 * Q 0 1| / (n : ℝ)))
  let U : ℝ := Real.sqrt t + 1
  have hU_sq : Real.log (C₂ / C₁) + 1 ≤ |2 * Q 0 1 * U ^ 2 / (n : ℝ)| := by
    have hsq : t ≤ U ^ 2 := (Real.sq_sqrt (le_max_left 0 _)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2)
    have h1 := mul_le_mul_of_nonneg_left ((le_max_right 0 _).trans hsq) hpos_val.le
    rw [mul_div_cancel₀ _ hpos_val.ne', div_mul_eq_mul_div] at h1
    rwa [abs_div, abs_mul, abs_of_pos hn_pos, abs_of_nonneg (sq_nonneg U)]
  have hlt : C₂ / C₁ < Real.exp (Real.log (C₂ / C₁) + 1) :=
    (Real.exp_log (div_pos hC₂ hC₁)).symm.trans_lt (Real.exp_lt_exp.mpr (lt_add_one _))
  exact absurd (hlt.trans_le ((Real.exp_le_exp.mpr hU_sq).trans (hexp_bound U))) (lt_irrefl _)

/-- Existence witness of a correlated Gaussian Lévy triplet failing `IsQuasiMonotoneCharFun`. -/
theorem exists_gaussian_not_isQuasiMonotoneCharFun :
    ∃ (b : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.PosSemidef) (n : ℕ),
      1 ≤ n ∧ ¬ IsQuasiMonotoneCharFun (trueCharFun (LevyTriplet.gaussian b Q hQ) n) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  have hQ : Q.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Q], fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Q,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  exact ⟨0, Q, hQ, 1, le_rfl,
    not_isQuasiMonotoneCharFun_gaussian_of_cov_offDiag_ne_zero 0 Q hQ (by simp [Q]) le_rfl⟩

/-- Remark (b) of `\label{quasimonoton}` (`L252-257`): symmetric exponential decay bounds on both
`𝒜` and `𝒜̃` imply `IsQuasiMonotoneCharFun`. -/
theorem isQuasiMonotoneCharFun_of_exp_decay {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {a C₁ C₂ : ℝ} {n : ℕ} (ha : 0 ≤ a) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hdiag : ∀ U : ℝ, C₁ * Real.exp (-a * |U| / (n : ℝ)) ≤ ‖φ (diagVec U)‖ ∧
      ‖φ (diagVec U)‖ ≤ C₂ * Real.exp (-a * |U| / (n : ℝ)))
    (hanti : ∀ U : ℝ, C₁ * Real.exp (-a * |U| / (n : ℝ)) ≤ ‖φ (antiDiagVec U)‖ ∧
      ‖φ (antiDiagVec U)‖ ≤ C₂ * Real.exp (-a * |U| / (n : ℝ))) :
    IsQuasiMonotoneCharFun φ := by
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let g : ℝ → ℝ := fun U ↦ Real.exp (-a * |U| / (n : ℝ))
  have hmono : MonotoneOn g (Set.Iic 0) := fun u hu v hv huv ↦ Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by
      rw [neg_mul, neg_mul, abs_of_nonpos hu, abs_of_nonpos hv]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (neg_le_neg huv) ha)) hn_nn)
  have hanti_g : AntitoneOn g (Set.Ici 0) := fun u hu v hv huv ↦ Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by
      rw [neg_mul, neg_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      exact neg_le_neg (mul_le_mul_of_nonneg_left huv ha)) hn_nn)
  rw [isQuasiMonotoneCharFun_iff]
  exact ⟨g, C₁, C₂, hC₁, hC₂, hmono, hanti_g, hdiag, hanti⟩

/-- Remark (c) of `\label{quasimonoton}` (`L259-264`): symmetric polynomial decay bounds on both
`𝒜` and `𝒜̃` imply `IsQuasiMonotoneCharFun`. -/
theorem isQuasiMonotoneCharFun_of_poly_decay {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {β C₁ C₂ : ℝ} {n : ℕ} (hβ : 0 ≤ β) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hdiag : ∀ U : ℝ, C₁ * (1 + |U|) ^ (-β / (n : ℝ)) ≤ ‖φ (diagVec U)‖ ∧
      ‖φ (diagVec U)‖ ≤ C₂ * (1 + |U|) ^ (-β / (n : ℝ)))
    (hanti : ∀ U : ℝ, C₁ * (1 + |U|) ^ (-β / (n : ℝ)) ≤ ‖φ (antiDiagVec U)‖ ∧
      ‖φ (antiDiagVec U)‖ ≤ C₂ * (1 + |U|) ^ (-β / (n : ℝ))) :
    IsQuasiMonotoneCharFun φ := by
  have h_exp : -β / (n : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (by positivity)
  let g : ℝ → ℝ := fun U ↦ (1 + |U|) ^ (-β / (n : ℝ))
  rw [isQuasiMonotoneCharFun_iff]
  exact ⟨g, C₁, C₂, hC₁, hC₂,
    fun u hu v hv huv ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
      (by rw [abs_of_nonpos hu, abs_of_nonpos hv]; linarith) h_exp,
    fun u hu v hv huv ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
      (by rw [abs_of_nonneg hu, abs_of_nonneg hv]; linarith) h_exp,
    hdiag, hanti⟩

/-- Every compound Poisson Lévy triplet satisfies `IsQuasiMonotoneCharFun` unconditionally (via a
constant envelope `g ≡ 1`, complementing Remark (c)). -/
theorem isQuasiMonotoneCharFun_compoundPoisson (ν : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure ν] (h0 : ν {0} = 0) {n : ℕ} (hn : 1 ≤ n) :
    IsQuasiMonotoneCharFun (trueCharFun (LevyTriplet.compoundPoisson ν h0) n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound : ∀ u : EuclideanSpace ℝ (Fin 2),
      Real.exp (-(2 * ν.real Set.univ / (n : ℝ))) ≤
        ‖trueCharFun (LevyTriplet.compoundPoisson ν h0) n u‖ ∧
      ‖trueCharFun (LevyTriplet.compoundPoisson ν h0) n u‖ ≤ 1 := fun u ↦ by
    rw [norm_trueCharFun_eq_exp_cov_jump _ hn u, LevyTriplet.compoundPoisson_cov,
      LevyTriplet.compoundPoisson_levyMeasure, Matrix.zero_mulVec, dotProduct_zero, zero_add]
    have hbd : levyJumpCosIntegral ν u ≤ 4 * ν.real Set.univ := by
      rw [levyJumpCosIntegral_def]
      have h1 := integral_mono (integrable_one_sub_cos_of_isLevyMeasure
        (isLevyMeasure_of_isFiniteMeasure h0) u) (integrable_const (2 : ℝ))
        fun x ↦ by linarith [Real.neg_one_le_cos ⟪u, x⟫]
      rw [integral_const, smul_eq_mul, mul_comm] at h1; linarith
    have hdiv : levyJumpCosIntegral ν u / (2 * (n : ℝ)) ≤ 2 * ν.real Set.univ / (n : ℝ) := by
      rw [show 2 * ν.real Set.univ / (n : ℝ) = (4 * ν.real Set.univ) / (2 * (n : ℝ)) by
        field_simp [hn_pos.ne']; ring]
      exact div_le_div_of_nonneg_right hbd (by positivity)
    have hnn : 0 ≤ levyJumpCosIntegral ν u := by
      rw [levyJumpCosIntegral_def]
      exact mul_nonneg zero_le_two (integral_nonneg fun x ↦ sub_nonneg.mpr (Real.cos_le_one _))
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg hdiv),
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hnn (by positivity)))⟩
  rw [isQuasiMonotoneCharFun_iff]
  refine ⟨fun _ ↦ 1, Real.exp (-(2 * ν.real Set.univ / (n : ℝ))), 1, Real.exp_pos _, one_pos,
    fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
    fun U ↦ by simpa only [mul_one] using hbound (diagVec U),
    fun U ↦ by simpa only [mul_one] using hbound (antiDiagVec U)⟩

/-! ### 2. Jump Integral Bound and Oracle Start (`\label{smalljumps}`, `\label{uoracle}`) -/

/-- Constant `K_F := 4 ∫_{‖x‖ ≤ 1} ‖x‖² dF + 4 F({1 < ‖x‖})` bounding `h(diagVec U)` on
`1 ≤ |U|` (`\label{smalljumps}`). -/
def jumpCosBoundConst (F : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  4 * (∫ x in {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1}, ‖x‖ ^ 2 ∂F) +
    4 * F.real {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖}

lemma jumpCosBoundConst_def (F : Measure (EuclideanSpace ℝ (Fin 2))) :
    jumpCosBoundConst F =
      4 * (∫ x in {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1}, ‖x‖ ^ 2 ∂F) +
        4 * F.real {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖} := by rfl

theorem jumpCosBoundConst_nonneg (F : Measure (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ jumpCosBoundConst F := by
  rw [jumpCosBoundConst_def]
  exact add_nonneg (mul_nonneg zero_le_four (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg zero_le_four measureReal_nonneg)

private lemma one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2); have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2; linarith
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
  linarith

/-- Uniform quadratic bound on the jump cosine integral (`\label{smalljumps}`, `\label{sjineq}`):
on the closed unit ball `‖x‖ ≤ 1` vs complement `1 < ‖x‖`, for all `U : ℝ` we have
`0 ≤ levyJumpCosIntegral F (diagVec U)` and
`levyJumpCosIntegral F (diagVec U) ≤ 4 * (∫_{‖x‖ ≤ 1} ‖x‖² dF) * U² + 4 * F.real {1 < ‖x‖}`,
hence `levyJumpCosIntegral F (diagVec U) ≤ jumpCosBoundConst F * U²` whenever `1 ≤ |U|`. -/
theorem levyJumpCosIntegral_diagVec_le_add {F : Measure (EuclideanSpace ℝ (Fin 2))}
    (hF : IsLevyMeasure F) (U : ℝ) :
    0 ≤ levyJumpCosIntegral F (diagVec U) ∧
      levyJumpCosIntegral F (diagVec U) ≤
        4 * (∫ x in {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1}, ‖x‖ ^ 2 ∂F) * U ^ 2 +
          4 * F.real {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖} := by
  have hint := integrable_one_sub_cos_of_isLevyMeasure hF (diagVec U)
  have hnn : 0 ≤ levyJumpCosIntegral F (diagVec U) := by
    rw [levyJumpCosIntegral_def]
    exact mul_nonneg zero_le_two (integral_nonneg fun x ↦ sub_nonneg.mpr (Real.cos_le_one _))
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ≤ 1}
  let Bc : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < ‖x‖}
  have hB_meas : MeasurableSet B := (isClosed_le continuous_norm continuous_const).measurableSet
  have hBc_eq : Bᶜ = Bc := by ext x; simp [B, Bc, not_le]
  have hsplit := integral_add_compl hB_meas hint
  rw [hBc_eq] at hsplit
  have hint_B : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) B F :=
    (hF.integrable_min_one_norm_sq.integrableOn (s := B)).congr_fun
      (fun x hx ↦ min_eq_right (by have : ‖x‖ ≤ 1 := hx; nlinarith [norm_nonneg x])) hB_meas
  have hfin_Bc : IsFiniteMeasure (F.restrict Bc) := ⟨by
    have hlt := (hF.isFiniteMeasure_restrict_norm_ge (ε := 1) zero_lt_one).measure_univ_lt_top
    rw [Measure.restrict_apply_univ] at hlt ⊢
    exact (measure_mono fun x hx ↦ (hx : 1 < ‖x‖).le).trans_lt hlt⟩
  have hdiag_norm : ‖diagVec U‖ ^ 2 = 2 * U ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, diagVec_apply]; ring
  have hB_bd : ∫ x in B, (1 - Real.cos ⟪diagVec U, x⟫) ∂F ≤
      2 * (∫ x in B, ‖x‖ ^ 2 ∂F) * U ^ 2 := by
    have hmono := setIntegral_mono_on hint.integrableOn (hint_B.const_mul (U ^ 2)) hB_meas
      fun x _ ↦ by
        have h1 := one_sub_cos_le_sq_div_two ⟪diagVec U, x⟫
        have hcs : ⟪diagVec U, x⟫ ^ 2 ≤ (‖diagVec U‖ * ‖x‖) ^ 2 := by
          rw [← sq_abs ⟪diagVec U, x⟫]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        rw [mul_pow, hdiag_norm] at hcs; linarith
    rw [integral_const_mul] at hmono
    have h_nn : 0 ≤ ∫ x in B, ‖x‖ ^ 2 ∂F := setIntegral_nonneg hB_meas fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg U]
  have hBc_bd : ∫ x in Bc, (1 - Real.cos ⟪diagVec U, x⟫) ∂F ≤ 2 * F.real Bc := by
    have hfin_u : F Bc < ⊤ := by
      rw [← Measure.restrict_apply_univ Bc]; exact measure_lt_top (F.restrict Bc) Set.univ
    have hmono := setIntegral_mono_on hint.integrableOn
      (integrableOn_const (C := (2 : ℝ)) (hs := hfin_u.ne))
      (hBc_eq ▸ hB_meas.compl) fun x _ ↦ by linarith [Real.neg_one_le_cos ⟪diagVec U, x⟫]
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at hmono
  refine ⟨hnn, ?_⟩; rw [levyJumpCosIntegral_def, ← hsplit]; linarith

/-- Quadratic bound `0 ≤ levyJumpCosIntegral F (diagVec U) ≤ jumpCosBoundConst F * U²` for
`1 ≤ |U|` (`\label{smalljumps}`, `\label{sjineq}`). -/
theorem levyJumpCosIntegral_diagVec_le {F : Measure (EuclideanSpace ℝ (Fin 2))}
    (hF : IsLevyMeasure F) {U : ℝ} (hU : 1 ≤ |U|) :
    0 ≤ levyJumpCosIntegral F (diagVec U) ∧
      levyJumpCosIntegral F (diagVec U) ≤ jumpCosBoundConst F * U ^ 2 := by
  obtain ⟨hnn, hbd⟩ := levyJumpCosIntegral_diagVec_le_add hF U
  have hU2 : 1 ≤ U ^ 2 := by rw [← sq_abs]; nlinarith
  have hr : 0 ≤ F.real {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖} := measureReal_nonneg
  rw [jumpCosBoundConst_def]; exact ⟨hnn, by nlinarith⟩

private lemma continuous_diagVec : Continuous diagVec := by
  rw [show diagVec = fun U : ℝ ↦ WithLp.toLp 2 (![U, U] : Fin 2 → ℝ) from funext diagVec_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> exact continuous_id)

private lemma continuous_oracleStart_eq {f : ℝ → ℝ} (hf_cont : Continuous f) (hf0 : f 0 = 1)
    {c : ℝ} (hc1 : c < 1) (hex : ∃ U₀ > 0, f U₀ ≤ c) :
    0 < sInf {U : ℝ | 0 < U ∧ f U ≤ c} ∧ f (sInf {U : ℝ | 0 < U ∧ f U ≤ c}) = c := by
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0)) (1 - c) (sub_pos.mpr hc1)
  have hε_gt : ∀ u, |u| < ε → c < f u := fun u hu ↦ by
    have hd := hε (by simpa [Real.dist_eq] using hu)
    rw [Real.dist_eq, hf0] at hd; linarith [(abs_lt.mp hd).1]
  let S : Set ℝ := {U : ℝ | 0 < U ∧ f U ≤ c}
  obtain ⟨U₀, hU₀_pos, hU₀_le⟩ := hex
  have hS_ge : ∀ U ∈ S, ε ≤ U := fun U ⟨hU0, hUf⟩ ↦ by
    by_contra! hlt; exact absurd hUf (not_le.mpr (hε_gt U (by rwa [abs_of_pos hU0])))
  have hS_closed : IsClosed S := by
    rw [show S = {U : ℝ | ε ≤ U ∧ f U ≤ c} from Set.ext fun U ↦
      ⟨fun hU ↦ ⟨hS_ge U hU, hU.2⟩, fun ⟨hUε, hUf⟩ ↦ ⟨lt_of_lt_of_le hε_pos hUε, hUf⟩⟩]
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_le hf_cont continuous_const)
  have hS_bdd : BddBelow S := ⟨ε, fun U hU ↦ hS_ge U hU⟩
  have hmem : sInf S ∈ S := hS_closed.csInf_mem ⟨U₀, hU₀_pos, hU₀_le⟩ hS_bdd
  have hge : c ≤ f (sInf S) := by
    refine ge_of_tendsto
      (hf_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (sInf S)))) ?_
    filter_upwards [Ioo_mem_nhdsLT hmem.1] with u hu
    exact (not_le.mp fun hle ↦ absurd (csInf_le hS_bdd ⟨hu.1, hle⟩) (not_le.mpr hu.2)).le
  exact ⟨hmem.1, le_antisymm hmem.2 hge⟩

private lemma norm_trueCharFun_diagVec_le_of_pos {τ : LevyTriplet 2} (hc : 0 < covSum τ.cov)
    {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let U₀ := Real.sqrt (2 * Real.log (1 / c) / covSum τ.cov) * Real.sqrt n
    0 < U₀ ∧ ‖trueCharFun τ n (diagVec U₀)‖ ≤ c := by
  intro U₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : 0 < Real.log (1 / c) := Real.log_pos ((one_lt_div hc0).mpr hc1)
  refine ⟨by dsimp only [U₀]; positivity, ?_⟩
  rw [norm_trueCharFun_diagVec τ hn U₀]
  have hsq : U₀ ^ 2 = (2 * Real.log (1 / c) / covSum τ.cov) * (n : ℝ) := by
    dsimp only [U₀]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
  have hjump_nn := (levyJumpCosIntegral_diagVec_le_add τ.isLevyMeasure U₀).1
  have hle : Real.log (1 / c) ≤ (covSum τ.cov * U₀ ^ 2 +
      levyJumpCosIntegral τ.levyMeasure (diagVec U₀)) / (2 * (n : ℝ)) := by
    rw [add_div, show covSum τ.cov * U₀ ^ 2 / (2 * (n : ℝ)) = Real.log (1 / c) by
      rw [hsq]; field_simp [hc.ne', hn_pos.ne']]
    linarith [div_nonneg hjump_nn (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
  calc Real.exp (-((covSum τ.cov * U₀ ^ 2 + levyJumpCosIntegral τ.levyMeasure (diagVec U₀)) /
        (2 * (n : ℝ))))
      ≤ Real.exp (-Real.log (1 / c)) := Real.exp_le_exp.mpr (neg_le_neg hle)
    _ = c := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hc0), one_div, inv_inv]

/-- At `U = oracleStart (trueCharFun τ n)` (`0 < covSum τ.cov`, `1 ≤ n`), `‖φ_n(U, U)‖ = 1/2`. -/
theorem norm_trueCharFun_diagVec_at_oracleStart_eq_half {τ : LevyTriplet 2}
    (hc : 0 < covSum τ.cov) {n : ℕ} (hn : 1 ≤ n) :
    0 < oracleStart (trueCharFun τ n) ∧
      ‖trueCharFun τ n (diagVec (oracleStart (trueCharFun τ n)))‖ = 1 / 2 := by
  have hf0 : ‖trueCharFun τ n (diagVec 0)‖ = 1 := by
    have : diagVec 0 = 0 := by ext i; simp
    simp [this, trueCharFun_def]
  obtain ⟨hU₀_pos, hU₀_le⟩ :=
    norm_trueCharFun_diagVec_le_of_pos hc hn (c := 1 / 2) (by norm_num) (by norm_num)
  exact (oracleStart_def (trueCharFun τ n)).symm ▸ continuous_oracleStart_eq
    ((continuous_trueCharFun τ n).comp continuous_diagVec).norm hf0 (by norm_num)
    ⟨_, hU₀_pos, hU₀_le⟩

/-- Interval localization of `oracleStart (trueCharFun τ n)` (`\label{uoracle}`, `L647-686`):
for `0 < covSum τ.cov` and `K := jumpCosBoundConst τ.levyMeasure`, for all large `n` we have
`1 ≤ L ≤ oracleStart (trueCharFun τ n) ≤ R` where
`L = √(2 log 2 / (covSum τ.cov + K)) * √n` and `R = √(2 log 2 / covSum τ.cov) * √n`. -/
theorem oracleStart_mem_interval {τ : LevyTriplet 2} (hc : 0 < covSum τ.cov) :
    let K := jumpCosBoundConst τ.levyMeasure
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n →
      let L := Real.sqrt (2 * Real.log 2 / (covSum τ.cov + K)) * Real.sqrt n
      let R := Real.sqrt (2 * Real.log 2 / covSum τ.cov) * Real.sqrt n
      1 ≤ L ∧ L ≤ oracleStart (trueCharFun τ n) ∧ oracleStart (trueCharFun τ n) ≤ R := by
  intro K
  have hK_nn : 0 ≤ K := jumpCosBoundConst_nonneg τ.levyMeasure
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcK : 0 < covSum τ.cov + K := by positivity
  refine ⟨max 2 (Nat.ceil ((covSum τ.cov + K) / (2 * Real.log 2)) + 1),
    le_max_left _ _, fun {n} hn ↦ ?_⟩
  dsimp only
  let L := Real.sqrt (2 * Real.log 2 / (covSum τ.cov + K)) * Real.sqrt n
  let R := Real.sqrt (2 * Real.log 2 / covSum τ.cov) * Real.sqrt n
  have hn1 : 1 ≤ n := by have := le_trans (le_max_left _ _) hn; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hcK_lt : covSum τ.cov + K < 2 * (n : ℝ) * Real.log 2 := by
    have hgt := Nat.lt_of_ceil_lt
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right 2 _) hn))
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hgt]
  have hL_ge1 : 1 ≤ L := by
    dsimp only [L]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.log 2 / (covSum τ.cov + K)),
      div_mul_eq_mul_div]
    exact Real.one_le_sqrt.mpr ((one_le_div hcK).mpr (by linarith))
  obtain ⟨hR_pos, hR_bd⟩ :=
    norm_trueCharFun_diagVec_le_of_pos hc hn1 (c := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num] at hR_pos hR_bd
  have hR_ge : oracleStart (trueCharFun τ n) ≤ R := by
    rw [oracleStart_def]; exact csInf_le ⟨0, fun _ hU ↦ hU.1.le⟩ ⟨hR_pos, hR_bd⟩
  have hL_le : L ≤ oracleStart (trueCharFun τ n) := by
    rw [oracleStart_def]
    refine le_csInf ⟨R, hR_pos, hR_bd⟩ fun U ⟨hU0, hUbd⟩ ↦ ?_
    have hU_ge1 : 1 ≤ U := by
      by_contra! hUlt
      have hU2 : U ^ 2 ≤ 1 := by nlinarith
      have hjump_bd := (levyJumpCosIntegral_diagVec_le_add τ.isLevyMeasure U).2
      have h_nn :
          0 ≤ ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1}, ‖x‖ ^ 2 ∂τ.levyMeasure :=
        setIntegral_nonneg (isClosed_le continuous_norm continuous_const).measurableSet
          fun _ _ ↦ sq_nonneg _
      have hsum_lt : covSum τ.cov * U ^ 2 + levyJumpCosIntegral τ.levyMeasure (diagVec U) <
          Real.log 2 * (2 * (n : ℝ)) := by
        have : covSum τ.cov * U ^ 2 ≤ covSum τ.cov := by nlinarith
        have : levyJumpCosIntegral τ.levyMeasure (diagVec U) ≤ K := by
          dsimp only [K]; rw [jumpCosBoundConst_def]; nlinarith
        linarith
      have hgt_half : 1 / 2 < ‖trueCharFun τ n (diagVec U)‖ := by
        rw [norm_trueCharFun_diagVec τ hn1 U, show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log two_pos]; norm_num, Real.exp_lt_exp]
        linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mpr hsum_lt]
      linarith
    have hjump_u := (levyJumpCosIntegral_diagVec_le τ.isLevyMeasure (by rwa [abs_of_pos hU0])).2
    have h1 : ‖trueCharFun τ n (diagVec U)‖ ≤ Real.exp (-Real.log 2) := by
      simpa [Real.exp_neg, Real.exp_log two_pos] using hUbd
    rw [norm_trueCharFun_diagVec τ hn1 U, Real.exp_le_exp] at h1
    have hlog_le : Real.log 2 ≤ (covSum τ.cov + K) * U ^ 2 / (2 * (n : ℝ)) :=
      (neg_le_neg_iff.mp h1).trans (div_le_div_of_nonneg_right (by linarith)
        (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)))
    have hL2_le : L ^ 2 ≤ U ^ 2 := by
      rw [show L ^ 2 = (2 * Real.log 2 / (covSum τ.cov + K)) * (n : ℝ) by
        dsimp only [L]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le],
        div_mul_eq_mul_div, div_le_iff₀ hcK]
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp hlog_le]
    nlinarith [show 0 ≤ L by dsimp only [L]; positivity]
  exact ⟨hL_ge1, hL_le, hR_ge⟩

/-- Ordering `oracleStart (trueCharFun τ n) < optimalFreq M r n` for `1 < r`, `0 < M`,
`0 < covSum τ.cov`, and all sufficiently large `n` (`\label{uoracle}`). -/
theorem oracleStart_lt_optimalFreq {τ : LevyTriplet 2} (hc : 0 < covSum τ.cov)
    {M r : ℝ} (hM : 0 < M) (hr1 : 1 < r) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n →
      1 ≤ oracleStart (trueCharFun τ n) ∧
        oracleStart (trueCharFun τ n) < optimalFreq M r n := by
  obtain ⟨N₁, hN₁_ge, hI⟩ := oracleStart_mem_interval hc
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr1
  let c₀ : ℝ := 2 * M * Real.log 2 / (covSum τ.cov * (r - 1))
  refine ⟨max N₁ (Nat.ceil (Real.exp c₀) + 1), le_trans hN₁_ge (le_max_left _ _), fun {n} hn ↦ ?_⟩
  obtain ⟨hL1, hL_le, hR_le⟩ := hI (le_trans (le_max_left _ _) hn)
  have hn2 : 2 ≤ n := le_trans hN₁_ge (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_gt : c₀ < Real.log n := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos c₀)
      (Nat.lt_of_ceil_lt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right N₁ _) hn)))
  have hopt_eq : optimalFreq M r n = Real.sqrt ((r - 1) * Real.log n / M) * Real.sqrt n := by
    rw [optimalFreq_def, ite_eq_right (fun h ↦ absurd h (not_le.mpr hr1))]
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [show (r - 1) * (n : ℝ) * Real.log n = ((r - 1) * Real.log n) * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]; ring
  have hR_lt : Real.sqrt (2 * Real.log 2 / covSum τ.cov) * Real.sqrt n <
      Real.sqrt ((r - 1) * Real.log n / M) * Real.sqrt n := by
    refine mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by positivity) ?_)
      (Real.sqrt_pos.mpr hn_pos)
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < covSum τ.cov * (r - 1))).mp hlog_gt
    rw [div_lt_div_iff₀ hc hM]; linarith
  exact ⟨hL1.trans hL_le, hR_le.trans_lt (hR_lt.trans_eq hopt_eq.symm)⟩

/-! ### 3. Stochastic Monotonicity and Monotone Hull (`\label{stomonoton}`, `\label{supse}`) -/

private lemma log_mul_rpow_neg_le_one {C₀ α : ℝ} (hC₀ : 0 ≤ C₀) (hα : 0 < α) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n → C₀ * Real.log n * (n : ℝ) ^ (-α) ≤ 1 := by
  let β : ℝ := α / 2; have hβ : 0 < β := half_pos hα
  let B : ℝ := max 1 (C₀ / β); have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 3 (Nat.ceil (B ^ (1 / β)) + 1), le_max_left _ _, fun {n} hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hB_le : B ≤ (n : ℝ) ^ β := by
    have h1 := Real.rpow_le_rpow (by positivity) (Nat.lt_of_ceil_lt
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right 3 _) hn))).le hβ.le
    rwa [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hβ.ne', Real.rpow_one] at h1
  have hlog_le : Real.log n ≤ (n : ℝ) ^ β / β := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos β)
    rw [Real.log_rpow hn_pos] at h1; exact (le_div_iff₀' hβ).mpr (by linarith)
  have hmul : C₀ * Real.log n ≤ (n : ℝ) ^ β * (n : ℝ) ^ β := calc
    C₀ * Real.log n ≤ (C₀ / β) * (n : ℝ) ^ β :=
      (mul_le_mul_of_nonneg_left hlog_le hC₀).trans_eq (by ring)
    _ ≤ (n : ℝ) ^ β * (n : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right ((le_max_right 1 _).trans hB_le) (by positivity)
  exact (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hn_pos.le _)).trans_eq
    (by rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      show β + β + -α = 0 by dsimp only [β]; ring, Real.rpow_zero])

private lemma oracleStart_inv_sq_le {τ : LevyTriplet 2}
    (hcK : 0 < covSum τ.cov + jumpCosBoundConst τ.levyMeasure) {M r : ℝ} (hM : 0 < M)
    (hr1 : 1 < r) {n : ℕ} (hn_gt1 : 1 < n)
    (hL_le : Real.sqrt (2 * Real.log 2 / (covSum τ.cov + jumpCosBoundConst τ.levyMeasure)) *
      Real.sqrt n ≤ oracleStart (trueCharFun τ n)) :
    (oracleStart (trueCharFun τ n)) ^ (-2 : ℤ) ≤
      (((r - 1) * (covSum τ.cov + jumpCosBoundConst τ.levyMeasure) / (M * Real.log 2) / 2) *
        Real.log n) * (optimalFreq M r n) ^ (-2 : ℤ) := by
  have hlog2 := Real.log_pos one_lt_two; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos := Real.log_pos (by exact_mod_cast hn_gt1 : (1 : ℝ) < n)
  have hr_sub := sub_pos.mpr hr1
  have huOpt_sq : (optimalFreq M r n) ^ 2 = (r - 1) * (n : ℝ) * Real.log n / M := by
    rw [optimalFreq_def, ite_eq_right (fun h ↦ absurd h (not_le.mpr hr1)),
      div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hM.le]
  let L := Real.sqrt (2 * Real.log 2 / (covSum τ.cov + jumpCosBoundConst τ.levyMeasure)) *
    Real.sqrt n
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  simp only [zpow_neg, zpow_ofNat]
  refine (inv_anti₀ (pow_pos hL_pos 2) (pow_le_pow_left₀ hL_pos.le hL_le 2)).trans_eq ?_
  rw [show L ^ 2 = (2 * Real.log 2 / (covSum τ.cov + jumpCosBoundConst τ.levyMeasure)) *
      (n : ℝ) by dsimp only [L]; rw [mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hn_pos.le],
    huOpt_sq]
  field_simp [hcK.ne', hM.ne', hlog2.ne', hn_pos.ne', hr_sub.ne', hlog_pos.ne']

/-- Asymptotic monotonicity comparison `s_n(oracleStart) ≤ s_n(optimalFreq)`
(`\label{stomonoton}`, `L688-728`). Source `EstimationAdaptiveLep.tex` contains three
algebra/sign typos in the proof: `L704` writes `(U_n / U_start)² ≤ 1` and
`w(U_n) / w(U_start) > 1` (both inequalities are reversed since `U_start < U_n` and `w` is
decreasing), `L709` inserts a spurious factor `C_sum` in front of `h(U_start) - h(U_n)`, and
`L713` writes `C_sum K` for `C_sum + K`. Using `‖φ_n(U_start)‖ = 1 / 2` and `0 ≤ h(U_n)`, we
prove both the sharp `O(log n * n^{-α})` ratio bound, the `(log n)^{3/2 + δ} * n^{-α}` form,
and `s_n(U_start) ≤ s_n(U_n)` for large `n`. -/
theorem lemma_stomonoton {τ : LevyTriplet 2} (hc : 0 < covSum τ.cov) {M r C δ : ℝ}
    (hM : 0 < M) (hr1 : 1 < r) (hC : 0 < C) (hδ : 0 < δ) :
    let K := jumpCosBoundConst τ.levyMeasure
    let C₀ := (r - 1) * (covSum τ.cov + K) / (M * Real.log 2)
    let α := covSum τ.cov * (r - 1) / (2 * M)
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n →
      let φ := trueCharFun τ n
      let uStart := oracleStart φ
      let uOpt := optimalFreq M r n
      uStart < uOpt ∧
      stochasticBoundTrue C δ n φ uStart ≤
        C₀ * Real.log n * (n : ℝ) ^ (-α) * stochasticBoundTrue C δ n φ uOpt ∧
      stochasticBoundTrue C δ n φ uStart ≤
        C₀ * (Real.log n) ^ ((3 / 2 : ℝ) + δ) * (n : ℝ) ^ (-α) *
          stochasticBoundTrue C δ n φ uOpt ∧
      stochasticBoundTrue C δ n φ uStart ≤ stochasticBoundTrue C δ n φ uOpt := by
  intro K C₀ α
  obtain ⟨N₁, _, hI⟩ := oracleStart_mem_interval hc
  obtain ⟨N₂, _, hlt_opt⟩ := oracleStart_lt_optimalFreq hc hM hr1
  have hK_nn := jumpCosBoundConst_nonneg τ.levyMeasure; have hlog2 := Real.log_pos one_lt_two
  have hcK : 0 < covSum τ.cov + K := by positivity
  have hr_sub := sub_pos.mpr hr1
  obtain ⟨N₃, hN₃_ge, hdecay⟩ := log_mul_rpow_neg_le_one (C₀ := C₀) (α := α)
    (by dsimp only [C₀]; positivity) (by dsimp only [α]; positivity)
  refine ⟨max (max N₁ N₂) N₃, le_trans hN₃_ge (le_max_right _ _), fun {n} hn ↦ ?_⟩
  dsimp only
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge3 : 3 ≤ n := le_trans hN₃_ge hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, hL_le, _⟩ := hI (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  obtain ⟨huStart_ge1, huStart_lt⟩ := hlt_opt (le_trans (le_trans (le_max_right _ _)
    (le_max_left _ _)) hn)
  have huStart_pos : 0 < oracleStart (trueCharFun τ n) := lt_of_lt_of_le zero_lt_one huStart_ge1
  have huOpt_pos : 0 < optimalFreq M r n := huStart_pos.trans huStart_lt
  let φ := trueCharFun τ n; let uStart := oracleStart φ; let uOpt := optimalFreq M r n
  have huOpt_sq : uOpt ^ 2 = (r - 1) * (n : ℝ) * Real.log n / M := by
    dsimp only [uOpt]; rw [optimalFreq_def, ite_eq_right (fun h ↦ absurd h (not_le.mpr hr1)),
      div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hM.le]
  have hu_inv_sq := oracleStart_inv_sq_le hcK hM hr1 (by omega : 1 < n) hL_le
  have hw_inv : (logWeight δ uStart)⁻¹ ≤ (logWeight δ uOpt)⁻¹ :=
    inv_anti₀ (logWeight_pos δ uOpt)
      (logWeight_antitoneOn hδ.le huStart_pos.le huOpt_pos.le huStart_lt.le)
  have hphi_uOpt : ‖φ (diagVec uOpt)‖ ≤ (n : ℝ) ^ (-α) := by
    dsimp only [φ]; rw [norm_trueCharFun_diagVec τ (by omega) uOpt]
    have hcov_eq : covSum τ.cov * uOpt ^ 2 / (2 * (n : ℝ)) = α * Real.log n := by
      rw [huOpt_sq]; dsimp only [α]; field_simp [hn_pos.ne', hM.ne']
    have hexp_le : -((covSum τ.cov * uOpt ^ 2 +
        levyJumpCosIntegral τ.levyMeasure (diagVec uOpt)) / (2 * (n : ℝ))) ≤ -α * Real.log n := by
      rw [add_div, hcov_eq]
      linarith [div_nonneg (levyJumpCosIntegral_diagVec_le_add τ.isLevyMeasure uOpt).1
        (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
    exact (Real.exp_le_exp.mpr hexp_le).trans_eq
      (by rw [Real.rpow_def_of_pos hn_pos (-α), mul_comm])
  have hphi_inv : (‖φ (diagVec uStart)‖)⁻¹ ≤ 2 * (n : ℝ) ^ (-α) * (‖φ (diagVec uOpt)‖)⁻¹ := by
    have h1 := (one_le_div (norm_trueCharFun_pos τ n (diagVec uOpt))).mpr hphi_uOpt
    rw [(norm_trueCharFun_diagVec_at_oracleStart_eq_half hc (by omega)).2, inv_div]
    rw [div_eq_mul_inv] at h1; linarith
  have hsharp : stochasticBoundTrue C δ n φ uStart ≤
      C₀ * Real.log n * (n : ℝ) ^ (-α) * stochasticBoundTrue C δ n φ uOpt := by
    rw [stochasticBoundTrue_def, stochasticBoundTrue_def]
    have h1 := mul_le_mul hu_inv_sq hw_inv
      (inv_pos.mpr (logWeight_pos δ uStart)).le (by positivity)
    have h2 := mul_le_mul h1 hphi_inv (inv_pos.mpr (norm_trueCharFun_pos _ _ _)).le
      (mul_nonneg (by positivity) (inv_pos.mpr (logWeight_pos δ uOpt)).le)
    exact ((mul_le_mul_of_nonneg_left h2
      (mul_nonneg hC.le (Real.sqrt_nonneg ((n : ℝ) * Real.log n)))).trans_eq'
      (by ring)).trans_eq (by ring)
  have hlog_ge1 : 1 ≤ Real.log n := by
    have := lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn_ge3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlog_pow : Real.log n ≤ (Real.log n) ^ ((3 / 2 : ℝ) + δ) :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith))
  have hs_nn := stochasticBoundTrue_nonneg hC.le δ n φ uOpt
  have hloose : stochasticBoundTrue C δ n φ uStart ≤
      C₀ * (Real.log n) ^ ((3 / 2 : ℝ) + δ) * (n : ℝ) ^ (-α) *
        stochasticBoundTrue C δ n φ uOpt := by
    refine hsharp.trans ?_
    have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
    have hrpow_nn := Real.rpow_nonneg hn_pos.le (-α); gcongr
  exact ⟨huStart_lt, hsharp, hloose, by linarith [mul_le_mul_of_nonneg_right (hdecay hn3) hs_nn]⟩

private lemma exists_nat_exp48_lt_lt_exp49 :
    ∃ n : ℕ, Real.exp 48 < (n : ℝ) ∧ (n : ℝ) < Real.exp 49 := by
  let n : ℕ := Nat.ceil (Real.exp 48) + 1
  have hn_gt : Real.exp 48 < (n : ℝ) := Nat.lt_of_ceil_lt (Nat.lt_succ_self _)
  have hceil : (n : ℝ) ≤ Real.exp 48 + 2 := by
    have := Nat.ceil_lt_add_one (Real.exp_pos 48).le; dsimp only [n]; push_cast; linarith
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp48 : (2 : ℝ) < Real.exp 48 := he2.trans (Real.exp_lt_exp.mpr (by norm_num))
  have hexp49 : Real.exp 48 + Real.exp 48 < Real.exp 49 := by
    rw [show (49 : ℝ) = 48 + 1 by norm_num, Real.exp_add]; nlinarith only [Real.exp_pos 48, he2]
  exact ⟨n, hn_gt, by linarith only [hceil, hexp48, hexp49]⟩

private lemma supse_counterexample_of_nat {n : ℕ}
    (hn_gt_exp : Real.exp 48 < (n : ℝ)) (hn_lt_exp : (n : ℝ) < Real.exp 49) :
    ∃ τ : LevyTriplet 2, 2 ≤ n ∧ 0 < covSum τ.cov ∧ InLevyCoJumpClass 2 (3 / 2) τ ∧
      let φ := trueCharFun τ n
      let s := stochasticBoundTrue 1 1 n φ
      let uStart := oracleStart φ
      let uOpt := optimalFreq 2 (3 / 2) n
      uStart < uOpt ∧ s uStart ≤ s uOpt ∧ s uOpt < monotoneStochasticBound s uStart uOpt := by
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp48_gt : (16 : ℝ) < Real.exp 48 :=
    ((by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans_lt
      (pow_lt_pow_left₀ he2 zero_le_two (by decide))).trans_le
      (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num))
  have hn2 : 2 ≤ n := by exact_mod_cast (by linarith only [hexp48_gt, hn_gt_exp] : (2 : ℝ) < n).le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_gt48 : 48 < Real.log n := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 48) hn_gt_exp
  have hlog_lt49 : Real.log n < 49 := by
    simpa [Real.log_exp] using Real.log_lt_log hn_pos hn_lt_exp
  let uOpt : ℝ := optimalFreq 2 (3 / 2) n
  have huOpt_sq : uOpt ^ 2 = (1 / 4 : ℝ) * (n : ℝ) * Real.log n := by
    dsimp only [uOpt]; rw [optimalFreq_def, ite_eq_right (fun h ↦ by norm_num at h),
      div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]; ring
  have huOpt_sq_gt : 12 * (n : ℝ) < uOpt ^ 2 := by
    rw [huOpt_sq]; nlinarith only [hn_pos, hlog_gt48]
  have huOpt_sq_lt : uOpt ^ 2 < (49 / 4 : ℝ) * (n : ℝ) := by
    rw [huOpt_sq]; nlinarith only [hn_pos, hlog_lt49]
  have huOpt_pos : 0 < uOpt := by
    dsimp only [uOpt]; rw [optimalFreq_def, ite_eq_right (fun h ↦ by norm_num at h)]
    exact div_pos (Real.sqrt_pos.mpr (by nlinarith only [hn_pos, hlog_gt48]))
      (Real.sqrt_pos.mpr two_pos)
  let x₀ : ℝ := 2 * Real.pi / uOpt
  have hx₀_pos : 0 < x₀ := div_pos (by positivity) huOpt_pos
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, 0]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [v, hx₀_pos.ne'] at this
  let lam : ℝ := 12 * (n : ℝ); have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := ENNReal.ofReal lam • Measure.dirac v
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hν_zero : ν {0} = 0 := by simp [ν, (isLevyMeasure_dirac hv_ne).measure_singleton_zero]
  let τ : LevyTriplet 2 :=
    (LevyTriplet.gaussian 0 1 Matrix.PosSemidef.one).add (LevyTriplet.compoundPoisson ν hν_zero)
  have hτ_cov : τ.cov = 1 := by simp [τ]
  have hτ_covSum : covSum τ.cov = 2 := by rw [hτ_cov, covSum_def]; norm_num
  have hτ_class : InLevyCoJumpClass 2 (3 / 2) τ := by
    have hfin_τ : IsFiniteMeasure τ.levyMeasure := by
      simp only [τ, LevyTriplet.add_levyMeasure, LevyTriplet.gaussian_levyMeasure, zero_add,
        LevyTriplet.compoundPoisson_levyMeasure]; exact hν_fin
    refine inLevyCoJumpClass_of_isFiniteMeasure hfin_τ (by norm_num) (by norm_num) (by norm_num) ?_
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        min (1 : ℝ) (|x 0 * x 1| ^ ((3 / 2 : ℝ) / 2)) :=
      continuous_const.min (((PiLp.continuous_apply 2 _ 0).mul
        (PiLp.continuous_apply 2 _ 1)).abs.rpow_const fun _ ↦ Or.inr (by norm_num))
    simp only [hτ_cov, show covRowInfNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 by
        rw [covRowInfNorm_def]; norm_num,
      τ, LevyTriplet.add_levyMeasure, LevyTriplet.gaussian_levyMeasure, zero_add,
      LevyTriplet.compoundPoisson_levyMeasure, ν, integral_smul_measure,
      ENNReal.toReal_ofReal hlam_pos.le, integral_dirac' _ v hcont.stronglyMeasurable]
    simp [v]
  have hnorm_formula : ∀ U : ℝ, ‖trueCharFun τ n (diagVec U)‖ =
      Real.exp (-(U ^ 2 / (n : ℝ) + 12 * (1 - Real.cos (U * x₀)))) := fun U ↦ by
    rw [norm_trueCharFun_diagVec τ (by omega) U, hτ_covSum]
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - Real.cos ⟪diagVec U, x⟫ := by
      fun_prop
    rw [show levyJumpCosIntegral τ.levyMeasure (diagVec U) = 2 * lam * (1 - Real.cos (U * x₀)) by
      simp only [τ, LevyTriplet.add_levyMeasure, LevyTriplet.gaussian_levyMeasure, zero_add,
        LevyTriplet.compoundPoisson_levyMeasure, ν, levyJumpCosIntegral_def]
      rw [integral_smul_measure, ENNReal.toReal_ofReal hlam_pos.le,
        integral_dirac' _ v hcont.stronglyMeasurable, inner_diagVec]; simp [v]; ring]
    congr 1; dsimp only [lam]; field_simp [hn_pos.ne']
  let φ := trueCharFun τ n; let s := stochasticBoundTrue 1 1 n φ; let uStart := oracleStart φ
  have hnorm_half_opt : ‖φ (diagVec (uOpt / 2))‖ =
      Real.exp (-((uOpt / 2) ^ 2 / (n : ℝ) + 24)) := by
    dsimp only [φ]; rw [hnorm_formula, show (uOpt / 2) * x₀ = Real.pi by
      dsimp only [x₀]; field_simp [huOpt_pos.ne'], Real.cos_pi]; ring_nf
  have hhalf_opt_le : ‖φ (diagVec (uOpt / 2))‖ ≤ 1 / 2 := by
    rw [hnorm_half_opt]
    have hexp24 : (2 : ℝ) < Real.exp 24 := lt_trans he2 (Real.exp_lt_exp.mpr (by norm_num))
    refine (Real.exp_le_exp.mpr (by
      have := div_nonneg (sq_nonneg (uOpt / 2)) hn_pos.le
      linarith only [this] : -((uOpt / 2) ^ 2 / (n : ℝ) + 24) ≤ -24)).trans ?_
    rw [Real.exp_neg]; exact (inv_anti₀ two_pos hexp24.le).trans_eq (by norm_num)
  have huStart_le_half : uStart ≤ uOpt / 2 := by
    dsimp only [uStart]; rw [oracleStart_def]
    exact csInf_le ⟨0, fun _ hU ↦ hU.1.le⟩ ⟨half_pos huOpt_pos, hhalf_opt_le⟩
  have huStart_lt : uStart < uOpt := lt_of_le_of_lt huStart_le_half (half_lt_self huOpt_pos)
  have hx₀_sq_le : x₀ ^ 2 ≤ 16 / (3 * (n : ℝ)) := by
    have hnum : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
    dsimp only [x₀]; rw [div_pow]
    exact (div_le_div₀ (by norm_num) hnum (by positivity) huOpt_sq_gt.le).trans_eq
      (by field_simp [hn_pos.ne']; ring)
  have huStart_sq_ge : (Real.log 2 / 33) * (n : ℝ) ≤ uStart ^ 2 := by
    have hL : Real.sqrt ((Real.log 2 / 33) * (n : ℝ)) ≤ uStart := by
      dsimp only [uStart]; rw [oracleStart_def]
      refine le_csInf ⟨uOpt / 2, half_pos huOpt_pos, hhalf_opt_le⟩ fun U ⟨hU0, hUbd⟩ ↦ ?_
      have h1 : ‖φ (diagVec U)‖ ≤ Real.exp (-Real.log 2) := by
        simpa [Real.exp_neg, Real.exp_log two_pos] using hUbd
      dsimp only [φ] at h1; rw [hnorm_formula, Real.exp_le_exp] at h1
      have h12 := one_sub_cos_le_sq_div_two (U * x₀)
      have h32 : 6 * (U ^ 2 * x₀ ^ 2) ≤ (32 / (n : ℝ)) * U ^ 2 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx₀_sq_le (sq_nonneg U))
          (by norm_num)).trans_eq (by field_simp [hn_pos.ne']; ring)
      have hsq_ge : (Real.log 2 / 33) * (n : ℝ) ≤ U ^ 2 := by
        rw [show (Real.log 2 / 33) * (n : ℝ) = Real.log 2 / (33 / (n : ℝ)) by
          field_simp [hn_pos.ne']]
        exact (div_le_iff₀' (by positivity : (0 : ℝ) < 33 / (n : ℝ))).mpr
          (by have : U ^ 2 / (n : ℝ) + (32 / (n : ℝ)) * U ^ 2 = (33 / (n : ℝ)) * U ^ 2 := by
                ring
              linarith only [h1, h12, h32, this])
      exact (Real.sqrt_le_sqrt hsq_ge).trans_eq (Real.sqrt_sq hU0.le)
    exact (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hL 2)
  have hhalf := norm_trueCharFun_diagVec_at_oracleStart_eq_half (n := n)
    (by rw [hτ_covSum]; norm_num) (by omega)
  have huStart_pos : 0 < uStart := hhalf.1
  have hnorm_uOpt : ‖φ (diagVec uOpt)‖ = Real.exp (-(uOpt ^ 2 / (n : ℝ))) := by
    dsimp only [φ]; rw [hnorm_formula, show uOpt * x₀ = 2 * Real.pi by
      dsimp only [x₀]; field_simp [huOpt_pos.ne'], Real.cos_two_pi]; norm_num
  have hs_start_le : s uStart ≤ s uOpt := by
    have he52 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp12_gt : (2000 : ℝ) < Real.exp 12 :=
      (by norm_num : (2000 : ℝ) < (5 / 2 : ℝ) ^ 12).trans
        ((pow_lt_pow_left₀ he52 (by norm_num) (by decide)).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num))
    have hratio_u : uStart ^ (-2 : ℤ) ≤ 1000 * uOpt ^ (-2 : ℤ) := by
      simp only [zpow_neg, zpow_ofNat]
      have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have h1 : (n : ℝ) / 66 ≤ uStart ^ 2 := by nlinarith only [hn_pos, huStart_sq_ge, hlog2_half]
      rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos huStart_pos), mul_right_comm, ← div_eq_mul_inv,
        one_le_div (sq_pos_of_pos huOpt_pos)]; nlinarith only [huOpt_sq_lt, h1]
    have hw_le : (logWeight 1 uStart)⁻¹ ≤ (logWeight 1 uOpt)⁻¹ :=
      inv_anti₀ (logWeight_pos 1 uOpt)
        (logWeight_antitoneOn zero_le_one huStart_pos.le huOpt_pos.le huStart_lt.le)
    have hphi_uOpt_inv : (2000 : ℝ) < (‖φ (diagVec uOpt)‖)⁻¹ := by
      rw [hnorm_uOpt, ← Real.exp_neg, neg_neg]
      exact hexp12_gt.trans (Real.exp_lt_exp.mpr ((lt_div_iff₀ hn_pos).mpr
        (by linarith only [huOpt_sq_gt])))
    have hphi_le : (‖φ (diagVec uStart)‖)⁻¹ ≤ (1 / 1000 : ℝ) * (‖φ (diagVec uOpt)‖)⁻¹ := by
      rw [hhalf.2]; linarith only [hphi_uOpt_inv]
    dsimp only [s]; rw [stochasticBoundTrue_def, stochasticBoundTrue_def]
    have h1 := mul_le_mul hratio_u hw_le (inv_pos.mpr (logWeight_pos 1 uStart)).le (by positivity)
    have h2 := mul_le_mul h1 hphi_le (inv_pos.mpr (norm_trueCharFun_pos _ _ _)).le
      (mul_nonneg (by positivity) (inv_pos.mpr (logWeight_pos 1 uOpt)).le)
    exact ((mul_le_mul_of_nonneg_right h2
      (Real.sqrt_nonneg ((n : ℝ) * Real.log n))).trans_eq' (by ring)).trans_eq (by ring)
  have hs_half_gt : s uOpt < s (uOpt / 2) := by
    have hw_half_ge : (1 / 4 : ℝ) * (logWeight 1 uOpt)⁻¹ ≤ (logWeight 1 (uOpt / 2))⁻¹ := by
      have h1 : Real.log (Real.exp 1 + |uOpt|) ≤ 2 * Real.log (Real.exp 1 + |uOpt / 2|) := by
        rw [abs_of_pos huOpt_pos, abs_of_pos (half_pos huOpt_pos)]
        have hle := Real.log_le_log (by positivity)
          (by linarith only [Real.exp_pos 1] : Real.exp 1 + uOpt ≤ 2 * (Real.exp 1 + uOpt / 2))
        rw [Real.log_mul two_ne_zero (by positivity)] at hle
        linarith only [hle, Real.log_le_log two_pos
          (by linarith only [huOpt_pos, he2] : 2 ≤ Real.exp 1 + uOpt / 2)]
      have hp1 := Real.rpow_le_rpow (log_exp_add_abs_pos uOpt).le h1
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [Real.mul_rpow two_pos.le (log_exp_add_abs_pos (uOpt / 2)).le] at hp1
      have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 :=
        le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by norm_num)
          (by rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2,
                ← Real.rpow_mul two_pos.le]; norm_num)
      have heq_w : ∀ x, (logWeight 1 x)⁻¹ = (Real.log (Real.exp 1 + |x|)) ^ (3 / 2 : ℝ) := fun x ↦
        by rw [logWeight_def, ← Real.rpow_neg (log_exp_add_abs_pos x).le]; congr 1; norm_num
      rw [heq_w uOpt, heq_w (uOpt / 2)]
      nlinarith only [hp1, h2pow,
        Real.rpow_nonneg (log_exp_add_abs_pos (uOpt / 2)).le (3 / 2 : ℝ)]
    have hphi_lt : (‖φ (diagVec uOpt)‖)⁻¹ < (‖φ (diagVec (uOpt / 2))‖)⁻¹ := by
      rw [hnorm_uOpt, hnorm_half_opt, ← Real.exp_neg, ← Real.exp_neg, neg_neg, neg_neg,
        Real.exp_lt_exp]
      linarith only [(div_lt_iff₀ hn_pos).mpr (by linarith only [huOpt_sq_lt] :
        uOpt ^ 2 < (49 / 4 : ℝ) * (n : ℝ)), div_nonneg (sq_nonneg (uOpt / 2)) hn_pos.le]
    dsimp only [s]; rw [stochasticBoundTrue_def, stochasticBoundTrue_def]
    have hsqrt_pos := Real.sqrt_pos.mpr (mul_pos hn_pos (by linarith only [hlog_gt48]))
    have hmain_pos : 0 < (1 : ℝ) * uOpt ^ (-2 : ℤ) * Real.sqrt ((n : ℝ) * Real.log n) *
        (logWeight 1 uOpt)⁻¹ := by
      have : 0 < uOpt ^ (-2 : ℤ) := by rw [zpow_neg]; exact inv_pos.mpr (sq_pos_of_pos huOpt_pos)
      have := inv_pos.mpr (logWeight_pos 1 uOpt); positivity
    have h1 := mul_le_mul_of_nonneg_left hw_half_ge (by positivity :
      0 ≤ (1 : ℝ) * (4 * uOpt ^ (-2 : ℤ)) * Real.sqrt ((n : ℝ) * Real.log n))
    have h2 := mul_le_mul_of_nonneg_right h1
      (inv_pos.mpr (norm_trueCharFun_pos τ n (diagVec (uOpt / 2)))).le
    rw [show (uOpt / 2) ^ (-2 : ℤ) = 4 * uOpt ^ (-2 : ℤ) by
      simp only [zpow_neg, zpow_ofNat]; ring]
    exact (mul_lt_mul_of_pos_left hphi_lt hmain_pos).trans_le (h2.trans_eq' (by ring))
  have hBdd := bddAbove_stochasticBoundTrue_Icc_of_continuous (C := 1) (δ := 1) (n := n)
    (uEnd := uOpt) (continuous_trueCharFun τ n) huStart_pos
    fun w _ ↦ trueCharFun_ne_zero τ n (diagVec w)
  have hle_sup : s (uOpt / 2) ≤ monotoneStochasticBound s uStart uOpt := by
    rw [monotoneStochasticBound_def]
    exact le_csSup hBdd ⟨uOpt / 2, ⟨huStart_le_half, (half_lt_self huOpt_pos).le⟩, rfl⟩
  exact ⟨τ, hn2, by rw [hτ_covSum]; norm_num, hτ_class, huStart_lt, hs_start_le,
    hs_half_gt.trans_le hle_sup⟩

/-- Counterexample refuting the literal monotone-hull equality `\label{supse}` (`L731-743`)
for general `τ ∈ InLevyCoJumpClass M r τ`: even when `0 < covSum τ.cov`, `1 < r ≤ 2`,
`uStart < uOpt`, and `s_n(uStart) ≤ s_n(uOpt)`, adding a point-mass jump at `(2π / uOpt, 0)`
causes `s_n(uOpt) < s_n(uOpt / 2) ≤ monotoneStochasticBound s_n uStart uOpt`. -/
theorem supse_literal_counterexample :
    ∃ (M r C δ : ℝ) (τ : LevyTriplet 2) (n : ℕ),
      0 < M ∧ 1 < r ∧ r ≤ 2 ∧ 0 < C ∧ 0 < δ ∧ 2 ≤ n ∧ 0 < covSum τ.cov ∧
      InLevyCoJumpClass M r τ ∧
      let φ := trueCharFun τ n
      let s := stochasticBoundTrue C δ n φ
      let uStart := oracleStart φ
      let uOpt := optimalFreq M r n
      uStart < uOpt ∧ s uStart ≤ s uOpt ∧ s uOpt < monotoneStochasticBound s uStart uOpt := by
  obtain ⟨n, hn_gt, hn_lt⟩ := exists_nat_exp48_lt_lt_exp49
  obtain ⟨τ, hn2, hc, hcls, h1, h2, h3⟩ := supse_counterexample_of_nat hn_gt hn_lt
  exact ⟨2, 3 / 2, 1, 1, τ, n, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hn2, hc, hcls, h1, h2, h3⟩

/-- Positive monotone-hull theorem for Gaussian Lévy triplets (`\label{supse}`, `L731-743`):
for `τ = LevyTriplet.gaussian b Q hQ` with `0 < covSum Q`, `1 < r`, `0 < M`, `0 < C`,
`0 < δ`, and all sufficiently large `n`, `oracleStart < optimalFreq` and
`monotoneStochasticBound s_n uStart uOpt = s_n uOpt`. -/
theorem cor_supse_gaussian (b : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Q.PosSemidef) (hc : 0 < covSum Q) {M r C δ : ℝ} (hM : 0 < M) (hr1 : 1 < r)
    (hC : 0 < C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n →
      let φ := trueCharFun (LevyTriplet.gaussian b Q hQ) n
      let s := stochasticBoundTrue C δ n φ
      let uStart := oracleStart φ
      let uOpt := optimalFreq M r n
      uStart < uOpt ∧ monotoneStochasticBound s uStart uOpt = s uOpt := by
  let τ := LevyTriplet.gaussian b Q hQ
  have hτ_cov : covSum τ.cov = covSum Q := by simp [τ]
  have hc' : 0 < covSum τ.cov := by rwa [hτ_cov]
  obtain ⟨N₁, _, hI⟩ := oracleStart_mem_interval hc'
  obtain ⟨N₂, _, hlt_opt⟩ := oracleStart_lt_optimalFreq hc' hM hr1
  have hK_zero : jumpCosBoundConst τ.levyMeasure = 0 := by
    dsimp only [τ]; rw [LevyTriplet.gaussian_levyMeasure, jumpCosBoundConst_def]; simp
  let α : ℝ := covSum Q * (r - 1) / (2 * M)
  let C₁ : ℝ := Real.exp 1 * (r - 1) * covSum Q / (2 * M * Real.log 2)
  obtain ⟨N₃, hN₃_ge, hdecay⟩ := log_mul_rpow_neg_le_one (C₀ := C₁) (α := α)
    (by have := Real.log_pos one_lt_two; have := sub_pos.mpr hr1; dsimp only [C₁]; positivity)
    (by have := sub_pos.mpr hr1; dsimp only [α]; positivity)
  refine ⟨max (max N₁ N₂) N₃, le_trans hN₃_ge (le_max_right _ _), fun {n} hn ↦ ?_⟩
  dsimp only
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge3 : 3 ≤ n := le_trans hN₃_ge hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, hL_le, _⟩ := hI (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  obtain ⟨huStart_ge1, huStart_lt⟩ := hlt_opt (le_trans (le_trans (le_max_right _ _)
    (le_max_left _ _)) hn)
  have huStart_pos : 0 < oracleStart (trueCharFun τ n) := lt_of_lt_of_le zero_lt_one huStart_ge1
  have huOpt_pos : 0 < optimalFreq M r n := huStart_pos.trans huStart_lt
  let φ := trueCharFun τ n; let s := stochasticBoundTrue C δ n φ
  let uStart := oracleStart φ; let uOpt := optimalFreq M r n
  let v₀ : ℝ := Real.sqrt (2 * (n : ℝ) / covSum Q)
  have hv₀_pos : 0 < v₀ := by dsimp only [v₀]; positivity
  have huOpt_sq : uOpt ^ 2 = (r - 1) * (n : ℝ) * Real.log n / M := by
    dsimp only [uOpt]; rw [optimalFreq_def, ite_eq_right (fun h ↦ absurd h (not_le.mpr hr1)),
      div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hM.le]
  have hnorm_gauss : ∀ v : ℝ, (‖φ (diagVec v)‖)⁻¹ =
      Real.exp (covSum Q * v ^ 2 / (2 * (n : ℝ))) := fun v ↦ by
    dsimp only [φ, τ]
    rw [norm_trueCharFun_gaussian b Q hQ (by omega) (diagVec v), diagVec_quadForm_eq_covSum,
      ← Real.exp_neg, neg_neg]
  have hphi_uOpt_eq : (‖φ (diagVec uOpt)‖)⁻¹ = (n : ℝ) ^ α := by
    rw [hnorm_gauss uOpt, huOpt_sq,
      show covSum Q * ((r - 1) * (n : ℝ) * Real.log n / M) / (2 * (n : ℝ)) = α * Real.log n by
        dsimp only [α]; field_simp [hn_pos.ne', hM.ne'],
      Real.rpow_def_of_pos hn_pos α, mul_comm]
  have hs_le_uOpt : ∀ v ∈ Set.Icc uStart uOpt, s v ≤ s uOpt := fun v hv ↦ by
    have hv_pos : 0 < v := lt_of_lt_of_le huStart_pos hv.1
    have hw_inv : (logWeight δ v)⁻¹ ≤ (logWeight δ uOpt)⁻¹ :=
      inv_anti₀ (logWeight_pos δ uOpt) (logWeight_antitoneOn hδ.le hv_pos.le huOpt_pos.le hv.2)
    have hmain_le : v ^ (-2 : ℤ) * (‖φ (diagVec v)‖)⁻¹ ≤
        uOpt ^ (-2 : ℤ) * (‖φ (diagVec uOpt)‖)⁻¹ := by
      rcases le_total v v₀ with hle | hge
      · have hu_inv : v ^ (-2 : ℤ) ≤ uStart ^ (-2 : ℤ) := by
          simp only [zpow_neg, zpow_ofNat]
          exact inv_anti₀ (pow_pos huStart_pos 2) (pow_le_pow_left₀ huStart_pos.le hv.1 2)
        have huStart_inv_sq := oracleStart_inv_sq_le (by linarith [hK_zero] :
          0 < covSum τ.cov + jumpCosBoundConst τ.levyMeasure) hM hr1
          (Nat.lt_of_lt_of_le (by decide) hn_ge3) hL_le
        rw [hτ_cov, hK_zero, add_zero] at huStart_inv_sq
        have hphi_le : (‖φ (diagVec v)‖)⁻¹ ≤ Real.exp 1 := by
          rw [hnorm_gauss v]; refine Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr ?_)
          have hv_sq := (pow_le_pow_left₀ hv_pos.le hle 2).trans_eq
            (Real.sq_sqrt (by positivity) : v₀ ^ 2 = 2 * (n : ℝ) / covSum Q)
          have := mul_le_mul_of_nonneg_left hv_sq hc.le
          rwa [show covSum Q * (2 * (n : ℝ) / covSum Q) = 2 * (n : ℝ) by
            field_simp [hc.ne']] at this
        have h0 := mul_le_mul_of_nonneg_right (hdecay hn3) (Real.rpow_nonneg hn_pos.le α)
        rw [mul_assoc (C₁ * Real.log n) ((n : ℝ) ^ (-α)) ((n : ℝ) ^ α),
          ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at h0
        calc v ^ (-2 : ℤ) * (‖φ (diagVec v)‖)⁻¹
            ≤ uStart ^ (-2 : ℤ) * Real.exp 1 :=
              mul_le_mul hu_inv hphi_le (by positivity) (by positivity)
          _ ≤ ((((r - 1) * covSum Q / (M * Real.log 2) / 2) * Real.log n) * uOpt ^ (-2 : ℤ)) *
                Real.exp 1 := mul_le_mul_of_nonneg_right huStart_inv_sq (Real.exp_pos 1).le
          _ = (C₁ * Real.log n) * uOpt ^ (-2 : ℤ) := by dsimp only [C₁]; ring
          _ ≤ (n : ℝ) ^ α * uOpt ^ (-2 : ℤ) := mul_le_mul_of_nonneg_right h0 (by positivity)
          _ = uOpt ^ (-2 : ℤ) * (‖φ (diagVec uOpt)‖)⁻¹ := by rw [hphi_uOpt_eq, mul_comm]
      · let t := covSum Q * v ^ 2 / (2 * (n : ℝ)); let s' := covSum Q * uOpt ^ 2 / (2 * (n : ℝ))
        have ht1 : 1 ≤ t := by
          have hv_sq := (Real.sq_sqrt (by positivity) : v₀ ^ 2 = _).symm.trans_le
            (pow_le_pow_left₀ hv₀_pos.le hge 2)
          have hmul := mul_le_mul_of_nonneg_left hv_sq hc.le
          rw [show covSum Q * (2 * (n : ℝ) / covSum Q) = 2 * (n : ℝ) by
            field_simp [hc.ne']] at hmul
          exact (one_le_div (by positivity)).mpr hmul
        have hts' : t ≤ s' := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_pos.le hv.2 2) hc.le) (by positivity)
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
        have hratio_exp : t⁻¹ * Real.exp t ≤ s'⁻¹ * Real.exp s' := by
          have h1 : s' / t ≤ Real.exp s' / Real.exp t := by
            have hdiv : (s' - t) / t ≤ s' - t := div_le_self (sub_nonneg.mpr hts') ht1
            have heq : s' / t = 1 + (s' - t) / t := by field_simp [ht_pos.ne']; ring
            have hexp := Real.add_one_le_exp (s' - t); rw [Real.exp_sub] at hexp; linarith
          rw [← div_eq_inv_mul, ← div_eq_inv_mul,
            div_le_div_iff₀ ht_pos (lt_of_lt_of_le ht_pos hts')]
          linarith [(div_le_div_iff₀ ht_pos (Real.exp_pos t)).mp h1]
        rw [hnorm_gauss v, hnorm_gauss uOpt]; simp only [zpow_neg, zpow_ofNat]
        rw [show (v ^ 2)⁻¹ = (covSum Q / (2 * (n : ℝ))) * t⁻¹ by
              dsimp only [t]; field_simp [hc.ne', hn_pos.ne', hv_pos.ne'],
          show (uOpt ^ 2)⁻¹ = (covSum Q / (2 * (n : ℝ))) * s'⁻¹ by
              dsimp only [s']; field_simp [hc.ne', hn_pos.ne', huOpt_pos.ne'],
          mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left hratio_exp (by positivity)
    dsimp only [s]; rw [stochasticBoundTrue_def, stochasticBoundTrue_def]
    have hprod := mul_le_mul hw_inv hmain_le
      (mul_nonneg (by positivity) (inv_pos.mpr (norm_trueCharFun_pos τ n (diagVec v))).le)
      (inv_pos.mpr (logWeight_pos δ uOpt)).le
    exact ((mul_le_mul_of_nonneg_left hprod
      (mul_nonneg hC.le (Real.sqrt_nonneg ((n : ℝ) * Real.log n)))).trans_eq'
      (by ring)).trans_eq (by ring)
  have hBdd := bddAbove_stochasticBoundTrue_Icc_of_continuous (C := C) (δ := δ) (n := n)
    (uEnd := uOpt) (continuous_trueCharFun τ n) huStart_pos
    fun w _ ↦ trueCharFun_ne_zero τ n (diagVec w)
  have hle : monotoneStochasticBound s uStart uOpt ≤ s uOpt := by
    rw [monotoneStochasticBound_def]
    refine csSup_le ⟨s uStart, uStart, ⟨le_rfl, huStart_lt.le⟩, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; exact hs_le_uOpt w hw
  exact ⟨huStart_lt, le_antisymm hle (le_monotoneStochasticBound huStart_lt.le hBdd)⟩

/-! ### 4. Data-Driven Oracle Start (`\label{uoracledata}`, `\label{whpstochasticerror}`) -/

private lemma empiricalCharFun2D_all_zero {n : ℕ} (hn : 1 ≤ n)
    {Y : Fin n → EuclideanSpace ℝ (Fin 2)} (hY : ∀ j, Y j = 0) (u : EuclideanSpace ℝ (Fin 2)) :
    empiricalCharFun2D Y u = 1 := by
  rw [empiricalCharFun2D_def]
  simp only [hY, inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

private lemma empOracleStart_eq_zero_of_all_zero {n : ℕ} (hn : 1 ≤ n)
    {Y : Fin n → EuclideanSpace ℝ (Fin 2)} (hY : ∀ j, Y j = 0) {c : ℝ} (hc : c < 1) :
    empOracleStart Y c = 0 := by
  have hemp : {U : ℝ | 0 < U ∧ ‖empiricalCharFun2D Y (diagVec U)‖ ≤ c} = ∅ := by
    ext U; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro _; rw [empiricalCharFun2D_all_zero hn hY, norm_one]; exact hc
  rw [empOracleStart_def, hemp, Real.sInf_empty]

private lemma prob_empOracleStart_le_one_sub_all_zero {n : ℕ} (hn : 1 ≤ n)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ₀]
    {c : ℝ} (hc1 : c < 1) :
    (Measure.pi fun _ : Fin n ↦ μ₀).real
        {ω | ‖empiricalCharFun2D (fun j ↦ ω j)
          (diagVec (empOracleStart (fun j ↦ ω j) c))‖ ≤ c} ≤
      1 - (μ₀ {0}).toReal ^ n := by
  let μn := Measure.pi fun _ : Fin n ↦ μ₀
  let E₀ : Set (Fin n → EuclideanSpace ℝ (Fin 2)) := Set.pi Set.univ fun _ ↦ ({0} : Set _)
  have hE₀_meas : MeasurableSet E₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0
  have hE₀_real : μn.real E₀ = (μ₀ {0}).toReal ^ n := by
    rw [Measure.real_def, show μn E₀ = (μ₀ {0}) ^ n by
        dsimp only [μn, E₀]; rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin],
      ENNReal.toReal_pow]
  have hsub : {ω : Fin n → EuclideanSpace ℝ (Fin 2) | ‖empiricalCharFun2D (fun j ↦ ω j)
      (diagVec (empOracleStart (fun j ↦ ω j) c))‖ ≤ c} ⊆ E₀ᶜ := fun ω hω hmem ↦ by
    have hY0 : ∀ j : Fin n, ω j = 0 := fun j ↦ Set.mem_singleton_iff.mp (hmem j (Set.mem_univ j))
    rw [Set.mem_ofPred_eq, empOracleStart_eq_zero_of_all_zero hn hY0 hc1,
      empiricalCharFun2D_all_zero hn hY0, norm_one] at hω
    linarith
  exact (measureReal_mono hsub).trans_eq
    (by rw [measureReal_compl hE₀_meas, probReal_univ, hE₀_real])

/-- Counterexample refuting the literal high-probability lemma `\label{whpstochasticerror}`
(`L752-770`) for a nonzero compound Poisson Lévy triplet `τ = compoundPoisson (δ_{![1,1]})`:
across `n` i.i.d. increments at time step `1 / n`, `ℙ[∀ j, Y_j = 0] ≥ exp(-1) > 0` independently
of `n`, so for `c = 1 / 2` both `p n < 1 - exp(-2(c+1)² n)` for all `n ≥ 1` and
`¬ Tendsto p atTop (𝓝 1)`. -/
theorem whpstochasticerror_literal_counterexample :
    ∃ (τ : LevyTriplet 2) (c : ℝ),
      0 < c ∧ c < 1 ∧ τ.levyMeasure ≠ 0 ∧
      let p : ℕ → ℝ := fun n ↦
        (Measure.pi fun _ : Fin n ↦
          levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal).real
            {ω | ‖empiricalCharFun2D (fun j ↦ ω j)
              (diagVec (empOracleStart (fun j ↦ ω j) c))‖ ≤ c}
      (∀ n : ℕ, 1 ≤ n → p n < 1 - Real.exp (-2 * (c + 1) ^ 2 * (n : ℝ))) ∧
      ¬ Tendsto p atTop (𝓝 1) := by
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [v] at this
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac v
  have h0 : ν ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    (isLevyMeasure_dirac hv_ne).measure_singleton_zero
  let τ : LevyTriplet 2 := LevyTriplet.compoundPoisson ν h0
  have hν_ne : τ.levyMeasure ≠ 0 := fun hzero ↦ by
    have hu := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ Set.univ) hzero
    simp [τ, LevyTriplet.compoundPoisson_levyMeasure, ν] at hu
  let c : ℝ := 1 / 2
  refine ⟨τ, c, by norm_num [c], by norm_num [c], hν_ne, ?_⟩
  dsimp only
  let p : ℕ → ℝ := fun n ↦
    (Measure.pi fun _ : Fin n ↦ levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal).real
      {ω | ‖empiricalCharFun2D (fun j ↦ ω j) (diagVec (empOracleStart (fun j ↦ ω j) c))‖ ≤ c}
  have hp_le : ∀ n : ℕ, 1 ≤ n → p n ≤ 1 - Real.exp (-1) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let t : ℝ≥0 := (1 / (n : ℝ)).toNNReal
    let μ₀ := levyKhintchineSemigroup τ t
    have hμ₀_zero : ENNReal.ofReal (Real.exp (-(1 / (n : ℝ)))) ≤ μ₀ {0} := by
      dsimp only [μ₀, τ]
      rw [levyKhintchineSemigroup_compoundPoisson ν h0 t, compoundPoissonSemigroup_apply_eq_tsum,
        show ν.real Set.univ = 1 by simp [ν], one_mul,
        show (t : ℝ) = 1 / (n : ℝ) from Real.coe_toNNReal _ (by positivity),
        show ENNReal.ofReal (Real.exp (-(1 / (n : ℝ)))) =
          ENNReal.ofReal (Real.exp (-(1 / (n : ℝ))) * (1 / (n : ℝ)) ^ 0 / (Nat.factorial 0 : ℝ)) *
            (ProbabilityTheory.cond ν Set.univ).convolutionPower 0 {0} by
          rw [Measure.convolutionPower_zero]; simp]
      exact le_tsum (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-(1 / (n : ℝ))) *
        (1 / (n : ℝ)) ^ k / (k.factorial : ℝ)) *
          (ProbabilityTheory.cond ν Set.univ).convolutionPower k {0}) 0
    have hreal_zero := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ₀ {0})).mp hμ₀_zero
    have hexp_pow : Real.exp (-1) ≤ (μ₀ {0}).toReal ^ n :=
      (by rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne'] :
        Real.exp (-1) = (Real.exp (-(1 / (n : ℝ)))) ^ n).le.trans
        (pow_le_pow_left₀ (Real.exp_pos _).le hreal_zero n)
    exact (prob_empOracleStart_le_one_sub_all_zero hn μ₀ (by norm_num [c])).trans (by linarith)
  refine ⟨fun n hn ↦ ?_, fun htend ↦ absurd
    (le_of_tendsto htend (eventually_atTop.mpr ⟨1, hp_le⟩)) (by linarith [Real.exp_pos (-1)])⟩
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hlt := Real.exp_lt_exp.mpr
    (by dsimp only [c]; nlinarith only [h1n] : -2 * (c + 1) ^ 2 * (n : ℝ) < -1)
  exact (hp_le n hn).trans_lt (by linarith only [hlt])

/-- Zero-triplet counterexample to `\label{whpstochasticerror}`: for `τ = 0` and any `c ∈ (0, 1)`,
the data-driven start event has probability `0 < 1 - exp(-2(c+1)² n)` for all `n ≥ 1`. -/
theorem whpstochasticerror_zero_counterexample {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    let τ : LevyTriplet 2 := LevyTriplet.gaussian 0 0 Matrix.PosSemidef.zero
    (Measure.pi fun _ : Fin n ↦
      levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal).real
        {ω | ‖empiricalCharFun2D (fun j ↦ ω j)
          (diagVec (empOracleStart (fun j ↦ ω j) c))‖ ≤ c} = 0 ∧
      (0 : ℝ) < 1 - Real.exp (-2 * (c + 1) ^ 2 * (n : ℝ)) := by
  intro τ
  have hzero : levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal = Measure.dirac 0 := by
    refine (levyKhintchineSemigroup_eq_of_charFun fun u ↦ ?_).symm
    have hexp : levyKhintchineExponent τ u = 0 := by
      dsimp only [τ]; rw [levyKhintchineExponent_gaussian]; simp
    rw [charFun_dirac, hexp, mul_zero, Complex.exp_zero, inner_zero_left, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]
  have hp_le := prob_empOracleStart_le_one_sub_all_zero hn
    (levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal) hc1
  rw [show (levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal {0}).toReal = 1 by
    rw [hzero, Measure.dirac_apply_of_mem (Set.mem_singleton 0), ENNReal.toReal_one],
    one_pow, sub_self] at hp_le
  have hneg : -2 * (c + 1) ^ 2 * (n : ℝ) < 0 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have : 0 < 2 * (c + 1) ^ 2 * (n : ℝ) := by positivity
    linarith
  exact ⟨le_antisymm hp_le measureReal_nonneg, by linarith [Real.exp_lt_one_iff.mpr hneg]⟩

/-- Attainment specification for `empOracleStart`: when `1 ≤ n`, `c < 1`, and some
`U₀ > 0` satisfies `‖empiricalCharFun2D Y (diagVec U₀)‖ ≤ c`, the infimum `empOracleStart Y c`
is strictly positive and attains `‖empiricalCharFun2D Y (diagVec (empOracleStart Y c))‖ = c`. -/
theorem empOracleStart_spec_of_exists {n : ℕ} (hn : 1 ≤ n)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc1 : c < 1)
    (hex : ∃ U₀ > 0, ‖empiricalCharFun2D Y (diagVec U₀)‖ ≤ c) :
    0 < empOracleStart Y c ∧ ‖empiricalCharFun2D Y (diagVec (empOracleStart Y c))‖ = c := by
  have hemp_cont : Continuous (empiricalCharFun2D Y) := by
    rw [show empiricalCharFun2D Y = fun u ↦
        (n : ℂ)⁻¹ * ∑ j : Fin n, Complex.exp ((⟪u, Y j⟫ : ℂ) * Complex.I) from
      funext (empiricalCharFun2D_def Y)]; fun_prop
  have hf0 : ‖empiricalCharFun2D Y (diagVec 0)‖ = 1 := by
    have : diagVec 0 = 0 := by ext i; simp
    simp [this, empiricalCharFun2D_zero_freq (by omega : n ≠ 0)]
  exact (empOracleStart_def Y c).symm ▸ continuous_oracleStart_eq
    (hemp_cont.comp continuous_diagVec).norm hf0 hc1 hex

private lemma integral_proj_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℂ} (hZ_meas : Measurable Z) (hZ_bdd : ∀ ω, ‖Z ω‖ ≤ 1)
    {m : ℂ} (hm_eq : ∫ ω, Z ω ∂μ = m) (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
    Integrable (fun ω ↦ (L (Z ω)) ^ 2) μ ∧
      ∫ ω, (L (Z ω - m)) ^ 2 ∂μ ≤ ∫ ω, (L (Z ω)) ^ 2 ∂μ := by
  have hZ_int := Integrable.of_bound (μ := μ) hZ_meas.aestronglyMeasurable 1 (ae_of_all μ hZ_bdd)
  have hL_sq : Integrable (fun ω ↦ (L (Z ω)) ^ 2) μ := Integrable.of_bound
    ((L.continuous.measurable.comp hZ_meas).pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) ((hL _).trans (hZ_bdd ω)) 2).trans_eq (one_pow 2))
  refine ⟨hL_sq, ?_⟩
  rw [show (fun ω ↦ (L (Z ω - m)) ^ 2) =
        fun ω ↦ ((L (Z ω)) ^ 2 - (2 * L m) * L (Z ω)) + (L m) ^ 2 from
      funext fun ω ↦ by rw [L.map_sub]; ring,
    integral_add (f := fun ω ↦ (L (Z ω)) ^ 2 - (2 * L m) * L (Z ω)) (g := fun _ ↦ (L m) ^ 2)
      (hL_sq.sub ((L.integrable_comp hZ_int).const_mul _)) (integrable_const _),
    integral_sub (f := fun ω ↦ (L (Z ω)) ^ 2) (g := fun ω ↦ (2 * L m) * L (Z ω))
      hL_sq ((L.integrable_comp hZ_int).const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul, L.integral_comp_comm hZ_int,
    hm_eq]
  nlinarith [sq_nonneg (L m)]

private lemma integral_norm_cexp_sub_charFun_sq_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    {Y : Ω → EuclideanSpace ℝ (Fin 2)} (hY_meas : Measurable Y) (hY_law : HasLaw Y μ₀ μ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    let X : Ω → ℂ := fun ω ↦ Complex.exp ((⟪u, Y ω⟫ : ℂ) * Complex.I) - charFun μ₀ u
    ∫ ω, (X ω).re ^ 2 ∂μ + ∫ ω, (X ω).im ^ 2 ∂μ ≤ 1 := by
  intro X
  let Z : Ω → ℂ := fun ω ↦ Complex.exp ((⟪u, Y ω⟫ : ℂ) * Complex.I)
  have hZ_meas : Measurable Z := by dsimp only [Z]; fun_prop
  have hZ_bdd : ∀ ω, ‖Z ω‖ ≤ 1 := fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le
  have hm_eq : ∫ ω, Z ω ∂μ = charFun μ₀ u := by
    rw [show Z = (fun x ↦ Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I)) ∘ Y from
        funext fun ω ↦ by simp [Z, real_inner_comm],
      hY_law.integral_comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I)).aestronglyMeasurable, ← charFun_apply]
  obtain ⟨hre_sq, hre_le⟩ :=
    integral_proj_sub_sq_le hZ_meas hZ_bdd hm_eq Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨him_sq, him_le⟩ :=
    integral_proj_sub_sq_le hZ_meas hZ_bdd hm_eq Complex.imCLM Complex.abs_im_le_norm
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre_sq hre_le him_sq him_le
  have hsum_eq : ∫ ω, (Z ω).re ^ 2 ∂μ + ∫ ω, (Z ω).im ^ 2 ∂μ = 1 := by
    rw [← integral_add hre_sq him_sq, show (fun ω ↦ (Z ω).re ^ 2 + (Z ω).im ^ 2) =
        fun _ ↦ (1 : ℝ) from funext fun ω ↦ by
      have h1 := Complex.norm_exp_ofReal_mul_I ⟪u, Y ω⟫
      dsimp only [Z]; simp only [sq]
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow],
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  change ∫ ω, (Z ω - charFun μ₀ u).re ^ 2 ∂μ + ∫ ω, (Z ω - charFun μ₀ u).im ^ 2 ∂μ ≤ 1
  linarith

/-- General repaired high-probability data-driven oracle-start bound via `lemma_bernstein`:
whenever `∃ U₀ > 0, ‖charFun μ₀ (diagVec U₀)‖ ≤ c / 2` (`0 < c < 1`), `0 < empOracleStart` and
`‖φ̂_n(empOracleStart)‖ ≤ c` hold with probability `≥ 1 - 2 * exp(-(c² n) / (16 * (1 + c)))`. -/
theorem whpstochasticerror_repaired_of_exists {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {μ₀ : Measure (EuclideanSpace ℝ (Fin 2))}
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)}
    (hY_meas : ∀ j, Measurable (Y j)) (hY_law : ∀ j, HasLaw (Y j) μ₀ μ)
    (hY_indep : iIndepFun Y μ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {U₀ : ℝ} (hU₀_pos : 0 < U₀) (hφ₀ : ‖charFun μ₀ (diagVec U₀)‖ ≤ c / 2) :
    1 - 2 * Real.exp (-(c ^ 2 * (n : ℝ) / (16 * (1 + c)))) ≤
      μ.real {ω | 0 < empOracleStart (fun j ↦ Y j ω) c ∧
        ‖empiricalCharFun2D (fun j ↦ Y j ω)
          (diagVec (empOracleStart (fun j ↦ Y j ω) c))‖ ≤ c} := by
  let u₀ := diagVec U₀
  let X : Fin n → Ω → ℂ := fun j ω ↦ Complex.exp ((⟪u₀, Y j ω⟫ : ℂ) * Complex.I) - charFun μ₀ u₀
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((⟪u₀, x⟫ : ℂ) * Complex.I) - charFun μ₀ u₀).measurable.comp (hY_meas j)
  have hX_indep : iIndepFun X μ := hY_indep.comp
    (fun _ x ↦ Complex.exp ((⟪u₀, x⟫ : ℂ) * Complex.I) - charFun μ₀ u₀) (fun _ ↦ by fun_prop)
  have hX_mean : ∀ j, ∫ ω, X j ω ∂μ = 0 := fun j ↦ by
    have hZ_int : Integrable (fun ω ↦ Complex.exp ((⟪u₀, Y j ω⟫ : ℂ) * Complex.I)) μ :=
      Integrable.of_bound (μ := μ) ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp ((⟪u₀, x⟫ : ℂ) * Complex.I)).measurable.comp
        (hY_meas j)).aestronglyMeasurable 1
        (ae_of_all μ fun ω ↦ (Complex.norm_exp_ofReal_mul_I _).le)
    dsimp only [X]
    rw [integral_sub hZ_int (integrable_const _), integral_const, probReal_univ, one_smul,
      show (fun ω ↦ Complex.exp ((⟪u₀, Y j ω⟫ : ℂ) * Complex.I)) =
        (fun x ↦ Complex.exp ((⟪x, u₀⟫ : ℂ) * Complex.I)) ∘ Y j from
        funext fun ω ↦ by simp [real_inner_comm],
      (hY_law j).integral_comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((⟪x, u₀⟫ : ℂ) * Complex.I)).aestronglyMeasurable, ← charFun_apply, sub_self]
  have hX_bdd : ∀ j, ∀ᵐ ω ∂μ, ‖X j ω‖ ≤ 2 := fun j ↦ ae_of_all _ fun ω ↦ (norm_sub_le _ _).trans
    (by have : ‖charFun μ₀ u₀‖ ≤ c / 2 := hφ₀
        linarith [(Complex.norm_exp_ofReal_mul_I ⟪u₀, Y j ω⟫).le])
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let k : ℝ := (n : ℝ) * (c / 2)
  have hbern := lemma_bernstein hX_meas hX_indep hX_mean (R := 2) (by norm_num) hX_bdd
    (k := k) (by dsimp only [k]; positivity)
  have hV_le : ∫ ω, ‖∑ j : Fin n, X j ω‖ ^ 2 ∂μ ≤ (n : ℝ) := by
    rw [integral_norm_sum_sq_eq_sum_re_im hX_meas hX_indep hX_mean
        fun j ↦ MemLp.of_bound (hX_meas j).aestronglyMeasurable 2 (hX_bdd j),
      ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun j _ ↦
      integral_norm_cexp_sub_charFun_sq_le_one (hY_meas j) (hY_law j) u₀).trans_eq (by simp)
  have hexp_le : 2 * Real.exp (-(k ^ 2 / (4 * ((∫ ω, ‖∑ j : Fin n, X j ω‖ ^ 2 ∂μ) + k * 2)))) ≤
      2 * Real.exp (-(c ^ 2 * (n : ℝ) / (16 * (1 + c)))) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)
    have hdiv := div_le_div_of_nonneg_left (sq_nonneg k) (mul_pos (by norm_num)
      (add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _)
        (by dsimp only [k]; positivity))) (by dsimp only [k]; nlinarith :
      4 * ((∫ ω, ‖∑ j : Fin n, X j ω‖ ^ 2 ∂μ) + k * 2) ≤ 4 * ((n : ℝ) * (1 + c)))
    rwa [show k ^ 2 / (4 * ((n : ℝ) * (1 + c))) = c ^ 2 * (n : ℝ) / (16 * (1 + c)) by
      dsimp only [k]; field_simp [hn_pos.ne', (by positivity : (0 : ℝ) < 1 + c)]; ring] at hdiv
  let E : Set Ω := {ω | k ≤ ‖∑ j : Fin n, X j ω‖}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const ((Finset.univ.measurable_sum fun j _ ↦ hX_meas j).norm)
  have hE_tail := hbern.trans hexp_le
  have hsub : Eᶜ ⊆ {ω | 0 < empOracleStart (fun j ↦ Y j ω) c ∧
      ‖empiricalCharFun2D (fun j ↦ Y j ω)
        (diagVec (empOracleStart (fun j ↦ Y j ω) c))‖ ≤ c} := fun ω hω ↦ by
    have hdiff_eq : empiricalCharFun2D (fun j ↦ Y j ω) u₀ - charFun μ₀ u₀ =
        (n : ℂ)⁻¹ * ∑ j : Fin n, X j ω := by
      rw [empiricalCharFun2D_def]; dsimp only [X]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
        one_mul]
    have hdiff_lt : ‖empiricalCharFun2D (fun j ↦ Y j ω) u₀ - charFun μ₀ u₀‖ < c / 2 := by
      rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_natCast]
      have h1 := mul_lt_mul_of_pos_left (not_le.mp hω) (inv_pos.mpr hn_pos)
      rwa [show (n : ℝ)⁻¹ * k = c / 2 by dsimp only [k]; field_simp [hn_pos.ne']] at h1
    have hspec := empOracleStart_spec_of_exists hn (fun j ↦ Y j ω) hc1 ⟨U₀, hU₀_pos,
      by linarith [norm_le_norm_sub_add (empiricalCharFun2D (fun j ↦ Y j ω) u₀) (charFun μ₀ u₀)]⟩
    exact ⟨hspec.1, hspec.2.le⟩
  have hEc : 1 - μ.real E = μ.real Eᶜ := by rw [measureReal_compl hE_meas, probReal_univ]
  exact (sub_le_sub_left hE_tail 1).trans (hEc.symm ▸ measureReal_mono hsub)

/-- Repaired exponential tail bound (`\label{whpstochasticerror}`, `L752-770`) for any Lévy
triplet with `0 < covSum τ.cov` and any i.i.d. sample `Y` with law
`levyKhintchineSemigroup τ (1 / n)`. -/
theorem whpstochasticerror_repaired_of_cov_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ : LevyTriplet 2} (hc_cov : 0 < covSum τ.cov)
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → EuclideanSpace ℝ (Fin 2)}
    (hY_meas : ∀ j, Measurable (Y j))
    (hY_law : ∀ j, HasLaw (Y j) (levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal) μ)
    (hY_indep : iIndepFun Y μ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    1 - 2 * Real.exp (-(c ^ 2 * (n : ℝ) / (16 * (1 + c)))) ≤
      μ.real {ω | 0 < empOracleStart (fun j ↦ Y j ω) c ∧
        ‖empiricalCharFun2D (fun j ↦ Y j ω)
          (diagVec (empOracleStart (fun j ↦ Y j ω) c))‖ ≤ c} := by
  obtain ⟨hU₀_pos, hφ₀⟩ :=
    norm_trueCharFun_diagVec_le_of_pos hc_cov hn (c := c / 2) (half_pos hc0) (by linarith)
  exact whpstochasticerror_repaired_of_exists hn hY_meas hY_law hY_indep hc0 hc1 hU₀_pos
    (by simpa [trueCharFun_def] using hφ₀)

/-- Repaired high-probability Lemma `\label{whpstochasticerror}` (`L752-770`): whenever
`0 < covSum τ.cov` and `0 < c < 1`, on the canonical product spaces
`Measure.pi (fun _ : Fin n ↦ levyKhintchineSemigroup τ (1 / n))` the event
`0 < empOracleStart Y c ∧ ‖φ̂_n(empOracleStart Y c)‖ ≤ c` holds with probability at least
`1 - 2 * exp(-(c² n) / (16 * (1 + c)))` for every `n ≥ 1`, and tends to `1` as `n → ∞`. -/
theorem lemma_whpstochasticerror_repaired {τ : LevyTriplet 2} (hc_cov : 0 < covSum τ.cov)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let p : ℕ → ℝ := fun n ↦
      (Measure.pi fun _ : Fin n ↦
        levyKhintchineSemigroup τ (1 / (n : ℝ)).toNNReal).real
          {ω | 0 < empOracleStart (fun j ↦ ω j) c ∧
            ‖empiricalCharFun2D (fun j ↦ ω j)
              (diagVec (empOracleStart (fun j ↦ ω j) c))‖ ≤ c}
    (∀ n : ℕ, 1 ≤ n → 1 - 2 * Real.exp (-(c ^ 2 * (n : ℝ) / (16 * (1 + c)))) ≤ p n) ∧
      Tendsto p atTop (𝓝 1) := by
  intro p
  have hp_ge : ∀ n : ℕ, 1 ≤ n →
      1 - 2 * Real.exp (-(c ^ 2 * (n : ℝ) / (16 * (1 + c)))) ≤ p n := fun n hn ↦
    whpstochasticerror_repaired_of_cov_pos hc_cov hn (fun j ↦ measurable_pi_apply j)
      (fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩)
      (iIndepFun_pi fun _ ↦ aemeasurable_id) hc0 hc1
  have h_lower : Tendsto (fun n : ℕ ↦
      1 - 2 * Real.exp (-(c ^ 2 * (n : ℝ) / (16 * (1 + c))))) atTop (𝓝 1) := by
    have hmul := Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (by positivity : 0 < c ^ 2 / (16 * (1 + c)))) tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(c ^ 2 * (n : ℝ) / (16 * (1 + c)))))
        atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hmul).congr fun n ↦ by
        simp only [Function.comp_apply]; congr 1; ring
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hexp)
  exact ⟨hp_ge, tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, hp_ge⟩) (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩

end Papers.arxiv_2011_12697
