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

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 3: Characteristic Modulus, Error Decomposition, Co-Jump Class, and Lepskiĭ Rules

Formalization of Section 3 (`\label{sec:adaptive}` and `\label{sec:lepski}`) together with
the Lévy–Khintchine characteristic modulus (`\label{cf}`) and deterministic bias bound
(`\label{det}`) of Katerina Papagiannouli, *A Lepskiĭ-type stopping rule for the covariance
estimation of multi-dimensional Lévy processes* (`arXiv:2011.12697`), under standard Lean axioms.

## Main declarations

* Nonvanishing, continuity, and exact Lévy–Khintchine modulus of the true characteristic function
  (`trueCharFun_ne_zero`, `norm_trueCharFun_pos`, `continuous_trueCharFun`,
  `norm_trueCharFun_eq_exp_cov_jump`, `norm_trueCharFun_diagVec`, `norm_trueCharFun_gaussian`),
  co-jump class `InLevyCoJumpClass` basic API, and genuine bivariate compound Poisson + Gaussian
  witness (`nonvacuity_inLevyCoJumpClass`).
* Counterexample to the literal error decomposition `\label{biasvar}` when one empirical
  characteristic function vanishes (`exists_errordecomposition_counterexample`), faithful proof
  on the joint nonvanishing locus (`errordecomposition_eq_on_nonzero`,
  `errordecomposition_on_nonzero`), unconditional repaired decomposition
  (`repairedStochasticError`, `repaired_errordecomposition_eq`, `repaired_errordecomposition`),
  and deterministic bias bound `\label{det}` (`deterministicError_eq_jump_sin`,
  `deterministicError_abs_le_detErrorEnvelope`).
* Lepskiĭ stopping bounds (`lepskiStoppingIndex1_le`, `lepskiStoppingIndex2_le`), triangle
  inequality (`remark_trian`), optimal-rate oracle bound (`lemma_errorthm`), and non-vacuity
  witness (`nonvacuity_lepski_errorthm`).
* Literal algorithm loop-termination and sign-reversal bugs (`algo1LiteralNext`,
  `algo1_literal_infinite_loop_bug`, `algo2LiteralAccept`, `algo2LiteralIndex`,
  `algo2_literal_condition_bug`) together with corrected finite-horizon loops (`algo1Run`,
  `algo2Run`) matching `lepskiStoppingIndex1` and `lepskiStoppingIndex2`
  (`algo1Run_eq_lepskiStoppingIndex1`, `algo2Run_eq_lepskiStoppingIndex2`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2011_12697

/-! ### 1. True Characteristic Function Modulus and Co-Jump Class API -/

/-- The true high-frequency Lévy–Khintchine characteristic function never vanishes. -/
theorem trueCharFun_ne_zero (τ : LevyTriplet 2) (n : ℕ) (u : EuclideanSpace ℝ (Fin 2)) :
    trueCharFun τ n u ≠ 0 := by
  rw [trueCharFun_def, charFun_levyKhintchineSemigroup]
  exact Complex.exp_ne_zero _

/-- The modulus of `trueCharFun τ n u` is strictly positive everywhere. -/
theorem norm_trueCharFun_pos (τ : LevyTriplet 2) (n : ℕ) (u : EuclideanSpace ℝ (Fin 2)) :
    0 < ‖trueCharFun τ n u‖ :=
  norm_pos_iff.mpr (trueCharFun_ne_zero τ n u)

/-- Continuity of `u ↦ trueCharFun τ n u`. -/
theorem continuous_trueCharFun (τ : LevyTriplet 2) (n : ℕ) :
    Continuous (trueCharFun τ n) := by
  rw [show trueCharFun τ n = fun u ↦
      Complex.exp ((((1 / (n : ℝ)).toNNReal : ℝ≥0) : ℂ) * levyKhintchineExponent τ u) from
    funext fun u ↦ by rw [trueCharFun_def, charFun_levyKhintchineSemigroup]]
  exact Complex.continuous_exp.comp (continuous_const.mul (continuous_levyKhintchineExponent τ))

private lemma re_levyKhintchineKernel (u x : EuclideanSpace ℝ (Fin 2)) :
    (levyKhintchineKernel u x).re = -(1 - Real.cos ⟪u, x⟫) := by
  simp only [levyKhintchineKernel_def, Complex.sub_re, Complex.one_re,
    Complex.exp_ofReal_mul_I_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, sub_zero, real_inner_comm]
  ring

/-- Integrability of `x ↦ 1 - cos ⟨u, x⟩` under any Lévy measure `F` on `ℝ²`. -/
theorem integrable_one_sub_cos_of_isLevyMeasure {F : Measure (EuclideanSpace ℝ (Fin 2))}
    (hF : IsLevyMeasure F) (u : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - Real.cos ⟪u, x⟫) F := by
  have hk := Complex.reCLM.integrable_comp (integrable_levyKhintchineKernel hF u)
  rw [show (fun x ↦ 1 - Real.cos ⟪u, x⟫) = fun x ↦ -(Complex.reCLM (levyKhintchineKernel u x))
    from funext fun x ↦ by simp [re_levyKhintchineKernel]]
  exact hk.neg

private lemma re_integral_levyKhintchineKernel {F : Measure (EuclideanSpace ℝ (Fin 2))}
    (hF : IsLevyMeasure F) (u : EuclideanSpace ℝ (Fin 2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2), levyKhintchineKernel u x ∂F).re =
      -(1 / 2 : ℝ) * levyJumpCosIntegral F u := by
  have hcomm := (Complex.reCLM.integral_comp_comm (integrable_levyKhintchineKernel hF u)).symm
  simp only [Complex.reCLM_apply] at hcomm
  rw [hcomm, show (fun x ↦ (levyKhintchineKernel u x).re) = fun x ↦ -(1 - Real.cos ⟪u, x⟫)
    from funext (re_levyKhintchineKernel u), integral_neg, levyJumpCosIntegral_def]
  ring

/-- Lévy–Khintchine characteristic modulus (`\label{cf}`, `L660`):
`‖trueCharFun τ n u‖ = exp (-((⟨Cu, u⟩ + h(u)) / (2n)))` for `1 ≤ n`. -/
theorem norm_trueCharFun_eq_exp_cov_jump (τ : LevyTriplet 2) {n : ℕ} (hn : 1 ≤ n)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ‖trueCharFun τ n u‖ =
      Real.exp (-((u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp + levyJumpCosIntegral τ.levyMeasure u) /
        (2 * (n : ℝ)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [trueCharFun_def, charFun_levyKhintchineSemigroup, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Real.coe_toNNReal _ (by positivity), levyKhintchineExponent_def]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, zero_sub,
    re_integral_levyKhintchineKernel τ.isLevyMeasure u]
  congr 1; field_simp [hn_pos.ne']; ring

/-- Exact characteristic modulus on the diagonal `diagVec U`. -/
theorem norm_trueCharFun_diagVec (τ : LevyTriplet 2) {n : ℕ} (hn : 1 ≤ n) (U : ℝ) :
    ‖trueCharFun τ n (diagVec U)‖ =
      Real.exp (-((covSum τ.cov * U ^ 2 + levyJumpCosIntegral τ.levyMeasure (diagVec U)) /
        (2 * (n : ℝ)))) := by
  rw [norm_trueCharFun_eq_exp_cov_jump τ hn (diagVec U), diagVec_quadForm_eq_covSum]

/-- Exact characteristic modulus of a Gaussian Lévy triplet. -/
theorem norm_trueCharFun_gaussian (b : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Q.PosSemidef) {n : ℕ} (hn : 1 ≤ n) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖trueCharFun (LevyTriplet.gaussian b Q hQ) n u‖ =
      Real.exp (-(u.ofLp ⬝ᵥ Q.mulVec u.ofLp / (2 * (n : ℝ)))) := by
  rw [norm_trueCharFun_eq_exp_cov_jump (LevyTriplet.gaussian b Q hQ) hn u,
    LevyTriplet.gaussian_cov, LevyTriplet.gaussian_levyMeasure, levyJumpCosIntegral_def]
  simp

/-- The Gaussian covariance matrix of a `LevyTriplet` is symmetric. -/
theorem levyTriplet_cov_symm {d : ℕ} (τ : LevyTriplet d) : τ.cov.IsSymm :=
  τ.cov_posSemidef.isHermitian

/-- Nonnegativity of `covRowInfNorm`. -/
theorem covRowInfNorm_nonneg (C : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ covRowInfNorm C := by
  rw [covRowInfNorm_def]
  exact le_max_of_le_left (abs_nonneg _)

/-- Row-sum bound `|C 0 0 + C 0 1| ≤ covRowInfNorm C`. -/
theorem abs_cov_row0_le_covRowInfNorm (C : Matrix (Fin 2) (Fin 2) ℝ) :
    |C 0 0 + C 0 1| ≤ covRowInfNorm C := by
  rw [covRowInfNorm_def]
  exact le_max_left _ _

/-- Row-sum bound `|C 1 0 + C 1 1| ≤ covRowInfNorm C`. -/
theorem abs_cov_row1_le_covRowInfNorm (C : Matrix (Fin 2) (Fin 2) ℝ) :
    |C 1 0 + C 1 1| ≤ covRowInfNorm C := by
  rw [covRowInfNorm_def]
  exact le_max_right _ _

/-- The sum of entries `covSum C` is bounded by `2 * covRowInfNorm C`. -/
theorem abs_covSum_le_two_mul_covRowInfNorm (C : Matrix (Fin 2) (Fin 2) ℝ) :
    |covSum C| ≤ 2 * covRowInfNorm C := by
  rw [covSum_def]
  have hsum : C 0 0 + C 0 1 + C 1 0 + C 1 1 = (C 0 0 + C 0 1) + (C 1 0 + C 1 1) := by ring
  rw [hsum]
  calc
    |(C 0 0 + C 0 1) + (C 1 0 + C 1 1)|
        ≤ |C 0 0 + C 0 1| + |C 1 0 + C 1 1| := abs_add_le _ _
    _ ≤ covRowInfNorm C + covRowInfNorm C :=
      add_le_add (abs_cov_row0_le_covRowInfNorm C) (abs_cov_row1_le_covRowInfNorm C)
    _ = 2 * covRowInfNorm C := by ring

/-- Positivity of `M` from `InLevyCoJumpClass M r τ`. -/
theorem inLevyCoJumpClass_pos {M r : ℝ} {τ : LevyTriplet 2} (h : InLevyCoJumpClass M r τ) :
    0 < M :=
  (inLevyCoJumpClass_iff.mp h).1

/-- Nonnegativity of `r` from `InLevyCoJumpClass M r τ`. -/
theorem inLevyCoJumpClass_r_nonneg {M r : ℝ} {τ : LevyTriplet 2}
    (h : InLevyCoJumpClass M r τ) : 0 ≤ r :=
  (inLevyCoJumpClass_iff.mp h).2.1

/-- Strict upper bound `r < 2` from `InLevyCoJumpClass M r τ`. -/
theorem inLevyCoJumpClass_r_lt_two {M r : ℝ} {τ : LevyTriplet 2}
    (h : InLevyCoJumpClass M r τ) : r < 2 :=
  (inLevyCoJumpClass_iff.mp h).2.2.1

/-- Jump co-activity integrability from `InLevyCoJumpClass M r τ`. -/
theorem inLevyCoJumpClass_integrable {M r : ℝ} {τ : LevyTriplet 2}
    (h : InLevyCoJumpClass M r τ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)))
      τ.levyMeasure :=
  (inLevyCoJumpClass_iff.mp h).2.2.2.1

/-- Covariance row-sum norm is strictly below `M` for any `τ` in `InLevyCoJumpClass M r τ`. -/
theorem inLevyCoJumpClass_covRowInfNorm_lt {M r : ℝ} {τ : LevyTriplet 2}
    (h : InLevyCoJumpClass M r τ) : covRowInfNorm τ.cov < M := by
  have hbound := (inLevyCoJumpClass_iff.mp h).2.2.2.2
  have hint_nonneg :
      0 ≤ ∫ x : EuclideanSpace ℝ (Fin 2), min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)) ∂τ.levyMeasure :=
    integral_nonneg fun x ↦ le_min zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
  linarith

/-- Monotonicity of `InLevyCoJumpClass M r τ` in the radius bound `M`. -/
theorem inLevyCoJumpClass_mono {M M' r : ℝ} {τ : LevyTriplet 2}
    (h : InLevyCoJumpClass M r τ) (hMM' : M ≤ M') : InLevyCoJumpClass M' r τ := by
  rw [inLevyCoJumpClass_iff] at h ⊢
  rcases h with ⟨hM, hr0, hr2, hint, hlt⟩
  exact ⟨lt_of_lt_of_le hM hMM', hr0, hr2, hint, lt_of_lt_of_le hlt hMM'⟩

/-- Membership criterion for finite-activity Lévy triplets in `InLevyCoJumpClass M r τ`. -/
theorem inLevyCoJumpClass_of_isFiniteMeasure {M r : ℝ} {τ : LevyTriplet 2}
    (hfin : IsFiniteMeasure τ.levyMeasure) (hM : 0 < M) (hr0 : 0 ≤ r) (hr2 : r < 2)
    (hlt : covRowInfNorm τ.cov +
      ∫ x : EuclideanSpace ℝ (Fin 2), min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)) ∂τ.levyMeasure < M) :
    InLevyCoJumpClass M r τ := by
  rw [inLevyCoJumpClass_iff]
  refine ⟨hM, hr0, hr2, ?_, hlt⟩
  have hcont_prod : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 * x 1| :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).mul
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).abs
  have hcont_pow : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 * x 1| ^ (r / 2) := by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · simp only [zero_div, Real.rpow_zero]
      exact continuous_const
    · exact hcont_prod.rpow_const fun x ↦ Or.inr (by positivity)
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)) :=
    continuous_const.min hcont_pow
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_min zero_le_one (Real.rpow_nonneg (abs_nonneg _) _))]
  exact min_le_left _ _

/-- Membership criterion for purely Gaussian triplets in `InLevyCoJumpClass M r`. -/
theorem inLevyCoJumpClass_gaussian {M r : ℝ} {b : EuclideanSpace ℝ (Fin 2)}
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosSemidef) (hM : 0 < M) (hr0 : 0 ≤ r) (hr2 : r < 2)
    (hlt : covRowInfNorm Q < M) :
    InLevyCoJumpClass M r (LevyTriplet.gaussian b Q hQ) := by
  have hfin : IsFiniteMeasure (LevyTriplet.gaussian b Q hQ).levyMeasure := by
    rw [LevyTriplet.gaussian_levyMeasure]
    infer_instance
  refine inLevyCoJumpClass_of_isFiniteMeasure hfin hM hr0 hr2 ?_
  simpa using hlt

/-- Genuine non-vacuity witness for `InLevyCoJumpClass`: a bivariate compound Poisson + Gaussian
Lévy triplet with nonzero off-diagonal covariance `τ.cov 0 1 ≠ 0`, nonzero jump measure
`τ.levyMeasure ≠ 0`, and positive co-jump activity `r > 0`. -/
theorem nonvacuity_inLevyCoJumpClass :
    ∃ (M r : ℝ) (τ : LevyTriplet 2),
      0 < r ∧ τ.cov 0 1 ≠ 0 ∧ τ.levyMeasure ≠ 0 ∧ InLevyCoJumpClass M r τ := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  have hQ_herm : Q.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ : Q.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hQ_herm, fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Q,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : x 0 * (2 * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 2 * x 1) =
        (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by ring
    rw [hsq]
    positivity
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = 1 := rfl
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [hv0] at h0
  have h0 : (Measure.dirac v) ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    (isLevyMeasure_dirac hv_ne).measure_singleton_zero
  let τ : LevyTriplet 2 :=
    (LevyTriplet.gaussian 0 Q hQ).add (LevyTriplet.compoundPoisson (Measure.dirac v) h0)
  refine ⟨5, 1, τ, zero_lt_one, ?_, ?_, ?_⟩
  · simp [τ, Q]
  · intro hzero
    have huniv := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ Set.univ) hzero
    simp [τ] at huniv
  · have hmeas_fin : IsFiniteMeasure τ.levyMeasure := by
      simp only [τ, LevyTriplet.add_levyMeasure, LevyTriplet.gaussian_levyMeasure, zero_add,
        LevyTriplet.compoundPoisson_levyMeasure]
      infer_instance
    refine inLevyCoJumpClass_of_isFiniteMeasure hmeas_fin (by norm_num) zero_le_one (by norm_num) ?_
    have hcov : covRowInfNorm τ.cov = 3 := by
      rw [covRowInfNorm_def]
      have h00 : τ.cov 0 0 = 2 := by simp [τ, Q]
      have h01 : τ.cov 0 1 = 1 := by simp [τ, Q]
      have h10 : τ.cov 1 0 = 1 := by simp [τ, Q]
      have h11 : τ.cov 1 1 = 2 := by simp [τ, Q]
      rw [h00, h01, h10, h11]
      norm_num
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        min (1 : ℝ) (|x 0 * x 1| ^ ((1 : ℝ) / 2)) :=
      continuous_const.min
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).mul
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).abs.rpow_const fun _ ↦
            Or.inr (by norm_num))
    have hint : ∫ x : EuclideanSpace ℝ (Fin 2),
        min (1 : ℝ) (|x 0 * x 1| ^ ((1 : ℝ) / 2)) ∂τ.levyMeasure = 1 := by
      simp only [τ, LevyTriplet.add_levyMeasure, LevyTriplet.gaussian_levyMeasure, zero_add,
        LevyTriplet.compoundPoisson_levyMeasure]
      rw [integral_dirac' _ v hcont.stronglyMeasurable]
      simp [hv0, hv1]
    rw [hcov, hint]
    norm_num

/-! ### 2. Error Decomposition (`\label{errordecomposition}`): Counterexample & Repair -/

/-- Counterexample showing the literal error inequality `\label{biasvar}` fails when
`empiricalCharFun2D Y (antiDiagVec U) = 0` and `empiricalCharFun2D Y (diagVec U) ≠ 0`
(`‖pDiag‖ ≠ 1`), even for standard Gaussian `τ ∈ InLevyCoJumpClass 2 0` with `n = 2` and
`U = 1`. -/
theorem exists_errordecomposition_counterexample :
    ∃ (τ : LevyTriplet 2) (n : ℕ) (U : ℝ) (Y : Fin n → EuclideanSpace ℝ (Fin 2)),
      2 ≤ n ∧ 0 < U ∧ InLevyCoJumpClass 2 0 τ ∧
        empiricalCharFun2D Y (antiDiagVec U) = 0 ∧
        empiricalCharFun2D Y (diagVec U) ≠ 0 ∧
        deterministicError τ n U = 0 ∧
        stochasticError Y (trueCharFun τ n) U = 0 ∧
        |spectralCovEst Y U - τ.cov 0 1| = Real.log 2 / 2 ∧
        |stochasticError Y (trueCharFun τ n) U| + |deterministicError τ n U| <
          |spectralCovEst Y U - τ.cov 0 1| := by
  let τ : LevyTriplet 2 := LevyTriplet.gaussian 0 1 Matrix.PosSemidef.one
  let y1 : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3 * Real.pi / 4, -(Real.pi / 4)]
  let Y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, y1]
  have hin : InLevyCoJumpClass 2 0 τ := by
    refine inLevyCoJumpClass_gaussian Matrix.PosSemidef.one two_pos le_rfl two_pos ?_
    rw [covRowInfNorm_def]
    simp only [Matrix.one_apply_eq, Fin.isValue, Matrix.one_apply_ne, ne_eq, zero_ne_one,
      not_false_eq_true, add_zero, one_ne_zero, zero_add]
    norm_num
  have hpAnti : empiricalCharFun2D Y (antiDiagVec 1) = 0 := by
    rw [empiricalCharFun2D_def, Fin.sum_univ_two]
    have h0 : ⟪antiDiagVec 1, Y 0⟫ = 0 := by simp [Y]
    have h1 : ⟪antiDiagVec 1, Y 1⟫ = Real.pi := by
      rw [inner_antiDiagVec]
      have hy10 : Y 1 0 = 3 * Real.pi / 4 := rfl
      have hy11 : Y 1 1 = -(Real.pi / 4) := rfl
      rw [hy10, hy11]
      ring
    rw [h0, h1]
    simp [Complex.exp_pi_mul_I]
  have hpDiag_eq : empiricalCharFun2D Y (diagVec 1) = (2 : ℂ)⁻¹ * (1 + Complex.I) := by
    rw [empiricalCharFun2D_def, Fin.sum_univ_two]
    have h0 : ⟪diagVec 1, Y 0⟫ = 0 := by simp [Y]
    have h1 : ⟪diagVec 1, Y 1⟫ = Real.pi / 2 := by
      rw [inner_diagVec]
      have hy10 : Y 1 0 = 3 * Real.pi / 4 := rfl
      have hy11 : Y 1 1 = -(Real.pi / 4) := rfl
      rw [hy10, hy11]
      ring
    rw [h0, h1]
    simp [Complex.exp_pi_div_two_mul_I]
  have hpDiag_ne : empiricalCharFun2D Y (diagVec 1) ≠ 0 := by
    rw [hpDiag_eq]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have htrue_eq : trueCharFun τ 2 (antiDiagVec 1) = trueCharFun τ 2 (diagVec 1) := by
    simp only [trueCharFun_def, charFun_levyKhintchineSemigroup, τ,
      levyKhintchineExponent_gaussian, inner_zero_left, Complex.ofReal_zero, zero_mul, zero_sub]
    have hq1 : (antiDiagVec 1).ofLp ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec
        (antiDiagVec 1).ofLp = 2 := by
      rw [antiDiagVec_quadForm_eq]
      norm_num
    have hq2 : (diagVec 1).ofLp ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec
        (diagVec 1).ofLp = 2 := by
      rw [diagVec_quadForm_eq_covSum, covSum_def]
      norm_num
    rw [hq1, hq2]
  have hdet : deterministicError τ 2 1 = 0 := by
    rw [deterministicError_def, htrue_eq]
    simp [τ]
  have hsto : stochasticError Y (trueCharFun τ 2) 1 = 0 := by
    rw [stochasticError_def, hpAnti, htrue_eq, div_self (trueCharFun_ne_zero τ 2 (diagVec 1))]
    simp
  have hnorm_pDiag : ‖empiricalCharFun2D Y (diagVec 1)‖ = Real.sqrt 2 / 2 := by
    rw [hpDiag_eq, norm_mul, norm_inv, Complex.norm_ofNat]
    have hnorm1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def]
      norm_num [Complex.normSq_apply]
    rw [hnorm1I]
    ring
  have hlog_pDiag : Real.log ‖empiricalCharFun2D Y (diagVec 1)‖ = -(Real.log 2 / 2) := by
    rw [hnorm_pDiag]
    have hsq : (Real.sqrt 2 / 2) ^ (2 : ℕ) = (2 : ℝ)⁻¹ := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h2 : (2 : ℝ) * Real.log (Real.sqrt 2 / 2) = -Real.log 2 := by
      have hpow := Real.log_pow (Real.sqrt 2 / 2) 2
      rw [hsq, Real.log_inv] at hpow
      push_cast at hpow
      linarith
    linarith
  have hest : |spectralCovEst Y 1 - τ.cov 0 1| = Real.log 2 / 2 := by
    rw [spectralCovEst_def]
    dsimp only
    rw [hpAnti, ite_eq_right_iff.mpr fun h ↦ absurd (rfl : (0 : ℂ) = 0) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hpDiag_ne h, hlog_pDiag]
    have hcov : τ.cov 0 1 = 0 := by simp [τ]
    rw [hcov]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Nat.cast_ofNat, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      div_self, one_mul, zero_sub, neg_neg, sub_zero]
    exact abs_of_pos (div_pos hlog2_pos zero_lt_two)
  refine ⟨τ, 2, 1, Y, le_rfl, zero_lt_one, hin, hpAnti, hpDiag_ne, hdet, hsto, hest, ?_⟩
  rw [hdet, hsto, hest]
  simp only [abs_zero, add_zero]
  exact div_pos (Real.log_pos (by norm_num)) two_pos

/-- Repaired stochastic error `H̃_n(U)` using separate nonvanishing indicators matching
`spectralCovEst` (`\label{st}`). -/
def repairedStochasticError {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (U : ℝ) : ℝ :=
  let pAnti := empiricalCharFun2D Y (antiDiagVec U)
  let pDiag := empiricalCharFun2D Y (diagVec U)
  (-((n : ℝ) / (2 * U ^ 2))) *
    ((Real.log ‖φ (antiDiagVec U)‖ - Real.log ‖φ (diagVec U)‖) -
      ((if pAnti ≠ 0 then Real.log ‖pAnti‖ else 0) -
        (if pDiag ≠ 0 then Real.log ‖pDiag‖ else 0)))

lemma repairedStochasticError_def {n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (U : ℝ) :
    repairedStochasticError Y φ U =
      let pAnti := empiricalCharFun2D Y (antiDiagVec U)
      let pDiag := empiricalCharFun2D Y (diagVec U)
      (-((n : ℝ) / (2 * U ^ 2))) *
        ((Real.log ‖φ (antiDiagVec U)‖ - Real.log ‖φ (diagVec U)‖) -
          ((if pAnti ≠ 0 then Real.log ‖pAnti‖ else 0) -
            (if pDiag ≠ 0 then Real.log ‖pDiag‖ else 0))) := by
  rfl

/-- Agreement between `repairedStochasticError` and `stochasticError` when both empirical and
reference characteristic values are nonzero. -/
theorem repairedStochasticError_eq_stochasticError {n : ℕ}
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (U : ℝ)
    (hφAnti : φ (antiDiagVec U) ≠ 0) (hφDiag : φ (diagVec U) ≠ 0)
    (hpAnti : empiricalCharFun2D Y (antiDiagVec U) ≠ 0)
    (hpDiag : empiricalCharFun2D Y (diagVec U) ≠ 0) :
    repairedStochasticError Y φ U = stochasticError Y φ U := by
  rw [repairedStochasticError_def, stochasticError_def]
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hpAnti h,
    ite_eq_left_iff.mpr fun h ↦ absurd hpDiag h,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpAnti, hpDiag⟩ h,
    norm_div, Real.log_div (norm_pos_iff.mpr hφAnti).ne' (norm_pos_iff.mpr hφDiag).ne',
    norm_div, Real.log_div (norm_pos_iff.mpr hpAnti).ne' (norm_pos_iff.mpr hpDiag).ne']

/-- Unconditional exact error decomposition using `repairedStochasticError`. -/
theorem repaired_errordecomposition_eq {n : ℕ} (τ : LevyTriplet 2)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (U : ℝ) :
    spectralCovEst Y U - τ.cov 0 1 =
      repairedStochasticError Y (trueCharFun τ n) U + deterministicError τ n U := by
  rw [spectralCovEst_def, repairedStochasticError_def, deterministicError_def]
  ring

/-- Unconditional error bound (`\label{biasvar}`) using `repairedStochasticError`. -/
theorem repaired_errordecomposition {n : ℕ} (τ : LevyTriplet 2)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (U : ℝ) :
    |spectralCovEst Y U - τ.cov 0 1| ≤
      |repairedStochasticError Y (trueCharFun τ n) U| + |deterministicError τ n U| := by
  rw [repaired_errordecomposition_eq]
  exact abs_add_le _ _

/-- Exact error decomposition on the joint nonvanishing locus
`empiricalCharFun2D Y (antiDiagVec U) ≠ 0` and `empiricalCharFun2D Y (diagVec U) ≠ 0`
(`\label{errordecomposition}`). -/
theorem errordecomposition_eq_on_nonzero {n : ℕ} (τ : LevyTriplet 2)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (U : ℝ)
    (hpAnti : empiricalCharFun2D Y (antiDiagVec U) ≠ 0)
    (hpDiag : empiricalCharFun2D Y (diagVec U) ≠ 0) :
    spectralCovEst Y U - τ.cov 0 1 =
      stochasticError Y (trueCharFun τ n) U + deterministicError τ n U := by
  rw [repaired_errordecomposition_eq,
    repairedStochasticError_eq_stochasticError Y (trueCharFun τ n) U
      (trueCharFun_ne_zero τ n _) (trueCharFun_ne_zero τ n _) hpAnti hpDiag]

/-- Error bound `\label{biasvar}` of Lemma `\label{errordecomposition}` on the joint nonvanishing
locus. -/
theorem errordecomposition_on_nonzero {n : ℕ} (τ : LevyTriplet 2)
    (Y : Fin n → EuclideanSpace ℝ (Fin 2)) (U : ℝ)
    (hpAnti : empiricalCharFun2D Y (antiDiagVec U) ≠ 0)
    (hpDiag : empiricalCharFun2D Y (diagVec U) ≠ 0) :
    |spectralCovEst Y U - τ.cov 0 1| ≤
      |stochasticError Y (trueCharFun τ n) U| + |deterministicError τ n U| := by
  rw [errordecomposition_eq_on_nonzero τ Y U hpAnti hpDiag]
  exact abs_add_le _ _

/-- Exact jump-integral representation of the deterministic bias (`\label{errordecomposition}`,
`\label{det}`): for `1 ≤ n` and `U ≠ 0`, `deterministicError τ n U` depends solely on the jump
measure `τ.levyMeasure`. -/
theorem deterministicError_eq_jump_sin (τ : LevyTriplet 2) {n : ℕ} (hn : 1 ≤ n)
    {U : ℝ} (hU : U ≠ 0) :
    deterministicError τ n U =
      (1 / U ^ 2) * ∫ x : EuclideanSpace ℝ (Fin 2), Real.sin (U * x 0) * Real.sin (U * x 1)
        ∂τ.levyMeasure := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := integrable_one_sub_cos_of_isLevyMeasure τ.isLevyMeasure (diagVec U)
  have h2 := integrable_one_sub_cos_of_isLevyMeasure τ.isLevyMeasure (antiDiagVec U)
  rw [deterministicError_def, norm_trueCharFun_eq_exp_cov_jump τ hn (antiDiagVec U),
    norm_trueCharFun_eq_exp_cov_jump τ hn (diagVec U), Real.log_exp, Real.log_exp]
  have hquad := diagVec_sub_antiDiagVec_quadForm (levyTriplet_cov_symm τ) U
  have hjump : levyJumpCosIntegral τ.levyMeasure (diagVec U) -
      levyJumpCosIntegral τ.levyMeasure (antiDiagVec U) =
      4 * ∫ x : EuclideanSpace ℝ (Fin 2), Real.sin (U * x 0) * Real.sin (U * x 1)
        ∂τ.levyMeasure := by
    rw [levyJumpCosIntegral_def, levyJumpCosIntegral_def, ← mul_sub, ← integral_sub h1 h2,
      show (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (1 - Real.cos ⟪diagVec U, x⟫) - (1 - Real.cos ⟪antiDiagVec U, x⟫)) =
        fun x ↦ 2 * (Real.sin (U * x 0) * Real.sin (U * x 1)) by
        ext x; rw [inner_diagVec, inner_antiDiagVec, mul_add, mul_sub, Real.cos_add, Real.cos_sub]
        ring,
      integral_const_mul]
    ring
  rw [show -(((antiDiagVec U).ofLp ⬝ᵥ τ.cov.mulVec (antiDiagVec U).ofLp +
        levyJumpCosIntegral τ.levyMeasure (antiDiagVec U)) / (2 * (n : ℝ))) -
      -(((diagVec U).ofLp ⬝ᵥ τ.cov.mulVec (diagVec U).ofLp +
        levyJumpCosIntegral τ.levyMeasure (diagVec U)) / (2 * (n : ℝ))) =
      ((4 * τ.cov 0 1 * U ^ 2) + 4 * ∫ x : EuclideanSpace ℝ (Fin 2),
        Real.sin (U * x 0) * Real.sin (U * x 1) ∂τ.levyMeasure) / (2 * (n : ℝ)) by
    rw [← hquad, ← hjump]; ring]
  field_simp [hn_pos.ne', hU]; ring

private lemma min_one_le_min_one_rpow {t q : ℝ} (ht : 0 ≤ t) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    min (1 : ℝ) t ≤ min (1 : ℝ) (t ^ q) := by
  refine le_min (min_le_left _ _) ?_
  rcases le_total t 1 with ht1 | ht1
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact (min_le_right _ _).trans (Real.rpow_nonneg le_rfl q)
    · exact (min_le_right _ _).trans
        ((Real.rpow_one t).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hq1))
  · exact (min_le_left _ _).trans (Real.one_le_rpow ht1 hq0)

/-- Deterministic bias bound (`\label{det}`, `L780`): for any `τ ∈ InLevyCoJumpClass M r τ` and
`1 ≤ U`, `|deterministicError τ n U| ≤ M / U ^ (2 - r) ≤ detErrorEnvelope M r U`. -/
theorem deterministicError_abs_le_detErrorEnvelope {M r : ℝ} {τ : LevyTriplet 2}
    (hτ : InLevyCoJumpClass M r τ) {n : ℕ} (hn : 1 ≤ n) {U : ℝ} (hU : 1 ≤ U) :
    |deterministicError τ n U| ≤ M / U ^ (2 - r) ∧
      |deterministicError τ n U| ≤ detErrorEnvelope M r U := by
  have hM := inLevyCoJumpClass_pos hτ; have hr0 := inLevyCoJumpClass_r_nonneg hτ
  have hr2 := inLevyCoJumpClass_r_lt_two hτ; have hint_m := inLevyCoJumpClass_integrable hτ
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      |Real.sin (U * x 0) * Real.sin (U * x 1)| ≤
        U ^ r * min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)) := fun x ↦ by
    have h1 : |Real.sin (U * x 0) * Real.sin (U * x 1)| ≤
        min (1 : ℝ) (U ^ 2 * |x 0 * x 1|) := by
      rw [abs_mul]
      refine le_min ((mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
        zero_le_one).trans_eq (mul_one _)) ?_
      exact (mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs
        (abs_nonneg _) (abs_nonneg _)).trans_eq
        (by rw [abs_mul, abs_mul, abs_mul, abs_of_pos hU_pos]; ring)
    have hpow : (U ^ 2 * |x 0 * x 1|) ^ (r / 2) = U ^ r * |x 0 * x 1| ^ (r / 2) := by
      rw [Real.mul_rpow (sq_nonneg U) (abs_nonneg _), ← Real.rpow_natCast U 2,
        ← Real.rpow_mul hU_pos.le, Nat.cast_ofNat, mul_div_cancel₀ r two_ne_zero]
    have h2 := hpow ▸ min_one_le_min_one_rpow (t := U ^ 2 * |x 0 * x 1|) (q := r / 2)
      (by positivity) (by positivity) (by linarith)
    rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hU_pos.le _), mul_one]
    exact h1.trans (h2.trans (le_min ((min_le_left _ _).trans (Real.one_le_rpow hU hr0))
      (min_le_right _ _)))
  have hmeas_sin : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (U * x 0) * Real.sin (U * x 1) :=
    (Real.continuous_sin.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul
      (Real.continuous_sin.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))
  have hint_sin : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (U * x 0) * Real.sin (U * x 1)) τ.levyMeasure :=
    (hint_m.const_mul (U ^ r)).mono' hmeas_sin.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hpt x)
  have hint_le : |∫ x : EuclideanSpace ℝ (Fin 2),
      Real.sin (U * x 0) * Real.sin (U * x 1) ∂τ.levyMeasure| ≤ U ^ r * M := by
    have hclass := (inLevyCoJumpClass_iff.mp hτ).2.2.2.2
    have hcov_nn := covRowInfNorm_nonneg τ.cov
    calc |∫ x, Real.sin (U * x 0) * Real.sin (U * x 1) ∂τ.levyMeasure|
        = ‖∫ x, Real.sin (U * x 0) * Real.sin (U * x 1) ∂τ.levyMeasure‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖Real.sin (U * x 0) * Real.sin (U * x 1)‖ ∂τ.levyMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, U ^ r * min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)) ∂τ.levyMeasure :=
          integral_mono hint_sin.norm (hint_m.const_mul (U ^ r))
            fun x ↦ by simpa [Real.norm_eq_abs] using hpt x
      _ = U ^ r * ∫ x, min (1 : ℝ) (|x 0 * x 1| ^ (r / 2)) ∂τ.levyMeasure :=
          integral_const_mul _ _
      _ ≤ U ^ r * M := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hU_pos.le _)
  have hmain : |deterministicError τ n U| ≤ M / U ^ (2 - r) := by
    rw [deterministicError_eq_jump_sin τ hn hU_pos.ne', abs_mul, abs_of_pos (by positivity)]
    have hU2 : U ^ (2 : ℕ) = U ^ r * U ^ (2 - r) := by
      rw [← Real.rpow_natCast U 2, ← Real.rpow_add hU_pos]; simp
    refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
    rw [hU2]; field_simp [(Real.rpow_pos_of_pos hU_pos r).ne',
      (Real.rpow_pos_of_pos hU_pos (2 - r)).ne']
  have h2pow : 1 ≤ (2 : ℝ) ^ (r / 2) := Real.one_le_rpow one_le_two (by linarith)
  refine ⟨hmain, hmain.trans ?_⟩
  rw [detErrorEnvelope_def]
  exact div_le_div_of_nonneg_right (by nlinarith) (Real.rpow_pos_of_pos hU_pos _).le

/-! ### 3. Lepskiĭ Stopping Rules & Oracle Bounds (`\label{def:def1}`–`\label{errorthm}`) -/

/-- The classical Lepskiĭ stopping index `ĵ` (`\label{def:def1}`) never exceeds `K`. -/
theorem lepskiStoppingIndex1_le (K : ℕ) (C : ℝ) (U Chat : ℕ → ℝ) (s_n : ℝ → ℝ) :
    lepskiStoppingIndex1 K C U Chat s_n ≤ K := by
  rw [lepskiStoppingIndex1_def]
  dsimp only
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-- The alternative Lepskiĭ stopping index `j*` (`\label{def2}`) never exceeds `K`. -/
theorem lepskiStoppingIndex2_le (K : ℕ) (A : ℝ) (Chat w_n : ℕ → ℝ) :
    lepskiStoppingIndex2 K A Chat w_n ≤ K := by
  rw [lepskiStoppingIndex2_def]
  dsimp only
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

private lemma mem_filter_iff' {α : Type*} {s : Finset α} {p : α → Prop}
    {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

private lemma lepskiStoppingIndex2_le_of_forall {K : ℕ} {A : ℝ} {Chat w_n : ℕ → ℝ} {j : ℕ}
    (hj : j ≤ K) (hfor : ∀ k ∈ Finset.Icc (j + 1) K, |Chat j - Chat k| ≤ 2 * A * w_n k) :
    lepskiStoppingIndex2 K A Chat w_n ≤ j := by
  rcases eq_or_lt_of_le hj with hjK | hjlt
  · rw [hjK]
    exact lepskiStoppingIndex2_le K A Chat w_n
  · rw [lepskiStoppingIndex2_def]
    dsimp only
    split_ifs with hne
    · refine le_trans (min_le_left _ _) (Finset.min'_le _ j ?_)
      rw [mem_filter_iff']
      exact ⟨Finset.mem_range.mpr hjlt, hfor⟩
    · exfalso
      refine hne ⟨j, ?_⟩
      rw [mem_filter_iff']
      exact ⟨Finset.mem_range.mpr hjlt, hfor⟩

private lemma lepskiStoppingIndex2_spec_of_lt {K : ℕ} {A : ℝ} {Chat w_n : ℕ → ℝ}
    (hlt : lepskiStoppingIndex2 K A Chat w_n < K) :
    ∀ k ∈ Finset.Icc (lepskiStoppingIndex2 K A Chat w_n + 1) K,
      |Chat (lepskiStoppingIndex2 K A Chat w_n) - Chat k| ≤ 2 * A * w_n k := by
  rw [lepskiStoppingIndex2_def] at hlt ⊢
  dsimp only at hlt ⊢
  split_ifs at hlt ⊢ with hne
  · have hmem := Finset.min'_mem _ hne
    rw [mem_filter_iff'] at hmem
    rw [min_eq_left (Finset.mem_range.mp hmem.1).le]
    exact hmem.2
  · exact absurd hlt (lt_irrefl K)

private lemma lepskiStoppingIndex2_lt_of_exists_lt {K : ℕ} {A : ℝ} {Chat w_n : ℕ → ℝ} {j : ℕ}
    (hj : j < K) (hfor : ∀ k ∈ Finset.Icc (j + 1) K, |Chat j - Chat k| ≤ 2 * A * w_n k)
    (hfail : ∀ m < j, ∃ k ∈ Finset.Icc (m + 1) K, 2 * A * w_n k < |Chat m - Chat k|) :
    lepskiStoppingIndex2 K A Chat w_n = j := by
  apply le_antisymm
  · exact lepskiStoppingIndex2_le_of_forall hj.le hfor
  · by_contra hlt
    have hltj : lepskiStoppingIndex2 K A Chat w_n < j := Nat.lt_of_not_ge hlt
    have hspec := lepskiStoppingIndex2_spec_of_lt (hltj.trans hj)
    obtain ⟨k, hk_mem, hk_gt⟩ := hfail (lepskiStoppingIndex2 K A Chat w_n) hltj
    exact absurd (hspec k hk_mem) (not_le.mpr hk_gt)

/-- Triangle-inequality bound (`\label{trian}`): under `HasOptimalStoppingAssumption` with witness
range `Finset.Icc j₀ K`, any `j₀ ≤ i ≤ k ≤ K` satisfies `|Chat i - Chat k| ≤ 2 * A * w_n k`. -/
theorem remark_trian {K : ℕ} {C12 A : ℝ} {Chat w_n : ℕ → ℝ}
    (hAss : HasOptimalStoppingAssumption K C12 A Chat w_n)
    {j₀ : ℕ} (hopt : ∀ i ∈ Finset.Icc j₀ K, |Chat i - C12| ≤ A * w_n i)
    {i k : ℕ} (hi : j₀ ≤ i) (hik : i ≤ k) (hk : k ≤ K) :
    |Chat i - Chat k| ≤ 2 * A * w_n k := by
  have hAss' := (hasOptimalStoppingAssumption_iff.mp hAss)
  have hA : 0 < A := hAss'.1
  have hmono : Monotone w_n := hAss'.2.2.1
  have hi_mem : i ∈ Finset.Icc j₀ K := Finset.mem_Icc.mpr ⟨hi, hik.trans hk⟩
  have hk_mem : k ∈ Finset.Icc j₀ K := Finset.mem_Icc.mpr ⟨hi.trans hik, hk⟩
  have hbi := hopt i hi_mem
  have hbk := hopt k hk_mem
  have htri : |Chat i - Chat k| ≤ |Chat i - C12| + |Chat k - C12| := by
    calc
      |Chat i - Chat k| = |(Chat i - C12) - (Chat k - C12)| := by ring_nf
      _ ≤ |Chat i - C12| + |Chat k - C12| := abs_sub _ _
  have hw : A * w_n i ≤ A * w_n k := mul_le_mul_of_nonneg_left (hmono hik) hA.le
  linarith

/-- Oracle inequality for `lepskiStoppingIndex2` (`\label{errorthm}`): for any witness `j ≤ K` of
`HasOptimalStoppingAssumption`, `j* ≤ j` and `|Chat j* - C12| ≤ 3 * A * w_n j`. -/
theorem lemma_errorthm {K : ℕ} {C12 A : ℝ} {Chat w_n : ℕ → ℝ}
    (hAss : HasOptimalStoppingAssumption K C12 A Chat w_n)
    {j : ℕ} (hj : j ≤ K) (hopt : ∀ i ∈ Finset.Icc j K, |Chat i - C12| ≤ A * w_n i) :
    lepskiStoppingIndex2 K A Chat w_n ≤ j ∧
      |Chat (lepskiStoppingIndex2 K A Chat w_n) - C12| ≤ 3 * A * w_n j := by
  have hAss' := hasOptimalStoppingAssumption_iff.mp hAss
  have hA : 0 < A := hAss'.1
  have hw_pos : ∀ k, 0 < w_n k := hAss'.2.1
  have hj_le : lepskiStoppingIndex2 K A Chat w_n ≤ j := by
    refine lepskiStoppingIndex2_le_of_forall hj fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hjk, hkK⟩
    exact remark_trian hAss hopt le_rfl (Nat.le_of_succ_le hjk) hkK
  refine ⟨hj_le, ?_⟩
  rcases eq_or_lt_of_le hj_le with heq | hlt
  · rw [heq]
    have hbj := hopt j (Finset.mem_Icc.mpr ⟨le_rfl, hj⟩)
    have hAw : 0 ≤ A * w_n j := mul_nonneg hA.le (hw_pos j).le
    linarith
  · have hpair :
        |Chat (lepskiStoppingIndex2 K A Chat w_n) - Chat j| ≤ 2 * A * w_n j := by
      refine lepskiStoppingIndex2_spec_of_lt (lt_of_lt_of_le hlt hj) j ?_
      exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hlt, hj⟩
    have hbj := hopt j (Finset.mem_Icc.mpr ⟨le_rfl, hj⟩)
    have htri :
        |Chat (lepskiStoppingIndex2 K A Chat w_n) - C12| ≤
          |Chat (lepskiStoppingIndex2 K A Chat w_n) - Chat j| + |Chat j - C12| := by
      calc
        |Chat (lepskiStoppingIndex2 K A Chat w_n) - C12|
            = |(Chat (lepskiStoppingIndex2 K A Chat w_n) - Chat j) + (Chat j - C12)| := by
                ring_nf
        _ ≤ |Chat (lepskiStoppingIndex2 K A Chat w_n) - Chat j| + |Chat j - C12| :=
            abs_add_le _ _
    linarith

/-- Existential form of `lemma_errorthm` (`\label{errorthm}`). -/
theorem lemma_errorthm_exists {K : ℕ} {C12 A : ℝ} {Chat w_n : ℕ → ℝ}
    (hAss : HasOptimalStoppingAssumption K C12 A Chat w_n) :
    ∃ j ≤ K, (∀ i ∈ Finset.Icc j K, |Chat i - C12| ≤ A * w_n i) ∧
      lepskiStoppingIndex2 K A Chat w_n ≤ j ∧
      |Chat (lepskiStoppingIndex2 K A Chat w_n) - C12| ≤ 3 * A * w_n j := by
  obtain ⟨j, hj, hopt⟩ := (hasOptimalStoppingAssumption_iff.mp hAss).2.2.2
  exact ⟨j, hj, hopt, lemma_errorthm hAss hj hopt⟩

private lemma witness_hasOpt :
    HasOptimalStoppingAssumption 3 1 1 (fun k ↦ 1 + 10 / (2 : ℝ) ^ k) (fun k ↦ (k : ℝ) + 1) := by
  rw [hasOptimalStoppingAssumption_iff]
  refine ⟨one_pos, fun k ↦ by positivity, ?_, 2, by decide, ?_⟩
  · intro a b hab
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hi3⟩
    interval_cases i <;> norm_num

private lemma witness_jstar :
    lepskiStoppingIndex2 3 1 (fun k ↦ 1 + 10 / (2 : ℝ) ^ k) (fun k ↦ (k : ℝ) + 1) = 1 := by
  refine lepskiStoppingIndex2_lt_of_exists_lt (by decide) ?_ ?_
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk2, hk3⟩
    interval_cases k <;> norm_num
  · intro m hm
    interval_cases m
    exact ⟨1, by decide, by norm_num⟩

/-- Concrete non-vacuity witness for `HasOptimalStoppingAssumption` and `lemma_errorthm` with
`K = 3`, strictly decreasing bias, strictly increasing variance rate `w_n`, witness `j = 2`,
and `j* = 1 < j` achieving the `3 * A * w_n j` bound strictly. -/
theorem nonvacuity_lepski_errorthm :
    ∃ (C12 A : ℝ) (Chat w_n : ℕ → ℝ),
      HasOptimalStoppingAssumption 3 C12 A Chat w_n ∧
        (∀ i ∈ Finset.Icc 2 3, |Chat i - C12| ≤ A * w_n i) ∧
        ¬ (∀ i ∈ Finset.Icc 1 3, |Chat i - C12| ≤ A * w_n i) ∧
        lepskiStoppingIndex2 3 A Chat w_n = 1 ∧
        lepskiStoppingIndex2 3 A Chat w_n < 2 ∧
        |Chat (lepskiStoppingIndex2 3 A Chat w_n) - C12| < 3 * A * w_n 2 := by
  let Chat : ℕ → ℝ := fun k ↦ 1 + 10 / (2 : ℝ) ^ k
  let w_n : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hopt2 : ∀ i ∈ Finset.Icc 2 3, |Chat i - 1| ≤ 1 * w_n i := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hi3⟩
    interval_cases i <;> norm_num [Chat, w_n]
  have hnot1 : ¬ (∀ i ∈ Finset.Icc 1 3, |Chat i - 1| ≤ 1 * w_n i) := by
    intro h
    have h1 := h 1 (by decide)
    norm_num [Chat, w_n] at h1
  refine ⟨1, 1, Chat, w_n, witness_hasOpt, hopt2, hnot1, witness_jstar, ?_, ?_⟩
  · rw [witness_jstar]; decide
  · rw [witness_jstar]; norm_num [Chat, w_n]

/-! ### 4. Algorithms 1 and 2 (`\label{algo1}`, `\label{algo2}`): Literal Bugs & Repairs -/

/-- Literal single `while`-iteration transition `(j, jHat) ↦ (j', jHat')` of Algorithm 1
(`\label{algo1}`), omitting `j := j + 1`. -/
def algo1LiteralNext (K : ℕ) (C : ℝ) (U Chat : ℕ → ℝ) (s_n : ℝ → ℝ)
    (state : ℕ × ℕ) : ℕ × ℕ :=
  if state.1 < K then
    let j := state.1
    let jHat := (List.range (j + 1)).foldl
      (fun _acc k ↦
        let _ := Classical.propDecidable
        if |Chat (j + 1) - Chat k| ≤ C * s_n (U (j + 1)) then j + 1 else K)
      state.2
    (j, jHat)
  else
    state

lemma algo1LiteralNext_def (K : ℕ) (C : ℝ) (U Chat : ℕ → ℝ) (s_n : ℝ → ℝ)
    (state : ℕ × ℕ) :
    algo1LiteralNext K C U Chat s_n state =
      if state.1 < K then
        let j := state.1
        let jHat := (List.range (j + 1)).foldl
          (fun _acc k ↦
            let _ := Classical.propDecidable
            if |Chat (j + 1) - Chat k| ≤ C * s_n (U (j + 1)) then j + 1 else K)
          state.2
        (j, jHat)
      else
        state := by
  rfl

/-- Literal Algorithm 1 infinite-loop bug: because `j := j + 1` is omitted, starting at `j = 0`
keeps `j = 0 < K` (i.e., `j ≤ K - 1`) invariant across arbitrarily many `while` iterations
whenever `1 ≤ K`. -/
theorem algo1_literal_infinite_loop_bug {K : ℕ} (hK : 1 ≤ K) (C : ℝ) (U Chat : ℕ → ℝ)
    (s_n : ℝ → ℝ) (jHat0 : ℕ) (m : ℕ) :
    ((algo1LiteralNext K C U Chat s_n)^[m] (0, jHat0)).1 = 0 ∧
      ((algo1LiteralNext K C U Chat s_n)^[m] (0, jHat0)).1 < K ∧
      ((algo1LiteralNext K C U Chat s_n)^[m] (0, jHat0)).1 ≤ K - 1 := by
  have hf : ∀ m : ℕ, ((algo1LiteralNext K C U Chat s_n)^[m] (0, jHat0)).1 = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', algo1LiteralNext_def]
      dsimp only
      split_ifs
      · exact ih
      · exact ih
  exact ⟨hf m, by rw [hf m]; omega, by rw [hf m]; omega⟩

/-- Literal acceptance test of Algorithm 2 (`\label{algo2}`, L535): checks `≥` instead of `≤` and
accepts `j < K` on the first `k ∈ Icc (j + 1) K` with `|Chat j - Chat k| ≥ 2 * A * w_n k`. -/
def algo2LiteralAccept (K : ℕ) (A : ℝ) (Chat w_n : ℕ → ℝ) (j : ℕ) : Prop :=
  j < K ∧ ∃ k ∈ Finset.Icc (j + 1) K, 2 * A * w_n k ≤ |Chat j - Chat k|

lemma algo2LiteralAccept_def (K : ℕ) (A : ℝ) (Chat w_n : ℕ → ℝ) (j : ℕ) :
    algo2LiteralAccept K A Chat w_n j =
      (j < K ∧ ∃ k ∈ Finset.Icc (j + 1) K, 2 * A * w_n k ≤ |Chat j - Chat k|) := by
  rfl

@[simp]
theorem algo2LiteralAccept_iff {K : ℕ} {A : ℝ} {Chat w_n : ℕ → ℝ} {j : ℕ} :
    algo2LiteralAccept K A Chat w_n j ↔
      j < K ∧ ∃ k ∈ Finset.Icc (j + 1) K, 2 * A * w_n k ≤ |Chat j - Chat k| :=
  Iff.rfl

/-- Earliest index accepted by the literal Algorithm 2 condition `algo2LiteralAccept` (defaulting
to `K` if none accepts). -/
def algo2LiteralIndex (K : ℕ) (A : ℝ) (Chat w_n : ℕ → ℝ) : ℕ :=
  let _ := Classical.propDecidable
  let S := (Finset.range K).filter (algo2LiteralAccept K A Chat w_n)
  if h : S.Nonempty then min (S.min' h) K else K

lemma algo2LiteralIndex_def (K : ℕ) (A : ℝ) (Chat w_n : ℕ → ℝ) :
    algo2LiteralIndex K A Chat w_n =
      let _ := Classical.propDecidable
      let S := (Finset.range K).filter (algo2LiteralAccept K A Chat w_n)
      if h : S.Nonempty then min (S.min' h) K else K := by
  rfl

/-- Literal Algorithm 2 condition bug: checking `≥` on some `k` instead of `≤` on all
`k ∈ Icc (j + 1) K` accepts `j = 0` on a concrete sequence satisfying
`HasOptimalStoppingAssumption`, disagreeing with `lepskiStoppingIndex2`. -/
theorem algo2_literal_condition_bug :
    ∃ (K : ℕ) (C12 A : ℝ) (Chat w_n : ℕ → ℝ),
      HasOptimalStoppingAssumption K C12 A Chat w_n ∧
        algo2LiteralAccept K A Chat w_n 0 ∧
        algo2LiteralIndex K A Chat w_n = 0 ∧
        lepskiStoppingIndex2 K A Chat w_n = 1 ∧
        algo2LiteralIndex K A Chat w_n ≠ lepskiStoppingIndex2 K A Chat w_n := by
  let Chat : ℕ → ℝ := fun k ↦ 1 + 10 / (2 : ℝ) ^ k
  let w_n : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hlit_acc0 : algo2LiteralAccept 3 1 Chat w_n 0 :=
    ⟨by decide, 1, by decide, by norm_num [Chat, w_n]⟩
  have hlit_idx0 : algo2LiteralIndex 3 1 Chat w_n = 0 := by
    rw [algo2LiteralIndex_def]
    dsimp only
    split_ifs with hne
    · refine Nat.eq_zero_of_le_zero (le_trans (min_le_left _ _) (Finset.min'_le _ 0 ?_))
      rw [mem_filter_iff']
      exact ⟨by decide, hlit_acc0⟩
    · exfalso
      refine hne ⟨0, ?_⟩
      rw [mem_filter_iff']
      exact ⟨by decide, hlit_acc0⟩
  exact ⟨3, 1, 1, Chat, w_n, witness_hasOpt, hlit_acc0, hlit_idx0, witness_jstar, by
    rw [hlit_idx0, witness_jstar]; decide⟩

/-- Corrected finite-horizon loop for Algorithm 1: iterates `j = 0, ..., K - 1`, checks whether
any `k ∈ {0, ..., j}` satisfies `|Chat (j + 1) - Chat k| ≤ C * s_n (U (j + 1))`, returns the
first such `j`, and defaults to `K`. -/
def algo1Run (K : ℕ) (C : ℝ) (U Chat : ℕ → ℝ) (s_n : ℝ → ℝ) : ℕ :=
  (List.range K).foldl
    (fun acc j ↦
      if acc < K then acc
      else if (List.range (j + 1)).any (fun k ↦
          let _ := Classical.propDecidable
          decide (|Chat (j + 1) - Chat k| ≤ C * s_n (U (j + 1))))
      then j else K)
    K

lemma algo1Run_def (K : ℕ) (C : ℝ) (U Chat : ℕ → ℝ) (s_n : ℝ → ℝ) :
    algo1Run K C U Chat s_n =
      (List.range K).foldl
        (fun acc j ↦
          if acc < K then acc
          else if (List.range (j + 1)).any (fun k ↦
              let _ := Classical.propDecidable
              decide (|Chat (j + 1) - Chat k| ≤ C * s_n (U (j + 1))))
          then j else K)
        K := by
  rfl

/-- Corrected finite-horizon loop for Algorithm 2: iterates `j = 0, ..., K - 1`, checks whether
all `k ∈ {j + 1, ..., K}` satisfy `|Chat j - Chat k| ≤ 2 * A * w_n k`, returns the first such `j`,
and defaults to `K`. -/
def algo2Run (K : ℕ) (A : ℝ) (Chat w_n : ℕ → ℝ) : ℕ :=
  (List.range K).foldl
    (fun acc j ↦
      if acc < K then acc
      else if (List.range' (j + 1) (K - j)).all (fun k ↦
          let _ := Classical.propDecidable
          decide (|Chat j - Chat k| ≤ 2 * A * w_n k))
      then j else K)
    K

lemma algo2Run_def (K : ℕ) (A : ℝ) (Chat w_n : ℕ → ℝ) :
    algo2Run K A Chat w_n =
      (List.range K).foldl
        (fun acc j ↦
          if acc < K then acc
          else if (List.range' (j + 1) (K - j)).all (fun k ↦
              let _ := Classical.propDecidable
              decide (|Chat j - Chat k| ≤ 2 * A * w_n k))
          then j else K)
        K := by
  rfl

private lemma foldl_first_eq_finset_min' (K : ℕ) (p : ℕ → Bool) (m : ℕ) (hm : m ≤ K) :
    (List.range m).foldl (fun acc j ↦ if acc < K then acc else if p j then j else K) K =
      let S := (Finset.range m).filter (fun j ↦ p j = true)
      if h : S.Nonempty then min (S.min' h) K else K := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ K := Nat.le_of_succ_le hm
    have hmK : m < K := hm
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih hm']
    dsimp only
    set Sm : Finset ℕ := (Finset.range m).filter (fun j ↦ p j = true)
    set Ss : Finset ℕ := (Finset.range (m + 1)).filter (fun j ↦ p j = true)
    have hmem_Ss : ∀ j, j ∈ Ss ↔ j ∈ Sm ∨ (j = m ∧ p m = true) := by
      intro j
      simp only [Ss, Sm, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro ⟨hlt | rfl, hpj⟩
        · exact Or.inl ⟨hlt, hpj⟩
        · exact Or.inr ⟨rfl, hpj⟩
      · rintro (⟨hlt, hpj⟩ | ⟨rfl, hpm⟩)
        · exact ⟨Or.inl hlt, hpj⟩
        · exact ⟨Or.inr rfl, hpm⟩
    by_cases hne : Sm.Nonempty
    · have hLHS1 :
          (if h : Sm.Nonempty then min (Sm.min' h) K else K) = min (Sm.min' hne) K := by
        split_ifs
        rfl
      have hmin_lt : Sm.min' hne < m :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem Sm hne)).1
      have hmin_ltK : min (Sm.min' hne) K < K :=
        lt_of_le_of_lt (min_le_left _ _) (hmin_lt.trans hmK)
      rw [hLHS1, ite_eq_left_iff.mpr (fun h ↦ absurd hmin_ltK h)]
      split_ifs with hSs_ne
      · have hmin_eq : Ss.min' hSs_ne = Sm.min' hne := by
          apply le_antisymm
          · exact Finset.min'_le Ss _ ((hmem_Ss _).mpr (Or.inl (Finset.min'_mem Sm hne)))
          · refine Finset.le_min' Ss hSs_ne _ (fun y hy ↦ ?_)
            rcases (hmem_Ss y).mp hy with hySm | ⟨rfl, _⟩
            · exact Finset.min'_le Sm y hySm
            · exact hmin_lt.le
        rw [hmin_eq]
      · exfalso
        exact hSs_ne ⟨Sm.min' hne, (hmem_Ss _).mpr (Or.inl (Finset.min'_mem Sm hne))⟩
    · have hLHS1 : (if h : Sm.Nonempty then min (Sm.min' h) K else K) = K := by
        split_ifs
        rfl
      rw [hLHS1, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl K))]
      by_cases hpm : p m = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpm h)]
        split_ifs with hSs_ne
        · have hmin_eq : Ss.min' hSs_ne = m := by
            apply le_antisymm
            · exact Finset.min'_le Ss m ((hmem_Ss m).mpr (Or.inr ⟨rfl, hpm⟩))
            · refine Finset.le_min' Ss hSs_ne m (fun y hy ↦ ?_)
              rcases (hmem_Ss y).mp hy with hySm | ⟨rfl, _⟩
              · exact absurd ⟨y, hySm⟩ hne
              · exact le_rfl
          rw [hmin_eq, min_eq_left hmK.le]
        · exfalso
          exact hSs_ne ⟨m, (hmem_Ss m).mpr (Or.inr ⟨rfl, hpm⟩)⟩
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpm)]
        split_ifs with hSs_ne
        · exfalso
          obtain ⟨y, hy⟩ := hSs_ne
          rcases (hmem_Ss y).mp hy with hySm | ⟨_, h⟩
          · exact hne ⟨y, hySm⟩
          · exact hpm h
        · rfl

private lemma algo1_any_iff (C : ℝ) (U Chat : ℕ → ℝ) (s_n : ℝ → ℝ) (j : ℕ) :
    ((List.range (j + 1)).any (fun k ↦
      let _ := Classical.propDecidable
      decide (|Chat (j + 1) - Chat k| ≤ C * s_n (U (j + 1)))) = true) ↔
      ∃ k ≤ j, |Chat (j + 1) - Chat k| ≤ C * s_n (U (j + 1)) := by
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]

private lemma algo2_all_iff (K : ℕ) (A : ℝ) (Chat w_n : ℕ → ℝ) (j : ℕ) :
    ((List.range' (j + 1) (K - j)).all (fun k ↦
      let _ := Classical.propDecidable
      decide (|Chat j - Chat k| ≤ 2 * A * w_n k)) = true) ↔
      ∀ k ∈ Finset.Icc (j + 1) K, |Chat j - Chat k| ≤ 2 * A * w_n k := by
  simp only [List.all_eq_true, List.mem_range', decide_eq_true_eq, Finset.mem_Icc]
  constructor
  · intro h k hk
    exact h k ⟨k - (j + 1), by omega, by omega⟩
  · rintro h k ⟨i, hi, rfl⟩
    exact h (j + 1 + 1 * i) ⟨by omega, by omega⟩

private lemma dite_min'_eq_of_ext {K : ℕ} (S₁ S₂ : Finset ℕ)
    {d₁ : Decidable S₁.Nonempty} {d₂ : Decidable S₂.Nonempty} (hS : ∀ j, j ∈ S₁ ↔ j ∈ S₂) :
    (@dite ℕ S₁.Nonempty d₁ (fun h ↦ min (S₁.min' h) K) fun _ ↦ K) =
      (@dite ℕ S₂.Nonempty d₂ (fun h ↦ min (S₂.min' h) K) fun _ ↦ K) := by
  have hEq : S₁ = S₂ := Finset.ext hS
  subst hEq
  cases Subsingleton.elim d₁ d₂
  rfl

/-- Exact equivalence between the corrected Algorithm 1 loop `algo1Run` and
`lepskiStoppingIndex1`. -/
theorem algo1Run_eq_lepskiStoppingIndex1 (K : ℕ) (C : ℝ) (U Chat : ℕ → ℝ) (s_n : ℝ → ℝ) :
    algo1Run K C U Chat s_n = lepskiStoppingIndex1 K C U Chat s_n := by
  let p : ℕ → Bool := fun j ↦
    (List.range (j + 1)).any (fun k ↦
      let _ := Classical.propDecidable
      decide (|Chat (j + 1) - Chat k| ≤ C * s_n (U (j + 1))))
  rw [algo1Run_def, lepskiStoppingIndex1_def]
  dsimp only
  change (List.range K).foldl (fun acc j ↦ if acc < K then acc else if p j then j else K) K = _
  rw [foldl_first_eq_finset_min' K p K le_rfl]
  dsimp only
  refine dite_min'_eq_of_ext _ _ fun j ↦ ?_
  rw [mem_filter_iff', mem_filter_iff']
  exact and_congr_right fun _ ↦ algo1_any_iff C U Chat s_n j

/-- Exact equivalence between the corrected Algorithm 2 loop `algo2Run` and
`lepskiStoppingIndex2`. -/
theorem algo2Run_eq_lepskiStoppingIndex2 (K : ℕ) (A : ℝ) (Chat w_n : ℕ → ℝ) :
    algo2Run K A Chat w_n = lepskiStoppingIndex2 K A Chat w_n := by
  let p : ℕ → Bool := fun j ↦
    (List.range' (j + 1) (K - j)).all (fun k ↦
      let _ := Classical.propDecidable
      decide (|Chat j - Chat k| ≤ 2 * A * w_n k))
  rw [algo2Run_def, lepskiStoppingIndex2_def]
  dsimp only
  change (List.range K).foldl (fun acc j ↦ if acc < K then acc else if p j then j else K) K = _
  rw [foldl_first_eq_finset_min' K p K le_rfl]
  dsimp only
  refine dite_min'_eq_of_ext _ _ fun j ↦ ?_
  rw [mem_filter_iff', mem_filter_iff']
  exact and_congr_right fun _ ↦ algo2_all_iff K A Chat w_n j

end Papers.arxiv_2011_12697
