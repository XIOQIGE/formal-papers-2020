module

/- Source paper attribution (adapted work):
Title: Continuation Method with the Trusty Time-stepping Scheme for Linearly Constrained
  Optimization with Noisy Data
Authors: Xin-long Luo, Jia-hui Lv, Geng Sun
Source: arXiv:2005.05965v3, https://arxiv.org/abs/2005.05965
License / Dedication: CC0 1.0 Universal (Public Domain Dedication),
  https://creativecommons.org/publicdomain/zero/1.0/
Legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 4(b) of CC0 1.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2005_05965.NavigationAndTestProblems
public import Papers.arxiv_2005_05965.PenaltyAndFlow
public import Papers.arxiv_2005_05965.SVDAndBFGS

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The Ptctr Algorithm and Second-Order Model Decrease Estimate (`arXiv:2005.05965v3`)

Formalization of the predictor–projection continuation method with the trusty time-stepping scheme
(Algorithm 1), its local quadratic model and trust-region time-step update
(Eq. (20)–Eq. (27), Eq. (28)–Eq. (30)), guarded BFGS Hessian updating
(Eq. (39)), and the predicted-decrease lower bound of Lemma 1 (Lemma 1,
Eq. (41)–Eq. (52)) from Luo, Lv, and Sun, *Continuation Method with the Trusty
Time-stepping Scheme for Linearly Constrained Optimization with Noisy Data*
(`ptctr_bold.tex`).

## Main declarations

- **Parameters, quadratic model, ratio, and time-stepping (Eq. (28)–Eq. (30))**:
  `Papers.arxiv_2005_05965.PtctrParams`, `Papers.arxiv_2005_05965.PtctrParams.Admissible`,
  `Papers.arxiv_2005_05965.standardPtctrParams`,
  `Papers.arxiv_2005_05965.standardPtctrParams_admissible`,
  `Papers.arxiv_2005_05965.ptctrQuadApprox`, `Papers.arxiv_2005_05965.ptctrRatio`,
  `Papers.arxiv_2005_05965.ptctrAdjustDt`, `Papers.arxiv_2005_05965.ptctrInitDt`,
  `Papers.arxiv_2005_05965.ptctrBfgsStep`,
  `Papers.arxiv_2005_05965.ptctrBfgsStep_eq_bfgsUpdate_of_posDef`,
  `Papers.arxiv_2005_05965.isSymm_ptctrBfgsStep`,
  `Papers.arxiv_2005_05965.posDef_ptctrBfgsStep`.
- **Predicted-decrease lower bound (Lemma 1)**:
  `Papers.arxiv_2005_05965.ptctr_quadApprox_sub_eq`,
  `Papers.arxiv_2005_05965.ptctr_quadApprox_sub_pos`,
  `Papers.arxiv_2005_05965.ptctr_quadApprox_decrease_dir`,
  `Papers.arxiv_2005_05965.ptctr_quadApprox_decrease`.
- **Algorithm 1 state, transition, and invariants (Algorithm 1)**:
  `Papers.arxiv_2005_05965.PtctrState`, `Papers.arxiv_2005_05965.ptctrSubMatrix`,
  `Papers.arxiv_2005_05965.ptctrProjSubMatrix`, `Papers.arxiv_2005_05965.PtctrPDCond`,
  `Papers.arxiv_2005_05965.ptctrSearchDir`, `Papers.arxiv_2005_05965.ptctrTrialPoint`,
  `Papers.arxiv_2005_05965.ptctrStepRatio`, `Papers.arxiv_2005_05965.ptctrInit`,
  `Papers.arxiv_2005_05965.ptctrStep`, `Papers.arxiv_2005_05965.ptctrSeq`,
  `Papers.arxiv_2005_05965.ptctrSeq_reduced_feasible`,
  `Papers.arxiv_2005_05965.ptctrSeq_isLeastSquaresSol`,
  `Papers.arxiv_2005_05965.ptctrSeq_isFeasible_of_consistent`,
  `Papers.arxiv_2005_05965.ptctrSeq_B_posDef`, `Papers.arxiv_2005_05965.ptctrSeq_B_isSymm`,
  `Papers.arxiv_2005_05965.ptctrSeq_dt_pos`, `Papers.arxiv_2005_05965.ptctrSeq_accept_decrease`,
  `Papers.arxiv_2005_05965.ptctrSeq_fVal_antitone`,
  `Papers.arxiv_2005_05965.ptctrSeq_const_of_norm_le`.
- **Concrete step-0 witness on Appendix A Example 1**:
  `Papers.arxiv_2005_05965.projMatrix_testEx1Matrix_one`,
  `Papers.arxiv_2005_05965.ptctr_example1_step0_witness`.

## Source correspondence

- `ptctr_bold.tex` (`arXiv:2005.05965v3`):
  - Section 2.2 (Eqs. (20)–(27)): `ptctrSubMatrix`, `ptctrSearchDir`,
    `ptctrSubMatrix_mul_searchDir`, `ptctrTrialPoint`.
  - Section 2.3 (Eqs. (28)–(30)): `PtctrParams`, `ptctrQuadApprox`, `ptctrRatio`,
    `ptctrAdjustDt`.
  - Section 2.5 & Algorithm 1 (Eq. (39)): `ptctrBfgsStep`, `PtctrState`,
    `ptctrInitDt`, `ptctrInit`, `ptctrStep`, `ptctrSeq`, and sequence invariants.
  - Section 3, Lemma 1 (Eqs. (41)–(52)):
    `ptctr_quadApprox_sub_eq`, `ptctr_quadApprox_decrease_dir`, `ptctr_quadApprox_decrease`.
  - Appendix A, Example 1: `ptctr_example1_step0_witness`.
-/

@[expose] public section

open Matrix
open scoped Gradient InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2005_05965

/-! ### 1. Parameters, Quadratic Model, Ratio, Time-Stepping, and Guarded BFGS -/

section ParametersAndBuildingBlocks

/-- Algorithmic hyperparameters for the Ptctr method (Algorithm 1, Eq. (30)):
acceptance threshold `etaA`, trust-region thresholds `eta1 < eta2`, step-size scaling factors
`gamma1 > 1` and `0 < gamma2 < 1`, and projected-gradient termination tolerance `eps`. -/
@[ext]
structure PtctrParams where
  /-- Step acceptance threshold `\eta_a`. -/
  etaA : ℝ
  /-- Time-step enlargement threshold `\eta_1`. -/
  eta1 : ℝ
  /-- Time-step enlargement factor `\gamma_1`. -/
  gamma1 : ℝ
  /-- Time-step shrinking threshold `\eta_2`. -/
  eta2 : ℝ
  /-- Time-step shrinking factor `\gamma_2`. -/
  gamma2 : ℝ
  /-- Projected-gradient termination tolerance `\epsilon`. -/
  eps : ℝ

/-- Admissibility conditions on `PtctrParams` ensuring strict step-size decrease on every rejected
step (`\eta_a < 1 - \eta_2`), acceptance on every enlarged step (`\eta_1 < \eta_2`), and positive
time steps (`1 < \gamma_1`, `0 < \gamma_2 < 1`, `0 \le \epsilon`). -/
def PtctrParams.Admissible (params : PtctrParams) : Prop :=
  0 < params.etaA ∧ params.etaA < 1 - params.eta2 ∧
    0 < params.eta1 ∧ params.eta1 < params.eta2 ∧ params.eta2 < 1 ∧
    1 < params.gamma1 ∧ 0 < params.gamma2 ∧ params.gamma2 < 1 ∧ 0 ≤ params.eps

/-- Definitional unfolding of `PtctrParams.Admissible`. -/
theorem PtctrParams.admissible_def (params : PtctrParams) :
    params.Admissible =
      (0 < params.etaA ∧ params.etaA < 1 - params.eta2 ∧
        0 < params.eta1 ∧ params.eta1 < params.eta2 ∧ params.eta2 < 1 ∧
        1 < params.gamma1 ∧ 0 < params.gamma2 ∧ params.gamma2 < 1 ∧ 0 ≤ params.eps) := rfl

@[simp, grind =]
theorem PtctrParams.admissible_iff (params : PtctrParams) :
    params.Admissible ↔
      0 < params.etaA ∧ params.etaA < 1 - params.eta2 ∧
        0 < params.eta1 ∧ params.eta1 < params.eta2 ∧ params.eta2 < 1 ∧
        1 < params.gamma1 ∧ 0 < params.gamma2 ∧ params.gamma2 < 1 ∧ 0 ≤ params.eps := Iff.rfl

/-- Under `params.Admissible`, every rejected ratio `rho ≤ params.etaA` satisfies
`params.eta2 ≤ |1 - rho|`, guaranteeing step-size reduction in Eq. (30). -/
theorem PtctrParams.Admissible.eta2_le_abs_one_sub_of_le_etaA {params : PtctrParams}
    (hadm : params.Admissible) {rho : ℝ} (hrho : rho ≤ params.etaA) :
    params.eta2 ≤ |1 - rho| := by
  have h1 : params.eta2 < 1 - rho := by linarith [hadm.2.1, hrho]
  exact h1.le.trans (le_abs_self (1 - rho))

/-- Under `params.Admissible`, every step satisfying `|1 - rho| ≤ params.eta1` is strictly
accepted (`params.etaA < rho`). -/
theorem PtctrParams.Admissible.etaA_lt_of_abs_one_sub_le_eta1 {params : PtctrParams}
    (hadm : params.Admissible) {rho : ℝ} (hrho : |1 - rho| ≤ params.eta1) :
    params.etaA < rho := by
  have h1 : 1 - rho ≤ params.eta1 := (le_abs_self (1 - rho)).trans hrho
  linarith [hadm.2.1, hadm.2.2.2.1]

/-- Standard parameter choice of Algorithm 1: `\eta_a = 10^{-6}`, `\eta_1 = 0.25`,
`\gamma_1 = 2`, `\eta_2 = 0.75`, `\gamma_2 = 0.5`, and termination tolerance `eps`. -/
noncomputable def standardPtctrParams (eps : ℝ) : PtctrParams where
  etaA := 1 / 1000000
  eta1 := 1 / 4
  gamma1 := 2
  eta2 := 3 / 4
  gamma2 := 1 / 2
  eps := eps

/-- Definitional unfolding of `standardPtctrParams`. -/
theorem standardPtctrParams_def (eps : ℝ) :
    standardPtctrParams eps =
      { etaA := 1 / 1000000, eta1 := 1 / 4, gamma1 := 2,
        eta2 := 3 / 4, gamma2 := 1 / 2, eps := eps } := rfl

@[simp, grind =] theorem standardPtctrParams_etaA (eps : ℝ) :
    (standardPtctrParams eps).etaA = 1 / 1000000 := rfl

@[simp, grind =] theorem standardPtctrParams_eta1 (eps : ℝ) :
    (standardPtctrParams eps).eta1 = 1 / 4 := rfl

@[simp, grind =] theorem standardPtctrParams_gamma1 (eps : ℝ) :
    (standardPtctrParams eps).gamma1 = 2 := rfl

@[simp, grind =] theorem standardPtctrParams_eta2 (eps : ℝ) :
    (standardPtctrParams eps).eta2 = 3 / 4 := rfl

@[simp, grind =] theorem standardPtctrParams_gamma2 (eps : ℝ) :
    (standardPtctrParams eps).gamma2 = 1 / 2 := rfl

@[simp, grind =] theorem standardPtctrParams_eps (eps : ℝ) :
    (standardPtctrParams eps).eps = eps := rfl

/-- The standard Algorithm 1 parameters are admissible for every `0 ≤ eps`. -/
theorem standardPtctrParams_admissible {eps : ℝ} (heps : 0 ≤ eps) :
    (standardPtctrParams eps).Admissible := by
  rw [PtctrParams.admissible_iff]
  simp only [standardPtctrParams_etaA, standardPtctrParams_eta1, standardPtctrParams_gamma1,
    standardPtctrParams_eta2, standardPtctrParams_gamma2, standardPtctrParams_eps]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, heps⟩

/-- Local quadratic approximation `q_k(y) = f_k + ⟪g_k, y - x_k⟫ + (1 / 2) ⟪y - x_k, B_k (y - x_k)⟫`
around `x` (Eq. (28)), built on `Optimization.quadraticModel`. -/
noncomputable def ptctrQuadApprox {n : ℕ} (fVal : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.quadraticModel fVal g B.toEuclideanLin.toContinuousLinearMap x y

/-- Definitional unfolding of `ptctrQuadApprox`. -/
theorem ptctrQuadApprox_def {n : ℕ} (fVal : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ptctrQuadApprox fVal g B x y =
      Optimization.quadraticModel fVal g B.toEuclideanLin.toContinuousLinearMap x y := rfl

@[simp, grind =]
theorem ptctrQuadApprox_apply {n : ℕ} (fVal : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ptctrQuadApprox fVal g B x y =
      fVal + ⟪g, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x, B.toEuclideanLin (y - x)⟫_ℝ := by
  rw [ptctrQuadApprox_def, Optimization.quadraticModel_def]
  rfl

/-- Evaluating `ptctrQuadApprox` at its base point `x` recovers `fVal`. -/
theorem ptctrQuadApprox_self {n : ℕ} (fVal : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ptctrQuadApprox fVal g B x x = fVal := by
  rw [ptctrQuadApprox_def, Optimization.quadraticModel_self]

/-- Evaluating `ptctrQuadApprox` at a displaced point `x + p`. -/
theorem ptctrQuadApprox_add {n : ℕ} (fVal : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (x p : EuclideanSpace ℝ (Fin n)) :
    ptctrQuadApprox fVal g B x (x + p) =
      fVal + ⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, B.toEuclideanLin p⟫_ℝ := by
  rw [ptctrQuadApprox_def, Optimization.quadraticModel_add]
  rfl

/-- Predicted decrease `q_k(x) - q_k(x + p)` of the local quadratic approximation. -/
theorem ptctrQuadApprox_sub_add {n : ℕ} (fVal : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin n) ℝ) (x p : EuclideanSpace ℝ (Fin n)) :
    ptctrQuadApprox fVal g B x x - ptctrQuadApprox fVal g B x (x + p) =
      -(1 / 2 : ℝ) * ⟪p, B.toEuclideanLin p⟫_ℝ - ⟪g, p⟫_ℝ := by
  rw [ptctrQuadApprox_self, ptctrQuadApprox_add]
  ring

/-- Actual-to-predicted reduction ratio `\rho_k = (f_k - f(y)) / (q_k(x) - q_k(y))`
(Eq. (29)), guarded to return `-1` if the predicted reduction `q_k(x) - q_k(y)` vanishes. -/
noncomputable def ptctrRatio {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fVal : ℝ) (g : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let denom : ℝ := ptctrQuadApprox fVal g B x x - ptctrQuadApprox fVal g B x y
  if denom = 0 then -1 else (fVal - f y) / denom

/-- Definitional unfolding of `ptctrRatio`. -/
theorem ptctrRatio_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fVal : ℝ) (g : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ptctrRatio f fVal g B x y =
      if ptctrQuadApprox fVal g B x x - ptctrQuadApprox fVal g B x y = 0 then -1
      else (fVal - f y) / (ptctrQuadApprox fVal g B x x - ptctrQuadApprox fVal g B x y) := rfl

/-- Evaluation of `ptctrRatio` when the predicted model reduction is nonzero. -/
theorem ptctrRatio_of_ne_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fVal : ℝ) (g : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n))
    (hdenom : ptctrQuadApprox fVal g B x x - ptctrQuadApprox fVal g B x y ≠ 0) :
    ptctrRatio f fVal g B x y =
      (fVal - f y) / (ptctrQuadApprox fVal g B x x - ptctrQuadApprox fVal g B x y) := by
  rw [ptctrRatio_def, ite_eq_right hdenom]

/-- Evaluation of `ptctrRatio` at the guarded zero-denominator case. -/
theorem ptctrRatio_of_eq_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (fVal : ℝ) (g : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n))
    (hdenom : ptctrQuadApprox fVal g B x x - ptctrQuadApprox fVal g B x y = 0) :
    ptctrRatio f fVal g B x y = -1 := by
  rw [ptctrRatio_def, ite_eq_left hdenom]

/-- Trust-region time-stepping update `Δt_{k+1}` (Eq. (30)):
enlarges by `\gamma_1` when `|1 - \rho| \le \eta_1`, preserves `Δt` when
`\eta_1 < |1 - \rho| < \eta_2`, and shrinks by `\gamma_2` when `|1 - \rho| \ge \eta_2`. -/
noncomputable def ptctrAdjustDt (params : PtctrParams) (dt rho : ℝ) : ℝ :=
  if |1 - rho| ≤ params.eta1 then params.gamma1 * dt
  else if |1 - rho| < params.eta2 then dt
  else params.gamma2 * dt

/-- Definitional unfolding of `ptctrAdjustDt`. -/
theorem ptctrAdjustDt_def (params : PtctrParams) (dt rho : ℝ) :
    ptctrAdjustDt params dt rho =
      if |1 - rho| ≤ params.eta1 then params.gamma1 * dt
      else if |1 - rho| < params.eta2 then dt
      else params.gamma2 * dt := rfl

/-- Enlargement branch of `ptctrAdjustDt` (`|1 - rho| ≤ params.eta1`). -/
theorem ptctrAdjustDt_of_abs_le (params : PtctrParams) (dt rho : ℝ)
    (h : |1 - rho| ≤ params.eta1) :
    ptctrAdjustDt params dt rho = params.gamma1 * dt := by
  rw [ptctrAdjustDt_def, ite_eq_left h]

/-- Unchanged branch of `ptctrAdjustDt` (`params.eta1 < |1 - rho| < params.eta2`). -/
theorem ptctrAdjustDt_of_between (params : PtctrParams) (dt rho : ℝ)
    (h1 : params.eta1 < |1 - rho|) (h2 : |1 - rho| < params.eta2) :
    ptctrAdjustDt params dt rho = dt := by
  rw [ptctrAdjustDt_def, ite_eq_right (not_le.mpr h1), ite_eq_left h2]

/-- Shrinking branch of `ptctrAdjustDt` (`params.eta1 < params.eta2` and
`params.eta2 ≤ |1 - rho|`). -/
theorem ptctrAdjustDt_of_ge (params : PtctrParams) (dt rho : ℝ)
    (heta : params.eta1 < params.eta2) (h : params.eta2 ≤ |1 - rho|) :
    ptctrAdjustDt params dt rho = params.gamma2 * dt := by
  rw [ptctrAdjustDt_def, ite_eq_right (not_le.mpr (heta.trans_le h)),
    ite_eq_right (not_lt.mpr h)]

/-- Under `params.Admissible`, `ptctrAdjustDt` preserves strict positivity of `dt`. -/
theorem ptctrAdjustDt_pos {params : PtctrParams} (hadm : params.Admissible)
    {dt : ℝ} (hdt : 0 < dt) (rho : ℝ) :
    0 < ptctrAdjustDt params dt rho := by
  rw [ptctrAdjustDt_def]
  split_ifs
  · exact mul_pos (by linarith [hadm.2.2.2.2.2.1]) hdt
  · exact hdt
  · exact mul_pos hadm.2.2.2.2.2.2.1 hdt

/-- Under `params.Admissible`, `ptctrAdjustDt` decreases `dt` by at most the factor `gamma2`. -/
theorem ptctrAdjustDt_ge_gamma2_mul {params : PtctrParams} (hadm : params.Admissible)
    {dt : ℝ} (hdt : 0 < dt) (rho : ℝ) :
    params.gamma2 * dt ≤ ptctrAdjustDt params dt rho := by
  rw [ptctrAdjustDt_def]
  have hg1 : 1 < params.gamma1 := hadm.2.2.2.2.2.1
  have hg2 : params.gamma2 < 1 := hadm.2.2.2.2.2.2.2.1
  split_ifs <;> nlinarith

/-- Under `params.Admissible`, every rejected ratio `rho ≤ params.etaA` triggers the shrinking
branch `ptctrAdjustDt params dt rho = params.gamma2 * dt`. -/
theorem ptctrAdjustDt_eq_gamma2_mul_of_le_etaA {params : PtctrParams}
    (hadm : params.Admissible) (dt : ℝ) {rho : ℝ} (hrho : rho ≤ params.etaA) :
    ptctrAdjustDt params dt rho = params.gamma2 * dt :=
  ptctrAdjustDt_of_ge params dt rho hadm.2.2.2.1 (hadm.eta2_le_abs_one_sub_of_le_etaA hrho)

/-- Initial time-stepping size `Δt_0 = \min\{10^{-2}, 1 / \|p_{g_0}\|\}` (Algorithm 1,
line 7), guarded to return `10^{-2}` when `p_{g_0} = 0` so that `0 < Δt_0` unconditionally
(avoiding Mathlib's totalized `1 / 0 = 0`). -/
noncomputable def ptctrInitDt {n : ℕ} (pg : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if pg = 0 then (1 / 100 : ℝ) else min (1 / 100 : ℝ) (1 / ‖pg‖)

/-- Definitional unfolding of `ptctrInitDt`. -/
theorem ptctrInitDt_def {n : ℕ} (pg : EuclideanSpace ℝ (Fin n)) :
    ptctrInitDt pg = if pg = 0 then (1 / 100 : ℝ) else min (1 / 100 : ℝ) (1 / ‖pg‖) := rfl

/-- Evaluation of `ptctrInitDt` at `pg = 0`. -/
@[simp, grind =]
theorem ptctrInitDt_zero {n : ℕ} : ptctrInitDt (0 : EuclideanSpace ℝ (Fin n)) = 1 / 100 := by
  rw [ptctrInitDt_def, ite_eq_left rfl]

/-- Evaluation of `ptctrInitDt` at a nonzero projected gradient `pg ≠ 0`. -/
theorem ptctrInitDt_of_ne_zero {n : ℕ} {pg : EuclideanSpace ℝ (Fin n)} (hpg : pg ≠ 0) :
    ptctrInitDt pg = min (1 / 100 : ℝ) (1 / ‖pg‖) := by
  rw [ptctrInitDt_def, ite_eq_right hpg]

/-- `ptctrInitDt pg` is always strictly positive. -/
theorem ptctrInitDt_pos {n : ℕ} (pg : EuclideanSpace ℝ (Fin n)) : 0 < ptctrInitDt pg := by
  rw [ptctrInitDt_def]
  split_ifs with h0
  · norm_num
  · exact lt_min (by norm_num) (one_div_pos.mpr (norm_pos_iff.mpr h0))

/-- `ptctrInitDt pg ≤ 1 / 100` for every `pg`. -/
theorem ptctrInitDt_le {n : ℕ} (pg : EuclideanSpace ℝ (Fin n)) :
    ptctrInitDt pg ≤ 1 / 100 := by
  rw [ptctrInitDt_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Guarded BFGS Hessian update (Eq. (39)): applies `Optimization.bfgsUpdate B s y`
whenever the curvature conditions `0 < yᵀ s` and `0 < sᵀ B s` hold, and retains `B` otherwise. -/
noncomputable def ptctrBfgsStep {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  if 0 < y.ofLp ⬝ᵥ s.ofLp ∧ 0 < s.ofLp ⬝ᵥ (B *ᵥ s.ofLp) then
    Optimization.bfgsUpdate B s.ofLp y.ofLp
  else B

/-- Definitional unfolding of `ptctrBfgsStep`. -/
theorem ptctrBfgsStep_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (s y : EuclideanSpace ℝ (Fin n)) :
    ptctrBfgsStep B s y =
      if 0 < y.ofLp ⬝ᵥ s.ofLp ∧ 0 < s.ofLp ⬝ᵥ (B *ᵥ s.ofLp) then
        Optimization.bfgsUpdate B s.ofLp y.ofLp
      else B := rfl

/-- Under positive curvature `0 < yᵀ s` and `0 < sᵀ B s`, `ptctrBfgsStep` coincides with
`Optimization.bfgsUpdate`. -/
theorem ptctrBfgsStep_eq_bfgsUpdate {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {s y : EuclideanSpace ℝ (Fin n)} (hys : 0 < y.ofLp ⬝ᵥ s.ofLp)
    (hsBs : 0 < s.ofLp ⬝ᵥ (B *ᵥ s.ofLp)) :
    ptctrBfgsStep B s y = Optimization.bfgsUpdate B s.ofLp y.ofLp := by
  rw [ptctrBfgsStep_def, ite_eq_left ⟨hys, hsBs⟩]

/-- For positive-definite `B`, nonzero step `s ≠ 0`, and positive curvature `0 < yᵀ s`,
`ptctrBfgsStep` coincides with `Optimization.bfgsUpdate`. -/
theorem ptctrBfgsStep_eq_bfgsUpdate_of_posDef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {s y : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0)
    (hys : 0 < y.ofLp ⬝ᵥ s.ofLp) :
    ptctrBfgsStep B s y = Optimization.bfgsUpdate B s.ofLp y.ofLp := by
  have hs' : s.ofLp ≠ 0 := fun h0 ↦ hs (WithLp.ofLp_injective 2 h0)
  have hsBs : 0 < s.ofLp ⬝ᵥ (B *ᵥ s.ofLp) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hs'
  exact ptctrBfgsStep_eq_bfgsUpdate B hys hsBs

/-- `ptctrBfgsStep` unconditionally preserves matrix symmetry. -/
theorem isSymm_ptctrBfgsStep {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (s y : EuclideanSpace ℝ (Fin n)) : (ptctrBfgsStep B s y).IsSymm := by
  rw [ptctrBfgsStep_def]
  split_ifs
  · exact Optimization.isSymm_bfgsUpdate hB s.ofLp y.ofLp
  · exact hB

/-- `ptctrBfgsStep` unconditionally preserves positive definiteness. -/
theorem posDef_ptctrBfgsStep {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (s y : EuclideanSpace ℝ (Fin n)) : (ptctrBfgsStep B s y).PosDef := by
  rw [ptctrBfgsStep_def]
  split_ifs with hcond
  · have hs' : s.ofLp ≠ 0 := fun h0 ↦ by
      rw [h0, dotProduct_zero] at hcond
      exact lt_irrefl 0 hcond.1
    exact Optimization.posDef_bfgsUpdate hB hs' hcond.1
  · exact hB

/-- Bridge formula `projMatrix A = 1 - reducedV A * (reducedV A)ᵀ` (Eq. (36)). -/
theorem projMatrix_eq_one_sub_reducedV_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    projMatrix A = 1 - reducedV A * (reducedV A)ᵀ := by
  rw [projMatrix_def, kerProjector_eq_one_sub_reducedV_mul_transpose]

end ParametersAndBuildingBlocks

/-! ### 2. Predicted-Decrease Lower Bound (Lemma 1) -/

section ModelDecrease

private lemma inner_projMatrix_mul_projMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    ⟪(projMatrix A).toEuclideanLin d, B.toEuclideanLin ((projMatrix A).toEuclideanLin d)⟫_ℝ =
      ⟪d, ((projMatrix A)ᵀ * B * projMatrix A).toEuclideanLin d⟫_ℝ := by
  have hadj : ⟪(projMatrix A).toEuclideanLin d,
      B.toEuclideanLin ((projMatrix A).toEuclideanLin d)⟫_ℝ =
      ⟪d, (projMatrix A)ᵀ.toEuclideanLin
        (B.toEuclideanLin ((projMatrix A).toEuclideanLin d))⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [hadj]
  congr 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- **Exact quadratic-model decrease identity (Eq. (43))**: when `(τ I + B)` is positive
definite and `(τ I + B) d = -P g`,
`q(x) - q(x + P d) = (1 / 2) (⟪P g, (τ I + B)⁻¹ (P g)⟫ + ⟪d, (τ I + B - Pᵀ B P) d⟫)`. -/
theorem ptctr_quadApprox_sub_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (fVal τ : ℝ) (x g d : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (hH1 : (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B).PosDef)
    (hd : (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B).toEuclideanLin d =
      -((projMatrix A).toEuclideanLin g)) :
    let P := projMatrix A
    let pg := P.toEuclideanLin g
    let H₁ := τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B
    ptctrQuadApprox fVal g B x x - ptctrQuadApprox fVal g B x (x + P.toEuclideanLin d) =
      (1 / 2 : ℝ) * (⟪pg, H₁⁻¹.toEuclideanLin pg⟫_ℝ +
        ⟪d, (H₁ - Pᵀ * B * P).toEuclideanLin d⟫_ℝ) := by
  intro P pg H₁
  have hP_sym : (P.toEuclideanLin : _ →ₗ[ℝ] _).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_projMatrix A)
  have hgPd : ⟪g, P.toEuclideanLin d⟫_ℝ = ⟪pg, d⟫_ℝ := by
    simpa only [pg] using (hP_sym g d).symm
  have hdet : IsUnit H₁.det := (Matrix.isUnit_iff_isUnit_det H₁).mp hH1.isUnit
  have hinv_pg : H₁⁻¹.toEuclideanLin pg = -d := by
    have h1 := congrArg H₁⁻¹.toEuclideanLin hd
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul H₁ hdet,
      Matrix.toLpLin_one, LinearMap.id_apply, map_neg] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  have hterm1 : ⟪pg, H₁⁻¹.toEuclideanLin pg⟫_ℝ = -⟪pg, d⟫_ℝ := by
    rw [hinv_pg, inner_neg_right]
  have hdH1d : ⟪d, H₁.toEuclideanLin d⟫_ℝ = -⟪pg, d⟫_ℝ := by
    rw [hd, inner_neg_right, real_inner_comm]
  have hterm2 : ⟪d, (H₁ - Pᵀ * B * P).toEuclideanLin d⟫_ℝ =
      -⟪pg, d⟫_ℝ - ⟪P.toEuclideanLin d, B.toEuclideanLin (P.toEuclideanLin d)⟫_ℝ := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, hdH1d, inner_projMatrix_mul_projMatrix]
  rw [ptctrQuadApprox_sub_add, hgPd, hterm1, hterm2]
  ring

/-- **Strict positivity of predicted model decrease**: under the positive-definiteness conditions
of Eq. (41), if `P g ≠ 0` and `(τ I + B) d = -P g`, then `0 < q(x) - q(x + P d)`. -/
theorem ptctr_quadApprox_sub_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (fVal τ : ℝ) (x g d : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (hH1 : (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B).PosDef)
    (hH2 : (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B -
      (projMatrix A)ᵀ * B * projMatrix A).PosDef)
    (hd : (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B).toEuclideanLin d =
      -((projMatrix A).toEuclideanLin g))
    (hpg : (projMatrix A).toEuclideanLin g ≠ 0) :
    0 < ptctrQuadApprox fVal g B x x -
      ptctrQuadApprox fVal g B x (x + (projMatrix A).toEuclideanLin d) := by
  rw [ptctr_quadApprox_sub_eq A fVal τ x g d B hH1 hd]
  have h1 : 0 < ⟪(projMatrix A).toEuclideanLin g,
      (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B)⁻¹.toEuclideanLin
        ((projMatrix A).toEuclideanLin g)⟫_ℝ := by
    have hpg' : ((projMatrix A).toEuclideanLin g).ofLp ≠ 0 :=
      fun h0 ↦ hpg (WithLp.ofLp_injective 2 h0)
    have hpos := hH1.inv.dotProduct_mulVec_pos hpg'
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simpa only [star_trivial, Matrix.toLpLin_apply] using hpos
  have h2 : 0 ≤ ⟪d, (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B -
      (projMatrix A)ᵀ * B * projMatrix A).toEuclideanLin d⟫_ℝ := by
    have hnn := hH2.posSemidef.dotProduct_mulVec_nonneg d.ofLp
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simpa only [star_trivial, Matrix.toLpLin_apply] using hnn
  linarith

private lemma quad_decrease_algebraic_bound {a c p r Bnorm : ℝ}
    (ha : 0 < a) (hB : 0 ≤ Bnorm) (hBc : Bnorm ≤ c) (hc3 : c ≤ 3 * Bnorm)
    (hp : 0 ≤ p) (hr : 0 ≤ r) :
    (1 / 2 : ℝ) * p * min r (p / (3 * Bnorm)) ≤
      (1 / 2 : ℝ) * (p ^ 2 / (a + c) + a * r ^ 2) := by
  have hac : 0 < a + c := by linarith
  by_cases hB0 : Bnorm = 0
  · subst hB0
    have hmin : min r (p / (3 * (0 : ℝ))) = 0 := by
      rw [mul_zero, div_zero, min_eq_right hr]
    rw [hmin, mul_zero]
    positivity
  · have hBpos : 0 < Bnorm := lt_of_le_of_ne hB (Ne.symm hB0)
    have hcpos : 0 < c := hBpos.trans_le hBc
    by_cases hcr : c * r ≤ p
    · have hmin_le : min r (p / (3 * Bnorm)) ≤ r := min_le_left _ _
      have h1 : (1 / 2 : ℝ) * p * min r (p / (3 * Bnorm)) ≤ (1 / 2 : ℝ) * (p * r) := by
        nlinarith
      have h2 : p * r ≤ p ^ 2 / (a + c) + a * r ^ 2 := by
        rw [← sub_nonneg]
        have hid : p ^ 2 / (a + c) + a * r ^ 2 - p * r =
            ((p - (a + c) * r) ^ 2 + (a + c) * r * (p - c * r)) / (a + c) := by
          field_simp [hac.ne']; ring
        rw [hid]
        exact div_nonneg (add_nonneg (sq_nonneg _)
          (mul_nonneg (mul_nonneg hac.le hr) (sub_nonneg.mpr hcr))) hac.le
      linarith
    · push Not at hcr
      have hmin_le : min r (p / (3 * Bnorm)) ≤ p / c :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_left hp hcpos hc3)
      have h1 : (1 / 2 : ℝ) * p * min r (p / (3 * Bnorm)) ≤ (1 / 2 : ℝ) * (p ^ 2 / c) := by
        have hmul : p * min r (p / (3 * Bnorm)) ≤ p * (p / c) :=
          mul_le_mul_of_nonneg_left hmin_le hp
        have hsq : p * (p / c) = p ^ 2 / c := by ring
        linarith
      have h2 : p ^ 2 / c ≤ p ^ 2 / (a + c) + a * r ^ 2 := by
        rw [← sub_nonneg]
        have hid : p ^ 2 / (a + c) + a * r ^ 2 - p ^ 2 / c =
            (a * ((c * r) ^ 2 - p ^ 2) + a ^ 2 * c * r ^ 2) / (c * (a + c)) := by
          field_simp [hcpos.ne', hac.ne']; ring
        rw [hid]
        have hsq_ge : p ^ 2 ≤ (c * r) ^ 2 := by nlinarith
        exact div_nonneg (add_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hsq_ge))
          (by positivity)) (mul_pos hcpos hac).le
      linarith

/-- **Stronger direction-norm form of Lemma 1 (Eq. (51))**: for symmetric `B`,
`0 < τ`, `(τ I + B) ≻ 0`, `(τ I + B - Pᵀ B P) ≻ 0`, and `(τ I + B) d = -P g`,
`q(x) - q(x + P d) ≥ (1 / 2) ‖P g‖ min {‖d‖, ‖P g‖ / (3 ‖B‖)}`. -/
theorem ptctr_quadApprox_decrease_dir {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (fVal : ℝ) {τ : ℝ} (hτ : 0 < τ) (x g d : EuclideanSpace ℝ (Fin n))
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (hH1 : (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B).PosDef)
    (hH2 : (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B -
      (projMatrix A)ᵀ * B * projMatrix A).PosDef)
    (hd : (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B).toEuclideanLin d =
      -((projMatrix A).toEuclideanLin g)) :
    (1 / 2 : ℝ) * ‖(projMatrix A).toEuclideanLin g‖ *
        min ‖d‖ (‖(projMatrix A).toEuclideanLin g‖ / (3 * ‖B‖)) ≤
      ptctrQuadApprox fVal g B x x -
        ptctrQuadApprox fVal g B x (x + (projMatrix A).toEuclideanLin d) := by
  by_cases hn : n = 0
  · subst hn
    have hg0 : (projMatrix A).toEuclideanLin g = 0 := Subsingleton.elim _ _
    have hd0 : d = 0 := Subsingleton.elim _ _
    rw [hg0, hd0, map_zero, add_zero, sub_self, norm_zero, mul_zero, zero_mul]
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let P : Matrix (Fin n) (Fin n) ℝ := projMatrix A
    let pg : EuclideanSpace ℝ (Fin n) := P.toEuclideanLin g
    let H₁ : Matrix (Fin n) (Fin n) ℝ := τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B
    let N : Matrix (Fin n) (Fin n) ℝ := B - Pᵀ * B * P
    let H₂ : Matrix (Fin n) (Fin n) ℝ := H₁ - Pᵀ * B * P
    have hP_symm : P.IsSymm := (isHermitian_projMatrix A).isSymm
    have hN_symm : N.IsSymm := by
      rw [Matrix.IsSymm]
      dsimp only [N]
      rw [Matrix.transpose_sub, hB.eq, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hB.eq, ← Matrix.mul_assoc]
    have hN_herm : N.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hN_symm
    let τlb : ℝ := min 0 hN_herm.minEigenvalue
    have hH2_eq : H₂ = τ • (1 : Matrix (Fin n) (Fin n) ℝ) + N := by
      simp only [H₂, H₁, N, add_sub_assoc]
    have hτ_minN_pos : 0 < τ + hN_herm.minEigenvalue := by
      obtain ⟨i, hi⟩ := hN_herm.isLeast_range_eigenvalues_minEigenvalue.1
      let v : EuclideanSpace ℝ (Fin n) := hN_herm.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hN_herm.eigenvectorBasis.norm_eq_one i
      have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
        have h1 := hv_norm
        rw [show v = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at h1
        exact zero_ne_one h1
      have hNv : N.toEuclideanLin v = hN_herm.minEigenvalue • v := by
        apply WithLp.ofLp_injective 2
        simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, hi] using
          hN_herm.mulVec_eigenvectorBasis i
      have hv_pos : 0 < ⟪v, H₂.toEuclideanLin v⟫_ℝ := by
        have hpos := hH2.dotProduct_mulVec_pos hv_ne
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        simpa only [star_trivial, Matrix.toLpLin_apply] using hpos
      have hquad : ⟪v, H₂.toEuclideanLin v⟫_ℝ = τ + hN_herm.minEigenvalue := by
        rw [hH2_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          Matrix.toLpLin_one, LinearMap.id_apply, hNv, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, mul_one]
      linarith
    have ha_pos : 0 < τ + τlb := by
      dsimp only [τlb]
      rcases min_cases (0 : ℝ) hN_herm.minEigenvalue with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin, add_zero]; exact hτ
      · rw [hmin]; exact hτ_minN_pos
    have hP_norm : ‖P‖ ≤ 1 := l2_opNorm_projMatrix_le_one A
    have hN_norm : ‖N‖ ≤ 2 * ‖B‖ := by
      calc ‖B - Pᵀ * B * P‖
          ≤ ‖B‖ + ‖Pᵀ * B * P‖ := norm_sub_le _ _
        _ ≤ ‖B‖ + ‖Pᵀ * B‖ * ‖P‖ := add_le_add le_rfl (Matrix.l2_opNorm_mul _ _)
        _ ≤ ‖B‖ + (‖Pᵀ‖ * ‖B‖) * ‖P‖ :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
        _ ≤ ‖B‖ + (1 * ‖B‖) * 1 := by
            rw [hP_symm.eq]
            exact add_le_add le_rfl (mul_le_mul
              (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)) hP_norm (norm_nonneg _)
              (mul_nonneg zero_le_one (norm_nonneg _)))
        _ = 2 * ‖B‖ := by ring
    have hτlb_le_zero : τlb ≤ 0 := min_le_left _ _
    have hneg_τlb_le : -τlb ≤ 2 * ‖B‖ := by
      have habs_min : |hN_herm.minEigenvalue| ≤ ‖N‖ := by
        rw [hN_herm.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
        exact le_max_left _ _
      have habs_τlb : |τlb| ≤ |hN_herm.minEigenvalue| := by
        dsimp only [τlb]
        rcases min_cases (0 : ℝ) hN_herm.minEigenvalue with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin, abs_zero]; exact abs_nonneg _
        · rw [hmin]
      linarith [neg_abs_le τlb, habs_τlb.trans (habs_min.trans hN_norm)]
    have hH1_norm_le : ‖H₁‖ ≤ τ + ‖B‖ := by
      have h1norm : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp)
          (by have := norm_le_pi_norm (fun _ : Fin n ↦ (1 : ℝ)) ⟨0, Nat.pos_of_ne_zero hn⟩
              simpa only [norm_one] using this)
      calc ‖τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B‖
          ≤ ‖τ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ + ‖B‖ := norm_add_le _ _
        _ = τ + ‖B‖ := by rw [norm_smul, Real.norm_of_nonneg hτ.le, h1norm, mul_one]
    have hH1_norm_pos : 0 < ‖H₁‖ := by
      rw [hH1.posSemidef.l2_opNorm_eq_maxEigenvalue]
      exact hH1.minEigenvalue_pos.trans_le hH1.isHermitian.minEigenvalue_le_maxEigenvalue
    have hterm1 : ‖pg‖ ^ 2 / (τ + ‖B‖) ≤ ⟪pg, H₁⁻¹.toEuclideanLin pg⟫_ℝ := by
      have hlow : ‖H₁‖⁻¹ * ‖pg‖ ^ 2 ≤ ⟪pg, H₁⁻¹.toEuclideanLin pg⟫_ℝ := by
        simpa only [RCLike.re_to_real] using (hH1.inv_quadratic_bounds pg).1
      have hinv : (τ + ‖B‖)⁻¹ ≤ ‖H₁‖⁻¹ := inv_anti₀ hH1_norm_pos hH1_norm_le
      calc ‖pg‖ ^ 2 / (τ + ‖B‖) = (τ + ‖B‖)⁻¹ * ‖pg‖ ^ 2 := by rw [div_eq_inv_mul]
        _ ≤ ‖H₁‖⁻¹ * ‖pg‖ ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
        _ ≤ ⟪pg, H₁⁻¹.toEuclideanLin pg⟫_ℝ := hlow
    have hterm2 : (τ + τlb) * ‖d‖ ^ 2 ≤ ⟪d, H₂.toEuclideanLin d⟫_ℝ := by
      have hray : hN_herm.minEigenvalue * ‖d‖ ^ 2 ≤ ⟪d, N.toEuclideanLin d⟫_ℝ := by
        simpa only [RCLike.re_to_real] using hN_herm.minEigenvalue_mul_norm_sq_le_re_inner d
      have hsplit : ⟪d, H₂.toEuclideanLin d⟫_ℝ = τ * ‖d‖ ^ 2 + ⟪d, N.toEuclideanLin d⟫_ℝ := by
        rw [hH2_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          Matrix.toLpLin_one, LinearMap.id_apply, inner_add_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
      have hle : τlb ≤ hN_herm.minEigenvalue := min_le_right _ _
      rw [hsplit]
      nlinarith [sq_nonneg ‖d‖]
    have hmain : (1 / 2 : ℝ) * (‖pg‖ ^ 2 / ((τ + τlb) + (‖B‖ - τlb)) + (τ + τlb) * ‖d‖ ^ 2) ≤
        ptctrQuadApprox fVal g B x x - ptctrQuadApprox fVal g B x (x + P.toEuclideanLin d) := by
      rw [ptctr_quadApprox_sub_eq A fVal τ x g d B hH1 hd,
        show (τ + τlb) + (‖B‖ - τlb) = τ + ‖B‖ by ring]
      linarith
    exact (quad_decrease_algebraic_bound ha_pos (norm_nonneg B) (by linarith) (by linarith)
      (norm_nonneg pg) (norm_nonneg d)).trans hmain

/-- **Lemma 1 (Lemma 1, Eq. (42))**: for symmetric `B`, `0 < τ`,
`(τ I + B) ≻ 0`, `(τ I + B - Pᵀ B P) ≻ 0`, and `(τ I + B) d = -P g`,
`q(x) - q(x + P d) ≥ (1 / 2) ‖P g‖ min {‖P d‖, ‖P g‖ / (3 ‖B‖)}`. -/
theorem ptctr_quadApprox_decrease {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (fVal : ℝ) {τ : ℝ} (hτ : 0 < τ) (x g d : EuclideanSpace ℝ (Fin n))
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (hH1 : (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B).PosDef)
    (hH2 : (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B -
      (projMatrix A)ᵀ * B * projMatrix A).PosDef)
    (hd : (τ • (1 : Matrix (Fin n) (Fin n) ℝ) + B).toEuclideanLin d =
      -((projMatrix A).toEuclideanLin g)) :
    (1 / 2 : ℝ) * ‖(projMatrix A).toEuclideanLin g‖ *
        min ‖(projMatrix A).toEuclideanLin d‖
          (‖(projMatrix A).toEuclideanLin g‖ / (3 * ‖B‖)) ≤
      ptctrQuadApprox fVal g B x x -
        ptctrQuadApprox fVal g B x (x + (projMatrix A).toEuclideanLin d) := by
  have hPd_le : ‖(projMatrix A).toEuclideanLin d‖ ≤ ‖d‖ := by
    calc ‖(projMatrix A).toEuclideanLin d‖
        ≤ ‖projMatrix A‖ * ‖d‖ := Matrix.l2_opNorm_mulVec (projMatrix A) d
      _ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right (l2_opNorm_projMatrix_le_one A) (norm_nonneg d)
      _ = ‖d‖ := one_mul _
  have hmin : min ‖(projMatrix A).toEuclideanLin d‖
      (‖(projMatrix A).toEuclideanLin g‖ / (3 * ‖B‖)) ≤
      min ‖d‖ (‖(projMatrix A).toEuclideanLin g‖ / (3 * ‖B‖)) :=
    min_le_min hPd_le le_rfl
  exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans
    (ptctr_quadApprox_decrease_dir A fVal hτ x g d hB hH1 hH2 hd)

end ModelDecrease

/-! ### 3. Algorithm 1 State, Step Transition, Sequence, and Invariants -/

section Algorithm1

/-- Iteration state of Algorithm 1 (Ptctr): primal point `x`, objective value `fVal`, gradient `g`,
projected gradient `pg`, Hessian approximation `B`, and time-stepping size `dt`. -/
@[ext]
structure PtctrState (n : ℕ) where
  /-- Current primal iterate `x_k \in \mathbb{R}^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Objective value `f_k = f(x_k)`. -/
  fVal : ℝ
  /-- Objective gradient `g_k = \nabla f(x_k)`. -/
  g : EuclideanSpace ℝ (Fin n)
  /-- Projected gradient `p_{g_k} = P g_k`. -/
  pg : EuclideanSpace ℝ (Fin n)
  /-- Symmetric quasi-Newton Hessian approximation `B_k \in \mathbb{R}^{n \times n}`. -/
  B : Matrix (Fin n) (Fin n) ℝ
  /-- Time-stepping size `Δt_k`. -/
  dt : ℝ

/-- Predictor linear-system matrix `(1 / Δt) I + B` (Eq. (20)). -/
noncomputable def ptctrSubMatrix {n : ℕ} (dt : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / dt) • (1 : Matrix (Fin n) (Fin n) ℝ) + B

/-- Definitional unfolding of `ptctrSubMatrix`. -/
theorem ptctrSubMatrix_def {n : ℕ} (dt : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ptctrSubMatrix dt B = (1 / dt) • (1 : Matrix (Fin n) (Fin n) ℝ) + B := rfl

/-- Projected subproblem matrix `(1 / Δt) I + B - Pᵀ B P` (Eq. (41)). -/
noncomputable def ptctrProjSubMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (dt : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ptctrSubMatrix dt B - (projMatrix A)ᵀ * B * projMatrix A

/-- Definitional unfolding of `ptctrProjSubMatrix`. -/
theorem ptctrProjSubMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (dt : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    ptctrProjSubMatrix A dt B = ptctrSubMatrix dt B - (projMatrix A)ᵀ * B * projMatrix A := rfl

/-- Joint positive-definiteness guard of Algorithm 1 (line 9, Eq. (41)):
both `(1 / Δt) I + B - Pᵀ B P` and `(1 / Δt) I + B` are positive definite. -/
def PtctrPDCond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (dt : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (ptctrProjSubMatrix A dt B).PosDef ∧ (ptctrSubMatrix dt B).PosDef

/-- Definitional unfolding of `PtctrPDCond`. -/
theorem ptctrPDCond_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (dt : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    PtctrPDCond A dt B =
      ((ptctrProjSubMatrix A dt B).PosDef ∧ (ptctrSubMatrix dt B).PosDef) := rfl

@[simp, grind =]
theorem ptctrPDCond_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (dt : ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    PtctrPDCond A dt B ↔
      (ptctrProjSubMatrix A dt B).PosDef ∧ (ptctrSubMatrix dt B).PosDef := Iff.rfl

/-- Predictor search direction `d_k = -((1 / Δt) I + B)⁻¹ p_{g_k}` (Eq. (20)). -/
noncomputable def ptctrSearchDir {n : ℕ} (dt : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (pg : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -((ptctrSubMatrix dt B)⁻¹).toEuclideanLin pg

/-- Definitional unfolding of `ptctrSearchDir`. -/
theorem ptctrSearchDir_def {n : ℕ} (dt : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (pg : EuclideanSpace ℝ (Fin n)) :
    ptctrSearchDir dt B pg = -((ptctrSubMatrix dt B)⁻¹).toEuclideanLin pg := rfl

/-- When `ptctrSubMatrix dt B` is positive definite, `ptctrSearchDir dt B pg` solves
`((1 / dt) I + B) d = -pg` (Eq. (20)). -/
theorem ptctrSubMatrix_mul_searchDir {n : ℕ} {dt : ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hpd : (ptctrSubMatrix dt B).PosDef) (pg : EuclideanSpace ℝ (Fin n)) :
    (ptctrSubMatrix dt B).toEuclideanLin (ptctrSearchDir dt B pg) = -pg := by
  have hdet : IsUnit (ptctrSubMatrix dt B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [ptctrSearchDir_def, map_neg, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.mul_nonsing_inv _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Projected trial iterate `x_k + P d_k` (Eq. (25)). -/
noncomputable def ptctrTrialPoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (st : PtctrState n) : EuclideanSpace ℝ (Fin n) :=
  st.x + (projMatrix A).toEuclideanLin (ptctrSearchDir st.dt st.B st.pg)

/-- Definitional unfolding of `ptctrTrialPoint`. -/
theorem ptctrTrialPoint_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (st : PtctrState n) :
    ptctrTrialPoint A st =
      st.x + (projMatrix A).toEuclideanLin (ptctrSearchDir st.dt st.B st.pg) := rfl

/-- Step-level reduction ratio `\rho_k` of Algorithm 1 (lines 9–14): evaluates `ptctrRatio` at
`ptctrTrialPoint` when `PtctrPDCond` holds, and returns `-1` otherwise. -/
noncomputable def ptctrStepRatio {m n : ℕ} (prob : LinearEqProblem m n)
    (st : PtctrState n) : ℝ :=
  by
    classical
    exact if PtctrPDCond prob.A st.dt st.B then
      ptctrRatio prob.f st.fVal st.g st.B st.x (ptctrTrialPoint prob.A st)
    else -1

/-- Definitional unfolding of `ptctrStepRatio`. -/
theorem ptctrStepRatio_def {m n : ℕ} (prob : LinearEqProblem m n) (st : PtctrState n) :
    ptctrStepRatio prob st =
      by
        classical
        exact if PtctrPDCond prob.A st.dt st.B then
          ptctrRatio prob.f st.fVal st.g st.B st.x (ptctrTrialPoint prob.A st)
        else -1 := rfl

/-- Evaluation of `ptctrStepRatio` when `PtctrPDCond` holds. -/
theorem ptctrStepRatio_of_pd {m n : ℕ} (prob : LinearEqProblem m n) (st : PtctrState n)
    (hpd : PtctrPDCond prob.A st.dt st.B) :
    ptctrStepRatio prob st =
      ptctrRatio prob.f st.fVal st.g st.B st.x (ptctrTrialPoint prob.A st) := by
  classical
  rw [ptctrStepRatio_def, ite_eq_left hpd]

/-- Evaluation of `ptctrStepRatio` when `PtctrPDCond` fails. -/
theorem ptctrStepRatio_of_not_pd {m n : ℕ} (prob : LinearEqProblem m n) (st : PtctrState n)
    (hpd : ¬ PtctrPDCond prob.A st.dt st.B) :
    ptctrStepRatio prob st = -1 := by
  classical
  rw [ptctrStepRatio_def, ite_eq_right hpd]

/-- If `0 ≤ etaA` and `etaA < ptctrStepRatio prob st`, then `PtctrPDCond` holds. -/
theorem ptctrPDCond_of_etaA_lt_stepRatio {m n : ℕ} (prob : LinearEqProblem m n)
    (st : PtctrState n) {etaA : ℝ} (hetaA : 0 ≤ etaA)
    (hacc : etaA < ptctrStepRatio prob st) :
    PtctrPDCond prob.A st.dt st.B := by
  by_contra hnot
  rw [ptctrStepRatio_of_not_pd prob st hnot] at hacc
  linarith

/-- Specialization of Lemma 1 to a `PtctrState` satisfying `st.pg = P st.g`, `0 < st.dt`,
`st.B.IsSymm`, and `PtctrPDCond`. -/
theorem ptctr_quadApprox_decrease_state {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (st : PtctrState n) (hpg : st.pg = (projMatrix A).toEuclideanLin st.g)
    (hdt : 0 < st.dt) (hB : st.B.IsSymm) (hpd : PtctrPDCond A st.dt st.B) :
    (1 / 2 : ℝ) * ‖st.pg‖ *
        min ‖(projMatrix A).toEuclideanLin (ptctrSearchDir st.dt st.B st.pg)‖
          (‖st.pg‖ / (3 * ‖st.B‖)) ≤
      ptctrQuadApprox st.fVal st.g st.B st.x st.x -
        ptctrQuadApprox st.fVal st.g st.B st.x (ptctrTrialPoint A st) := by
  rw [ptctrTrialPoint_def, hpg]
  exact ptctr_quadApprox_decrease A st.fVal (one_div_pos.mpr hdt) st.x st.g
    (ptctrSearchDir st.dt st.B ((projMatrix A).toEuclideanLin st.g)) hB hpd.2 hpd.1
    (ptctrSubMatrix_mul_searchDir hpd.2 ((projMatrix A).toEuclideanLin st.g))

/-- Strict positivity of predicted model decrease for a `PtctrState` with `st.pg = P st.g`,
`st.pg ≠ 0`, and `PtctrPDCond`. -/
theorem ptctr_quadApprox_sub_pos_state {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (st : PtctrState n) (hpg_eq : st.pg = (projMatrix A).toEuclideanLin st.g)
    (hpg_ne : st.pg ≠ 0) (hpd : PtctrPDCond A st.dt st.B) :
    0 < ptctrQuadApprox st.fVal st.g st.B st.x st.x -
      ptctrQuadApprox st.fVal st.g st.B st.x (ptctrTrialPoint A st) := by
  rw [ptctrTrialPoint_def, hpg_eq]
  exact ptctr_quadApprox_sub_pos A st.fVal (1 / st.dt) st.x st.g
    (ptctrSearchDir st.dt st.B ((projMatrix A).toEuclideanLin st.g)) st.B hpd.2 hpd.1
    (ptctrSubMatrix_mul_searchDir hpd.2 ((projMatrix A).toEuclideanLin st.g))
    (hpg_eq ▸ hpg_ne)

/-- Moving from `st.x` to `ptctrTrialPoint A st` preserves the SVD-reduced constraint
`(reducedV A)ᵀ x = reducedRhs A b`. -/
theorem ptctrTrialPoint_reduced_feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (st : PtctrState n)
    (hx : (reducedV A)ᵀ.toEuclideanLin st.x = reducedRhs A b) :
    (reducedV A)ᵀ.toEuclideanLin (ptctrTrialPoint A st) = reducedRhs A b := by
  have hVP : (reducedV A)ᵀ * projMatrix A = 0 := by
    rw [projMatrix_eq_one_sub_reducedV_mul_transpose A, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, reducedV_transpose_mul_self A, Matrix.one_mul, sub_self]
  rw [ptctrTrialPoint_def, map_add, hx, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    hVP, map_zero, LinearMap.zero_apply, add_zero]

/-- Moving from a feasible iterate `st.x` to `ptctrTrialPoint prob.A st` preserves feasibility
`prob.IsFeasible`. -/
theorem ptctrTrialPoint_feasible {m n : ℕ} (prob : LinearEqProblem m n) (st : PtctrState n)
    (hx : prob.IsFeasible st.x) : prob.IsFeasible (ptctrTrialPoint prob.A st) := by
  have hx' : prob.A.toEuclideanLin st.x = prob.b := (LinearEqProblem.isFeasible_iff prob st.x).mp hx
  rw [LinearEqProblem.isFeasible_iff, ptctrTrialPoint_def, map_add, hx',
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, mul_projMatrix, map_zero,
    LinearMap.zero_apply, add_zero]

/-- Initial state of Algorithm 1 (lines 3–7): projects `x₀` onto the SVD-reduced constraint plane
via `projectReduced`, sets `B₀ = 1`, evaluates `f₀`, `g₀ = ∇ f(x₀^F)`, `p_{g_0} = P g₀`, and sets
`Δt_0 = ptctrInitDt p_{g_0}`. -/
noncomputable def ptctrInit {m n : ℕ} (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : PtctrState n :=
  let xF := projectReduced prob.A prob.b x₀
  let g₀ := ∇ prob.f xF
  let pg₀ := (projMatrix prob.A).toEuclideanLin g₀
  { x := xF, fVal := prob.f xF, g := g₀, pg := pg₀, B := 1, dt := ptctrInitDt pg₀ }

/-- Definitional unfolding of `ptctrInit`. -/
theorem ptctrInit_def {m n : ℕ} (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ptctrInit prob x₀ =
      let xF := projectReduced prob.A prob.b x₀
      let g₀ := ∇ prob.f xF
      let pg₀ := (projMatrix prob.A).toEuclideanLin g₀
      { x := xF, fVal := prob.f xF, g := g₀, pg := pg₀, B := 1, dt := ptctrInitDt pg₀ } := rfl

@[simp, grind =] theorem ptctrInit_x {m n : ℕ} (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : (ptctrInit prob x₀).x = projectReduced prob.A prob.b x₀ :=
  rfl

@[simp, grind =] theorem ptctrInit_fVal {m n : ℕ} (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (ptctrInit prob x₀).fVal = prob.f (projectReduced prob.A prob.b x₀) := rfl

@[simp, grind =] theorem ptctrInit_g {m n : ℕ} (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (ptctrInit prob x₀).g = ∇ prob.f (projectReduced prob.A prob.b x₀) := rfl

@[simp, grind =] theorem ptctrInit_pg {m n : ℕ} (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (ptctrInit prob x₀).pg =
      (projMatrix prob.A).toEuclideanLin (∇ prob.f (projectReduced prob.A prob.b x₀)) := rfl

@[simp, grind =] theorem ptctrInit_B {m n : ℕ} (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : (ptctrInit prob x₀).B = 1 := rfl

@[simp, grind =] theorem ptctrInit_dt {m n : ℕ} (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (ptctrInit prob x₀).dt = ptctrInitDt (ptctrInit prob x₀).pg := rfl

/-- One iteration of the Algorithm 1 `while` loop (lines 8–24). When `‖st.pg‖ ≤ params.eps`,
the loop has terminated and `st` is held constant; otherwise a trial step is evaluated,
accepted iff `params.etaA < ρ_k` (with guarded BFGS update of `B`), and `Δt` is adjusted
via `ptctrAdjustDt`. -/
noncomputable def ptctrStep {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (st : PtctrState n) : PtctrState n :=
  if ‖st.pg‖ ≤ params.eps then
    st
  else
    let rho := ptctrStepRatio prob st
    let dtNext := ptctrAdjustDt params st.dt rho
    if rho ≤ params.etaA then
      { st with dt := dtNext }
    else
      let xNext := ptctrTrialPoint prob.A st
      let gNext := ∇ prob.f xNext
      let pgNext := (projMatrix prob.A).toEuclideanLin gNext
      let BNext := ptctrBfgsStep st.B (xNext - st.x) (pgNext - st.pg)
      { x := xNext, fVal := prob.f xNext, g := gNext, pg := pgNext, B := BNext, dt := dtNext }

/-- Definitional unfolding of `ptctrStep`. -/
theorem ptctrStep_def {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (st : PtctrState n) :
    ptctrStep params prob st =
      if ‖st.pg‖ ≤ params.eps then
        st
      else
        let rho := ptctrStepRatio prob st
        let dtNext := ptctrAdjustDt params st.dt rho
        if rho ≤ params.etaA then
          { st with dt := dtNext }
        else
          let xNext := ptctrTrialPoint prob.A st
          let gNext := ∇ prob.f xNext
          let pgNext := (projMatrix prob.A).toEuclideanLin gNext
          let BNext := ptctrBfgsStep st.B (xNext - st.x) (pgNext - st.pg)
          { x := xNext, fVal := prob.f xNext, g := gNext, pg := pgNext,
            B := BNext, dt := dtNext } := rfl

/-- Terminated branch of `ptctrStep`: when `‖st.pg‖ ≤ params.eps`, the state is fixed. -/
theorem ptctrStep_of_norm_le {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (st : PtctrState n) (hstop : ‖st.pg‖ ≤ params.eps) :
    ptctrStep params prob st = st := by
  rw [ptctrStep_def, ite_eq_left hstop]

/-- Rejected branch of `ptctrStep`: when `params.eps < ‖st.pg‖` and
`ptctrStepRatio prob st ≤ params.etaA`, only `dt` is updated via `ptctrAdjustDt`. -/
theorem ptctrStep_of_reject {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (st : PtctrState n) (hrun : params.eps < ‖st.pg‖)
    (hrej : ptctrStepRatio prob st ≤ params.etaA) :
    ptctrStep params prob st =
      { st with dt := ptctrAdjustDt params st.dt (ptctrStepRatio prob st) } := by
  rw [ptctrStep_def, ite_eq_right (not_le.mpr hrun), ite_eq_left hrej]

/-- Accepted branch of `ptctrStep`: when `params.eps < ‖st.pg‖` and
`params.etaA < ptctrStepRatio prob st`, the state advances to `ptctrTrialPoint` with updated
gradient, projected gradient, guarded BFGS matrix, and time step. -/
theorem ptctrStep_of_accept {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (st : PtctrState n) (hrun : params.eps < ‖st.pg‖)
    (hacc : params.etaA < ptctrStepRatio prob st) :
    ptctrStep params prob st =
      let xNext := ptctrTrialPoint prob.A st
      let gNext := ∇ prob.f xNext
      let pgNext := (projMatrix prob.A).toEuclideanLin gNext
      { x := xNext, fVal := prob.f xNext, g := gNext, pg := pgNext,
        B := ptctrBfgsStep st.B (xNext - st.x) (pgNext - st.pg),
        dt := ptctrAdjustDt params st.dt (ptctrStepRatio prob st) } := by
  rw [ptctrStep_def, ite_eq_right (not_le.mpr hrun), ite_eq_right (not_le.mpr hacc)]

/-- Sequence of iterates generated by Algorithm 1 (Ptctr) from initial point `x₀`. -/
noncomputable def ptctrSeq {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → PtctrState n
  | 0 => ptctrInit prob x₀
  | k + 1 => ptctrStep params prob (ptctrSeq params prob x₀ k)

/-- Evaluation of `ptctrSeq` at step `0`. -/
@[simp, grind =]
theorem ptctrSeq_zero {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ptctrSeq params prob x₀ 0 = ptctrInit prob x₀ := rfl

/-- Evaluation of `ptctrSeq` at step `k + 1`. -/
@[simp, grind =]
theorem ptctrSeq_succ {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ptctrSeq params prob x₀ (k + 1) = ptctrStep params prob (ptctrSeq params prob x₀ k) := rfl

/-- Induction helper for invariants preserved across all three branches of `ptctrStep`. -/
private lemma ptctrSeq_invariant {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (P : PtctrState n → Prop)
    (h0 : P (ptctrInit prob x₀))
    (hrej : ∀ st, P st → params.eps < ‖st.pg‖ → ptctrStepRatio prob st ≤ params.etaA →
      P { st with dt := ptctrAdjustDt params st.dt (ptctrStepRatio prob st) })
    (hacc : ∀ st, P st → params.eps < ‖st.pg‖ → params.etaA < ptctrStepRatio prob st →
      let xNext := ptctrTrialPoint prob.A st
      let gNext := ∇ prob.f xNext
      let pgNext := (projMatrix prob.A).toEuclideanLin gNext
      P { x := xNext, fVal := prob.f xNext, g := gNext, pg := pgNext,
          B := ptctrBfgsStep st.B (xNext - st.x) (pgNext - st.pg),
          dt := ptctrAdjustDt params st.dt (ptctrStepRatio prob st) }) (k : ℕ) :
    P (ptctrSeq params prob x₀ k) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [ptctrSeq_succ]
    by_cases hstop : ‖(ptctrSeq params prob x₀ k).pg‖ ≤ params.eps
    · rw [ptctrStep_of_norm_le _ _ _ hstop]; exact ih
    · by_cases hre : ptctrStepRatio prob (ptctrSeq params prob x₀ k) ≤ params.etaA
      · rw [ptctrStep_of_reject _ _ _ (not_le.mp hstop) hre]
        exact hrej _ ih (not_le.mp hstop) hre
      · rw [ptctrStep_of_accept _ _ _ (not_le.mp hstop) (not_le.mp hre)]
        exact hacc _ ih (not_le.mp hstop) (not_le.mp hre)

/-- Every iterate of `ptctrSeq` satisfies the SVD-reduced constraint `(reducedV A)ᵀ x = b_r`. -/
theorem ptctrSeq_reduced_feasible {m n : ℕ} (params : PtctrParams)
    (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (reducedV prob.A)ᵀ.toEuclideanLin (ptctrSeq params prob x₀ k).x =
      reducedRhs prob.A prob.b :=
  ptctrSeq_invariant params prob x₀
    (fun st ↦ (reducedV prob.A)ᵀ.toEuclideanLin st.x = reducedRhs prob.A prob.b)
    (reducedV_transpose_toEuclideanLin_projectReduced prob.A prob.b x₀)
    (fun _ ih _ _ ↦ ih)
    (fun st ih _ _ ↦ ptctrTrialPoint_reduced_feasible prob.A prob.b st ih) k

/-- Every iterate of `ptctrSeq` is a Euclidean least-squares solution for `(prob.A, prob.b)`. -/
theorem ptctrSeq_isLeastSquaresSol {m n : ℕ} (params : PtctrParams)
    (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    prob.A.IsLeastSquaresSol prob.b (ptctrSeq params prob x₀ k).x :=
  (isLeastSquaresSol_iff_reducedV_transpose_eq prob.A prob.b _).mpr
    (ptctrSeq_reduced_feasible params prob x₀ k)

/-- Whenever `A x = b` is consistent, every iterate of `ptctrSeq` is feasible (`A x_k = b`). -/
theorem ptctrSeq_isFeasible_of_consistent {m n : ℕ} (params : PtctrParams)
    (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n))
    (hcons : ∃ y : EuclideanSpace ℝ (Fin n), prob.IsFeasible y) (k : ℕ) :
    prob.IsFeasible (ptctrSeq params prob x₀ k).x :=
  (toEuclideanLin_eq_iff_reducedV_transpose_eq_of_consistent hcons _).mpr
    (ptctrSeq_reduced_feasible params prob x₀ k)

/-- State consistency invariant: along `ptctrSeq`, `fVal = f(x)`, `g = ∇ f(x)`, and `pg = P g`. -/
theorem ptctrSeq_state_consistent {m n : ℕ} (params : PtctrParams)
    (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (ptctrSeq params prob x₀ k).fVal = prob.f (ptctrSeq params prob x₀ k).x ∧
      (ptctrSeq params prob x₀ k).g = ∇ prob.f (ptctrSeq params prob x₀ k).x ∧
      (ptctrSeq params prob x₀ k).pg =
        (projMatrix prob.A).toEuclideanLin (ptctrSeq params prob x₀ k).g :=
  ptctrSeq_invariant params prob x₀
    (fun st ↦ st.fVal = prob.f st.x ∧ st.g = ∇ prob.f st.x ∧
      st.pg = (projMatrix prob.A).toEuclideanLin st.g)
    ⟨rfl, rfl, rfl⟩
    (fun _ ih _ _ ↦ ih)
    (fun _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩) k

/-- Along `ptctrSeq`, `fVal` equals `prob.f x`. -/
theorem ptctrSeq_fVal_eq {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (ptctrSeq params prob x₀ k).fVal = prob.f (ptctrSeq params prob x₀ k).x :=
  (ptctrSeq_state_consistent params prob x₀ k).1

/-- Along `ptctrSeq`, `g` equals `∇ prob.f x`. -/
theorem ptctrSeq_g_eq {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (ptctrSeq params prob x₀ k).g = ∇ prob.f (ptctrSeq params prob x₀ k).x :=
  (ptctrSeq_state_consistent params prob x₀ k).2.1

/-- Along `ptctrSeq`, `pg` equals `(projMatrix prob.A).toEuclideanLin g`. -/
theorem ptctrSeq_pg_eq {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (ptctrSeq params prob x₀ k).pg =
      (projMatrix prob.A).toEuclideanLin (ptctrSeq params prob x₀ k).g :=
  (ptctrSeq_state_consistent params prob x₀ k).2.2

/-- Every Hessian approximation `(ptctrSeq params prob x₀ k).B` is positive definite. -/
theorem ptctrSeq_B_posDef {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (ptctrSeq params prob x₀ k).B.PosDef :=
  ptctrSeq_invariant params prob x₀ (fun st ↦ st.B.PosDef) Matrix.PosDef.one
    (fun _ ih _ _ ↦ ih) (fun _ ih _ _ ↦ posDef_ptctrBfgsStep ih _ _) k

/-- Every Hessian approximation `(ptctrSeq params prob x₀ k).B` is symmetric. -/
theorem ptctrSeq_B_isSymm {m n : ℕ} (params : PtctrParams) (prob : LinearEqProblem m n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (ptctrSeq params prob x₀ k).B.IsSymm :=
  (ptctrSeq_B_posDef params prob x₀ k).isHermitian.isSymm

/-- Under `params.Admissible`, every time-stepping size `(ptctrSeq params prob x₀ k).dt` is
strictly positive. -/
theorem ptctrSeq_dt_pos {m n : ℕ} {params : PtctrParams} (hadm : params.Admissible)
    (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    0 < (ptctrSeq params prob x₀ k).dt :=
  ptctrSeq_invariant params prob x₀ (fun st ↦ 0 < st.dt) (ptctrInitDt_pos _)
    (fun _ ih _ _ ↦ ptctrAdjustDt_pos hadm ih _)
    (fun _ ih _ _ ↦ ptctrAdjustDt_pos hadm ih _) k

/-- Quantitative objective decrease on an accepted step of `ptctrSeq`:
`0 < q_k(x_k) - q_k(x_{k+1})` and
`params.etaA * (q_k(x_k) - q_k(x_{k+1})) ≤ f(x_k) - f(x_{k+1})`. -/
theorem ptctrSeq_accept_decrease {m n : ℕ} {params : PtctrParams} (hadm : params.Admissible)
    (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hrun : params.eps < ‖(ptctrSeq params prob x₀ k).pg‖)
    (hacc : params.etaA < ptctrStepRatio prob (ptctrSeq params prob x₀ k)) :
    let st := ptctrSeq params prob x₀ k
    let denom := ptctrQuadApprox st.fVal st.g st.B st.x st.x -
      ptctrQuadApprox st.fVal st.g st.B st.x (ptctrTrialPoint prob.A st)
    0 < denom ∧ params.etaA * denom ≤ st.fVal - (ptctrSeq params prob x₀ (k + 1)).fVal := by
  intro st denom
  have hpd : PtctrPDCond prob.A st.dt st.B :=
    ptctrPDCond_of_etaA_lt_stepRatio prob st hadm.1.le hacc
  have hpg_ne : st.pg ≠ 0 := fun h0 ↦ by
    have hnorm : ‖st.pg‖ = 0 := by rw [h0, norm_zero]
    linarith [hadm.2.2.2.2.2.2.2.2]
  have hdenom_pos : 0 < denom :=
    ptctr_quadApprox_sub_pos_state prob.A st (ptctrSeq_pg_eq params prob x₀ k) hpg_ne hpd
  have hratio :
      ptctrStepRatio prob st = (st.fVal - prob.f (ptctrTrialPoint prob.A st)) / denom := by
    rw [ptctrStepRatio_of_pd prob st hpd, ptctrRatio_of_ne_zero _ _ _ _ _ _ hdenom_pos.ne']
  have hnext : (ptctrSeq params prob x₀ (k + 1)).fVal = prob.f (ptctrTrialPoint prob.A st) := by
    rw [ptctrSeq_succ, ptctrStep_of_accept params prob st hrun hacc]
  rw [hnext]
  rw [hratio, lt_div_iff₀ hdenom_pos] at hacc
  exact ⟨hdenom_pos, hacc.le⟩

/-- Single-step objective monotonicity along `ptctrSeq` under `params.Admissible`. -/
theorem ptctrSeq_fVal_succ_le {m n : ℕ} {params : PtctrParams} (hadm : params.Admissible)
    (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (ptctrSeq params prob x₀ (k + 1)).fVal ≤ (ptctrSeq params prob x₀ k).fVal := by
  by_cases hstop : ‖(ptctrSeq params prob x₀ k).pg‖ ≤ params.eps
  · rw [ptctrSeq_succ, ptctrStep_of_norm_le _ _ _ hstop]
  · by_cases hrej : ptctrStepRatio prob (ptctrSeq params prob x₀ k) ≤ params.etaA
    · rw [ptctrSeq_succ, ptctrStep_of_reject _ _ _ (not_le.mp hstop) hrej]
    · obtain ⟨hdenom, hdec⟩ :=
        ptctrSeq_accept_decrease hadm prob x₀ (not_le.mp hstop) (not_le.mp hrej)
      have hprod : 0 ≤ params.etaA * _ := mul_nonneg hadm.1.le hdenom.le
      linarith

/-- Objective values along `ptctrSeq` are monotonically nonincreasing (`Antitone`). -/
theorem ptctrSeq_fVal_antitone {m n : ℕ} {params : PtctrParams} (hadm : params.Admissible)
    (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun k ↦ (ptctrSeq params prob x₀ k).fVal) :=
  antitone_nat_of_succ_le (ptctrSeq_fVal_succ_le hadm prob x₀)

/-- Every iterate of `ptctrSeq` lies in the initial sublevel set `prob.f x_k ≤ prob.f x₀^F`. -/
theorem ptctrSeq_obj_le_init {m n : ℕ} {params : PtctrParams} (hadm : params.Admissible)
    (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    prob.f (ptctrSeq params prob x₀ k).x ≤ prob.f (projectReduced prob.A prob.b x₀) := by
  rw [← ptctrSeq_fVal_eq params prob x₀ k]
  exact ptctrSeq_fVal_antitone hadm prob x₀ (Nat.zero_le k)

/-- Once the termination criterion `‖p_{g_N}‖ ≤ params.eps` is met at index `N`, `ptctrSeq`
remains constant for all `k ≥ N`. -/
theorem ptctrSeq_const_of_norm_le {m n : ℕ} (params : PtctrParams)
    (prob : LinearEqProblem m n) (x₀ : EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (hstop : ‖(ptctrSeq params prob x₀ N).pg‖ ≤ params.eps) :
    ∀ k : ℕ, N ≤ k → ptctrSeq params prob x₀ k = ptctrSeq params prob x₀ N := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, ptctrSeq_succ, ih (Nat.le_add_right N d),
      ptctrStep_of_norm_le params prob _ hstop]

end Algorithm1

/-! ### 4. Concrete Step-0 Witness on Appendix A Example 1 (`m = 1, n = 2`) -/

section Example1Witness

private lemma hasGradientAt_testEx1Obj_one (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (testEx1Obj 1) (WithLp.toLp 2 ![2 * x.ofLp 0, 20 * x.ofLp 1]) x := by
  have hfun : testEx1Obj 1 = fun y : EuclideanSpace ℝ (Fin 2) ↦
      y.ofLp 0 * y.ofLp 0 + 10 * (y.ofLp 1 * y.ofLp 1) := by
    ext y
    simp only [testEx1Obj_apply, Fin.sum_univ_one]
    change y.ofLp 0 ^ 2 + 10 * y.ofLp 1 ^ 2 = _
    ring
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap.toContinuousLinearMap
  let c1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap.toContinuousLinearMap
  have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) c0 x := c0.hasFDerivAt
  have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) c1 x := c1.hasFDerivAt
  have h0 := hc0.mul hc0
  have h1 := (hc1.mul hc1).const_mul (10 : ℝ)
  refine (h0.add h1).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, smul_eq_mul]
  rw [Fin.sum_univ_two]
  change (x.ofLp 0 * v.ofLp 0 + x.ofLp 0 * v.ofLp 0) +
      10 * (x.ofLp 1 * v.ofLp 1 + x.ofLp 1 * v.ofLp 1) =
    v.ofLp 0 * (2 * x.ofLp 0) + v.ofLp 1 * (20 * x.ofLp 1)
  ring

/-- Explicit orthogonal kernel projector of Example 1 (`m = 1, n = 2`):
`projMatrix (testEx1Matrix 1) = Matrix.of (fun i j ↦ if i = j then 1 / 2 else -(1 / 2))`. -/
theorem projMatrix_testEx1Matrix_one :
    projMatrix (testEx1Matrix 1) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  have hFull : FullRowRank (testEx1Matrix 1) :=
    (fullRowRank_iff _).mpr (testEx1Matrix_transpose_mulVec_injective 1)
  rw [projMatrix_eq_one_sub_transpose_mul_inv_mul hFull]
  have hAAt : testEx1Matrix 1 * (testEx1Matrix 1)ᵀ = Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, testEx1Matrix_apply, Matrix.of_apply]
    norm_num
  have hAAt_inv : (testEx1Matrix 1 * (testEx1Matrix 1)ᵀ)⁻¹ =
      Matrix.of fun _ _ : Fin 1 ↦ (1 / 2 : ℝ) := by
    rw [hAAt]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
    norm_num
  rw [hAAt_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_one, testEx1Matrix_apply, Matrix.of_apply] <;>
    norm_num

private lemma projEx1_mul_vec (a b : ℝ) :
    (projMatrix (testEx1Matrix 1)).toEuclideanLin (WithLp.toLp 2 ![a, b]) =
      WithLp.toLp 2 ![(a - b) / 2, (b - a) / 2] := by
  rw [projMatrix_testEx1Matrix_one]
  apply WithLp.ofLp_injective 2
  ext i
  change ∑ j : Fin 2, (if i = j then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) * (![a, b] j) =
    ![(a - b) / 2, (b - a) / 2] i
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp <;> ring

/-- **Concrete step-0 witness of Algorithm 1 on Appendix A Example 1 (`m = 1, n = 2`)**:
starting from `x₀ = (2, 2)` with `standardPtctrParams (1 / 1000000)`, Algorithm 1 leaves `x₀`
unchanged under SVD projection, sets `Δt₀ = 1 / 100`, computes the exact reduction ratio
`ρ₀ = 191 / 201`, accepts the step to `x₁ = (220 / 101, 184 / 101)` with enlarged time step
`Δt₁ = 1 / 50`, updates `B₁` via exact `Optimization.bfgsUpdate` with `y₀ = 11 • s₀` and
`B₁ = Matrix.of (fun i j ↦ if i = j then 6 else -5)`, strictly decreases the objective, and
satisfies Lemma 1 (`ptctr_quadApprox_decrease`). -/
theorem ptctr_example1_step0_witness :
    let prob : LinearEqProblem 1 2 := ⟨testEx1Obj 1, testEx1Matrix 1, testEx1Rhs 1⟩
    let params : PtctrParams := standardPtctrParams (1 / 1000000)
    let st0 := ptctrSeq params prob (testEx1Init 1) 0
    let st1 := ptctrSeq params prob (testEx1Init 1) 1
    let s0 := st1.x - st0.x
    let y0 := st1.pg - st0.pg
    params.Admissible ∧
      st0.x = testEx1Init 1 ∧
      st0.fVal = 44 ∧
      st0.g = WithLp.toLp 2 ![4, 40] ∧
      st0.pg = WithLp.toLp 2 ![-18, 18] ∧
      st0.dt = 1 / 100 ∧
      PtctrPDCond prob.A st0.dt st0.B ∧
      ptctrStepRatio prob st0 = 191 / 201 ∧
      st1.x = WithLp.toLp 2 ![220 / 101, 184 / 101] ∧
      st1.dt = 1 / 50 ∧
      st1.fVal < st0.fVal ∧
      0 < y0.ofLp ⬝ᵥ s0.ofLp ∧
      y0 = (11 : ℝ) • s0 ∧
      st1.B = Optimization.bfgsUpdate st0.B s0.ofLp y0.ofLp ∧
      st1.B = Matrix.of (fun i j : Fin 2 ↦ if i = j then (6 : ℝ) else -5) ∧
      (1 / 2 : ℝ) * ‖st0.pg‖ *
          min ‖(projMatrix prob.A).toEuclideanLin (ptctrSearchDir st0.dt st0.B st0.pg)‖
            (‖st0.pg‖ / (3 * ‖st0.B‖)) ≤
        ptctrQuadApprox st0.fVal st0.g st0.B st0.x st0.x -
          ptctrQuadApprox st0.fVal st0.g st0.B st0.x st1.x := by
  dsimp only
  let prob : LinearEqProblem 1 2 := ⟨testEx1Obj 1, testEx1Matrix 1, testEx1Rhs 1⟩
  let params : PtctrParams := standardPtctrParams (1 / 1000000)
  let st0 := ptctrSeq params prob (testEx1Init 1) 0
  let st1 := ptctrSeq params prob (testEx1Init 1) 1
  have hadm : params.Admissible := standardPtctrParams_admissible (by norm_num)
  have hP : projMatrix prob.A =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else -(1 / 2 : ℝ) :=
    projMatrix_testEx1Matrix_one
  have hx0_feas : prob.A.toEuclideanLin (testEx1Init 1) = prob.b :=
    WithLp.ofLp_injective 2 (testEx1Init_feasible 1)
  have hx0_eq : st0.x = testEx1Init 1 := by
    change projectReduced prob.A prob.b (testEx1Init 1) = testEx1Init 1
    rw [projectReduced_eq_projectToAffine (testEx1Matrix_transpose_mulVec_injective 1),
      projectToAffine_def, hx0_feas, sub_self, map_zero, add_zero]
  have hf0 : st0.fVal = 44 := by
    rw [ptctrSeq_fVal_eq, hx0_eq]
    simp only [prob, testEx1Obj_apply, testEx1Init_apply, Fin.sum_univ_one]
    norm_num
  have hg0 : st0.g = WithLp.toLp 2 ![4, 40] := by
    rw [ptctrSeq_g_eq, hx0_eq, (hasGradientAt_testEx1Obj_one (testEx1Init 1)).gradient]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [testEx1Init_apply] <;> norm_num
  have hpg0 : st0.pg = WithLp.toLp 2 ![-18, 18] := by
    rw [ptctrSeq_pg_eq, hg0]
    exact (projEx1_mul_vec 4 40).trans (by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num)
  have hpg0_sq : ‖st0.pg‖ ^ 2 = 648 := by
    rw [hpg0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hpg0_ne : st0.pg ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hpg0_sq; norm_num at hpg0_sq
  have hpg0_gt_eps : params.eps < ‖st0.pg‖ := by
    have hsq : params.eps ^ 2 < ‖st0.pg‖ ^ 2 := by
      rw [hpg0_sq]; simp only [params, standardPtctrParams_eps]; norm_num
    nlinarith [norm_nonneg st0.pg]
  have hdt0 : st0.dt = 1 / 100 := by
    have hle100 : ‖st0.pg‖ ≤ 100 :=
      le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [hpg0_sq]; norm_num)
    change ptctrInitDt st0.pg = 1 / 100
    rw [ptctrInitDt_of_ne_zero hpg0_ne, min_eq_left]
    exact (one_div_le_one_div (by norm_num) (norm_pos_iff.mpr hpg0_ne)).mpr hle100
  have hB0 : st0.B = 1 := rfl
  have hsub0 : ptctrSubMatrix st0.dt st0.B = (101 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [ptctrSubMatrix_def, hdt0, hB0]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hproj0_eq : ptctrProjSubMatrix prob.A st0.dt st0.B =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (201 / 2 : ℝ) else 1 / 2 := by
    rw [ptctrProjSubMatrix_def, hsub0, hB0, Matrix.mul_one,
      (isHermitian_projMatrix prob.A).isSymm.eq, projMatrix_mul_self, hP]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hpd0 : PtctrPDCond prob.A st0.dt st0.B := by
    refine ⟨?_, by rw [hsub0]; exact Matrix.PosDef.one.smul (by norm_num)⟩
    have hsym : (ptctrProjSubMatrix prob.A st0.dt st0.B).IsSymm := by
      rw [hproj0_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
    refine (Matrix.isHermitian_iff_isSymm.mpr hsym).posDef_fin_two_iff_trace_pos_and_det_pos.mpr ?_
    rw [hproj0_eq]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply]
    norm_num
  have hsub0_inv : (ptctrSubMatrix st0.dt st0.B)⁻¹ =
      (1 / 101 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hsub0]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
  have hd0 : ptctrSearchDir st0.dt st0.B st0.pg = WithLp.toLp 2 ![18 / 101, -(18 / 101)] := by
    rw [ptctrSearchDir_def, hsub0_inv, hpg0, map_smul, LinearMap.smul_apply,
      Matrix.toLpLin_one, LinearMap.id_apply]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp <;> norm_num
  have hPd0 : (projMatrix prob.A).toEuclideanLin (ptctrSearchDir st0.dt st0.B st0.pg) =
      WithLp.toLp 2 ![18 / 101, -(18 / 101)] := by
    rw [hd0]
    exact (projEx1_mul_vec (18 / 101) (-(18 / 101))).trans (by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num)
  have htrial : ptctrTrialPoint prob.A st0 = WithLp.toLp 2 ![220 / 101, 184 / 101] := by
    rw [ptctrTrialPoint_def, hx0_eq, hPd0]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [testEx1Init_apply] <;> norm_num
  have hf_trial : prob.f (ptctrTrialPoint prob.A st0) = 386960 / 10201 := by
    rw [htrial]
    simp only [prob, testEx1Obj_apply, Fin.sum_univ_one]
    change (220 / 101 : ℝ) ^ 2 + 10 * (184 / 101 : ℝ) ^ 2 = 386960 / 10201
    norm_num
  have hdenom0 : ptctrQuadApprox st0.fVal st0.g st0.B st0.x st0.x -
      ptctrQuadApprox st0.fVal st0.g st0.B st0.x (ptctrTrialPoint prob.A st0) = 65124 / 10201 := by
    rw [ptctrTrialPoint_def, ptctrQuadApprox_sub_add, hPd0, hg0, hB0,
      Matrix.toLpLin_one, LinearMap.id_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hrho0 : ptctrStepRatio prob st0 = 191 / 201 := by
    rw [ptctrStepRatio_of_pd prob st0 hpd0,
      ptctrRatio_of_ne_zero _ _ _ _ _ _ (by rw [hdenom0]; norm_num), hdenom0, hf0, hf_trial]
    norm_num
  have hacc0 : params.etaA < ptctrStepRatio prob st0 := by
    rw [hrho0]; simp only [params, standardPtctrParams_etaA]; norm_num
  have hstep1 : st1 =
      let xNext := ptctrTrialPoint prob.A st0
      let gNext := ∇ prob.f xNext
      let pgNext := (projMatrix prob.A).toEuclideanLin gNext
      { x := xNext, fVal := prob.f xNext, g := gNext, pg := pgNext,
        B := ptctrBfgsStep st0.B (xNext - st0.x) (pgNext - st0.pg),
        dt := ptctrAdjustDt params st0.dt (ptctrStepRatio prob st0) } := by
    change ptctrStep params prob st0 = _
    exact ptctrStep_of_accept params prob st0 hpg0_gt_eps hacc0
  have hx1 : st1.x = WithLp.toLp 2 ![220 / 101, 184 / 101] := by
    rw [hstep1]; exact htrial
  have hdt1 : st1.dt = 1 / 50 := by
    rw [hstep1]; dsimp only
    rw [ptctrAdjustDt_of_abs_le params st0.dt (ptctrStepRatio prob st0)
      (by rw [hrho0]; simp only [params, standardPtctrParams_eta1]; norm_num),
      hdt0, standardPtctrParams_gamma1]
    norm_num
  have hf1_lt : st1.fVal < st0.fVal := by
    rw [ptctrSeq_fVal_eq, hx1, ← htrial, hf_trial, hf0]; norm_num
  have hs0 : st1.x - st0.x = WithLp.toLp 2 ![18 / 101, -(18 / 101)] := by
    rw [hx1, hx0_eq]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp [testEx1Init_apply] <;> norm_num
  have hg1 : st1.g = WithLp.toLp 2 ![440 / 101, 3680 / 101] := by
    rw [ptctrSeq_g_eq, hx1, (hasGradientAt_testEx1Obj_one _).gradient]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp <;> norm_num
  have hpg1 : st1.pg = WithLp.toLp 2 ![-(1620 / 101), 1620 / 101] := by
    rw [ptctrSeq_pg_eq, hg1]
    exact (projEx1_mul_vec (440 / 101) (3680 / 101)).trans (by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num)
  have hy0 : st1.pg - st0.pg = WithLp.toLp 2 ![198 / 101, -(198 / 101)] := by
    rw [hpg1, hpg0]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp <;> norm_num
  have hy0_eq : st1.pg - st0.pg = (11 : ℝ) • (st1.x - st0.x) := by
    rw [hy0, hs0]
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;> simp <;> norm_num
  have hys0 : 0 < (st1.pg - st0.pg).ofLp ⬝ᵥ (st1.x - st0.x).ofLp := by
    rw [hy0, hs0]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hs0_ne : st1.x - st0.x ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) (hs0.symm.trans h0)
    simp at h00
  have hB1_bfgs : st1.B = Optimization.bfgsUpdate st0.B (st1.x - st0.x).ofLp
      (st1.pg - st0.pg).ofLp := by
    have hB1_step : st1.B = ptctrBfgsStep st0.B (st1.x - st0.x) (st1.pg - st0.pg) := by
      rw [hstep1]
    rw [hB1_step]
    exact ptctrBfgsStep_eq_bfgsUpdate_of_posDef (ptctrSeq_B_posDef params prob (testEx1Init 1) 0)
      hs0_ne hys0
  have hB1_mat : st1.B = Matrix.of (fun i j : Fin 2 ↦ if i = j then (6 : ℝ) else -5) := by
    rw [hB1_bfgs, hB0, hs0, hy0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Optimization.bfgsUpdate_apply, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hlem31 : (1 / 2 : ℝ) * ‖st0.pg‖ *
      min ‖(projMatrix prob.A).toEuclideanLin (ptctrSearchDir st0.dt st0.B st0.pg)‖
        (‖st0.pg‖ / (3 * ‖st0.B‖)) ≤
      ptctrQuadApprox st0.fVal st0.g st0.B st0.x st0.x -
        ptctrQuadApprox st0.fVal st0.g st0.B st0.x st1.x := by
    have hx1' : st1.x = ptctrTrialPoint prob.A st0 := by rw [hstep1]
    rw [hx1']
    exact ptctr_quadApprox_decrease_state prob.A st0
      (ptctrSeq_pg_eq params prob (testEx1Init 1) 0)
      (ptctrSeq_dt_pos hadm prob (testEx1Init 1) 0)
      (ptctrSeq_B_isSymm params prob (testEx1Init 1) 0) hpd0
  exact ⟨hadm, hx0_eq, hf0, hg0, hpg0, hdt0, hpd0, hrho0, hx1, hdt1, hf1_lt, hys0, hy0_eq,
    hB1_bfgs, hB1_mat, hlem31⟩

end Example1Witness

end Papers.arxiv_2005_05965
