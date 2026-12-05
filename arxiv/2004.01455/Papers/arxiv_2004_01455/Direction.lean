module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Zhao, Hongwei Liu, Zexian Liu, "New
   subspace minimization conjugate gradient methods based on regularization model for
   unconstrained optimization", arXiv:2004.01455 (v1), https://arxiv.org/abs/2004.01455v1. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_01455.Subproblem2D

/-!
# Subspace Regularized Search Directions, Algorithm Dispatch, and Descent Bounds

Formalization in Lean 4 under standard Lean axioms of the switching rules, two-dimensional subspace
regularized search directions (`SMCG_PR1` and `SMCG_PR2`), Hestenes–Stiefel fallback, restart
counter updates, sufficient descent bound, norm bound, and sharpness witness for $\xi_3 = 1$ from
Zhao, Liu, and Liu (`arXiv:2004.01455v1`).

## Main declarations

- **Parameters & counters**: `Papers.arxiv_2004_01455.SMCGVariant`,
  `Papers.arxiv_2004_01455.SMCGDirParams`, `Papers.arxiv_2004_01455.SMCGDirParams.IsValidWeak`,
  `Papers.arxiv_2004_01455.SMCGDirParams.IsValid`, `Papers.arxiv_2004_01455.SMCGAlgCounters`.
- **Switching & curvature**: `Papers.arxiv_2004_01455.yuanRatio`,
  `Papers.arxiv_2004_01455.quadPredRatio`, `Papers.arxiv_2004_01455.CondQuadClose`,
  `Papers.arxiv_2004_01455.CondQuadTheta`, `Papers.arxiv_2004_01455.CondIllCond`,
  `Papers.arxiv_2004_01455.CondSecantWellCond`, `Papers.arxiv_2004_01455.CondHSCurv`,
  `Papers.arxiv_2004_01455.CondCollinearGradStep`, `Papers.arxiv_2004_01455.quadRelError`,
  `Papers.arxiv_2004_01455.quadAbsError`, `Papers.arxiv_2004_01455.rhoBBCG3`,
  `Papers.arxiv_2004_01455.subspaceB`, `Papers.arxiv_2004_01455.subspaceDelta`,
  `Papers.arxiv_2004_01455.subspaceB_posDef`, `Papers.arxiv_2004_01455.quadSubspaceCoeffs`,
  `Papers.arxiv_2004_01455.quadSubspaceDir`.
- **Regularized directions**: `Papers.arxiv_2004_01455.sigmaOne`,
  `Papers.arxiv_2004_01455.subproblemQBar`, `Papers.arxiv_2004_01455.selfScaledTruncParam`,
  `Papers.arxiv_2004_01455.selfScaledScaleFactor`, `Papers.arxiv_2004_01455.selfScaledDir`,
  `Papers.arxiv_2004_01455.selfScaledDir_isMinOn_subspaceB`, `Papers.arxiv_2004_01455.sigmaTwo`,
  `Papers.arxiv_2004_01455.euclidScaledSecularRoot`,
  `Papers.arxiv_2004_01455.euclidScaledLambda`, `Papers.arxiv_2004_01455.euclidScaledDeltaWith`,
  `Papers.arxiv_2004_01455.euclidScaledSubspaceDirWith`,
  `Papers.arxiv_2004_01455.euclidScaledDir`,
  `Papers.arxiv_2004_01455.euclidScaledDir_isMinOn_subspaceB`,
  `Papers.arxiv_2004_01455.hsBeta`, `Papers.arxiv_2004_01455.hsDir`.
- **Dispatch & main bounds**: `Papers.arxiv_2004_01455.smcgStep2Counters`,
  `Papers.arxiv_2004_01455.smcgShouldRestart`, `Papers.arxiv_2004_01455.smcgStepCounters`,
  `Papers.arxiv_2004_01455.smcgDir`, `Papers.arxiv_2004_01455.smcgC₁`,
  `Papers.arxiv_2004_01455.smcgC₁_def`, `Papers.arxiv_2004_01455.smcgC₂`,
  `Papers.arxiv_2004_01455.smcgC₂_def`, `Papers.arxiv_2004_01455.lemma4_1`,
  `Papers.arxiv_2004_01455.lemma4_1_strict_descent`,
  `Papers.arxiv_2004_01455.lemma4_2_without_hs`, `Papers.arxiv_2004_01455.lemma4_2`,
  `Papers.arxiv_2004_01455.case3_xi3_one_non_descent_witness`.

## Source correspondence

- `template.tex` (`arXiv:2004.01455v1`), Sections 3.1 & 4:
  eqs. (3.1)–(3.24), `(697)`, Algorithm 1 Steps 2–3, `(4.2)`, Lemma 4.1, and Lemma 4.2.

## Formalization Notes

- **Section 3.1, eq. (3.23) and Lemma 4.1 (`eq:4.3`)**: the source allows
  $0 \le \xi_3 \le 1$ in eq. (3.23) and sets
  $c_1 = \min\{\frac{1}{2}, 1 - \xi_3, \frac{2}{3\xi_2}, \frac{1}{3\xi_2}, \frac{2}{5\xi_2}\}$ in
  Lemma 4.1. At the boundary $\xi_3 = 1$, $1 - \xi_3 = 0$, so `c₁ = 0` and strict descent
  $g_k^T d_k < 0$ can fail in Case 3 (`case3_xi3_one_non_descent_witness`). Accordingly, `lemma4_1`
  and `lemma4_2` hold under `SMCGDirParams.IsValidWeak` ($0 \le \xi_3 \le 1$), whereas strict
  descent (`lemma4_1_strict_descent`) and convergence require `SMCGDirParams.IsValid`
  ($0 \le \xi_3 < 1$).
-/

@[expose] public section

namespace Papers.arxiv_2004_01455

open Matrix
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace

/-! ### Private Euclidean-Space Bridges -/

section PrivateEuclidean

private lemma euclidean_inner_eq_dotProduct {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫_ℝ = dotProduct x.ofLp y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma euclidean_norm_sq_eq_dotProduct {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, euclidean_inner_eq_dotProduct]

private lemma euclidean_toLp_subspaceVec {n : ℕ} (g s : EuclideanSpace ℝ (Fin n))
    (u : Fin 2 → ℝ) : WithLp.toLp 2 (subspaceVec g.ofLp s.ofLp u) = u 0 • g + u 1 • s := by
  ext i; simp [subspaceVec_def]

end PrivateEuclidean

/-! ### Section 1: Method Variants, Parameters, and Counters -/

section ParamsAndCounters

/-- Variant of the $p$-regularized subspace minimization conjugate gradient method: `.pr1` uses
the Hessian-scaled norm ($A_k = H_k$), while `.pr2` uses the Euclidean norm ($A_k = I$). -/
inductive SMCGVariant | pr1 | pr2 deriving DecidableEq

/-- Hyperparameters and thresholds governing switching, regularization, and restarts. -/
structure SMCGDirParams where
  /-- Regularization exponent $p > 2$. -/ p : ℝ
  /-- Lower secant curvature ratio bound $\xi_1 > 0$. -/ ξ₁ : ℝ
  /-- Upper secant curvature ratio bound $\xi_2 > 0$. -/ ξ₂ : ℝ
  /-- Hestenes–Stiefel descent margin parameter $\xi_3 \in [0, 1)$. -/ ξ₃ : ℝ
  /-- Relative quadratic discrepancy threshold $\xi_4 > 0$. -/ ξ₄ : ℝ
  /-- Absolute quadratic discrepancy threshold $\xi_5 > 0$. -/ ξ₅ : ℝ
  /-- Tight Yuan closeness threshold $c_1 > 0$. -/ quadC₁ : ℝ
  /-- Loose Yuan closeness threshold $c_2 > 0$. -/ quadC₂ : ℝ
  /-- Quadratic actual-to-predicted reduction tolerance $\gamma \in (0, 1)$. -/ γ : ℝ
  /-- Maximum consecutive non-gradient steps before restart. -/ maxRestart : ℕ
  /-- Minimum consecutive quadratic-close steps triggering restart. -/ minQuad : ℕ

/-- Weak validity predicate for `SMCGDirParams`, permitting the boundary value `ξ₃ = 1`. -/
def SMCGDirParams.IsValidWeak (cfg : SMCGDirParams) : Prop :=
  2 < cfg.p ∧ 0 < cfg.ξ₁ ∧ 0 < cfg.ξ₂ ∧ 0 ≤ cfg.ξ₃ ∧ cfg.ξ₃ ≤ 1 ∧ 0 < cfg.ξ₄ ∧
    0 < cfg.ξ₅ ∧ 0 < cfg.quadC₁ ∧ 0 < cfg.quadC₂ ∧ 0 < cfg.γ ∧ cfg.γ < 1 ∧
    0 < cfg.maxRestart ∧ 0 < cfg.minQuad

lemma SMCGDirParams.isValidWeak_def (cfg : SMCGDirParams) :
    cfg.IsValidWeak ↔ 2 < cfg.p ∧ 0 < cfg.ξ₁ ∧ 0 < cfg.ξ₂ ∧ 0 ≤ cfg.ξ₃ ∧ cfg.ξ₃ ≤ 1 ∧
      0 < cfg.ξ₄ ∧ 0 < cfg.ξ₅ ∧ 0 < cfg.quadC₁ ∧ 0 < cfg.quadC₂ ∧ 0 < cfg.γ ∧ cfg.γ < 1 ∧
      0 < cfg.maxRestart ∧ 0 < cfg.minQuad := Iff.rfl

/-- Strict validity predicate for `SMCGDirParams` (`ξ₃ < 1`). -/
def SMCGDirParams.IsValid (cfg : SMCGDirParams) : Prop :=
  2 < cfg.p ∧ 0 < cfg.ξ₁ ∧ 0 < cfg.ξ₂ ∧ 0 ≤ cfg.ξ₃ ∧ cfg.ξ₃ < 1 ∧ 0 < cfg.ξ₄ ∧
    0 < cfg.ξ₅ ∧ 0 < cfg.quadC₁ ∧ 0 < cfg.quadC₂ ∧ 0 < cfg.γ ∧ cfg.γ < 1 ∧
    0 < cfg.maxRestart ∧ 0 < cfg.minQuad

lemma SMCGDirParams.isValid_def (cfg : SMCGDirParams) :
    cfg.IsValid ↔ 2 < cfg.p ∧ 0 < cfg.ξ₁ ∧ 0 < cfg.ξ₂ ∧ 0 ≤ cfg.ξ₃ ∧ cfg.ξ₃ < 1 ∧
      0 < cfg.ξ₄ ∧ 0 < cfg.ξ₅ ∧ 0 < cfg.quadC₁ ∧ 0 < cfg.quadC₂ ∧ 0 < cfg.γ ∧ cfg.γ < 1 ∧
      0 < cfg.maxRestart ∧ 0 < cfg.minQuad := Iff.rfl

lemma SMCGDirParams.IsValid.toIsValidWeak {cfg : SMCGDirParams} (h : cfg.IsValid) :
    cfg.IsValidWeak := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.le, h.2.2.2.2.2⟩
lemma SMCGDirParams.IsValidWeak.p_gt_two {cfg : SMCGDirParams} (h : cfg.IsValidWeak) : 2 < cfg.p :=
  h.1
lemma SMCGDirParams.IsValidWeak.ξ₁_pos {cfg : SMCGDirParams} (h : cfg.IsValidWeak) : 0 < cfg.ξ₁ :=
  h.2.1
lemma SMCGDirParams.IsValidWeak.ξ₂_pos {cfg : SMCGDirParams} (h : cfg.IsValidWeak) : 0 < cfg.ξ₂ :=
  h.2.2.1
lemma SMCGDirParams.IsValid.ξ₃_lt_one {cfg : SMCGDirParams} (h : cfg.IsValid) : cfg.ξ₃ < 1 :=
  h.2.2.2.2.1

/-- Iteration counters maintained across steps for restart and gradient-step tracking. -/
structure SMCGAlgCounters where
  /-- Steps elapsed since the last restart (`iterRestart`). -/ iterRestart : ℕ
  /-- Cumulative number of gradient restarts (`numgrad`). -/ numgrad : ℕ
  /-- Consecutive steps satisfying the quadratic closeness condition (`iterQuad`). -/ iterQuad : ℕ
  /-- Consecutive non-gradient steps since the last steepest-descent step (`isnotgra`). -/
  isnotgra : ℕ
  deriving DecidableEq

end ParamsAndCounters

/-! ### Section 2: Switching Quantities and Conditions -/

section SwitchingConditions

variable {n : ℕ}

/-- Yuan's quadratic closeness ratio $t_k$. -/
noncomputable def yuanRatio (fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |2 * (fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ) / ⟪sPrev, yPrev⟫_ℝ - 1|

lemma yuanRatio_def (fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    yuanRatio fPrev fCurr gCurr sPrev yPrev =
      |2 * (fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ) / ⟪sPrev, yPrev⟫_ℝ - 1| := rfl

lemma yuanRatio_nonneg (fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    0 ≤ yuanRatio fPrev fCurr gCurr sPrev yPrev := abs_nonneg _

/-- Quadratic actual-to-predicted reduction ratio $\theta_k$. -/
noncomputable def quadPredRatio (fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    ℝ := (fPrev - fCurr) / ((1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ - ⟪gCurr, sPrev⟫_ℝ)

lemma quadPredRatio_def (fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    quadPredRatio fPrev fCurr gCurr sPrev yPrev =
      (fPrev - fCurr) / ((1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ - ⟪gCurr, sPrev⟫_ℝ) := rfl

/-- Yuan quadratic closeness condition $t_k \le c_1 \vee (t_k \le c_2 \wedge t_{k-1} \le c_2)$. -/
def CondQuadClose (tCurr tPrev c₁ c₂ : ℝ) : Prop := tCurr ≤ c₁ ∨ (tCurr ≤ c₂ ∧ tPrev ≤ c₂)

lemma condQuadClose_def (tCurr tPrev c₁ c₂ : ℝ) :
    CondQuadClose tCurr tPrev c₁ c₂ ↔ tCurr ≤ c₁ ∨ (tCurr ≤ c₂ ∧ tPrev ≤ c₂) := Iff.rfl

/-- Quadratic reduction proximity condition with nonzero denominator guard and
$|\theta_k - 1| < \gamma$. -/
def CondQuadTheta (fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    Prop := (1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ - ⟪gCurr, sPrev⟫_ℝ ≠ 0 ∧
  |quadPredRatio fPrev fCurr gCurr sPrev yPrev - 1| < γ

lemma condQuadTheta_def (fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    CondQuadTheta fPrev fCurr gCurr sPrev yPrev γ ↔
      (1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ - ⟪gCurr, sPrev⟫_ℝ ≠ 0 ∧
        |quadPredRatio fPrev fCurr gCurr sPrev yPrev - 1| < γ := Iff.rfl

/-- Ill-conditioning / far-from-minimizer condition. -/
def CondIllCond (fPrev fCurr : ℝ) (gPrev gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : Prop :=
  ⟪sPrev, yPrev⟫_ℝ ^ 2 ≤ (1e-5 : ℝ) * ‖sPrev‖ ^ 2 * ‖yPrev‖ ^ 2 ∧
    (fCurr - fPrev - (1 / 2 : ℝ) * (⟪gPrev, sPrev⟫_ℝ + ⟪gCurr, sPrev⟫_ℝ)) ^ 2 ≤
      (1e-6 : ℝ) * ‖sPrev‖ ^ 2 * ‖yPrev‖ ^ 2

lemma condIllCond_def (fPrev fCurr : ℝ) (gPrev gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    CondIllCond fPrev fCurr gPrev gCurr sPrev yPrev ↔ ⟪sPrev, yPrev⟫_ℝ ^ 2 ≤
      (1e-5 : ℝ) * ‖sPrev‖ ^ 2 * ‖yPrev‖ ^ 2 ∧ (fCurr - fPrev - (1 / 2 : ℝ) *
        (⟪gPrev, sPrev⟫_ℝ + ⟪gCurr, sPrev⟫_ℝ)) ^ 2 ≤ (1e-6 : ℝ) * ‖sPrev‖ ^ 2 * ‖yPrev‖ ^ 2 :=
  Iff.rfl

/-- Well-conditioned secant condition. -/
def CondSecantWellCond (sPrev yPrev : EuclideanSpace ℝ (Fin n)) (ξ₁ ξ₂ : ℝ) : Prop :=
  0 < ⟪sPrev, yPrev⟫_ℝ ∧ ξ₁ ≤ ⟪sPrev, yPrev⟫_ℝ / ‖sPrev‖ ^ 2 ∧ ‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ ≤ ξ₂

lemma condSecantWellCond_def (sPrev yPrev : EuclideanSpace ℝ (Fin n)) (ξ₁ ξ₂ : ℝ) :
    CondSecantWellCond sPrev yPrev ξ₁ ξ₂ ↔ 0 < ⟪sPrev, yPrev⟫_ℝ ∧
      ξ₁ ≤ ⟪sPrev, yPrev⟫_ℝ / ‖sPrev‖ ^ 2 ∧ ‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ ≤ ξ₂ := Iff.rfl

/-- `0 < ξ₁` and the secant ratio bounds automatically imply `0 < ⟪s, y⟫`, `s ≠ 0`, and `y ≠ 0`. -/
theorem condSecantWellCond_of_bounds {sPrev yPrev : EuclideanSpace ℝ (Fin n)} {ξ₁ ξ₂ : ℝ}
    (hξ₁ : 0 < ξ₁) (hlo : ξ₁ ≤ ⟪sPrev, yPrev⟫_ℝ / ‖sPrev‖ ^ 2)
    (hhi : ‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ ≤ ξ₂) : CondSecantWellCond sPrev yPrev ξ₁ ξ₂ := by
  have hdiv : 0 < ⟪sPrev, yPrev⟫_ℝ / ‖sPrev‖ ^ 2 := lt_of_lt_of_le hξ₁ hlo
  refine ⟨(div_pos_iff_of_pos_right ?_).mp hdiv, hlo, hhi⟩
  by_contra hle; push Not at hle; rw [le_antisymm hle (sq_nonneg _), div_zero] at hdiv
  exact lt_irrefl 0 hdiv

lemma CondSecantWellCond.left_ne_zero {sPrev yPrev : EuclideanSpace ℝ (Fin n)} {ξ₁ ξ₂ : ℝ}
    (hξ₁ : 0 < ξ₁) (h : CondSecantWellCond sPrev yPrev ξ₁ ξ₂) : sPrev ≠ 0 := fun hs ↦ by
  linarith [show ξ₁ ≤ 0 by simpa [hs] using h.2.1]

lemma CondSecantWellCond.right_ne_zero {sPrev yPrev : EuclideanSpace ℝ (Fin n)} {ξ₁ ξ₂ : ℝ}
    (h : CondSecantWellCond sPrev yPrev ξ₁ ξ₂) : yPrev ≠ 0 := fun hy ↦ by
  have hpos := h.1; simp [hy] at hpos

lemma CondSecantWellCond.bounds_iff {sPrev yPrev : EuclideanSpace ℝ (Fin n)} {ξ₁ ξ₂ : ℝ}
    (hξ₁ : 0 < ξ₁) : CondSecantWellCond sPrev yPrev ξ₁ ξ₂ ↔
      ξ₁ ≤ ⟪sPrev, yPrev⟫_ℝ / ‖sPrev‖ ^ 2 ∧ ‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ ≤ ξ₂ :=
  ⟨fun h ↦ h.2, fun ⟨hlo, hhi⟩ ↦ condSecantWellCond_of_bounds hξ₁ hlo hhi⟩

lemma CondSecantWellCond.inner_div_norm_sq_le {sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁) (h : CondSecantWellCond sPrev yPrev ξ₁ ξ₂) :
    ⟪sPrev, yPrev⟫_ℝ / ‖sPrev‖ ^ 2 ≤ ‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ := by
  have hcs : ⟪sPrev, yPrev⟫_ℝ ^ 2 ≤ ‖sPrev‖ ^ 2 * ‖yPrev‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm sPrev yPrev) 2
    rwa [sq_abs, mul_pow] at h1
  rw [div_le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (h.left_ne_zero hξ₁))) h.1]; linarith

/-- Hestenes–Stiefel fallback admissibility condition. -/
def CondHSCurv (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) (ξ₁ ξ₃ : ℝ) : Prop :=
  0 < ⟪sPrev, yPrev⟫_ℝ ∧ gCurr ≠ 0 ∧ |⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ| /
    (⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2) ≤ ξ₃ ∧ ξ₁ ≤ ⟪sPrev, yPrev⟫_ℝ / ‖sPrev‖ ^ 2

lemma condHSCurv_def (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) (ξ₁ ξ₃ : ℝ) :
    CondHSCurv gCurr sPrev yPrev ξ₁ ξ₃ ↔ 0 < ⟪sPrev, yPrev⟫_ℝ ∧ gCurr ≠ 0 ∧
      |⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ| / (⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2) ≤ ξ₃ ∧
        ξ₁ ≤ ⟪sPrev, yPrev⟫_ℝ / ‖sPrev‖ ^ 2 := Iff.rfl

lemma CondHSCurv.left_ne_zero {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)} {ξ₁ ξ₃ : ℝ}
    (hξ₁ : 0 < ξ₁) (h : CondHSCurv gCurr sPrev yPrev ξ₁ ξ₃) : sPrev ≠ 0 := fun hs ↦ by
  linarith [show ξ₁ ≤ 0 by simpa [hs] using h.2.2.2]

/-- Collinearity safeguard $\langle g_k, s_{k-1} \rangle^2 > (1 - 10^{-5}) \|g_k\|^2
\|s_{k-1}\|^2$ for `SMCG_PR2`. -/
def CondCollinearGradStep (gCurr sPrev : EuclideanSpace ℝ (Fin n)) : Prop :=
  (1 - 1e-5 : ℝ) * ‖gCurr‖ ^ 2 * ‖sPrev‖ ^ 2 < ⟪gCurr, sPrev⟫_ℝ ^ 2

lemma condCollinearGradStep_def (gCurr sPrev : EuclideanSpace ℝ (Fin n)) :
    CondCollinearGradStep gCurr sPrev ↔
      (1 - 1e-5 : ℝ) * ‖gCurr‖ ^ 2 * ‖sPrev‖ ^ 2 < ⟪gCurr, sPrev⟫_ℝ ^ 2 := Iff.rfl

/-- Relative quadratic discrepancy $r_{k-1}$. -/
noncomputable def quadRelError (fPrev fCurr : ℝ) (gPrev gCurr sPrev : EuclideanSpace ℝ (Fin n)) :
    ℝ := |fCurr / (fPrev + (1 / 2 : ℝ) * (⟪gPrev, sPrev⟫_ℝ + ⟪gCurr, sPrev⟫_ℝ)) - 1|

lemma quadRelError_def (fPrev fCurr : ℝ) (gPrev gCurr sPrev : EuclideanSpace ℝ (Fin n)) :
    quadRelError fPrev fCurr gPrev gCurr sPrev =
      |fCurr / (fPrev + (1 / 2 : ℝ) * (⟪gPrev, sPrev⟫_ℝ + ⟪gCurr, sPrev⟫_ℝ)) - 1| := rfl

/-- Absolute quadratic discrepancy $\bar r_{k-1}$. -/
noncomputable def quadAbsError (fPrev fCurr : ℝ) (gPrev gCurr sPrev : EuclideanSpace ℝ (Fin n)) :
    ℝ := |fCurr - fPrev - (1 / 2 : ℝ) * (⟪gPrev, sPrev⟫_ℝ + ⟪gCurr, sPrev⟫_ℝ)|

lemma quadAbsError_def (fPrev fCurr : ℝ) (gPrev gCurr sPrev : EuclideanSpace ℝ (Fin n)) :
    quadAbsError fPrev fCurr gPrev gCurr sPrev =
      |fCurr - fPrev - (1 / 2 : ℝ) * (⟪gPrev, sPrev⟫_ℝ + ⟪gCurr, sPrev⟫_ℝ)| := rfl

end SwitchingConditions

/-! ### Section 3: Subspace Curvature Model and Quadratic Direction -/

section SubspaceQuadratic

variable {n : ℕ}

/-- Dai–Kou `BBCG3` curvature estimate $\rho_k^{\mathrm{BBCG3}}$. -/
noncomputable def rhoBBCG3 (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (3 / 2 : ℝ) * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖gCurr‖ ^ 2

lemma rhoBBCG3_def (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : rhoBBCG3 gCurr sPrev yPrev =
    (3 / 2 : ℝ) * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖gCurr‖ ^ 2 := rfl

lemma rhoBBCG3_nonneg (gCurr sPrev : EuclideanSpace ℝ (Fin n)) {yPrev : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 ≤ ⟪sPrev, yPrev⟫_ℝ) : 0 ≤ rhoBBCG3 gCurr sPrev yPrev := by
  rw [rhoBBCG3_def]
  exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hsy)) (sq_nonneg _)

lemma rhoBBCG3_pos {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hg : gCurr ≠ 0) (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) : 0 < rhoBBCG3 gCurr sPrev yPrev := by
  have hy_ne : yPrev ≠ 0 := fun hy ↦ by simp [hy] at hsy
  rw [rhoBBCG3_def]
  exact mul_pos (mul_pos (by norm_num)
    (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hy_ne)) hsy)) (sq_pos_of_pos (norm_pos_iff.mpr hg))

@[simp]
lemma rhoBBCG3_zero_grad (sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    rhoBBCG3 (0 : EuclideanSpace ℝ (Fin n)) sPrev yPrev = 0 := by simp [rhoBBCG3_def]

/-- Two-dimensional subspace Hessian approximation `subspaceB`. -/
noncomputable def subspaceB (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  twoByTwoSym (rhoBBCG3 gCurr sPrev yPrev) ⟪gCurr, yPrev⟫_ℝ ⟪sPrev, yPrev⟫_ℝ

lemma subspaceB_def (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : subspaceB gCurr sPrev yPrev =
    twoByTwoSym (rhoBBCG3 gCurr sPrev yPrev) ⟪gCurr, yPrev⟫_ℝ ⟪sPrev, yPrev⟫_ℝ := rfl

lemma subspaceB_isHermitian (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    (subspaceB gCurr sPrev yPrev).IsHermitian := by
  rw [subspaceB_def]; exact isHermitian_twoByTwoSym _ _ _

/-- Determinant $\Delta_k = \rho_k \langle s_{k-1}, y_{k-1} \rangle -
\langle g_k, y_{k-1} \rangle^2$ of `subspaceB`. -/
noncomputable def subspaceDelta (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rhoBBCG3 gCurr sPrev yPrev * ⟪sPrev, yPrev⟫_ℝ - ⟪gCurr, yPrev⟫_ℝ ^ 2

lemma subspaceDelta_def (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    subspaceDelta gCurr sPrev yPrev =
      rhoBBCG3 gCurr sPrev yPrev * ⟪sPrev, yPrev⟫_ℝ - ⟪gCurr, yPrev⟫_ℝ ^ 2 := rfl

lemma subspaceB_det (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    (subspaceB gCurr sPrev yPrev).det = subspaceDelta gCurr sPrev yPrev := by
  rw [subspaceB_def, twoByTwoSym_det, subspaceDelta_def]

@[simp]
lemma subspaceDelta_zero_grad (sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    subspaceDelta (0 : EuclideanSpace ℝ (Fin n)) sPrev yPrev = 0 := by simp [subspaceDelta_def]

/-- Lower bound $\frac{1}{2} \|y_{k-1}\|^2 \|g_k\|^2 \le \Delta_k$ whenever
$0 < \langle s_{k-1}, y_{k-1} \rangle$. -/
theorem subspaceDelta_ge (gCurr : EuclideanSpace ℝ (Fin n))
    {sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) :
    (1 / 2 : ℝ) * ‖yPrev‖ ^ 2 * ‖gCurr‖ ^ 2 ≤ subspaceDelta gCurr sPrev yPrev := by
  have hcs : ⟪gCurr, yPrev⟫_ℝ ^ 2 ≤ ‖gCurr‖ ^ 2 * ‖yPrev‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm gCurr yPrev) 2
    rwa [sq_abs, mul_pow] at h1
  have hmul : rhoBBCG3 gCurr sPrev yPrev * ⟪sPrev, yPrev⟫_ℝ =
      (3 / 2 : ℝ) * ‖yPrev‖ ^ 2 * ‖gCurr‖ ^ 2 := by rw [rhoBBCG3_def]; field_simp [hsy.ne']
  rw [subspaceDelta_def, hmul]; linarith

/-- Strict positivity $0 < \Delta_k$ whenever $g_k \ne 0$ and
$0 < \langle s_{k-1}, y_{k-1} \rangle$. -/
theorem subspaceDelta_pos {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hg : gCurr ≠ 0) (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) : 0 < subspaceDelta gCurr sPrev yPrev := by
  have hy_ne : yPrev ≠ 0 := fun hy ↦ by simp [hy] at hsy
  linarith [subspaceDelta_ge gCurr hsy, mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (sq_pos_of_pos (norm_pos_iff.mpr hy_ne))) (sq_pos_of_pos (norm_pos_iff.mpr hg))]

/-- Positive definiteness of `subspaceB` when $g_k \ne 0$ and $0 < \langle s_{k-1}, y_{k-1}
\rangle$. -/
theorem subspaceB_posDef {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hg : gCurr ≠ 0) (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) : (subspaceB gCurr sPrev yPrev).PosDef :=
  posDef_twoByTwoSym (rhoBBCG3_pos hg hsy)
    (by simpa [subspaceDelta_def] using subspaceDelta_pos hg hsy)

/-- Coefficients $(\bar\mu_k, \bar\nu_k)$ solving the unregularized quadratic subspace model. -/
noncomputable def quadSubspaceCoeffs (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ × ℝ :=
  let ρ := rhoBBCG3 gCurr sPrev yPrev; let Δ := subspaceDelta gCurr sPrev yPrev
  ((⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ - ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2) / Δ,
   (⟪gCurr, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 - ρ * ⟪gCurr, sPrev⟫_ℝ) / Δ)

lemma quadSubspaceCoeffs_def (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    quadSubspaceCoeffs gCurr sPrev yPrev =
      ((⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ - ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2) /
          subspaceDelta gCurr sPrev yPrev, (⟪gCurr, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 -
            rhoBBCG3 gCurr sPrev yPrev * ⟪gCurr, sPrev⟫_ℝ) / subspaceDelta gCurr sPrev yPrev) := rfl

/-- Unregularized quadratic subspace search direction $d_k = \bar\mu_k g_k + \bar\nu_k s_{k-1}$. -/
noncomputable def quadSubspaceDir (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let coeffs := quadSubspaceCoeffs gCurr sPrev yPrev; coeffs.1 • gCurr + coeffs.2 • sPrev

lemma quadSubspaceDir_def (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    quadSubspaceDir gCurr sPrev yPrev = (quadSubspaceCoeffs gCurr sPrev yPrev).1 • gCurr +
      (quadSubspaceCoeffs gCurr sPrev yPrev).2 • sPrev := rfl

@[simp]
lemma quadSubspaceDir_zero_grad (sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    quadSubspaceDir (0 : EuclideanSpace ℝ (Fin n)) sPrev yPrev = 0 := by
  simp [quadSubspaceDir_def, quadSubspaceCoeffs_def]

end SubspaceQuadratic

/-! ### Section 4: Self-Scaled Subspace Direction (`SMCG_PR1`) -/

section SelfScaledDirection

variable {n : ℕ}

/-- Interpolation-based regularization parameter $\sigma_k$ for `SMCG_PR1` ($A_k = H_k$). -/
noncomputable def sigmaOne (p fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  p * |fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ - (1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ| /
    ⟪sPrev, yPrev⟫_ℝ ^ (p / 2)

lemma sigmaOne_def (p fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    sigmaOne p fPrev fCurr gCurr sPrev yPrev =
      p * |fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ - (1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ| /
        ⟪sPrev, yPrev⟫_ℝ ^ (p / 2) := rfl

lemma sigmaOne_nonneg {p : ℝ} (hp : 0 ≤ p) (fPrev fCurr : ℝ)
    (gCurr : EuclideanSpace ℝ (Fin n)) {sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 ≤ ⟪sPrev, yPrev⟫_ℝ) : 0 ≤ sigmaOne p fPrev fCurr gCurr sPrev yPrev := by
  rw [sigmaOne_def]; exact div_nonneg (mul_nonneg hp (abs_nonneg _)) (Real.rpow_nonneg hsy _)

lemma sigmaOne_eq_yuanRatio_mul {p : ℝ} (fPrev fCurr : ℝ) (gCurr : EuclideanSpace ℝ (Fin n))
    {sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) :
    sigmaOne p fPrev fCurr gCurr sPrev yPrev =
      (p * ⟪sPrev, yPrev⟫_ℝ / (2 * ⟪sPrev, yPrev⟫_ℝ ^ (p / 2))) *
        yuanRatio fPrev fCurr gCurr sPrev yPrev := by
  have hyuan : yuanRatio fPrev fCurr gCurr sPrev yPrev =
      2 * |fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ - (1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ| /
        ⟪sPrev, yPrev⟫_ℝ := by
    have hrew : 2 * (fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ) / ⟪sPrev, yPrev⟫_ℝ - 1 =
        (2 * (fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ - (1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ)) /
          ⟪sPrev, yPrev⟫_ℝ := by field_simp [hsy.ne']
    rw [yuanRatio_def, hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hsy]
  rw [sigmaOne_def, hyuan]; field_simp [hsy.ne', (Real.rpow_pos_of_pos hsy (p / 2)).ne']

/-- When `¬ CondQuadClose` (with `0 < c₁`) and `0 < ⟪sPrev, yPrev⟫_ℝ`, `sigmaOne` is positive. -/
theorem sigmaOne_pos_of_not_condQuadClose {p fPrev fCurr tPrev c₁ c₂ : ℝ}
    (hp : 0 < p) (hc₁ : 0 < c₁) (gCurr : EuclideanSpace ℝ (Fin n))
    {sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ)
    (hnot : ¬ CondQuadClose (yuanRatio fPrev fCurr gCurr sPrev yPrev) tPrev c₁ c₂) :
    0 < sigmaOne p fPrev fCurr gCurr sPrev yPrev := by
  rw [condQuadClose_def, not_or] at hnot
  rw [sigmaOne_eq_yuanRatio_mul fPrev fCurr gCurr hsy]
  exact mul_pos (div_pos (mul_pos hp hsy) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hsy _)))
    (lt_trans hc₁ (lt_of_not_ge hnot.1))

/-- Projected dual norm $\tilde q = \sqrt{c_2^T B_k^{-1} c_2}$ in the self-scaled equation. -/
noncomputable def subproblemQBar (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let c₂ : Fin 2 → ℝ := ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ]
  Real.sqrt (dotProduct c₂ ((subspaceB gCurr sPrev yPrev)⁻¹.mulVec c₂))

lemma subproblemQBar_def (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    subproblemQBar gCurr sPrev yPrev = Real.sqrt (dotProduct ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ]
      ((subspaceB gCurr sPrev yPrev)⁻¹.mulVec ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ])) := rfl

lemma subproblemQBar_nonneg (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    0 ≤ subproblemQBar gCurr sPrev yPrev := Real.sqrt_nonneg _

lemma subproblemQBar_pos {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hg : gCurr ≠ 0) (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) : 0 < subproblemQBar gCurr sPrev yPrev := by
  have hc_ne : ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ] ≠ 0 := fun hc ↦ by
    simpa [sq_eq_zero_iff, norm_eq_zero, hg] using congrFun hc 0
  rw [subproblemQBar_def, Real.sqrt_pos]
  simpa using (subspaceB_posDef hg hsy).inv.dotProduct_mulVec_pos hc_ne

/-- Truncated regularization parameter $\min(\sigma_1 (z^*)^{p-2}, 1)$ for `SMCG_PR1`. -/
noncomputable def selfScaledTruncParam (p fPrev fCurr : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let σ₁ := sigmaOne p fPrev fCurr gCurr sPrev yPrev; let qBar := subproblemQBar gCurr sPrev yPrev
  min (σ₁ * radialRoot σ₁ p qBar ^ (p - 2)) 1

lemma selfScaledTruncParam_def (p fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    selfScaledTruncParam p fPrev fCurr gCurr sPrev yPrev = min (sigmaOne p fPrev fCurr gCurr sPrev
      yPrev * radialRoot (sigmaOne p fPrev fCurr gCurr sPrev yPrev) p
        (subproblemQBar gCurr sPrev yPrev) ^ (p - 2)) 1 := rfl

lemma selfScaledTruncParam_nonneg {p : ℝ} (hp : 2 < p) (fPrev fCurr : ℝ)
    (gCurr : EuclideanSpace ℝ (Fin n)) {sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 ≤ ⟪sPrev, yPrev⟫_ℝ) : 0 ≤ selfScaledTruncParam p fPrev fCurr gCurr sPrev yPrev := by
  have hσ₁ := sigmaOne_nonneg (p := p) (by linarith) fPrev fCurr gCurr hsy
  rw [selfScaledTruncParam_def]; exact le_min (mul_nonneg hσ₁
    (Real.rpow_nonneg (radialRoot_nonneg hσ₁ hp (subproblemQBar_nonneg gCurr sPrev yPrev)) _))
    zero_le_one

lemma selfScaledTruncParam_le_one (p fPrev fCurr : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    selfScaledTruncParam p fPrev fCurr gCurr sPrev yPrev ≤ 1 := min_le_right _ _

/-- Scale factor $T = (1 + \min(\sigma_1 (z^*)^{p-2}, 1))^{-1}$ satisfying
$\frac{1}{2} \le T \le 1$. -/
noncomputable def selfScaledScaleFactor (p fPrev fCurr : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / (1 + selfScaledTruncParam p fPrev fCurr gCurr sPrev yPrev)

lemma selfScaledScaleFactor_def (p fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    selfScaledScaleFactor p fPrev fCurr gCurr sPrev yPrev =
      1 / (1 + selfScaledTruncParam p fPrev fCurr gCurr sPrev yPrev) := rfl

theorem selfScaledScaleFactor_ge_half {p : ℝ} (hp : 2 < p) (fPrev fCurr : ℝ)
    (gCurr : EuclideanSpace ℝ (Fin n)) {sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 ≤ ⟪sPrev, yPrev⟫_ℝ) :
    (1 / 2 : ℝ) ≤ selfScaledScaleFactor p fPrev fCurr gCurr sPrev yPrev := by
  rw [selfScaledScaleFactor_def]
  exact one_div_le_one_div_of_le
    (by linarith [selfScaledTruncParam_nonneg hp fPrev fCurr gCurr hsy])
    (by linarith [selfScaledTruncParam_le_one p fPrev fCurr gCurr sPrev yPrev])

theorem selfScaledScaleFactor_le_one {p : ℝ} (hp : 2 < p) (fPrev fCurr : ℝ)
    (gCurr : EuclideanSpace ℝ (Fin n)) {sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 ≤ ⟪sPrev, yPrev⟫_ℝ) :
    selfScaledScaleFactor p fPrev fCurr gCurr sPrev yPrev ≤ 1 := by
  rw [selfScaledScaleFactor_def]
  exact div_le_one_of_le₀ (by linarith [selfScaledTruncParam_nonneg hp fPrev fCurr gCurr hsy])
    (by linarith [selfScaledTruncParam_nonneg hp fPrev fCurr gCurr hsy])

/-- Self-scaled $p$-regularized subspace direction (`SMCG_PR1`). -/
noncomputable def selfScaledDir (p fPrev fCurr : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  selfScaledScaleFactor p fPrev fCurr gCurr sPrev yPrev • quadSubspaceDir gCurr sPrev yPrev

lemma selfScaledDir_def (p fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    selfScaledDir p fPrev fCurr gCurr sPrev yPrev =
      selfScaledScaleFactor p fPrev fCurr gCurr sPrev yPrev •
        quadSubspaceDir gCurr sPrev yPrev := rfl

@[simp]
lemma selfScaledDir_zero_grad (p fPrev fCurr : ℝ) (sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    selfScaledDir p fPrev fCurr (0 : EuclideanSpace ℝ (Fin n)) sPrev yPrev = 0 := by
  simp [selfScaledDir_def]

/-- Exact cubic radial root bridge for `p = 3`. -/
theorem selfScaledRadialRoot_three_eq (fPrev fCurr : ℝ) (gCurr : EuclideanSpace ℝ (Fin n))
    {sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hsy : 0 ≤ ⟪sPrev, yPrev⟫_ℝ) :
    radialRoot (sigmaOne 3 fPrev fCurr gCurr sPrev yPrev) 3 (subproblemQBar gCurr sPrev yPrev) =
      radialRootP3 (sigmaOne 3 fPrev fCurr gCurr sPrev yPrev) (subproblemQBar gCurr sPrev yPrev) :=
  radialRoot_three_eq (sigmaOne_nonneg (by norm_num) fPrev fCurr gCurr hsy)
    (subproblemQBar_nonneg _ _ _)

/-- Exact Cardano quartic radial root bridge for `p = 4` when `0 < σ₁`. -/
theorem selfScaledRadialRoot_four_eq {fPrev fCurr : ℝ}
    {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hσ₁ : 0 < sigmaOne 4 fPrev fCurr gCurr sPrev yPrev) :
    radialRoot (sigmaOne 4 fPrev fCurr gCurr sPrev yPrev) 4 (subproblemQBar gCurr sPrev yPrev) =
      radialRootP4 (sigmaOne 4 fPrev fCurr gCurr sPrev yPrev) (subproblemQBar gCurr sPrev yPrev) :=
  radialRoot_four_eq hσ₁ (subproblemQBar_nonneg _ _ _)

/-- When untruncated, `selfScaledDir` recovers the unique global minimizer of the `2 × 2`
self-scaled $p$-regularized subproblem. -/
theorem selfScaledDir_isMinOn_subspaceB {p fPrev fCurr : ℝ}
    {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hp : 2 < p) (hg : gCurr ≠ 0)
    (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) (hσ₁ : 0 < sigmaOne p fPrev fCurr gCurr sPrev yPrev)
    (huntrunc : sigmaOne p fPrev fCurr gCurr sPrev yPrev *
      radialRoot (sigmaOne p fPrev fCurr gCurr sPrev yPrev) p
        (subproblemQBar gCurr sPrev yPrev) ^ (p - 2) ≤ 1) :
    let σ₁ := sigmaOne p fPrev fCurr gCurr sPrev yPrev
    let T := selfScaledScaleFactor p fPrev fCurr gCurr sPrev yPrev
    let coeffs := quadSubspaceCoeffs gCurr sPrev yPrev
    let u : Fin 2 → ℝ := T • ![coeffs.1, coeffs.2]
    selfScaledDir p fPrev fCurr gCurr sPrev yPrev =
        WithLp.toLp 2 (subspaceVec gCurr.ofLp sPrev.ofLp u) ∧
      IsMinOn (Optimization.scaledPRegObj (subspaceB gCurr sPrev yPrev)
        (subspaceB gCurr sPrev yPrev) ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ] σ₁ p) Set.univ u ∧
      ∀ v : Fin 2 → ℝ, IsMinOn (Optimization.scaledPRegObj (subspaceB gCurr sPrev yPrev)
        (subspaceB gCurr sPrev yPrev) ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ] σ₁ p) Set.univ v →
          v = u := by
  intro σ₁ T coeffs u
  set qBar := subproblemQBar gCurr sPrev yPrev; set z := radialRoot σ₁ p qBar
  have hz_nonneg : 0 ≤ z := radialRoot_nonneg hσ₁.le hp (subproblemQBar_nonneg _ _ _)
  have hT : T = 1 / (1 + σ₁ * z ^ (p - 2)) := by
    dsimp [T]; rw [selfScaledScaleFactor_def, selfScaledTruncParam_def, min_eq_left huntrunc]
  have hB := subspaceB_posDef hg hsy
  have hrad : Optimization.pRegRadialFun σ₁ p
      (Real.sqrt (dotProduct ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ]
        ((subspaceB gCurr sPrev yPrev)⁻¹.mulVec ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ]))) z = 0 := by
    rw [← subproblemQBar_def gCurr sPrev yPrev]
    exact radialRoot_spec hσ₁.le hp (subproblemQBar_nonneg _ _ _)
  have hu_eq : u = (1 / ((1 + σ₁ * z ^ (p - 2)) *
        (rhoBBCG3 gCurr sPrev yPrev * ⟪sPrev, yPrev⟫_ℝ - ⟪gCurr, yPrev⟫_ℝ ^ 2))) •
      ![⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ - ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2,
        ⟪gCurr, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 - rhoBBCG3 gCurr sPrev yPrev * ⟪gCurr, sPrev⟫_ℝ] := by
    dsimp [u, coeffs]; rw [hT, quadSubspaceCoeffs_def, subspaceDelta_def]
    ext i; fin_cases i <;> simp <;> ring
  rw [subspaceB_def] at hB hrad
  refine ⟨by rw [selfScaledDir_def, quadSubspaceDir_def, euclidean_toLp_subspaceVec]; dsimp [u, T,
    coeffs]; simp [smul_add, smul_smul], ?_, fun v hv ↦ ?_⟩
  · rw [subspaceB_def]; exact (subspace_self_minimizer_coords hB hσ₁ hp hz_nonneg hrad u).mpr hu_eq
  · rw [subspaceB_def] at hv
    exact ((subspace_self_minimizer_coords hB hσ₁ hp hz_nonneg hrad v).mp hv).trans hu_eq.symm

end SelfScaledDirection

/-! ### Section 5: Euclidean-Scaled Subspace Direction (`SMCG_PR2`) -/

section EuclideanScaledDirection

variable {n : ℕ}

/-- Interpolation-based regularization parameter $\sigma_k$ for `SMCG_PR2` ($A_k = I$). -/
noncomputable def sigmaTwo (p fPrev fCurr : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  p * |fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ - (1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ| / ‖sPrev‖ ^ (p / 2)

lemma sigmaTwo_def (p fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    sigmaTwo p fPrev fCurr gCurr sPrev yPrev =
      p * |fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ - (1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ| / ‖sPrev‖ ^ (p / 2) :=
  rfl

lemma sigmaTwo_nonneg {p : ℝ} (hp : 0 ≤ p) (fPrev fCurr : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sigmaTwo p fPrev fCurr gCurr sPrev yPrev := by
  rw [sigmaTwo_def]
  exact div_nonneg (mul_nonneg hp (abs_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _)

lemma sigmaTwo_pos_of_not_condQuadClose {p fPrev fCurr tPrev c₁ c₂ : ℝ}
    (hp : 0 < p) (hc₁ : 0 < c₁) (gCurr : EuclideanSpace ℝ (Fin n))
    {sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hs : sPrev ≠ 0) (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ)
    (hnot : ¬ CondQuadClose (yuanRatio fPrev fCurr gCurr sPrev yPrev) tPrev c₁ c₂) :
    0 < sigmaTwo p fPrev fCurr gCurr sPrev yPrev := by
  have hσ₁ := sigmaOne_pos_of_not_condQuadClose hp hc₁ gCurr hsy hnot
  have hnum : 0 < p * |fPrev - fCurr + ⟪gCurr, sPrev⟫_ℝ - (1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ| := by
    rw [sigmaOne_def] at hσ₁; exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hsy _)).mp hσ₁
  rw [sigmaTwo_def]; exact div_pos hnum (Real.rpow_pos_of_pos (norm_pos_iff.mpr hs) _)

/-- Positive definiteness of `subspaceGramMat` when `gCurr ≠ 0`, `sPrev ≠ 0`, and
`¬ CondCollinearGradStep gCurr sPrev`. -/
theorem subspaceGramMat_posDef_of_not_condCollinear
    {gCurr sPrev : EuclideanSpace ℝ (Fin n)} (hg : gCurr ≠ 0) (hs : sPrev ≠ 0)
    (hnot : ¬ CondCollinearGradStep gCurr sPrev) :
    (subspaceGramMat gCurr.ofLp sPrev.ofLp).PosDef := by
  rw [condCollinearGradStep_def, not_lt] at hnot
  have hs_pos : 0 < ‖sPrev‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hdet : 0 < ‖gCurr‖ ^ 2 * ‖sPrev‖ ^ 2 - ⟪gCurr, sPrev⟫_ℝ ^ 2 := by
    linarith [show (0 : ℝ) < (1e-5 : ℝ) * ‖gCurr‖ ^ 2 * ‖sPrev‖ ^ 2 by positivity]
  have hE : subspaceGramMat gCurr.ofLp sPrev.ofLp =
      twoByTwoSym (‖gCurr‖ ^ 2) ⟪gCurr, sPrev⟫_ℝ (‖sPrev‖ ^ 2) := by
    rw [subspaceGramMat_def, euclidean_norm_sq_eq_dotProduct, euclidean_norm_sq_eq_dotProduct,
      euclidean_inner_eq_dotProduct]
  rw [hE]; exact posDef_twoByTwoSym (sq_pos_of_pos (norm_pos_iff.mpr hg)) hdet

/-- Linear independence of `![gCurr.ofLp, sPrev.ofLp]` under `¬ CondCollinearGradStep`. -/
theorem linearIndependent_of_not_condCollinear
    {gCurr sPrev : EuclideanSpace ℝ (Fin n)} (hg : gCurr ≠ 0) (hs : sPrev ≠ 0)
    (hnot : ¬ CondCollinearGradStep gCurr sPrev) :
    LinearIndependent ℝ ![gCurr.ofLp, sPrev.ofLp] := by
  have hE := subspaceGramMat_posDef_of_not_condCollinear hg hs hnot
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro u v huv
  have hdiff : subspaceVec gCurr.ofLp sPrev.ofLp (u - v) = 0 := by
    rw [subspaceVec_def]; have hcomb := congrFun huv
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcomb
    ext i; have hi := hcomb i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]; linarith
  have hquad : dotProduct (u - v) ((subspaceGramMat gCurr.ofLp sPrev.ofLp).mulVec (u - v)) = 0 := by
    rw [← subspaceGramMat_eq_conj, ← mulVec_mulVec, subspaceSpanMat_mulVec,
      hdiff, dotProduct_mulVec, dotProduct_zero]
  by_contra huv0
  have hpos : 0 < dotProduct (u - v) ((subspaceGramMat gCurr.ofLp sPrev.ofLp).mulVec (u - v)) := by
    simpa using hE.dotProduct_mulVec_pos (sub_ne_zero.mpr huv0)
  linarith

/-- Canonical unique nonnegative root $z^*$ of the $2 \times 2$ spectral secular equation for
`subspaceB` and `subspaceGramMat`. -/
noncomputable def euclidScaledSecularRoot (p fPrev fCurr : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if h : (subspaceB gCurr sPrev yPrev).PosDef ∧
      (subspaceGramMat gCurr.ofLp sPrev.ofLp).PosDef ∧
      0 ≤ sigmaTwo p fPrev fCurr gCurr sPrev yPrev ∧ 2 < p then
    Classical.choose (existsUnique_nonneg_secular_root_of_posDef h.1 h.2.1
      ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ] h.2.2.1 h.2.2.2).exists else 0

lemma euclidScaledSecularRoot_nonneg (p fPrev fCurr : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    0 ≤ euclidScaledSecularRoot p fPrev fCurr gCurr sPrev yPrev := by
  classical
  unfold euclidScaledSecularRoot; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_nonneg_secular_root_of_posDef h.1 h.2.1
      ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ] h.2.2.1 h.2.2.2).exists).1
  · exact le_rfl

theorem euclidScaledSecularRoot_spec {p fPrev fCurr : ℝ}
    {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hB : (subspaceB gCurr sPrev yPrev).PosDef)
    (hE : (subspaceGramMat gCurr.ofLp sPrev.ofLp).PosDef)
    (hσ₂ : 0 ≤ sigmaTwo p fPrev fCurr gCurr sPrev yPrev) (hp : 2 < p)
    (hM : ((CFC.sqrt (subspaceGramMat gCurr.ofLp sPrev.ofLp))⁻¹ * subspaceB gCurr sPrev yPrev *
      (CFC.sqrt (subspaceGramMat gCurr.ofLp sPrev.ofLp))⁻¹).IsHermitian) :
    Optimization.pRegSecularFun hM.eigenvalues
      ((hM.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.mulVec
        ((CFC.sqrt (subspaceGramMat gCurr.ofLp sPrev.ofLp))⁻¹.mulVec
          ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ])) (sigmaTwo p fPrev fCurr gCurr sPrev yPrev) p
      (euclidScaledSecularRoot p fPrev fCurr gCurr sPrev yPrev) = 0 := by
  classical
  unfold euclidScaledSecularRoot; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_nonneg_secular_root_of_posDef h.1 h.2.1
      ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ] h.2.2.1 h.2.2.2).exists).2
  · exact absurd ⟨hB, hE, hσ₂, hp⟩ h

/-- Truncated shift parameter $\lambda$ for `SMCG_PR2`. -/
noncomputable def euclidScaledLambda (p fPrev fCurr : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if CondCollinearGradStep gCurr sPrev then 0
    else min (sigmaTwo p fPrev fCurr gCurr sPrev yPrev *
      euclidScaledSecularRoot p fPrev fCurr gCurr sPrev yPrev ^ (p - 2))
      (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ)

lemma euclidScaledLambda_eq_zero_of_collinear (p fPrev fCurr : ℝ)
    {gCurr sPrev : EuclideanSpace ℝ (Fin n)} (yPrev : EuclideanSpace ℝ (Fin n))
    (hcol : CondCollinearGradStep gCurr sPrev) :
    euclidScaledLambda p fPrev fCurr gCurr sPrev yPrev = 0 := by
  classical
  unfold euclidScaledLambda; split_ifs; rfl

lemma euclidScaledLambda_eq_of_not_collinear (p fPrev fCurr : ℝ)
    {gCurr sPrev : EuclideanSpace ℝ (Fin n)} (yPrev : EuclideanSpace ℝ (Fin n))
    (hnot : ¬ CondCollinearGradStep gCurr sPrev) :
    euclidScaledLambda p fPrev fCurr gCurr sPrev yPrev =
      min (sigmaTwo p fPrev fCurr gCurr sPrev yPrev * euclidScaledSecularRoot p fPrev fCurr gCurr
        sPrev yPrev ^ (p - 2)) (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) := by
  classical
  unfold euclidScaledLambda; split_ifs; rfl

lemma euclidScaledLambda_nonneg {p : ℝ} (hp : 0 ≤ p) (fPrev fCurr : ℝ)
    (gCurr : EuclideanSpace ℝ (Fin n)) {sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 ≤ ⟪sPrev, yPrev⟫_ℝ) : 0 ≤ euclidScaledLambda p fPrev fCurr gCurr sPrev yPrev := by
  by_cases hcol : CondCollinearGradStep gCurr sPrev
  · rw [euclidScaledLambda_eq_zero_of_collinear _ _ _ _ hcol]
  · rw [euclidScaledLambda_eq_of_not_collinear _ _ _ _ hcol]
    exact le_min (mul_nonneg (sigmaTwo_nonneg hp fPrev fCurr gCurr sPrev yPrev)
      (Real.rpow_nonneg (euclidScaledSecularRoot_nonneg _ _ _ _ _ _) _))
      (div_nonneg (sq_nonneg _) hsy)

lemma euclidScaledLambda_le (p fPrev fCurr : ℝ)
    (gCurr : EuclideanSpace ℝ (Fin n)) {sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 ≤ ⟪sPrev, yPrev⟫_ℝ) :
    euclidScaledLambda p fPrev fCurr gCurr sPrev yPrev ≤ ‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ := by
  by_cases hcol : CondCollinearGradStep gCurr sPrev
  · rw [euclidScaledLambda_eq_zero_of_collinear _ _ _ _ hcol]; exact div_nonneg (sq_nonneg _) hsy
  · rw [euclidScaledLambda_eq_of_not_collinear _ _ _ _ hcol]; exact min_le_right _ _

/-- Determinant $\bar\Delta_k(\lambda)$ of $B_k + \lambda E_k$. -/
noncomputable def euclidScaledDeltaWith (lam : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (rhoBBCG3 gCurr sPrev yPrev + lam * ‖gCurr‖ ^ 2) * (⟪sPrev, yPrev⟫_ℝ + lam * ‖sPrev‖ ^ 2) -
    (⟪gCurr, yPrev⟫_ℝ + lam * ⟪gCurr, sPrev⟫_ℝ) ^ 2

lemma euclidScaledDeltaWith_def (lam : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    euclidScaledDeltaWith lam gCurr sPrev yPrev = (rhoBBCG3 gCurr sPrev yPrev + lam * ‖gCurr‖ ^ 2) *
      (⟪sPrev, yPrev⟫_ℝ + lam * ‖sPrev‖ ^ 2) - (⟪gCurr, yPrev⟫_ℝ + lam * ⟪gCurr, sPrev⟫_ℝ) ^ 2 :=
  rfl

@[simp]
lemma euclidScaledDeltaWith_zero (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    euclidScaledDeltaWith 0 gCurr sPrev yPrev = subspaceDelta gCurr sPrev yPrev := by
  simp [euclidScaledDeltaWith_def, subspaceDelta_def]

private lemma rho_linear_term_ge {n : ℕ} (gCurr : EuclideanSpace ℝ (Fin n))
    {sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) :
    (1 / 2 : ℝ) * ‖sPrev‖ * ‖yPrev‖ * ‖gCurr‖ ^ 2 ≤
      rhoBBCG3 gCurr sPrev yPrev * ‖sPrev‖ ^ 2 + ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 -
        2 * ⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ := by
  have hprod : ⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ ≤ ‖sPrev‖ * ‖yPrev‖ * ‖gCurr‖ ^ 2 := by
    have h2 := mul_le_mul (abs_real_inner_le_norm gCurr yPrev)
      (abs_real_inner_le_norm gCurr sPrev) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h2; linarith [(abs_le.mp h2).2]
  have hcoeff : (1 / 2 : ℝ) * ‖sPrev‖ * ‖yPrev‖ ≤
      (3 / 2 : ℝ) * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖sPrev‖ ^ 2 + ⟪sPrev, yPrev⟫_ℝ -
        2 * ‖sPrev‖ * ‖yPrev‖ := by
    have hmul : ⟪sPrev, yPrev⟫_ℝ * ((3 / 2 : ℝ) * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖sPrev‖ ^ 2 +
        ⟪sPrev, yPrev⟫_ℝ - 2 * ‖sPrev‖ * ‖yPrev‖ - (1 / 2 : ℝ) * ‖sPrev‖ * ‖yPrev‖) =
        (3 / 2 : ℝ) * ‖yPrev‖ ^ 2 * ‖sPrev‖ ^ 2 + ⟪sPrev, yPrev⟫_ℝ ^ 2 -
          (5 / 2 : ℝ) * ‖sPrev‖ * ‖yPrev‖ * ⟪sPrev, yPrev⟫_ℝ := by field_simp [hsy.ne']; ring
    have hsq : 0 ≤ (‖sPrev‖ * ‖yPrev‖ - ⟪sPrev, yPrev⟫_ℝ) ^ 2 := sq_nonneg _
    have hcross := mul_nonneg (sub_nonneg.mpr (real_inner_le_norm sPrev yPrev))
      (mul_nonneg (norm_nonneg sPrev) (norm_nonneg yPrev))
    linarith [nonneg_of_mul_nonneg_right (hmul ▸ (by linarith :
      0 ≤ (3 / 2 : ℝ) * ‖yPrev‖ ^ 2 * ‖sPrev‖ ^ 2 + ⟪sPrev, yPrev⟫_ℝ ^ 2 -
        (5 / 2 : ℝ) * ‖sPrev‖ * ‖yPrev‖ * ⟪sPrev, yPrev⟫_ℝ)) hsy]
  have hscaled := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖gCurr‖)
  rw [rhoBBCG3_def]; linarith

/-- Uniform determinant lower bound $\Delta_k \le \bar\Delta_k(\lambda)$ for $\lambda \ge 0$. -/
theorem euclidScaledDeltaWith_ge {lam : ℝ} (hlam : 0 ≤ lam) (gCurr : EuclideanSpace ℝ (Fin n))
    {sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) :
    subspaceDelta gCurr sPrev yPrev ≤ euclidScaledDeltaWith lam gCurr sPrev yPrev := by
  have hcs : ⟪gCurr, sPrev⟫_ℝ ^ 2 ≤ ‖gCurr‖ ^ 2 * ‖sPrev‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm gCurr sPrev) 2
    rwa [sq_abs, mul_pow] at h1
  have hlin : 0 ≤ rhoBBCG3 gCurr sPrev yPrev * ‖sPrev‖ ^ 2 + ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 -
      2 * ⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ :=
    le_trans (by positivity) (rho_linear_term_ge gCurr hsy)
  have hexp : euclidScaledDeltaWith lam gCurr sPrev yPrev =
      lam ^ 2 * (‖gCurr‖ ^ 2 * ‖sPrev‖ ^ 2 - ⟪gCurr, sPrev⟫_ℝ ^ 2) +
        lam * (rhoBBCG3 gCurr sPrev yPrev * ‖sPrev‖ ^ 2 + ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 -
          2 * ⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ) + subspaceDelta gCurr sPrev yPrev := by
    rw [euclidScaledDeltaWith_def, subspaceDelta_def]; ring
  rw [hexp]; nlinarith [sq_nonneg lam, sub_nonneg.mpr hcs]

theorem euclidScaledDeltaWith_pos {lam : ℝ} (hlam : 0 ≤ lam)
    {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hg : gCurr ≠ 0) (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) :
    0 < euclidScaledDeltaWith lam gCurr sPrev yPrev :=
  lt_of_lt_of_le (subspaceDelta_pos hg hsy) (euclidScaledDeltaWith_ge hlam gCurr hsy)

theorem euclidScaledDeltaWith_ge_secant {lam : ℝ} (hlam : 0 ≤ lam)
    (gCurr : EuclideanSpace ℝ (Fin n)) {sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁) (hsec : CondSecantWellCond sPrev yPrev ξ₁ ξ₂) :
    (1 / 2 : ℝ) * ξ₁ * ‖sPrev‖ ^ 2 * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖gCurr‖ ^ 2 ≤
      euclidScaledDeltaWith lam gCurr sPrev yPrev := by
  have hsy := hsec.1
  have hsy_ge : ξ₁ * ‖sPrev‖ ^ 2 ≤ ⟪sPrev, yPrev⟫_ℝ :=
    (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (hsec.left_ne_zero hξ₁)))).mp hsec.2.1
  have h1 : (1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖gCurr‖ ^ 2 =
      (1 / 2 : ℝ) * ‖yPrev‖ ^ 2 * ‖gCurr‖ ^ 2 := by field_simp [hsy.ne']
  have hnn : 0 ≤ (1 / 2 : ℝ) * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖gCurr‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hsy.le)) (sq_nonneg _)
  have h2 : (1 / 2 : ℝ) * (ξ₁ * ‖sPrev‖ ^ 2) * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖gCurr‖ ^ 2 ≤
      (1 / 2 : ℝ) * ⟪sPrev, yPrev⟫_ℝ * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖gCurr‖ ^ 2 := by
    nlinarith
  linarith [le_trans (subspaceDelta_ge gCurr hsy) (euclidScaledDeltaWith_ge hlam gCurr hsy)]

/-- Parametrized Euclidean-scaled subspace direction `euclidScaledSubspaceDirWith lam`. -/
noncomputable def euclidScaledSubspaceDirWith (lam : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let ρ := rhoBBCG3 gCurr sPrev yPrev; let Δbar := euclidScaledDeltaWith lam gCurr sPrev yPrev
  let μ := (⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ - ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 +
    lam * ⟪gCurr, sPrev⟫_ℝ ^ 2 - lam * ‖sPrev‖ ^ 2 * ‖gCurr‖ ^ 2) / Δbar
  let ν := (⟪gCurr, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 - ρ * ⟪gCurr, sPrev⟫_ℝ) / Δbar
  μ • gCurr + ν • sPrev

lemma euclidScaledSubspaceDirWith_def (lam : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    euclidScaledSubspaceDirWith lam gCurr sPrev yPrev =
      ((⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ - ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 +
        lam * ⟪gCurr, sPrev⟫_ℝ ^ 2 - lam * ‖sPrev‖ ^ 2 * ‖gCurr‖ ^ 2) /
          euclidScaledDeltaWith lam gCurr sPrev yPrev) • gCurr +
      ((⟪gCurr, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 - rhoBBCG3 gCurr sPrev yPrev * ⟪gCurr, sPrev⟫_ℝ) /
          euclidScaledDeltaWith lam gCurr sPrev yPrev) • sPrev := rfl

@[simp]
lemma euclidScaledSubspaceDirWith_zero_grad (lam : ℝ) (sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    euclidScaledSubspaceDirWith lam (0 : EuclideanSpace ℝ (Fin n)) sPrev yPrev = 0 := by
  simp [euclidScaledSubspaceDirWith_def]

/-- At `lam = 0`, `euclidScaledSubspaceDirWith 0` agrees with `quadSubspaceDir`. -/
theorem euclidScaledSubspaceDirWith_zero (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    euclidScaledSubspaceDirWith 0 gCurr sPrev yPrev = quadSubspaceDir gCurr sPrev yPrev := by
  rw [euclidScaledSubspaceDirWith_def, quadSubspaceDir_def, quadSubspaceCoeffs_def]; simp

/-- Square-completion descent inequality for `euclidScaledSubspaceDirWith lam`. -/
theorem inner_euclidScaledSubspaceDirWith_le {lam : ℝ} (hlam : 0 ≤ lam)
    (gCurr : EuclideanSpace ℝ (Fin n)) {sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) :
    ⟪gCurr, euclidScaledSubspaceDirWith lam gCurr sPrev yPrev⟫_ℝ ≤
      -(‖gCurr‖ ^ 4 / (rhoBBCG3 gCurr sPrev yPrev + lam * ‖gCurr‖ ^ 2)) := by
  by_cases hg : gCurr = 0
  · subst hg; simp
  have hΔ := euclidScaledDeltaWith_pos hlam hg hsy; have hρ := rhoBBCG3_pos hg hsy
  have ha : 0 < rhoBBCG3 gCurr sPrev yPrev + lam * ‖gCurr‖ ^ 2 := by positivity
  set a := rhoBBCG3 gCurr sPrev yPrev + lam * ‖gCurr‖ ^ 2
  set b := ⟪gCurr, yPrev⟫_ℝ + lam * ⟪gCurr, sPrev⟫_ℝ
  set d := ⟪sPrev, yPrev⟫_ℝ + lam * ‖sPrev‖ ^ 2
  have hinner_num : ⟪gCurr, euclidScaledSubspaceDirWith lam gCurr sPrev yPrev⟫_ℝ =
      (-d * ‖gCurr‖ ^ 4 + 2 * b * ⟪gCurr, sPrev⟫_ℝ * ‖gCurr‖ ^ 2 - a * ⟪gCurr, sPrev⟫_ℝ ^ 2) /
        euclidScaledDeltaWith lam gCurr sPrev yPrev := by
    rw [euclidScaledSubspaceDirWith_def, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]; dsimp [a, b, d]; field_simp [hΔ.ne']; ring
  have hpoly : a * (-d * ‖gCurr‖ ^ 4 + 2 * b * ⟪gCurr, sPrev⟫_ℝ * ‖gCurr‖ ^ 2 -
      a * ⟪gCurr, sPrev⟫_ℝ ^ 2) =
      -(a * d - b ^ 2) * ‖gCurr‖ ^ 4 - (b * ‖gCurr‖ ^ 2 - a * ⟪gCurr, sPrev⟫_ℝ) ^ 2 := by ring
  have h1 : -d * ‖gCurr‖ ^ 4 + 2 * b * ⟪gCurr, sPrev⟫_ℝ * ‖gCurr‖ ^ 2 - a * ⟪gCurr, sPrev⟫_ℝ ^ 2 ≤
      -(‖gCurr‖ ^ 4 / a) * euclidScaledDeltaWith lam gCurr sPrev yPrev := by
    have hdiv : -(‖gCurr‖ ^ 4 / a) * euclidScaledDeltaWith lam gCurr sPrev yPrev =
        -(euclidScaledDeltaWith lam gCurr sPrev yPrev * ‖gCurr‖ ^ 4) / a := by field_simp [ha.ne']
    rw [hdiv, le_div_iff₀ ha, euclidScaledDeltaWith_def]
    nlinarith [hpoly, sq_nonneg (b * ‖gCurr‖ ^ 2 - a * ⟪gCurr, sPrev⟫_ℝ)]
  rw [hinner_num, div_le_iff₀ hΔ]; exact h1

/-- Direct Dai–Kou descent bound for `quadSubspaceDir`. -/
theorem inner_quadSubspaceDir_le (gCurr : EuclideanSpace ℝ (Fin n))
    {sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) :
    ⟪gCurr, quadSubspaceDir gCurr sPrev yPrev⟫_ℝ ≤
      -(‖gCurr‖ ^ 4 / rhoBBCG3 gCurr sPrev yPrev) := by
  rw [← euclidScaledSubspaceDirWith_zero]
  simpa using inner_euclidScaledSubspaceDirWith_le le_rfl gCurr hsy

theorem inner_euclidScaledSubspaceDirWith_le_of_secantWellCond {lam : ℝ} (hlam0 : 0 ≤ lam)
    {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)} {ξ₁ ξ₂ : ℝ} (hξ₂ : 0 < ξ₂)
    (hsec : CondSecantWellCond sPrev yPrev ξ₁ ξ₂) (hlam1 : lam ≤ ‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) :
    ⟪gCurr, euclidScaledSubspaceDirWith lam gCurr sPrev yPrev⟫_ℝ ≤
      -(2 / (5 * ξ₂)) * ‖gCurr‖ ^ 2 := by
  by_cases hg : gCurr = 0
  · subst hg; simp
  have hsy := hsec.1; have hρ_pos := rhoBBCG3_pos hg hsy
  have hden_pos : 0 < rhoBBCG3 gCurr sPrev yPrev + lam * ‖gCurr‖ ^ 2 := by positivity
  have hden_le : rhoBBCG3 gCurr sPrev yPrev + lam * ‖gCurr‖ ^ 2 ≤
      (5 / 2 : ℝ) * ξ₂ * ‖gCurr‖ ^ 2 := by
    rw [rhoBBCG3_def]; nlinarith [hlam1, hsec.2.2, sq_nonneg ‖gCurr‖]
  have hdiv_ge : (2 / (5 * ξ₂)) * ‖gCurr‖ ^ 2 ≤
      ‖gCurr‖ ^ 4 / (rhoBBCG3 gCurr sPrev yPrev + lam * ‖gCurr‖ ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    have hrhs : (2 / (5 * ξ₂)) * ‖gCurr‖ ^ 2 * ((5 / 2 : ℝ) * ξ₂ * ‖gCurr‖ ^ 2) = ‖gCurr‖ ^ 4 := by
      field_simp [hξ₂.ne']
    nlinarith [mul_le_mul_of_nonneg_left hden_le
      (by positivity : 0 ≤ (2 / (5 * ξ₂)) * ‖gCurr‖ ^ 2)]
  linarith [inner_euclidScaledSubspaceDirWith_le hlam0 gCurr hsy]

theorem inner_quadSubspaceDir_le_of_secantWellCond {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    {ξ₁ ξ₂ : ℝ} (hξ₂ : 0 < ξ₂) (hsec : CondSecantWellCond sPrev yPrev ξ₁ ξ₂) :
    ⟪gCurr, quadSubspaceDir gCurr sPrev yPrev⟫_ℝ ≤ -(2 / (3 * ξ₂)) * ‖gCurr‖ ^ 2 := by
  by_cases hg : gCurr = 0
  · subst hg; simp
  have hsy := hsec.1; have hρ_pos := rhoBBCG3_pos hg hsy
  have hρ_le : rhoBBCG3 gCurr sPrev yPrev ≤ (3 / 2 : ℝ) * ξ₂ * ‖gCurr‖ ^ 2 := by
    rw [rhoBBCG3_def]; nlinarith [hsec.2.2, sq_nonneg ‖gCurr‖]
  have hdiv_ge : (2 / (3 * ξ₂)) * ‖gCurr‖ ^ 2 ≤ ‖gCurr‖ ^ 4 / rhoBBCG3 gCurr sPrev yPrev := by
    rw [le_div_iff₀ hρ_pos]
    have hrhs : (2 / (3 * ξ₂)) * ‖gCurr‖ ^ 2 * ((3 / 2 : ℝ) * ξ₂ * ‖gCurr‖ ^ 2) = ‖gCurr‖ ^ 4 := by
      field_simp [hξ₂.ne']
    nlinarith [mul_le_mul_of_nonneg_left hρ_le (by positivity : 0 ≤ (2 / (3 * ξ₂)) * ‖gCurr‖ ^ 2)]
  linarith [inner_quadSubspaceDir_le gCurr hsy]

/-- Norm bound `‖euclidScaledSubspaceDirWith lam g s y‖ ≤ (13 / ξ₁) * ‖g‖`. -/
theorem norm_euclidScaledSubspaceDirWith_le {lam : ℝ} (hlam0 : 0 ≤ lam)
    (gCurr : EuclideanSpace ℝ (Fin n)) {sPrev yPrev : EuclideanSpace ℝ (Fin n)}
    {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁) (hsec : CondSecantWellCond sPrev yPrev ξ₁ ξ₂)
    (hlam1 : lam ≤ ‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) :
    ‖euclidScaledSubspaceDirWith lam gCurr sPrev yPrev‖ ≤ (13 / ξ₁) * ‖gCurr‖ := by
  by_cases hg : gCurr = 0
  · subst hg; simp
  have hsy := hsec.1; have hΔ_pos := euclidScaledDeltaWith_pos hlam0 hg hsy
  have hΔ_lb := euclidScaledDeltaWith_ge_secant hlam0 gCurr hξ₁ hsec
  have hr_nn : 0 ≤ ‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ := div_nonneg (sq_nonneg _) hsy.le
  have hcs_sy : ‖sPrev‖ * ‖yPrev‖ ≤ (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖sPrev‖ ^ 2 := by
    rw [← mul_div_right_comm, le_div_iff₀ hsy]; nlinarith [real_inner_le_norm sPrev yPrev]
  have hcs_gy := abs_real_inner_le_norm gCurr yPrev
  have hcs_gs := abs_real_inner_le_norm gCurr sPrev
  have hgs_sq : ⟪gCurr, sPrev⟫_ℝ ^ 2 ≤ ‖gCurr‖ ^ 2 * ‖sPrev‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hcs_gs 2; rwa [sq_abs, mul_pow] at h1
  set numμ := ⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ - ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 +
    lam * ⟪gCurr, sPrev⟫_ℝ ^ 2 - lam * ‖sPrev‖ ^ 2 * ‖gCurr‖ ^ 2
  set numν := ⟪gCurr, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 - rhoBBCG3 gCurr sPrev yPrev * ⟪gCurr, sPrev⟫_ℝ
  have hμ_abs : |numμ| ≤ (2 * (‖sPrev‖ * ‖yPrev‖) +
      2 * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖sPrev‖ ^ 2) * ‖gCurr‖ ^ 2 := by
    have ha : |⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ| ≤ ‖sPrev‖ * ‖yPrev‖ * ‖gCurr‖ ^ 2 := by
      rw [abs_mul]; nlinarith [mul_le_mul hcs_gy hcs_gs (abs_nonneg _) (by positivity)]
    have hb : |⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2| ≤ ‖sPrev‖ * ‖yPrev‖ * ‖gCurr‖ ^ 2 := by
      rw [abs_mul, abs_of_pos hsy, abs_of_nonneg (sq_nonneg _)]
      nlinarith [real_inner_le_norm sPrev yPrev, sq_nonneg ‖gCurr‖]
    have hc : |lam * ⟪gCurr, sPrev⟫_ℝ ^ 2| ≤
        (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖sPrev‖ ^ 2 * ‖gCurr‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hlam0, abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_le_mul hlam1 hgs_sq (sq_nonneg _) hr_nn]
    have hd : |lam * ‖sPrev‖ ^ 2 * ‖gCurr‖ ^ 2| ≤
        (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖sPrev‖ ^ 2 * ‖gCurr‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hlam0, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg ‖sPrev‖, sq_nonneg ‖gCurr‖]
    have htri : |numμ| ≤
        (|⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ| + |⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2|) +
          |lam * ⟪gCurr, sPrev⟫_ℝ ^ 2| + |lam * ‖sPrev‖ ^ 2 * ‖gCurr‖ ^ 2| :=
      (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add le_rfl le_rfl)) le_rfl)) le_rfl)
    linarith
  have hν_abs : |numν| ≤
      (‖yPrev‖ + (3 / 2 : ℝ) * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖sPrev‖) * ‖gCurr‖ ^ 3 := by
    have ha : |⟪gCurr, yPrev⟫_ℝ * ‖gCurr‖ ^ 2| ≤ ‖yPrev‖ * ‖gCurr‖ ^ 3 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖gCurr‖)]
      nlinarith [mul_le_mul_of_nonneg_right hcs_gy (sq_nonneg ‖gCurr‖)]
    have hb : |rhoBBCG3 gCurr sPrev yPrev * ⟪gCurr, sPrev⟫_ℝ| ≤
        (3 / 2 : ℝ) * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖sPrev‖ * ‖gCurr‖ ^ 3 := by
      rw [abs_mul, abs_of_nonneg (rhoBBCG3_nonneg gCurr sPrev hsy.le), rhoBBCG3_def]
      nlinarith [mul_le_mul_of_nonneg_right hcs_gs
        (by positivity : 0 ≤ (3 / 2 : ℝ) * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖gCurr‖ ^ 2)]
    have htri : |numν| ≤ |⟪gCurr, yPrev⟫_ℝ * ‖gCurr‖ ^ 2| +
        |rhoBBCG3 gCurr sPrev yPrev * ⟪gCurr, sPrev⟫_ℝ| := abs_sub _ _
    linarith
  have hμ_num := mul_le_mul_of_nonneg_right hμ_abs (norm_nonneg gCurr)
  have hν_num := mul_le_mul_of_nonneg_right hν_abs (norm_nonneg sPrev)
  set Δbar := euclidScaledDeltaWith lam gCurr sPrev yPrev
  have htri : ‖euclidScaledSubspaceDirWith lam gCurr sPrev yPrev‖ * Δbar ≤
      |numμ| * ‖gCurr‖ + |numν| * ‖sPrev‖ := by
    rw [euclidScaledSubspaceDirWith_def]
    have h1 := norm_add_le ((numμ / Δbar) • gCurr) ((numν / Δbar) • sPrev)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
      abs_of_pos hΔ_pos] at h1
    have h2 : (|numμ| / Δbar) * ‖gCurr‖ + (|numν| / Δbar) * ‖sPrev‖ =
        (|numμ| * ‖gCurr‖ + |numν| * ‖sPrev‖) / Δbar := by ring
    exact (le_div_iff₀ hΔ_pos).mp (h2 ▸ h1)
  have hnorm_sum : ‖euclidScaledSubspaceDirWith lam gCurr sPrev yPrev‖ * Δbar ≤
      (13 / 2 : ℝ) * ‖sPrev‖ ^ 2 * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖gCurr‖ ^ 3 := by
    have hg3_nn : 0 ≤ ‖gCurr‖ ^ 3 := pow_nonneg (norm_nonneg _) 3; nlinarith
  have hRHS_eq : (13 / ξ₁) * ‖gCurr‖ *
      ((1 / 2 : ℝ) * ξ₁ * ‖sPrev‖ ^ 2 * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖gCurr‖ ^ 2) =
      (13 / 2 : ℝ) * ‖sPrev‖ ^ 2 * (‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) * ‖gCurr‖ ^ 3 := by
    field_simp [hξ₁.ne']
  have hmul_le : ‖euclidScaledSubspaceDirWith lam gCurr sPrev yPrev‖ * Δbar ≤
      ((13 / ξ₁) * ‖gCurr‖) * Δbar := by
    nlinarith [mul_le_mul_of_nonneg_left hΔ_lb (by positivity : 0 ≤ (13 / ξ₁) * ‖gCurr‖)]
  exact le_of_mul_le_mul_right hmul_le hΔ_pos

theorem norm_quadSubspaceDir_le (gCurr : EuclideanSpace ℝ (Fin n))
    {sPrev yPrev : EuclideanSpace ℝ (Fin n)} {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁)
    (hsec : CondSecantWellCond sPrev yPrev ξ₁ ξ₂) :
    ‖quadSubspaceDir gCurr sPrev yPrev‖ ≤ (20 / ξ₁) * ‖gCurr‖ := by
  rw [← euclidScaledSubspaceDirWith_zero]
  exact le_trans (norm_euclidScaledSubspaceDirWith_le le_rfl gCurr hξ₁ hsec
    (div_nonneg (sq_nonneg _) hsec.1.le)) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) hξ₁.le) (norm_nonneg _))

/-- Euclidean-scaled $p$-regularized subspace direction (`SMCG_PR2`). -/
noncomputable def euclidScaledDir (p fPrev fCurr : ℝ)
    (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  euclidScaledSubspaceDirWith (euclidScaledLambda p fPrev fCurr gCurr sPrev yPrev) gCurr sPrev yPrev

lemma euclidScaledDir_def (p fPrev fCurr : ℝ) (gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    euclidScaledDir p fPrev fCurr gCurr sPrev yPrev = euclidScaledSubspaceDirWith
      (euclidScaledLambda p fPrev fCurr gCurr sPrev yPrev) gCurr sPrev yPrev := rfl

@[simp]
lemma euclidScaledDir_zero_grad (p fPrev fCurr : ℝ) (sPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    euclidScaledDir p fPrev fCurr (0 : EuclideanSpace ℝ (Fin n)) sPrev yPrev = 0 := by
  simp [euclidScaledDir_def]

lemma euclidScaledDir_eq_quadSubspaceDir_of_collinear (p fPrev fCurr : ℝ)
    {gCurr sPrev : EuclideanSpace ℝ (Fin n)} (yPrev : EuclideanSpace ℝ (Fin n))
    (hcol : CondCollinearGradStep gCurr sPrev) :
    euclidScaledDir p fPrev fCurr gCurr sPrev yPrev = quadSubspaceDir gCurr sPrev yPrev := by
  rw [euclidScaledDir_def, euclidScaledLambda_eq_zero_of_collinear p fPrev fCurr yPrev hcol,
    euclidScaledSubspaceDirWith_zero]

/-- When non-collinear and untruncated, `euclidScaledDir` matches the unique global minimizer of
the `2 × 2` Euclidean-scaled $p$-regularized subproblem. -/
theorem euclidScaledDir_isMinOn_subspaceB {p fPrev fCurr : ℝ}
    {gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n)} (hp : 2 < p) (hg : gCurr ≠ 0) (hs : sPrev ≠ 0)
    (hsy : 0 < ⟪sPrev, yPrev⟫_ℝ) (hnot : ¬ CondCollinearGradStep gCurr sPrev)
    (hσ₂ : 0 < sigmaTwo p fPrev fCurr gCurr sPrev yPrev)
    (huntrunc : sigmaTwo p fPrev fCurr gCurr sPrev yPrev *
      euclidScaledSecularRoot p fPrev fCurr gCurr sPrev yPrev ^ (p - 2) ≤
        ‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ) :
    let σ₂ := sigmaTwo p fPrev fCurr gCurr sPrev yPrev
    let lam := euclidScaledLambda p fPrev fCurr gCurr sPrev yPrev
    let Δbar := euclidScaledDeltaWith lam gCurr sPrev yPrev
    let μ := (⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ - ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 +
      lam * ⟪gCurr, sPrev⟫_ℝ ^ 2 - lam * ‖sPrev‖ ^ 2 * ‖gCurr‖ ^ 2) / Δbar
    let ν := (⟪gCurr, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 - rhoBBCG3 gCurr sPrev yPrev * ⟪gCurr, sPrev⟫_ℝ) / Δbar
    let u : Fin 2 → ℝ := ![μ, ν]
    euclidScaledDir p fPrev fCurr gCurr sPrev yPrev =
        WithLp.toLp 2 (subspaceVec gCurr.ofLp sPrev.ofLp u) ∧
      IsMinOn (Optimization.scaledPRegObj (subspaceB gCurr sPrev yPrev)
        (subspaceGramMat gCurr.ofLp sPrev.ofLp) ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ] σ₂ p)
        Set.univ u ∧
      ∀ v : Fin 2 → ℝ, IsMinOn (Optimization.scaledPRegObj (subspaceB gCurr sPrev yPrev)
        (subspaceGramMat gCurr.ofLp sPrev.ofLp) ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ] σ₂ p)
        Set.univ v → v = u := by
  intro σ₂ lam Δbar μ ν u
  set z := euclidScaledSecularRoot p fPrev fCurr gCurr sPrev yPrev
  have hz_nonneg : 0 ≤ z := euclidScaledSecularRoot_nonneg _ _ _ _ _ _
  have hB := subspaceB_posDef hg hsy
  have hE := subspaceGramMat_posDef_of_not_condCollinear hg hs hnot
  have hlam : lam = σ₂ * z ^ (p - 2) := by
    dsimp [lam]; rw [euclidScaledLambda_eq_of_not_collinear _ _ _ _ hnot]
    exact min_eq_left huntrunc
  have hB_eq := subspaceB_def gCurr sPrev yPrev
  have hE_eq : subspaceGramMat gCurr.ofLp sPrev.ofLp =
      twoByTwoSym (‖gCurr‖ ^ 2) ⟪gCurr, sPrev⟫_ℝ (‖sPrev‖ ^ 2) := by
    rw [subspaceGramMat_def, euclidean_norm_sq_eq_dotProduct, euclidean_norm_sq_eq_dotProduct,
      euclidean_inner_eq_dotProduct]
  have hB2 := hB_eq ▸ hB; have hE2 := hE_eq ▸ hE
  have hsec2 : ∀ hM : ((CFC.sqrt (twoByTwoSym (‖gCurr‖ ^ 2) ⟪gCurr, sPrev⟫_ℝ (‖sPrev‖ ^ 2)))⁻¹ *
      twoByTwoSym (rhoBBCG3 gCurr sPrev yPrev) ⟪gCurr, yPrev⟫_ℝ ⟪sPrev, yPrev⟫_ℝ *
      (CFC.sqrt (twoByTwoSym (‖gCurr‖ ^ 2) ⟪gCurr, sPrev⟫_ℝ
        (‖sPrev‖ ^ 2)))⁻¹).IsHermitian,
      Optimization.pRegSecularFun hM.eigenvalues
        ((hM.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ.mulVec
          ((CFC.sqrt (twoByTwoSym (‖gCurr‖ ^ 2) ⟪gCurr, sPrev⟫_ℝ (‖sPrev‖ ^ 2)))⁻¹.mulVec
            ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ])) σ₂ p z = 0 := fun hM ↦ by
    have hM' : ((CFC.sqrt (subspaceGramMat gCurr.ofLp sPrev.ofLp))⁻¹ * subspaceB gCurr sPrev yPrev *
        (CFC.sqrt (subspaceGramMat gCurr.ofLp sPrev.ofLp))⁻¹).IsHermitian := by
      rw [hE_eq, hB_eq]; exact hM
    have hspec := euclidScaledSecularRoot_spec hB hE hσ₂.le hp hM'
    generalize subspaceGramMat gCurr.ofLp sPrev.ofLp = E at hE_eq hM' hspec
    generalize subspaceB gCurr sPrev yPrev = B at hB_eq hM' hspec; subst hE_eq hB_eq; exact hspec
  have hu_eq : u = (1 / ((rhoBBCG3 gCurr sPrev yPrev + σ₂ * z ^ (p - 2) * ‖gCurr‖ ^ 2) *
      (⟪sPrev, yPrev⟫_ℝ + σ₂ * z ^ (p - 2) * ‖sPrev‖ ^ 2) -
      (⟪gCurr, yPrev⟫_ℝ + σ₂ * z ^ (p - 2) * ⟪gCurr, sPrev⟫_ℝ) ^ 2)) •
      ![⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ - ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 +
          σ₂ * z ^ (p - 2) * ⟪gCurr, sPrev⟫_ℝ ^ 2 - σ₂ * z ^ (p - 2) * ‖sPrev‖ ^ 2 * ‖gCurr‖ ^ 2,
        ⟪gCurr, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 - rhoBBCG3 gCurr sPrev yPrev * ⟪gCurr, sPrev⟫_ℝ] := by
    dsimp [u, μ, ν, Δbar]; rw [euclidScaledDeltaWith_def, hlam]
    ext i; fin_cases i <;> simp <;> ring
  refine ⟨by rw [euclidScaledDir_def, euclidScaledSubspaceDirWith_def,
      euclidean_toLp_subspaceVec]; rfl, ?_, fun v hv ↦ ?_⟩
  · rw [hB_eq, hE_eq]; exact (subspace_one_smcg_coords hB2 hE2 hσ₂ hp hz_nonneg hsec2 u).mpr hu_eq
  · rw [hB_eq, hE_eq] at hv
    exact ((subspace_one_smcg_coords hB2 hE2 hσ₂ hp hz_nonneg hsec2 v).mp hv).trans hu_eq.symm

end EuclideanScaledDirection

/-! ### Section 6: Hestenes–Stiefel Fallback, Counters, and Algorithm Dispatch -/

section Dispatch

variable {n : ℕ}

/-- Hestenes–Stiefel conjugate gradient parameter $\beta_k^{\mathrm{HS}}$. -/
noncomputable def hsBeta (gCurr dPrev yPrev : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gCurr, yPrev⟫_ℝ / ⟪dPrev, yPrev⟫_ℝ

lemma hsBeta_def (gCurr dPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    hsBeta gCurr dPrev yPrev = ⟪gCurr, yPrev⟫_ℝ / ⟪dPrev, yPrev⟫_ℝ := rfl

/-- Hestenes–Stiefel fallback search direction $d_k = -g_k + \beta_k^{\mathrm{HS}} d_{k-1}$. -/
noncomputable def hsDir (gCurr dPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := -gCurr + hsBeta gCurr dPrev yPrev • dPrev

lemma hsDir_def (gCurr dPrev yPrev : EuclideanSpace ℝ (Fin n)) :
    hsDir gCurr dPrev yPrev = -gCurr + hsBeta gCurr dPrev yPrev • dPrev := rfl

/-- Scale invariance of `hsDir` under replacing `dPrev` by `α • dPrev` with `α ≠ 0`. -/
theorem hsDir_eq_of_smul (gCurr dPrev yPrev : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ≠ 0) :
    hsDir gCurr dPrev yPrev = hsDir gCurr (α • dPrev) yPrev := by
  rw [hsDir_def, hsDir_def, hsBeta_def, hsBeta_def, inner_smul_left, starRingEnd_apply,
    star_trivial, smul_smul]
  by_cases hd : ⟪dPrev, yPrev⟫_ℝ = 0
  · simp [hd]
  · congr 2; field_simp [hα, hd]

theorem inner_hsDir_le {gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n)}
    {ξ₁ ξ₃ αPrev : ℝ} (hα : αPrev ≠ 0) (hs : sPrev = αPrev • dPrev)
    (hhs : CondHSCurv gCurr sPrev yPrev ξ₁ ξ₃) :
    ⟪gCurr, hsDir gCurr dPrev yPrev⟫_ℝ ≤ -(1 - ξ₃) * ‖gCurr‖ ^ 2 := by
  have hdir : hsDir gCurr dPrev yPrev = hsDir gCurr sPrev yPrev :=
    hs ▸ hsDir_eq_of_smul gCurr dPrev yPrev hα
  have hsy := hhs.1; have hg_pos : 0 < ‖gCurr‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhs.2.1)
  have hbound : ⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ ≤ ξ₃ * (⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2) :=
    le_trans (le_abs_self _) ((div_le_iff₀ (mul_pos hsy hg_pos)).mp hhs.2.2.1)
  have hdiv : ⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ / ⟪sPrev, yPrev⟫_ℝ ≤ ξ₃ * ‖gCurr‖ ^ 2 := by
    rw [div_le_iff₀ hsy]; linarith
  rw [hdir, hsDir_def, hsBeta_def, inner_add_right, inner_neg_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  linarith [show (⟪gCurr, yPrev⟫_ℝ / ⟪sPrev, yPrev⟫_ℝ) * ⟪gCurr, sPrev⟫_ℝ =
    ⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ / ⟪sPrev, yPrev⟫_ℝ by ring]

theorem norm_hsDir_le {gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n)}
    {ξ₁ ξ₃ L αPrev : ℝ} (hξ₁ : 0 < ξ₁) (hα : αPrev ≠ 0) (hs : sPrev = αPrev • dPrev)
    (hhs : CondHSCurv gCurr sPrev yPrev ξ₁ ξ₃) (hL : ‖yPrev‖ ≤ L * ‖sPrev‖) :
    ‖hsDir gCurr dPrev yPrev‖ ≤ (1 + L / ξ₁) * ‖gCurr‖ := by
  have hdir : hsDir gCurr dPrev yPrev = hsDir gCurr sPrev yPrev :=
    hs ▸ hsDir_eq_of_smul gCurr dPrev yPrev hα
  have hsy := hhs.1; have hs_ne := hhs.left_ne_zero hξ₁
  have hsy_ge : ξ₁ * ‖sPrev‖ ^ 2 ≤ ⟪sPrev, yPrev⟫_ℝ :=
    (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hs_ne))).mp hhs.2.2.2
  have htri : ‖hsDir gCurr sPrev yPrev‖ ≤
      ‖gCurr‖ + (|⟪gCurr, yPrev⟫_ℝ| / ⟪sPrev, yPrev⟫_ℝ) * ‖sPrev‖ := by
    rw [hsDir_def, hsBeta_def]
    have h1 := norm_add_le (-gCurr) ((⟪gCurr, yPrev⟫_ℝ / ⟪sPrev, yPrev⟫_ℝ) • sPrev)
    rwa [norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hsy] at h1
  have hnum : |⟪gCurr, yPrev⟫_ℝ| * ‖sPrev‖ ≤ L * ‖sPrev‖ ^ 2 * ‖gCurr‖ := by
    have h1 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm gCurr yPrev) (norm_nonneg sPrev)
    nlinarith [show 0 ≤ ‖gCurr‖ * ‖sPrev‖ by positivity]
  have hfrac : (|⟪gCurr, yPrev⟫_ℝ| / ⟪sPrev, yPrev⟫_ℝ) * ‖sPrev‖ ≤ (L / ξ₁) * ‖gCurr‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hsy]
    have hL0 : 0 ≤ L :=
      nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hL) (norm_pos_iff.mpr hs_ne)
    have hmul_ge := mul_le_mul_of_nonneg_left hsy_ge (by positivity : 0 ≤ (L / ξ₁) * ‖gCurr‖)
    linarith [show (L / ξ₁) * ‖gCurr‖ * (ξ₁ * ‖sPrev‖ ^ 2) = L * ‖sPrev‖ ^ 2 * ‖gCurr‖ by
      field_simp [hξ₁.ne']]
  rw [hdir]; linarith

/-- Step 2 counter update: increments `iterRestart` and updates `iterQuad`. -/
noncomputable def smcgStep2Counters (fPrev fCurr : ℝ)
    (gPrev gCurr sPrev : EuclideanSpace ℝ (Fin n))
    (cfg : SMCGDirParams) (c : SMCGAlgCounters) : SMCGAlgCounters :=
  let denom := fPrev + (1 / 2 : ℝ) * (⟪gPrev, sPrev⟫_ℝ + ⟪gCurr, sPrev⟫_ℝ)
  let quadCond := (denom ≠ 0 ∧ quadRelError fPrev fCurr gPrev gCurr sPrev ≤ cfg.ξ₄) ∨
    quadAbsError fPrev fCurr gPrev gCurr sPrev ≤ cfg.ξ₅
  { c with iterRestart := c.iterRestart + 1, iterQuad := if quadCond then c.iterQuad + 1 else 0 }

lemma smcgStep2Counters_def (fPrev fCurr : ℝ) (gPrev gCurr sPrev : EuclideanSpace ℝ (Fin n))
    (cfg : SMCGDirParams) (c : SMCGAlgCounters) :
    smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c = { c with
      iterRestart := c.iterRestart + 1
      iterQuad := if (fPrev + (1 / 2 : ℝ) * (⟪gPrev, sPrev⟫_ℝ + ⟪gCurr, sPrev⟫_ℝ) ≠ 0 ∧
          quadRelError fPrev fCurr gPrev gCurr sPrev ≤ cfg.ξ₄) ∨
        quadAbsError fPrev fCurr gPrev gCurr sPrev ≤ cfg.ξ₅ then c.iterQuad + 1 else 0 } := rfl

/-- Restart predicate checked on post-Step-2 counters `cNext`. -/
def smcgShouldRestart (cfg : SMCGDirParams) (cNext : SMCGAlgCounters) : Prop :=
  cNext.isnotgra = cfg.maxRestart ∨
    (cNext.iterQuad = cfg.minQuad ∧ cNext.iterRestart ≠ cNext.iterQuad)

lemma smcgShouldRestart_def (cfg : SMCGDirParams) (cNext : SMCGAlgCounters) :
    smcgShouldRestart cfg cNext ↔ cNext.isnotgra = cfg.maxRestart ∨
      (cNext.iterQuad = cfg.minQuad ∧ cNext.iterRestart ≠ cNext.iterQuad) := Iff.rfl

/-- Combined counter update computing `iterQuad'` then resetting on restart or Case 4
negative-gradient fallback and incrementing `isnotgra` otherwise. -/
noncomputable def smcgStepCounters (fPrev fCurr : ℝ)
    (gPrev gCurr sPrev yPrev : EuclideanSpace ℝ (Fin n))
    (cfg : SMCGDirParams) (c : SMCGAlgCounters) : SMCGAlgCounters := by
  classical
  exact let cMid := smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c
    if smcgShouldRestart cfg cMid ∨
        (¬ CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂ ∧
          ¬ CondHSCurv gCurr sPrev yPrev cfg.ξ₁ cfg.ξ₃) then
      { iterRestart := 0, numgrad := c.numgrad + 1, iterQuad := cMid.iterQuad, isnotgra := 0 }
    else { cMid with numgrad := c.numgrad, isnotgra := c.isnotgra + 1 }

/-- Search direction dispatch over restart, Case 1, Case 2, Case 3, and Case 4. -/
noncomputable def smcgDir (variant : SMCGVariant) (cfg : SMCGDirParams)
    (c : SMCGAlgCounters) (tCurr tPrev fPrev fCurr : ℝ)
    (gPrev gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if smcgShouldRestart cfg (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c) then -gCurr
    else if CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂ then
      if CondQuadClose tCurr tPrev cfg.quadC₁ cfg.quadC₂ ∨ CondQuadTheta fPrev fCurr gCurr sPrev
          yPrev cfg.γ ∨ CondIllCond fPrev fCurr gPrev gCurr sPrev yPrev then
        quadSubspaceDir gCurr sPrev yPrev
      else match variant with
        | .pr1 => selfScaledDir cfg.p fPrev fCurr gCurr sPrev yPrev
        | .pr2 => euclidScaledDir cfg.p fPrev fCurr gCurr sPrev yPrev
    else if CondHSCurv gCurr sPrev yPrev cfg.ξ₁ cfg.ξ₃ then hsDir gCurr dPrev yPrev else -gCurr

lemma smcgDir_of_restart (variant : SMCGVariant) (cfg : SMCGDirParams) (c : SMCGAlgCounters)
    (tCurr tPrev fPrev fCurr : ℝ) (gPrev gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n))
    (hrest : smcgShouldRestart cfg (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c)) :
    smcgDir variant cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev = -gCurr := by
  classical
  unfold smcgDir; split_ifs; rfl

lemma smcgDir_case1_pr1 (cfg : SMCGDirParams) (c : SMCGAlgCounters) (tCurr tPrev fPrev fCurr : ℝ)
    (gPrev gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n))
    (hnotRest : ¬ smcgShouldRestart cfg (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c))
    (hsec : CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂)
    (hnotQuad : ¬ (CondQuadClose tCurr tPrev cfg.quadC₁ cfg.quadC₂ ∨ CondQuadTheta fPrev fCurr
      gCurr sPrev yPrev cfg.γ ∨ CondIllCond fPrev fCurr gPrev gCurr sPrev yPrev)) :
    smcgDir .pr1 cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev =
      selfScaledDir cfg.p fPrev fCurr gCurr sPrev yPrev := by
  classical
  unfold smcgDir; split_ifs; rfl

lemma smcgDir_case1_pr2 (cfg : SMCGDirParams) (c : SMCGAlgCounters) (tCurr tPrev fPrev fCurr : ℝ)
    (gPrev gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n))
    (hnotRest : ¬ smcgShouldRestart cfg (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c))
    (hsec : CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂)
    (hnotQuad : ¬ (CondQuadClose tCurr tPrev cfg.quadC₁ cfg.quadC₂ ∨ CondQuadTheta fPrev fCurr
      gCurr sPrev yPrev cfg.γ ∨ CondIllCond fPrev fCurr gPrev gCurr sPrev yPrev)) :
    smcgDir .pr2 cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev =
      euclidScaledDir cfg.p fPrev fCurr gCurr sPrev yPrev := by
  classical
  unfold smcgDir; split_ifs; rfl

lemma smcgDir_case2 (variant : SMCGVariant) (cfg : SMCGDirParams) (c : SMCGAlgCounters)
    (tCurr tPrev fPrev fCurr : ℝ) (gPrev gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n))
    (hnotRest : ¬ smcgShouldRestart cfg (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c))
    (hsec : CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂)
    (hquad : CondQuadClose tCurr tPrev cfg.quadC₁ cfg.quadC₂ ∨ CondQuadTheta fPrev fCurr gCurr sPrev
      yPrev cfg.γ ∨ CondIllCond fPrev fCurr gPrev gCurr sPrev yPrev) :
    smcgDir variant cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev =
      quadSubspaceDir gCurr sPrev yPrev := by
  classical
  unfold smcgDir; split_ifs; rfl

lemma smcgDir_case3 (variant : SMCGVariant) (cfg : SMCGDirParams) (c : SMCGAlgCounters)
    (tCurr tPrev fPrev fCurr : ℝ) (gPrev gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n))
    (hnotRest : ¬ smcgShouldRestart cfg (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c))
    (hnotSec : ¬ CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂)
    (hhs : CondHSCurv gCurr sPrev yPrev cfg.ξ₁ cfg.ξ₃) :
    smcgDir variant cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev =
      hsDir gCurr dPrev yPrev := by
  classical
  unfold smcgDir; split_ifs; rfl

lemma smcgDir_case4 (variant : SMCGVariant) (cfg : SMCGDirParams) (c : SMCGAlgCounters)
    (tCurr tPrev fPrev fCurr : ℝ) (gPrev gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n))
    (hnotRest : ¬ smcgShouldRestart cfg (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c))
    (hnotSec : ¬ CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂)
    (hnotHS : ¬ CondHSCurv gCurr sPrev yPrev cfg.ξ₁ cfg.ξ₃) :
    smcgDir variant cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev = -gCurr := by
  classical
  unfold smcgDir; split_ifs; rfl

end Dispatch

/-! ### Section 7: Sufficient Descent, Norm Bounds, and Sharpness Witness -/

section DirectionTheorems

variable {n : ℕ}

/-- Explicit sufficient-descent constant $c_1(\xi_2, \xi_3)$. -/
noncomputable def smcgC₁ (ξ₂ ξ₃ : ℝ) : ℝ :=
  min (1 / 2) (min (1 - ξ₃) (min (2 / (3 * ξ₂)) (min (1 / (3 * ξ₂)) (2 / (5 * ξ₂)))))

lemma smcgC₁_def (ξ₂ ξ₃ : ℝ) : smcgC₁ ξ₂ ξ₃ =
    min (1 / 2) (min (1 - ξ₃) (min (2 / (3 * ξ₂)) (min (1 / (3 * ξ₂)) (2 / (5 * ξ₂))))) := rfl

theorem smcgC₁_pos {ξ₂ ξ₃ : ℝ} (hξ₂ : 0 < ξ₂) (hξ₃ : ξ₃ < 1) : 0 < smcgC₁ ξ₂ ξ₃ := by
  rw [smcgC₁_def]
  exact lt_min (by norm_num) (lt_min (sub_pos.mpr hξ₃) (lt_min (div_pos (by norm_num) (by linarith))
    (lt_min (div_pos (by norm_num) (by linarith)) (div_pos (by norm_num) (by linarith)))))

/-- Explicit direction-norm growth constant $c_2(\xi_1, L)$. -/
noncomputable def smcgC₂ (ξ₁ L : ℝ) : ℝ := max 1 (max (1 + L / ξ₁) (20 / ξ₁))

lemma smcgC₂_def (ξ₁ L : ℝ) : smcgC₂ ξ₁ L = max 1 (max (1 + L / ξ₁) (20 / ξ₁)) := rfl

theorem smcgC₂_pos (ξ₁ L : ℝ) : 0 < smcgC₂ ξ₁ L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Sufficient descent condition across both variants and all four cases plus restarts. -/
theorem lemma4_1 (variant : SMCGVariant) {cfg : SMCGDirParams} (hcfg : cfg.IsValidWeak)
    (c : SMCGAlgCounters) (tCurr tPrev fPrev fCurr : ℝ)
    (gPrev gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n))
    {αPrev : ℝ} (hα : αPrev ≠ 0) (hs : sPrev = αPrev • dPrev) :
    ⟪gCurr, smcgDir variant cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev⟫_ℝ ≤
      -(smcgC₁ cfg.ξ₂ cfg.ξ₃) * ‖gCurr‖ ^ 2 := by
  have hg2 : 0 ≤ ‖gCurr‖ ^ 2 := sq_nonneg _; have hξ₂ := hcfg.ξ₂_pos
  by_cases hrest : smcgShouldRestart cfg (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c)
  · rw [smcgDir_of_restart _ _ _ _ _ _ _ _ _ _ _ _ hrest, inner_neg_right,
      real_inner_self_eq_norm_sq]
    have hc1 : smcgC₁ cfg.ξ₂ cfg.ξ₃ ≤ 1 / 2 := min_le_left _ _; nlinarith
  · by_cases hsec : CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂
    · by_cases hquad : CondQuadClose tCurr tPrev cfg.quadC₁ cfg.quadC₂ ∨ CondQuadTheta fPrev fCurr
          gCurr sPrev yPrev cfg.γ ∨ CondIllCond fPrev fCurr gPrev gCurr sPrev yPrev
      · rw [smcgDir_case2 _ _ _ _ _ _ _ _ _ _ _ _ hrest hsec hquad]
        have hc1 : smcgC₁ cfg.ξ₂ cfg.ξ₃ ≤ 2 / (3 * cfg.ξ₂) :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        nlinarith [inner_quadSubspaceDir_le_of_secantWellCond hξ₂ hsec (gCurr := gCurr)]
      · cases variant
        · rw [smcgDir_case1_pr1 _ _ _ _ _ _ _ _ _ _ _ hrest hsec hquad, selfScaledDir_def,
            inner_smul_right]
          have hT := selfScaledScaleFactor_ge_half hcfg.p_gt_two fPrev fCurr gCurr hsec.1.le
          have hq := inner_quadSubspaceDir_le_of_secantWellCond hξ₂ hsec (gCurr := gCurr)
          have hq_np : ⟪gCurr, quadSubspaceDir gCurr sPrev yPrev⟫_ℝ ≤ 0 :=
            le_trans hq (by rw [neg_mul, neg_nonpos]; positivity)
          have hsc : selfScaledScaleFactor cfg.p fPrev fCurr gCurr sPrev yPrev *
              ⟪gCurr, quadSubspaceDir gCurr sPrev yPrev⟫_ℝ ≤ -(1 / (3 * cfg.ξ₂)) * ‖gCurr‖ ^ 2 := by
            nlinarith [show (1 / 2 : ℝ) * (-(2 / (3 * cfg.ξ₂)) * ‖gCurr‖ ^ 2) =
              -(1 / (3 * cfg.ξ₂)) * ‖gCurr‖ ^ 2 by ring]
          have hc1 : smcgC₁ cfg.ξ₂ cfg.ξ₃ ≤ 1 / (3 * cfg.ξ₂) := le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))); nlinarith
        · rw [smcgDir_case1_pr2 _ _ _ _ _ _ _ _ _ _ _ hrest hsec hquad, euclidScaledDir_def]
          have hlam0 := euclidScaledLambda_nonneg (p := cfg.p) (by linarith [hcfg.p_gt_two])
            fPrev fCurr gCurr hsec.1.le
          have hc1 : smcgC₁ cfg.ξ₂ cfg.ξ₃ ≤ 2 / (5 * cfg.ξ₂) := le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
          nlinarith [inner_euclidScaledSubspaceDirWith_le_of_secantWellCond hlam0 hξ₂ hsec
            (euclidScaledLambda_le cfg.p fPrev fCurr gCurr hsec.1.le) (gCurr := gCurr)]
    · by_cases hhs : CondHSCurv gCurr sPrev yPrev cfg.ξ₁ cfg.ξ₃
      · rw [smcgDir_case3 _ _ _ _ _ _ _ _ _ _ _ _ hrest hsec hhs]
        have hc1 : smcgC₁ cfg.ξ₂ cfg.ξ₃ ≤ 1 - cfg.ξ₃ :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        nlinarith [inner_hsDir_le hα hs hhs]
      · rw [smcgDir_case4 _ _ _ _ _ _ _ _ _ _ _ _ hrest hsec hhs, inner_neg_right,
          real_inner_self_eq_norm_sq]
        have hc1 : smcgC₁ cfg.ξ₂ cfg.ξ₃ ≤ 1 / 2 := min_le_left _ _; nlinarith

/-- Strict descent $\langle g_k, d_k \rangle < 0$ when `cfg.IsValid` ($\xi_3 < 1$) and
$g_k \ne 0$. -/
theorem lemma4_1_strict_descent (variant : SMCGVariant) {cfg : SMCGDirParams}
    (hcfg : cfg.IsValid) (c : SMCGAlgCounters) (tCurr tPrev fPrev fCurr : ℝ)
    (gPrev gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n))
    (hg : gCurr ≠ 0) {αPrev : ℝ} (hα : αPrev ≠ 0) (hs : sPrev = αPrev • dPrev) :
    ⟪gCurr, smcgDir variant cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev⟫_ℝ < 0 := by
  have hle := lemma4_1 variant hcfg.toIsValidWeak c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev
    dPrev hα hs
  have hc1 := smcgC₁_pos hcfg.toIsValidWeak.ξ₂_pos hcfg.ξ₃_lt_one
  exact lt_of_le_of_lt hle (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hg)])

/-- Gradient-norm comparability without Lipschitz constant $L$ for Cases 1, 2, 4, and
restarts: $\|d_k\| \le \max\{1, 20/\xi_1\} \|g_k\|$. -/
theorem lemma4_2_without_hs (variant : SMCGVariant) {cfg : SMCGDirParams} (hcfg : cfg.IsValidWeak)
    (c : SMCGAlgCounters) (tCurr tPrev fPrev fCurr : ℝ)
    (gPrev gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n))
    (hnoHS : smcgShouldRestart cfg (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c) ∨
      CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂ ∨ ¬ CondHSCurv gCurr sPrev yPrev cfg.ξ₁ cfg.ξ₃) :
    ‖smcgDir variant cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev‖ ≤
      max 1 (20 / cfg.ξ₁) * ‖gCurr‖ := by
  have hξ₁ := hcfg.ξ₁_pos; have hm : 20 / cfg.ξ₁ ≤ max 1 (20 / cfg.ξ₁) := le_max_right _ _
  by_cases hrest : smcgShouldRestart cfg (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c)
  · rw [smcgDir_of_restart _ _ _ _ _ _ _ _ _ _ _ _ hrest, norm_neg]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  · by_cases hsec : CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂
    · by_cases hquad : CondQuadClose tCurr tPrev cfg.quadC₁ cfg.quadC₂ ∨ CondQuadTheta fPrev fCurr
          gCurr sPrev yPrev cfg.γ ∨ CondIllCond fPrev fCurr gPrev gCurr sPrev yPrev
      · rw [smcgDir_case2 _ _ _ _ _ _ _ _ _ _ _ _ hrest hsec hquad]
        exact le_trans (norm_quadSubspaceDir_le gCurr hξ₁ hsec)
          (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
      · cases variant
        · rw [smcgDir_case1_pr1 _ _ _ _ _ _ _ _ _ _ _ hrest hsec hquad, selfScaledDir_def,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num)
              (selfScaledScaleFactor_ge_half hcfg.p_gt_two fPrev fCurr gCurr hsec.1.le))]
          have hT1 := selfScaledScaleFactor_le_one hcfg.p_gt_two fPrev fCurr gCurr hsec.1.le
          exact le_trans (le_trans (mul_le_mul_of_nonneg_right hT1 (norm_nonneg _))
            (by simpa using norm_quadSubspaceDir_le gCurr hξ₁ hsec))
            (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
        · rw [smcgDir_case1_pr2 _ _ _ _ _ _ _ _ _ _ _ hrest hsec hquad, euclidScaledDir_def]
          have hlam0 := euclidScaledLambda_nonneg (p := cfg.p) (by linarith [hcfg.p_gt_two])
            fPrev fCurr gCurr hsec.1.le
          have h13 := norm_euclidScaledSubspaceDirWith_le hlam0 gCurr hξ₁ hsec
            (euclidScaledLambda_le cfg.p fPrev fCurr gCurr hsec.1.le)
          exact le_trans (le_trans h13 (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) hξ₁.le) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    · have hnotHS : ¬ CondHSCurv gCurr sPrev yPrev cfg.ξ₁ cfg.ξ₃ := by tauto
      rw [smcgDir_case4 _ _ _ _ _ _ _ _ _ _ _ _ hrest hsec hnotHS, norm_neg]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)

/-- Gradient-norm comparability across all cases: $\|d_k\| \le c_2(\xi_1, L) \|g_k\|$. -/
theorem lemma4_2 (variant : SMCGVariant) {cfg : SMCGDirParams} (hcfg : cfg.IsValidWeak)
    (c : SMCGAlgCounters) (tCurr tPrev fPrev fCurr : ℝ)
    (gPrev gCurr sPrev yPrev dPrev : EuclideanSpace ℝ (Fin n))
    {L αPrev : ℝ} (hα : αPrev ≠ 0) (hs : sPrev = αPrev • dPrev) (hL : ‖yPrev‖ ≤ L * ‖sPrev‖) :
    ‖smcgDir variant cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev‖ ≤
      smcgC₂ cfg.ξ₁ L * ‖gCurr‖ := by
  by_cases hnoHS : smcgShouldRestart cfg (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c) ∨
      CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂ ∨ ¬ CondHSCurv gCurr sPrev yPrev cfg.ξ₁ cfg.ξ₃
  · exact le_trans (lemma4_2_without_hs variant hcfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev
      yPrev dPrev hnoHS) (mul_le_mul_of_nonneg_right (by
        rw [smcgC₂_def]
        exact max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (norm_nonneg _))
  · push Not at hnoHS; rcases hnoHS with ⟨hnotRest, hnotSec, hhs⟩
    rw [smcgDir_case3 variant cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev
      hnotRest hnotSec hhs]
    exact le_trans (norm_hsDir_le hcfg.ξ₁_pos hα hs hhs hL) (mul_le_mul_of_nonneg_right
      (by rw [smcgC₂_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)) (norm_nonneg _))

/-- Boundary witness showing the necessity of $\xi_3 < 1$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem case3_xi3_one_non_descent_witness :
    let g : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let s : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let cfg : SMCGDirParams :=
      { p := 3, ξ₁ := 1, ξ₂ := 3 / 2, ξ₃ := 1, ξ₄ := 1e-9, ξ₅ := 1e-11,
        quadC₁ := 1e-4, quadC₂ := 0.08, γ := 1e-5, maxRestart := 10, minQuad := 10 }
    let c : SMCGAlgCounters := { iterRestart := 0, numgrad := 0, iterQuad := 0, isnotgra := 0 }
    cfg.IsValidWeak ∧ ¬ CondSecantWellCond s y cfg.ξ₁ cfg.ξ₂ ∧
      CondHSCurv g s y cfg.ξ₁ cfg.ξ₃ ∧ g ≠ 0 ∧ hsDir g s y = !₂[1, -1] ∧
      hsDir g s y ≠ 0 ∧ smcgDir .pr1 cfg c 1 1 1 0 g g s y s = !₂[1, -1] ∧
      ⟪g, hsDir g s y⟫_ℝ = 0 ∧ smcgC₁ cfg.ξ₂ cfg.ξ₃ = 0 ∧
      ¬ ∃ c₁ : ℝ, 0 < c₁ ∧ ⟪g, hsDir g s y⟫_ℝ ≤ -c₁ * ‖g‖ ^ 2 := by
  intro g s y cfg c
  have hg_ne : g ≠ 0 := fun h ↦ by
    simpa [g] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hnorms : ‖g‖ ^ 2 = 2 ∧ ‖s‖ ^ 2 = 1 ∧ ‖y‖ ^ 2 = 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, g, s, y]; simp; norm_num
  have hinners : ⟪s, y⟫_ℝ = 1 ∧ ⟪g, y⟫_ℝ = 2 ∧ ⟪g, s⟫_ℝ = 1 := by
    simp only [euclidean_inner_eq_dotProduct, dotProduct, Fin.sum_univ_two, g, s, y]
    simp; norm_num
  have hnotSec : ¬ CondSecantWellCond s y cfg.ξ₁ cfg.ξ₂ := fun h ↦ by
    have hhi := h.2.2; rw [hnorms.2.2, hinners.1] at hhi; dsimp [cfg] at hhi; norm_num at hhi
  have hhs : CondHSCurv g s y cfg.ξ₁ cfg.ξ₃ := by
    rw [condHSCurv_def]; refine ⟨by linarith [hinners.1], hg_ne, ?_, ?_⟩
    · rw [hinners.2.1, hinners.2.2, hinners.1, hnorms.1]; dsimp [cfg]; norm_num
    · rw [hinners.1, hnorms.2.1]; dsimp [cfg]; norm_num
  have hdir_eq : hsDir g s y = !₂[1, -1] := by
    rw [hsDir_def, hsBeta_def, hinners.2.1, hinners.1]
    ext i; fin_cases i <;> simp [g, s]; norm_num
  have hdir_ne : hsDir g s y ≠ 0 := fun h ↦ by
    rw [hdir_eq] at h; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hnotRest : ¬ smcgShouldRestart cfg (smcgStep2Counters 1 0 g g s cfg c) := by
    rw [smcgShouldRestart_def, smcgStep2Counters_def]; dsimp [cfg, c]; push Not
    refine ⟨by norm_num, fun hquad ↦ ?_⟩; split_ifs at hquad; norm_num at hquad
  have hinner : ⟪g, hsDir g s y⟫_ℝ = 0 := by
    rw [hdir_eq, euclidean_inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]; simp [g]
  refine ⟨by rw [SMCGDirParams.isValidWeak_def]; dsimp [cfg]; norm_num, hnotSec, hhs, hg_ne,
    hdir_eq, hdir_ne, by rw [smcgDir_case3 .pr1 cfg c 1 1 1 0 g g s y s hnotRest hnotSec hhs,
      hdir_eq], hinner, by rw [smcgC₁_def]; dsimp [cfg]; norm_num, ?_⟩
  rintro ⟨c₁, hc₁_pos, hc₁_le⟩; rw [hinner, hnorms.1] at hc₁_le; linarith

end DirectionTheorems

end Papers.arxiv_2004_01455
