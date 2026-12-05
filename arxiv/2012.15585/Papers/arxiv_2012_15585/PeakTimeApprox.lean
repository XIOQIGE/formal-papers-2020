module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Abuin, Alejandro Anderson, Antonio
   Ferramosca, Esteban A. Hernandez-Vargas, Alejandro H. Gonzalez, "Dynamical Characterization
   of Antiviral Effects in COVID-19", arXiv:2012.15585 (v1), https://arxiv.org/abs/2012.15585.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2012_15585.AntiviralCombined

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Appendix 1 Explicit Peak-Time Approximations (`Lemma \ref{lem:Rt}`)

Formalizes the explicit rational/logarithmic approximation formulas of Appendix 1
(`\eqref{eq:lemm1N}`, `\eqref{eq:lemm4}`–`\eqref{eq:lemm13}`, `ms.tex` lines 916–1033) of
Abuin–Anderson–Ferramosca–Hernandez-Vargas–Gonzalez (`arXiv:2012.15585v1`) under standard Lean
axioms:

1. Explicit closed-form target-cell approximation `approxTargetCells`, auxiliary constants
   `approxK1`, `approxK2`, and explicit post-treatment viral peak-time approximation
   `approxPeakTime r t_tr v R = approxK2 r v R * Real.log (approxK1 r v R) + t_tr`.
2. Boundary evaluations at `t = t_tr`, `t = approxPeakTime`, `R = 1`, and `v = δ / β`, plus
   strict monotonicity/antitonicity in `v > 0`.
3. Exact `R`-derivatives (`hasDerivAt_approxK1`, `hasDerivAt_approxK2`,
   `hasDerivAt_approxPeakTime`) and exact equivalence characterizing the sign of
   `∂(approxPeakTime) / ∂R` via `approxBoundF R ((β / δ) * v)`.
4. Small-`v` negativity (`exists_deriv_approxPeakTime_neg_of_small_virusLoad`), exponential decay of
   `approxBoundF` (`tendsto_approxBoundF_atTop`), large-`v` sign reversal
   (`exists_deriv_approxPeakTime_pos_of_large_virusLoad`), and the counterexample
   `approxBoundFPaper_counterexample` to the printed coefficient-`2` expansion.

## Main declarations

* `Papers.arxiv_2012_15585.approxA`, `Papers.arxiv_2012_15585.approxTargetCells`,
  `Papers.arxiv_2012_15585.approxK1`, `Papers.arxiv_2012_15585.approxK2`,
  `Papers.arxiv_2012_15585.approxPeakTime`, `Papers.arxiv_2012_15585.approxBoundF`,
  `Papers.arxiv_2012_15585.approxBoundFPaper`: Appendix 1 approximation expressions.
* `Papers.arxiv_2012_15585.approxTargetCells_at_treatment`,
  `Papers.arxiv_2012_15585.approxTargetCells_at_approxPeakTime`,
  `Papers.arxiv_2012_15585.approxPeakTime_strictAntiOn_virusLoad`: evaluations and monotonicity.
* `Papers.arxiv_2012_15585.hasDerivAt_approxPeakTime`,
  `Papers.arxiv_2012_15585.deriv_approxPeakTime_lt_zero_iff`,
  `Papers.arxiv_2012_15585.deriv_approxPeakTime_pos_iff`,
  `Papers.arxiv_2012_15585.exists_deriv_approxPeakTime_neg_of_small_virusLoad`,
  `Papers.arxiv_2012_15585.exists_deriv_approxPeakTime_pos_of_large_virusLoad`,
  `Papers.arxiv_2012_15585.approxBoundFPaper_counterexample`: exact derivative threshold and
  sign-reversal counterexample.

## Source correspondence

* `ms.tex` (`arXiv:2012.15585v1`, Appendix 1,
  `Lemma \ref{lem:Rt}`, `\eqref{eq:lemm1N}`–`\eqref{eq:lemm13}`, `ms.tex` lines 916–1033).

## Formalization Notes

* `ms.tex` lines 1020 and 1026 (`\eqref{eq:lemm12}`–`\eqref{eq:lemm13}`) print
  `+ 2 * (β / δ) * V * (1 - R)` instead of `+ 3 * (β / δ) * V * (1 - R)` when expanding
  `-(1 - R - x)(2(R - 1) + x)`, and `Lemma \ref{lem:Rt}` omits the small-`V` hypothesis
  (`approxBoundFPaper_counterexample`, `exists_deriv_approxPeakTime_pos_of_large_virusLoad`).
-/

public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2012_15585

/-! ### Appendix 1 Explicit Approximation Formulas (`\eqref{eq:lemm1N}`–`\eqref{eq:lemm13}`) -/

/-- Auxiliary parameter `A = (1 - R) * (δ / β)` in the explicit target-cell approximation. -/
noncomputable def approxA (r : TargetCellRates) (R : ℝ) : ℝ :=
  (1 - R) * (r.delta / r.beta)

/-- Definitional unfolding of `approxA`. -/
theorem approxA_def (r : TargetCellRates) (R : ℝ) :
    approxA r R = (1 - R) * (r.delta / r.beta) := by rfl

/-- Explicit target-cell trajectory approximation after antiviral treatment at `t_tr`. -/
noncomputable def approxTargetCells (r : TargetCellRates) (u_tr v_tr R t_tr t : ℝ) : ℝ :=
  ((u_tr * v_tr - u_tr * approxA r R) *
    Real.exp (-r.beta * (v_tr - approxA r R) * (t - t_tr))) /
    (v_tr - approxA r R * Real.exp (-r.beta * (v_tr - approxA r R) * (t - t_tr)))

/-- Definitional unfolding of `approxTargetCells`. -/
theorem approxTargetCells_def (r : TargetCellRates) (u_tr v_tr R t_tr t : ℝ) :
    approxTargetCells r u_tr v_tr R t_tr t =
      ((u_tr * v_tr - u_tr * approxA r R) *
        Real.exp (-r.beta * (v_tr - approxA r R) * (t - t_tr))) /
        (v_tr - approxA r R * Real.exp (-r.beta * (v_tr - approxA r R) * (t - t_tr))) := by rfl

/-- Auxiliary ratio `k₁(R) = v / ((δ / β) * (1 - R)^2 + R * v)` in the explicit peak-time
approximation. -/
noncomputable def approxK1 (r : TargetCellRates) (v R : ℝ) : ℝ :=
  v / ((r.delta / r.beta) * (1 - R) ^ 2 + R * v)

/-- Definitional unfolding of `approxK1`. -/
theorem approxK1_def (r : TargetCellRates) (v R : ℝ) :
    approxK1 r v R = v / ((r.delta / r.beta) * (1 - R) ^ 2 + R * v) := by rfl

/-- Auxiliary prefactor `k₂(R) = 1 / (δ * (1 - R) - β * v)` in the explicit peak-time
approximation. -/
noncomputable def approxK2 (r : TargetCellRates) (v R : ℝ) : ℝ :=
  1 / (r.delta * (1 - R) - r.beta * v)

/-- Definitional unfolding of `approxK2`. -/
theorem approxK2_def (r : TargetCellRates) (v R : ℝ) :
    approxK2 r v R = 1 / (r.delta * (1 - R) - r.beta * v) := by rfl

/-- Explicit post-treatment viral peak-time approximation `k₂(R) * log (k₁(R)) + t_tr`. -/
noncomputable def approxPeakTime (r : TargetCellRates) (t_tr v R : ℝ) : ℝ :=
  approxK2 r v R * Real.log (approxK1 r v R) + t_tr

/-- Definitional unfolding of `approxPeakTime`. -/
theorem approxPeakTime_def (r : TargetCellRates) (t_tr v R : ℝ) :
    approxPeakTime r t_tr v R = approxK2 r v R * Real.log (approxK1 r v R) + t_tr := by rfl

/-- Exact dimensionless comparison function characterizing negativity of
`∂(approxPeakTime) / ∂R` via `(β / δ) * v < approxBoundF R ((β / δ) * v)`. -/
noncomputable def approxBoundF (R x : ℝ) : ℝ :=
  ((1 - R) ^ 2 + R * x) *
    Real.exp ((-2 * (1 - R) ^ 2 + 3 * x * (1 - R) - x ^ 2) / ((1 - R) ^ 2 + R * x))

/-- Definitional unfolding of `approxBoundF`. -/
theorem approxBoundF_def (R x : ℝ) :
    approxBoundF R x =
      ((1 - R) ^ 2 + R * x) *
        Real.exp ((-2 * (1 - R) ^ 2 + 3 * x * (1 - R) - x ^ 2) /
          ((1 - R) ^ 2 + R * x)) := by rfl

/-- Coefficient-`2` variant of `approxBoundF` defined to witness the algebraic discrepancy in
`approxBoundFPaper_counterexample`. -/
noncomputable def approxBoundFPaper (R x : ℝ) : ℝ :=
  ((1 - R) ^ 2 + R * x) *
    Real.exp ((-2 * (1 - R) ^ 2 + 2 * x * (1 - R) - x ^ 2) / ((1 - R) ^ 2 + R * x))

/-- Definitional unfolding of `approxBoundFPaper`. -/
theorem approxBoundFPaper_def (R x : ℝ) :
    approxBoundFPaper R x =
      ((1 - R) ^ 2 + R * x) *
        Real.exp ((-2 * (1 - R) ^ 2 + 2 * x * (1 - R) - x ^ 2) /
          ((1 - R) ^ 2 + R * x)) := by rfl

/-- Strict positivity `0 < approxK1 r v R` for `0 < v` and `1 ≤ R`. -/
theorem approxK1_pos (r : TargetCellRates) {v R : ℝ} (hv : 0 < v) (hR : 1 ≤ R) :
    0 < approxK1 r v R := by
  rw [approxK1_def]
  exact div_pos hv (add_pos_of_nonneg_of_pos
    (mul_nonneg (div_pos r.delta_pos r.beta_pos).le (sq_nonneg _))
    (mul_pos (zero_lt_one.trans_le hR) hv))

/-- Strict upper bound `approxK1 r v R < 1` for `0 < v` and `1 < R`. -/
theorem approxK1_lt_one (r : TargetCellRates) {v R : ℝ} (hv : 0 < v) (hR : 1 < R) :
    approxK1 r v R < 1 := by
  have hsq : 0 < (r.delta / r.beta) * (1 - R) ^ 2 :=
    mul_pos (div_pos r.delta_pos r.beta_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne))
  rw [approxK1_def, div_lt_one (add_pos hsq (mul_pos (zero_lt_one.trans hR) hv))]
  nlinarith

/-- Strict negativity `approxK2 r v R < 0` for `0 < v` and `1 ≤ R`. -/
theorem approxK2_neg (r : TargetCellRates) {v R : ℝ} (hv : 0 < v) (hR : 1 ≤ R) :
    approxK2 r v R < 0 := by
  rw [approxK2_def]
  exact div_neg_of_pos_of_neg zero_lt_one (by nlinarith [r.delta_pos, r.beta_pos])

/-- At `R = 1` and `0 < v`, `approxPeakTime r t_tr v 1 = t_tr`. -/
theorem approxPeakTime_one (r : TargetCellRates) (t_tr : ℝ) {v : ℝ} (hv : 0 < v) :
    approxPeakTime r t_tr v 1 = t_tr := by
  rw [approxPeakTime_def, approxK1_def]; simp [div_self hv.ne']

/-- For `0 < v` and `1 < R`, `t_tr < approxPeakTime r t_tr v R`. -/
theorem lt_approxPeakTime (r : TargetCellRates) (t_tr : ℝ) {v R : ℝ} (hv : 0 < v) (hR : 1 < R) :
    t_tr < approxPeakTime r t_tr v R := by
  rw [approxPeakTime_def]
  have hlog := Real.log_neg (approxK1_pos r hv hR.le) (approxK1_lt_one r hv hR)
  linarith [mul_pos_of_neg_of_neg (approxK2_neg r hv hR.le) hlog]

/-- At `t = t_tr`, `approxTargetCells r u_tr v_tr R t_tr t_tr = u_tr` whenever `0 < v_tr` and
`1 ≤ R`. -/
theorem approxTargetCells_at_treatment (r : TargetCellRates) (u_tr t_tr : ℝ) {v_tr R : ℝ}
    (hv : 0 < v_tr) (hR : 1 ≤ R) :
    approxTargetCells r u_tr v_tr R t_tr t_tr = u_tr := by
  rw [approxTargetCells_def, sub_self, mul_zero, Real.exp_zero, mul_one, mul_one]
  have hA : approxA r R ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_pos r.delta_pos r.beta_pos).le
  have hden : v_tr - approxA r R ≠ 0 := by linarith
  field_simp [hden]

/-- At `t = approxPeakTime r t_tr v_tr R`, `approxTargetCells` evaluates to `u_tr / R` (i.e., the
treated critical target-cell count when `R = reprodNumber r_tr u_tr`) for `0 < u_tr`, `0 < v_tr`,
and `1 < R`. -/
theorem approxTargetCells_at_approxPeakTime (r : TargetCellRates) {u_tr v_tr R : ℝ} (t_tr : ℝ)
    (hv : 0 < v_tr) (hR : 1 < R) :
    approxTargetCells r u_tr v_tr R t_tr (approxPeakTime r t_tr v_tr R) = u_tr / R := by
  rw [approxTargetCells_def, approxPeakTime_def]
  have hk1_pos : 0 < approxK1 r v_tr R := approxK1_pos r hv hR.le
  have hba : -r.beta * (v_tr - approxA r R) = r.delta * (1 - R) - r.beta * v_tr := by
    rw [approxA_def]; field_simp [r.beta_pos.ne']; ring
  have hden : r.delta * (1 - R) - r.beta * v_tr ≠ 0 :=
    (by nlinarith [r.delta_pos, r.beta_pos] : r.delta * (1 - R) - r.beta * v_tr < 0).ne
  have hexp_arg : -r.beta * (v_tr - approxA r R) *
      (approxK2 r v_tr R * Real.log (approxK1 r v_tr R) + t_tr - t_tr) =
      Real.log (approxK1 r v_tr R) := by
    rw [add_sub_cancel_right, hba, approxK2_def]; field_simp [hden]
  rw [hexp_arg, Real.exp_log hk1_pos]
  set A := approxA r R
  have hA_neg : A < 0 := by
    dsimp [A]; rw [approxA_def]
    exact mul_neg_of_neg_of_pos (by linarith) (div_pos r.delta_pos r.beta_pos)
  have hR_pos : 0 < R := zero_lt_one.trans hR
  set D := (1 - R) * A + R * v_tr
  have hden_k1 : 0 < D := add_pos (mul_pos_of_neg_of_neg (by linarith) hA_neg) (mul_pos hR_pos hv)
  rw [show approxK1 r v_tr R = v_tr / D by
    rw [approxK1_def]; congr 1; dsimp [D, A]; rw [approxA_def]; ring]
  have hden_outer : v_tr - A * (v_tr / D) ≠ 0 := by
    linarith [mul_neg_of_neg_of_pos hA_neg (div_pos hv hden_k1)]
  rw [div_eq_iff hden_outer, show (u_tr * v_tr - u_tr * A) * (v_tr / D) =
      u_tr / R * (v_tr - A * (v_tr / D)) ↔
      (u_tr * v_tr - u_tr * A) * v_tr * R = u_tr * (v_tr * D - A * v_tr) by
    field_simp [hden_k1.ne', hR_pos.ne']]
  dsimp [D]; ring

/-- Monotonicity of `v ↦ approxK1 r v R` on `(0, ∞)` for `1 ≤ R`, and strict monotonicity for
`1 < R`. -/
theorem approxK1_monoOn_virusLoad (r : TargetCellRates) {R : ℝ} (hR : 1 ≤ R) :
    MonotoneOn (fun v ↦ approxK1 r v R) (Ioi 0) := by
  intro v₁ hv₁ v₂ hv₂ hle; dsimp only; rw [approxK1_def, approxK1_def]
  have hC : 0 ≤ (r.delta / r.beta) * (1 - R) ^ 2 :=
    mul_nonneg (div_pos r.delta_pos r.beta_pos).le (sq_nonneg _)
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hC (mul_pos (zero_lt_one.trans_le hR) hv₁))
    (add_pos_of_nonneg_of_pos hC (mul_pos (zero_lt_one.trans_le hR) hv₂))]
  nlinarith

/-- Strict monotonicity of `v ↦ approxK1 r v R` on `(0, ∞)` for `1 < R`. -/
theorem approxK1_strictMonoOn_virusLoad (r : TargetCellRates) {R : ℝ} (hR : 1 < R) :
    StrictMonoOn (fun v ↦ approxK1 r v R) (Ioi 0) := by
  intro v₁ hv₁ v₂ hv₂ hlt; dsimp only; rw [approxK1_def, approxK1_def]
  have hC : 0 < (r.delta / r.beta) * (1 - R) ^ 2 :=
    mul_pos (div_pos r.delta_pos r.beta_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne))
  rw [div_lt_div_iff₀ (add_pos hC (mul_pos (zero_lt_one.trans hR) hv₁))
    (add_pos hC (mul_pos (zero_lt_one.trans hR) hv₂))]
  nlinarith

/-- Strict monotonicity of `v ↦ approxK2 r v R` on `(0, ∞)` for `1 ≤ R`. -/
theorem approxK2_strictMonoOn_virusLoad (r : TargetCellRates) {R : ℝ} (hR : 1 ≤ R) :
    StrictMonoOn (fun v ↦ approxK2 r v R) (Ioi 0) := by
  intro v₁ hv₁ v₂ hv₂ hlt; dsimp only; rw [approxK2_def, approxK2_def]
  have hd₁ : 0 < r.delta * (R - 1) + r.beta * v₁ :=
    add_pos_of_nonneg_of_pos (mul_nonneg r.delta_pos.le (by linarith)) (mul_pos r.beta_pos hv₁)
  have hlt_pos := one_div_lt_one_div_of_lt hd₁
    (by nlinarith [r.beta_pos] : r.delta * (R - 1) + r.beta * v₁ < r.delta * (R - 1) + r.beta * v₂)
  have hneg₁ : 1 / (r.delta * (1 - R) - r.beta * v₁) = -(1 / (r.delta * (R - 1) + r.beta * v₁)) :=
    by rw [← div_neg]; congr 1; ring
  have hneg₂ : 1 / (r.delta * (1 - R) - r.beta * v₂) = -(1 / (r.delta * (R - 1) + r.beta * v₂)) :=
    by rw [← div_neg]; congr 1; ring
  linarith

/-- Strict antitonicity of `v ↦ approxPeakTime r t_tr v R` on `(0, ∞)` for `1 < R`. -/
theorem approxPeakTime_strictAntiOn_virusLoad (r : TargetCellRates) (t_tr : ℝ) {R : ℝ}
    (hR : 1 < R) :
    StrictAntiOn (fun v ↦ approxPeakTime r t_tr v R) (Ioi 0) := by
  intro v₁ hv₁ v₂ hv₂ hlt; dsimp only; rw [approxPeakTime_def, approxPeakTime_def]
  have hk1_lt := approxK1_strictMonoOn_virusLoad r hR hv₁ hv₂ hlt
  have hk2_lt := approxK2_strictMonoOn_virusLoad r hR.le hv₁ hv₂ hlt
  have hlog_lt := Real.log_lt_log (approxK1_pos r hv₁ hR.le) hk1_lt
  have hlog₂_neg := Real.log_neg (approxK1_pos r hv₂ hR.le) (approxK1_lt_one r hv₂ hR)
  have hk2_₂_neg := approxK2_neg r hv₂ hR.le
  have hmul : (-approxK2 r v₂ R) * (-Real.log (approxK1 r v₂ R)) <
      (-approxK2 r v₁ R) * (-Real.log (approxK1 r v₁ R)) :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

/-- Exact values of `approxK1` and `approxK2` at `v = δ / β`. -/
theorem approxK1_and_approxK2_at_delta_div_beta (r : TargetCellRates) {R : ℝ} (hR : 0 < R) :
    approxK1 r (r.delta / r.beta) R = 1 / ((1 - R) ^ 2 + R) ∧
      approxK2 r (r.delta / r.beta) R = -1 / (r.delta * R) := by
  refine ⟨?_, by rw [approxK2_def]; field_simp [r.delta_pos.ne', r.beta_pos.ne', hR.ne']; ring⟩
  rw [approxK1_def]
  have hsum : (1 - R) ^ 2 + R ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) hR).ne'
  field_simp [r.delta_pos.ne', r.beta_pos.ne', hsum]

/-- Exact derivative of `R ↦ approxK1 r v R` for `0 < v` and `1 < R`. -/
theorem hasDerivAt_approxK1 (r : TargetCellRates) {v R : ℝ} (hv : 0 < v) (hR : 1 < R) :
    HasDerivAt (approxK1 r v)
      (-(v * (2 * (r.delta / r.beta) * (R - 1) + v)) /
        ((r.delta / r.beta) * (1 - R) ^ 2 + R * v) ^ 2) R := by
  rw [funext (approxK1_def r v)]
  have hden_pos : 0 < (r.delta / r.beta) * (1 - R) ^ 2 + R * v :=
    add_pos (mul_pos (div_pos r.delta_pos r.beta_pos)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne))) (mul_pos (zero_lt_one.trans hR) hv)
  have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) R := by
    convert (hasDerivAt_const R (1 : ℝ)).fun_sub (hasDerivAt_id' R) using 1; norm_num
  have hd_den : HasDerivAt (fun s : ℝ ↦ (r.delta / r.beta) * (1 - s) ^ 2 + s * v)
      (2 * (r.delta / r.beta) * (R - 1) + v) R := by
    convert (((hd_sub.fun_pow 2).const_mul (r.delta / r.beta)).fun_add
      ((hasDerivAt_id' R).mul_const v)) using 1
    push_cast; ring
  exact ((hasDerivAt_const R v).fun_div hd_den hden_pos.ne').congr_deriv (by ring)

/-- Exact derivative of `R ↦ approxK2 r v R` for `0 < v` and `1 ≤ R`. -/
theorem hasDerivAt_approxK2 (r : TargetCellRates) {v R : ℝ} (hv : 0 < v) (hR : 1 ≤ R) :
    HasDerivAt (approxK2 r v) (r.delta / (r.delta * (1 - R) - r.beta * v) ^ 2) R := by
  rw [funext (approxK2_def r v)]
  have hden_neg : r.delta * (1 - R) - r.beta * v < 0 := by nlinarith [r.delta_pos, r.beta_pos]
  have hd_den : HasDerivAt (fun s : ℝ ↦ r.delta * (1 - s) - r.beta * v) (-r.delta) R := by
    convert ((((hasDerivAt_const R (1 : ℝ)).fun_sub (hasDerivAt_id' R)).const_mul
      r.delta).sub_const (r.beta * v)) using 1; ring
  exact ((hasDerivAt_const R (1 : ℝ)).fun_div hd_den hden_neg.ne).congr_deriv (by ring)

/-- Exact derivative of `R ↦ approxPeakTime r t_tr v R` for `0 < v` and `1 < R`. -/
theorem hasDerivAt_approxPeakTime (r : TargetCellRates) (t_tr : ℝ) {v R : ℝ}
    (hv : 0 < v) (hR : 1 < R) :
    HasDerivAt (approxPeakTime r t_tr v)
      ((r.delta / (r.delta * (1 - R) - r.beta * v) ^ 2) * Real.log (approxK1 r v R) +
        approxK2 r v R *
          ((-(v * (2 * (r.delta / r.beta) * (R - 1) + v)) /
            ((r.delta / r.beta) * (1 - R) ^ 2 + R * v) ^ 2) / approxK1 r v R)) R := by
  rw [funext (approxPeakTime_def r t_tr v)]
  exact ((hasDerivAt_approxK2 r hv hR.le).fun_mul
    ((hasDerivAt_approxK1 r hv hR).log (approxK1_pos r hv hR.le).ne')).add_const t_tr

private theorem deriv_approxPeakTime_scaled_eq (r : TargetCellRates) (t_tr : ℝ) {v R : ℝ}
    (hv : 0 < v) (hR : 1 < R) :
    let x := (r.beta / r.delta) * v
    deriv (approxPeakTime r t_tr v) R =
      (r.delta / (r.delta * (1 - R) - r.beta * v) ^ 2) *
        (Real.log (x / ((1 - R) ^ 2 + R * x)) -
          ((-2 * (1 - R) ^ 2 + 3 * x * (1 - R) - x ^ 2) / ((1 - R) ^ 2 + R * x))) := by
  intro x; rw [(hasDerivAt_approxPeakTime r t_tr hv hR).deriv]
  have hx_pos : 0 < x := mul_pos (div_pos r.beta_pos r.delta_pos) hv
  have hden_x : 0 < (1 - R) ^ 2 + R * x :=
    add_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne)) (mul_pos (zero_lt_one.trans hR) hx_pos)
  have hk1_eq : approxK1 r v R = x / ((1 - R) ^ 2 + R * x) := by
    rw [approxK1_def]; dsimp [x]; field_simp [r.delta_pos.ne', r.beta_pos.ne', hden_x.ne']
  rw [hk1_eq, approxK2_def]
  have hE_neg : r.delta * (1 - R) - r.beta * v < 0 := by nlinarith [r.delta_pos, r.beta_pos]
  have hD_pos : 0 < (r.delta / r.beta) * (1 - R) ^ 2 + R * v :=
    add_pos (mul_pos (div_pos r.delta_pos r.beta_pos)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne))) (mul_pos (zero_lt_one.trans hR) hv)
  dsimp [x]
  field_simp [r.delta_pos.ne', r.beta_pos.ne', hv.ne', hE_neg.ne, hD_pos.ne', hden_x.ne']; ring

/-- Exact equivalence characterizing `deriv (approxPeakTime r t_tr v) R < 0` via `approxBoundF`
for `0 < v` and `1 < R`. -/
theorem deriv_approxPeakTime_lt_zero_iff (r : TargetCellRates) (t_tr : ℝ) {v R : ℝ}
    (hv : 0 < v) (hR : 1 < R) :
    deriv (approxPeakTime r t_tr v) R < 0 ↔
      (r.beta / r.delta) * v < approxBoundF R ((r.beta / r.delta) * v) := by
  rw [deriv_approxPeakTime_scaled_eq r t_tr hv hR, approxBoundF_def]
  set x := (r.beta / r.delta) * v
  have hx_pos : 0 < x := mul_pos (div_pos r.beta_pos r.delta_pos) hv
  have hden_x : 0 < (1 - R) ^ 2 + R * x :=
    add_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne)) (mul_pos (zero_lt_one.trans hR) hx_pos)
  have hE_neg : r.delta * (1 - R) - r.beta * v < 0 := by nlinarith [r.delta_pos, r.beta_pos]
  have hk2_pos := div_pos r.delta_pos (sq_pos_of_ne_zero hE_neg.ne)
  rw [mul_neg_iff, or_iff_left (fun h ↦ absurd h.1 (not_lt_of_gt hk2_pos)), and_iff_right hk2_pos,
    sub_neg, Real.log_lt_iff_lt_exp (div_pos hx_pos hden_x), div_lt_iff₀' hden_x]

/-- Exact equivalence characterizing `0 < deriv (approxPeakTime r t_tr v) R` via `approxBoundF`
for `0 < v` and `1 < R`. -/
theorem deriv_approxPeakTime_pos_iff (r : TargetCellRates) (t_tr : ℝ) {v R : ℝ}
    (hv : 0 < v) (hR : 1 < R) :
    0 < deriv (approxPeakTime r t_tr v) R ↔
      approxBoundF R ((r.beta / r.delta) * v) < (r.beta / r.delta) * v := by
  rw [deriv_approxPeakTime_scaled_eq r t_tr hv hR, approxBoundF_def]
  set x := (r.beta / r.delta) * v
  have hx_pos : 0 < x := mul_pos (div_pos r.beta_pos r.delta_pos) hv
  have hden_x : 0 < (1 - R) ^ 2 + R * x :=
    add_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne)) (mul_pos (zero_lt_one.trans hR) hx_pos)
  have hE_neg : r.delta * (1 - R) - r.beta * v < 0 := by nlinarith [r.delta_pos, r.beta_pos]
  have hk2_pos := div_pos r.delta_pos (sq_pos_of_ne_zero hE_neg.ne)
  rw [mul_pos_iff, or_iff_left (fun h ↦ absurd h.1 (not_lt_of_gt hk2_pos)), and_iff_right hk2_pos,
    sub_pos, Real.lt_log_iff_exp_lt (div_pos hx_pos hden_x), lt_div_iff₀' hden_x]

/-- At `x = 0` and `1 < R`, `approxBoundF R 0 = (1 - R) ^ 2 * exp (-2) > 0`. -/
theorem approxBoundF_zero_pos {R : ℝ} (hR : 1 < R) :
    approxBoundF R 0 = (1 - R) ^ 2 * Real.exp (-2) ∧ 0 < approxBoundF R 0 := by
  have hsq : 0 < (1 - R) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne)
  have heq : approxBoundF R 0 = (1 - R) ^ 2 * Real.exp (-2) := by
    rw [approxBoundF_def, mul_zero, add_zero, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero,
      sub_zero, mul_div_cancel_right₀ (-2) hsq.ne']
  exact ⟨heq, heq ▸ mul_pos hsq (Real.exp_pos _)⟩

/-- Exponential decay `approxBoundF R x → 0` as `x → +∞` for any `1 < R`. -/
theorem tendsto_approxBoundF_atTop {R : ℝ} (hR : 1 < R) :
    Tendsto (approxBoundF R) atTop (𝓝 0) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hmaj : Tendsto (fun x : ℝ ↦ ((1 - R) ^ 2 + R * x) * (4 * R ^ 2 / x ^ 2)) atTop (𝓝 0) := by
    have h1 := ((tendsto_inv_atTop_zero.pow 2).const_mul (4 * R ^ 2 * (1 - R) ^ 2)).add
      (tendsto_inv_atTop_zero.const_mul (4 * R ^ 3))
    rw [show 4 * R ^ 2 * (1 - R) ^ 2 * (0 : ℝ) ^ 2 + 4 * R ^ 3 * 0 = 0 by ring] at h1
    exact h1.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ by
      dsimp only; field_simp [hx.ne'])
  refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_)
    (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_) hmaj
  · rw [approxBoundF_def]
    exact mul_nonneg (add_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne))
      (mul_pos hR_pos hx)).le (Real.exp_pos _).le
  · rw [approxBoundF_def]
    have hden : 0 < (1 - R) ^ 2 + R * x :=
      add_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne)) (mul_pos hR_pos hx)
    have hexp_le_neg : (-2 * (1 - R) ^ 2 + 3 * x * (1 - R) - x ^ 2) / ((1 - R) ^ 2 + R * x) ≤
        -x / R := by
      rw [div_le_div_iff₀ hden hR_pos]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne)]
    have hexp_bound : Real.exp (-x / R) ≤ 4 * R ^ 2 / x ^ 2 := by
      have hhalf : x / (2 * R) ≤ Real.exp (x / (2 * R)) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (x / (2 * R)))
      have hsq_exp : (x / (2 * R)) ^ 2 ≤ Real.exp (x / R) :=
        (pow_le_pow_left₀ (div_pos hx (mul_pos zero_lt_two hR_pos)).le hhalf 2).trans_eq
          (by rw [sq, ← Real.exp_add]; ring_nf)
      have hinv := inv_anti₀ (sq_pos_of_pos (div_pos hx (mul_pos zero_lt_two hR_pos))) hsq_exp
      rwa [show (Real.exp (x / R))⁻¹ = Real.exp (-x / R) by rw [← Real.exp_neg, neg_div],
        show ((x / (2 * R)) ^ 2)⁻¹ = 4 * R ^ 2 / x ^ 2 by field_simp [hx.ne', hR_pos.ne']; ring]
        at hinv
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hexp_le_neg).trans hexp_bound) hden.le

/-- Small-`v` negativity of `deriv (approxPeakTime r t_tr v) R`: for any `1 < R`, there exists
`v_star > 0` such that `deriv (approxPeakTime r t_tr v) R < 0` for all `v ∈ (0, v_star)`. -/
theorem exists_deriv_approxPeakTime_neg_of_small_virusLoad (r : TargetCellRates) (t_tr : ℝ)
    {R : ℝ} (hR : 1 < R) :
    ∃ v_star > (0 : ℝ), ∀ v ∈ Ioo 0 v_star, deriv (approxPeakTime r t_tr v) R < 0 := by
  have hden0 : (1 - R) ^ 2 + R * 0 ≠ 0 :=
    (by simp [sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne)] : 0 < (1 - R) ^ 2 + R * 0).ne'
  have hcont_f : ContinuousAt (approxBoundF R) 0 := by
    rw [show approxBoundF R = fun x ↦ ((1 - R) ^ 2 + R * x) *
        Real.exp ((-2 * (1 - R) ^ 2 + 3 * x * (1 - R) - x ^ 2) / ((1 - R) ^ 2 + R * x)) from rfl]
    have hc_den : ContinuousAt (fun x : ℝ ↦ (1 - R) ^ 2 + R * x) 0 := by fun_prop
    have hc_num : ContinuousAt (fun x : ℝ ↦ -2 * (1 - R) ^ 2 + 3 * x * (1 - R) - x ^ 2) 0 := by
      fun_prop
    exact hc_den.mul (Real.continuous_exp.continuousAt.comp (hc_num.div hc_den hden0))
  have hmul : ContinuousAt (fun v : ℝ ↦ (r.beta / r.delta) * v) 0 := by fun_prop
  have hcont_diff : ContinuousAt (fun v : ℝ ↦ approxBoundF R ((r.beta / r.delta) * v) -
      (r.beta / r.delta) * v) 0 := (hcont_f.comp_of_eq hmul (mul_zero _)).sub hmul
  have hpos0 : 0 < approxBoundF R ((r.beta / r.delta) * 0) - (r.beta / r.delta) * 0 := by
    simpa using (approxBoundF_zero_pos hR).2
  obtain ⟨v_star, hv_star_pos, hv_ball⟩ :=
    Metric.mem_nhds_iff.mp (hcont_diff.eventually (Ioi_mem_nhds hpos0))
  refine ⟨v_star, hv_star_pos, fun v hv ↦ ?_⟩
  rw [deriv_approxPeakTime_lt_zero_iff r t_tr hv.1 hR]
  have hmem : v ∈ Metric.ball (0 : ℝ) v_star := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hv.1] using hv.2
  linarith [mem_Ioi.mp (hv_ball hmem)]

/-- Large-`v` positivity of `deriv (approxPeakTime r t_tr v) R`: for any `1 < R`, there exists
`v_large > 0` such that `0 < deriv (approxPeakTime r t_tr v) R` for all `v ≥ v_large`. -/
theorem exists_deriv_approxPeakTime_pos_of_large_virusLoad (r : TargetCellRates) (t_tr : ℝ)
    {R : ℝ} (hR : 1 < R) :
    ∃ v_large > (0 : ℝ), ∀ v ≥ v_large, 0 < deriv (approxPeakTime r t_tr v) R := by
  obtain ⟨x₀, hx₀⟩ := ((tendsto_approxBoundF_atTop hR).eventually
    (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))).exists_forall_of_atTop
  set x_large := max x₀ 1
  set v_large := (r.delta / r.beta) * x_large
  have hv_large_pos : 0 < v_large :=
    mul_pos (div_pos r.delta_pos r.beta_pos) (zero_lt_one.trans_le (le_max_right x₀ 1))
  refine ⟨v_large, hv_large_pos, fun v hv ↦ ?_⟩
  rw [deriv_approxPeakTime_pos_iff r t_tr (hv_large_pos.trans_le hv) hR]
  have hx_ge : x_large ≤ (r.beta / r.delta) * v := by
    have hmul := mul_le_mul_of_nonneg_left hv (div_pos r.beta_pos r.delta_pos).le
    rwa [show (r.beta / r.delta) * v_large = x_large by
      dsimp [v_large]; field_simp [r.beta_pos.ne', r.delta_pos.ne']] at hmul
  linarith [le_max_right x₀ 1, hx₀ ((r.beta / r.delta) * v) ((le_max_left x₀ 1).trans hx_ge)]

/-- Concrete counterexample on `combinedBenchmarkRates` (`R = 10`, `v = 24 / 5`, so
`(β / δ) * v = 12`) showing that the coefficient-`2` expression `approxBoundFPaper` satisfies
`(β / δ) * v < approxBoundFPaper 10 ((β / δ) * v)` while `0 < deriv (approxPeakTime ...) 10`. -/
theorem approxBoundFPaper_counterexample (t_tr : ℝ) :
    let r := combinedBenchmarkRates
    let v : ℝ := 24 / 5
    (r.beta / r.delta) * v < approxBoundFPaper 10 ((r.beta / r.delta) * v) ∧
      0 < deriv (approxPeakTime r t_tr v) 10 := by
  intro r v
  have hx : (r.beta / r.delta) * v = 12 := by dsimp [r, v]; norm_num
  refine ⟨?_, ?_⟩
  · rw [hx, approxBoundFPaper_def,
      show (-2 * (1 - (10 : ℝ)) ^ 2 + 2 * 12 * (1 - 10) - 12 ^ 2) / ((1 - 10) ^ 2 + 10 * 12) =
        -174 / 67 by norm_num, show ((1 - (10 : ℝ)) ^ 2 + 10 * 12) = 201 by norm_num]
    have hstep : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
      linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
    have hpow : (9 / 10 : ℝ) ^ 26 ≤ Real.exp (-13 / 5) :=
      (pow_le_pow_left₀ (by norm_num) hstep 26).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    have hexp_gt : Real.exp (-13 / 5) < Real.exp (-174 / 67) := Real.exp_lt_exp.mpr (by norm_num)
    linarith [show (12 : ℝ) < 201 * (9 / 10) ^ 26 by norm_num]
  · rw [deriv_approxPeakTime_pos_iff r t_tr (by dsimp [v]; norm_num) (by norm_num), hx,
      approxBoundF_def,
      show (-2 * (1 - (10 : ℝ)) ^ 2 + 3 * 12 * (1 - 10) - 12 ^ 2) / ((1 - 10) ^ 2 + 10 * 12) =
        -210 / 67 by norm_num, show ((1 - (10 : ℝ)) ^ 2 + 10 * 12) = 201 by norm_num]
    have hstep : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
      linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
    have hpow : (11 / 10 : ℝ) ^ 30 ≤ Real.exp 3 :=
      (pow_le_pow_left₀ (by norm_num) hstep 30).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    have hgt : (201 / 12 : ℝ) < Real.exp (210 / 67) :=
      (by norm_num : (201 / 12 : ℝ) < (11 / 10) ^ 30).trans_le hpow |>.trans
        (Real.exp_lt_exp.mpr (by norm_num))
    have hinv : Real.exp (-210 / 67) < 12 / 201 := by
      rw [show (-210 / 67 : ℝ) = -(210 / 67) by ring, Real.exp_neg]
      simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 201 / 12) hgt
    linarith

end Papers.arxiv_2012_15585
