module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, Jia-hui Lv,
   "Continuation Newton methods with the residual trust-region time-stepping scheme for
   nonlinear equations", arXiv:2006.02634, https://arxiv.org/abs/2006.02634. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02634.FlowAndConservation
public import PaperLib.Optimization.TrustRegion.ConvergenceRate

/-!
# Nonsingular Jacobian Convergence Analysis for Algorithm CNMTr (`arXiv:2006.02634`)

Formalizes Section 3 of Xin-long Luo, Hang Xiao, and Jia-hui Lv, *Continuation Newton methods
with the residual trust-region time-stepping scheme for nonlinear equations* (`arXiv:2006.02634`,
`ptctrnle.tex`), establishing global residual convergence and local superlinear convergence when
the Jacobian `J(x) = fderiv ℝ F x` is uniformly nonsingular.

## Main declarations

- `shiftedNegJacobian_norm_ge`, `shiftedNegJacobian_injective`, `shiftedNegJacobian_bijective`:
  coercivity `(m - μ) ‖y‖ ≤ ‖(μ I - J(x)) y‖` and invertibility of `μ I - J(x)` (eqs. (32)–(33)).
- `step_norm_le_of_shiftedNegJacobian_eq`, `step_norm_le_cEps_of_shiftedNegJacobian_eq`: step-norm
  bounds (eqs. (38)–(39)).
- `predicted_reduction_lower_bound`: Lemma 1 (eqs. (28), (34)), giving
  `‖F(x)‖ - ‖F(x) + J(x)s‖ ≥ c_r ‖F(x)‖ Δt / (1 + Δt)` with
  `c_r = (m - 2 c_ε) / (m - c_ε) ∈ (0, 1)`.
- `taylor_remainder_bound_of_shiftedNegJacobian_eq`, `abs_one_sub_trustRegionRatio_bound`,
  `cnmtrSeq_stepSize_lower_bound_on_convex`, `cnmtrSeq_stepSize_lower_bound`: Lemma 2 (eqs. (36),
  (40)–(42)), bounding `|1 - ρ_k|` and proving `Δt_k ≥ δ_{Δt} > 0`.
- `cnmtrSeq_residual_norm_tendsto_zero`: Theorem 1 (eqs. (43), (47)), proving
  `liminf_{k → ∞} ‖F(x_k)‖ = 0` and `lim_{k → ∞} ‖F(x_k)‖ = 0`.
- `cnmtrSeq_local_superlinear_convergence`, `cnmtrSeq_local_convergesQSuperlinearlyTo`: Theorem 2
  (eqs. (48)–(59)), proving local invariance, linear contraction, `Δt_k → ∞`, and local
  superlinear convergence `‖x_{k+1} - x*‖ / ‖x_k - x*‖ → 0`.

## Source correspondence

- Section 3, Lemma 1 (eqs. (27)–(34)): `shiftedNegJacobian_norm_ge`,
  `step_norm_le_of_shiftedNegJacobian_eq`, `step_norm_le_cEps_of_shiftedNegJacobian_eq`,
  `predicted_reduction_lower_bound`.
- Section 3, Lemma 2 (eqs. (35)–(42)): `taylor_remainder_bound_of_shiftedNegJacobian_eq`,
  `abs_one_sub_trustRegionRatio_bound`, `cnmtrSeq_stepSize_lower_bound_on_convex`,
  `cnmtrSeq_stepSize_lower_bound`.
- Section 3, Theorem 1 (eqs. (43)–(47)): `cnmtrSeq_residual_norm_tendsto_zero`.
- Section 3, Theorem 2 (eqs. (48)–(59)): `cnmtrSeq_local_superlinear_convergence`,
  `cnmtrSeq_local_convergesQSuperlinearlyTo`.
-/

public section

namespace Papers.arxiv_2006_02634

section PredictedReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equation `\eqref{LBMAT}`: if `‖J(x) y‖ ≥ m ‖y‖` and `μ ≥ 0`, then
`‖(μ I - J(x)) y‖ ≥ (m - μ) ‖y‖`. -/
theorem shiftedNegJacobian_norm_ge {F : E → E} {x : E} {m mu : ℝ}
    (hm : ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖) (hmu : 0 ≤ mu) (y : E) :
    (m - mu) * ‖y‖ ≤ ‖shiftedNegJacobian F x mu y‖ := by
  have hrev : ‖fderiv ℝ F x y‖ - ‖mu • y‖ ≤ ‖fderiv ℝ F x y - mu • y‖ :=
    norm_sub_norm_le _ _
  have hsymm : ‖fderiv ℝ F x y - mu • y‖ = ‖shiftedNegJacobian F x mu y‖ := by
    rw [shiftedNegJacobian_apply, ← norm_neg, neg_sub]
  have hsmul : ‖mu • y‖ = mu * ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hmu]
  have hmy := hm y
  linarith

/-- Injectivity of `μ I - J(x)` when `‖J(x) y‖ ≥ m ‖y‖` and `0 ≤ μ < m`. -/
theorem shiftedNegJacobian_injective {F : E → E} {x : E} {m mu : ℝ}
    (hm : ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖) (hmu0 : 0 ≤ mu) (hmu : mu < m) :
    Function.Injective (shiftedNegJacobian F x mu) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hge := shiftedNegJacobian_norm_ge hm hmu0 y
  rw [hy, norm_zero] at hge
  have hpos : 0 < m - mu := sub_pos.mpr hmu
  have hle : ‖y‖ ≤ 0 := nonpos_of_mul_nonpos_right hge hpos
  exact norm_le_zero_iff.mp hle

/-- Bijectivity of `μ I - J(x)` on a finite-dimensional space when `‖J(x) y‖ ≥ m ‖y‖` and
`0 ≤ μ < m`. -/
theorem shiftedNegJacobian_bijective [FiniteDimensional ℝ E] {F : E → E} {x : E} {m mu : ℝ}
    (hm : ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖) (hmu0 : 0 ≤ mu) (hmu : mu < m) :
    Function.Bijective (shiftedNegJacobian F x mu) :=
  bijective_of_injective_finiteDimensional _ (shiftedNegJacobian_injective hm hmu0 hmu)

/-- Step-norm bound `\eqref{ESTSK}` in terms of `1 / (m - μ)`. -/
theorem step_norm_le_of_shiftedNegJacobian_eq {F : E → E} {x s : E} {m mu dt : ℝ}
    (hm : ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖) (hmu0 : 0 ≤ mu) (hmu : mu < m) (hdt : 0 < dt)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    ‖s‖ ≤ (1 / (m - mu)) * (dt / (1 + dt)) * ‖F x‖ := by
  have hge := shiftedNegJacobian_norm_ge hm hmu0 s
  have hdt_nonneg : 0 ≤ dt / (1 + dt) := div_nonneg hdt.le (by linarith)
  rw [hs, norm_smul, Real.norm_of_nonneg hdt_nonneg] at hge
  have hpos : 0 < m - mu := sub_pos.mpr hmu
  have hdiv : ‖s‖ ≤ ((dt / (1 + dt)) * ‖F x‖) / (m - mu) := (le_div_iff₀' hpos).mpr hge
  linarith [show ((dt / (1 + dt)) * ‖F x‖) / (m - mu) =
      (1 / (m - mu)) * (dt / (1 + dt)) * ‖F x‖ by ring]

/-- Step-norm bound `\eqref{ESTSK}`–`\eqref{INJACMUUB}` in terms of `1 / (m - c_ε)`. -/
theorem step_norm_le_cEps_of_shiftedNegJacobian_eq {F : E → E} {x s : E} {m mu cEps dt : ℝ}
    (hm : ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖) (hmu0 : 0 ≤ mu) (hmu_le : mu ≤ cEps)
    (hcEps : cEps < m) (hdt : 0 < dt)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    ‖s‖ ≤ (1 / (m - cEps)) * (dt / (1 + dt)) * ‖F x‖ := by
  have h1 := step_norm_le_of_shiftedNegJacobian_eq hm hmu0 (hmu_le.trans_lt hcEps) hdt hs
  have hpos : 0 < m - cEps := sub_pos.mpr hcEps
  have hinv : 1 / (m - mu) ≤ 1 / (m - cEps) :=
    one_div_le_one_div_of_le hpos (sub_le_sub_left hmu_le m)
  have hfac : 0 ≤ (dt / (1 + dt)) * ‖F x‖ :=
    mul_nonneg (div_nonneg hdt.le (by linarith)) (norm_nonneg _)
  calc
    ‖s‖ ≤ (1 / (m - mu)) * ((dt / (1 + dt)) * ‖F x‖) := by linarith
    _ ≤ (1 / (m - cEps)) * ((dt / (1 + dt)) * ‖F x‖) :=
      mul_le_mul_of_nonneg_right hinv hfac
    _ = (1 / (m - cEps)) * (dt / (1 + dt)) * ‖F x‖ := by ring

/-- Algebraic identity `F(x) + J(x)s = (1 / (1 + Δt)) F(x) + μ s` for any solution `s` of
`(μ I - J(x)) s = (Δt / (1 + Δt)) F(x)`. -/
private theorem add_fderiv_of_shiftedNegJacobian_eq {F : E → E} {x s : E} {mu dt : ℝ}
    (hdt : 1 + dt ≠ 0) (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    F x + fderiv ℝ F x s = (1 / (1 + dt)) • F x + mu • s := by
  rw [shiftedNegJacobian_apply] at hs
  have hfd : fderiv ℝ F x s = mu • s - (dt / (1 + dt)) • F x := by
    calc
      fderiv ℝ F x s = mu • s - (mu • s - fderiv ℝ F x s) := by abel
      _ = mu • s - (dt / (1 + dt)) • F x := by rw [hs]
  have hcoeff : (1 : ℝ) - dt / (1 + dt) = 1 / (1 + dt) := by
    field_simp [hdt]
    ring
  calc
    F x + fderiv ℝ F x s = F x + (mu • s - (dt / (1 + dt)) • F x) := by rw [hfd]
    _ = ((1 : ℝ) - dt / (1 + dt)) • F x + mu • s := by
      rw [sub_smul, one_smul]
      abel
    _ = (1 / (1 + dt)) • F x + mu • s := by rw [hcoeff]

/-- Lemma  (`\eqref{PRERED}`, `\eqref{PREDEST}`): predicted reduction lower
bound `‖F(x)‖ - ‖F(x) + J(x)s‖ ≥ c_r ‖F(x)‖ Δt / (1 + Δt)` with
`c_r = (m - 2 c_ε) / (m - c_ε) ∈ (0, 1)`. -/
theorem predicted_reduction_lower_bound {F : E → E} {x s : E} {m mu cEps dt : ℝ}
    (hm : ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖) (hmu_pos : 0 < mu) (hmu_le : mu ≤ cEps)
    (hcEps : cEps < m / 2) (hdt : 0 < dt)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    let cr := (m - 2 * cEps) / (m - cEps)
    0 < cr ∧ cr < 1 ∧
      cr * ‖F x‖ * (dt / (1 + dt)) ≤ ‖F x‖ - ‖F x + fderiv ℝ F x s‖ := by
  have hcEps_pos : 0 < cEps := hmu_pos.trans_le hmu_le
  have hnum_pos : 0 < m - 2 * cEps := by linarith
  have hden_pos : 0 < m - cEps := by linarith
  refine ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr (by linarith), ?_⟩
  have h1dt : 0 < 1 + dt := by linarith
  have hlin := add_fderiv_of_shiftedNegJacobian_eq h1dt.ne' hs
  have hs_norm := step_norm_le_cEps_of_shiftedNegJacobian_eq hm hmu_pos.le hmu_le
    (by linarith) hdt hs
  have hnorm : ‖F x + fderiv ℝ F x s‖ ≤
      (1 / (1 + dt)) * ‖F x‖ + cEps * ((1 / (m - cEps)) * (dt / (1 + dt)) * ‖F x‖) := by
    rw [hlin]
    calc
      ‖(1 / (1 + dt)) • F x + mu • s‖ ≤ ‖(1 / (1 + dt)) • F x‖ + ‖mu • s‖ :=
        norm_add_le _ _
      _ = (1 / (1 + dt)) * ‖F x‖ + mu * ‖s‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr h1dt.le),
          Real.norm_of_nonneg hmu_pos.le]
      _ ≤ (1 / (1 + dt)) * ‖F x‖ +
          cEps * ((1 / (m - cEps)) * (dt / (1 + dt)) * ‖F x‖) := by
        gcongr
  have hcoeff : (1 : ℝ) - 1 / (1 + dt) - cEps * ((1 / (m - cEps)) * (dt / (1 + dt))) =
      ((m - 2 * cEps) / (m - cEps)) * (dt / (1 + dt)) := by
    field_simp [h1dt.ne', hden_pos.ne']
    ring
  calc
    ((m - 2 * cEps) / (m - cEps)) * ‖F x‖ * (dt / (1 + dt))
        = ((1 : ℝ) - 1 / (1 + dt) - cEps * ((1 / (m - cEps)) * (dt / (1 + dt)))) *
            ‖F x‖ := by
          rw [hcoeff]
          ring
    _ = ‖F x‖ - ((1 / (1 + dt)) * ‖F x‖ +
          cEps * ((1 / (m - cEps)) * (dt / (1 + dt)) * ‖F x‖)) := by ring
    _ ≤ ‖F x‖ - ‖F x + fderiv ℝ F x s‖ := sub_le_sub_left hnorm _

/-- Nonnegativity of predicted reduction `‖F(x) + J(x)s‖ ≤ ‖F(x)‖` under Lemma
. -/
theorem fderiv_step_norm_le {F : E → E} {x s : E} {m mu cEps dt : ℝ}
    (hm : ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖) (hmu_pos : 0 < mu) (hmu_le : mu ≤ cEps)
    (hcEps : cEps < m / 2) (hdt : 0 < dt)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    ‖F x + fderiv ℝ F x s‖ ≤ ‖F x‖ := by
  obtain ⟨hcr, _, hred⟩ := predicted_reduction_lower_bound hm hmu_pos hmu_le hcEps hdt hs
  have hnonneg : 0 ≤ ((m - 2 * cEps) / (m - cEps)) * ‖F x‖ * (dt / (1 + dt)) :=
    mul_nonneg (mul_nonneg hcr.le (norm_nonneg _)) (div_nonneg hdt.le (by linarith))
  linarith

end PredictedReduction

section StepSizeLowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equation `\eqref{LINAPUPB}`: second-order Taylor remainder bound along the regularized step
`‖F(x + s) - F(x) - J(x)s‖ ≤ (L / (2 (m - c_ε)²)) (Δt / (1 + Δt))² ‖F(x)‖²`. -/
theorem taylor_remainder_bound_of_shiftedNegJacobian_eq [CompleteSpace E]
    {F : E → E} {S : Set E} {L : NNReal} {x s : E} {m mu cEps dt : ℝ}
    (hconv : Convex ℝ S) (hx : x ∈ S) (hxs : x + s ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ F z) (hlip : LipschitzOnWith L (fderiv ℝ F) S)
    (hm : ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖) (hmu0 : 0 ≤ mu) (hmu_le : mu ≤ cEps)
    (hcEps : cEps < m) (hdt : 0 < dt)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    ‖F (x + s) - F x - fderiv ℝ F x s‖ ≤
      ((L : ℝ) / (2 * (m - cEps) ^ 2)) * (dt / (1 + dt)) ^ 2 * ‖F x‖ ^ 2 := by
  have htay := taylor_remainder_bound_of_lipschitzOn_fderiv hconv hx hxs hdiff hlip
  have hsn := step_norm_le_cEps_of_shiftedNegJacobian_eq hm hmu0 hmu_le hcEps hdt hs
  have hsq : ‖s‖ ^ 2 ≤ ((1 / (m - cEps)) * (dt / (1 + dt)) * ‖F x‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg s]) hsn
  have hden : m - cEps ≠ 0 := (sub_pos.mpr hcEps).ne'
  calc
    ‖F (x + s) - F x - fderiv ℝ F x s‖ ≤ (1 / 2 : ℝ) * (L : ℝ) * ‖s‖ ^ 2 := htay
    _ ≤ (1 / 2 : ℝ) * (L : ℝ) * ((1 / (m - cEps)) * (dt / (1 + dt)) * ‖F x‖) ^ 2 := by
      gcongr
    _ = ((L : ℝ) / (2 * (m - cEps) ^ 2)) * (dt / (1 + dt)) ^ 2 * ‖F x‖ ^ 2 := by
      field_simp [hden]

/-- Equation `\eqref{ESTRHO}`: trust-region ratio accuracy bound
`|1 - ρ| ≤ (L / (2 (m - 2 c_ε)²)) (Δt / (1 + Δt)) ‖F(x)‖` whenever `F(x) ≠ 0`. -/
theorem abs_one_sub_trustRegionRatio_bound [CompleteSpace E]
    {F : E → E} {S : Set E} {L : NNReal} {x s : E} {m mu cEps dt : ℝ}
    (hconv : Convex ℝ S) (hx : x ∈ S) (hxs : x + s ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ F z) (hlip : LipschitzOnWith L (fderiv ℝ F) S)
    (hm : ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖) (hmu_pos : 0 < mu) (hmu_le : mu ≤ cEps)
    (hcEps : cEps < m / 2) (hdt : 0 < dt) (hFx : F x ≠ 0)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    |1 - trustRegionRatio F x s| ≤
      ((L : ℝ) / (2 * (m - 2 * cEps) ^ 2)) * (dt / (1 + dt)) * ‖F x‖ := by
  have hcEps_pos : 0 < cEps := hmu_pos.trans_le hmu_le
  have hm2_pos : 0 < m - 2 * cEps := by linarith
  have hm1_pos : 0 < m - cEps := by linarith
  obtain ⟨hcr, _, hred⟩ := predicted_reduction_lower_bound hm hmu_pos hmu_le hcEps hdt hs
  have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx
  have hdt_frac_pos : 0 < dt / (1 + dt) := div_pos hdt (by linarith)
  set cr := (m - 2 * cEps) / (m - cEps)
  have hpred_pos : 0 < ‖F x‖ - ‖F x + fderiv ℝ F x s‖ :=
    lt_of_lt_of_le (mul_pos (mul_pos hcr hFx_pos) hdt_frac_pos) hred
  have herr := taylor_remainder_bound_of_shiftedNegJacobian_eq hconv hx hxs hdiff hlip
    hm hmu_pos.le hmu_le (by linarith) hdt hs
  have hratio := abs_one_sub_trustRegionRatio_le hpred_pos herr
  have hden_pos : 0 < cr * ‖F x‖ * (dt / (1 + dt)) :=
    mul_pos (mul_pos hcr hFx_pos) hdt_frac_pos
  have herr_nonneg : 0 ≤ ((L : ℝ) / (2 * (m - cEps) ^ 2)) * (dt / (1 + dt)) ^ 2 * ‖F x‖ ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg L.coe_nonneg (by positivity)) (sq_nonneg _)) (sq_nonneg _)
  have hdiv1 : (((L : ℝ) / (2 * (m - cEps) ^ 2)) * (dt / (1 + dt)) ^ 2 * ‖F x‖ ^ 2) /
      (‖F x‖ - ‖F x + fderiv ℝ F x s‖) ≤
      (((L : ℝ) / (2 * (m - cEps) ^ 2)) * (dt / (1 + dt)) ^ 2 * ‖F x‖ ^ 2) /
        (cr * ‖F x‖ * (dt / (1 + dt))) :=
    div_le_div_of_nonneg_left herr_nonneg hden_pos hred
  have hsimp : (((L : ℝ) / (2 * (m - cEps) ^ 2)) * (dt / (1 + dt)) ^ 2 * ‖F x‖ ^ 2) /
      (cr * ‖F x‖ * (dt / (1 + dt))) =
      ((L : ℝ) / (2 * (m - cEps) * (m - 2 * cEps))) * (dt / (1 + dt)) * ‖F x‖ := by
    dsimp only [cr]
    field_simp [hm1_pos.ne', hm2_pos.ne', hFx_pos.ne', hdt_frac_pos.ne']
  have hdenom_le : 2 * (m - 2 * cEps) ^ 2 ≤ 2 * (m - cEps) * (m - 2 * cEps) := by nlinarith
  have hcoef_le : (L : ℝ) / (2 * (m - cEps) * (m - 2 * cEps)) ≤
      (L : ℝ) / (2 * (m - 2 * cEps) ^ 2) :=
    div_le_div_of_nonneg_left L.coe_nonneg (by positivity) hdenom_le
  have htail_nonneg : 0 ≤ (dt / (1 + dt)) * ‖F x‖ := mul_nonneg hdt_frac_pos.le hFx_pos.le
  calc
    |1 - trustRegionRatio F x s|
        ≤ (((L : ℝ) / (2 * (m - cEps) ^ 2)) * (dt / (1 + dt)) ^ 2 * ‖F x‖ ^ 2) /
            (‖F x‖ - ‖F x + fderiv ℝ F x s‖) := hratio
    _ ≤ (((L : ℝ) / (2 * (m - cEps) ^ 2)) * (dt / (1 + dt)) ^ 2 * ‖F x‖ ^ 2) /
          (cr * ‖F x‖ * (dt / (1 + dt))) := hdiv1
    _ = ((L : ℝ) / (2 * (m - cEps) * (m - 2 * cEps))) * ((dt / (1 + dt)) * ‖F x‖) := by
        rw [hsimp]
        ring
    _ ≤ ((L : ℝ) / (2 * (m - 2 * cEps) ^ 2)) * ((dt / (1 + dt)) * ‖F x‖) :=
        mul_le_mul_of_nonneg_right hcoef_le htail_nonneg
    _ = ((L : ℝ) / (2 * (m - 2 * cEps) ^ 2)) * (dt / (1 + dt)) * ‖F x‖ := by ring

/-- Convex-set version of Lemma  (`\eqref{PARDELAT}`, `\eqref{DTGEPN}`): if
`x_k, x_k + s_k ∈ S` for a convex set `S` on which `F` is differentiable with `L`-Lipschitz
derivative, `‖J(x_k) y‖ ≥ m ‖y‖`, `c_ε < m / 2`, and `F(x_k) ≠ 0`, then there exists
`δ_{Δt} > 0` such that `Δt_k ≥ δ_{Δt}` for all `k`. -/
theorem cnmtrSeq_stepSize_lower_bound_on_convex [CompleteSpace E]
    (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) {S : Set E} {L : NNReal} {m : ℝ}
    (hconv : Convex ℝ S)
    (hxS : ∀ k : ℕ, (cnmtrSeq F sched x₀ k).point ∈ S)
    (hxsS : ∀ k : ℕ,
      (cnmtrSeq F sched x₀ k).point + (cnmtrSeq F sched x₀ k).trialStep F sched ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hlip : LipschitzOnWith L (fderiv ℝ F) S)
    (hm : ∀ k : ℕ, ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F (cnmtrSeq F sched x₀ k).point y‖)
    (hcEps : sched.cEps < m / 2)
    (hbij : ∀ k : ℕ, ∀ mu : ℝ, 0 < mu → mu ≤ sched.cEps →
      Function.Bijective (shiftedNegJacobian F (cnmtrSeq F sched x₀ k).point mu))
    (hne : ∀ k : ℕ, F (cnmtrSeq F sched x₀ k).point ≠ 0) :
    ∃ deltaDt > 0, ∀ k : ℕ, deltaDt ≤ (cnmtrSeq F sched x₀ k).stepSize := by
  have hm2_pos : 0 < m - 2 * sched.cEps := by linarith [sched.cEps_pos]
  have hratio_step : ∀ k : ℕ,
      |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
        ((cnmtrSeq F sched x₀ k).trialStep F sched)| ≤
      ((L : ℝ) / (2 * (m - 2 * sched.cEps) ^ 2)) *
        ((cnmtrSeq F sched x₀ k).stepSize / (1 + (cnmtrSeq F sched x₀ k).stepSize)) *
        ‖F (cnmtrSeq F sched x₀ k).point‖ := by
    intro k
    have hmu := cnmtrSeq_currentMu_pos_and_le F sched x₀ k
    have hpred := cnmtrSeq_predictor_eq F sched x₀ k (fun j _ mu h1 h2 ↦ hbij j mu h1 h2)
    have hs := (cnmtrSeq F sched x₀ k).shiftedNegJacobian_trialStep F sched hpred
    exact abs_one_sub_trustRegionRatio_bound hconv (hxS k) (hxsS k) hdiff hlip (hm k)
      hmu.1 hmu.2 hcEps (cnmtrSeq_stepSize_pos F sched x₀ k) (hne k) hs
  have hant : Antitone (fun k : ℕ ↦ ‖F (cnmtrSeq F sched x₀ k).point‖) := by
    refine cnmtrSeq_residual_norm_antitone F sched x₀ (fun k ↦ ?_)
    have hmu := cnmtrSeq_currentMu_pos_and_le F sched x₀ k
    have hpred := cnmtrSeq_predictor_eq F sched x₀ k (fun j _ mu h1 h2 ↦ hbij j mu h1 h2)
    have hs := (cnmtrSeq F sched x₀ k).shiftedNegJacobian_trialStep F sched hpred
    exact fderiv_step_norm_le (hm k) hmu.1 hmu.2 hcEps (cnmtrSeq_stepSize_pos F sched x₀ k) hs
  by_cases hL0 : (L : ℝ) = 0
  · refine ⟨sched.dt0, sched.dt0_pos, fun k ↦ ?_⟩
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have hr := hratio_step k
      rw [hL0, zero_div, zero_mul, zero_mul] at hr
      have heta1 : |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
          ((cnmtrSeq F sched x₀ k).trialStep F sched)| ≤ sched.eta1 :=
        hr.trans sched.eta1_pos.le
      rw [cnmtrSeq_succ, cnmtrStep_stepSize, updateStepSize_of_le_eta1 heta1]
      have hdt_pos := cnmtrSeq_stepSize_pos F sched x₀ k
      have hgrow : (cnmtrSeq F sched x₀ k).stepSize ≤
          sched.gamma1 * (cnmtrSeq F sched x₀ k).stepSize :=
        le_mul_of_one_le_left hdt_pos.le sched.gamma1_gt_one.le
      exact ih.trans hgrow
  · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg (Ne.symm hL0)
    have hF0_pos : 0 < ‖F x₀‖ := norm_pos_iff.mpr (hne 0)
    set deltaBar := (2 * (m - 2 * sched.cEps) ^ 2 * sched.eta1) / (‖F x₀‖ * (L : ℝ))
    have hdeltaBar_pos : 0 < deltaBar :=
      div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hm2_pos)) sched.eta1_pos)
        (mul_pos hF0_pos hL_pos)
    refine ⟨min sched.dt0 (sched.gamma2 * deltaBar),
      lt_min sched.dt0_pos (mul_pos sched.gamma2_pos hdeltaBar_pos), fun k ↦ ?_⟩
    induction k with
    | zero => exact min_le_left _ _
    | succ k ih =>
      have hdt_pos := cnmtrSeq_stepSize_pos F sched x₀ k
      by_cases hle : (cnmtrSeq F sched x₀ k).stepSize ≤ deltaBar
      · have hfrac_le : (cnmtrSeq F sched x₀ k).stepSize /
            (1 + (cnmtrSeq F sched x₀ k).stepSize) ≤ deltaBar := by
          have h1 : (cnmtrSeq F sched x₀ k).stepSize /
              (1 + (cnmtrSeq F sched x₀ k).stepSize) ≤ (cnmtrSeq F sched x₀ k).stepSize :=
            div_le_self hdt_pos.le (by linarith)
          exact h1.trans hle
        have hFk_le : ‖F (cnmtrSeq F sched x₀ k).point‖ ≤ ‖F x₀‖ := hant (Nat.zero_le k)
        have hr := hratio_step k
        have hcoef_nonneg : 0 ≤ (L : ℝ) / (2 * (m - 2 * sched.cEps) ^ 2) :=
          div_nonneg hL_pos.le (by positivity)
        have hr_eta1 : |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
            ((cnmtrSeq F sched x₀ k).trialStep F sched)| ≤ sched.eta1 := by
          calc
            |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
                ((cnmtrSeq F sched x₀ k).trialStep F sched)|
                ≤ ((L : ℝ) / (2 * (m - 2 * sched.cEps) ^ 2)) *
                    ((cnmtrSeq F sched x₀ k).stepSize /
                      (1 + (cnmtrSeq F sched x₀ k).stepSize)) *
                    ‖F (cnmtrSeq F sched x₀ k).point‖ := hr
            _ ≤ ((L : ℝ) / (2 * (m - 2 * sched.cEps) ^ 2)) * deltaBar * ‖F x₀‖ := by
              gcongr
            _ = sched.eta1 := by
              dsimp only [deltaBar]
              field_simp [hm2_pos.ne', hF0_pos.ne', hL_pos.ne']
        rw [cnmtrSeq_succ, cnmtrStep_stepSize, updateStepSize_of_le_eta1 hr_eta1]
        have hgrow : (cnmtrSeq F sched x₀ k).stepSize ≤
            sched.gamma1 * (cnmtrSeq F sched x₀ k).stepSize :=
          le_mul_of_one_le_left hdt_pos.le sched.gamma1_gt_one.le
        exact ih.trans hgrow
      · push Not at hle
        rw [cnmtrSeq_succ, cnmtrStep_stepSize]
        have hdrop := gamma2_mul_le_updateStepSize (eta1 := sched.eta1) (eta2 := sched.eta2)
          (rho := trustRegionRatio F (cnmtrSeq F sched x₀ k).point
            ((cnmtrSeq F sched x₀ k).trialStep F sched))
          sched.gamma1_gt_one sched.gamma2_lt_one hdt_pos
        have hmul : sched.gamma2 * deltaBar ≤
            sched.gamma2 * (cnmtrSeq F sched x₀ k).stepSize :=
          mul_le_mul_of_nonneg_left hle.le sched.gamma2_pos.le
        exact (min_le_right _ _).trans (hmul.trans hdrop)

/-- Lemma  (`\eqref{PARDELAT}`, `\eqref{DTGEPN}`): uniform positive lower bound
`Δt_k ≥ δ_{Δt} > 0` for Algorithm CNMTr under global Lipschitz continuity of `J` and uniform
nonsingularity `‖J(x_k) y‖ ≥ m ‖y‖`. -/
theorem cnmtrSeq_stepSize_lower_bound [FiniteDimensional ℝ E]
    (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) {L : NNReal} {m : ℝ}
    (hdiff : ∀ x : E, DifferentiableAt ℝ F x)
    (hlip : LipschitzWith L (fderiv ℝ F))
    (hm : ∀ k : ℕ, ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F (cnmtrSeq F sched x₀ k).point y‖)
    (hcEps : sched.cEps < m / 2)
    (hne : ∀ k : ℕ, F (cnmtrSeq F sched x₀ k).point ≠ 0) :
    ∃ deltaDt > 0, ∀ k : ℕ, deltaDt ≤ (cnmtrSeq F sched x₀ k).stepSize :=
  cnmtrSeq_stepSize_lower_bound_on_convex F sched x₀ convex_univ
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
    (fun z _ ↦ hdiff z) (lipschitzOnWith_univ.mpr hlip) hm hcEps
    (fun k mu hmu0 hmu_le ↦ shiftedNegJacobian_bijective (hm k) hmu0.le
      (hmu_le.trans_lt (by linarith [sched.cEps_pos]))) hne

end StepSizeLowerBound

section GlobalResidualConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Theorem  (`\eqref{FKTOZ}`, `\eqref{SUBFXCON}`): under global Lipschitz
continuity of `J` and uniform nonsingularity `‖J(x_k) y‖ ≥ m ‖y‖` with `c_ε < m / 2`, both
`liminf_{k → ∞} ‖F(x_k)‖ = 0` and `lim_{k → ∞} ‖F(x_k)‖ = 0`. -/
theorem cnmtrSeq_residual_norm_tendsto_zero
    (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) {L : NNReal} {m : ℝ}
    (hdiff : ∀ x : E, DifferentiableAt ℝ F x)
    (hlip : LipschitzWith L (fderiv ℝ F))
    (hm : ∀ k : ℕ, ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F (cnmtrSeq F sched x₀ k).point y‖)
    (hcEps : sched.cEps < m / 2) :
    Filter.liminf (fun k : ℕ ↦ ‖F (cnmtrSeq F sched x₀ k).point‖) Filter.atTop = 0 ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖F (cnmtrSeq F sched x₀ k).point‖) Filter.atTop (nhds 0) := by
  have hbij : ∀ k : ℕ, ∀ mu : ℝ, 0 < mu → mu ≤ sched.cEps →
      Function.Bijective (shiftedNegJacobian F (cnmtrSeq F sched x₀ k).point mu) :=
    fun k mu hmu0 hmu_le ↦ shiftedNegJacobian_bijective (hm k) hmu0.le
      (hmu_le.trans_lt (by linarith [sched.cEps_pos]))
  have hpred_le : ∀ k : ℕ,
      ‖F (cnmtrSeq F sched x₀ k).point +
        fderiv ℝ F (cnmtrSeq F sched x₀ k).point
          ((cnmtrSeq F sched x₀ k).trialStep F sched)‖ ≤
      ‖F (cnmtrSeq F sched x₀ k).point‖ := by
    intro k
    have hmu := cnmtrSeq_currentMu_pos_and_le F sched x₀ k
    have hpred := cnmtrSeq_predictor_eq F sched x₀ k (fun j _ mu h1 h2 ↦ hbij j mu h1 h2)
    have hs := (cnmtrSeq F sched x₀ k).shiftedNegJacobian_trialStep F sched hpred
    exact fderiv_step_norm_le (hm k) hmu.1 hmu.2 hcEps (cnmtrSeq_stepSize_pos F sched x₀ k) hs
  have hant : Antitone (fun k : ℕ ↦ ‖F (cnmtrSeq F sched x₀ k).point‖) :=
    cnmtrSeq_residual_norm_antitone F sched x₀ hpred_le
  by_cases hzero : ∃ k₀ : ℕ, F (cnmtrSeq F sched x₀ k₀).point = 0
  · obtain ⟨k₀, hk₀⟩ := hzero
    have hev : (fun k : ℕ ↦ ‖F (cnmtrSeq F sched x₀ k).point‖) =ᶠ[Filter.atTop]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
      have hle : ‖F (cnmtrSeq F sched x₀ k).point‖ ≤ ‖F (cnmtrSeq F sched x₀ k₀).point‖ :=
        hant hk
      rw [hk₀, norm_zero] at hle
      exact le_antisymm hle (norm_nonneg _)
    have htend : Filter.Tendsto (fun k : ℕ ↦ ‖F (cnmtrSeq F sched x₀ k).point‖)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr' hev.symm
    exact ⟨htend.liminf_eq, htend⟩
  · push Not at hzero
    obtain ⟨deltaDt, hdeltaDt, hdt_bound⟩ :=
      cnmtrSeq_stepSize_lower_bound F sched x₀ hdiff hlip hm hcEps hzero
    set cr := (m - 2 * sched.cEps) / (m - sched.cEps)
    set alpha := sched.etaA * cr * (deltaDt / (1 + deltaDt))
    have hcr_pos : 0 < cr := by
      dsimp only [cr]
      exact div_pos (by linarith [sched.cEps_pos]) (by linarith [sched.cEps_pos])
    have halpha_pos : 0 < alpha :=
      mul_pos (mul_pos sched.etaA_pos hcr_pos) (div_pos hdeltaDt (by linarith))
    refine antitone_nonneg_tendsto_zero_of_frequent_drop hant (fun _ ↦ norm_nonneg _)
      halpha_pos (fun N ↦ ?_)
    obtain ⟨k, hkN, hacc⟩ := cnmtrSeq_frequently_accepted hdeltaDt hdt_bound N
    refine ⟨k, hkN, ?_⟩
    have hnot_rej : sched.etaA ≤ trustRegionRatio F (cnmtrSeq F sched x₀ k).point
        ((cnmtrSeq F sched x₀ k).trialStep F sched) := by
      by_contra hlt
      have hfalse := (cnmtrStep_point_of_rejected F sched hlt).2
      rw [← cnmtrSeq_succ, hacc] at hfalse
      cases hfalse
    have hx_next : (cnmtrSeq F sched x₀ (k + 1)).point =
        (cnmtrSeq F sched x₀ k).point + (cnmtrSeq F sched x₀ k).trialStep F sched := by
      rw [cnmtrSeq_succ]
      exact (cnmtrStep_point_of_accepted F sched hnot_rej).1
    rw [trustRegionRatio_of_le (hpred_le k)] at hnot_rej
    have hmu := cnmtrSeq_currentMu_pos_and_le F sched x₀ k
    have hpred := cnmtrSeq_predictor_eq F sched x₀ k (fun j _ mu h1 h2 ↦ hbij j mu h1 h2)
    have hs := (cnmtrSeq F sched x₀ k).shiftedNegJacobian_trialStep F sched hpred
    obtain ⟨_, _, hred⟩ := predicted_reduction_lower_bound (hm k) hmu.1 hmu.2 hcEps
      (cnmtrSeq_stepSize_pos F sched x₀ k) hs
    have hdtk_pos := cnmtrSeq_stepSize_pos F sched x₀ k
    have hpred_pos : 0 < ‖F (cnmtrSeq F sched x₀ k).point‖ -
        ‖F (cnmtrSeq F sched x₀ k).point +
          fderiv ℝ F (cnmtrSeq F sched x₀ k).point
            ((cnmtrSeq F sched x₀ k).trialStep F sched)‖ := by
      have hFk_pos : 0 < ‖F (cnmtrSeq F sched x₀ k).point‖ := norm_pos_iff.mpr (hzero k)
      exact lt_of_lt_of_le (mul_pos (mul_pos hcr_pos hFk_pos) (div_pos hdtk_pos (by linarith))) hred
    have hact_drop : sched.etaA * (‖F (cnmtrSeq F sched x₀ k).point‖ -
        ‖F (cnmtrSeq F sched x₀ k).point +
          fderiv ℝ F (cnmtrSeq F sched x₀ k).point
            ((cnmtrSeq F sched x₀ k).trialStep F sched)‖) ≤
        ‖F (cnmtrSeq F sched x₀ k).point‖ - ‖F (cnmtrSeq F sched x₀ (k + 1)).point‖ := by
      rw [hx_next]
      exact (le_div_iff₀ hpred_pos).mp hnot_rej
    have hfrac_mono : deltaDt / (1 + deltaDt) ≤
        (cnmtrSeq F sched x₀ k).stepSize / (1 + (cnmtrSeq F sched x₀ k).stepSize) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [hdt_bound k]
    have hetaA_nonneg : 0 ≤ sched.etaA := sched.etaA_pos.le
    calc
      alpha * ‖F (cnmtrSeq F sched x₀ k).point‖
          = sched.etaA * (cr * ‖F (cnmtrSeq F sched x₀ k).point‖ * (deltaDt / (1 + deltaDt))) := by
            dsimp only [alpha]
            ring
      _ ≤ sched.etaA * (cr * ‖F (cnmtrSeq F sched x₀ k).point‖ *
            ((cnmtrSeq F sched x₀ k).stepSize / (1 + (cnmtrSeq F sched x₀ k).stepSize))) := by
          gcongr
      _ ≤ sched.etaA * (‖F (cnmtrSeq F sched x₀ k).point‖ -
            ‖F (cnmtrSeq F sched x₀ k).point +
              fderiv ℝ F (cnmtrSeq F sched x₀ k).point
                ((cnmtrSeq F sched x₀ k).trialStep F sched)‖) :=
          mul_le_mul_of_nonneg_left hred hetaA_nonneg
      _ ≤ ‖F (cnmtrSeq F sched x₀ k).point‖ - ‖F (cnmtrSeq F sched x₀ (k + 1)).point‖ :=
          hact_drop

end GlobalResidualConvergence

section LocalSuperlinearConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equation `\eqref{EK1EKNS}`: local error contraction bound for the trial step `x + s` around a
root `x*` (`F(x*) = 0`) inside a ball `closedBall x* δ`. -/
private theorem local_trial_error_bound [CompleteSpace E]
    {F : E → E} {xStar x s : E} {delta m mu dt : ℝ} {L : NNReal}
    (hroot : F xStar = 0) (hdelta : 0 < delta) (hx : x ∈ Metric.closedBall xStar delta)
    (hdiff : ∀ z ∈ Metric.closedBall xStar delta, DifferentiableAt ℝ F z)
    (hlip : LipschitzOnWith L (fderiv ℝ F) (Metric.closedBall xStar delta))
    (hm : ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖) (hmu_pos : 0 < mu) (hmu : mu < m) (hdt : 0 < dt)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    ‖(x + s) - xStar‖ ≤
      ((1 + ((mu + (1 / 2 : ℝ) * (L : ℝ) * ‖x - xStar‖) / (m - mu)) * dt) / (1 + dt)) *
        ‖x - xStar‖ := by
  set e := x - xStar
  set w := s + (dt / (1 + dt)) • e
  have h1dt : 0 < 1 + dt := by linarith
  have hw_eq : shiftedNegJacobian F x mu w =
      (dt / (1 + dt)) • (F x - F xStar - fderiv ℝ F x e + mu • e) := by
    have hlin : shiftedNegJacobian F x mu w =
        shiftedNegJacobian F x mu s + (dt / (1 + dt)) • shiftedNegJacobian F x mu e := by
      dsimp only [w]
      rw [map_add, map_smul]
    rw [hlin, hs, shiftedNegJacobian_apply, hroot]
    have hsub : F x - (0 : E) = F x := sub_zero _
    rw [hsub, ← smul_add]
    congr 1
    abel
  have hxstar_mem : xStar ∈ Metric.closedBall xStar delta := Metric.mem_closedBall_self hdelta.le
  have hx_neg_e : x + (-e) ∈ Metric.closedBall xStar delta := by
    have heq : x + (-e) = xStar := by
      dsimp only [e]
      abel
    rwa [heq]
  have htay0 := taylor_remainder_bound_of_lipschitzOn_fderiv (convex_closedBall xStar delta)
    hx hx_neg_e hdiff hlip
  have htay : ‖F x - F xStar - fderiv ℝ F x e‖ ≤ (1 / 2 : ℝ) * (L : ℝ) * ‖e‖ ^ 2 := by
    have heq1 : x + (-e) = xStar := by
      dsimp only [e]
      abel
    have heq2 : F xStar - F x - fderiv ℝ F x (-e) = -(F x - F xStar - fderiv ℝ F x e) := by
      rw [map_neg]
      abel
    rw [heq1, heq2, norm_neg, norm_neg] at htay0
    exact htay0
  have hw_ge := shiftedNegJacobian_norm_ge hm hmu_pos.le w
  have hdt_frac_nonneg : 0 ≤ dt / (1 + dt) := div_nonneg hdt.le h1dt.le
  rw [hw_eq, norm_smul, Real.norm_of_nonneg hdt_frac_nonneg] at hw_ge
  have hrhs_le : ‖F x - F xStar - fderiv ℝ F x e + mu • e‖ ≤
      (mu + (1 / 2 : ℝ) * (L : ℝ) * ‖e‖) * ‖e‖ := by
    calc
      ‖F x - F xStar - fderiv ℝ F x e + mu • e‖
          ≤ ‖F x - F xStar - fderiv ℝ F x e‖ + ‖mu • e‖ := norm_add_le _ _
      _ = ‖F x - F xStar - fderiv ℝ F x e‖ + mu * ‖e‖ := by
        rw [norm_smul, Real.norm_of_nonneg hmu_pos.le]
      _ ≤ (1 / 2 : ℝ) * (L : ℝ) * ‖e‖ ^ 2 + mu * ‖e‖ := by linarith
      _ = (mu + (1 / 2 : ℝ) * (L : ℝ) * ‖e‖) * ‖e‖ := by ring
  have hm_mu_pos : 0 < m - mu := sub_pos.mpr hmu
  have hw_norm : ‖w‖ ≤
      ((dt / (1 + dt)) * ((mu + (1 / 2 : ℝ) * (L : ℝ) * ‖e‖) * ‖e‖)) / (m - mu) := by
    refine (le_div_iff₀' hm_mu_pos).mpr ?_
    exact hw_ge.trans (mul_le_mul_of_nonneg_left hrhs_le hdt_frac_nonneg)
  have hdecomp : (x + s) - xStar = (1 / (1 + dt)) • e + w := by
    have hcoeff : (1 : ℝ) / (1 + dt) + dt / (1 + dt) = 1 := by
      field_simp [h1dt.ne']
    calc
      (x + s) - xStar = e + s := by
        dsimp only [e]
        abel
      _ = ((1 : ℝ) / (1 + dt) + dt / (1 + dt)) • e + s := by rw [hcoeff, one_smul]
      _ = (1 / (1 + dt)) • e + w := by
        rw [add_smul]
        dsimp only [w]
        abel
  rw [hdecomp]
  calc
    ‖(1 / (1 + dt)) • e + w‖ ≤ ‖(1 / (1 + dt)) • e‖ + ‖w‖ := norm_add_le _ _
    _ = (1 / (1 + dt)) * ‖e‖ + ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr h1dt.le)]
    _ ≤ (1 / (1 + dt)) * ‖e‖ +
        ((dt / (1 + dt)) * ((mu + (1 / 2 : ℝ) * (L : ℝ) * ‖e‖) * ‖e‖)) / (m - mu) := by
      linarith
    _ = ((1 + ((mu + (1 / 2 : ℝ) * (L : ℝ) * ‖e‖) / (m - mu)) * dt) / (1 + dt)) * ‖e‖ := by
      field_simp [h1dt.ne', hm_mu_pos.ne']

/-- Monotonicity of `t ↦ (1 + α t) / (1 + t)` for `α ≤ 1` and `0 < δ ≤ t`. -/
private theorem rational_contraction_antitone {alpha deltaDt t : ℝ}
    (halpha1 : alpha ≤ 1) (hdelta : 0 < deltaDt) (ht : deltaDt ≤ t) :
    (1 + alpha * t) / (1 + t) ≤ (1 + alpha * deltaDt) / (1 + deltaDt) := by
  have h1 : 0 < 1 + deltaDt := by linarith
  have h2 : 0 < 1 + t := by linarith
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

/-- If `F(x) = 0` inside `closedBall x* δ` and `(L : ℝ) * ‖x - x*‖ ≤ m - 2 c_ε`, then `x = x*`. -/
private theorem eq_root_of_F_eq_zero_in_ball [CompleteSpace E]
    {F : E → E} {xStar x : E} {delta m cEps : ℝ} {L : NNReal}
    (hroot : F xStar = 0) (hdelta : 0 < delta) (hx : x ∈ Metric.closedBall xStar delta)
    (hdiff : ∀ z ∈ Metric.closedBall xStar delta, DifferentiableAt ℝ F z)
    (hlip : LipschitzOnWith L (fderiv ℝ F) (Metric.closedBall xStar delta))
    (hm : ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖) (hm_pos : 0 < m) (hcEps : 0 < cEps)
    (hsmall : (L : ℝ) * ‖x - xStar‖ ≤ m - 2 * cEps) (hFx : F x = 0) :
    x = xStar := by
  set e := x - xStar
  have hxstar_mem : xStar ∈ Metric.closedBall xStar delta := Metric.mem_closedBall_self hdelta.le
  have hx_neg_e : x + (-e) ∈ Metric.closedBall xStar delta := by
    have heq : x + (-e) = xStar := by
      dsimp only [e]
      abel
    rwa [heq]
  have htay0 := taylor_remainder_bound_of_lipschitzOn_fderiv (convex_closedBall xStar delta)
    hx hx_neg_e hdiff hlip
  have hfd_bound : ‖fderiv ℝ F x e‖ ≤ (1 / 2 : ℝ) * (L : ℝ) * ‖e‖ ^ 2 := by
    have heq1 : x + (-e) = xStar := by
      dsimp only [e]
      abel
    have heq2 : F xStar - F x - fderiv ℝ F x (-e) = fderiv ℝ F x e := by
      rw [hroot, hFx, map_neg]
      abel
    rw [heq1, heq2, norm_neg] at htay0
    exact htay0
  have hme := hm e
  have hquad : m * ‖e‖ ≤ (1 / 2 : ℝ) * (m - 2 * cEps) * ‖e‖ := by
    calc
      m * ‖e‖ ≤ ‖fderiv ℝ F x e‖ := hme
      _ ≤ (1 / 2 : ℝ) * ((L : ℝ) * ‖e‖) * ‖e‖ := by linarith
      _ ≤ (1 / 2 : ℝ) * (m - 2 * cEps) * ‖e‖ := by
        gcongr
  have he0 : ‖e‖ ≤ 0 := by nlinarith [norm_nonneg e]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he0)

/-- Theorem  (`\eqref{INJACUPB}`–`\eqref{EK1VSEK}`): local invariance, linear
contraction, divergence `Δt_k → ∞`, and local superlinear convergence of Algorithm CNMTr in a
neighborhood `B_r(x*)` of a nonsingular root `x*`. -/
theorem cnmtrSeq_local_superlinear_convergence [FiniteDimensional ℝ E]
    (F : E → E) (sched : TrustRegionSchedule) (xStar : E) {delta m : ℝ} {L : NNReal}
    (hroot : F xStar = 0)
    (hdelta : 0 < delta)
    (hdiff : ∀ x ∈ Metric.closedBall xStar delta, DifferentiableAt ℝ F x)
    (hlip : LipschitzOnWith L (fderiv ℝ F) (Metric.closedBall xStar delta))
    (hm : ∀ x ∈ Metric.closedBall xStar delta, ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖)
    (hcEps : sched.cEps < m / 2) :
    ∃ r > 0, r ≤ delta ∧
      ∀ x₀ ∈ Metric.closedBall xStar r,
        let x : ℕ → E := fun k ↦ (cnmtrSeq F sched x₀ k).point
        let dt : ℕ → ℝ := fun k ↦ (cnmtrSeq F sched x₀ k).stepSize
        (∀ k : ℕ, x k ∈ Metric.closedBall xStar r) ∧
        (∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖) ∧
        (∃ q ∈ Set.Ioo (0 : ℝ) 1,
          (∀ k : ℕ, ‖x k + (cnmtrSeq F sched x₀ k).trialStep F sched - xStar‖ ≤
            q * ‖x k - xStar‖) ∧
          (∃ K : ℕ, ∀ k ≥ K, ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖)) ∧
        Filter.Tendsto x Filter.atTop (nhds xStar) ∧
        ((∀ k : ℕ, F (x k) ≠ 0) → Filter.Tendsto dt Filter.atTop Filter.atTop) ∧
        (∀ eps > 0, ∃ K : ℕ, ∀ k ≥ K, ‖x (k + 1) - xStar‖ ≤ eps * ‖x k - xStar‖) ∧
        ((∀ᶠ k in Filter.atTop, x k ≠ xStar) →
          Filter.Tendsto (fun k : ℕ ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖)
            Filter.atTop (nhds 0)) := by
  have hm_pos : 0 < m := by linarith [sched.cEps_pos]
  have hm2_pos : 0 < m - 2 * sched.cEps := by linarith [sched.cEps_pos]
  have hm1_pos : 0 < m - sched.cEps := by linarith [sched.cEps_pos]
  set r := if (L : ℝ) = 0 then delta else min delta ((m - 2 * sched.cEps) / (L : ℝ))
  have hr_pos : 0 < r := by
    dsimp only [r]
    split_ifs with hL0
    · exact hdelta
    · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg (Ne.symm hL0)
      exact lt_min hdelta (div_pos hm2_pos hL_pos)
  have hr_le_delta : r ≤ delta := by
    dsimp only [r]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hLr_le : (L : ℝ) * r ≤ m - 2 * sched.cEps := by
    dsimp only [r]
    split_ifs with hL0
    · rw [hL0, zero_mul]
      exact hm2_pos.le
    · have hL_pos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg (Ne.symm hL0)
      have hmin : min delta ((m - 2 * sched.cEps) / (L : ℝ)) ≤ (m - 2 * sched.cEps) / (L : ℝ) :=
        min_le_right _ _
      calc
        (L : ℝ) * min delta ((m - 2 * sched.cEps) / (L : ℝ))
            ≤ (L : ℝ) * ((m - 2 * sched.cEps) / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hmin hL_pos.le
        _ = m - 2 * sched.cEps := mul_div_cancel₀ _ hL_pos.ne'
  refine ⟨r, hr_pos, hr_le_delta, fun x₀ hx₀ ↦ ?_⟩
  set alpha := m / (2 * (m - sched.cEps))
  have halpha_pos : 0 < alpha :=
    div_pos hm_pos (mul_pos (by norm_num) hm1_pos)
  have halpha_lt_one : alpha < 1 := by
    dsimp only [alpha]
    rw [div_lt_one (mul_pos (by norm_num) hm1_pos)]
    linarith [sched.cEps_pos]
  have hstep_contract : ∀ (z w : E) (mu0 dt0 : ℝ),
      z ∈ Metric.closedBall xStar r → 0 < mu0 → mu0 ≤ sched.cEps → 0 < dt0 →
      shiftedNegJacobian F z mu0 w = (dt0 / (1 + dt0)) • F z →
      ‖(z + w) - xStar‖ ≤ ((1 + alpha * dt0) / (1 + dt0)) * ‖z - xStar‖ ∧
        z + w ∈ Metric.closedBall xStar r := by
    intro z w mu0 dt0 hz hmu0 hmu_le hdt0 hw
    have hz_delta : z ∈ Metric.closedBall xStar delta :=
      Metric.closedBall_subset_closedBall hr_le_delta hz
    have herr := local_trial_error_bound hroot hdelta hz_delta hdiff hlip (hm z hz_delta)
      hmu0 (hmu_le.trans_lt (by linarith [sched.cEps_pos])) hdt0 hw
    have hz_norm : ‖z - xStar‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hLz : (L : ℝ) * ‖z - xStar‖ ≤ m - 2 * sched.cEps :=
      (mul_le_mul_of_nonneg_left hz_norm L.coe_nonneg).trans hLr_le
    have hcoef_le : (mu0 + (1 / 2 : ℝ) * (L : ℝ) * ‖z - xStar‖) / (m - mu0) ≤ alpha := by
      have hm_mu_pos : 0 < m - mu0 := by linarith [sched.cEps_pos]
      have hnum : mu0 + (1 / 2 : ℝ) * (L : ℝ) * ‖z - xStar‖ ≤ m / 2 := by linarith
      have hinv : 1 / (m - mu0) ≤ 1 / (m - sched.cEps) :=
        one_div_le_one_div_of_le hm1_pos (sub_le_sub_left hmu_le m)
      calc
        (mu0 + (1 / 2 : ℝ) * (L : ℝ) * ‖z - xStar‖) / (m - mu0)
            = (mu0 + (1 / 2 : ℝ) * (L : ℝ) * ‖z - xStar‖) * (1 / (m - mu0)) :=
              div_eq_mul_one_div _ _
        _ ≤ (m / 2) * (1 / (m - sched.cEps)) :=
          mul_le_mul hnum hinv (one_div_nonneg.mpr hm_mu_pos.le) (by positivity)
        _ = alpha := by
          dsimp only [alpha]
          field_simp [hm1_pos.ne']
    have h1dt0 : 0 < 1 + dt0 := by linarith
    have hmul_le : ((1 + ((mu0 + (1 / 2 : ℝ) * (L : ℝ) * ‖z - xStar‖) / (m - mu0)) * dt0) /
        (1 + dt0)) * ‖z - xStar‖ ≤ ((1 + alpha * dt0) / (1 + dt0)) * ‖z - xStar‖ := by
      gcongr
    have hbound := herr.trans hmul_le
    have hfac_lt : (1 + alpha * dt0) / (1 + dt0) ≤ 1 := by
      rw [div_le_one h1dt0]
      nlinarith
    have hmem : z + w ∈ Metric.closedBall xStar r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc
        ‖z + w - xStar‖ ≤ ((1 + alpha * dt0) / (1 + dt0)) * ‖z - xStar‖ := hbound
        _ ≤ 1 * ‖z - xStar‖ := mul_le_mul_of_nonneg_right hfac_lt (norm_nonneg _)
        _ = ‖z - xStar‖ := one_mul _
        _ ≤ r := hz_norm
    exact ⟨hbound, hmem⟩
  have hinv_prefix : ∀ n : ℕ, ∀ j ≤ n,
      (cnmtrSeq F sched x₀ j).point ∈ Metric.closedBall xStar r := by
    intro n
    induction n with
    | zero =>
      intro j hj
      rw [Nat.le_zero.mp hj]
      exact hx₀
    | succ n ih =>
      intro j hj
      rcases Nat.of_le_succ hj with hjn | rfl
      · exact ih j hjn
      · have hbij_le : ∀ i ≤ n, ∀ mu : ℝ, 0 < mu → mu ≤ sched.cEps →
            Function.Bijective (shiftedNegJacobian F (cnmtrSeq F sched x₀ i).point mu) := by
          intro i hi mu hmu0 hmu_le
          have hxi := Metric.closedBall_subset_closedBall hr_le_delta (ih i hi)
          exact shiftedNegJacobian_bijective (hm _ hxi) hmu0.le
            (hmu_le.trans_lt (by linarith [sched.cEps_pos]))
        have hpred := cnmtrSeq_predictor_eq F sched x₀ n hbij_le
        have hs := (cnmtrSeq F sched x₀ n).shiftedNegJacobian_trialStep F sched hpred
        have hmu := cnmtrSeq_currentMu_pos_and_le F sched x₀ n
        have hdt := cnmtrSeq_stepSize_pos F sched x₀ n
        have htrial := (hstep_contract _ _ _ _ (ih n le_rfl) hmu.1 hmu.2 hdt hs).2
        by_cases hacc : sched.etaA ≤ trustRegionRatio F (cnmtrSeq F sched x₀ n).point
            ((cnmtrSeq F sched x₀ n).trialStep F sched)
        · rw [cnmtrSeq_succ, (cnmtrStep_point_of_accepted F sched hacc).1]
          exact htrial
        · rw [cnmtrSeq_succ, (cnmtrStep_point_of_rejected F sched hacc).1]
          exact ih n le_rfl
  have hx_ball : ∀ k : ℕ, (cnmtrSeq F sched x₀ k).point ∈ Metric.closedBall xStar r :=
    fun k ↦ hinv_prefix k k le_rfl
  have hbij_all : ∀ k : ℕ, ∀ mu : ℝ, 0 < mu → mu ≤ sched.cEps →
      Function.Bijective (shiftedNegJacobian F (cnmtrSeq F sched x₀ k).point mu) := by
    intro k mu hmu0 hmu_le
    have hxk := Metric.closedBall_subset_closedBall hr_le_delta (hx_ball k)
    exact shiftedNegJacobian_bijective (hm _ hxk) hmu0.le
      (hmu_le.trans_lt (by linarith [sched.cEps_pos]))
  have hstep_all : ∀ k : ℕ,
      ‖(cnmtrSeq F sched x₀ k).point + (cnmtrSeq F sched x₀ k).trialStep F sched - xStar‖ ≤
        ((1 + alpha * (cnmtrSeq F sched x₀ k).stepSize) /
          (1 + (cnmtrSeq F sched x₀ k).stepSize)) *
          ‖(cnmtrSeq F sched x₀ k).point - xStar‖ ∧
      (cnmtrSeq F sched x₀ k).point + (cnmtrSeq F sched x₀ k).trialStep F sched ∈
        Metric.closedBall xStar r := by
    intro k
    have hpred := cnmtrSeq_predictor_eq F sched x₀ k (fun j _ mu h1 h2 ↦ hbij_all j mu h1 h2)
    have hs := (cnmtrSeq F sched x₀ k).shiftedNegJacobian_trialStep F sched hpred
    have hmu := cnmtrSeq_currentMu_pos_and_le F sched x₀ k
    have hdt := cnmtrSeq_stepSize_pos F sched x₀ k
    exact hstep_contract _ _ _ _ (hx_ball k) hmu.1 hmu.2 hdt hs
  have hx_mono : ∀ k : ℕ,
      ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ ≤
        ‖(cnmtrSeq F sched x₀ k).point - xStar‖ := by
    intro k
    have hfac_lt : (1 + alpha * (cnmtrSeq F sched x₀ k).stepSize) /
        (1 + (cnmtrSeq F sched x₀ k).stepSize) ≤ 1 := by
      rw [div_le_one (by linarith [cnmtrSeq_stepSize_pos F sched x₀ k])]
      nlinarith [cnmtrSeq_stepSize_pos F sched x₀ k]
    by_cases hacc : sched.etaA ≤ trustRegionRatio F (cnmtrSeq F sched x₀ k).point
        ((cnmtrSeq F sched x₀ k).trialStep F sched)
    · rw [cnmtrSeq_succ, (cnmtrStep_point_of_accepted F sched hacc).1]
      exact (hstep_all k).1.trans (mul_le_of_le_one_left (norm_nonneg _) hfac_lt)
    · rw [cnmtrSeq_succ, (cnmtrStep_point_of_rejected F sched hacc).1]
  by_cases hzero : ∃ k₀ : ℕ, F (cnmtrSeq F sched x₀ k₀).point = 0
  · obtain ⟨k₀, hk₀⟩ := hzero
    have hxk₀ : (cnmtrSeq F sched x₀ k₀).point = xStar := by
      have hmem_delta := Metric.closedBall_subset_closedBall hr_le_delta (hx_ball k₀)
      have hnorm_le : ‖(cnmtrSeq F sched x₀ k₀).point - xStar‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx_ball k₀
      have hsmall : (L : ℝ) * ‖(cnmtrSeq F sched x₀ k₀).point - xStar‖ ≤ m - 2 * sched.cEps :=
        (mul_le_mul_of_nonneg_left hnorm_le L.coe_nonneg).trans hLr_le
      exact eq_root_of_F_eq_zero_in_ball hroot hdelta hmem_delta hdiff hlip
        (hm _ hmem_delta) hm_pos sched.cEps_pos hsmall hk₀
    have hxk_eq : ∀ k ≥ k₀, (cnmtrSeq F sched x₀ k).point = xStar := by
      intro k hk
      have hle : ‖(cnmtrSeq F sched x₀ k).point - xStar‖ ≤
          ‖(cnmtrSeq F sched x₀ k₀).point - xStar‖ := by
        induction hk with
        | refl => exact le_rfl
        | step hk ih => exact (hx_mono _).trans ih
      rw [hxk₀, sub_self, norm_zero] at hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    set dtMin := (Finset.range (k₀ + 1)).inf' Finset.nonempty_range_add_one
      (fun j ↦ (cnmtrSeq F sched x₀ j).stepSize)
    have hdtMin_pos : 0 < dtMin :=
      (Finset.lt_inf'_iff Finset.nonempty_range_add_one).mpr
        (fun j _ ↦ cnmtrSeq_stepSize_pos F sched x₀ j)
    set q := (1 + alpha * dtMin) / (1 + dtMin)
    have hq_pos : 0 < q := div_pos (by positivity) (by linarith)
    have hq_lt_one : q < 1 := by
      dsimp only [q]
      rw [div_lt_one (by linarith)]
      nlinarith
    refine ⟨hx_ball, hx_mono, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨q, ⟨hq_pos, hq_lt_one⟩, fun k ↦ ?_, ⟨k₀, fun k hk ↦ ?_⟩⟩
      · by_cases hle_k₀ : k ≤ k₀
        · have hdt_ge : dtMin ≤ (cnmtrSeq F sched x₀ k).stepSize :=
            Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hle_k₀))
          have hanti := rational_contraction_antitone halpha_lt_one.le hdtMin_pos hdt_ge
          exact (hstep_all k).1.trans (mul_le_mul_of_nonneg_right hanti (norm_nonneg _))
        · push Not at hle_k₀
          have hxk_star := hxk_eq k hle_k₀.le
          have hs_zero : (cnmtrSeq F sched x₀ k).trialStep F sched = 0 := by
            have hpred := cnmtrSeq_predictor_eq F sched x₀ k
              (fun j _ mu h1 h2 ↦ hbij_all j mu h1 h2)
            have hs := (cnmtrSeq F sched x₀ k).shiftedNegJacobian_trialStep F sched hpred
            rw [hxk_star, hroot, smul_zero] at hs
            have hmu := cnmtrSeq_currentMu_pos_and_le F sched x₀ k
            exact shiftedNegJacobian_injective (hm _ (Metric.mem_closedBall_self hdelta.le))
              hmu.1.le (hmu.2.trans_lt (by linarith [sched.cEps_pos]))
              (by simpa [hxk_star] using hs)
          simp only [hxk_star, hs_zero, add_zero, sub_self, norm_zero, mul_zero, le_rfl]
      · simp only [hxk_eq (k + 1) (Nat.le_succ_of_le hk), hxk_eq k hk, sub_self, norm_zero,
          mul_zero, le_rfl]
    · have hev : (fun k : ℕ ↦ (cnmtrSeq F sched x₀ k).point) =ᶠ[Filter.atTop] fun _ ↦ xStar := by
        filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
        exact hxk_eq k hk
      exact tendsto_const_nhds.congr' hev.symm
    · intro hne
      exact absurd hk₀ (hne k₀)
    · intro eps _
      refine ⟨k₀, fun k hk ↦ ?_⟩
      simp only [hxk_eq (k + 1) (Nat.le_succ_of_le hk), hxk_eq k hk, sub_self, norm_zero,
        mul_zero, le_rfl]
    · intro hne_ev
      exfalso
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hne_ev
      exact hN (max N k₀) (le_max_left _ _) (hxk_eq (max N k₀) (le_max_right _ _))
  · push Not at hzero
    obtain ⟨deltaDt, hdeltaDt, hdt_bound⟩ :=
      cnmtrSeq_stepSize_lower_bound_on_convex F sched x₀ (convex_closedBall xStar delta)
        (fun k ↦ Metric.closedBall_subset_closedBall hr_le_delta (hx_ball k))
        (fun k ↦ Metric.closedBall_subset_closedBall hr_le_delta (hstep_all k).2)
        hdiff hlip
        (fun k y ↦ hm _ (Metric.closedBall_subset_closedBall hr_le_delta (hx_ball k)) y)
        hcEps hbij_all hzero
    set q := (1 + alpha * deltaDt) / (1 + deltaDt)
    have hq_pos : 0 < q := div_pos (by positivity) (by linarith)
    have hq_lt_one : q < 1 := by
      dsimp only [q]
      rw [div_lt_one (by linarith)]
      nlinarith
    have htrial_q : ∀ k : ℕ,
        ‖(cnmtrSeq F sched x₀ k).point + (cnmtrSeq F sched x₀ k).trialStep F sched - xStar‖ ≤
          q * ‖(cnmtrSeq F sched x₀ k).point - xStar‖ := by
      intro k
      have hanti := rational_contraction_antitone halpha_lt_one.le hdeltaDt (hdt_bound k)
      exact (hstep_all k).1.trans (mul_le_mul_of_nonneg_right hanti (norm_nonneg _))
    let accCount : ℕ → ℕ := fun k ↦
      ((Finset.range k).filter (fun j ↦ (cnmtrSeq F sched x₀ (j + 1)).accepted)).card
    have herr_pow : ∀ k : ℕ,
        ‖(cnmtrSeq F sched x₀ k).point - xStar‖ ≤ q ^ (accCount k) * ‖x₀ - xStar‖ := by
      intro k
      induction k with
      | zero =>
        simp only [cnmtrSeq_zero, cnmtrInit_point, accCount, Finset.range_zero,
          Finset.filter_empty, Finset.card_empty, pow_zero, one_mul, le_rfl]
      | succ k ih =>
        by_cases hacc_flag : (cnmtrSeq F sched x₀ (k + 1)).accepted = true
        · have hnot_rej : sched.etaA ≤ trustRegionRatio F (cnmtrSeq F sched x₀ k).point
              ((cnmtrSeq F sched x₀ k).trialStep F sched) := by
            by_contra hlt
            have hfalse := (cnmtrStep_point_of_rejected F sched hlt).2
            rw [← cnmtrSeq_succ, hacc_flag] at hfalse
            cases hfalse
          have hx_next : (cnmtrSeq F sched x₀ (k + 1)).point =
              (cnmtrSeq F sched x₀ k).point + (cnmtrSeq F sched x₀ k).trialStep F sched := by
            rw [cnmtrSeq_succ]
            exact (cnmtrStep_point_of_accepted F sched hnot_rej).1
          have hcnt : accCount (k + 1) = accCount k + 1 := by
            dsimp only [accCount]
            have hnotMem : k ∉ (Finset.range k).filter
                (fun j ↦ (cnmtrSeq F sched x₀ (j + 1)).accepted) :=
              fun h ↦ Nat.lt_irrefl k (Finset.mem_range.mp (Finset.mem_of_mem_filter k h))
            rw [Finset.range_add_one, Finset.filter_insert,
              ite_eq_left_iff.mpr (fun h ↦ absurd hacc_flag h),
              Finset.card_insert_of_notMem hnotMem]
          rw [hx_next, hcnt, pow_succ']
          calc
            ‖(cnmtrSeq F sched x₀ k).point + (cnmtrSeq F sched x₀ k).trialStep F sched - xStar‖
                ≤ q * ‖(cnmtrSeq F sched x₀ k).point - xStar‖ := htrial_q k
            _ ≤ q * (q ^ accCount k * ‖x₀ - xStar‖) :=
                mul_le_mul_of_nonneg_left ih hq_pos.le
            _ = q * q ^ accCount k * ‖x₀ - xStar‖ := by ring
        · have hfalse : (cnmtrSeq F sched x₀ (k + 1)).accepted = false :=
            Bool.eq_false_iff.mpr hacc_flag
          have hnot_acc : ¬ sched.etaA ≤ trustRegionRatio F (cnmtrSeq F sched x₀ k).point
              ((cnmtrSeq F sched x₀ k).trialStep F sched) := by
            intro hle
            have htrue := (cnmtrStep_point_of_accepted F sched hle).2
            rw [← cnmtrSeq_succ, hfalse] at htrue
            cases htrue
          have hx_next : (cnmtrSeq F sched x₀ (k + 1)).point = (cnmtrSeq F sched x₀ k).point := by
            rw [cnmtrSeq_succ]
            exact (cnmtrStep_point_of_rejected F sched hnot_acc).1
          have hcnt : accCount (k + 1) = accCount k := by
            dsimp only [accCount]
            rw [Finset.range_add_one, Finset.filter_insert,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hacc_flag)]
          rw [hx_next, hcnt]
          exact ih
    have hacc_mono : Monotone accCount := by
      intro a b hab
      dsimp only [accCount]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
    have hacc_tendsto : Filter.Tendsto accCount Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      induction M with
      | zero => exact ⟨0, fun k _ ↦ Nat.zero_le _⟩
      | succ M ih =>
        obtain ⟨N₀, hN₀⟩ := ih
        obtain ⟨j, hjN₀, hacc_j⟩ := cnmtrSeq_frequently_accepted hdeltaDt hdt_bound N₀
        refine ⟨j + 1, fun k hk ↦ ?_⟩
        have hstep_cnt : accCount j + 1 ≤ accCount (j + 1) := by
          dsimp only [accCount]
          have hnotMem : j ∉ (Finset.range j).filter
              (fun i ↦ (cnmtrSeq F sched x₀ (i + 1)).accepted) :=
            fun h ↦ Nat.lt_irrefl j (Finset.mem_range.mp (Finset.mem_of_mem_filter j h))
          rw [Finset.range_add_one, Finset.filter_insert,
            ite_eq_left_iff.mpr (fun h ↦ absurd hacc_j h),
            Finset.card_insert_of_notMem hnotMem]
        exact (Nat.succ_le_succ (hN₀ j hjN₀)).trans (hstep_cnt.trans (hacc_mono hk))
    have hnorm_tendsto :
        Filter.Tendsto (fun k : ℕ ↦ ‖(cnmtrSeq F sched x₀ k).point - xStar‖)
          Filter.atTop (nhds 0) := by
      have hpow_tendsto :
          Filter.Tendsto (fun k : ℕ ↦ q ^ (accCount k) * ‖x₀ - xStar‖)
            Filter.atTop (nhds 0) := by
        simpa using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt_one).comp hacc_tendsto).mul_const
            ‖x₀ - xStar‖
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_tendsto
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall herr_pow)
    have hx_tendsto :
        Filter.Tendsto (fun k : ℕ ↦ (cnmtrSeq F sched x₀ k).point)
          Filter.atTop (nhds xStar) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto
    have hF_cont : ContinuousAt F xStar :=
      (hdiff xStar (Metric.mem_closedBall_self hdelta.le)).continuousAt
    have hF_norm_tendsto :
        Filter.Tendsto (fun k : ℕ ↦ ‖F (cnmtrSeq F sched x₀ k).point‖)
          Filter.atTop (nhds 0) := by
      have hF_tendsto :
          Filter.Tendsto (fun k : ℕ ↦ F (cnmtrSeq F sched x₀ k).point)
            Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, hroot] using hF_cont.tendsto.comp hx_tendsto
      simpa using hF_tendsto.norm
    have hcoef_F_tendsto :
        Filter.Tendsto
          (fun k : ℕ ↦ ((L : ℝ) / (2 * (m - 2 * sched.cEps) ^ 2)) *
            ‖F (cnmtrSeq F sched x₀ k).point‖)
          Filter.atTop (nhds 0) := by
      simpa using hF_norm_tendsto.const_mul ((L : ℝ) / (2 * (m - 2 * sched.cEps) ^ 2))
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
      (hcoef_F_tendsto.eventually (gt_mem_nhds sched.eta1_pos))
    have htail_eta1 : ∀ k ≥ K₁,
        |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
          ((cnmtrSeq F sched x₀ k).trialStep F sched)| ≤ sched.eta1 := by
      intro k hk
      have hmu := cnmtrSeq_currentMu_pos_and_le F sched x₀ k
      have hpred := cnmtrSeq_predictor_eq F sched x₀ k (fun j _ mu h1 h2 ↦ hbij_all j mu h1 h2)
      have hs := (cnmtrSeq F sched x₀ k).shiftedNegJacobian_trialStep F sched hpred
      have hdt := cnmtrSeq_stepSize_pos F sched x₀ k
      have hr := abs_one_sub_trustRegionRatio_bound (convex_closedBall xStar delta)
        (Metric.closedBall_subset_closedBall hr_le_delta (hx_ball k))
        (Metric.closedBall_subset_closedBall hr_le_delta (hstep_all k).2)
        hdiff hlip (hm _ (Metric.closedBall_subset_closedBall hr_le_delta (hx_ball k)))
        hmu.1 hmu.2 hcEps hdt (hzero k) hs
      have hfrac_le_one : (cnmtrSeq F sched x₀ k).stepSize /
          (1 + (cnmtrSeq F sched x₀ k).stepSize) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hcoef_nonneg : 0 ≤ (L : ℝ) / (2 * (m - 2 * sched.cEps) ^ 2) :=
        div_nonneg L.coe_nonneg (by positivity)
      calc
        |1 - trustRegionRatio F (cnmtrSeq F sched x₀ k).point
            ((cnmtrSeq F sched x₀ k).trialStep F sched)|
            ≤ ((L : ℝ) / (2 * (m - 2 * sched.cEps) ^ 2)) *
                ((cnmtrSeq F sched x₀ k).stepSize /
                  (1 + (cnmtrSeq F sched x₀ k).stepSize)) *
                ‖F (cnmtrSeq F sched x₀ k).point‖ := hr
        _ ≤ ((L : ℝ) / (2 * (m - 2 * sched.cEps) ^ 2)) * 1 *
              ‖F (cnmtrSeq F sched x₀ k).point‖ := by
          gcongr
        _ = ((L : ℝ) / (2 * (m - 2 * sched.cEps) ^ 2)) *
              ‖F (cnmtrSeq F sched x₀ k).point‖ := by ring
        _ ≤ sched.eta1 := (hK₁ k hk).le
    have htail_acc : ∀ k ≥ K₁,
        (cnmtrSeq F sched x₀ (k + 1)).accepted = true ∧
        (cnmtrSeq F sched x₀ (k + 1)).point =
          (cnmtrSeq F sched x₀ k).point + (cnmtrSeq F sched x₀ k).trialStep F sched ∧
        (cnmtrSeq F sched x₀ (k + 1)).stepSize =
          sched.gamma1 * (cnmtrSeq F sched x₀ k).stepSize := by
      intro k hk
      have h1 := htail_eta1 k hk
      have hrho_ge : sched.etaA ≤ trustRegionRatio F (cnmtrSeq F sched x₀ k).point
          ((cnmtrSeq F sched x₀ k).trialStep F sched) := by
        have habs := abs_sub_le_iff.mp h1
        linarith [sched.eta1_lt_eta2, sched.etaA_le_one_sub_eta2]
      rw [cnmtrSeq_succ, cnmtrStep_stepSize, updateStepSize_of_le_eta1 h1]
      have hp := cnmtrStep_point_of_accepted F sched hrho_ge
      exact ⟨hp.2, hp.1, rfl⟩
    have hdt_atTop :
        Filter.Tendsto (fun k : ℕ ↦ (cnmtrSeq F sched x₀ k).stepSize)
          Filter.atTop Filter.atTop := by
      rw [← Filter.tendsto_add_atTop_iff_nat K₁]
      have hpow : ∀ n : ℕ,
          (cnmtrSeq F sched x₀ (n + K₁)).stepSize =
            sched.gamma1 ^ n * (cnmtrSeq F sched x₀ K₁).stepSize := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.succ_add, (htail_acc (n + K₁) (Nat.le_add_left K₁ n)).2.2, ih, pow_succ']
          ring
      simp_rw [hpow]
      exact (tendsto_pow_atTop_atTop_of_one_lt sched.gamma1_gt_one).atTop_mul_const
        (cnmtrSeq_stepSize_pos F sched x₀ K₁)
    have hinv_dt_tendsto :
        Filter.Tendsto (fun k : ℕ ↦ ((cnmtrSeq F sched x₀ k).stepSize)⁻¹)
          Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hdt_atTop
    obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp
      (hinv_dt_tendsto.eventually (gt_mem_nhds sched.cEps_pos))
    set K₃ := max (K₁ + 1) K₂
    let etaSeq : ℕ → ℝ := fun k ↦
      (1 + ((((cnmtrSeq F sched x₀ k).stepSize)⁻¹ +
        (1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖) /
        (m - ((cnmtrSeq F sched x₀ k).stepSize)⁻¹)) * (cnmtrSeq F sched x₀ k).stepSize) /
      (1 + (cnmtrSeq F sched x₀ k).stepSize)
    have hetaSeq_bound : ∀ k ≥ K₃,
        ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ ≤
          etaSeq k * ‖(cnmtrSeq F sched x₀ k).point - xStar‖ := by
      intro k hk
      have hk1 : K₁ + 1 ≤ k := (le_max_left _ _).trans hk
      have hk2 : K₂ ≤ k := (le_max_right _ _).trans hk
      have hk_ge_K₁ : K₁ ≤ k := (Nat.le_succ K₁).trans hk1
      have hacc_k : (cnmtrSeq F sched x₀ k).accepted = true := by
        obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le hk1
        have heq : K₁ + 1 + m₀ = K₁ + m₀ + 1 := by omega
        rw [heq]
        exact (htail_acc (K₁ + m₀) (Nat.le_add_right K₁ m₀)).1
      have hinv_lt : 1 / (cnmtrSeq F sched x₀ k).stepSize < sched.cEps := by
        rw [one_div]
        exact hK₂ k hk2
      have hdt_k := cnmtrSeq_stepSize_pos F sched x₀ k
      have hmu_eq : (cnmtrSeq F sched x₀ k).currentMu sched =
          ((cnmtrSeq F sched x₀ k).stepSize)⁻¹ := by
        rw [ContinuationIterate.currentMu_of_accepted hacc_k,
          regParam_eq_inv_dt_of_inv_lt hdt_k hinv_lt, one_div]
      have hpred := cnmtrSeq_predictor_eq F sched x₀ k (fun j _ mu h1 h2 ↦ hbij_all j mu h1 h2)
      have hs := (cnmtrSeq F sched x₀ k).shiftedNegJacobian_trialStep F sched hpred
      rw [hmu_eq] at hs
      have hmu_inv_pos : 0 < ((cnmtrSeq F sched x₀ k).stepSize)⁻¹ := inv_pos.mpr hdt_k
      have hmu_inv_lt : ((cnmtrSeq F sched x₀ k).stepSize)⁻¹ < m := by
        have hlt_cEps : ((cnmtrSeq F sched x₀ k).stepSize)⁻¹ < sched.cEps := hK₂ k hk2
        linarith [sched.cEps_pos]
      have hxk_delta := Metric.closedBall_subset_closedBall hr_le_delta (hx_ball k)
      have herr := local_trial_error_bound hroot hdelta hxk_delta hdiff hlip (hm _ hxk_delta)
        hmu_inv_pos hmu_inv_lt hdt_k hs
      rw [(htail_acc k hk_ge_K₁).2.1]
      exact herr
    have hetaSeq_tendsto : Filter.Tendsto etaSeq Filter.atTop (nhds 0) := by
      have h1_plus_atTop :
          Filter.Tendsto (fun k : ℕ ↦ 1 + (cnmtrSeq F sched x₀ k).stepSize)
            Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left Filter.atTop 1 hdt_atTop
      have hterm1 :
          Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (1 + (cnmtrSeq F sched x₀ k).stepSize))
            Filter.atTop (nhds 0) := by
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1_plus_atTop
      have hquad_tendsto :
          Filter.Tendsto
            (fun k : ℕ ↦
              ((cnmtrSeq F sched x₀ k).stepSize / (1 + (cnmtrSeq F sched x₀ k).stepSize)) *
                ((1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖))
            Filter.atTop (nhds 0) := by
        have hright :
            Filter.Tendsto
              (fun k : ℕ ↦ (1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖)
              Filter.atTop (nhds 0) := by
          simpa using hnorm_tendsto.const_mul ((1 / 2 : ℝ) * (L : ℝ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
          (Filter.Eventually.of_forall fun k ↦ ?_)
          (Filter.Eventually.of_forall fun k ↦ ?_)
        · have hdt := cnmtrSeq_stepSize_pos F sched x₀ k
          exact mul_nonneg (div_nonneg hdt.le (by linarith)) (by positivity)
        · have hdt := cnmtrSeq_stepSize_pos F sched x₀ k
          have hfrac_le : (cnmtrSeq F sched x₀ k).stepSize /
              (1 + (cnmtrSeq F sched x₀ k).stepSize) ≤ 1 := by
            rw [div_le_one (by linarith)]
            linarith
          exact mul_le_of_le_one_left (by positivity) hfrac_le
      have hden_tendsto :
          Filter.Tendsto (fun k : ℕ ↦ m - ((cnmtrSeq F sched x₀ k).stepSize)⁻¹)
            Filter.atTop (nhds m) := by
        simpa using tendsto_const_nhds.sub hinv_dt_tendsto
      have hnum_tendsto :
          Filter.Tendsto
            (fun k : ℕ ↦
              (1 : ℝ) / (1 + (cnmtrSeq F sched x₀ k).stepSize) +
                ((cnmtrSeq F sched x₀ k).stepSize / (1 + (cnmtrSeq F sched x₀ k).stepSize)) *
                  ((1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖))
            Filter.atTop (nhds 0) := by
        simpa using hterm1.add hquad_tendsto
      have hquot_tendsto :
          Filter.Tendsto
            (fun k : ℕ ↦
              ((1 : ℝ) / (1 + (cnmtrSeq F sched x₀ k).stepSize) +
                ((cnmtrSeq F sched x₀ k).stepSize / (1 + (cnmtrSeq F sched x₀ k).stepSize)) *
                  ((1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖)) /
                (m - ((cnmtrSeq F sched x₀ k).stepSize)⁻¹))
            Filter.atTop (nhds 0) := by
        simpa [Pi.div_def] using hnum_tendsto.div hden_tendsto hm_pos.ne'
      have hsum_tendsto :
          Filter.Tendsto
            (fun k : ℕ ↦
              (1 : ℝ) / (1 + (cnmtrSeq F sched x₀ k).stepSize) +
                ((1 : ℝ) / (1 + (cnmtrSeq F sched x₀ k).stepSize) +
                  ((cnmtrSeq F sched x₀ k).stepSize / (1 + (cnmtrSeq F sched x₀ k).stepSize)) *
                    ((1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖)) /
                  (m - ((cnmtrSeq F sched x₀ k).stepSize)⁻¹))
            Filter.atTop (nhds 0) := by
        simpa using hterm1.add hquot_tendsto
      have hev_eq :
          etaSeq =ᶠ[Filter.atTop]
            fun k : ℕ ↦
              (1 : ℝ) / (1 + (cnmtrSeq F sched x₀ k).stepSize) +
                ((1 : ℝ) / (1 + (cnmtrSeq F sched x₀ k).stepSize) +
                  ((cnmtrSeq F sched x₀ k).stepSize / (1 + (cnmtrSeq F sched x₀ k).stepSize)) *
                    ((1 / 2 : ℝ) * (L : ℝ) * ‖(cnmtrSeq F sched x₀ k).point - xStar‖)) /
                  (m - ((cnmtrSeq F sched x₀ k).stepSize)⁻¹) := by
        filter_upwards [Filter.eventually_ge_atTop K₃] with k hk
        have hk2 : K₂ ≤ k := (le_max_right _ _).trans hk
        have hdt := cnmtrSeq_stepSize_pos F sched x₀ k
        have hinv_lt : ((cnmtrSeq F sched x₀ k).stepSize)⁻¹ < sched.cEps := hK₂ k hk2
        have hden_ne : m - ((cnmtrSeq F sched x₀ k).stepSize)⁻¹ ≠ 0 := by
          linarith [sched.cEps_pos]
        dsimp only [etaSeq]
        field_simp [hdt.ne', (by linarith : 1 + (cnmtrSeq F sched x₀ k).stepSize ≠ 0), hden_ne]
      exact hsum_tendsto.congr' hev_eq.symm
    refine ⟨hx_ball, hx_mono, ?_, hx_tendsto, fun _ ↦ hdt_atTop, ?_, ?_⟩
    · refine ⟨q, ⟨hq_pos, hq_lt_one⟩, htrial_q, ⟨K₁, fun k hk ↦ ?_⟩⟩
      dsimp only
      rw [(htail_acc k hk).2.1]
      exact htrial_q k
    · intro eps heps
      obtain ⟨K₄, hK₄⟩ := Filter.eventually_atTop.mp
        (hetaSeq_tendsto.eventually (gt_mem_nhds heps))
      refine ⟨max K₃ K₄, fun k hk ↦ ?_⟩
      have h1 := hetaSeq_bound k ((le_max_left _ _).trans hk)
      have h2 := (hK₄ k ((le_max_right _ _).trans hk)).le
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    · intro hne_ev
      have hev_le :
          (fun k : ℕ ↦
            ‖(cnmtrSeq F sched x₀ (k + 1)).point - xStar‖ /
              ‖(cnmtrSeq F sched x₀ k).point - xStar‖) ≤ᶠ[Filter.atTop] etaSeq := by
        filter_upwards [Filter.eventually_ge_atTop K₃, hne_ev] with k hk hne_k
        have hpos : 0 < ‖(cnmtrSeq F sched x₀ k).point - xStar‖ :=
          norm_sub_pos_iff.mpr hne_k
        exact (div_le_iff₀ hpos).mpr (hetaSeq_bound k hk)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hetaSeq_tendsto
        (Filter.Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
        hev_le

/-- Theorem 2 expressed via the shared `PaperLib.Optimization.ConvergesQSuperlinearlyTo`
carrier from `PaperLib.Optimization.TrustRegion.ConvergenceRate`. -/
theorem cnmtrSeq_local_convergesQSuperlinearlyTo [FiniteDimensional ℝ E]
    (F : E → E) (sched : TrustRegionSchedule) (xStar : E) {delta m : ℝ} {L : NNReal}
    (hroot : F xStar = 0)
    (hdelta : 0 < delta)
    (hdiff : ∀ x ∈ Metric.closedBall xStar delta, DifferentiableAt ℝ F x)
    (hlip : LipschitzOnWith L (fderiv ℝ F) (Metric.closedBall xStar delta))
    (hm : ∀ x ∈ Metric.closedBall xStar delta, ∀ y : E, m * ‖y‖ ≤ ‖fderiv ℝ F x y‖)
    (hcEps : sched.cEps < m / 2) :
    ∃ r > 0, r ≤ delta ∧
      ∀ x₀ ∈ Metric.closedBall xStar r,
        Optimization.ConvergesQSuperlinearlyTo
          (fun k ↦ (cnmtrSeq F sched x₀ k).point) xStar := by
  obtain ⟨r, hr, hr_le, hmain⟩ :=
    cnmtrSeq_local_superlinear_convergence F sched xStar hroot hdelta hdiff hlip hm hcEps
  refine ⟨r, hr, hr_le, fun x₀ hx₀ ↦ ?_⟩
  rw [Optimization.convergesQSuperlinearlyTo_iff]
  intro eps heps
  obtain ⟨K, hK⟩ := (hmain x₀ hx₀).2.2.2.2.2.1 eps heps
  refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
  simpa [dist_eq_norm] using hK k hk

/-- Intended-domain joint-satisfiability check on `EuclideanSpace ℝ (Fin 2)` (matching Test Problem
7 of Section 4, `F(x, y) = (x, -2y)` with `defaultSchedule`): all hypotheses of Theorems 1 and 2
hold simultaneously on a concrete 2D system, yielding a non-root initial point `x₀ ≠ 0` whose
CNMTr iterates satisfy both global residual convergence and Q-superlinear convergence to `0`. -/
theorem nonsingular_example7_sanity_check :
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 ![v 0, -2 * v 1]
          map_add' := fun u v ↦ by
            ext i
            fin_cases i <;> [simp; (simp; ring)]
          map_smul' := fun r v ↦ by
            ext i
            fin_cases i <;> [simp; (simp; ring)] }
    ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      A x₀ ≠ 0 ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖A (cnmtrSeq A defaultSchedule x₀ k).point‖)
        Filter.atTop (nhds 0) ∧
      Optimization.ConvergesQSuperlinearlyTo
        (fun k : ℕ ↦ (cnmtrSeq A defaultSchedule x₀ k).point) 0 := by
  intro A
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ A x := fun _ ↦ A.differentiableAt
  have hfderiv : fderiv ℝ A = fun _ ↦ A := by
    ext x v i
    rw [A.fderiv]
  have hlip : LipschitzWith 0 (fderiv ℝ A) := by
    rw [hfderiv]
    exact LipschitzWith.const A
  have hm : ∀ y : EuclideanSpace ℝ (Fin 2), (1 : ℝ) * ‖y‖ ≤ ‖A y‖ := by
    intro y
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg y) (norm_nonneg (A y))]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (A y) 0 = y 0 := rfl
    have h1 : (A y) 1 = -2 * y 1 := rfl
    rw [h0, h1]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y 1)]
  have hm_all : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ y : EuclideanSpace ℝ (Fin 2),
      (1 : ℝ) * ‖y‖ ≤ ‖fderiv ℝ A x y‖ := by
    intro x y
    rw [A.fderiv]
    exact hm y
  have hcEps : defaultSchedule.cEps < (1 : ℝ) / 2 := by
    change (1e-6 : ℝ) < 1 / 2
    norm_num
  have hdelta : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨r, hr, _, hqsup⟩ := cnmtrSeq_local_convergesQSuperlinearlyTo A defaultSchedule 0
    (map_zero A) hdelta (fun x _ ↦ hdiff x)
    ((lipschitzOnWith_univ.mpr hlip).mono (Set.subset_univ _)) (fun x _ ↦ hm_all x) hcEps
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 r
  have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg hr.le]
  have he₀_ne : A e₀ ≠ 0 := by
    intro h0
    have hcoord : (A e₀) 0 = 0 := by rw [h0]; rfl
    have hr_eq : (A e₀) 0 = r := by simp [A, e₀]
    linarith
  exact ⟨e₀, he₀_ne,
    (cnmtrSeq_residual_norm_tendsto_zero A defaultSchedule e₀ hdiff hlip
      (fun _ ↦ hm_all _) hcEps).2,
    hqsup e₀ he₀_mem⟩

end LocalSuperlinearConvergence

end Papers.arxiv_2006_02634
