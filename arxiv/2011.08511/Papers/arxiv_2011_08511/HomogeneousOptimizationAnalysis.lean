module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Mohammad Javad Emadi, Hamzeh
   Beyranvand, "Designing Cost- and Energy-Efficient Cell-Free Massive MIMO Network with Fiber
   and FSO Fronthaul Links", arXiv:2011.08511 (v1), https://arxiv.org/abs/2011.08511. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08511.FronthaulOptimization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Homogeneous Optimization Analysis: Quasiconvexity, Stationarity Gaps, and Rate Monotonicity

This module formalizes structural optimization properties and verified Table II refutations for
the homogeneous fronthaul energy-efficiency and uplink achievable-rate models under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Strict quasiconvexity in $M_{\mathrm{OF}}$ and refutation of Proposition 2**: the exact
   derivative numerator `eq40DerivNumerator` of `eq40Objective` is strictly increasing
   (`strictMonoOn_eq40DerivNumerator`), so `eq40Objective` is strictly quasiconvex
   (`eq40Objective_lt_max_endpoints`) and cannot attain a maximum at any interior point
   $0 < M_{\mathrm{OF}} < M$ (`not_isMaximizerP4_of_interior_MOF`,
   `not_isMaximizerP3_of_interior_MOF`). The linearized root `prop2UnconstrainedRoot` always has
   strictly negative exact derivative (`eq40DerivNumerator_at_prop2UnconstrainedRoot_neg`) and
   strictly worse objective than $M_{\mathrm{OF}} = 0$
   (`eq40Objective_at_prop2UnconstrainedRoot_lt_zero`), yielding explicit Table II refutations at
   $N = 4$, $N = 2$ (low $\beta$), and $N = 8$.
2. **Proposition 1 stationarity gap and low-$\beta$ domain failure**: exact differentiation of
   `lambdaObjective` in $N$ (`hasDerivAt_lambdaObjective_N`) shows that on Table II at $\beta = 1$
   and $\beta = 10^{-11}$, `prop1OptimalNRepaired` lies in $(3/2, 25/16)$ with strictly positive
   derivative and strictly lower objective than at $N = 25/16$
   (`prop1OptimalNRepaired_not_stationary_table2`). At $\beta = 10^{-13}$, `prop1ChiRepaired < 0`
   leaves the positive domain of $\log_2$ while `lambdaObjective` is positive and differentiable
   at $N = 2$ (`prop1ChiRepaired_realisticLowBeta_neg_counterexample`).
3. **Strict monotonicity of uplink SINR and achievable rates**: `uplinkSINR`,
   `uplinkAchievableRate`, and `uplinkSumRate` are strictly increasing in $N > 0$
   (`uplinkSINR_strictMonoOn_N`, `uplinkAchievableRate_strictMonoOn_N`,
   `uplinkSumRate_strictMonoOn_N`) and, under homogeneous fading with $N > 1$, strictly increasing
   in $M_{\mathrm{OF}}$ (`uplinkSINR_homogeneous_strictMono_MOF`,
   `uplinkAchievableRate_homogeneous_strictMono_MOF`, `uplinkSumRate_homogeneous_strictMono_MOF`),
   proving that $(M_{\mathrm{OF}}, N) = (48, 2)$ does not maximize unrestricted uplink rates
   (`table2_rate_not_maximized_at_N2_MOF48`).

## Source correspondence

* Section IV-B, Proposition 2 (`\label{Eq:Eq28}`) and Appendix C (`\label{App:App3}`,
  `\label{Eq:Eq40}`, `\label{Eq:Eq41}`): `eq40DerivNumerator`, `hasDerivAt_eq40Objective_eq_num`,
  `deriv_eq40Objective_eq_num_div`, `hasDerivAt_eq40DerivNumerator`,
  `strictMonoOn_eq40DerivNumerator`, `eq40Objective_lt_max_endpoints`,
  `not_max_eq40Objective_interior`, `not_isMaximizerP4_of_interior_MOF`,
  `not_isMaximizerP3_of_interior_MOF`, `not_isMaximizerP3_of_interior_MOF_of_lt`,
  `eq40DerivNumerator_at_prop2UnconstrainedRoot_neg`,
  `eq40Objective_at_prop2UnconstrainedRoot_lt_zero`, `prop2_table2_standing_nonvacuity`,
  `prop2_table2_N4_refutation`, `prop2_table2_N2_lowBeta_refutation`,
  `prop2_table2_N8_refutation`.
* Section IV-B, Proposition 1 (`\label{Eq:Eq27}`) and Appendix B (`\label{App:App2}`):
  `hasDerivAt_lambdaObjective_N`, `prop1OptimalNRepaired_not_stationary_table2`,
  `prop1ChiRepaired_neg_of_lt`, `prop1ChiRepaired_realisticLowBeta_neg_counterexample`.
* Section V (`Manuscript.tex:548`, Fig. 4) and Section VI (`Manuscript.tex:655`):
  `uplinkSINR_strictMonoOn_N`, `uplinkAchievableRate_strictMonoOn_N`,
  `uplinkSumRate_strictMonoOn_N`, `uplinkSINR_homogeneous_strictMono_MOF`,
  `uplinkAchievableRate_homogeneous_strictMono_MOF`, `uplinkSumRate_homogeneous_strictMono_MOF`,
  `table2_rate_not_maximized_at_N2_MOF48`.

## Source notes

* In `arXiv:2011.08511v1`, Proposition 2 (`\label{Eq:Eq28}`) claims that `prop2OptimalMOF`
  maximizes the homogeneous energy-efficiency objective over $M_{\mathrm{OF}}$ for fixed $N$;
  strict quasiconvexity rules out interior maximizers and `prop2_table2_N4_refutation`,
  `prop2_table2_N2_lowBeta_refutation`, and `prop2_table2_N8_refutation` refute it on Table II.
* In `arXiv:2011.08511v1`, Proposition 1 (`\label{Eq:Eq27}`) leaves a nonzero stationarity gap on
  `lambdaObjective` (`prop1OptimalNRepaired_not_stationary_table2`) and yields $\chi < 0$ when
  $\lambda_2 > L_1$ (`prop1ChiRepaired_realisticLowBeta_neg_counterexample`).
* In `arXiv:2011.08511v1`, Fig. 4 (`Manuscript.tex:548`) compares only five
  energy-efficiency-optimal-per-$N$ pairs $(2, 48), (3, 30), (4, 20), (7, 5), (8, 0)$, among which
  $(2, 48)$ has the largest fiber allocation; over arbitrary $(M_{\mathrm{OF}}, N)$, uplink rates
  strictly increase in $N > 0$ and (for $N > 1$) in $M_{\mathrm{OF}}$
  (`table2_rate_not_maximized_at_N2_MOF48`), consistent with Section VI (`Manuscript.tex:655`)
  noting that higher fiber capacities yield faster data transfer at higher deployment cost.
-/

public section

noncomputable section

open scoped BigOperators Real

namespace Papers.arxiv_2011_08511

/-! ### Part 1: Strict Quasiconvexity in $M_{\mathrm{OF}}$ and Structural Refutation -/

/-- Exact numerator of the first derivative of `eq40Objective` with respect to $M_{\mathrm{OF}}$
before dividing by $(\kappa_3 + \kappa_4 M_{\mathrm{OF}})^2$. -/
noncomputable def eq40DerivNumerator (L1 κ1 κ2 κ3 κ4 M_OF : ℝ) : ℝ :=
  (κ3 + κ4 * M_OF) *
      ((κ2 * L1) / ((κ1 - κ2 * M_OF) * (κ1 - κ2 * M_OF + L1) * Real.log 2)) +
    κ4 * Real.logb 2 (1 - L1 / (κ1 - κ2 * M_OF + L1))

/-- Definitional expansion of `eq40DerivNumerator`. -/
theorem eq40DerivNumerator_def (L1 κ1 κ2 κ3 κ4 M_OF : ℝ) :
    eq40DerivNumerator L1 κ1 κ2 κ3 κ4 M_OF =
      (κ3 + κ4 * M_OF) *
          ((κ2 * L1) / ((κ1 - κ2 * M_OF) * (κ1 - κ2 * M_OF + L1) * Real.log 2)) +
        κ4 * Real.logb 2 (1 - L1 / (κ1 - κ2 * M_OF + L1)) := by rfl

/-- Exact `HasDerivAt` form of `eq40Objective` expressed via `eq40DerivNumerator`. -/
theorem hasDerivAt_eq40Objective_eq_num
    {L1 κ1 κ2 κ3 κ4 M_OF : ℝ}
    (hL1 : 0 < L1) (hA : 0 < κ1 - κ2 * M_OF) (hB : κ3 + κ4 * M_OF ≠ 0) :
    HasDerivAt (eq40Objective L1 κ1 κ2 κ3 κ4)
      (eq40DerivNumerator L1 κ1 κ2 κ3 κ4 M_OF / (κ3 + κ4 * M_OF) ^ 2) M_OF := by
  rw [eq40DerivNumerator_def]; exact hasDerivAt_eq40Objective hL1 hA hB

/-- Exact `deriv` form of `eq40Objective` expressed via `eq40DerivNumerator`. -/
theorem deriv_eq40Objective_eq_num_div
    {L1 κ1 κ2 κ3 κ4 M_OF : ℝ}
    (hL1 : 0 < L1) (hA : 0 < κ1 - κ2 * M_OF) (hB : κ3 + κ4 * M_OF ≠ 0) :
    deriv (eq40Objective L1 κ1 κ2 κ3 κ4) M_OF =
      eq40DerivNumerator L1 κ1 κ2 κ3 κ4 M_OF / (κ3 + κ4 * M_OF) ^ 2 :=
  (hasDerivAt_eq40Objective_eq_num hL1 hA hB).deriv

/-- Exact first derivative of `eq40DerivNumerator` with respect to $m$: the $\kappa_4$-weighted
first-order terms cancel identically, leaving a strictly positive rational expression whenever
$L_1 > 0$, $\kappa_2 \ne 0$, $\kappa_1 - \kappa_2 m > 0$, and $\kappa_3 + \kappa_4 m > 0$. -/
theorem hasDerivAt_eq40DerivNumerator
    {L1 κ1 κ2 κ3 κ4 m : ℝ} (hL1 : 0 < L1) (hA : 0 < κ1 - κ2 * m) :
    HasDerivAt (eq40DerivNumerator L1 κ1 κ2 κ3 κ4)
      (((κ3 + κ4 * m) * (κ2 ^ 2 * L1 * (2 * (κ1 - κ2 * m) + L1))) /
        ((κ1 - κ2 * m) ^ 2 * (κ1 - κ2 * m + L1) ^ 2 * Real.log 2)) m := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hA_ne : κ1 - κ2 * m ≠ 0 := ne_of_gt hA
  have hAL1_ne : κ1 - κ2 * m + L1 ≠ 0 := ne_of_gt (by linarith)
  have hden_ne : (κ1 - κ2 * m) * (κ1 - κ2 * m + L1) * Real.log 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA_ne hAL1_ne) hlog2
  have hA_d : HasDerivAt (fun x : ℝ ↦ κ1 - κ2 * x) (-κ2) m := by
    simpa using (hasDerivAt_id m).const_mul κ2 |>.const_sub κ1
  have hAL1_d : HasDerivAt (fun x : ℝ ↦ κ1 - κ2 * x + L1) (-κ2) m := hA_d.add_const L1
  have hB_d : HasDerivAt (fun x : ℝ ↦ κ3 + κ4 * x) κ4 m := by
    simpa using ((hasDerivAt_id m).const_mul κ4).const_add κ3
  have hden_d := (hA_d.mul hAL1_d).mul_const (Real.log 2)
  have ht1_d := hB_d.mul ((hasDerivAt_const m (κ2 * L1)).div hden_d hden_ne)
  have h1sub : 1 - L1 / (κ1 - κ2 * m + L1) = (κ1 - κ2 * m) / (κ1 - κ2 * m + L1) := by
    field_simp; ring
  have harg_ne : 1 - L1 / (κ1 - κ2 * m + L1) ≠ 0 := by rw [h1sub]; exact div_ne_zero hA_ne hAL1_ne
  have harg_d := ((hasDerivAt_const m L1).div hAL1_d hAL1_ne).const_sub 1
  have hlogb_d := ((harg_d.log harg_ne).div_const (Real.log 2)).const_mul κ4
  have hfun : eq40DerivNumerator L1 κ1 κ2 κ3 κ4 =
      fun x : ℝ ↦ (κ3 + κ4 * x) *
          ((κ2 * L1) / ((κ1 - κ2 * x) * (κ1 - κ2 * x + L1) * Real.log 2)) +
        κ4 * (Real.log (1 - L1 / (κ1 - κ2 * x + L1)) / Real.log 2) := by
    ext x; rw [eq40DerivNumerator_def, Real.logb]
  rw [hfun]
  refine (ht1_d.add hlogb_d).congr_deriv ?_
  dsimp only [Pi.div_apply, Pi.mul_apply]; rw [h1sub]; field_simp; ring

private theorem convex_pos_linear_domain (κ1 κ2 κ3 κ4 : ℝ) :
    Convex ℝ {m : ℝ | 0 < κ1 - κ2 * m ∧ 0 < κ3 + κ4 * m} := by
  intro x hx y hy a b ha hb hab
  have hlin (c d : ℝ) (hxc : 0 < c + d * x) (hyc : 0 < c + d * y) :
      0 < c + d * (a * x + b * y) := by
    have hcomb : c + d * (a * x + b * y) = a * (c + d * x) + b * (c + d * y) := by
      calc c + d * (a * x + b * y) = (a + b) * c + d * (a * x + b * y) := by rw [hab, one_mul]
        _ = _ := by ring
    rw [hcomb]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · linarith [mul_pos ha_pos hxc, mul_nonneg hb hyc.le]
  have h1 := hlin κ1 (-κ2) (by linarith [hx.1]) (by linarith [hy.1])
  simp only [Set.mem_ofPred_eq, smul_eq_mul]
  exact ⟨by linarith, hlin κ3 κ4 hx.2 hy.2⟩

/-- Whenever $L_1 > 0$ and $\kappa_2 \ne 0$, the exact derivative numerator `eq40DerivNumerator`
is strictly increasing on the convex positive-denominator domain
$\{m \in \mathbb{R} \mid 0 < \kappa_1 - \kappa_2 m \land 0 < \kappa_3 + \kappa_4 m\}$. -/
theorem strictMonoOn_eq40DerivNumerator
    {L1 κ1 κ2 κ3 κ4 : ℝ} (hL1 : 0 < L1) (hκ2 : κ2 ≠ 0) :
    StrictMonoOn (eq40DerivNumerator L1 κ1 κ2 κ3 κ4)
      {m : ℝ | 0 < κ1 - κ2 * m ∧ 0 < κ3 + κ4 * m} := by
  refine strictMonoOn_of_deriv_pos (convex_pos_linear_domain κ1 κ2 κ3 κ4)
    (fun m hm ↦ (hasDerivAt_eq40DerivNumerator hL1 hm.1).continuousAt.continuousWithinAt)
    fun m hm ↦ ?_
  have hmS : 0 < κ1 - κ2 * m ∧ 0 < κ3 + κ4 * m := interior_subset hm
  rw [(hasDerivAt_eq40DerivNumerator hL1 hmS.1).deriv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAL1 : 0 < κ1 - κ2 * m + L1 := by linarith [hmS.1]
  have hlin : 0 < 2 * (κ1 - κ2 * m) + L1 := by linarith [hmS.1]
  have hsq : 0 < κ2 ^ 2 := sq_pos_of_ne_zero hκ2
  exact div_pos (mul_pos hmS.2 (mul_pos (mul_pos hsq hL1) hlin))
    (mul_pos (mul_pos (sq_pos_of_pos hmS.1) (sq_pos_of_pos hAL1)) hlog2)

/-- Strict quasiconvexity of `eq40Objective`: whenever $L_1 > 0$, $\kappa_2 \ne 0$,
$a < m < b$, and both linear denominators are strictly positive at $a$ and $b$, `eq40Objective`
at $m$ is strictly less than the maximum of its values at $a$ and $b$. -/
theorem eq40Objective_lt_max_endpoints
    {L1 κ1 κ2 κ3 κ4 a m b : ℝ}
    (hL1 : 0 < L1) (hκ2 : κ2 ≠ 0) (ham : a < m) (hmb : m < b)
    (ha1 : 0 < κ1 - κ2 * a) (hb1 : 0 < κ1 - κ2 * b)
    (ha3 : 0 < κ3 + κ4 * a) (hb3 : 0 < κ3 + κ4 * b) :
    eq40Objective L1 κ1 κ2 κ3 κ4 m <
      max (eq40Objective L1 κ1 κ2 κ3 κ4 a) (eq40Objective L1 κ1 κ2 κ3 κ4 b) := by
  set S : Set ℝ := {x : ℝ | 0 < κ1 - κ2 * x ∧ 0 < κ3 + κ4 * x}
  have hIcc_sub : Set.Icc a b ⊆ S := by
    rw [← segment_eq_Icc (le_of_lt (ham.trans hmb))]
    exact (convex_pos_linear_domain κ1 κ2 κ3 κ4).segment_subset ⟨ha1, ha3⟩ ⟨hb1, hb3⟩
  have hmonoN := strictMonoOn_eq40DerivNumerator (κ1 := κ1) (κ3 := κ3) (κ4 := κ4) hL1 hκ2
  have hmS : m ∈ S := hIcc_sub ⟨ham.le, hmb.le⟩
  by_cases hNm : eq40DerivNumerator L1 κ1 κ2 κ3 κ4 m ≤ 0
  · have hanti : StrictAntiOn (eq40Objective L1 κ1 κ2 κ3 κ4) (Set.Icc a m) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc a m) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have hxS := hIcc_sub ⟨hx.1, hx.2.trans hmb.le⟩
        exact (hasDerivAt_eq40Objective_eq_num hL1 hxS.1 hxS.2.ne').continuousAt.continuousWithinAt
      · rw [interior_Icc] at hx
        have hxS := hIcc_sub ⟨hx.1.le, hx.2.le.trans hmb.le⟩
        rw [deriv_eq40Objective_eq_num_div hL1 hxS.1 hxS.2.ne']
        exact div_neg_of_neg_of_pos (lt_of_lt_of_le (hmonoN hxS hmS hx.2) hNm)
          (sq_pos_of_pos hxS.2)
    exact lt_max_of_lt_left (hanti ⟨le_rfl, ham.le⟩ ⟨ham.le, le_rfl⟩ ham)
  · push Not at hNm
    have hmono : StrictMonoOn (eq40Objective L1 κ1 κ2 κ3 κ4) (Set.Icc m b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc m b) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have hxS := hIcc_sub ⟨ham.le.trans hx.1, hx.2⟩
        exact (hasDerivAt_eq40Objective_eq_num hL1 hxS.1 hxS.2.ne').continuousAt.continuousWithinAt
      · rw [interior_Icc] at hx
        have hxS := hIcc_sub ⟨ham.le.trans hx.1.le, hx.2.le⟩
        rw [deriv_eq40Objective_eq_num_div hL1 hxS.1 hxS.2.ne']
        exact div_pos (lt_trans hNm (hmonoN hmS hxS hx.1)) (sq_pos_of_pos hxS.2)
    exact lt_max_of_lt_right (hmono ⟨le_rfl, hmb.le⟩ ⟨hmb.le, le_rfl⟩ hmb)

/-- No interior point $M_{\mathrm{OF}} \in (0, M)$ can maximize `eq40Objective` on $[0, M]$
whenever $L_1 > 0$, $\kappa_2 \ne 0$, and the linear denominators are positive at $0$ and $M$. -/
theorem not_max_eq40Objective_interior
    {L1 κ1 κ2 κ3 κ4 M M_OF : ℝ}
    (hL1 : 0 < L1) (hκ2 : κ2 ≠ 0) (hM0 : 0 < M_OF) (hMM : M_OF < M)
    (hκ1 : 0 < κ1) (hκ1M : 0 < κ1 - κ2 * M) (hκ3 : 0 < κ3) (hκ3M : 0 < κ3 + κ4 * M) :
    eq40Objective L1 κ1 κ2 κ3 κ4 M_OF <
      max (eq40Objective L1 κ1 κ2 κ3 κ4 0) (eq40Objective L1 κ1 κ2 κ3 κ4 M) :=
  eq40Objective_lt_max_endpoints hL1 hκ2 hM0 hMM
    (by simpa using hκ1) hκ1M (by simpa using hκ3) hκ3M

/-- No interior optical-fiber count $0 < M_{\mathrm{OF}} < M$ can maximize the normalized
continuous optimization problem `IsMaximizerP4Pos` whenever the physical parameters are positive,
$N > 0$, and the fiber and FSO link coefficients are not simultaneously degenerate
($\kappa_2 \ne 0$ or $\kappa_4 \ne 0$). -/
theorem not_isMaximizerP4_of_interior_MOF
    {M : ℕ} {L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ}
    (hL1 : 0 < L1) (hL2 : 0 < L2) (hαFSO : 0 < α_FSO) (hαOF : 0 < α_OF)
    (hΓep : 0 < Γ_ep) (hΓFSO : 0 ≤ Γ_FSO) (hΓOF : 0 < Γ_OF) (hC : 0 < C_FSO)
    (hN : 0 < N) (hM0 : 0 < M_OF) (hMM : M_OF < (M : ℝ))
    (hnd : kappa2 N C_FSO α_FSO α_OF ≠ 0 ∨ kappa4 N Γ_FSO Γ_OF ≠ 0) :
    ¬ IsMaximizerP4Pos M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N := by
  intro hmax; rw [isMaximizerP4Pos_iff] at hmax
  set κ1 := kappa1Repaired (M : ℝ) L2 α_FSO; set κ2 := kappa2 N C_FSO α_FSO α_OF
  set κ3 := kappa3 (M : ℝ) Γ_ep Γ_FSO; set κ4 := kappa4 N Γ_FSO Γ_OF
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hpow : 0 < (2 : ℝ) ^ (N * C_FSO) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hN hC))
  have hκ1 : 0 < κ1 := by dsimp [κ1]; rw [kappa1Repaired_def]; nlinarith
  have hκ1M : 0 < κ1 - κ2 * (M : ℝ) := by
    have heq : κ1 - κ2 * (M : ℝ) = L2 + (M : ℝ) * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1)) := by
      dsimp [κ1, κ2]; rw [kappa1Repaired_def, kappa2_def]; ring
    rw [heq]; have := div_pos hαOF hpow; nlinarith
  have hκ3 : 0 < κ3 := by dsimp [κ3]; rw [kappa3_def]; nlinarith
  have hκ3M : 0 < κ3 + κ4 * (M : ℝ) := by
    have heq : κ3 + κ4 * (M : ℝ) = Γ_ep + N * (M : ℝ) * Γ_OF := by
      dsimp [κ3, κ4]; rw [kappa3_def, kappa4_def]; ring
    rw [heq]; have : 0 ≤ N * (M : ℝ) * Γ_OF := by positivity
    linarith
  have hlt_max : eq40Objective L1 κ1 κ2 κ3 κ4 M_OF <
      max (eq40Objective L1 κ1 κ2 κ3 κ4 0) (eq40Objective L1 κ1 κ2 κ3 κ4 (M : ℝ)) := by
    by_cases hκ2 : κ2 ≠ 0
    · exact not_max_eq40Objective_interior hL1 hκ2 hM0 hMM hκ1 hκ1M hκ3 hκ3M
    · push Not at hκ2
      rcases lt_or_gt_of_ne (hnd.resolve_left (not_not.mpr hκ2)) with hκ4_neg | hκ4_pos
      · rw [hκ2]; refine lt_max_of_lt_right ?_
        simp only [eq40Objective_def, zero_mul, sub_zero]
        exact div_lt_div_of_pos_left (Real.logb_pos (by norm_num) (by linarith [div_pos hL1 hκ1]))
          hκ3M (by nlinarith)
      · rw [hκ2]
        exact lt_max_of_lt_left (eq40Objective_lt_at_zero_of_kappa2_eq_zero hL1 hκ1 hκ3 hκ4_pos hM0)
  have hle0 := hmax.2 0 N ((isFeasibleP2Pos_iff M 0 N).mpr ⟨le_rfl, hM_nn, hN⟩)
  have hleM := hmax.2 (M : ℝ) N ((isFeasibleP2Pos_iff M (M : ℝ) N).mpr ⟨hM_nn, le_rfl, hN⟩)
  simp only [p4Objective_def, lambdaObjective_eq_eq40Objective_repaired] at hle0 hleM
  exact not_lt_of_ge (max_le hle0 hleM) hlt_max

/-- No interior optical-fiber count $0 < M_{\mathrm{OF}} < M$ can maximize the homogeneous
energy-efficiency optimization problem `IsMaximizerP3Pos` under positive parameters, $N > 0$,
and non-degenerate link differentials ($\kappa_2 \ne 0$ or $\kappa_4 \ne 0$). -/
theorem not_isMaximizerP3_of_interior_MOF
    {M : ℕ} {K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ}
    (hK : 0 < K) (hB : 0 < B_s) (hL1 : 0 < L1) (hL2 : 0 < L2)
    (hαFSO : 0 < α_FSO) (hαOF : 0 < α_OF) (hΓep : 0 < Γ_ep) (hΓFSO : 0 ≤ Γ_FSO)
    (hΓOF : 0 < Γ_OF) (hC : 0 < C_FSO) (hN : 0 < N) (hM0 : 0 < M_OF) (hMM : M_OF < (M : ℝ))
    (hnd : kappa2 N C_FSO α_FSO α_OF ≠ 0 ∨ kappa4 N Γ_FSO Γ_OF ≠ 0) :
    ¬ IsMaximizerP3Pos M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N := by
  intro hmax
  apply not_isMaximizerP4_of_interior_MOF hL1 hL2 hαFSO hαOF hΓep hΓFSO hΓOF hC hN hM0 hMM hnd
  rw [isMaximizerP3Pos_iff] at hmax
  rw [isMaximizerP4Pos_iff]
  have hKB : 0 < K * B_s := mul_pos hK hB
  refine ⟨hmax.1, fun M_OF' N' h' ↦ ?_⟩
  have hle := hmax.2 M_OF' N' h'
  simp only [p3Objective_eq_mul_lambdaObjective, mul_le_mul_iff_right₀ hKB] at hle
  rw [p4Objective_def, p4Objective_def]
  exact hle

/-- Whenever $N \ge 1$ and $\Gamma_{\mathrm{FSO}} < \Gamma_{\mathrm{OF}}$, the incremental
power-plus-cost parameter satisfies $\kappa_4 > 0$, so no interior $M_{\mathrm{OF}} \in (0, M)$
can maximize `IsMaximizerP3Pos`. -/
theorem not_isMaximizerP3_of_interior_MOF_of_lt
    {M : ℕ} {K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ}
    (hK : 0 < K) (hB : 0 < B_s) (hL1 : 0 < L1) (hL2 : 0 < L2)
    (hαFSO : 0 < α_FSO) (hαOF : 0 < α_OF) (hΓep : 0 < Γ_ep) (hΓFSO : 0 ≤ Γ_FSO)
    (hΓlt : Γ_FSO < Γ_OF) (hC : 0 < C_FSO) (hN : 1 ≤ N) (hM0 : 0 < M_OF) (hMM : M_OF < (M : ℝ)) :
    ¬ IsMaximizerP3Pos M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N := by
  have hκ4 : 0 < kappa4 N Γ_FSO Γ_OF := by rw [kappa4_def]; nlinarith
  exact not_isMaximizerP3_of_interior_MOF hK hB hL1 hL2 hαFSO hαOF hΓep hΓFSO
    (lt_of_le_of_lt hΓFSO hΓlt) hC (by linarith) hM0 hMM (Or.inr hκ4.ne')

/-- At the linearized unconstrained root $r = \mathrm{prop2UnconstrainedRoot}(\kappa_1, \kappa_2,
\kappa_3, \kappa_4)$, the exact derivative numerator `eq40DerivNumerator` is strictly negative
whenever $L_1 > 0$, $\kappa_2 \ne 0$, $\kappa_4 > 0$, and $\kappa_1 - \kappa_2 r > 0$. -/
theorem eq40DerivNumerator_at_prop2UnconstrainedRoot_neg
    {L1 κ1 κ2 κ3 κ4 : ℝ}
    (hL1 : 0 < L1) (hκ2 : κ2 ≠ 0) (hκ4 : 0 < κ4)
    (hA : 0 < κ1 - κ2 * prop2UnconstrainedRoot κ1 κ2 κ3 κ4) :
    eq40DerivNumerator L1 κ1 κ2 κ3 κ4 (prop2UnconstrainedRoot κ1 κ2 κ3 κ4) < 0 := by
  set r := prop2UnconstrainedRoot κ1 κ2 κ3 κ4; set A := κ1 - κ2 * r
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAL1 : 0 < A + L1 := by linarith
  have hrel : κ2 * (κ3 + κ4 * r) = κ4 * A := by
    have hr : 2 * κ2 * κ4 * r = κ1 * κ4 - κ2 * κ3 := by
      dsimp [r]; rw [prop2UnconstrainedRoot_def]; field_simp [hκ2, hκ4.ne']
    dsimp [A]; linarith
  set x := L1 / (A + L1)
  have h1mx_pos : 0 < 1 - x := by
    have heq : 1 - x = A / (A + L1) := by dsimp [x]; field_simp; ring
    rw [heq]; exact div_pos hA hAL1
  have hlog_lt : Real.log (1 - x) < -x := by
    have := Real.log_lt_sub_one_of_pos h1mx_pos (by linarith [div_pos hL1 hAL1] : 1 - x ≠ 1)
    linarith
  have hrew : eq40DerivNumerator L1 κ1 κ2 κ3 κ4 r = (κ4 / Real.log 2) * (x + Real.log (1 - x)) := by
    rw [eq40DerivNumerator_def, Real.logb]
    change (κ3 + κ4 * r) * ((κ2 * L1) / (A * (A + L1) * Real.log 2)) +
        κ4 * (Real.log (1 - x) / Real.log 2) = _
    have h1 : (κ3 + κ4 * r) * ((κ2 * L1) / (A * (A + L1) * Real.log 2)) =
        (κ2 * (κ3 + κ4 * r)) * L1 / (A * (A + L1) * Real.log 2) := by ring
    rw [h1, hrel]; dsimp [x]; field_simp [hA.ne', hAL1.ne', hlog2.ne']
  rw [hrew]; exact mul_neg_of_pos_of_neg (div_pos hκ4 hlog2) (by linarith)

/-- Whenever $r = \mathrm{prop2UnconstrainedRoot}(\kappa_1, \kappa_2, \kappa_3, \kappa_4) > 0$
lies in the positive-denominator domain with $L_1 > 0$, $\kappa_2 \ne 0$, and $\kappa_4 > 0$,
`eq40Objective` is strictly decreasing on $[0, r]$ and hence strictly worse at $r$ than at $0$. -/
theorem eq40Objective_at_prop2UnconstrainedRoot_lt_zero
    {L1 κ1 κ2 κ3 κ4 : ℝ}
    (hL1 : 0 < L1) (hκ2 : κ2 ≠ 0) (hκ4 : 0 < κ4)
    (hr_pos : 0 < prop2UnconstrainedRoot κ1 κ2 κ3 κ4)
    (hκ1 : 0 < κ1) (hAr : 0 < κ1 - κ2 * prop2UnconstrainedRoot κ1 κ2 κ3 κ4)
    (hκ3 : 0 < κ3) :
    eq40Objective L1 κ1 κ2 κ3 κ4 (prop2UnconstrainedRoot κ1 κ2 κ3 κ4) <
      eq40Objective L1 κ1 κ2 κ3 κ4 0 := by
  set r := prop2UnconstrainedRoot κ1 κ2 κ3 κ4
  set S : Set ℝ := {x : ℝ | 0 < κ1 - κ2 * x ∧ 0 < κ3 + κ4 * x}
  have hIcc_sub : Set.Icc 0 r ⊆ S := by
    rw [← segment_eq_Icc hr_pos.le]
    exact (convex_pos_linear_domain κ1 κ2 κ3 κ4).segment_subset
      ⟨by simpa using hκ1, by simpa using hκ3⟩ ⟨hAr, by linarith [mul_pos hκ4 hr_pos]⟩
  have hmonoN := strictMonoOn_eq40DerivNumerator (κ1 := κ1) (κ3 := κ3) (κ4 := κ4) hL1 hκ2
  have hNr_neg := eq40DerivNumerator_at_prop2UnconstrainedRoot_neg hL1 hκ2 hκ4 hAr
  have hanti : StrictAntiOn (eq40Objective L1 κ1 κ2 κ3 κ4) (Set.Icc 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 r) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hxS := hIcc_sub hx
      exact (hasDerivAt_eq40Objective_eq_num hL1 hxS.1 hxS.2.ne').continuousAt.continuousWithinAt
    · rw [interior_Icc] at hx
      have hxS := hIcc_sub ⟨hx.1.le, hx.2.le⟩
      have hrS := hIcc_sub ⟨hr_pos.le, le_rfl⟩
      rw [deriv_eq40Objective_eq_num_div hL1 hxS.1 hxS.2.ne']
      exact div_neg_of_neg_of_pos (lt_trans (hmonoN hxS hrS hx.2) hNr_neg) (sq_pos_of_pos hxS.2)
  exact hanti ⟨le_rfl, hr_pos.le⟩ ⟨hr_pos.le, le_rfl⟩ hr_pos

/-! ### Benchmark Refutations of the Fixed-$N$ Optical-Fiber Count Formula -/

private theorem table2_base_eval (β : ℝ) (hβ : 0 < β) :
    let α := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
    0 < α ∧ paramL1 (100 : ℝ) 0.1 0.5 β = 500 * β ^ 2 ∧
      paramL2 (100 : ℝ) 10 0.1 0.5 β table2NoisePower = 100 * α ∧
      alphaFSO (10 : ℝ) 0.1 0.5 β table2NoisePower 2 = α / 3 ∧
      gammaEp (10 : ℝ) 0.1 0.5 (fun _ : Fin 100 ↦ (0.2 : ℝ))
        (fun _ : Fin 100 ↦ (0.825 : ℝ)) = 103 ∧
      gammaFSO 20e6 2 0.3e-9 0.003 = 9 / 500 ∧ gammaOF 20e6 2 0.25e-9 0.03 = 7 / 100 ∧
      kappa1Repaired (100 : ℝ) (100 * α) (α / 3) = (400 / 3) * α ∧
      kappa3 (100 : ℝ) 103 (9 / 500) = 524 / 5 := by
  dsimp only
  exact ⟨alphaOF_pos (by norm_num) (by norm_num) (by norm_num) hβ table2NoisePower_pos,
    by rw [paramL1_def]; ring, paramL2_eq_mul_alphaOF _ _ _ _ _ _,
    by rw [alphaFSO_eq_alphaOF_div]; norm_num, by norm_num [gammaEp_def],
    by norm_num [gammaFSO_def], by norm_num [gammaOF_def],
    by rw [kappa1Repaired_def]; ring, by norm_num [kappa3_def]⟩

private lemma not_isMaximizerP3Pos_of_not_isMaximizerP4Pos
    {M : ℕ} {K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N : ℝ}
    (hK : 0 < K) (hB : 0 < B_s)
    (hnotP4 : ¬ IsMaximizerP4Pos M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N) :
    ¬ IsMaximizerP3Pos M K B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO M_OF N := by
  intro hmax; apply hnotP4
  rw [isMaximizerP3Pos_iff] at hmax; rw [isMaximizerP4Pos_iff]
  refine ⟨hmax.1, fun M_OF' N' h' ↦ ?_⟩
  have hle := hmax.2 M_OF' N' h'
  simp only [p3Objective_eq_mul_lambdaObjective] at hle
  rw [p4Objective_def, p4Objective_def]
  exact (mul_le_mul_iff_right₀ (mul_pos hK hB)).mp hle

/-- Standing-hypothesis non-vacuity witness on the benchmark network configuration ($M = 100$,
$K = 10$, $N = 4$, $C_{\mathrm{FSO}} = 2$, $\beta = 10^{-11}$,
$\delta^2 = \mathrm{table2NoisePower}$): all positivity, feasibility, and link-ordering hypotheses
hold jointly and the interior point $M_{\mathrm{OF}} = 50 / 21$ is feasible for
$\mathcal{P}_2$–$\mathcal{P}_4$. -/
theorem prop2_table2_standing_nonvacuity :
    let M : ℕ := 100; let K : ℕ := 10; let C_FSO : ℝ := 2; let N : ℝ := 4
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let β : ℝ := 1e-11
    let δSq : ℝ := table2NoisePower; let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
    let P_fh_FSO : ℝ := 0.3e-9; let P_fh_OF : ℝ := 0.25e-9
    let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    0 < M ∧ 0 < K ∧ 0 < B_s ∧ 0 < ρ_u ∧ 0 < η ∧ η ≤ 1 ∧ 0 < β ∧ 0 < δSq ∧
      0 ≤ P_m ∧ 0 ≤ P_0m ∧ 0 < C_FSO ∧ 1 ≤ N ∧
      0 ≤ P_fh_OF ∧ P_fh_OF ≤ P_fh_FSO ∧ 0 < μ_FSO ∧ μ_FSO ≤ μ_OF ∧
      IsFeasibleP2 M (50 / 21 : ℝ) N := by
  dsimp only
  exact ⟨by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    table2NoisePower_pos, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by rw [isFeasibleP2_iff]; norm_num⟩

/-- Benchmark refutation at $N = 4$ for every positive homogeneous large-scale fading coefficient
$\beta > 0$ (including $\beta = 1$ and $\beta = 10^{-11}$): all standing hypotheses hold,
`prop2OptimalMOF = prop2OptimalMOFClamped = 50 / 21 ∈ (0, 100)`, yet the exact derivative at
$50 / 21$ is nonzero, `lambdaObjective` at $50 / 21$ is strictly smaller than at
$M_{\mathrm{OF}} = 0$, and $(50 / 21, 4)$ is neither a $\mathcal{P}_3$ nor a
$\mathcal{P}_4$ maximizer. -/
theorem prop2_table2_N4_refutation {β : ℝ} (hβ : 0 < β) :
    let M : ℕ := 100; let K : ℕ := 10; let C_FSO : ℝ := 2; let N : ℝ := 4
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let δSq : ℝ := table2NoisePower
    let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825; let P_fh_FSO : ℝ := 0.3e-9
    let P_fh_OF : ℝ := 0.25e-9; let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    let κ1 := kappa1Repaired (M : ℝ) L2 α_FSO; let κ2 := kappa2 N C_FSO α_FSO α_OF
    let κ3 := kappa3 (M : ℝ) Γ_ep Γ_FSO; let κ4 := kappa4 N Γ_FSO Γ_OF
    0 < M ∧ 0 < K ∧ 0 < C_FSO ∧ 1 ≤ N ∧ 0 < β ∧ 0 < δSq ∧
      μ_FSO ≤ μ_OF ∧ P_fh_OF ≤ P_fh_FSO ∧
      prop2OptimalMOF κ1 κ2 κ3 κ4 = 50 / 21 ∧
      0 < (50 / 21 : ℝ) ∧ (50 / 21 : ℝ) < (M : ℝ) ∧
      prop2OptimalMOFClamped (M : ℝ) κ1 κ2 κ3 κ4 = 50 / 21 ∧
      deriv (eq40Objective L1 κ1 κ2 κ3 κ4) (50 / 21) ≠ 0 ∧
      lambdaObjective (M : ℝ) (50 / 21) N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO <
        lambdaObjective (M : ℝ) 0 N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ∧
      ¬ IsMaximizerP3Pos M (K : ℝ) B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO (50 / 21) N ∧
      ¬ IsMaximizerP4Pos M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO (50 / 21) N := by
  dsimp only
  set α := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
  have hα_eq : alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower = α := rfl
  rcases table2_base_eval β hβ with
    ⟨hα_pos, hL1, hL2, hαFSO, hΓep, hΓFSO, hΓOF, hκ1, hκ3⟩
  rw [hα_eq] at hα_pos hL2 hαFSO hκ1
  have hκ2 : kappa2 4 2 (α / 3) α = (28 / 85) * α := by
    rw [kappa2_def, show (2 : ℝ) ^ ((4 : ℝ) * 2) - 1 = 255 by norm_num]; ring
  have hκ4 : kappa4 4 (9 / 500) (7 / 100) = 131 / 500 := by norm_num [kappa4_def]
  have hroot : prop2UnconstrainedRoot ((400 / 3) * α) ((28 / 85) * α)
      (524 / 5) (131 / 500) = 50 / 21 := by
    rw [prop2UnconstrainedRoot_def]; field_simp [hα_pos.ne']; ring
  have hopt : prop2OptimalMOF ((400 / 3) * α) ((28 / 85) * α) (524 / 5) (131 / 500) = 50 / 21 := by
    rw [prop2OptimalMOF_def, hroot]; norm_num
  have hclamp : prop2OptimalMOFClamped 100 ((400 / 3) * α) ((28 / 85) * α)
      (524 / 5) (131 / 500) = 50 / 21 := by
    rw [prop2OptimalMOFClamped_eq_min, hopt]; norm_num
  have hL1_pos : 0 < 500 * β ^ 2 := by positivity
  have hκ2_pos : 0 < (28 / 85) * α := by positivity
  have hA_r : 0 < (400 / 3) * α - (28 / 85) * α * (50 / 21) := by linarith
  have hB_r : 0 < (524 / 5 : ℝ) + (131 / 500) * (50 / 21) := by norm_num
  have hderiv_ne : deriv (eq40Objective (500 * β ^ 2) ((400 / 3) * α) ((28 / 85) * α)
      (524 / 5) (131 / 500)) (50 / 21) ≠ 0 := by
    rw [deriv_eq40Objective_eq_num_div hL1_pos hA_r hB_r.ne']
    have hnum_neg := eq40DerivNumerator_at_prop2UnconstrainedRoot_neg
      (L1 := 500 * β ^ 2) (κ1 := (400 / 3) * α) (κ2 := (28 / 85) * α)
      (κ3 := 524 / 5) (κ4 := 131 / 500) hL1_pos hκ2_pos.ne' (by norm_num) (by rwa [hroot])
    rw [hroot] at hnum_neg
    exact ne_of_lt (div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hB_r))
  have hobj_lt :
      eq40Objective (500 * β ^ 2) ((400 / 3) * α) ((28 / 85) * α) (524 / 5) (131 / 500) (50 / 21) <
        eq40Objective (500 * β ^ 2) ((400 / 3) * α) ((28 / 85) * α) (524 / 5) (131 / 500) 0 := by
    have h := eq40Objective_at_prop2UnconstrainedRoot_lt_zero
      (L1 := 500 * β ^ 2) (κ1 := (400 / 3) * α) (κ2 := (28 / 85) * α)
      (κ3 := 524 / 5) (κ4 := 131 / 500) hL1_pos hκ2_pos.ne' (by norm_num)
      (by rw [hroot]; norm_num) (by positivity) (by rwa [hroot]) (by norm_num)
    rwa [hroot] at h
  have hnotP4 : ¬ IsMaximizerP4Pos 100 (500 * β ^ 2) (100 * α) (α / 3) α 103
      (9 / 500) (7 / 100) 2 (50 / 21) 4 :=
    not_isMaximizerP4_of_interior_MOF hL1_pos (by positivity) (by positivity) hα_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Or.inl (by rw [hκ2]; exact hκ2_pos.ne'))
  have hnotP3 : ¬ IsMaximizerP3Pos 100 10 20e6 (500 * β ^ 2) (100 * α) (α / 3) α 103
      (9 / 500) (7 / 100) 2 (50 / 21) 4 :=
    not_isMaximizerP3Pos_of_not_isMaximizerP4Pos (by norm_num) (by norm_num) hnotP4
  simp only [Nat.cast_ofNat, hL1, hL2, hαFSO, hα_eq, hΓep, hΓFSO, hΓOF, hκ1, hκ2, hκ3, hκ4]
  refine ⟨by decide, by decide, by norm_num, by norm_num, hβ, table2NoisePower_pos,
    by norm_num, by norm_num, hopt, by norm_num, by norm_num, hclamp, hderiv_ne, ?_,
    hnotP3, hnotP4⟩
  rw [lambdaObjective_eq_eq40Objective_repaired, lambdaObjective_eq_eq40Objective_repaired,
    hκ1, hκ2, hκ3, hκ4]
  exact hobj_lt

private theorem logb_div_lt_of_pow_lt {x : ℝ} {p q : ℕ}
    (hx : 0 < x) (hp : 0 < p) (hrat : 585 * (q : ℝ) ≤ 524 * (p : ℝ))
    (hpow : (1 + x) ^ p < (1 + 5 * x / 4) ^ q) :
    Real.logb 2 (1 + x) / (524 / 5) < Real.logb 2 (1 + 5 * x / 4) / 117 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  have hlog_pow := Real.log_lt_log (pow_pos (by linarith : 0 < 1 + x) p) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    by_contra hq0; push Not at hq0
    have hq_eq : (q : ℝ) = 0 := le_antisymm hq0 (Nat.cast_nonneg q)
    rw [hq_eq, zero_mul] at hlog_pow
    exact not_lt_of_ge (mul_nonneg hp_pos.le hlog1_pos.le) hlog_pow
  have hmul : 585 * Real.log (1 + x) < 524 * Real.log (1 + 5 * x / 4) := by nlinarith
  rw [Real.logb, Real.logb, div_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem prop2_table2_N2_case {β : ℝ} (hβ : 0 < β)
    {p q : ℕ} (hp : 0 < p) (hrat : 585 * (q : ℝ) ≤ 524 * (p : ℝ))
    (hpow : (1 + (500 * β ^ 2) / ((400 / 3) * alphaOF 10 0.1 0.5 β table2NoisePower)) ^ p <
      (1 + 5 * ((500 * β ^ 2) / ((400 / 3) * alphaOF 10 0.1 0.5 β table2NoisePower)) / 4) ^ q) :
    let L1 := paramL1 (100 : ℝ) 0.1 0.5 β
    let L2 := paramL2 (100 : ℝ) (10 : ℝ) 0.1 0.5 β table2NoisePower
    let α_FSO := alphaFSO (10 : ℝ) 0.1 0.5 β table2NoisePower 2
    let α_OF := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
    let Γ_ep := gammaEp (10 : ℝ) 0.1 0.5 (fun _ : Fin 100 ↦ 0.2) (fun _ : Fin 100 ↦ 0.825)
    let Γ_FSO := gammaFSO 20e6 2 0.3e-9 0.003
    let Γ_OF := gammaOF 20e6 2 0.25e-9 0.03
    let κ1 := kappa1Repaired (100 : ℝ) L2 α_FSO; let κ2 := kappa2 2 2 α_FSO α_OF
    let κ3 := kappa3 (100 : ℝ) Γ_ep Γ_FSO; let κ4 := kappa4 2 Γ_FSO Γ_OF
    prop2OptimalMOF κ1 κ2 κ3 κ4 = 0 ∧
      lambdaObjective (100 : ℝ) 0 2 L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF 2 <
        lambdaObjective (100 : ℝ) (100 : ℝ) 2 L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF 2 ∧
      ¬ IsMaximizerP3Pos 100 (10 : ℝ) 20e6 L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF 2 0 2 ∧
      ¬ IsMaximizerP4Pos 100 L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF 2 0 2 := by
  dsimp only
  set α := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
  have hα_eq : alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower = α := rfl
  rcases table2_base_eval β hβ with
    ⟨hα_pos, hL1, hL2, hαFSO, hΓep, hΓFSO, hΓOF, hκ1, hκ3⟩
  rw [hα_eq] at hα_pos hL2 hαFSO hκ1
  have hκ2 : kappa2 2 2 (α / 3) α = (4 / 15) * α := by
    rw [kappa2_def, show (2 : ℝ) ^ ((2 : ℝ) * 2) - 1 = 15 by norm_num]; ring
  have hκ4 : kappa4 2 (9 / 500) (7 / 100) = 61 / 500 := by norm_num [kappa4_def]
  have hopt0 : prop2OptimalMOF ((400 / 3) * α) ((4 / 15) * α) (524 / 5) (61 / 500) = 0 :=
    prop2OptimalMOF_eq_zero_of_le (by positivity) (by norm_num) (by nlinarith)
  set x := (500 * β ^ 2) / ((400 / 3) * α)
  have hlt : lambdaObjective 100 0 2 (500 * β ^ 2) (100 * α) (α / 3) α 103
      (9 / 500) (7 / 100) 2 <
    lambdaObjective 100 100 2 (500 * β ^ 2) (100 * α) (α / 3) α 103
      (9 / 500) (7 / 100) 2 := by
    rw [lambdaObjective_def, lambdaObjective_def,
      show (2 : ℝ) ^ ((2 : ℝ) * 2) - 1 = 15 by norm_num]
    have h0 : 1 + 500 * β ^ 2 / (100 * α + (100 - 0) * (α / 3) + 0 * (α / 15)) = 1 + x := by
      dsimp [x]; congr 2; ring
    have h100 : 1 + 500 * β ^ 2 / (100 * α + (100 - 100) * (α / 3) + 100 * (α / 15)) =
        1 + 5 * x / 4 := by dsimp [x]; field_simp [hα_pos.ne']; ring
    rw [h0, h100, show (103 : ℝ) + (100 - 0) * (9 / 500) + 2 * 0 * (7 / 100) = 524 / 5 by norm_num,
      show (103 : ℝ) + (100 - 100) * (9 / 500) + 2 * 100 * (7 / 100) = 117 by norm_num]
    exact logb_div_lt_of_pow_lt (by dsimp [x]; positivity) hp hrat hpow
  have hnotP4 : ¬ IsMaximizerP4Pos 100 (500 * β ^ 2) (100 * α) (α / 3) α 103
      (9 / 500) (7 / 100) 2 0 2 := by
    intro hmax; rw [isMaximizerP4Pos_iff] at hmax
    have hle := hmax.2 100 2 ((isFeasibleP2Pos_iff 100 100 2).mpr (by norm_num))
    rw [p4Objective_def, p4Objective_def] at hle; exact not_lt_of_ge hle hlt
  have hnotP3 : ¬ IsMaximizerP3Pos 100 10 20e6 (500 * β ^ 2) (100 * α) (α / 3) α 103
      (9 / 500) (7 / 100) 2 0 2 :=
    not_isMaximizerP3Pos_of_not_isMaximizerP4Pos (by norm_num) (by norm_num) hnotP4
  simp only [hL1, hL2, hαFSO, hΓep, hΓFSO, hΓOF, hκ1, hκ2, hκ3, hκ4]
  exact ⟨hopt0, hlt, hnotP3, hnotP4⟩

/-- Benchmark refutation at $N = 2$ in the low-path-loss regime ($\beta = 10^{-12}$ and
$\beta = 10^{-13}$): `prop2OptimalMOF = 0` prescribes all-FSO deployment, yet all-fiber
deployment ($M_{\mathrm{OF}} = 100$) achieves strictly higher `lambdaObjective`, so $(0, 2)$ is
neither a $\mathcal{P}_3$ nor a $\mathcal{P}_4$ maximizer. -/
theorem prop2_table2_N2_lowBeta_refutation :
    let M : ℕ := 100; let K : ℕ := 10; let C_FSO : ℝ := 2; let N : ℝ := 2
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let δSq : ℝ := table2NoisePower
    let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825; let P_fh_FSO : ℝ := 0.3e-9
    let P_fh_OF : ℝ := 0.25e-9; let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    let κ3 := kappa3 (M : ℝ) Γ_ep Γ_FSO; let κ4 := kappa4 N Γ_FSO Γ_OF
    (let β : ℝ := 1e-12
     let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
     let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
     let κ1 := kappa1Repaired (M : ℝ) L2 α_FSO; let κ2 := kappa2 N C_FSO α_FSO α_OF
     prop2OptimalMOF κ1 κ2 κ3 κ4 = 0 ∧
       lambdaObjective (M : ℝ) 0 N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO <
         lambdaObjective (M : ℝ) (M : ℝ) N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ∧
       ¬ IsMaximizerP3Pos M (K : ℝ) B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO 0 N ∧
       ¬ IsMaximizerP4Pos M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO 0 N) ∧
    (let β : ℝ := 1e-13
     let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
     let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
     let κ1 := kappa1Repaired (M : ℝ) L2 α_FSO; let κ2 := kappa2 N C_FSO α_FSO α_OF
     prop2OptimalMOF κ1 κ2 κ3 κ4 = 0 ∧
       lambdaObjective (M : ℝ) 0 N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO <
         lambdaObjective (M : ℝ) (M : ℝ) N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ∧
       ¬ IsMaximizerP3Pos M (K : ℝ) B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO 0 N ∧
       ¬ IsMaximizerP4Pos M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO 0 N) := by
  dsimp only; have hδ := table2NoisePower_bounds; constructor
  · refine prop2_table2_N2_case (β := 1e-12) (by norm_num) (p := 19) (q := 17)
      (by decide) (by norm_num) ?_
    set α := alphaOF 10 0.1 0.5 1e-12 table2NoisePower
    have hα : α = (0.5e-12 + table2NoisePower) * 1e-12 := by dsimp [α]; rw [alphaOF_def]; ring
    have hαp : 0 < α := by linarith only [hα, hδ.1]
    set x := (500 * (1e-12 : ℝ) ^ 2) / ((400 / 3) * α)
    have hlo : (3.300 : ℝ) < x := by rw [lt_div_iff₀ (by positivity)]; linarith only [hα, hδ.2]
    have hhi : x < (3.301 : ℝ) := by rw [div_lt_iff₀ (by positivity)]; linarith only [hα, hδ.1]
    have h1 : (1 + x) ^ 19 < (4.301 : ℝ) ^ 19 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    have h2 : (5.125 : ℝ) ^ 17 < (1 + 5 * x / 4) ^ 17 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    exact h1.trans (lt_trans (by norm_num) h2)
  · refine prop2_table2_N2_case (β := 1e-13) (by norm_num) (p := 9) (q := 8)
      (by decide) (by norm_num) ?_
    set α := alphaOF 10 0.1 0.5 1e-13 table2NoisePower
    have hα : α = (0.5e-13 + table2NoisePower) * 1e-13 := by dsimp [α]; rw [alphaOF_def]; ring
    have hαp : 0 < α := by linarith only [hα, hδ.1]
    set x := (500 * (1e-13 : ℝ) ^ 2) / ((400 / 3) * α)
    have hlo : (0.546 : ℝ) < x := by rw [lt_div_iff₀ (by positivity)]; linarith only [hα, hδ.2]
    have hhi : x < (0.547 : ℝ) := by rw [div_lt_iff₀ (by positivity)]; linarith only [hα, hδ.1]
    have h1 : (1 + x) ^ 9 < (1.547 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    have h2 : (1.6825 : ℝ) ^ 8 < (1 + 5 * x / 4) ^ 8 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    exact h1.trans (lt_trans (by norm_num) h2)

/-- Benchmark refutation at $N = 8$ for every positive homogeneous large-scale fading coefficient
$\beta > 0$ (including $\beta = 1$ and $\beta = 10^{-11}$): `prop2OptimalMOFClamped` saturates at
$M = 100$, yet all-fiber deployment achieves strictly lower `lambdaObjective` than all-FSO
deployment ($M_{\mathrm{OF}} = 0$), so $(100, 8)$ is neither a $\mathcal{P}_3$ nor a
$\mathcal{P}_4$ maximizer. -/
theorem prop2_table2_N8_refutation {β : ℝ} (hβ : 0 < β) :
    let M : ℕ := 100; let K : ℕ := 10; let C_FSO : ℝ := 2; let N : ℝ := 8
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let δSq : ℝ := table2NoisePower
    let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825; let P_fh_FSO : ℝ := 0.3e-9
    let P_fh_OF : ℝ := 0.25e-9; let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    let κ1 := kappa1Repaired (M : ℝ) L2 α_FSO; let κ2 := kappa2 N C_FSO α_FSO α_OF
    let κ3 := kappa3 (M : ℝ) Γ_ep Γ_FSO; let κ4 := kappa4 N Γ_FSO Γ_OF
    prop2OptimalMOFClamped (M : ℝ) κ1 κ2 κ3 κ4 = (M : ℝ) ∧
      lambdaObjective (M : ℝ) (M : ℝ) N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO <
        lambdaObjective (M : ℝ) 0 N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ∧
      ¬ IsMaximizerP3Pos M (K : ℝ) B_s L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO (M : ℝ) N ∧
      ¬ IsMaximizerP4Pos M L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO (M : ℝ) N := by
  dsimp only
  have hclamp := (prop2UnconstrainedRoot_gt_M_example hβ).2.2
  set α := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
  have hα_eq : alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower = α := rfl
  rcases table2_base_eval β hβ with ⟨hα_pos, hL1, hL2, hαFSO, hΓep, hΓFSO, hΓOF, _, _⟩
  rw [hα_eq] at hα_pos hL2 hαFSO
  set s0 := (500 * β ^ 2) / ((400 / 3) * α)
  set s100 := (500 * β ^ 2) / (100 * α + 100 * (α / 65535))
  have hs0_pos : 0 < s0 := by dsimp [s0]; positivity
  have hs100_pos : 0 < s100 := by dsimp [s100]; positivity
  have hs100_lt : s100 < (4 / 3) * s0 := by
    have h43 : (4 / 3) * s0 = (500 * β ^ 2) / (100 * α) := by
      dsimp [s0]; field_simp [hα_pos.ne']; ring
    rw [h43]
    exact div_lt_div_of_pos_left (by positivity : (0 : ℝ) < 500 * β ^ 2)
      (by positivity) (by linarith)
  have hpow : (1 + s100) ^ 2 < (1 + s0) ^ 3 := by
    have h1 : (1 + s100) ^ 2 < (1 + (4 / 3) * s0) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
    have hdiff : (1 + s0) ^ 3 - (1 + (4 / 3) * s0) ^ 2 = s0 / 3 + (11 / 9) * s0 ^ 2 + s0 ^ 3 := by
      ring
    have hpos : 0 < s0 / 3 + (11 / 9) * s0 ^ 2 + s0 ^ 3 := by positivity
    linarith
  have hlog_lt : 2 * Real.log (1 + s100) < 3 * Real.log (1 + s0) := by
    have h := Real.log_lt_log (pow_pos (by linarith : 0 < 1 + s100) 2) hpow
    rw [Real.log_pow, Real.log_pow] at h; norm_num at h; exact h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pos : 0 < Real.log (1 + s0) := Real.log_pos (by linarith)
  have hlt : lambdaObjective 100 100 8 (500 * β ^ 2) (100 * α) (α / 3) α 103
      (9 / 500) (7 / 100) 2 <
    lambdaObjective 100 0 8 (500 * β ^ 2) (100 * α) (α / 3) α 103
      (9 / 500) (7 / 100) 2 := by
    rw [lambdaObjective_def, lambdaObjective_def,
      show (2 : ℝ) ^ ((8 : ℝ) * 2) - 1 = 65535 by norm_num]
    have h100 : 1 + 500 * β ^ 2 / (100 * α + (100 - 100) * (α / 3) + 100 * (α / 65535)) =
        1 + s100 := by dsimp [s100]; congr 2; ring
    have h0 : 1 + 500 * β ^ 2 / (100 * α + (100 - 0) * (α / 3) + 0 * (α / 65535)) = 1 + s0 := by
      dsimp [s0]; congr 2; ring
    rw [h100, h0, show (103 : ℝ) + (100 - 100) * (9 / 500) + 8 * 100 * (7 / 100) = 159 by norm_num,
      show (103 : ℝ) + (100 - 0) * (9 / 500) + 8 * 0 * (7 / 100) = 524 / 5 by norm_num,
      Real.logb, Real.logb, div_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnotP4 : ¬ IsMaximizerP4Pos 100 (500 * β ^ 2) (100 * α) (α / 3) α 103
      (9 / 500) (7 / 100) 2 100 8 := by
    intro hmax; rw [isMaximizerP4Pos_iff] at hmax
    have hle := hmax.2 0 8 ((isFeasibleP2Pos_iff 100 0 8).mpr (by norm_num))
    rw [p4Objective_def, p4Objective_def] at hle; exact not_lt_of_ge hle hlt
  have hnotP3 : ¬ IsMaximizerP3Pos 100 10 20e6 (500 * β ^ 2) (100 * α) (α / 3) α 103
      (9 / 500) (7 / 100) 2 100 8 :=
    not_isMaximizerP3Pos_of_not_isMaximizerP4Pos (by norm_num) (by norm_num) hnotP4
  refine ⟨hclamp, ?_, ?_, ?_⟩ <;>
    simp only [Nat.cast_ofNat, hL1, hL2, hαFSO, hα_eq, hΓep, hΓFSO, hΓOF]
  · exact hlt
  · exact hnotP3
  · exact hnotP4

/-! ### Part 2: Exact $N$-Derivative, Stationarity Gap, and Low-SINR Domain Failure -/

/-- Exact first derivative of `lambdaObjective` with respect to the capacity ratio $N$ for fixed
$M_{\mathrm{OF}}$. The factor $\ln 2$ cancels completely in the first numerator term. -/
theorem hasDerivAt_lambdaObjective_N
    {M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ}
    (hL1 : 0 < L1) (hC : 0 < C_FSO) (hN : 0 < N)
    (hD : 0 < L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1)))
    (hP : Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF ≠ 0) :
    let D := L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1))
    let P := Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF
    HasDerivAt (fun N' : ℝ ↦ lambdaObjective M M_OF N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO)
      ((P * ((L1 * M_OF * α_OF * C_FSO * (2 : ℝ) ^ (N * C_FSO)) /
            (D * (D + L1) * ((2 : ℝ) ^ (N * C_FSO) - 1) ^ 2)) -
          (M_OF * Γ_OF) * Real.logb 2 (1 + L1 / D)) / P ^ 2) N := by
  dsimp only
  set u := (2 : ℝ) ^ (N * C_FSO) - 1
  set D := L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / u)
  set P := Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hu_pos : 0 < u := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hN hC))
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hDL1_ne : D + L1 ≠ 0 := ne_of_gt (by linarith)
  have h1p_ne : 1 + L1 / D ≠ 0 := ne_of_gt (by linarith [div_pos hL1 hD])
  have hlin : HasDerivAt (fun x : ℝ ↦ x * C_FSO) C_FSO N := by
    simpa using (hasDerivAt_id N).mul_const C_FSO
  have hu_d := (HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 2) hlin).sub_const 1
  have hD_d := (((hasDerivAt_const N α_OF).div hu_d hu_pos.ne').const_mul M_OF).const_add
    (L2 + (M - M_OF) * α_FSO)
  have h1p_d := ((hasDerivAt_const N L1).div hD_d hD_ne).const_add 1
  have hlog_d := (h1p_d.log h1p_ne).div_const (Real.log 2)
  have hP_d : HasDerivAt (fun x : ℝ ↦ Γ_ep + (M - M_OF) * Γ_FSO + x * M_OF * Γ_OF)
      (M_OF * Γ_OF) N := by
    simpa [mul_assoc] using ((hasDerivAt_id N).mul_const (M_OF * Γ_OF)).const_add
      (Γ_ep + (M - M_OF) * Γ_FSO)
  have hfun : (fun N' : ℝ ↦ lambdaObjective M M_OF N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO) =
      (fun x : ℝ ↦ Real.log (1 + L1 / (L2 + (M - M_OF) * α_FSO +
        M_OF * (α_OF / ((2 : ℝ) ^ (x * C_FSO) - 1)))) / Real.log 2) /
      (fun x : ℝ ↦ Γ_ep + (M - M_OF) * Γ_FSO + x * M_OF * Γ_OF) := by
    ext x; rw [lambdaObjective_def, Real.logb]; rfl
  rw [hfun]
  refine (hlog_d.div hP_d hP).congr_deriv ?_
  have h1p_eq : 1 + L1 / D = (D + L1) / D := by field_simp [hD_ne]
  have hu_def : (2 : ℝ) ^ (N * C_FSO) - 1 = u := rfl
  have hD_def : L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / u) = D := rfl
  rw [Real.logb]; set Lg := Real.log (1 + L1 / D)
  change ((_ * P - (Lg / Real.log 2) * (M_OF * Γ_OF)) / P ^ 2) = _
  dsimp only [Pi.div_apply]
  rw [hu_def, hD_def, h1p_eq]; field_simp [hD_ne, hDL1_ne, hu_pos.ne', hlog2, hP]; ring

private theorem rpow_25_8_bounds :
    (8 : ℝ) * (109 / 100) < (2 : ℝ) ^ ((25 : ℝ) / 8) ∧
      (2 : ℝ) ^ ((25 : ℝ) / 8) < (8 : ℝ) * (1091 / 1000) := by
  have hpow8 : ((2 : ℝ) ^ ((25 : ℝ) / 8)) ^ 8 = (2 : ℝ) ^ 25 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((25 : ℝ) / 8)) 8, ← Real.rpow_mul (by norm_num),
      show ((25 : ℝ) / 8) * ((8 : ℕ) : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact ⟨lt_of_pow_lt_pow_left₀ 8 (by positivity) (by rw [hpow8]; norm_num),
    lt_of_pow_lt_pow_left₀ 8 (by norm_num) (by rw [hpow8]; norm_num)⟩

private theorem table2_prop1_deriv_pos_on_Icc {β : ℝ} (hβ : 0 < β)
    (hr_lo : 887 < (500 * β ^ 2) / alphaOF 10 0.1 0.5 β table2NoisePower)
    (hr_hi : (500 * β ^ 2) / alphaOF 10 0.1 0.5 β table2NoisePower < 1001) :
    let α := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
    ∀ N' ∈ Set.Icc (3 / 2 : ℝ) (25 / 16),
      0 < deriv (fun N : ℝ ↦ lambdaObjective 100 48 N (500 * β ^ 2) (100 * α) (α / 3) α
        103 (9 / 500) (7 / 100) 2) N' := by
  dsimp only
  set α := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
  have hα_pos : 0 < α :=
    alphaOF_pos (by norm_num) (by norm_num) (by norm_num) hβ table2NoisePower_pos
  set r := (500 * β ^ 2) / α
  have hr_eq : 500 * β ^ 2 = r * α := by dsimp [r]; field_simp [hα_pos.ne']
  intro N' hN'
  have h2N_lo : (8 : ℝ) ≤ (2 : ℝ) ^ (N' * 2) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ ((3 / 2 : ℝ) * 2) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hN'.1])
  have h2N_hi : (2 : ℝ) ^ (N' * 2) < 8 * (1091 / 1000) :=
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hN'.2]))
      rpow_25_8_bounds.2
  set u := (2 : ℝ) ^ (N' * 2) - 1
  have hu_lo : (7 : ℝ) ≤ u := by dsimp [u]; linarith
  have hu_hi : u < (7.728 : ℝ) := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  set d := 352 / 3 + 48 / u
  have hd_lo : (123.5 : ℝ) < d := by
    have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 48) hu_pos hu_hi; dsimp [d]; linarith
  have hd_hi : d ≤ 2608 / 21 := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 48) (by norm_num) hu_lo
    dsimp [d]; linarith
  have hd_pos : 0 < d := by linarith
  set D := 100 * α + (100 - 48) * (α / 3) + 48 * (α / u)
  have hD_eq : D = d * α := by dsimp [D, d]; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  set P := (103 : ℝ) + (100 - 48) * (9 / 500) + N' * 48 * (7 / 100)
  have hP_lo : (108.976 : ℝ) ≤ P := by dsimp [P]; linarith [hN'.1]
  have hP_pos : 0 < P := by linarith
  rw [(hasDerivAt_lambdaObjective_N (by positivity) (by norm_num) (by linarith [hN'.1])
    hD_pos hP_pos.ne').deriv]
  refine div_pos ?_ (sq_pos_of_pos hP_pos)
  have hrat_eq :
      (500 * β ^ 2 * 48 * α * 2 * (2 : ℝ) ^ (N' * 2)) / (D * (D + 500 * β ^ 2) * u ^ 2) =
        (96 * r * (u + 1)) / (d * (d + r) * u ^ 2) := by
    rw [hD_eq, hr_eq, show (2 : ℝ) ^ (N' * 2) = u + 1 by dsimp [u]; ring]
    field_simp [hα_pos.ne', hd_pos.ne', hu_pos.ne']; ring
  have harg_eq : 1 + 500 * β ^ 2 / D = 1 + r / d := by
    rw [hD_eq, hr_eq]; field_simp [hα_pos.ne', hd_pos.ne']
  have hterm1_gt : (10.76 : ℝ) < P * ((96 * r * (u + 1)) / (d * (d + r) * u ^ 2)) := by
    have h1 : (887 : ℝ) / (2608 / 21 + 887) < r / (d + r) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    have h2 : (8.728 : ℝ) / (7.728 ^ 2) < (u + 1) / u ^ 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hu_pos)]; nlinarith
    have h3 : (1 : ℝ) / (2608 / 21) ≤ 1 / d := one_div_le_one_div_of_le hd_pos hd_hi
    have heq : (96 * r * (u + 1)) / (d * (d + r) * u ^ 2) =
        96 * (r / (d + r)) * (1 / d) * ((u + 1) / u ^ 2) := by field_simp
    rw [heq]
    have ha : 96 * (887 / (2608 / 21 + 887)) < 96 * (r / (d + r)) := by linarith
    have hb : 96 * (887 / (2608 / 21 + 887)) * (1 / (2608 / 21)) <
        96 * (r / (d + r)) * (1 / d) := by nlinarith
    have hc : 96 * (887 / (2608 / 21 + 887)) * (1 / (2608 / 21)) * (8.728 / 7.728 ^ 2) <
        96 * (r / (d + r)) * (1 / d) * ((u + 1) / u ^ 2) := by nlinarith
    nlinarith
  have harg_lt : 1 + r / d < (2 : ℝ) ^ ((16 : ℝ) / 5) := by
    have hle91 : 1 + r / d < 9.11 := by
      have : r / d < 1001 / 123.5 := by rw [div_lt_div_iff₀ hd_pos (by norm_num)]; nlinarith
      linarith
    have h91 : (9.11 : ℝ) < (2 : ℝ) ^ ((16 : ℝ) / 5) := by
      refine lt_of_pow_lt_pow_left₀ 5 (by positivity) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((16 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num),
        show ((16 : ℝ) / 5) * ((5 : ℕ) : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact hle91.trans h91
  have hlog_lt : Real.logb 2 (1 + r / d) < 16 / 5 :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mpr harg_lt
  change 0 < P * ((500 * β ^ 2 * 48 * α * 2 * (2 : ℝ) ^ (N' * 2)) /
      (D * (D + 500 * β ^ 2) * u ^ 2)) - (48 * (7 / 100)) * Real.logb 2 (1 + 500 * β ^ 2 / D)
  rw [hrat_eq, harg_eq]; linarith

private theorem table2_prop1_Nrep_in_Ioo {L1 lam2 L_lo L_hi : ℝ}
    (hL_lo : L_lo < Real.logb 2 (lam2 / L1)) (hL_hi : Real.logb 2 (lam2 / L1) < L_hi)
    (hL_lo_ge : (-31 / 10 : ℝ) ≤ L_lo) (hL_hi_le : L_hi ≤ (-29 / 10 : ℝ)) :
    let lam3 := 22 / (9 * Real.log 2)
    let lam1 := lambda1Exact L1 lam2 (12992 / 125) 2 (7 / 100) 48
    (3 / 2 : ℝ) < prop1OptimalNRepaired 2 L1 lam1 lam2 lam3 ∧
      prop1OptimalNRepaired 2 L1 lam1 lam2 lam3 < 25 / 16 := by
  dsimp only
  set lam3 := 22 / (9 * Real.log 2)
  set lam1 := lambda1Exact L1 lam2 (12992 / 125) 2 (7 / 100) 48
  set L := Real.logb 2 (lam2 / L1)
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_gt : (0.693147 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_lt : Real.log 2 < (0.693148 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlam3_lo : (3.5265 : ℝ) < lam3 := by dsimp [lam3]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hlam3_hi : lam3 < (3.5267 : ℝ) := by dsimp [lam3]; rw [div_lt_iff₀ (by positivity)]; linarith
  have h1log_lo : (1.44269 : ℝ) < 1 / Real.log 2 := by rw [lt_div_iff₀ hlog_pos]; linarith
  have h1log_hi : 1 / Real.log 2 < (1.44270 : ℝ) := by rw [div_lt_iff₀ hlog_pos]; linarith
  have hlam1_lo : (61.2 : ℝ) < lam1 := by dsimp [lam1]; rw [lambda1Exact_def]; linarith
  have hlam1_hi : lam1 < (61.5 : ℝ) := by dsimp [lam1]; rw [lambda1Exact_def]; linarith
  set P := 4 * (1 - lam3) * L
  have hP_lo : (29.3 : ℝ) < P := by dsimp [P]; nlinarith
  have hP_hi : P < (31.34 : ℝ) := by dsimp [P]; nlinarith
  have hdisc : 0 ≤ lam1 ^ 2 - P := by nlinarith
  set S := Real.sqrt (lam1 ^ 2 - P)
  have hS_lo : (60.9 : ℝ) < S := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hS_lt : S < lam1 := (Real.sqrt_lt' (by linarith)).mpr (by linarith)
  have hden_eq : (2 / Real.log 2) * (1 - 1 / lam3) = 2 * (1 / Real.log 2) - 9 / 11 := by
    dsimp [lam3]; field_simp [hlog_pos.ne']; ring
  have hden_lo : (2.067 : ℝ) < (2 / Real.log 2) * (1 - 1 / lam3) := by rw [hden_eq]; linarith
  have hden_hi : (2 / Real.log 2) * (1 - 1 / lam3) < (2.068 : ℝ) := by rw [hden_eq]; linarith
  have hrat_chi : prop1ChiRepaired L1 lam1 lam2 lam3 =
      P / (((2 / Real.log 2) * (1 - 1 / lam3)) * (lam1 + S)) := by
    rw [prop1ChiRepaired_def]
    have hdiff : (lam1 - S) * (lam1 + S) = P := by
      have hsq : S ^ 2 = lam1 ^ 2 - P := Real.sq_sqrt hdisc
      nlinarith
    rw [div_eq_div_iff (by linarith) (mul_ne_zero (by linarith) (by linarith))]
    calc (lam1 - S) * (((2 / Real.log 2) * (1 - 1 / lam3)) * (lam1 + S))
        = ((2 / Real.log 2) * (1 - 1 / lam3)) * ((lam1 - S) * (lam1 + S)) := by ring
      _ = P * ((2 / Real.log 2) * (1 - 1 / lam3)) := by rw [hdiff]; ring
  have hchi_lo : (1 : ℝ) / (8 * (109 / 100)) < prop1ChiRepaired L1 lam1 lam2 lam3 := by
    rw [hrat_chi, div_lt_div_iff₀ (by norm_num) (by nlinarith)]; nlinarith
  have hchi_hi : prop1ChiRepaired L1 lam1 lam2 lam3 < 1 / 8 := by
    rw [hrat_chi, div_lt_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
  have hchi_pos : 0 < prop1ChiRepaired L1 lam1 lam2 lam3 := lt_trans (by norm_num) hchi_lo
  have hpow25 : (2 : ℝ) ^ (-(25 : ℝ) / 8) < prop1ChiRepaired L1 lam1 lam2 lam3 := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
    have hinv := inv_strictAnti₀ (by norm_num) rpow_25_8_bounds.1
    exact lt_trans (by simpa [one_div] using hinv) hchi_lo
  have hpow3 : prop1ChiRepaired L1 lam1 lam2 lam3 < (2 : ℝ) ^ (-(3 : ℝ)) := by
    rw [show -(3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num; exact hchi_hi
  rw [prop1OptimalNRepaired_def]
  have hlog_gt' : -(25 : ℝ) / 8 < Real.logb 2 (prop1ChiRepaired L1 lam1 lam2 lam3) := by
    rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := -25 / 8)]
    exact Real.logb_lt_logb (by norm_num) (by positivity) hpow25
  have hlog_lt' : Real.logb 2 (prop1ChiRepaired L1 lam1 lam2 lam3) < -3 := by
    rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := -3)]
    exact Real.logb_lt_logb (by norm_num) hchi_pos hpow3
  constructor <;> linarith

private theorem prop1_not_stationary_case {β : ℝ} (hβ : 0 < β) (L_lo L_hi : ℝ)
    (hr_lo : 887 < (500 * β ^ 2) / alphaOF 10 0.1 0.5 β table2NoisePower)
    (hr_hi : (500 * β ^ 2) / alphaOF 10 0.1 0.5 β table2NoisePower < 1001)
    (hL_lo : L_lo < Real.logb 2 (((352 / 3) * alphaOF 10 0.1 0.5 β table2NoisePower) /
      (500 * β ^ 2)))
    (hL_hi : Real.logb 2 (((352 / 3) * alphaOF 10 0.1 0.5 β table2NoisePower) /
      (500 * β ^ 2)) < L_hi)
    (hL_lo_ge : (-31 / 10 : ℝ) ≤ L_lo) (hL_hi_le : L_hi ≤ (-29 / 10 : ℝ)) :
    let L1 := paramL1 (100 : ℝ) 0.1 0.5 β
    let L2 := paramL2 (100 : ℝ) (10 : ℝ) 0.1 0.5 β table2NoisePower
    let α_FSO := alphaFSO (10 : ℝ) 0.1 0.5 β table2NoisePower 2
    let α_OF := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
    let Γ_ep := gammaEp (10 : ℝ) 0.1 0.5 (fun _ : Fin 100 ↦ 0.2) (fun _ : Fin 100 ↦ 0.825)
    let Γ_FSO := gammaFSO 20e6 2 0.3e-9 0.003
    let Γ_OF := gammaOF 20e6 2 0.25e-9 0.03
    let lam2 := lambda2 (100 : ℝ) (48 : ℝ) L2 α_FSO; let lam3 := lambda3 lam2 α_OF (48 : ℝ)
    let lam4 := lambda4 (100 : ℝ) (48 : ℝ) Γ_ep Γ_FSO
    let lam1_e := lambda1Exact L1 lam2 lam4 2 Γ_OF (48 : ℝ)
    let Nrep := prop1OptimalNRepaired 2 L1 lam1_e lam2 lam3
    (3 / 2 : ℝ) < Nrep ∧ Nrep < 25 / 16 ∧
      0 < deriv (fun N' : ℝ ↦
        lambdaObjective (100 : ℝ) (48 : ℝ) N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF 2) Nrep ∧
      lambdaObjective (100 : ℝ) (48 : ℝ) Nrep L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF 2 <
        lambdaObjective (100 : ℝ) (48 : ℝ) (25 / 16) L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF 2 := by
  dsimp only
  set α := alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower
  have hα_eq : alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower = α := rfl
  rcases table2_base_eval β hβ with ⟨hα_pos, hL1, hL2, hαFSO, hΓep, hΓFSO, hΓOF, _, _⟩
  rw [hα_eq] at hα_pos hL2 hαFSO
  have hlam2 : lambda2 (100 : ℝ) 48 (100 * α) (α / 3) = (352 / 3) * α := by rw [lambda2_def]; ring
  have hlam4 : lambda4 (100 : ℝ) 48 103 (9 / 500) = 12992 / 125 := by norm_num [lambda4_def]
  have hlam3 : lambda3 ((352 / 3) * α) α 48 = 22 / (9 * Real.log 2) := by
    rw [lambda3_def]; field_simp [hα_pos.ne']; ring
  simp only [hL1, hL2, hαFSO, hΓep, hΓFSO, hΓOF, hlam2, hlam4, hlam3]
  have hbounds := table2_prop1_Nrep_in_Ioo hL_lo hL_hi hL_lo_ge hL_hi_le
  have hderiv := table2_prop1_deriv_pos_on_Icc hβ hr_lo hr_hi
  set f : ℝ → ℝ := fun N' ↦ lambdaObjective 100 48 N' (500 * β ^ 2) (100 * α) (α / 3) α
    103 (9 / 500) (7 / 100) 2
  have hcont : ContinuousOn f (Set.Icc (3 / 2) (25 / 16)) := by
    intro N' hN'
    have hu_pos : 0 < (2 : ℝ) ^ (N' * 2) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith [hN'.1]))
    have hD_pos : 0 < 100 * α + (100 - 48) * (α / 3) + 48 * (α / ((2 : ℝ) ^ (N' * 2) - 1)) := by
      have := div_pos hα_pos hu_pos; linarith
    exact (hasDerivAt_lambdaObjective_N (by positivity) (by norm_num) (by linarith [hN'.1])
      hD_pos (by linarith [hN'.1])).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Set.Icc (3 / 2) (25 / 16)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦ hderiv x (interior_subset hx)
  set Nrep := prop1OptimalNRepaired 2 (500 * β ^ 2)
    (lambda1Exact (500 * β ^ 2) ((352 / 3) * α) (12992 / 125) 2 (7 / 100) 48)
    ((352 / 3) * α) (22 / (9 * Real.log 2))
  exact ⟨hbounds.1, hbounds.2, hderiv Nrep ⟨hbounds.1.le, hbounds.2.le⟩,
    hmono ⟨hbounds.1.le, hbounds.2.le⟩ ⟨by norm_num, le_rfl⟩ hbounds.2⟩

/-- Stationarity gap of the repaired capacity-ratio formula `prop1OptimalNRepaired` on the
benchmark configuration ($M = 100$, $K = 10$, $M_{\mathrm{OF}} = 48$, $C_{\mathrm{FSO}} = 2$,
$\delta^2 = \mathrm{table2NoisePower}$) at both $\beta = 1$ and $\beta = 10^{-11}$: the repaired
root lies in $(3/2, 25/16)$, the exact $N$-derivative of `lambdaObjective` is strictly positive
there, and $N = 25/16$ achieves strictly higher objective. -/
theorem prop1OptimalNRepaired_not_stationary_table2 :
    let M : ℕ := 100; let K : ℕ := 10; let M_OF : ℕ := 48; let C_FSO : ℝ := 2
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let δSq : ℝ := table2NoisePower
    let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825; let P_fh_FSO : ℝ := 0.3e-9
    let P_fh_OF : ℝ := 0.25e-9; let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    let lam4 := lambda4 (M : ℝ) (M_OF : ℝ) Γ_ep Γ_FSO
    (let β : ℝ := 1
     let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
     let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
     let lam2 := lambda2 (M : ℝ) (M_OF : ℝ) L2 α_FSO; let lam3 := lambda3 lam2 α_OF (M_OF : ℝ)
     let lam1_e := lambda1Exact L1 lam2 lam4 C_FSO Γ_OF (M_OF : ℝ)
     let Nrep := prop1OptimalNRepaired C_FSO L1 lam1_e lam2 lam3
     (3 / 2 : ℝ) < Nrep ∧ Nrep < 25 / 16 ∧
       0 < deriv (fun N' : ℝ ↦
         lambdaObjective (M : ℝ) (M_OF : ℝ) N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO) Nrep ∧
       lambdaObjective (M : ℝ) (M_OF : ℝ) Nrep L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO <
         lambdaObjective (M : ℝ) (M_OF : ℝ) (25 / 16) L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO) ∧
    (let β : ℝ := 1e-11
     let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
     let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
     let lam2 := lambda2 (M : ℝ) (M_OF : ℝ) L2 α_FSO; let lam3 := lambda3 lam2 α_OF (M_OF : ℝ)
     let lam1_e := lambda1Exact L1 lam2 lam4 C_FSO Γ_OF (M_OF : ℝ)
     let Nrep := prop1OptimalNRepaired C_FSO L1 lam1_e lam2 lam3
     (3 / 2 : ℝ) < Nrep ∧ Nrep < 25 / 16 ∧
       0 < deriv (fun N' : ℝ ↦
         lambdaObjective (M : ℝ) (M_OF : ℝ) N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO) Nrep ∧
       lambdaObjective (M : ℝ) (M_OF : ℝ) Nrep L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO <
         lambdaObjective (M : ℝ) (M_OF : ℝ) (25 / 16) L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO) := by
  dsimp only; have hδ := table2NoisePower_bounds
  have hpow3 : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by
    rw [show -(3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  constructor
  · set α := alphaOF 10 0.1 0.5 1 table2NoisePower
    have hα : α = 0.5 + table2NoisePower := by dsimp [α]; rw [alphaOF_def]; ring
    have hαp : 0 < α := by linarith only [hα, hδ.1]
    have hrat_lo : (2 : ℝ) ^ (-(31 : ℝ) / 10) < ((352 / 3) * α) / (500 * (1 : ℝ) ^ 2) := by
      have h1 : (2 : ℝ) ^ (-(31 : ℝ) / 10) < 352 / 3000 := by
        rw [neg_div, Real.rpow_neg (by norm_num), inv_lt_comm₀ (by positivity) (by norm_num)]
        refine lt_of_pow_lt_pow_left₀ 10 (by positivity) ?_
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((31 : ℝ) / 10)) 10, ← Real.rpow_mul (by norm_num),
          show ((31 : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((31 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      exact h1.trans (by linarith only [hα, hδ.1])
    have hrat_hi : ((352 / 3) * α) / (500 * (1 : ℝ) ^ 2) < (2 : ℝ) ^ (-(3 : ℝ)) := by
      rw [hpow3]; linarith only [hα, hδ.2]
    refine prop1_not_stationary_case (β := 1) (by norm_num) (-31 / 10) (-3)
      (by rw [lt_div_iff₀ hαp]; linarith only [hα, hδ.2])
      (by rw [div_lt_iff₀ hαp]; linarith only [hα, hδ.1]) ?_ ?_ (by norm_num) (by norm_num)
    · rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := -31 / 10)]
      exact Real.logb_lt_logb (by norm_num) (by positivity) hrat_lo
    · rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := -3)]
      exact Real.logb_lt_logb (by norm_num) (by positivity) hrat_hi
  · set α := alphaOF 10 0.1 0.5 1e-11 table2NoisePower
    have hα : α = (0.5e-11 + table2NoisePower) * 1e-11 := by dsimp [α]; rw [alphaOF_def]; ring
    have hαp : 0 < α := by linarith only [hα, hδ.1]
    have hrat_lo : (2 : ℝ) ^ (-(3 : ℝ)) < ((352 / 3) * α) / (500 * (1e-11 : ℝ) ^ 2) := by
      rw [hpow3, lt_div_iff₀ (by positivity)]; linarith only [hα, hδ.1]
    have hrat_hi : ((352 / 3) * α) / (500 * (1e-11 : ℝ) ^ 2) < (2 : ℝ) ^ (-(29 : ℝ) / 10) := by
      have h1 : ((352 / 3) * α) / (500 * (1e-11 : ℝ) ^ 2) < 133 / 1000 := by
        rw [div_lt_iff₀ (by positivity)]; linarith only [hα, hδ.2]
      have h2 : (133 : ℝ) / 1000 < (2 : ℝ) ^ (-(29 : ℝ) / 10) := by
        rw [neg_div, Real.rpow_neg (by norm_num), lt_inv_comm₀ (by norm_num) (by positivity)]
        refine lt_of_pow_lt_pow_left₀ 10 (by norm_num) ?_
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((29 : ℝ) / 10)) 10, ← Real.rpow_mul (by norm_num),
          show ((29 : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((29 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      exact h1.trans h2
    refine prop1_not_stationary_case (β := 1e-11) (by norm_num) (-3) (-29 / 10)
      (by rw [lt_div_iff₀ hαp]; linarith only [hα, hδ.2])
      (by rw [div_lt_iff₀ hαp]; linarith only [hα, hδ.1]) ?_ ?_ (by norm_num) (by norm_num)
    · rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := -3)]
      exact Real.logb_lt_logb (by norm_num) (by positivity) hrat_lo
    · rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := -29 / 10)]
      exact Real.logb_lt_logb (by norm_num) (by positivity) hrat_hi

/-- Whenever $0 < L_1 < \lambda_2$ and $\lambda_3 > 1$, the repaired quadratic root
`prop1ChiRepaired` is strictly negative (outside the positive real domain of $\log_2$). -/
theorem prop1ChiRepaired_neg_of_lt
    {L1 lam1 lam2 lam3 : ℝ} (hL1 : 0 < L1) (hlt : L1 < lam2) (hlam3 : 1 < lam3) :
    prop1ChiRepaired L1 lam1 lam2 lam3 < 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_pos : 0 < Real.logb 2 (lam2 / L1) :=
    Real.logb_pos (by norm_num) ((one_lt_div hL1).mpr hlt)
  have hneg : 4 * (1 - lam3) * Real.logb 2 (lam2 / L1) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) hlogb_pos
  have hlt_sqrt : lam1 < Real.sqrt (lam1 ^ 2 - 4 * (1 - lam3) * Real.logb 2 (lam2 / L1)) := by
    by_cases h1 : lam1 ≤ 0
    · exact lt_of_le_of_lt h1 (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg lam1]))
    · push Not at h1; rw [Real.lt_sqrt h1.le]; linarith
  have hden_pos : 0 < (2 / Real.log 2) * (1 - 1 / lam3) :=
    mul_pos (div_pos (by norm_num) hlog2) (by linarith [(div_lt_one (by linarith)).mpr hlam3])
  rw [prop1ChiRepaired_def]; exact div_neg_of_neg_of_pos (by linarith) hden_pos

/-- Low-path-loss domain-failure counterexample on the benchmark configuration ($\beta = 10^{-13}$,
$M = 100$, $K = 10$, $M_{\mathrm{OF}} = 48$, $C_{\mathrm{FSO}} = 2$,
$\delta^2 = \mathrm{table2NoisePower}$): all standing hypotheses hold, $L_1 < \lambda_2$, and
`prop1ChiRepaired < 0` lies outside the positive domain of $\log_2$, whereas `lambdaObjective` is
strictly positive and differentiable at $N = 2$. -/
theorem prop1ChiRepaired_realisticLowBeta_neg_counterexample :
    let M : ℕ := 100; let K : ℕ := 10; let M_OF : ℕ := 48; let C_FSO : ℝ := 2
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let β : ℝ := 1e-13
    let δSq : ℝ := table2NoisePower; let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
    let P_fh_FSO : ℝ := 0.3e-9; let P_fh_OF : ℝ := 0.25e-9
    let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    let lam2 := lambda2 (M : ℝ) (M_OF : ℝ) L2 α_FSO; let lam3 := lambda3 lam2 α_OF (M_OF : ℝ)
    let lam4 := lambda4 (M : ℝ) (M_OF : ℝ) Γ_ep Γ_FSO
    let lam1_e := lambda1Exact L1 lam2 lam4 C_FSO Γ_OF (M_OF : ℝ)
    0 < M ∧ 0 < K ∧ M_OF ≤ M ∧ 0 < C_FSO ∧ 0 < β ∧ 0 < δSq ∧
      μ_FSO ≤ μ_OF ∧ P_fh_OF ≤ P_fh_FSO ∧
      L1 < lam2 ∧ prop1ChiRepaired L1 lam1_e lam2 lam3 < 0 ∧
      0 < lambdaObjective (M : ℝ) (M_OF : ℝ) 2 L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ∧
      DifferentiableAt ℝ (fun N' : ℝ ↦
        lambdaObjective (M : ℝ) (M_OF : ℝ) N' L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO) 2 := by
  dsimp only; have hδ := table2NoisePower_bounds
  set α := alphaOF (10 : ℝ) 0.1 0.5 1e-13 table2NoisePower
  have hα_eq : alphaOF (10 : ℝ) 0.1 0.5 1e-13 table2NoisePower = α := rfl
  rcases table2_base_eval 1e-13 (by norm_num) with
    ⟨hα_pos, hL1, hL2, hαFSO, hΓep, hΓFSO, hΓOF, _, _⟩
  rw [hα_eq] at hα_pos hL2 hαFSO
  have hlam2 : lambda2 (100 : ℝ) 48 (100 * α) (α / 3) = (352 / 3) * α := by rw [lambda2_def]; ring
  have hlam4 : lambda4 (100 : ℝ) 48 103 (9 / 500) = 12992 / 125 := by norm_num [lambda4_def]
  have hlam3 : lambda3 ((352 / 3) * α) α 48 = 22 / (9 * Real.log 2) := by
    rw [lambda3_def]; field_simp [hα_pos.ne']; ring
  have hα_val : α = (0.5e-13 + table2NoisePower) * 1e-13 := by dsimp [α]; rw [alphaOF_def]; ring
  have hlt : 500 * (1e-13 : ℝ) ^ 2 < (352 / 3) * α := by linarith only [hα_val, hδ.1]
  have hlam3_gt1 : (1 : ℝ) < 22 / (9 * Real.log 2) := by
    have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    rw [one_lt_div (by positivity)]; linarith [Real.log_two_lt_d9]
  have hD_pos : 0 < 100 * α + (100 - 48) * (α / 3) + 48 * (α / ((2 : ℝ) ^ ((2 : ℝ) * 2) - 1)) := by
    rw [show (2 : ℝ) ^ ((2 : ℝ) * 2) - 1 = 15 by norm_num]; positivity
  have hP_pos : 0 < (103 : ℝ) + (100 - 48) * (9 / 500) + 2 * 48 * (7 / 100) := by norm_num
  have hobj_pos : 0 < lambdaObjective 100 48 2 (500 * (1e-13 : ℝ) ^ 2) (100 * α) (α / 3) α
      103 (9 / 500) (7 / 100) 2 := by
    rw [lambdaObjective_def]
    have hdiv : 0 < (500 * (1e-13 : ℝ) ^ 2) /
        (100 * α + (100 - 48) * (α / 3) + 48 * (α / ((2 : ℝ) ^ ((2 : ℝ) * 2) - 1))) :=
      div_pos (by positivity) hD_pos
    exact div_pos (Real.logb_pos (by norm_num) (by linarith)) hP_pos
  have hdiff : DifferentiableAt ℝ (fun N' : ℝ ↦
      lambdaObjective 100 48 N' (500 * (1e-13 : ℝ) ^ 2) (100 * α) (α / 3) α
        103 (9 / 500) (7 / 100) 2) 2 :=
    (hasDerivAt_lambdaObjective_N (by positivity) (by norm_num) (by norm_num)
      hD_pos hP_pos.ne').differentiableAt
  simp only [Nat.cast_ofNat, hL1, hL2, hαFSO, hα_eq, hΓep, hΓFSO, hΓOF, hlam2, hlam4, hlam3]
  exact ⟨by decide, by decide, by decide, by norm_num, by norm_num, table2NoisePower_pos,
    by norm_num, by norm_num, hlt, prop1ChiRepaired_neg_of_lt (by positivity) hlt hlam3_gt1,
    hobj_pos, hdiff⟩

/-! ### Part 3: Strict Monotonicity of Uplink SINR and Achievable Rates -/

private theorem apQuantizationDistortion_le_of_le_N {M K M_FSO : ℕ}
    {C_FSO ρ_u N₁ N₂ : ℝ} {η : Fin K → ℝ} {β : Fin M → Fin K → ℝ} {δSq : Fin M → ℝ}
    (hC : 0 < C_FSO) (hN₁ : 0 < N₁) (hN : N₁ ≤ N₂)
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k) (hδ : ∀ m, 0 ≤ δSq m) (m : Fin M) :
    apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N₂) m ≤
      apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N₁) m := by
  simp only [apQuantizationDistortion_def, optimalQuantizationDistortion_def,
    apFronthaulCapacity_def, fiberFronthaulCapacity_def]
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_left
      (add_nonneg (mul_nonneg hρ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k) (hβ m k))) (hδ m))
      (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hN₁ hC)))
      (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hN hC.le)) 1)

private theorem apQuantizationDistortion_lt_of_lt_N {M K M_FSO : ℕ}
    {C_FSO ρ_u N₁ N₂ : ℝ} {η : Fin K → ℝ} {β : Fin M → Fin K → ℝ} {δSq : Fin M → ℝ}
    (hC : 0 < C_FSO) (hN₁ : 0 < N₁) (hN : N₁ < N₂)
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    {m : Fin M} (hm : M_FSO ≤ m.1) (hδm : 0 < δSq m) :
    apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N₂) m <
      apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N₁) m := by
  simp only [apQuantizationDistortion_def, optimalQuantizationDistortion_def,
    apFronthaulCapacity_of_le M_FSO C_FSO _ hm, fiberFronthaulCapacity_def]
  have hsig : 0 ≤ ρ_u * ∑ k : Fin K, η k * β m k :=
    mul_nonneg hρ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hη k) (hβ m k))
  exact div_lt_div_of_pos_left (by linarith)
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (mul_pos hN₁ hC)))
    (sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (mul_lt_mul_of_pos_right hN hC)) 1)

private theorem uplinkSINR_le_of_le_N {M K M_FSO : ℕ}
    {C_FSO ρ_u N₁ N₂ : ℝ} {η : Fin K → ℝ} {β : Fin M → Fin K → ℝ} {δSq : Fin M → ℝ}
    (hC : 0 < C_FSO) (hN₁ : 0 < N₁) (hN : N₁ ≤ N₂)
    (hρ : 0 ≤ ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k) (hδ : ∀ m, 0 ≤ δSq m) (k : Fin K) :
    uplinkSINR ρ_u η β δSq
        (apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N₁)) k ≤
      uplinkSINR ρ_u η β δSq
        (apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N₂)) k := by
  have hN₂ : 0 < N₂ := lt_of_lt_of_le hN₁ hN
  have hC₂ : ∀ m : Fin M, 0 < apFronthaulCapacity M_FSO C_FSO N₂ m := fun m ↦ by
    rw [apFronthaulCapacity_def, fiberFronthaulCapacity_def]
    split_ifs
    · exact hC
    · exact mul_pos hN₂ hC
  have hD₂ := apQuantizationDistortion_nonneg hρ hη hβ hδ hC₂
  rw [uplinkSINR_def, uplinkSINR_def]
  by_cases hnum0 : ρ_u * η k * (∑ m : Fin M, β m k) ^ 2 = 0
  · simp [hnum0]
  · have hρ_pos : 0 < ρ_u := hρ.lt_of_ne' (fun h ↦ hnum0 (by simp [h]))
    have hηk_pos : 0 < η k := (hη k).lt_of_ne' (fun h ↦ hnum0 (by simp [h]))
    have ⟨m₀, hm₀⟩ : ∃ m : Fin M, 0 < β m k := by
      by_contra hall; push Not at hall
      exact hnum0 (by simp [Finset.sum_eq_zero fun m _ ↦ le_antisymm (hall m) (hβ m k)])
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hρ (hη k)) (sq_nonneg _))
      (uplinkSINR_denominator_pos hρ hη hβ hδ hD₂ ⟨m₀, hm₀, Or.inr ⟨k, hρ_pos, hηk_pos, hm₀⟩⟩)
      (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
        (by linarith [apQuantizationDistortion_le_of_le_N (M_FSO := M_FSO) hC hN₁ hN hρ hη hβ hδ m])
        (hβ m k))

/-- Strict monotonicity of `uplinkSINR` with respect to the fiber-to-FSO capacity ratio $N > 0$
for any user $k$ with positive power control $\eta_k > 0$ and positive fading $\beta_{m_0 k} > 0$
to at least one optical-fiber access point $m_0 \ge M_{\mathrm{FSO}}$. -/
theorem uplinkSINR_strictMonoOn_N {M K M_FSO : ℕ}
    {C_FSO ρ_u : ℝ} {η : Fin K → ℝ} {β : Fin M → Fin K → ℝ} {δSq : Fin M → ℝ}
    (hC : 0 < C_FSO) (hρ : 0 < ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 < δSq m) {k : Fin K} (hηk : 0 < η k)
    (hm : ∃ m : Fin M, M_FSO ≤ m.1 ∧ 0 < β m k) :
    StrictMonoOn (fun N : ℝ ↦
      uplinkSINR ρ_u η β δSq
        (apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N)) k)
      (Set.Ioi 0) := by
  intro N₁ hN₁ N₂ hN₂ hN; rw [Set.mem_Ioi] at hN₁ hN₂; dsimp only
  rcases hm with ⟨m₀, hm₀_ge, hm₀_pos⟩
  have hC₂ : ∀ m : Fin M, 0 < apFronthaulCapacity M_FSO C_FSO N₂ m := fun m ↦ by
    rw [apFronthaulCapacity_def, fiberFronthaulCapacity_def]
    split_ifs
    · exact hC
    · exact mul_pos hN₂ hC
  have hD₂ := apQuantizationDistortion_nonneg hρ.le hη hβ (fun m ↦ (hδ m).le) hC₂
  rw [uplinkSINR_def, uplinkSINR_def]
  have hnum_pos : 0 < ρ_u * η k * (∑ m : Fin M, β m k) ^ 2 :=
    mul_pos (mul_pos hρ hηk) (sq_pos_of_pos
      (Finset.sum_pos' (fun m _ ↦ hβ m k) ⟨m₀, Finset.mem_univ m₀, hm₀_pos⟩))
  have hle (m : Fin M) :=
    apQuantizationDistortion_le_of_le_N (M_FSO := M_FSO) hC hN₁ hN.le hρ.le hη hβ
      (fun m ↦ (hδ m).le) m
  have hlt := apQuantizationDistortion_lt_of_lt_N hC hN₁ hN hρ.le hη hβ hm₀_ge (hδ m₀)
  exact div_lt_div_of_pos_left hnum_pos
    (uplinkSINR_denominator_pos hρ.le hη hβ (fun m ↦ (hδ m).le) hD₂
      ⟨m₀, hm₀_pos, Or.inl (by linarith [hδ m₀, hD₂ m₀])⟩)
    (Finset.sum_lt_sum
      (fun m _ ↦ mul_le_mul_of_nonneg_right (by linarith [hle m]) (hβ m k))
      ⟨m₀, Finset.mem_univ m₀, mul_lt_mul_of_pos_right (by linarith [hlt]) hm₀_pos⟩)

/-- Strict monotonicity of per-user `uplinkAchievableRate` with respect to $N > 0$ whenever user
$k$ has positive power control and positive fading to at least one optical-fiber AP. -/
theorem uplinkAchievableRate_strictMonoOn_N {M K M_FSO : ℕ}
    {C_FSO ρ_u : ℝ} {η : Fin K → ℝ} {β : Fin M → Fin K → ℝ} {δSq : Fin M → ℝ}
    (hC : 0 < C_FSO) (hρ : 0 < ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 < δSq m) {k : Fin K} (hηk : 0 < η k)
    (hm : ∃ m : Fin M, M_FSO ≤ m.1 ∧ 0 < β m k) :
    StrictMonoOn (fun N : ℝ ↦
      uplinkAchievableRate ρ_u η β δSq
        (apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N)) k)
      (Set.Ioi 0) := by
  intro N₁ hN₁ N₂ hN₂ hN; rw [Set.mem_Ioi] at hN₁ hN₂; dsimp only
  have hC₁ : ∀ m : Fin M, 0 < apFronthaulCapacity M_FSO C_FSO N₁ m := fun m ↦ by
    rw [apFronthaulCapacity_def, fiberFronthaulCapacity_def]
    split_ifs
    · exact hC
    · exact mul_pos hN₁ hC
  have hγ₁ := uplinkSINR_nonneg hρ.le hη hβ (fun m ↦ (hδ m).le)
    (apQuantizationDistortion_nonneg hρ.le hη hβ (fun m ↦ (hδ m).le) hC₁) k
  have hγ_lt := uplinkSINR_strictMonoOn_N hC hρ hη hβ hδ hηk hm hN₁ hN₂ hN
  rw [uplinkAchievableRate_def, uplinkAchievableRate_def]
  exact Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)

/-- Strict monotonicity of `uplinkSumRate` with respect to $N > 0$ whenever at least one user has
positive power control and positive fading to at least one optical-fiber AP. -/
theorem uplinkSumRate_strictMonoOn_N {M K M_FSO : ℕ}
    {C_FSO ρ_u : ℝ} {η : Fin K → ℝ} {β : Fin M → Fin K → ℝ} {δSq : Fin M → ℝ}
    (hC : 0 < C_FSO) (hρ : 0 < ρ_u) (hη : ∀ k, 0 ≤ η k) (hβ : ∀ m k, 0 ≤ β m k)
    (hδ : ∀ m, 0 < δSq m)
    (hk : ∃ k : Fin K, 0 < η k ∧ ∃ m : Fin M, M_FSO ≤ m.1 ∧ 0 < β m k) :
    StrictMonoOn (fun N : ℝ ↦
      uplinkSumRate ρ_u η β δSq
        (apQuantizationDistortion ρ_u η β δSq (apFronthaulCapacity M_FSO C_FSO N)))
      (Set.Ioi 0) := by
  intro N₁ hN₁ N₂ hN₂ hN; rw [Set.mem_Ioi] at hN₁ hN₂; dsimp only
  rcases hk with ⟨k₀, hηk₀, hm₀⟩
  have hC₁ : ∀ m : Fin M, 0 < apFronthaulCapacity M_FSO C_FSO N₁ m := fun m ↦ by
    rw [apFronthaulCapacity_def, fiberFronthaulCapacity_def]
    split_ifs
    · exact hC
    · exact mul_pos hN₁ hC
  have hD₁ := apQuantizationDistortion_nonneg hρ.le hη hβ (fun m ↦ (hδ m).le) hC₁
  rw [uplinkSumRate_def, uplinkSumRate_def]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_)
    ⟨k₀, Finset.mem_univ k₀, uplinkAchievableRate_strictMonoOn_N hC hρ hη hβ hδ hηk₀ hm₀
      hN₁ hN₂ hN⟩
  have hγ₁ := uplinkSINR_nonneg hρ.le hη hβ (fun m ↦ (hδ m).le) hD₁ k
  have hγ_le := uplinkSINR_le_of_le_N (M_FSO := M_FSO) hC hN₁ hN.le hρ.le hη hβ
    (fun m ↦ (hδ m).le) k
  rw [uplinkAchievableRate_def, uplinkAchievableRate_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

/-- Under homogeneous fading $\beta_0 > 0$, noise $\delta_0^2 > 0$, $C_{\mathrm{FSO}} > 0$, and
$N > 1$, `uplinkSINR` for any active user $k$ ($\eta_k > 0$) is strictly increasing in the
optical-fiber AP count $M_{\mathrm{OF}} \in \{0, \dots, M\}$. -/
theorem uplinkSINR_homogeneous_strictMono_MOF {M K M_OF₁ M_OF₂ : ℕ}
    {C_FSO N ρ_u β₀ δSq₀ : ℝ} {η : Fin K → ℝ}
    (hC : 0 < C_FSO) (hN : 1 < N) (hρ : 0 < ρ_u) (hβ : 0 < β₀) (hδ : 0 < δSq₀)
    (hη : ∀ k, 0 ≤ η k) {k : Fin K} (hηk : 0 < η k)
    (hM₁₂ : M_OF₁ < M_OF₂) (hM₂ : M_OF₂ ≤ M) :
    uplinkSINR ρ_u η (fun (_ : Fin M) (_ : Fin K) ↦ β₀) (fun (_ : Fin M) ↦ δSq₀)
        (apQuantizationDistortion ρ_u η (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
          (apFronthaulCapacity (M - M_OF₁) C_FSO N)) k <
      uplinkSINR ρ_u η (fun (_ : Fin M) (_ : Fin K) ↦ β₀) (fun (_ : Fin M) ↦ δSq₀)
        (apQuantizationDistortion ρ_u η (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
          (apFronthaulCapacity (M - M_OF₂) C_FSO N)) k := by
  have hsub_lt : M - M_OF₂ < M - M_OF₁ := by omega
  let m₀ : Fin M := ⟨M - M_OF₂, by omega⟩
  have hC₂ : ∀ m : Fin M, 0 < apFronthaulCapacity (M - M_OF₂) C_FSO N m := fun m ↦ by
    rw [apFronthaulCapacity_def, fiberFronthaulCapacity_def]
    split_ifs
    · exact hC
    · exact mul_pos (by linarith) hC
  have hD₂ := apQuantizationDistortion_nonneg (β := fun (_ : Fin M) (_ : Fin K) ↦ β₀)
    (δSq := fun _ ↦ δSq₀) hρ.le hη (fun _ _ ↦ hβ.le) (fun _ ↦ hδ.le) hC₂
  have hpow_C : 0 < (2 : ℝ) ^ C_FSO - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hC)
  have hpow_lt : (2 : ℝ) ^ C_FSO - 1 < (2 : ℝ) ^ (N * C_FSO) - 1 :=
    sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)) 1
  have hnum_sig : 0 < ρ_u * (∑ k' : Fin K, η k' * β₀) + δSq₀ := by
    have hsig : 0 ≤ ρ_u * ∑ k' : Fin K, η k' * β₀ :=
      mul_nonneg hρ.le (Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hη k') hβ.le)
    linarith
  have hD_le (m : Fin M) :
      apQuantizationDistortion ρ_u η (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
          (apFronthaulCapacity (M - M_OF₂) C_FSO N) m ≤
        apQuantizationDistortion ρ_u η (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
          (apFronthaulCapacity (M - M_OF₁) C_FSO N) m := by
    simp only [apQuantizationDistortion_def, optimalQuantizationDistortion_def,
      apFronthaulCapacity_def, fiberFronthaulCapacity_def]
    by_cases h2 : m.1 < M - M_OF₂
    · simp [h2, lt_trans h2 hsub_lt]
    · by_cases h1 : m.1 < M - M_OF₁
      · simp only [h2, h1, ↓reduceIte]; exact (div_lt_div_of_pos_left hnum_sig hpow_C hpow_lt).le
      · simp [h2, h1]
  have hD_m0 :
      apQuantizationDistortion ρ_u η (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
          (apFronthaulCapacity (M - M_OF₂) C_FSO N) m₀ <
        apQuantizationDistortion ρ_u η (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
          (apFronthaulCapacity (M - M_OF₁) C_FSO N) m₀ := by
    simp only [apQuantizationDistortion_def, optimalQuantizationDistortion_def,
      apFronthaulCapacity_of_le (M - M_OF₂) C_FSO N (m := m₀) (le_refl _),
      apFronthaulCapacity_of_lt (M - M_OF₁) C_FSO N (m := m₀) hsub_lt, fiberFronthaulCapacity_def]
    exact div_lt_div_of_pos_left hnum_sig hpow_C hpow_lt
  rw [uplinkSINR_def, uplinkSINR_def]
  have hnum_pos : 0 < ρ_u * η k * (∑ _m : Fin M, β₀) ^ 2 :=
    mul_pos (mul_pos hρ hηk) (sq_pos_of_pos
      (Finset.sum_pos' (fun _ _ ↦ hβ.le) ⟨m₀, Finset.mem_univ m₀, hβ⟩))
  exact div_lt_div_of_pos_left hnum_pos
    (uplinkSINR_denominator_pos (k := k) hρ.le hη (fun _ _ ↦ hβ.le) (fun _ ↦ hδ.le) hD₂
      ⟨m₀, hβ, Or.inl (by linarith [hD₂ m₀])⟩)
    (Finset.sum_lt_sum (fun m _ ↦ mul_le_mul_of_nonneg_right (by linarith [hD_le m]) hβ.le)
      ⟨m₀, Finset.mem_univ m₀, mul_lt_mul_of_pos_right (by linarith [hD_m0]) hβ⟩)

/-- Under homogeneous fading $\beta_0 > 0$, noise $\delta_0^2 > 0$, $C_{\mathrm{FSO}} > 0$, and
$N > 1$, per-user `uplinkAchievableRate` is strictly increasing in $M_{\mathrm{OF}} \in \{0,
\dots, M\}$ for every active user $k$ ($\eta_k > 0$). -/
theorem uplinkAchievableRate_homogeneous_strictMono_MOF {M K M_OF₁ M_OF₂ : ℕ}
    {C_FSO N ρ_u β₀ δSq₀ : ℝ} {η : Fin K → ℝ}
    (hC : 0 < C_FSO) (hN : 1 < N) (hρ : 0 < ρ_u) (hβ : 0 < β₀) (hδ : 0 < δSq₀)
    (hη : ∀ k, 0 ≤ η k) {k : Fin K} (hηk : 0 < η k)
    (hM₁₂ : M_OF₁ < M_OF₂) (hM₂ : M_OF₂ ≤ M) :
    uplinkAchievableRate ρ_u η (fun (_ : Fin M) (_ : Fin K) ↦ β₀) (fun (_ : Fin M) ↦ δSq₀)
        (apQuantizationDistortion ρ_u η (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
          (apFronthaulCapacity (M - M_OF₁) C_FSO N)) k <
      uplinkAchievableRate ρ_u η (fun (_ : Fin M) (_ : Fin K) ↦ β₀) (fun (_ : Fin M) ↦ δSq₀)
        (apQuantizationDistortion ρ_u η (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
          (apFronthaulCapacity (M - M_OF₂) C_FSO N)) k := by
  have hC₁ : ∀ m : Fin M, 0 < apFronthaulCapacity (M - M_OF₁) C_FSO N m := fun m ↦ by
    rw [apFronthaulCapacity_def, fiberFronthaulCapacity_def]
    split_ifs
    · exact hC
    · exact mul_pos (by linarith) hC
  have hγ₁ := uplinkSINR_nonneg hρ.le hη (fun (_ : Fin M) (_ : Fin K) ↦ hβ.le) (fun _ ↦ hδ.le)
    (apQuantizationDistortion_nonneg (β := fun _ _ ↦ β₀) (δSq := fun _ ↦ δSq₀)
      hρ.le hη (fun _ _ ↦ hβ.le) (fun _ ↦ hδ.le) hC₁) k
  have hγ_lt := uplinkSINR_homogeneous_strictMono_MOF hC hN hρ hβ hδ hη hηk hM₁₂ hM₂
  rw [uplinkAchievableRate_def, uplinkAchievableRate_def]
  exact Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)

/-- Under homogeneous fading $\beta_0 > 0$, noise $\delta_0^2 > 0$, $C_{\mathrm{FSO}} > 0$, and
$N > 1$, `uplinkSumRate` is strictly increasing in $M_{\mathrm{OF}} \in \{0, \dots, M\}$ whenever
at least one user has positive power control $\eta_k > 0$. -/
theorem uplinkSumRate_homogeneous_strictMono_MOF {M K M_OF₁ M_OF₂ : ℕ}
    {C_FSO N ρ_u β₀ δSq₀ : ℝ} {η : Fin K → ℝ}
    (hC : 0 < C_FSO) (hN : 1 < N) (hρ : 0 < ρ_u) (hβ : 0 < β₀) (hδ : 0 < δSq₀)
    (hη : ∀ k, 0 ≤ η k) (hk : ∃ k : Fin K, 0 < η k)
    (hM₁₂ : M_OF₁ < M_OF₂) (hM₂ : M_OF₂ ≤ M) :
    uplinkSumRate ρ_u η (fun (_ : Fin M) (_ : Fin K) ↦ β₀) (fun (_ : Fin M) ↦ δSq₀)
        (apQuantizationDistortion ρ_u η (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
          (apFronthaulCapacity (M - M_OF₁) C_FSO N)) <
      uplinkSumRate ρ_u η (fun (_ : Fin M) (_ : Fin K) ↦ β₀) (fun (_ : Fin M) ↦ δSq₀)
        (apQuantizationDistortion ρ_u η (fun _ _ ↦ β₀) (fun _ ↦ δSq₀)
          (apFronthaulCapacity (M - M_OF₂) C_FSO N)) := by
  rcases hk with ⟨k₀, hηk₀⟩
  rw [uplinkSumRate_def, uplinkSumRate_def]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_)
    ⟨k₀, Finset.mem_univ k₀,
      uplinkAchievableRate_homogeneous_strictMono_MOF hC hN hρ hβ hδ hη hηk₀ hM₁₂ hM₂⟩
  rcases eq_or_lt_of_le (hη k) with h0 | hpos
  · simp [uplinkAchievableRate_def, uplinkSINR_def, ← h0]
  · exact (uplinkAchievableRate_homogeneous_strictMono_MOF hC hN hρ hβ hδ hη hpos hM₁₂ hM₂).le

/-- Explicit benchmark theorem showing that $(M_{\mathrm{OF}}, N) = (48, 2)$ does not maximize
unrestricted uplink rates for any homogeneous large-scale fading coefficient $\beta > 0$: both
increasing $N$ from $2$ to $8$ (at fixed $M_{\mathrm{OF}} = 48$) and increasing $M_{\mathrm{OF}}$
from $48$ to $100$ (at fixed $N = 2$) strictly increase every per-user `uplinkAchievableRate`
and `uplinkSumRate`. -/
theorem table2_rate_not_maximized_at_N2_MOF48 {β : ℝ} (hβ : 0 < β) :
    let M : ℕ := 100; let K : ℕ := 10; let C_FSO : ℝ := 2
    let ρ_u : ℝ := 0.1; let η : Fin K → ℝ := fun _ ↦ 0.5
    let βmat : Fin M → Fin K → ℝ := fun _ _ ↦ β
    let δSq : Fin M → ℝ := fun _ ↦ table2NoisePower
    let D (M_OF : ℕ) (N : ℝ) :=
      apQuantizationDistortion ρ_u η βmat δSq (apFronthaulCapacity (M - M_OF) C_FSO N)
    (∀ k : Fin K,
      uplinkAchievableRate ρ_u η βmat δSq (D 48 2) k <
        uplinkAchievableRate ρ_u η βmat δSq (D 48 8) k) ∧
      uplinkSumRate ρ_u η βmat δSq (D 48 2) <
        uplinkSumRate ρ_u η βmat δSq (D 48 8) ∧
    (∀ k : Fin K,
      uplinkAchievableRate ρ_u η βmat δSq (D 48 2) k <
        uplinkAchievableRate ρ_u η βmat δSq (D 100 2) k) ∧
      uplinkSumRate ρ_u η βmat δSq (D 48 2) <
        uplinkSumRate ρ_u η βmat δSq (D 100 2) := by
  dsimp only
  have hδ : ∀ _m : Fin 100, 0 < table2NoisePower := fun _ ↦ table2NoisePower_pos
  have hm : ∀ k : Fin 10, ∃ m : Fin 100, 100 - 48 ≤ m.1 ∧ 0 < β :=
    fun _ ↦ ⟨⟨52, by decide⟩, by decide, hβ⟩
  exact ⟨fun k ↦ uplinkAchievableRate_strictMonoOn_N (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun _ _ ↦ hβ.le) hδ (by norm_num) (hm k)
      (by norm_num) (by norm_num) (by norm_num),
    uplinkSumRate_strictMonoOn_N (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (fun _ _ ↦ hβ.le) hδ
      ⟨⟨0, by decide⟩, by norm_num, hm ⟨0, by decide⟩⟩
      (by norm_num) (by norm_num) (by norm_num),
    fun k ↦ uplinkAchievableRate_homogeneous_strictMono_MOF (by norm_num) (by norm_num)
      (by norm_num) hβ table2NoisePower_pos (fun _ ↦ by norm_num) (by norm_num)
      (by decide) (by decide),
    uplinkSumRate_homogeneous_strictMono_MOF (by norm_num) (by norm_num)
      (by norm_num) hβ table2NoisePower_pos (fun _ ↦ by norm_num)
      ⟨⟨0, by decide⟩, by norm_num⟩ (by decide) (by decide)⟩

end Papers.arxiv_2011_08511
