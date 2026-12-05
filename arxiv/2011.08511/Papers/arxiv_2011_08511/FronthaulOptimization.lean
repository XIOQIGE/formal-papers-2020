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

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2011_08511.FronthaulDesign
public import Papers.arxiv_2011_08511.PropagationModel

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytical Fronthaul Optimization: Optimal Fiber Capacity Ratio and Fiber Access-Point Count

This module formalizes the analytical stationary-point derivations for the optimal fiber-to-FSO
capacity ratio $N^*$ (for fixed $M_{\mathrm{OF}}$) and the optimal optical-fiber access-point
count $M_{\mathrm{OF}}^*$ (for fixed $N$), together with source-discrepancy counterexamples,
repaired
closed-form expressions, local optimality checks, and comparative statics under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2011_08511.hasDerivAt_lambdaHighCapInTermsOfLambda`,
  `Papers.arxiv_2011_08511.deriv_lambdaHighCapInTermsOfLambda`,
  `Papers.arxiv_2011_08511.eq38LHS`, `Papers.arxiv_2011_08511.eq38LHS_eq_quadratic_div`,
  and `Papers.arxiv_2011_08511.eq38LHS_eq_zero_iff_quadratic_eq_zero`.
* `Papers.arxiv_2011_08511.prop1ChiPrinted`, `Papers.arxiv_2011_08511.prop1OptimalNPrinted`,
  `Papers.arxiv_2011_08511.prop1ChiPrinted_not_root_counterexample`,
  `Papers.arxiv_2011_08511.prop1ChiPrinted_realisticPathLoss_counterexample`,
* `Papers.arxiv_2011_08511.abs_lambda1Exact_sub_lambda1Printed_lt`,
  `Papers.arxiv_2011_08511.abs_twoDivLogTwo_sub_printed_lt`,
  `Papers.arxiv_2011_08511.prop1ChiRepaired`, `Papers.arxiv_2011_08511.prop1ChiRepairedPlus`,
  `Papers.arxiv_2011_08511.prop1OptimalNRepaired`,
  `Papers.arxiv_2011_08511.prop1ChiRepaired_eq_quadratic_formula`,
  `Papers.arxiv_2011_08511.prop1ChiRepaired_is_root_of_eq39`,
  `Papers.arxiv_2011_08511.prop1ChiRepairedPlus_is_root_of_eq39`,
  `Papers.arxiv_2011_08511.prop1OptimalNRepaired_rpow_eq_chi`,
  `Papers.arxiv_2011_08511.prop1ChiRepaired_pos`,
  `Papers.arxiv_2011_08511.one_le_prop1OptimalNRepaired_of_le`, and
  `Papers.arxiv_2011_08511.prop1ChiRepaired_lt_rpow_neg_two_table2`.
* `Papers.arxiv_2011_08511.kappa1Printed`, `Papers.arxiv_2011_08511.kappa1Repaired`,
  `Papers.arxiv_2011_08511.kappa2`, `Papers.arxiv_2011_08511.kappa3`,
  `Papers.arxiv_2011_08511.kappa4`, `Papers.arxiv_2011_08511.eq40Objective`,
  `Papers.arxiv_2011_08511.lambdaObjective_eq_eq40Objective_repaired`,
  `Papers.arxiv_2011_08511.kappa1Printed_ne_kappa1Repaired`,
  `Papers.arxiv_2011_08511.lambdaObjective_ne_eq40Objective_printed_counterexample`,
  `Papers.arxiv_2011_08511.lambdaObjective_ne_eq40Objective_printed_of_pos`,
  `Papers.arxiv_2011_08511.hasDerivAt_eq40Objective`,
  `Papers.arxiv_2011_08511.eq41LinearizedStationary_eq_zero_iff`,
  `Papers.arxiv_2011_08511.eq41LinearizedStationary_neg_of_lt`,
  `Papers.arxiv_2011_08511.eq41LinearizedStationary_pos_of_gt`,
  `Papers.arxiv_2011_08511.hasDerivAt_eq41LinearizedStationary_at_root`,
  `Papers.arxiv_2011_08511.prop2OptimalMOF`, `Papers.arxiv_2011_08511.prop2OptimalMOFClamped`,
  `Papers.arxiv_2011_08511.prop2UnconstrainedRoot_gt_M_example`,
  `Papers.arxiv_2011_08511.kappa2_one_eq_zero`, and
  `Papers.arxiv_2011_08511.eq40Objective_le_at_zero_of_kappa2_eq_zero`.

## Source correspondence

* Section IV-B, Proposition 1 (`\label{Eq:Eq27}`) and Appendix B (`\label{App:App2}`),
  Equations (32)–(34) (`\label{Eq:Eq37}`–`\label{Eq:Eq39}`):
  `hasDerivAt_lambdaHighCapInTermsOfLambda`, `deriv_lambdaHighCapInTermsOfLambda`, `eq38LHS`,
  `quadCoeffU1`–`quadCoeffU3`, `eq38LHS_eq_quadratic_div`,
  `eq38LHS_eq_zero_iff_quadratic_eq_zero`, `prop1ChiPrinted`, `prop1OptimalNPrinted`,
  `prop1ChiPrinted_not_root_counterexample`, `prop1ChiPrinted_realisticPathLoss_counterexample`,
  `abs_lambda1Exact_sub_lambda1Printed_lt`, `abs_twoDivLogTwo_sub_printed_lt`,
  `prop1ChiRepaired`, `prop1ChiRepairedPlus`, `prop1OptimalNRepaired`,
  `prop1ChiRepaired_eq_quadratic_formula`, `prop1ChiRepaired_is_root_of_eq39`,
  `prop1ChiRepairedPlus_is_root_of_eq39`, `prop1OptimalNRepaired_rpow_eq_chi`,
  `prop1ChiRepaired_pos`, `one_le_prop1OptimalNRepaired_of_le`,
  `prop1ChiRepaired_lt_rpow_neg_two_table2`.
* Section IV-B, Proposition 2 (`\label{Eq:Eq28}`) and Appendix C (`\label{App:App3}`),
  Equations (35)–(36) (`\label{Eq:Eq40}`, `\label{Eq:Eq41}`): `kappa1Printed`, `kappa1Repaired`,
  `kappa2`–`kappa4`, `eq40Objective`, `lambdaObjective_eq_eq40Objective_repaired`,
  `kappa1Printed_ne_kappa1Repaired`, `lambdaObjective_ne_eq40Objective_printed_counterexample`,
  `lambdaObjective_ne_eq40Objective_printed_of_pos`, `hasDerivAt_eq40Objective`,
  `deriv_eq40Objective`, `eq41LinearizedStationary`, `eq41LinearizedStationary_eq_expanded`,
  `eq41LinearizedStationary_eq_zero_iff`, `eq41LinearizedStationary_neg_of_lt`,
  `eq41LinearizedStationary_pos_of_gt`, `hasDerivAt_eq41LinearizedStationary_at_root`,
  `prop2UnconstrainedRoot`, `prop2OptimalMOF`, `prop2OptimalMOF_nonneg`,
  `prop2OptimalMOF_eq_root_of_le`, `prop2OptimalMOF_eq_zero_of_le`, `prop2OptimalMOF_pos_iff`,
  `prop2OptimalMOFClamped`, `prop2OptimalMOFClamped_eq_min`, `prop2OptimalMOFClamped_nonneg`,
  `prop2OptimalMOFClamped_le`, `prop2UnconstrainedRoot_gt_M_example`, `kappa2_one_eq_zero`,
  `eq40Objective_le_at_zero_of_kappa2_eq_zero`, `eq40Objective_lt_at_zero_of_kappa2_eq_zero`,
  `prop2UnconstrainedRoot_eq_sub`, `prop2UnconstrainedRoot_strictAnti_kappa3`,
  `prop2UnconstrainedRoot_strictMono_kappa4`.

## Source notes

* In `arXiv:2011.08511v1`, Proposition 1 (`\label{Eq:Eq27}`) and Appendix B (`\label{App:App2}`),
  the quadratic root omits numerator parentheses, writing
  $\chi = -u_2 - \sqrt{u_2^2 - 4 u_1 u_3} / (2 u_1)$ instead of
  $(-u_2 \pm \sqrt{u_2^2 - 4 u_1 u_3}) / (2 u_1)$. `prop1ChiPrinted_not_root_counterexample`
  ($\beta = 1$, $\chi < 0$) and `prop1ChiPrinted_realisticPathLoss_counterexample`
  ($\beta = 10^{-11}$, $\chi > 1$, $N^* < 0$) witness this at `table2NoisePower`, while
  `prop1ChiRepaired` and `prop1ChiRepairedPlus` restore exact roots inside $(0, 2^{-2})$;
  `abs_lambda1Exact_sub_lambda1Printed_lt` bounds $|(1 + 1 / \ln 2) - 2.443| < 5 \times 10^{-4}$
  and `abs_twoDivLogTwo_sub_printed_lt` bounds $|2 / \ln 2 - 2.885| < 5 \times 10^{-4}$.
  Moreover, in `\label{Eq:Eq37}` (`Manuscript.tex:714–718`), step `(b)` omits the positive
  prefactor $M_{\mathrm{OF}} / (\lambda_4 + N M_{\mathrm{OF}} \Gamma_{\mathrm{OF}})^2$ when
  differentiating $\Lambda(N, M_{\mathrm{OF}})$ with respect to $N$
  (`hasDerivAt_lambdaHighCapInTermsOfLambda`), and step `(c)` drops $1 / \ln 2$ on the last term.
* In `arXiv:2011.08511v1`, Proposition 2 (`\label{Eq:Eq28}`) and Appendix C (`\label{App:App3}`,
  `\label{Eq:Eq40}`), $\kappa_1$ is printed as $L_2 + M \alpha_{\mathrm{OF}}$ instead of
  $L_2 + M \alpha_{\mathrm{FSO}}$ (`lambdaObjective_eq_eq40Objective_repaired`,
  `lambdaObjective_ne_eq40Objective_printed_counterexample`,
  `lambdaObjective_ne_eq40Objective_printed_of_pos`). Moreover, `\label{Eq:Eq28}` clamps only
  below at $0$ without clamping above at $M$ (`prop2OptimalMOFClamped`,
  `prop2UnconstrainedRoot_gt_M_example` at $N = 8$), degenerates at $N = 1$ ($\kappa_2 = 0$,
  $M_{\mathrm{OF}} = 0$ maximizes `eq40Objective`), and `\label{Eq:Eq41}`
  (`Manuscript.tex:756–762`) step `(a)` drops $1 / \ln 2$ on both terms (as well as the positive
  denominator $(\kappa_3 + \kappa_4 M_{\mathrm{OF}})^2$ when setting the derivative to zero and
  higher-order terms of $\ln(1 - x)$), giving positive slope at `prop2UnconstrainedRoot`
  (`hasDerivAt_eq41LinearizedStationary_at_root`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Real

namespace Papers.arxiv_2011_08511

/-! ### Appendix B and Proposition 1: Optimal Capacity Ratio $N^*$ -/

/-- Exact first derivative of `lambdaHighCapInTermsOfLambda` with respect to $N$, decomposed into
$M_{\mathrm{OF}} / (\lambda_4 + N M_{\mathrm{OF}} \Gamma_{\mathrm{OF}})^2$ times the stationary
bracket. -/
theorem hasDerivAt_lambdaHighCapInTermsOfLambda
    {L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF N : ℝ}
    (hL1 : 0 < L1) (hlam2 : 0 < lam2)
    (hA : 0 < lam2 + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO))
    (hB : lam4 + N * M_OF * Γ_OF ≠ 0) :
    HasDerivAt (lambdaHighCapInTermsOfLambda L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF)
      ((M_OF / (lam4 + N * M_OF * Γ_OF) ^ 2) *
        ((lam4 + N * M_OF * Γ_OF) *
          ((α_OF * C_FSO * (2 : ℝ) ^ (-N * C_FSO)) /
            (lam2 + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO))) +
          Γ_OF * Real.logb 2 (lam2 / L1) +
          Γ_OF * Real.logb 2 (1 + (α_OF * M_OF / lam2) * (2 : ℝ) ^ (-N * C_FSO)))) N := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hA_ne : lam2 + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO) ≠ 0 := ne_of_gt hA
  have hlin : HasDerivAt (fun x : ℝ ↦ -x * C_FSO) (-C_FSO) N := by
    simpa using (hasDerivAt_id N).neg.mul_const C_FSO
  have hrpow := HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 2) hlin
  have hA_deriv := ((hrpow.const_mul (M_OF * α_OF)).const_add lam2).div_const L1
  have hAL1_ne : (lam2 + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO)) / L1 ≠ 0 :=
    div_ne_zero hA_ne hL1.ne'
  have hlogb_deriv : HasDerivAt
      (fun x : ℝ ↦ Real.logb 2 ((lam2 + M_OF * α_OF * (2 : ℝ) ^ (-x * C_FSO)) / L1)) _ N :=
    (hA_deriv.log hAL1_ne).div_const (Real.log 2)
  have hlog_deriv := hlogb_deriv.neg
  have hB_deriv : HasDerivAt (fun x : ℝ ↦ lam4 + x * M_OF * Γ_OF) (M_OF * Γ_OF) N := by
    simpa [mul_assoc] using ((hasDerivAt_id N).mul_const (M_OF * Γ_OF)).const_add lam4
  have hfun : lambdaHighCapInTermsOfLambda L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF =
      ((-fun x : ℝ ↦ Real.logb 2 ((lam2 + M_OF * α_OF * (2 : ℝ) ^ (-x * C_FSO)) / L1)) /
        fun x : ℝ ↦ lam4 + x * M_OF * Γ_OF) := by
    ext x; rw [lambdaHighCapInTermsOfLambda_def]; rfl
  have hquot : HasDerivAt (lambdaHighCapInTermsOfLambda L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF) _ N :=
    hfun ▸ hlog_deriv.div hB_deriv hB
  have hlog_split :
      Real.logb 2 ((lam2 + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO)) / L1) =
        Real.logb 2 (lam2 / L1) +
          Real.logb 2 (1 + (α_OF * M_OF / lam2) * (2 : ℝ) ^ (-N * C_FSO)) := by
    have hfac : (lam2 + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO)) / L1 =
        (lam2 / L1) * (1 + (α_OF * M_OF / lam2) * (2 : ℝ) ^ (-N * C_FSO)) := by field_simp
    have h2 : 1 + (α_OF * M_OF / lam2) * (2 : ℝ) ^ (-N * C_FSO) ≠ 0 := fun hzero ↦
      hAL1_ne (by rw [hfac, hzero, mul_zero])
    rw [hfac, Real.logb_mul (div_ne_zero hlam2.ne' hL1.ne') h2]
  refine hquot.congr_deriv ?_
  dsimp only [Pi.neg_apply]; rw [hlog_split]; field_simp; ring

/-- `deriv` form of the first derivative of `lambdaHighCapInTermsOfLambda` with respect to $N$. -/
theorem deriv_lambdaHighCapInTermsOfLambda
    {L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF N : ℝ}
    (hL1 : 0 < L1) (hlam2 : 0 < lam2)
    (hA : 0 < lam2 + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO))
    (hB : lam4 + N * M_OF * Γ_OF ≠ 0) :
    deriv (lambdaHighCapInTermsOfLambda L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF) N =
      (M_OF / (lam4 + N * M_OF * Γ_OF) ^ 2) *
        ((lam4 + N * M_OF * Γ_OF) *
          ((α_OF * C_FSO * (2 : ℝ) ^ (-N * C_FSO)) /
            (lam2 + M_OF * α_OF * (2 : ℝ) ^ (-N * C_FSO))) +
          Γ_OF * Real.logb 2 (lam2 / L1) +
          Γ_OF * Real.logb 2 (1 + (α_OF * M_OF / lam2) * (2 : ℝ) ^ (-N * C_FSO))) :=
  (hasDerivAt_lambdaHighCapInTermsOfLambda hL1 hlam2 hA hB).deriv

/-- Left-hand side of the linearized stationary equation in $\chi = 2^{-N C_{\mathrm{FSO}}}$ after
applying $\ln(1 + x) \approx x$ and $N \approx (1 - \chi) / (C_{\mathrm{FSO}} \ln 2)$. -/
noncomputable def eq38LHS (L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF χ : ℝ) : ℝ :=
  (lam4 + (Γ_OF * M_OF / (C_FSO * Real.log 2)) * (1 - χ)) *
      ((α_OF * C_FSO * χ) / (lam2 + M_OF * α_OF * χ)) +
    Γ_OF * Real.logb 2 (lam2 / L1) + Γ_OF * (α_OF * M_OF / lam2) * χ

/-- Definitional expansion of `eq38LHS`. -/
theorem eq38LHS_def (L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF χ : ℝ) :
    eq38LHS L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF χ =
      (lam4 + (Γ_OF * M_OF / (C_FSO * Real.log 2)) * (1 - χ)) *
          ((α_OF * C_FSO * χ) / (lam2 + M_OF * α_OF * χ)) +
        Γ_OF * Real.logb 2 (lam2 / L1) + Γ_OF * (α_OF * M_OF / lam2) * χ := by rfl

/-- Leading quadratic coefficient $u_1 = \Gamma_{\mathrm{OF}} \alpha_{\mathrm{OF}} M_{\mathrm{OF}}
(\alpha_{\mathrm{OF}} M_{\mathrm{OF}} / \lambda_2 - 1 / \ln 2)$ in $\chi$. -/
noncomputable def quadCoeffU1 (lam2 α_OF Γ_OF M_OF : ℝ) : ℝ :=
  Γ_OF * α_OF * M_OF * (α_OF * M_OF / lam2 - 1 / Real.log 2)

/-- Definitional expansion of `quadCoeffU1`. -/
theorem quadCoeffU1_def (lam2 α_OF Γ_OF M_OF : ℝ) :
    quadCoeffU1 lam2 α_OF Γ_OF M_OF =
      Γ_OF * α_OF * M_OF * (α_OF * M_OF / lam2 - 1 / Real.log 2) := by rfl

/-- Linear coefficient $u_2 = \Gamma_{\mathrm{OF}} \alpha_{\mathrm{OF}} M_{\mathrm{OF}} \lambda_1$
of the stationary polynomial in $\chi = 2^{-N C_{\mathrm{FSO}}}$. -/
noncomputable def quadCoeffU2 (lam1 α_OF Γ_OF M_OF : ℝ) : ℝ := Γ_OF * α_OF * M_OF * lam1

/-- Definitional expansion of `quadCoeffU2`. -/
theorem quadCoeffU2_def (lam1 α_OF Γ_OF M_OF : ℝ) :
    quadCoeffU2 lam1 α_OF Γ_OF M_OF = Γ_OF * α_OF * M_OF * lam1 := by rfl

/-- Constant term $u_3 = \Gamma_{\mathrm{OF}} \alpha_{\mathrm{OF}} M_{\mathrm{OF}}
((\lambda_2 / (\alpha_{\mathrm{OF}} M_{\mathrm{OF}})) \log_2(\lambda_2 / L_1))$ in $\chi$. -/
noncomputable def quadCoeffU3 (L1 lam2 α_OF Γ_OF M_OF : ℝ) : ℝ :=
  Γ_OF * α_OF * M_OF * ((lam2 / (α_OF * M_OF)) * Real.logb 2 (lam2 / L1))

/-- Definitional expansion of `quadCoeffU3`. -/
theorem quadCoeffU3_def (L1 lam2 α_OF Γ_OF M_OF : ℝ) :
    quadCoeffU3 L1 lam2 α_OF Γ_OF M_OF =
      Γ_OF * α_OF * M_OF * ((lam2 / (α_OF * M_OF)) * Real.logb 2 (lam2 / L1)) := by rfl

/-- Exact rational identity expressing `eq38LHS` as the quadratic polynomial
$u_1 \chi^2 + u_2 \chi + u_3$ divided by $\lambda_2 + M_{\mathrm{OF}} \alpha_{\mathrm{OF}} \chi$,
with $\lambda_1 = \mathrm{lambda1Exact}$. -/
theorem eq38LHS_eq_quadratic_div
    {L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF χ : ℝ}
    (hlam2 : lam2 ≠ 0) (hC : C_FSO ≠ 0) (hΓ : Γ_OF ≠ 0) (hM : M_OF ≠ 0) (hα : α_OF ≠ 0)
    (hden : lam2 + M_OF * α_OF * χ ≠ 0) :
    eq38LHS L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF χ =
      (quadCoeffU1 lam2 α_OF Γ_OF M_OF * χ ^ 2 +
        quadCoeffU2 (lambda1Exact L1 lam2 lam4 C_FSO Γ_OF M_OF) α_OF Γ_OF M_OF * χ +
        quadCoeffU3 L1 lam2 α_OF Γ_OF M_OF) /
      (lam2 + M_OF * α_OF * χ) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hden' : lam2 + M_OF * χ * α_OF ≠ 0 := by rwa [mul_right_comm M_OF χ α_OF]
  rw [eq38LHS_def, quadCoeffU1_def, quadCoeffU2_def, quadCoeffU3_def, lambda1Exact_def]
  field_simp; ring

/-- The linearized stationary equation `eq38LHS = 0` holds if and only if $\chi$ satisfies the
quadratic equation $u_1 \chi^2 + u_2 \chi + u_3 = 0$. -/
theorem eq38LHS_eq_zero_iff_quadratic_eq_zero
    {L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF χ : ℝ}
    (hlam2 : lam2 ≠ 0) (hC : C_FSO ≠ 0) (hΓ : Γ_OF ≠ 0) (hM : M_OF ≠ 0) (hα : α_OF ≠ 0)
    (hden : lam2 + M_OF * α_OF * χ ≠ 0) :
    eq38LHS L1 lam2 lam4 α_OF C_FSO Γ_OF M_OF χ = 0 ↔
      quadCoeffU1 lam2 α_OF Γ_OF M_OF * χ ^ 2 +
        quadCoeffU2 (lambda1Exact L1 lam2 lam4 C_FSO Γ_OF M_OF) α_OF Γ_OF M_OF * χ +
        quadCoeffU3 L1 lam2 α_OF Γ_OF M_OF = 0 := by
  rw [eq38LHS_eq_quadratic_div hlam2 hC hΓ hM hα hden, div_eq_zero_iff, or_iff_left hden]

/-- Printed expression for $\chi = 2^{-N^* C_{\mathrm{FSO}}}$ inside the logarithm of the capacity
ratio formula, resulting from the unparenthesized numerator
$-u_2 - \sqrt{u_2^2 - 4 u_1 u_3} / (2 u_1)$ where $-u_2$ is not divided by $2 u_1$. -/
noncomputable def prop1ChiPrinted (L1 lam1 lam2 lam3 α_OF Γ_OF M_OF : ℝ) : ℝ :=
  -Γ_OF * α_OF * M_OF * lam1 +
    Real.sqrt (lam1 ^ 2 - 4 * (1 - lam3) * Real.logb 2 (lam2 / L1)) /
      (2.885 * (1 - 1 / lam3))

/-- Definitional expansion of `prop1ChiPrinted`. -/
theorem prop1ChiPrinted_def (L1 lam1 lam2 lam3 α_OF Γ_OF M_OF : ℝ) :
    prop1ChiPrinted L1 lam1 lam2 lam3 α_OF Γ_OF M_OF =
      -Γ_OF * α_OF * M_OF * lam1 + Real.sqrt (lam1 ^ 2 - 4 * (1 - lam3) *
        Real.logb 2 (lam2 / L1)) / (2.885 * (1 - 1 / lam3)) := by rfl

/-- Printed closed-form capacity ratio $N^*$ applying $(-1 / C_{\mathrm{FSO}}) \log_2(\cdot)$ to
`prop1ChiPrinted`. -/
noncomputable def prop1OptimalNPrinted (C_FSO L1 lam1 lam2 lam3 α_OF Γ_OF M_OF : ℝ) : ℝ :=
  (-1 / C_FSO) * Real.logb 2 (prop1ChiPrinted L1 lam1 lam2 lam3 α_OF Γ_OF M_OF)

/-- Definitional expansion of `prop1OptimalNPrinted`. -/
theorem prop1OptimalNPrinted_def (C_FSO L1 lam1 lam2 lam3 α_OF Γ_OF M_OF : ℝ) :
    prop1OptimalNPrinted C_FSO L1 lam1 lam2 lam3 α_OF Γ_OF M_OF =
      (-1 / C_FSO) * Real.logb 2 (prop1ChiPrinted L1 lam1 lam2 lam3 α_OF Γ_OF M_OF) := by rfl

private theorem table2_prop1_eval {α : ℝ} (β : ℝ) (hβ : 0 < β)
    (hα_def : α = alphaOF (10 : ℝ) 0.1 0.5 β table2NoisePower) :
    0 < α ∧ paramL1 (100 : ℝ) 0.1 0.5 β = 500 * β ^ 2 ∧
      alphaFSO (10 : ℝ) 0.1 0.5 β table2NoisePower 2 = α / 3 ∧
      paramL2 (100 : ℝ) 10 0.1 0.5 β table2NoisePower = 100 * α ∧
      gammaEp (10 : ℝ) 0.1 0.5 (fun _ : Fin 100 ↦ (0.2 : ℝ))
        (fun _ : Fin 100 ↦ (0.825 : ℝ)) = 103 ∧
      gammaFSO 20e6 2 0.3e-9 0.003 = 9 / 500 ∧
      gammaOF 20e6 2 0.25e-9 0.03 = 7 / 100 ∧
      lambda2 (100 : ℝ) 48 (100 * α) (α / 3) = (352 / 3) * α ∧
      lambda4 (100 : ℝ) 48 103 (9 / 500) = 12992 / 125 ∧
      lambda3 ((352 / 3) * α) α 48 = 22 / (9 * Real.log 2) := by
  subst hα_def
  have hα := alphaOF_pos (K := 10) (ρ_u := 0.1) (η := 0.5)
    (by norm_num) (by norm_num) (by norm_num) hβ table2NoisePower_pos
  refine ⟨hα, by rw [paramL1_def]; ring, by rw [alphaFSO_eq_alphaOF_div]; norm_num,
    paramL2_eq_mul_alphaOF _ _ _ _ _ _, by norm_num [gammaEp_def], by norm_num [gammaFSO_def],
    by norm_num [gammaOF_def], by rw [lambda2_def]; ring, by norm_num [lambda4_def], ?_⟩
  rw [lambda3_def]; field_simp [hα.ne']; ring

private theorem table2_prop1_log_lam1_bounds
    {L1 lam2 : ℝ} (hL1 : 0 < L1) (hlow : L1 / 16 < lam2) (hupp : lam2 < L1 / 4) :
    (-4 : ℝ) < Real.logb 2 (lam2 / L1) ∧ Real.logb 2 (lam2 / L1) < -2 ∧
      (3.52 : ℝ) < 22 / (9 * Real.log 2) ∧ 22 / (9 * Real.log 2) < (3.53 : ℝ) ∧
      60 < lambda1Printed L1 lam2 (12992 / 125) 2 (7 / 100) 48 ∧
      lambda1Printed L1 lam2 (12992 / 125) 2 (7 / 100) 48 < 63 ∧
      60 < lambda1Exact L1 lam2 (12992 / 125) 2 (7 / 100) 48 ∧
      lambda1Exact L1 lam2 (12992 / 125) 2 (7 / 100) 48 < 63 := by
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_lt : Real.log 2 < (0.694 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlam2_pos : 0 < lam2 := by linarith only [hL1, hlow]
  have hpow4 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [show -(4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hpow2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [show -(2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hlogb_gt : (-4 : ℝ) < Real.logb 2 (lam2 / L1) := by
    rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := -4)]
    exact Real.logb_lt_logb (by norm_num) (by positivity)
      (by rw [hpow4, lt_div_iff₀ hL1]; linarith only [hlow])
  have hlogb_lt : Real.logb 2 (lam2 / L1) < -2 := by
    rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := -2)]
    exact Real.logb_lt_logb (by norm_num) (div_pos hlam2_pos hL1)
      (by rw [hpow2, div_lt_iff₀ hL1]; linarith only [hupp])
  have h1log_low : (1.44 : ℝ) < 1 / Real.log 2 := by rw [lt_div_iff₀ hlog_pos]; linarith [hlog_lt]
  have h1log_upp : 1 / Real.log 2 < (1.45 : ℝ) := by rw [div_lt_iff₀ hlog_pos]; linarith [hlog_gt]
  refine ⟨hlogb_gt, hlogb_lt, by rw [lt_div_iff₀ (by positivity)]; linarith [hlog_lt],
    by rw [div_lt_iff₀ (by positivity)]; linarith [hlog_gt], ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [lambda1Printed_def]; linarith only [hlogb_gt, hlogb_lt])
    | (rw [lambda1Exact_def]; linarith only [hlogb_gt, hlogb_lt, h1log_low, h1log_upp])

/-- Counterexample on the Table II network configuration ($M = 100$, $K = 10$,
$M_{\mathrm{FSO}} = 52$, $M_{\mathrm{OF}} = 48$, $C_{\mathrm{FSO}} = 2$, $N = 2$, and Table II
power and cost parameters) satisfying all standing physical and ordering assumptions:
`prop1ChiPrinted` is strictly negative (outside the positive domain of $\log_2$) and is not a
root of $u_1 \chi^2 + u_2 \chi + u_3 = 0$ for either `lambda1Printed` or `lambda1Exact`. -/
theorem prop1ChiPrinted_not_root_counterexample :
    let M : ℕ := 100; let K : ℕ := 10; let M_FSO : ℕ := 52; let M_OF : ℕ := 48
    let C_FSO : ℝ := 2; let N : ℝ := 2
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let β : ℝ := 1
    let δSq : ℝ := table2NoisePower; let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
    let P_fh_FSO : ℝ := 0.3e-9; let P_fh_OF : ℝ := 0.25e-9
    let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let L1 := paramL1 (M : ℝ) ρ_u η β
    let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO
    let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO
    let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    let lam2 := lambda2 (M : ℝ) (M_OF : ℝ) L2 α_FSO
    let lam3 := lambda3 lam2 α_OF (M_OF : ℝ)
    let lam4 := lambda4 (M : ℝ) (M_OF : ℝ) Γ_ep Γ_FSO
    let lam1_p := lambda1Printed L1 lam2 lam4 C_FSO Γ_OF (M_OF : ℝ)
    let lam1_e := lambda1Exact L1 lam2 lam4 C_FSO Γ_OF (M_OF : ℝ)
    let χ_p := prop1ChiPrinted L1 lam1_p lam2 lam3 α_OF Γ_OF (M_OF : ℝ)
    let χ_e := prop1ChiPrinted L1 lam1_e lam2 lam3 α_OF Γ_OF (M_OF : ℝ)
    M_FSO ≤ M ∧ M_OF = M - M_FSO ∧ 0 < C_FSO ∧ 1 ≤ N ∧
      0 < β ∧ 0 < δSq ∧ μ_FSO ≤ μ_OF ∧ P_fh_OF ≤ P_fh_FSO ∧
      χ_p < 0 ∧ χ_e < 0 ∧
      quadCoeffU1 lam2 α_OF Γ_OF (M_OF : ℝ) * χ_p ^ 2 +
        quadCoeffU2 lam1_p α_OF Γ_OF (M_OF : ℝ) * χ_p +
        quadCoeffU3 L1 lam2 α_OF Γ_OF (M_OF : ℝ) ≠ 0 ∧
      quadCoeffU1 lam2 α_OF Γ_OF (M_OF : ℝ) * χ_e ^ 2 +
        quadCoeffU2 lam1_e α_OF Γ_OF (M_OF : ℝ) * χ_e +
        quadCoeffU3 L1 lam2 α_OF Γ_OF (M_OF : ℝ) ≠ 0 := by
  dsimp only
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_lt : Real.log 2 < 0.694 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hδ_pos := table2NoisePower_pos
  have hδ_bounds := table2NoisePower_bounds
  set αv := alphaOF (10 : ℝ) 0.1 0.5 1 table2NoisePower
  have hαOF : alphaOF (10 : ℝ) 0.1 0.5 1 table2NoisePower = αv := rfl
  set lam2v := (352 / 3) * αv
  rcases table2_prop1_eval 1 (by norm_num) hαOF.symm with
    ⟨hα_pos, hL1, hαFSO, hL2, hΓep, hΓFSO, hΓOF, hlam2, hlam4, hlam3⟩
  rw [show (500 : ℝ) * 1 ^ 2 = 500 by norm_num] at hL1
  have hα_val : αv = 0.5 + table2NoisePower := by dsimp [αv]; norm_num [alphaOF_def]
  have hlam2_low : (500 : ℝ) / 16 < lam2v := by dsimp [lam2v]; linarith only [hα_val, hδ_bounds.1]
  have hlam2_upp : lam2v < (500 : ℝ) / 4 := by dsimp [lam2v]; linarith only [hα_val, hδ_bounds.2]
  rcases table2_prop1_log_lam1_bounds (by norm_num : (0 : ℝ) < 500) hlam2_low hlam2_upp with
    ⟨_, hlogb_lt, hlam3_low, _, hp_low, _, he_low, _⟩
  have hu1_neg : quadCoeffU1 lam2v αv (7 / 100) 48 < 0 := by
    rw [quadCoeffU1_def]
    have hrat : αv * 48 / lam2v = 9 / 22 := by dsimp [lam2v]; field_simp [hα_pos.ne']; ring
    have hinv : (1 : ℝ) < 1 / Real.log 2 := (one_lt_div hlog_pos).mpr (by linarith only [hlog_lt])
    rw [hrat]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith only [hinv])
  have hu3_neg : quadCoeffU3 500 lam2v αv (7 / 100) 48 < 0 := by
    rw [quadCoeffU3_def]
    exact mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg (by positivity) (by linarith only [hlogb_lt]))
  have hchi (lam1 : ℝ) (hlam1 : 60 < lam1) :
      let χ := prop1ChiPrinted 500 lam1 lam2v (22 / (9 * Real.log 2)) αv (7 / 100) 48
      χ < 0 ∧ quadCoeffU1 lam2v αv (7 / 100) 48 * χ ^ 2 +
        quadCoeffU2 lam1 αv (7 / 100) 48 * χ + quadCoeffU3 500 lam2v αv (7 / 100) 48 ≠ 0 := by
    dsimp only
    set S := Real.sqrt (lam1 ^ 2 - 4 * (1 - 22 / (9 * Real.log 2)) * Real.logb 2 (lam2v / 500))
    set D := 2.885 * (1 - 1 / (22 / (9 * Real.log 2)))
    set χ := prop1ChiPrinted 500 lam1 lam2v (22 / (9 * Real.log 2)) αv (7 / 100) 48
    have hsub_pos : 0 < 4 * (1 - 22 / (9 * Real.log 2)) * Real.logb 2 (lam2v / 500) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (by linarith only [hlam3_low]))
        (by linarith only [hlogb_lt])
    have hsqrt_lt : S < lam1 :=
      (Real.sqrt_lt' (by linarith only [hlam1])).mpr (by linarith only [hsub_pos])
    have hinv : 1 / (22 / (9 * Real.log 2)) < 1 / 3.52 :=
      one_div_lt_one_div_of_lt (by norm_num) hlam3_low
    have hden_gt1 : (1 : ℝ) < D := by dsimp [D]; linarith only [hinv]
    have hdiv_lt : S / D < lam1 := by
      rw [div_lt_iff₀ (by linarith only [hden_gt1])]; nlinarith only [hsqrt_lt, hden_gt1, hlam1]
    have hpref : (42 / 25 : ℝ) < (7 / 100) * αv * 48 := by linarith only [hα_val, hδ_pos]
    have hchi_eq : χ = S / D - ((7 / 100) * αv * 48) * lam1 := by
      dsimp [χ, S, D]; rw [prop1ChiPrinted_def]; ring
    have hchi_lt : χ < 0 := by nlinarith only [hchi_eq, hdiv_lt, hpref, hlam1]
    have hu2_pos : 0 < quadCoeffU2 lam1 αv (7 / 100) 48 := by rw [quadCoeffU2_def]; positivity
    exact ⟨hchi_lt, ne_of_lt (add_neg (add_neg (mul_neg_of_neg_of_pos hu1_neg
      (sq_pos_of_neg hchi_lt)) (mul_neg_of_pos_of_neg hu2_pos hchi_lt)) hu3_neg)⟩
  simp only [Nat.cast_ofNat, hL1, hL2, hαFSO, hαOF, hΓep, hΓFSO, hΓOF, hlam2, hlam4, hlam3]
  have hp := hchi _ hp_low; have he := hchi _ he_low
  exact ⟨by decide, by decide, by norm_num, by norm_num, by norm_num, hδ_pos, by norm_num,
    by norm_num, hp.1, he.1, hp.2, he.2⟩

/-- Accuracy bound on the three-decimal printed approximation $2.443 \approx 1 + 1 / \ln 2$
inside `lambda1Printed`: for all parameter values, `lambda1Exact` and `lambda1Printed` differ
by strictly less than $5 \times 10^{-4}$. -/
theorem abs_lambda1Exact_sub_lambda1Printed_lt (L1 lam2 lam4 C_FSO Γ_OF M_OF : ℝ) :
    |lambda1Exact L1 lam2 lam4 C_FSO Γ_OF M_OF -
      lambda1Printed L1 lam2 lam4 C_FSO Γ_OF M_OF| < 5e-4 := by
  rw [lambda1Exact_def, lambda1Printed_def]
  have hdiff :
      (1 + 1 / Real.log 2 + Real.logb 2 (lam2 / L1) + (lam4 * C_FSO) / (Γ_OF * M_OF)) -
        (2.443 + Real.logb 2 (lam2 / L1) + (lam4 * C_FSO) / (Γ_OF * M_OF)) =
        1 / Real.log 2 - 1.443 := by ring
  rw [hdiff, abs_lt]
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlow : (1.4425 : ℝ) < 1 / Real.log 2 := by
    rw [lt_div_iff₀ hlog_pos]; linarith [Real.log_two_lt_d9]
  have hupp : 1 / Real.log 2 < (1.4435 : ℝ) := by
    rw [div_lt_iff₀ hlog_pos]; linarith [Real.log_two_gt_d9]
  constructor <;> linarith

/-- Accuracy bound on the three-decimal printed approximation $2.885 \approx 2 / \ln 2$ inside
`prop1ChiPrinted`: $|2 / \ln 2 - 2.885| < 5 \times 10^{-4}$. -/
theorem abs_twoDivLogTwo_sub_printed_lt : |2 / Real.log 2 - 2.885| < 5e-4 := by
  rw [abs_lt]
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlow : (2.8845 : ℝ) < 2 / Real.log 2 := by
    rw [lt_div_iff₀ hlog_pos]; linarith [Real.log_two_lt_d9]
  have hupp : 2 / Real.log 2 < (2.8855 : ℝ) := by
    rw [div_lt_iff₀ hlog_pos]; linarith [Real.log_two_gt_d9]
  constructor <;> linarith

/-- Repaired quadratic root $\chi = (-u_2 + \sqrt{u_2^2 - 4 u_1 u_3}) / (2 u_1)$ dividing both
numerator terms by $2 u_1 = -(2 / \ln 2) \Gamma_{\mathrm{OF}} \alpha_{\mathrm{OF}} M_{\mathrm{OF}}
(1 - 1 / \lambda_3)$, canceling $\Gamma_{\mathrm{OF}} \alpha_{\mathrm{OF}} M_{\mathrm{OF}}$. -/
noncomputable def prop1ChiRepaired (L1 lam1 lam2 lam3 : ℝ) : ℝ :=
  (lam1 - Real.sqrt (lam1 ^ 2 - 4 * (1 - lam3) * Real.logb 2 (lam2 / L1))) /
    ((2 / Real.log 2) * (1 - 1 / lam3))

/-- Definitional expansion of `prop1ChiRepaired`. -/
theorem prop1ChiRepaired_def (L1 lam1 lam2 lam3 : ℝ) :
    prop1ChiRepaired L1 lam1 lam2 lam3 = (lam1 - Real.sqrt (lam1 ^ 2 - 4 * (1 - lam3) *
      Real.logb 2 (lam2 / L1))) / ((2 / Real.log 2) * (1 - 1 / lam3)) := by rfl

/-- Repaired conjugate quadratic root $\chi = (-u_2 - \sqrt{u_2^2 - 4 u_1 u_3}) / (2 u_1)$ in
which both terms of the numerator are divided by $2 u_1$. -/
noncomputable def prop1ChiRepairedPlus (L1 lam1 lam2 lam3 : ℝ) : ℝ :=
  (lam1 + Real.sqrt (lam1 ^ 2 - 4 * (1 - lam3) * Real.logb 2 (lam2 / L1))) /
    ((2 / Real.log 2) * (1 - 1 / lam3))

/-- Definitional expansion of `prop1ChiRepairedPlus`. -/
theorem prop1ChiRepairedPlus_def (L1 lam1 lam2 lam3 : ℝ) :
    prop1ChiRepairedPlus L1 lam1 lam2 lam3 = (lam1 + Real.sqrt (lam1 ^ 2 - 4 * (1 - lam3) *
      Real.logb 2 (lam2 / L1))) / ((2 / Real.log 2) * (1 - 1 / lam3)) := by rfl

/-- Repaired closed-form capacity ratio $N^* = (-1 / C_{\mathrm{FSO}}) \log_2(\chi^*)$ obtained
from `prop1ChiRepaired`. -/
noncomputable def prop1OptimalNRepaired (C_FSO L1 lam1 lam2 lam3 : ℝ) : ℝ :=
  (-1 / C_FSO) * Real.logb 2 (prop1ChiRepaired L1 lam1 lam2 lam3)

/-- Definitional expansion of `prop1OptimalNRepaired`. -/
theorem prop1OptimalNRepaired_def (C_FSO L1 lam1 lam2 lam3 : ℝ) :
    prop1OptimalNRepaired C_FSO L1 lam1 lam2 lam3 =
      (-1 / C_FSO) * Real.logb 2 (prop1ChiRepaired L1 lam1 lam2 lam3) := by rfl

/-- Equivalence of `prop1ChiRepaired` and `prop1ChiRepairedPlus` with the standard quadratic
root formulas $(-u_2 \pm \sqrt{u_2^2 - 4 u_1 u_3}) / (2 u_1)$ whenever
$\Gamma_{\mathrm{OF}} \alpha_{\mathrm{OF}} M_{\mathrm{OF}} > 0$. -/
theorem prop1ChiRepaired_eq_quadratic_formula
    {L1 lam1 lam2 α_OF Γ_OF M_OF : ℝ}
    (hlam2 : lam2 ≠ 0) (hα : α_OF ≠ 0) (hM : M_OF ≠ 0)
    (hpos : 0 < Γ_OF * α_OF * M_OF) :
    let lam3 := lambda3 lam2 α_OF M_OF
    let u1 := quadCoeffU1 lam2 α_OF Γ_OF M_OF
    let u2 := quadCoeffU2 lam1 α_OF Γ_OF M_OF
    let u3 := quadCoeffU3 L1 lam2 α_OF Γ_OF M_OF
    prop1ChiRepaired L1 lam1 lam2 lam3 = (-u2 + Real.sqrt (u2 ^ 2 - 4 * u1 * u3)) / (2 * u1) ∧
      prop1ChiRepairedPlus L1 lam1 lam2 lam3 =
        (-u2 - Real.sqrt (u2 ^ 2 - 4 * u1 * u3)) / (2 * u1) := by
  dsimp only
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hc_ne : Γ_OF * α_OF * M_OF ≠ 0 := ne_of_gt hpos
  have hdisc :
      (quadCoeffU2 lam1 α_OF Γ_OF M_OF) ^ 2 -
          4 * quadCoeffU1 lam2 α_OF Γ_OF M_OF * quadCoeffU3 L1 lam2 α_OF Γ_OF M_OF =
        (Γ_OF * α_OF * M_OF) ^ 2 *
          (lam1 ^ 2 - 4 * (1 - lambda3 lam2 α_OF M_OF) * Real.logb 2 (lam2 / L1)) := by
    rw [quadCoeffU1_def, quadCoeffU2_def, quadCoeffU3_def, lambda3_def]; field_simp
  have hsqrt :
      Real.sqrt ((quadCoeffU2 lam1 α_OF Γ_OF M_OF) ^ 2 -
        4 * quadCoeffU1 lam2 α_OF Γ_OF M_OF * quadCoeffU3 L1 lam2 α_OF Γ_OF M_OF) =
      (Γ_OF * α_OF * M_OF) *
        Real.sqrt (lam1 ^ 2 - 4 * (1 - lambda3 lam2 α_OF M_OF) * Real.logb 2 (lam2 / L1)) := by
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  have hu1 : 2 * quadCoeffU1 lam2 α_OF Γ_OF M_OF =
      -(Γ_OF * α_OF * M_OF) * ((2 / Real.log 2) * (1 - 1 / lambda3 lam2 α_OF M_OF)) := by
    rw [quadCoeffU1_def, lambda3_def]; field_simp; ring
  rw [hsqrt, hu1, prop1ChiRepaired_def, prop1ChiRepairedPlus_def, quadCoeffU2_def]
  constructor
  · rw [show -(Γ_OF * α_OF * M_OF * lam1) + Γ_OF * α_OF * M_OF * Real.sqrt
        (lam1 ^ 2 - 4 * (1 - lambda3 lam2 α_OF M_OF) * Real.logb 2 (lam2 / L1)) =
      -(Γ_OF * α_OF * M_OF) * (lam1 - Real.sqrt
        (lam1 ^ 2 - 4 * (1 - lambda3 lam2 α_OF M_OF) * Real.logb 2 (lam2 / L1))) by ring,
      mul_div_mul_left _ _ (neg_ne_zero.mpr hc_ne)]
  · rw [show -(Γ_OF * α_OF * M_OF * lam1) - Γ_OF * α_OF * M_OF * Real.sqrt
        (lam1 ^ 2 - 4 * (1 - lambda3 lam2 α_OF M_OF) * Real.logb 2 (lam2 / L1)) =
      -(Γ_OF * α_OF * M_OF) * (lam1 + Real.sqrt
        (lam1 ^ 2 - 4 * (1 - lambda3 lam2 α_OF M_OF) * Real.logb 2 (lam2 / L1))) by ring,
      mul_div_mul_left _ _ (neg_ne_zero.mpr hc_ne)]

private theorem quad_root_eval
    {L1 lam1 lam2 α_OF Γ_OF M_OF S : ℝ}
    (hlam2 : lam2 ≠ 0) (hα : α_OF ≠ 0) (hM : M_OF ≠ 0)
    (hlam3_ne : lambda3 lam2 α_OF M_OF ≠ 1)
    (hS2 : S ^ 2 = lam1 ^ 2 - 4 * (1 - lambda3 lam2 α_OF M_OF) * Real.logb 2 (lam2 / L1)) :
    let χ := (lam1 - S) / ((2 / Real.log 2) * (1 - 1 / lambda3 lam2 α_OF M_OF))
    quadCoeffU1 lam2 α_OF Γ_OF M_OF * χ ^ 2 +
      quadCoeffU2 lam1 α_OF Γ_OF M_OF * χ +
      quadCoeffU3 L1 lam2 α_OF Γ_OF M_OF = 0 := by
  dsimp only
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlam3_zero : lambda3 lam2 α_OF M_OF ≠ 0 := by
    rw [lambda3_def]; exact div_ne_zero hlam2 (mul_ne_zero (mul_ne_zero hα hM) hlog2)
  have hsub : 1 - 1 / lambda3 lam2 α_OF M_OF ≠ 0 := fun h ↦
    hlam3_ne (((div_eq_one_iff_eq hlam3_zero).mp (by linarith)).symm)
  have hu1 : quadCoeffU1 lam2 α_OF Γ_OF M_OF =
      -(Γ_OF * α_OF * M_OF / Real.log 2) * (1 - 1 / lambda3 lam2 α_OF M_OF) := by
    rw [quadCoeffU1_def, lambda3_def]; field_simp; ring
  have hu3 : quadCoeffU3 L1 lam2 α_OF Γ_OF M_OF =
      Γ_OF * α_OF * M_OF * Real.log 2 * lambda3 lam2 α_OF M_OF * Real.logb 2 (lam2 / L1) := by
    rw [quadCoeffU3_def, lambda3_def]; field_simp
  rw [hu1, quadCoeffU2_def, hu3]
  have hcalc :
      -(Γ_OF * α_OF * M_OF / Real.log 2) * (1 - 1 / lambda3 lam2 α_OF M_OF) *
          ((lam1 - S) / ((2 / Real.log 2) * (1 - 1 / lambda3 lam2 α_OF M_OF))) ^ 2 +
        Γ_OF * α_OF * M_OF * lam1 *
          ((lam1 - S) / ((2 / Real.log 2) * (1 - 1 / lambda3 lam2 α_OF M_OF))) +
        Γ_OF * α_OF * M_OF * Real.log 2 * lambda3 lam2 α_OF M_OF * Real.logb 2 (lam2 / L1) =
      -(Γ_OF * α_OF * M_OF * Real.log 2 / (4 * (1 - 1 / lambda3 lam2 α_OF M_OF))) *
        (S ^ 2 - (lam1 ^ 2 - 4 * (1 - lambda3 lam2 α_OF M_OF) * Real.logb 2 (lam2 / L1))) := by
    field_simp [hsub]; ring
  rw [hcalc, hS2, sub_self, mul_zero]

/-- `prop1ChiRepaired` is an exact root of $u_1 \chi^2 + u_2 \chi + u_3 = 0$ whenever the
discriminant is nonnegative and $\lambda_3 \ne 1$. -/
theorem prop1ChiRepaired_is_root_of_eq39
    {L1 lam1 lam2 α_OF Γ_OF M_OF : ℝ}
    (hlam2 : lam2 ≠ 0) (hα : α_OF ≠ 0) (hM : M_OF ≠ 0)
    (hlam3_ne : lambda3 lam2 α_OF M_OF ≠ 1)
    (hdisc : 0 ≤ lam1 ^ 2 - 4 * (1 - lambda3 lam2 α_OF M_OF) * Real.logb 2 (lam2 / L1)) :
    let χ := prop1ChiRepaired L1 lam1 lam2 (lambda3 lam2 α_OF M_OF)
    quadCoeffU1 lam2 α_OF Γ_OF M_OF * χ ^ 2 +
      quadCoeffU2 lam1 α_OF Γ_OF M_OF * χ +
      quadCoeffU3 L1 lam2 α_OF Γ_OF M_OF = 0 :=
  quad_root_eval hlam2 hα hM hlam3_ne (Real.sq_sqrt hdisc)

/-- `prop1ChiRepairedPlus` is also an exact root of $u_1 \chi^2 + u_2 \chi + u_3 = 0$ whenever the
discriminant is nonnegative and $\lambda_3 \ne 1$. -/
theorem prop1ChiRepairedPlus_is_root_of_eq39
    {L1 lam1 lam2 α_OF Γ_OF M_OF : ℝ}
    (hlam2 : lam2 ≠ 0) (hα : α_OF ≠ 0) (hM : M_OF ≠ 0)
    (hlam3_ne : lambda3 lam2 α_OF M_OF ≠ 1)
    (hdisc : 0 ≤ lam1 ^ 2 - 4 * (1 - lambda3 lam2 α_OF M_OF) * Real.logb 2 (lam2 / L1)) :
    let χ := prop1ChiRepairedPlus L1 lam1 lam2 (lambda3 lam2 α_OF M_OF)
    quadCoeffU1 lam2 α_OF Γ_OF M_OF * χ ^ 2 +
      quadCoeffU2 lam1 α_OF Γ_OF M_OF * χ +
      quadCoeffU3 L1 lam2 α_OF Γ_OF M_OF = 0 := by
  dsimp only
  rw [prop1ChiRepairedPlus_def, ← sub_neg_eq_add lam1]
  exact quad_root_eval hlam2 hα hM hlam3_ne (by rw [neg_sq, Real.sq_sqrt hdisc])

/-- Inversion relation $2^{-N^* C_{\mathrm{FSO}}} = \chi^*$ for `prop1OptimalNRepaired` whenever
$\chi^* > 0$ and $C_{\mathrm{FSO}} \ne 0$. -/
theorem prop1OptimalNRepaired_rpow_eq_chi
    {C_FSO L1 lam1 lam2 lam3 : ℝ}
    (hC : C_FSO ≠ 0) (hchi : 0 < prop1ChiRepaired L1 lam1 lam2 lam3) :
    (2 : ℝ) ^ (-prop1OptimalNRepaired C_FSO L1 lam1 lam2 lam3 * C_FSO) =
      prop1ChiRepaired L1 lam1 lam2 lam3 := by
  rw [prop1OptimalNRepaired_def]
  have hexp : -((-1 / C_FSO) * Real.logb 2 (prop1ChiRepaired L1 lam1 lam2 lam3)) * C_FSO =
      Real.logb 2 (prop1ChiRepaired L1 lam1 lam2 lam3) := by field_simp
  rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) hchi]

/-- Whenever $0 < \lambda_2 < L_1$, $\lambda_3 > 1$, $\lambda_1 > 0$, and the discriminant is
nonnegative, `prop1ChiRepaired` is strictly positive (in the domain of $\log_2$). -/
theorem prop1ChiRepaired_pos
    {L1 lam1 lam2 lam3 : ℝ}
    (hL1 : 0 < L1) (hlam2 : 0 < lam2) (hlt : lam2 < L1) (hlam3 : 1 < lam3) (hlam1 : 0 < lam1)
    (hdisc : 0 ≤ lam1 ^ 2 - 4 * (1 - lam3) * Real.logb 2 (lam2 / L1)) :
    0 < prop1ChiRepaired L1 lam1 lam2 lam3 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_neg : Real.logb 2 (lam2 / L1) < 0 :=
    Real.logb_neg (by norm_num) (div_pos hlam2 hL1) ((div_lt_one hL1).mpr hlt)
  have hprod_pos : 0 < 4 * (1 - lam3) * Real.logb 2 (lam2 / L1) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) hlogb_neg
  have hsqrt_lt : Real.sqrt (lam1 ^ 2 - 4 * (1 - lam3) * Real.logb 2 (lam2 / L1)) < lam1 := by
    refine lt_of_pow_lt_pow_left₀ 2 hlam1.le ?_
    rw [Real.sq_sqrt hdisc]; linarith
  have hden_pos : 0 < (2 / Real.log 2) * (1 - 1 / lam3) := by
    have hinv_lt : 1 / lam3 < 1 := (div_lt_one (by linarith)).mpr hlam3
    exact mul_pos (div_pos (by norm_num) hlog2) (by linarith)
  rw [prop1ChiRepaired_def]
  exact div_pos (sub_pos.mpr hsqrt_lt) hden_pos

/-- Whenever $C_{\mathrm{FSO}} > 0$ and $0 < \chi^* \le 2^{-C_{\mathrm{FSO}}}$, the repaired
capacity ratio satisfies $N^* \ge 1$, ensuring fiber fronthaul capacity meets FSO capacity. -/
theorem one_le_prop1OptimalNRepaired_of_le
    {C_FSO L1 lam1 lam2 lam3 : ℝ}
    (hC : 0 < C_FSO) (hchi_pos : 0 < prop1ChiRepaired L1 lam1 lam2 lam3)
    (hchi_le : prop1ChiRepaired L1 lam1 lam2 lam3 ≤ (2 : ℝ) ^ (-C_FSO)) :
    1 ≤ prop1OptimalNRepaired C_FSO L1 lam1 lam2 lam3 := by
  have hlog_le : Real.logb 2 (prop1ChiRepaired L1 lam1 lam2 lam3) ≤ -C_FSO :=
    (Real.logb_le_logb_of_le (by norm_num) hchi_pos hchi_le).trans_eq
      (Real.logb_rpow (by norm_num) (by norm_num))
  rw [prop1OptimalNRepaired_def]
  calc
    (1 : ℝ) = (-1 / C_FSO) * (-C_FSO) := by field_simp
    _ ≤ (-1 / C_FSO) * Real.logb 2 (prop1ChiRepaired L1 lam1 lam2 lam3) :=
      mul_le_mul_of_nonpos_left hlog_le (div_nonpos_of_nonpos_of_nonneg (by norm_num) hC.le)

private theorem table2_prop1_chiRepaired_bounds
    {L1 lam1 lam2 : ℝ}
    (hL1 : 0 < L1) (hlam2_low : L1 / 16 < lam2) (hlam2_upp : lam2 < L1 / 4)
    (hlam1_low : 60 < lam1) :
    let lam3 := 22 / (9 * Real.log 2)
    0 < prop1ChiRepaired L1 lam1 lam2 lam3 ∧
      prop1ChiRepaired L1 lam1 lam2 lam3 < (2 : ℝ) ^ (-(2 : ℝ)) ∧
      1 < prop1OptimalNRepaired 2 L1 lam1 lam2 lam3 := by
  dsimp only
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_lt : Real.log 2 < (0.694 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlam2_pos : 0 < lam2 := by linarith only [hL1, hlam2_low]
  rcases table2_prop1_log_lam1_bounds hL1 hlam2_low hlam2_upp with
    ⟨hlogb_gt, hlogb_lt, hlam3_low, hlam3_upp, _⟩
  set lam3 := 22 / (9 * Real.log 2)
  set L := Real.logb 2 (lam2 / L1)
  have hprod_upp : 4 * (1 - lam3) * L < 41 := by
    nlinarith only [hlogb_gt, hlogb_lt, hlam3_low, hlam3_upp]
  have hdisc : 0 ≤ lam1 ^ 2 - 4 * (1 - lam3) * L := by nlinarith only [hlam1_low, hprod_upp]
  have hchi_pos : 0 < prop1ChiRepaired L1 lam1 lam2 lam3 :=
    prop1ChiRepaired_pos hL1 hlam2_pos (by linarith only [hL1, hlam2_upp])
      (by linarith only [hlam3_low]) (by linarith only [hlam1_low]) hdisc
  have hden_eq : (2 / Real.log 2) * (1 - 1 / lam3) = 2 / Real.log 2 - 9 / 11 := by
    dsimp [lam3]; field_simp [hlog_pos.ne']; ring
  have h2log : (20 / 7 : ℝ) < 2 / Real.log 2 := by
    rw [lt_div_iff₀ hlog_pos]; linarith only [hlog_lt]
  have hden_gt2 : (2 : ℝ) < (2 / Real.log 2) * (1 - 1 / lam3) := by linarith only [hden_eq, h2log]
  have hnum_lt : lam1 - Real.sqrt (lam1 ^ 2 - 4 * (1 - lam3) * L) < 1 / 2 := by
    have hsq_lt : (lam1 - 1 / 2) ^ 2 < (Real.sqrt (lam1 ^ 2 - 4 * (1 - lam3) * L)) ^ 2 := by
      rw [Real.sq_sqrt hdisc]; nlinarith only [hlam1_low, hprod_upp]
    linarith only [lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq_lt]
  have hpow2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [show -(2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have hchi_lt : prop1ChiRepaired L1 lam1 lam2 lam3 < (2 : ℝ) ^ (-(2 : ℝ)) := by
    rw [prop1ChiRepaired_def, hpow2]
    exact lt_trans (div_lt_div_of_pos_right hnum_lt (by linarith only [hden_gt2]))
      (lt_of_lt_of_eq (div_lt_div_of_pos_left (by norm_num) (by norm_num) hden_gt2) (by norm_num))
  have hN_gt : 1 < prop1OptimalNRepaired 2 L1 lam1 lam2 lam3 := by
    rw [prop1OptimalNRepaired_def]
    have hlog_lt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hchi_pos hchi_lt
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog_lt
    linarith only [hlog_lt]
  exact ⟨hchi_pos, hchi_lt, hN_gt⟩

/-- On the Table II network configuration at $\beta = 1$ with
$\delta^2 = \mathrm{table2NoisePower}$, the repaired root `prop1ChiRepaired` satisfies
$0 < \chi^* < 2^{-2}$ and therefore yields a repaired capacity ratio $N^* \ge 1$. -/
theorem prop1ChiRepaired_lt_rpow_neg_two_table2 :
    let M : ℕ := 100; let K : ℕ := 10; let M_OF : ℕ := 48; let C_FSO : ℝ := 2
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let β : ℝ := 1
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
    0 < prop1ChiRepaired L1 lam1_e lam2 lam3 ∧
      prop1ChiRepaired L1 lam1_e lam2 lam3 < (2 : ℝ) ^ (-(2 : ℝ)) ∧
      1 ≤ prop1OptimalNRepaired 2 L1 lam1_e lam2 lam3 := by
  dsimp only
  have hδ_bounds := table2NoisePower_bounds
  set αv := alphaOF (10 : ℝ) 0.1 0.5 1 table2NoisePower
  have hαOF : alphaOF (10 : ℝ) 0.1 0.5 1 table2NoisePower = αv := rfl
  set lam2v := (352 / 3) * αv
  rcases table2_prop1_eval 1 (by norm_num) hαOF.symm with
    ⟨_, hL1, hαFSO, hL2, hΓep, hΓFSO, hΓOF, hlam2, hlam4, hlam3⟩
  rw [show (500 : ℝ) * 1 ^ 2 = 500 by norm_num] at hL1
  have hα_val : αv = 0.5 + table2NoisePower := by dsimp [αv]; norm_num [alphaOF_def]
  have hlam2_low : (500 : ℝ) / 16 < lam2v := by dsimp [lam2v]; linarith only [hα_val, hδ_bounds.1]
  have hlam2_upp : lam2v < (500 : ℝ) / 4 := by dsimp [lam2v]; linarith only [hα_val, hδ_bounds.2]
  rcases table2_prop1_log_lam1_bounds (by norm_num : (0 : ℝ) < 500) hlam2_low hlam2_upp with
    ⟨_, _, _, _, _, _, he_low, _⟩
  simp only [Nat.cast_ofNat, hL1, hL2, hαFSO, hαOF, hΓep, hΓFSO, hΓOF, hlam2, hlam4, hlam3]
  have hres := table2_prop1_chiRepaired_bounds (by norm_num) hlam2_low hlam2_upp he_low
  exact ⟨hres.1, hres.2.1, one_le_prop1OptimalNRepaired_of_le (by norm_num) hres.1 hres.2.1.le⟩

/-- Counterexample on the Table II network configuration with realistic large-scale path-loss
$\beta = 10^{-11}$ and $\delta^2 = \mathrm{table2NoisePower}$ satisfying all standing physical and
ordering assumptions: `prop1ChiRepaired` satisfies $0 < \chi^* < 2^{-2}$
(`prop1OptimalNRepaired > 1`), whereas `prop1ChiPrinted` satisfies $\chi > 1$ ($N^* < 0$) and is
not a quadratic root. -/
theorem prop1ChiPrinted_realisticPathLoss_counterexample :
    let M : ℕ := 100; let K : ℕ := 10; let M_FSO : ℕ := 52; let M_OF : ℕ := 48
    let C_FSO : ℝ := 2; let N : ℝ := 2
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let β : ℝ := 1e-11
    let δSq : ℝ := table2NoisePower; let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
    let P_fh_FSO : ℝ := 0.3e-9; let P_fh_OF : ℝ := 0.25e-9
    let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    let lam2 := lambda2 (M : ℝ) (M_OF : ℝ) L2 α_FSO; let lam3 := lambda3 lam2 α_OF (M_OF : ℝ)
    let lam4 := lambda4 (M : ℝ) (M_OF : ℝ) Γ_ep Γ_FSO
    let lam1_p := lambda1Printed L1 lam2 lam4 C_FSO Γ_OF (M_OF : ℝ)
    let lam1_e := lambda1Exact L1 lam2 lam4 C_FSO Γ_OF (M_OF : ℝ)
    let χ_p := prop1ChiPrinted L1 lam1_p lam2 lam3 α_OF Γ_OF (M_OF : ℝ)
    let χ_e := prop1ChiPrinted L1 lam1_e lam2 lam3 α_OF Γ_OF (M_OF : ℝ)
    let χ_rep_p := prop1ChiRepaired L1 lam1_p lam2 lam3
    let χ_rep_e := prop1ChiRepaired L1 lam1_e lam2 lam3
    M_FSO ≤ M ∧ M_OF = M - M_FSO ∧ 0 < C_FSO ∧ 1 ≤ N ∧
      0 < β ∧ 0 < δSq ∧ μ_FSO ≤ μ_OF ∧ P_fh_OF ≤ P_fh_FSO ∧
      0 < χ_rep_p ∧ χ_rep_p < (2 : ℝ) ^ (-(2 : ℝ)) ∧
      1 < prop1OptimalNRepaired C_FSO L1 lam1_p lam2 lam3 ∧
      0 < χ_rep_e ∧ χ_rep_e < (2 : ℝ) ^ (-(2 : ℝ)) ∧
      1 < prop1OptimalNRepaired C_FSO L1 lam1_e lam2 lam3 ∧
      1 < χ_p ∧ prop1OptimalNPrinted C_FSO L1 lam1_p lam2 lam3 α_OF Γ_OF (M_OF : ℝ) < 0 ∧
      1 < χ_e ∧ prop1OptimalNPrinted C_FSO L1 lam1_e lam2 lam3 α_OF Γ_OF (M_OF : ℝ) < 0 ∧
      quadCoeffU1 lam2 α_OF Γ_OF (M_OF : ℝ) * χ_p ^ 2 +
        quadCoeffU2 lam1_p α_OF Γ_OF (M_OF : ℝ) * χ_p +
        quadCoeffU3 L1 lam2 α_OF Γ_OF (M_OF : ℝ) ≠ 0 ∧
      quadCoeffU1 lam2 α_OF Γ_OF (M_OF : ℝ) * χ_e ^ 2 +
        quadCoeffU2 lam1_e α_OF Γ_OF (M_OF : ℝ) * χ_e +
        quadCoeffU3 L1 lam2 α_OF Γ_OF (M_OF : ℝ) ≠ 0 := by
  dsimp only
  have hlog_pos : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h1log_upp : 1 / Real.log 2 < (1.45 : ℝ) := by
    rw [div_lt_iff₀ hlog_pos]; linarith only [Real.log_two_gt_d9]
  have hδ_pos := table2NoisePower_pos
  have hδ_bounds := table2NoisePower_bounds
  set αv := alphaOF (10 : ℝ) 0.1 0.5 1e-11 table2NoisePower
  have hαOF : alphaOF (10 : ℝ) 0.1 0.5 1e-11 table2NoisePower = αv := rfl
  set lam2v := (352 / 3) * αv
  rcases table2_prop1_eval 1e-11 (by norm_num) hαOF.symm with
    ⟨hα_pos, hL1, hαFSO, hL2, hΓep, hΓFSO, hΓOF, hlam2, hlam4, hlam3⟩
  rw [show (500 : ℝ) * (1e-11 : ℝ) ^ 2 = 5e-20 by norm_num] at hL1
  have hα_val : αv = (5e-12 + table2NoisePower) * 1e-11 := by dsimp [αv]; norm_num [alphaOF_def]
  have hα_upp : αv < 1e-22 := by linarith only [hα_val, hδ_bounds.2]
  have hlam2_low : (5e-20 : ℝ) / 16 < lam2v := by
    dsimp [lam2v]; linarith only [hα_val, hδ_bounds.1]
  have hlam2_upp : lam2v < (5e-20 : ℝ) / 4 := by
    dsimp [lam2v]; linarith only [hα_val, hδ_bounds.2]
  rcases table2_prop1_log_lam1_bounds (by norm_num : (0 : ℝ) < 5e-20) hlam2_low hlam2_upp with
    ⟨hlogb_gt, hlogb_lt, hlam3_low, hlam3_upp, hp_low, hp_upp, he_low, he_upp⟩
  have hchi_pr (lam1 : ℝ) (hlam1_low : 60 < lam1) (hlam1_upp : lam1 < 63) :
      let χ := prop1ChiPrinted 5e-20 lam1 lam2v (22 / (9 * Real.log 2)) αv (7 / 100) 48
      1 < χ ∧ prop1OptimalNPrinted 2 5e-20 lam1 lam2v
          (22 / (9 * Real.log 2)) αv (7 / 100) 48 < 0 ∧
        quadCoeffU1 lam2v αv (7 / 100) 48 * χ ^ 2 +
          quadCoeffU2 lam1 αv (7 / 100) 48 * χ + quadCoeffU3 5e-20 lam2v αv (7 / 100) 48 ≠ 0 := by
    dsimp only
    set L := Real.logb 2 (lam2v / 5e-20)
    set S := Real.sqrt (lam1 ^ 2 - 4 * (1 - 22 / (9 * Real.log 2)) * L)
    set D := 2.885 * (1 - 1 / (22 / (9 * Real.log 2)))
    set χ := prop1ChiPrinted 5e-20 lam1 lam2v (22 / (9 * Real.log 2)) αv (7 / 100) 48
    have hprod_pos : 0 < 4 * (1 - 22 / (9 * Real.log 2)) * L :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (by linarith only [hlam3_low]))
        (by linarith only [hlogb_lt])
    have hprod_upp : 4 * (1 - 22 / (9 * Real.log 2)) * L < 41 := by
      nlinarith only [hlogb_gt, hlogb_lt, hlam3_low, hlam3_upp]
    have hsqrt_gt : 59 < S := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith only [hlam1_low, hprod_upp]
    have hsqrt_lt : S < 63 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith only [hlam1_low, hlam1_upp, hprod_pos])
    have hinv_low := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 3.52) hlam3_low
    have hinv_upp := one_div_lt_one_div_of_lt (by linarith only [hlam3_low]) hlam3_upp
    have hden_low : (2.06 : ℝ) < D := by dsimp [D]; linarith only [hinv_low]
    have hden_upp : D < (2.07 : ℝ) := by dsimp [D]; linarith only [hinv_upp]
    have hdiv_gt : 27 < S / D := by
      rw [lt_div_iff₀ (by linarith only [hden_low])]; nlinarith only [hsqrt_gt, hden_upp]
    have hdiv_lt : S / D < 31 := by
      rw [div_lt_iff₀ (by linarith only [hden_low])]; nlinarith only [hsqrt_lt, hden_low]
    have htiny : (7 / 100) * αv * 48 * lam1 < 1 := by
      nlinarith only [hα_pos, hα_upp, hlam1_low, hlam1_upp]
    have hpos_pref : 0 < (7 / 100) * αv * 48 * lam1 := by positivity
    have hchi_eq : χ = S / D - ((7 / 100) * αv * 48) * lam1 := by
      dsimp [χ, S, D]; rw [prop1ChiPrinted_def]; ring
    have hchi_low : 26 < χ := by linarith only [hchi_eq, hdiv_gt, htiny]
    have hchi_upp : χ < 31 := by linarith only [hchi_eq, hdiv_lt, hpos_pref]
    have hchi_gt1 : 1 < χ := by linarith only [hchi_low]
    have hN_neg : prop1OptimalNPrinted 2 5e-20 lam1 lam2v
        (22 / (9 * Real.log 2)) αv (7 / 100) 48 < 0 := by
      rw [prop1OptimalNPrinted_def]
      exact mul_neg_of_neg_of_pos (by norm_num)
        (Real.logb_pos (by norm_num : (1 : ℝ) < 2) hchi_gt1)
    have hfac : quadCoeffU1 lam2v αv (7 / 100) 48 * χ ^ 2 +
        quadCoeffU2 lam1 αv (7 / 100) 48 * χ + quadCoeffU3 5e-20 lam2v αv (7 / 100) 48 =
        ((7 / 100) * αv * 48) *
          ((9 / 22 - 1 / Real.log 2) * χ ^ 2 + lam1 * χ + (22 / 9) * L) := by
      rw [quadCoeffU1_def, quadCoeffU2_def, quadCoeffU3_def]
      have hr1 : αv * 48 / lam2v = 9 / 22 := by dsimp [lam2v]; field_simp [hα_pos.ne']; ring
      have hr2 : lam2v / (αv * 48) = 22 / 9 := by dsimp [lam2v]; field_simp [hα_pos.ne']; ring
      rw [hr1, hr2]; ring
    have hlin : 27 < (9 / 22 - 1 / Real.log 2) * χ + lam1 := by
      nlinarith only [h1log_upp, hchi_low, hchi_upp, hlam1_low]
    have hmul : 702 < χ * ((9 / 22 - 1 / Real.log 2) * χ + lam1) := by
      nlinarith only [hlin, hchi_low]
    have hquad_pos : 0 < quadCoeffU1 lam2v αv (7 / 100) 48 * χ ^ 2 +
        quadCoeffU2 lam1 αv (7 / 100) 48 * χ + quadCoeffU3 5e-20 lam2v αv (7 / 100) 48 := by
      rw [hfac]; exact mul_pos (by positivity) (by nlinarith only [hmul, hlogb_gt])
    exact ⟨hchi_gt1, hN_neg, hquad_pos.ne'⟩
  simp only [Nat.cast_ofNat, hL1, hL2, hαFSO, hαOF, hΓep, hΓFSO, hΓOF, hlam2, hlam4, hlam3]
  have hrep_p := table2_prop1_chiRepaired_bounds (by norm_num) hlam2_low hlam2_upp hp_low
  have hrep_e := table2_prop1_chiRepaired_bounds (by norm_num) hlam2_low hlam2_upp he_low
  have hp := hchi_pr _ hp_low hp_upp; have he := hchi_pr _ he_low he_upp
  exact ⟨by decide, by decide, by norm_num, by norm_num, by norm_num, hδ_pos, by norm_num,
    by norm_num, hrep_p.1, hrep_p.2.1, hrep_p.2.2, hrep_e.1, hrep_e.2.1, hrep_e.2.2,
    hp.1, hp.2.1, he.1, he.2.1, hp.2.2, he.2.2⟩

/-! ### Appendix C and Proposition 2: Optimal Fiber Access-Point Count $M_{\mathrm{OF}}^*$ -/

/-- Printed baseline distortion parameter $\kappa_1 = L_2 + M \alpha_{\mathrm{OF}}$ in the
fixed-$N$ optimization over $M_{\mathrm{OF}}$. -/
noncomputable def kappa1Printed (M L2 α_OF : ℝ) : ℝ := L2 + M * α_OF

/-- Definitional expansion of `kappa1Printed`. -/
theorem kappa1Printed_def (M L2 α_OF : ℝ) : kappa1Printed M L2 α_OF = L2 + M * α_OF := by rfl

/-- Repaired baseline distortion parameter $\kappa_1 = L_2 + M \alpha_{\mathrm{FSO}}$ collecting
the $M_{\mathrm{OF}}$-independent terms in
$L_2 + (M - M_{\mathrm{OF}}) \alpha_{\mathrm{FSO}} +
M_{\mathrm{OF}} \alpha_{\mathrm{OF}} / (2^{N C_{\mathrm{FSO}}} - 1)$. -/
noncomputable def kappa1Repaired (M L2 α_FSO : ℝ) : ℝ := L2 + M * α_FSO

/-- Definitional expansion of `kappa1Repaired`. -/
theorem kappa1Repaired_def (M L2 α_FSO : ℝ) : kappa1Repaired M L2 α_FSO = L2 + M * α_FSO := by rfl

/-- Differential quantization distortion parameter
$\kappa_2 = \alpha_{\mathrm{FSO}} - \alpha_{\mathrm{OF}} / (2^{N C_{\mathrm{FSO}}} - 1)$ per
access point switched from FSO to optical fiber. -/
noncomputable def kappa2 (N C_FSO α_FSO α_OF : ℝ) : ℝ :=
  α_FSO - α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1)

/-- Definitional expansion of `kappa2`. -/
theorem kappa2_def (N C_FSO α_FSO α_OF : ℝ) :
    kappa2 N C_FSO α_FSO α_OF = α_FSO - α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1) := by rfl

/-- All-FSO baseline power-plus-cost parameter
$\kappa_3 = \Gamma_{ep} + M \Gamma_{\mathrm{FSO}}$. -/
noncomputable def kappa3 (M Γ_ep Γ_FSO : ℝ) : ℝ := Γ_ep + M * Γ_FSO

/-- Definitional expansion of `kappa3`. -/
theorem kappa3_def (M Γ_ep Γ_FSO : ℝ) : kappa3 M Γ_ep Γ_FSO = Γ_ep + M * Γ_FSO := by rfl

/-- Incremental power-plus-cost parameter
$\kappa_4 = N \Gamma_{\mathrm{OF}} - \Gamma_{\mathrm{FSO}}$ per access point switched from FSO to
optical fiber. -/
noncomputable def kappa4 (N Γ_FSO Γ_OF : ℝ) : ℝ := N * Γ_OF - Γ_FSO

/-- Definitional expansion of `kappa4`. -/
theorem kappa4_def (N Γ_FSO Γ_OF : ℝ) : kappa4 N Γ_FSO Γ_OF = N * Γ_OF - Γ_FSO := by rfl

/-- Normalized objective $\Lambda(N, M_{\mathrm{OF}})$ parameterized in terms of
$(\kappa_1, \kappa_2, \kappa_3, \kappa_4)$ as a function of $M_{\mathrm{OF}}$. -/
noncomputable def eq40Objective (L1 κ1 κ2 κ3 κ4 M_OF : ℝ) : ℝ :=
  Real.logb 2 (1 + L1 / (κ1 - κ2 * M_OF)) / (κ3 + κ4 * M_OF)

/-- Definitional expansion of `eq40Objective`. -/
theorem eq40Objective_def (L1 κ1 κ2 κ3 κ4 M_OF : ℝ) :
    eq40Objective L1 κ1 κ2 κ3 κ4 M_OF =
      Real.logb 2 (1 + L1 / (κ1 - κ2 * M_OF)) / (κ3 + κ4 * M_OF) := by rfl

/-- With `kappa1Repaired`, `eq40Objective` is identically equal to `lambdaObjective`. -/
theorem lambdaObjective_eq_eq40Objective_repaired
    (M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO : ℝ) :
    lambdaObjective M M_OF N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO =
      eq40Objective L1 (kappa1Repaired M L2 α_FSO) (kappa2 N C_FSO α_FSO α_OF)
        (kappa3 M Γ_ep Γ_FSO) (kappa4 N Γ_FSO Γ_OF) M_OF := by
  rw [lambdaObjective_def, eq40Objective_def, kappa1Repaired_def, kappa2_def,
    kappa3_def, kappa4_def]
  have h1 :
      L2 + (M - M_OF) * α_FSO + M_OF * (α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1)) =
        (L2 + M * α_FSO) - (α_FSO - α_OF / ((2 : ℝ) ^ (N * C_FSO) - 1)) * M_OF := by ring
  have h2 :
      Γ_ep + (M - M_OF) * Γ_FSO + N * M_OF * Γ_OF =
        (Γ_ep + M * Γ_FSO) + (N * Γ_OF - Γ_FSO) * M_OF := by ring
  rw [h1, h2]

/-- Whenever $M \ne 0$, $\alpha_{\mathrm{OF}} \ne 0$, $C_{\mathrm{FSO}} > 0$, and
$C_{\mathrm{FSO}} \ne 1$, the printed parameter $\kappa_1 = L_2 + M \alpha_{\mathrm{OF}}$ differs
strictly from the repaired parameter $\kappa_1 = L_2 + M \alpha_{\mathrm{FSO}}$. -/
theorem kappa1Printed_ne_kappa1Repaired
    {M K ρ_u η β δSq C_FSO : ℝ}
    (hM : M ≠ 0) (hα : alphaOF K ρ_u η β δSq ≠ 0) (hC_pos : 0 < C_FSO) (hC_ne : C_FSO ≠ 1) :
    kappa1Printed M (paramL2 M K ρ_u η β δSq) (alphaOF K ρ_u η β δSq) ≠
      kappa1Repaired M (paramL2 M K ρ_u η β δSq) (alphaFSO K ρ_u η β δSq C_FSO) := by
  rw [kappa1Printed_def, kappa1Repaired_def, alphaFSO_eq_alphaOF_div]
  intro heq
  have hdiv : alphaOF K ρ_u η β δSq =
      alphaOF K ρ_u η β δSq / ((2 : ℝ) ^ C_FSO - 1) := mul_left_cancel₀ hM (by linarith)
  have hsub_ne : (2 : ℝ) ^ C_FSO - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hC_pos))
  have hpow_eq : (2 : ℝ) ^ C_FSO - 1 = 1 :=
    mul_left_cancel₀ hα (by linarith [(div_eq_iff hsub_ne).mp hdiv.symm])
  have hpow2 : (2 : ℝ) ^ C_FSO = (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  exact hC_ne (StrictMono.injective (Real.strictMono_rpow_of_base_gt_one (by norm_num)) hpow2)

/-- Generalization of the Proposition 2 $\kappa_1$ counterexample to any positive homogeneous
large-scale fading coefficient $\beta > 0$ on the Table II benchmark configuration
($M = 100$, $K = 10$, $M_{\mathrm{OF}} = 48$, $N = 2$, $C_{\mathrm{FSO}} = 2$,
$\delta^2 = \mathrm{table2NoisePower}$): evaluating `eq40Objective` with the printed parameter
`kappa1Printed` never equals `lambdaObjective`. -/
theorem lambdaObjective_ne_eq40Objective_printed_of_pos {β : ℝ} (hβ : 0 < β) :
    let M : ℕ := 100; let K : ℕ := 10; let M_OF : ℕ := 48; let C_FSO : ℝ := 2; let N : ℝ := 2
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let δSq : ℝ := table2NoisePower
    let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825; let P_fh_FSO : ℝ := 0.3e-9
    let P_fh_OF : ℝ := 0.25e-9; let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    lambdaObjective (M : ℝ) (M_OF : ℝ) N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≠
      eq40Objective L1 (kappa1Printed (M : ℝ) L2 α_OF)
        (kappa2 N C_FSO α_FSO α_OF) (kappa3 (M : ℝ) Γ_ep Γ_FSO)
        (kappa4 N Γ_FSO Γ_OF) (M_OF : ℝ) := by
  dsimp only
  rw [lambdaObjective_eq_eq40Objective_repaired, eq40Objective_def, eq40Objective_def]
  have hδ_pos : 0 < table2NoisePower := table2NoisePower_pos
  set α := alphaOF 10 0.1 0.5 β table2NoisePower
  set L1 := paramL1 100 0.1 0.5 β
  have hαOF_pos : 0 < α := alphaOF_pos (by norm_num) (by norm_num) (by norm_num) hβ hδ_pos
  have hL1_pos : 0 < L1 := paramL1_pos (by norm_num) (by norm_num) (by norm_num) hβ.ne'
  have hL2_pos : 0 < paramL2 100 10 0.1 0.5 β table2NoisePower :=
    paramL2_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hβ hδ_pos
  have hαFSO_eq : alphaFSO 10 0.1 0.5 β table2NoisePower 2 = α / 3 := by
    rw [alphaFSO_eq_alphaOF_div, show (2 : ℝ) ^ (2 : ℝ) - 1 = 3 by norm_num]
  have hκ2_eq : kappa2 2 2 (alphaFSO 10 0.1 0.5 β table2NoisePower 2) α = (4 / 15) * α := by
    rw [kappa2_def, hαFSO_eq, show (2 : ℝ) ^ ((2 : ℝ) * 2) - 1 = 15 by norm_num]; ring
  simp only [Nat.cast_ofNat]
  set D_rep := kappa1Repaired 100 (paramL2 100 10 0.1 0.5 β table2NoisePower)
      (alphaFSO 10 0.1 0.5 β table2NoisePower 2) -
    kappa2 2 2 (alphaFSO 10 0.1 0.5 β table2NoisePower 2) α * 48
  set D_pr := kappa1Printed 100 (paramL2 100 10 0.1 0.5 β table2NoisePower) α -
    kappa2 2 2 (alphaFSO 10 0.1 0.5 β table2NoisePower 2) α * 48
  have hden_rep_pos : 0 < D_rep := by
    dsimp only [D_rep]
    rw [kappa1Repaired_def, hκ2_eq, hαFSO_eq]; linarith only [hL2_pos, hαOF_pos]
  have hden_lt : D_rep < D_pr := by
    dsimp only [D_rep, D_pr]
    rw [kappa1Repaired_def, kappa1Printed_def, hαFSO_eq]; linarith only [hαOF_pos]
  have houter_pos : 0 < kappa3 100
        (gammaEp 10 0.1 0.5 (fun _ : Fin 100 ↦ (0.2 : ℝ)) (fun _ : Fin 100 ↦ (0.825 : ℝ)))
        (gammaFSO 20e6 2 0.3e-9 0.003) +
      kappa4 2 (gammaFSO 20e6 2 0.3e-9 0.003) (gammaOF 20e6 2 0.25e-9 0.03) * 48 := by
    norm_num [kappa3_def, kappa4_def, gammaEp_def, gammaFSO_def, gammaOF_def]
  have hdiv_gt : 1 + L1 / D_pr < 1 + L1 / D_rep := by
    linarith only [div_lt_div_of_pos_left hL1_pos hden_rep_pos hden_lt]
  have harg_pos : 0 < 1 + L1 / D_pr := by
    linarith only [div_pos hL1_pos (lt_trans hden_rep_pos hden_lt)]
  exact ne_of_gt (div_lt_div_of_pos_right
    (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) harg_pos hdiv_gt) houter_pos)

/-- Counterexample on the Table II benchmark configuration ($M = 100$, $K = 10$,
$M_{\mathrm{OF}} = 48$, $N = 2$, $C_{\mathrm{FSO}} = 2$, $\beta = 1$): evaluating `eq40Objective`
with the printed parameter `kappa1Printed` does not equal `lambdaObjective`. -/
theorem lambdaObjective_ne_eq40Objective_printed_counterexample :
    let M : ℕ := 100; let K : ℕ := 10; let M_OF : ℕ := 48
    let C_FSO : ℝ := 2; let N : ℝ := 2
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let β : ℝ := 1
    let δSq : ℝ := table2NoisePower; let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825
    let P_fh_FSO : ℝ := 0.3e-9; let P_fh_OF : ℝ := 0.25e-9
    let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let L1 := paramL1 (M : ℝ) ρ_u η β; let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO
    let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO
    let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    lambdaObjective (M : ℝ) (M_OF : ℝ) N L1 L2 α_FSO α_OF Γ_ep Γ_FSO Γ_OF C_FSO ≠
      eq40Objective L1 (kappa1Printed (M : ℝ) L2 α_OF)
        (kappa2 N C_FSO α_FSO α_OF) (kappa3 (M : ℝ) Γ_ep Γ_FSO)
        (kappa4 N Γ_FSO Γ_OF) (M_OF : ℝ) :=
  lambdaObjective_ne_eq40Objective_printed_of_pos (by norm_num)

/-- Exact first derivative of `eq40Objective` with respect to $M_{\mathrm{OF}}$. -/
theorem hasDerivAt_eq40Objective
    {L1 κ1 κ2 κ3 κ4 M_OF : ℝ}
    (hL1 : 0 < L1) (hA : 0 < κ1 - κ2 * M_OF) (hB : κ3 + κ4 * M_OF ≠ 0) :
    HasDerivAt (eq40Objective L1 κ1 κ2 κ3 κ4)
      (((κ3 + κ4 * M_OF) *
          ((κ2 * L1) / ((κ1 - κ2 * M_OF) * (κ1 - κ2 * M_OF + L1) * Real.log 2)) +
        κ4 * Real.logb 2 (1 - L1 / (κ1 - κ2 * M_OF + L1))) /
        (κ3 + κ4 * M_OF) ^ 2) M_OF := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hA_ne : κ1 - κ2 * M_OF ≠ 0 := ne_of_gt hA
  have hAL1_ne : κ1 - κ2 * M_OF + L1 ≠ 0 := ne_of_gt (by linarith)
  have h1p_ne : 1 + L1 / (κ1 - κ2 * M_OF) ≠ 0 := ne_of_gt (by linarith [div_pos hL1 hA])
  have hA_deriv : HasDerivAt (fun x : ℝ ↦ κ1 - κ2 * x) (-κ2) M_OF := by
    simpa using (hasDerivAt_id M_OF).const_mul κ2 |>.const_sub κ1
  have hinner_deriv : HasDerivAt (fun x : ℝ ↦ 1 + L1 / (κ1 - κ2 * x))
      ((κ2 * L1) / (κ1 - κ2 * M_OF) ^ 2) M_OF := by
    refine (((hasDerivAt_const M_OF L1).div hA_deriv hA_ne).const_add 1).congr_deriv ?_; ring
  have hlog_deriv :
      HasDerivAt (fun x : ℝ ↦ Real.logb 2 (1 + L1 / (κ1 - κ2 * x)))
        ((κ2 * L1) / ((κ1 - κ2 * M_OF) * (κ1 - κ2 * M_OF + L1) * Real.log 2)) M_OF := by
    change HasDerivAt (fun x : ℝ ↦ Real.log (1 + L1 / (κ1 - κ2 * x)) / Real.log 2) _ M_OF
    refine ((hinner_deriv.log h1p_ne).div_const (Real.log 2)).congr_deriv ?_
    have h1p_eq : 1 + L1 / (κ1 - κ2 * M_OF) = (κ1 - κ2 * M_OF + L1) / (κ1 - κ2 * M_OF) := by
      field_simp
    rw [h1p_eq]; field_simp
  have hB_deriv : HasDerivAt (fun x : ℝ ↦ κ3 + κ4 * x) κ4 M_OF := by
    simpa using ((hasDerivAt_id M_OF).const_mul κ4).const_add κ3
  have hquot : HasDerivAt (eq40Objective L1 κ1 κ2 κ3 κ4) _ M_OF := hlog_deriv.div hB_deriv hB
  have hlog_inv : -Real.logb 2 (1 + L1 / (κ1 - κ2 * M_OF)) =
      Real.logb 2 (1 - L1 / (κ1 - κ2 * M_OF + L1)) := by
    rw [← Real.logb_inv]; congr 1; field_simp; ring
  refine hquot.congr_deriv ?_; rw [← hlog_inv]; ring

/-- `deriv` form of the first derivative of `eq40Objective` with respect to $M_{\mathrm{OF}}$. -/
theorem deriv_eq40Objective
    {L1 κ1 κ2 κ3 κ4 M_OF : ℝ}
    (hL1 : 0 < L1) (hA : 0 < κ1 - κ2 * M_OF) (hB : κ3 + κ4 * M_OF ≠ 0) :
    deriv (eq40Objective L1 κ1 κ2 κ3 κ4) M_OF =
      (((κ3 + κ4 * M_OF) *
          ((κ2 * L1) / ((κ1 - κ2 * M_OF) * (κ1 - κ2 * M_OF + L1) * Real.log 2)) +
        κ4 * Real.logb 2 (1 - L1 / (κ1 - κ2 * M_OF + L1))) /
        (κ3 + κ4 * M_OF) ^ 2) :=
  (hasDerivAt_eq40Objective hL1 hA hB).deriv

/-- Factored linearized stationary expression
$\frac{L_1}{\kappa_1 - \kappa_2 M_{\mathrm{OF}} + L_1}
\left(\frac{\kappa_2 (\kappa_3 + \kappa_4 M_{\mathrm{OF}})}{\kappa_1 - \kappa_2 M_{\mathrm{OF}}} -
\kappa_4\right)$ obtained from `deriv_eq40Objective` via $\ln(1 - x) \approx -x$. -/
noncomputable def eq41LinearizedStationary (L1 κ1 κ2 κ3 κ4 M_OF : ℝ) : ℝ :=
  (L1 / (κ1 - κ2 * M_OF + L1)) *
    ((κ2 * (κ3 + κ4 * M_OF)) / (κ1 - κ2 * M_OF) - κ4)

/-- Definitional expansion of `eq41LinearizedStationary`. -/
theorem eq41LinearizedStationary_def (L1 κ1 κ2 κ3 κ4 M_OF : ℝ) :
    eq41LinearizedStationary L1 κ1 κ2 κ3 κ4 M_OF =
      (L1 / (κ1 - κ2 * M_OF + L1)) *
        ((κ2 * (κ3 + κ4 * M_OF)) / (κ1 - κ2 * M_OF) - κ4) := by rfl

/-- Expanded two-term representation of `eq41LinearizedStationary`. -/
theorem eq41LinearizedStationary_eq_expanded
    {L1 κ1 κ2 κ3 κ4 M_OF : ℝ} (hden : κ1 - κ2 * M_OF ≠ 0) :
    eq41LinearizedStationary L1 κ1 κ2 κ3 κ4 M_OF =
      (κ3 + κ4 * M_OF) * ((κ2 * L1) / ((κ1 - κ2 * M_OF) * (κ1 - κ2 * M_OF + L1))) -
        κ4 * (L1 / (κ1 - κ2 * M_OF + L1)) := by
  rw [eq41LinearizedStationary_def]; field_simp

/-- The linearized stationary condition `eq41LinearizedStationary = 0` holds if and only if
$M_{\mathrm{OF}} = (\kappa_1 \kappa_4 - \kappa_2 \kappa_3) / (2 \kappa_2 \kappa_4)$. -/
theorem eq41LinearizedStationary_eq_zero_iff
    {L1 κ1 κ2 κ3 κ4 M_OF : ℝ}
    (hL1 : L1 ≠ 0) (hden1 : κ1 - κ2 * M_OF ≠ 0) (hden2 : κ1 - κ2 * M_OF + L1 ≠ 0)
    (hκ2 : κ2 ≠ 0) (hκ4 : κ4 ≠ 0) :
    eq41LinearizedStationary L1 κ1 κ2 κ3 κ4 M_OF = 0 ↔
      M_OF = (κ1 * κ4 - κ2 * κ3) / (2 * κ2 * κ4) := by
  rw [eq41LinearizedStationary_def, mul_eq_zero,
    or_iff_right (div_ne_zero hL1 hden2), sub_eq_zero, div_eq_iff hden1]
  have h2κ : 2 * κ2 * κ4 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hκ2) hκ4
  rw [eq_div_iff h2κ]; constructor <;> intro h <;> linarith

/-- Unconstrained stationary solution
$(\kappa_1 \kappa_4 - \kappa_2 \kappa_3) / (2 \kappa_2 \kappa_4)$ for the number of
optical-fiber access points. -/
noncomputable def prop2UnconstrainedRoot (κ1 κ2 κ3 κ4 : ℝ) : ℝ :=
  (κ1 * κ4 - κ2 * κ3) / (2 * κ2 * κ4)

/-- Definitional expansion of `prop2UnconstrainedRoot`. -/
theorem prop2UnconstrainedRoot_def (κ1 κ2 κ3 κ4 : ℝ) :
    prop2UnconstrainedRoot κ1 κ2 κ3 κ4 = (κ1 * κ4 - κ2 * κ3) / (2 * κ2 * κ4) := by rfl

private theorem eq41LinearizedStationary_eq_mul_sub
    {L1 κ1 κ2 κ3 κ4 M_OF : ℝ} (hκ2 : κ2 ≠ 0) (hκ4 : κ4 ≠ 0) (hden : κ1 - κ2 * M_OF ≠ 0) :
    eq41LinearizedStationary L1 κ1 κ2 κ3 κ4 M_OF =
      (L1 / (κ1 - κ2 * M_OF + L1)) *
        ((2 * κ2 * κ4 * (M_OF - prop2UnconstrainedRoot κ1 κ2 κ3 κ4)) / (κ1 - κ2 * M_OF)) := by
  rw [eq41LinearizedStationary_def, prop2UnconstrainedRoot_def]; field_simp; ring

/-- On the domain $0 < \kappa_1 - \kappa_2 M_{\mathrm{OF}}$ with $L_1, \kappa_2, \kappa_4 > 0$,
`eq41LinearizedStationary` is strictly negative strictly below `prop2UnconstrainedRoot`. -/
theorem eq41LinearizedStationary_neg_of_lt
    {L1 κ1 κ2 κ3 κ4 M_OF : ℝ}
    (hL1 : 0 < L1) (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) (hden : 0 < κ1 - κ2 * M_OF)
    (hlt : M_OF < prop2UnconstrainedRoot κ1 κ2 κ3 κ4) :
    eq41LinearizedStationary L1 κ1 κ2 κ3 κ4 M_OF < 0 := by
  rw [eq41LinearizedStationary_eq_mul_sub hκ2.ne' hκ4.ne' hden.ne']
  have hpref : 0 < L1 / (κ1 - κ2 * M_OF + L1) := div_pos hL1 (by linarith)
  have hnum : 2 * κ2 * κ4 * (M_OF - prop2UnconstrainedRoot κ1 κ2 κ3 κ4) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)
  exact mul_neg_of_pos_of_neg hpref (div_neg_of_neg_of_pos hnum hden)

/-- On the domain $0 < \kappa_1 - \kappa_2 M_{\mathrm{OF}}$ with $L_1, \kappa_2, \kappa_4 > 0$,
`eq41LinearizedStationary` is strictly positive strictly above `prop2UnconstrainedRoot`. -/
theorem eq41LinearizedStationary_pos_of_gt
    {L1 κ1 κ2 κ3 κ4 M_OF : ℝ}
    (hL1 : 0 < L1) (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) (hden : 0 < κ1 - κ2 * M_OF)
    (hgt : prop2UnconstrainedRoot κ1 κ2 κ3 κ4 < M_OF) :
    0 < eq41LinearizedStationary L1 κ1 κ2 κ3 κ4 M_OF := by
  rw [eq41LinearizedStationary_eq_mul_sub hκ2.ne' hκ4.ne' hden.ne']
  have hpref : 0 < L1 / (κ1 - κ2 * M_OF + L1) := div_pos hL1 (by linarith)
  have hnum : 0 < 2 * κ2 * κ4 * (M_OF - prop2UnconstrainedRoot κ1 κ2 κ3 κ4) :=
    mul_pos (by positivity) (sub_pos.mpr hgt)
  exact mul_pos hpref (div_pos hnum hden)

/-- First derivative of `eq41LinearizedStationary` at $r = \mathrm{prop2UnconstrainedRoot}$ when
$L_1, \kappa_2, \kappa_4 > 0$ and $\kappa_1 - \kappa_2 r > 0$, showing strictly positive slope. -/
theorem hasDerivAt_eq41LinearizedStationary_at_root
    {L1 κ1 κ2 κ3 κ4 : ℝ}
    (hL1 : 0 < L1) (hκ2 : 0 < κ2) (hκ4 : 0 < κ4)
    (hden : 0 < κ1 - κ2 * prop2UnconstrainedRoot κ1 κ2 κ3 κ4) :
    let r := prop2UnconstrainedRoot κ1 κ2 κ3 κ4
    HasDerivAt (eq41LinearizedStationary L1 κ1 κ2 κ3 κ4)
      ((L1 / (κ1 - κ2 * r + L1)) * ((2 * κ2 * κ4) / (κ1 - κ2 * r))) r ∧
      0 < (L1 / (κ1 - κ2 * r + L1)) * ((2 * κ2 * κ4) / (κ1 - κ2 * r)) := by
  dsimp only
  set r := prop2UnconstrainedRoot κ1 κ2 κ3 κ4
  have hsub_deriv : HasDerivAt (fun x : ℝ ↦ κ1 - κ2 * x) (-κ2) r := by
    simpa using (hasDerivAt_id r).const_mul κ2 |>.const_sub κ1
  have hpref_deriv := (hasDerivAt_const r L1).div (hsub_deriv.add_const L1) (by linarith)
  have hnum_deriv : HasDerivAt (fun x : ℝ ↦ κ2 * (κ3 + κ4 * x)) (κ2 * κ4) r := by
    simpa using (((hasDerivAt_id r).const_mul κ4).const_add κ3).const_mul κ2
  have hquot_deriv := (hnum_deriv.div hsub_deriv hden.ne').sub_const κ4
  have hfun : eq41LinearizedStationary L1 κ1 κ2 κ3 κ4 =
      (((fun _ : ℝ ↦ L1) / fun x : ℝ ↦ κ1 - κ2 * x + L1) *
        fun x : ℝ ↦ (κ2 * (κ3 + κ4 * x)) / (κ1 - κ2 * x) - κ4) := by
    ext x; rw [eq41LinearizedStationary_def]; rfl
  have hr : 2 * κ2 * κ4 * r = κ1 * κ4 - κ2 * κ3 := by
    dsimp [r]; rw [prop2UnconstrainedRoot_def]; field_simp
  have hval_num : κ2 * (κ3 + κ4 * r) = κ4 * (κ1 - κ2 * r) := by linarith
  have hval0 : (κ2 * (κ3 + κ4 * r)) / (κ1 - κ2 * r) - κ4 = 0 := by
    rw [hval_num, mul_div_cancel_right₀ _ hden.ne', sub_self]
  refine ⟨(hfun ▸ hpref_deriv.mul hquot_deriv).congr_deriv ?_,
    mul_pos (div_pos hL1 (by linarith)) (div_pos (by positivity) hden)⟩
  dsimp only [Pi.div_apply]; rw [hval0, mul_zero, zero_add, hval_num]; field_simp [hden.ne']; ring

/-- Closed-form optimal number of fiber-connected access points
$M_{\mathrm{OF}}^* = \max(0, (\kappa_1 \kappa_4 - \kappa_2 \kappa_3) / (2 \kappa_2 \kappa_4))$
for fixed capacity ratio $N$. -/
noncomputable def prop2OptimalMOF (κ1 κ2 κ3 κ4 : ℝ) : ℝ :=
  max 0 (prop2UnconstrainedRoot κ1 κ2 κ3 κ4)

/-- Definitional expansion of `prop2OptimalMOF`. -/
theorem prop2OptimalMOF_def (κ1 κ2 κ3 κ4 : ℝ) :
    prop2OptimalMOF κ1 κ2 κ3 κ4 = max 0 (prop2UnconstrainedRoot κ1 κ2 κ3 κ4) := by rfl

/-- `prop2OptimalMOF` is always nonnegative. -/
theorem prop2OptimalMOF_nonneg (κ1 κ2 κ3 κ4 : ℝ) : 0 ≤ prop2OptimalMOF κ1 κ2 κ3 κ4 :=
  le_max_left 0 _

/-- When $\kappa_2 > 0$, $\kappa_4 > 0$, and $\kappa_2 \kappa_3 \le \kappa_1 \kappa_4$, the
nonnegativity constraint is inactive and
$M_{\mathrm{OF}}^* = (\kappa_1 \kappa_4 - \kappa_2 \kappa_3) / (2 \kappa_2 \kappa_4)$. -/
theorem prop2OptimalMOF_eq_root_of_le
    {κ1 κ2 κ3 κ4 : ℝ} (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) (hle : κ2 * κ3 ≤ κ1 * κ4) :
    prop2OptimalMOF κ1 κ2 κ3 κ4 = prop2UnconstrainedRoot κ1 κ2 κ3 κ4 := by
  rw [prop2OptimalMOF_def, max_eq_right_iff, prop2UnconstrainedRoot_def]
  exact div_nonneg (sub_nonneg.mpr hle) (by positivity)

/-- When $\kappa_2 > 0$, $\kappa_4 > 0$, and $\kappa_1 \kappa_4 \le \kappa_2 \kappa_3$, the
nonnegativity constraint is active and $M_{\mathrm{OF}}^* = 0$ (all access points use FSO). -/
theorem prop2OptimalMOF_eq_zero_of_le
    {κ1 κ2 κ3 κ4 : ℝ} (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) (hle : κ1 * κ4 ≤ κ2 * κ3) :
    prop2OptimalMOF κ1 κ2 κ3 κ4 = 0 := by
  rw [prop2OptimalMOF_def, max_eq_left_iff, prop2UnconstrainedRoot_def]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by positivity)

/-- For $\kappa_2 > 0$ and $\kappa_4 > 0$, $M_{\mathrm{OF}}^* > 0$ if and only if
$\kappa_2 \kappa_3 < \kappa_1 \kappa_4$. -/
theorem prop2OptimalMOF_pos_iff
    {κ1 κ2 κ3 κ4 : ℝ} (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) :
    0 < prop2OptimalMOF κ1 κ2 κ3 κ4 ↔ κ2 * κ3 < κ1 * κ4 := by
  rw [prop2OptimalMOF_def, lt_max_iff, lt_self_iff_false, false_or, prop2UnconstrainedRoot_def,
    div_pos_iff_of_pos_right (by positivity : 0 < 2 * κ2 * κ4), sub_pos]

/-- Partial-fraction decomposition
$\frac{\kappa_1 \kappa_4 - \kappa_2 \kappa_3}{2 \kappa_2 \kappa_4} =
\frac{\kappa_1}{2 \kappa_2} - \frac{\kappa_3}{2 \kappa_4}$ for $\kappa_2, \kappa_4 \ne 0$. -/
theorem prop2UnconstrainedRoot_eq_sub
    {κ1 κ2 κ3 κ4 : ℝ} (hκ2 : κ2 ≠ 0) (hκ4 : κ4 ≠ 0) :
    prop2UnconstrainedRoot κ1 κ2 κ3 κ4 = κ1 / (2 * κ2) - κ3 / (2 * κ4) := by
  rw [prop2UnconstrainedRoot_def]; field_simp

/-- Comparative statics in $\kappa_3$: for $\kappa_2 > 0$ and $\kappa_4 > 0$,
`prop2UnconstrainedRoot` is strictly decreasing in
$\kappa_3 = \Gamma_{ep} + M \Gamma_{\mathrm{FSO}}$. -/
theorem prop2UnconstrainedRoot_strictAnti_kappa3
    (κ1 : ℝ) {κ2 κ4 : ℝ} (hκ2 : 0 < κ2) (hκ4 : 0 < κ4) :
    StrictAnti (fun κ3 : ℝ ↦ prop2UnconstrainedRoot κ1 κ2 κ3 κ4) := by
  intro a b hab; dsimp only
  rw [prop2UnconstrainedRoot_eq_sub hκ2.ne' hκ4.ne',
    prop2UnconstrainedRoot_eq_sub hκ2.ne' hκ4.ne']
  linarith [div_lt_div_of_pos_right hab (by positivity : 0 < 2 * κ4)]

/-- Comparative statics in $\kappa_4$: for $\kappa_2 > 0$ and $\kappa_3 > 0$,
`prop2UnconstrainedRoot` is strictly increasing in $\kappa_4 > 0$. -/
theorem prop2UnconstrainedRoot_strictMono_kappa4
    (κ1 : ℝ) {κ2 κ3 : ℝ} (hκ2 : 0 < κ2) (hκ3 : 0 < κ3) :
    StrictMonoOn (fun κ4 : ℝ ↦ prop2UnconstrainedRoot κ1 κ2 κ3 κ4) (Set.Ioi 0) := by
  intro a ha b hb hab; dsimp only; rw [Set.mem_Ioi] at ha hb
  rw [prop2UnconstrainedRoot_eq_sub hκ2.ne' ha.ne',
    prop2UnconstrainedRoot_eq_sub hκ2.ne' hb.ne']
  linarith [div_lt_div_of_pos_left hκ3 (by positivity : 0 < 2 * a) (by linarith : 2 * a < 2 * b)]

/-- Clamped optimal number of fiber-connected access points
$\min(M, \max(0, (\kappa_1 \kappa_4 - \kappa_2 \kappa_3) / (2 \kappa_2 \kappa_4)))$
enforcing $0 \le M_{\mathrm{OF}}^* \le M$ for fixed capacity ratio $N$. -/
noncomputable def prop2OptimalMOFClamped (M κ1 κ2 κ3 κ4 : ℝ) : ℝ :=
  min M (max 0 (prop2UnconstrainedRoot κ1 κ2 κ3 κ4))

/-- Definitional expansion of `prop2OptimalMOFClamped`. -/
theorem prop2OptimalMOFClamped_def (M κ1 κ2 κ3 κ4 : ℝ) :
    prop2OptimalMOFClamped M κ1 κ2 κ3 κ4 =
      min M (max 0 (prop2UnconstrainedRoot κ1 κ2 κ3 κ4)) := by rfl

/-- Expression of `prop2OptimalMOFClamped` as $\min(M, \mathrm{prop2OptimalMOF})$. -/
theorem prop2OptimalMOFClamped_eq_min (M κ1 κ2 κ3 κ4 : ℝ) :
    prop2OptimalMOFClamped M κ1 κ2 κ3 κ4 = min M (prop2OptimalMOF κ1 κ2 κ3 κ4) := by
  rw [prop2OptimalMOFClamped_def, prop2OptimalMOF_def]

/-- `prop2OptimalMOFClamped` is nonnegative whenever $0 \le M$. -/
theorem prop2OptimalMOFClamped_nonneg {M κ1 κ2 κ3 κ4 : ℝ} (hM : 0 ≤ M) :
    0 ≤ prop2OptimalMOFClamped M κ1 κ2 κ3 κ4 := by
  rw [prop2OptimalMOFClamped_def]; exact le_min hM (le_max_left 0 _)

/-- `prop2OptimalMOFClamped` never exceeds the total access-point count $M$. -/
theorem prop2OptimalMOFClamped_le (M κ1 κ2 κ3 κ4 : ℝ) :
    prop2OptimalMOFClamped M κ1 κ2 κ3 κ4 ≤ M := by
  rw [prop2OptimalMOFClamped_def]; exact min_le_left M _

/-- On the Table II benchmark configuration at $N = 8$ for any $\beta > 0$
($\delta^2 = \mathrm{table2NoisePower}$), both `prop2UnconstrainedRoot` and `prop2OptimalMOF`
strictly exceed $M = 100$, whereas `prop2OptimalMOFClamped` saturates at $M = 100$. -/
theorem prop2UnconstrainedRoot_gt_M_example {β : ℝ} (hβ : 0 < β) :
    let M : ℕ := 100; let K : ℕ := 10; let C_FSO : ℝ := 2; let N : ℝ := 8
    let B_s : ℝ := 20e6; let ρ_u : ℝ := 0.1; let η : ℝ := 0.5; let δSq : ℝ := table2NoisePower
    let P_m : ℝ := 0.2; let P_0m : ℝ := 0.825; let P_fh_FSO : ℝ := 0.3e-9
    let P_fh_OF : ℝ := 0.25e-9; let μ_FSO : ℝ := 0.003; let μ_OF : ℝ := 0.03
    let L2 := paramL2 (M : ℝ) (K : ℝ) ρ_u η β δSq
    let α_FSO := alphaFSO (K : ℝ) ρ_u η β δSq C_FSO; let α_OF := alphaOF (K : ℝ) ρ_u η β δSq
    let Γ_ep := gammaEp (K : ℝ) ρ_u η (fun _ : Fin M ↦ P_m) (fun _ : Fin M ↦ P_0m)
    let Γ_FSO := gammaFSO B_s C_FSO P_fh_FSO μ_FSO; let Γ_OF := gammaOF B_s C_FSO P_fh_OF μ_OF
    let κ1 := kappa1Repaired (M : ℝ) L2 α_FSO; let κ2 := kappa2 N C_FSO α_FSO α_OF
    let κ3 := kappa3 (M : ℝ) Γ_ep Γ_FSO; let κ4 := kappa4 N Γ_FSO Γ_OF
    (M : ℝ) < prop2UnconstrainedRoot κ1 κ2 κ3 κ4 ∧
      (M : ℝ) < prop2OptimalMOF κ1 κ2 κ3 κ4 ∧
      prop2OptimalMOFClamped (M : ℝ) κ1 κ2 κ3 κ4 = (M : ℝ) := by
  dsimp only
  set α := alphaOF 10 0.1 0.5 β table2NoisePower
  have hα_eq : alphaOF 10 0.1 0.5 β table2NoisePower = α := rfl
  have hαOF_pos : 0 < α :=
    alphaOF_pos (by norm_num) (by norm_num) (by norm_num) hβ table2NoisePower_pos
  have hαFSO_eq : alphaFSO 10 0.1 0.5 β table2NoisePower 2 = α / 3 := by
    rw [alphaFSO_eq_alphaOF_div, show (2 : ℝ) ^ (2 : ℝ) - 1 = 3 by norm_num]
  have hL2_eq : paramL2 100 10 0.1 0.5 β table2NoisePower = 100 * α :=
    paramL2_eq_mul_alphaOF 100 10 0.1 0.5 β table2NoisePower
  have hκ1_eq : kappa1Repaired 100 (paramL2 100 10 0.1 0.5 β table2NoisePower)
      (alphaFSO 10 0.1 0.5 β table2NoisePower 2) = (400 / 3) * α := by
    rw [kappa1Repaired_def, hL2_eq, hαFSO_eq]; ring
  have hκ2_eq :
      kappa2 8 2 (alphaFSO 10 0.1 0.5 β table2NoisePower 2) α = (21844 / 65535) * α := by
    rw [kappa2_def, hαFSO_eq, show (2 : ℝ) ^ ((8 : ℝ) * 2) - 1 = 65535 by norm_num]; ring
  have hκ2_pos : 0 < (21844 / 65535) * α := by positivity
  have hκ3_eq : kappa3 100
      (gammaEp 10 0.1 0.5 (fun _ : Fin 100 ↦ (0.2 : ℝ)) (fun _ : Fin 100 ↦ (0.825 : ℝ)))
      (gammaFSO 20e6 2 0.3e-9 0.003) = 524 / 5 := by
    norm_num [kappa3_def, gammaEp_def, gammaFSO_def]
  have hκ4_eq : kappa4 8 (gammaFSO 20e6 2 0.3e-9 0.003)
      (gammaOF 20e6 2 0.25e-9 0.03) = 271 / 500 := by
    norm_num [kappa4_def, gammaFSO_def, gammaOF_def]
  simp only [Nat.cast_ofNat]
  rw [hα_eq, hκ1_eq, hκ2_eq, hκ3_eq, hκ4_eq]
  have hroot_val : prop2UnconstrainedRoot ((400 / 3) * α) ((21844 / 65535) * α)
      (524 / 5) (271 / 500) = 1092250 / 5461 - 26200 / 271 := by
    rw [prop2UnconstrainedRoot_eq_sub hκ2_pos.ne' (by norm_num)]
    field_simp [hαOF_pos.ne']; norm_num
  have hroot_gt : (100 : ℝ) < prop2UnconstrainedRoot ((400 / 3) * α)
      ((21844 / 65535) * α) (524 / 5) (271 / 500) := by rw [hroot_val]; norm_num
  have hopt_gt : (100 : ℝ) < prop2OptimalMOF ((400 / 3) * α)
      ((21844 / 65535) * α) (524 / 5) (271 / 500) := by
    rw [prop2OptimalMOF_def]; exact lt_max_of_lt_right hroot_gt
  exact ⟨hroot_gt, hopt_gt, by rw [prop2OptimalMOFClamped_eq_min, min_eq_left hopt_gt.le]⟩

/-- At the boundary capacity ratio $N = 1$, where optical-fiber and FSO fronthaul links share the
same capacity, the differential quantization parameter `kappa2` vanishes identically. -/
theorem kappa2_one_eq_zero (K ρ_u η β δSq C_FSO : ℝ) :
    kappa2 1 C_FSO (alphaFSO K ρ_u η β δSq C_FSO) (alphaOF K ρ_u η β δSq) = 0 := by
  rw [kappa2_def, alphaFSO_eq_alphaOF_div, one_mul, sub_self]

/-- When $\kappa_2 = 0$ (as occurs at $N = 1$) and $L_1, \kappa_1, \kappa_3, \kappa_4 > 0$,
`eq40Objective` is strictly smaller at every $M_{\mathrm{OF}} > 0$ than at $M_{\mathrm{OF}} = 0$,
so all-FSO deployment ($M_{\mathrm{OF}} = 0$) is the unique global maximizer. -/
theorem eq40Objective_lt_at_zero_of_kappa2_eq_zero
    {L1 κ1 κ3 κ4 M_OF : ℝ}
    (hL1 : 0 < L1) (hκ1 : 0 < κ1) (hκ3 : 0 < κ3) (hκ4 : 0 < κ4) (hM : 0 < M_OF) :
    eq40Objective L1 κ1 0 κ3 κ4 M_OF < eq40Objective L1 κ1 0 κ3 κ4 0 := by
  simp only [eq40Objective_def, zero_mul, sub_zero, mul_zero, add_zero]
  have hnum_pos : 0 < Real.logb 2 (1 + L1 / κ1) :=
    Real.logb_pos (by norm_num) (by linarith [div_pos hL1 hκ1])
  have hden_lt : κ3 < κ3 + κ4 * M_OF := by linarith [mul_pos hκ4 hM]
  exact div_lt_div_of_pos_left hnum_pos hκ3 hden_lt

/-- When $\kappa_2 = 0$ (as occurs at $N = 1$) and $L_1, \kappa_1, \kappa_3, \kappa_4 > 0$,
`eq40Objective` reaches its global maximum on $M_{\mathrm{OF}} \ge 0$ at $M_{\mathrm{OF}} = 0$. -/
theorem eq40Objective_le_at_zero_of_kappa2_eq_zero
    {L1 κ1 κ3 κ4 M_OF : ℝ}
    (hL1 : 0 < L1) (hκ1 : 0 < κ1) (hκ3 : 0 < κ3) (hκ4 : 0 < κ4) (hM : 0 ≤ M_OF) :
    eq40Objective L1 κ1 0 κ3 κ4 M_OF ≤ eq40Objective L1 κ1 0 κ3 κ4 0 := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · exact le_rfl
  · exact (eq40Objective_lt_at_zero_of_kappa2_eq_zero hL1 hκ1 hκ3 hκ4 hM_pos).le

end Papers.arxiv_2011_08511
