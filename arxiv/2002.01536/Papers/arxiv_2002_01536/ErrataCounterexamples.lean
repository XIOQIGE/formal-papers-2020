module

public import Papers.arxiv_2002_01536.Defs
public import Papers.arxiv_2002_01536.HigherOrderApprox

/-!
# Counterexamples and Repairs for Source Discrepancies (`arXiv:2002.01536`)

Formalizes concrete, non-vacuous counterexamples under all standing assumptions of
Mohamed Salman, *"The utilization of total mass to determine the switching points in the
symmetric boundary control of a diffusion problem"*, `arXiv:2002.01536v1`, demonstrating
typographical omissions in the source manuscript (documented in `README.md`,
`## Formalization Notes`) together with their exact repairs:

1. **Missing boundary-kernel factor $2$ in `eq:2.2`**: for the switching control
   $\phi(\tau) = \mathbf{1}_{[0, 1/2)}(\tau)$ on $[0, 1)$ (`eq:1.2` with $u_0 = 1$,
   $t_n = n / 2$) at $t = 1$, the uncorrected integral `rawEq22Solution` satisfies
   $\int_0^1 u_{\mathrm{raw}}(x, 1)\,dx = \frac{1}{2}\mu(1) \ne \mu(1)$, contradicting `eq:2.4`
   and `eq:2.5`. Multiplying by $2$ (`heatSolution`) restores $\int_0^1 u(x, 1)\,dx = \mu(1)$.
2. **Missing time-scaling factor $1/\pi^2$ in `eq:4.8`–`eq:4.9`**: for the admissible parameters
   $\alpha = \beta = 1/4$ ($\alpha > 0$, $\beta > 0$, $\alpha + \beta = 1/2 < 1$) and $n = 1$,
   $t_2 - t_1 = \frac{1}{\pi^2}\ln 3 \ne \ln 3$ and $t_3 - t_2 = \frac{1}{\pi^2}\ln 3 \ne \ln 3$,
   confirming the factor $1/\pi^2 = 1/\lambda_1^2$ established in
   `higherOrderSwitchTime_even_sub_odd` and `higherOrderSwitchTime_odd_sub_even`.
-/

public section

namespace Papers.arxiv_2002_01536

open MeasureTheory Set

/-! ### Erratum 1: Missing Factor $2$ in `eq:2.2` -/

/-- Uniform switching schedule $t_n = n / 2$ for the `eq:2.2` counterexample. -/
noncomputable def erratumSwitchSchedule (n : ℕ) : ℝ :=
  (n : ℝ) * (1 / 2 : ℝ)

private lemma erratumSwitchSchedule_strictMono : StrictMono erratumSwitchSchedule := by
  intro a b hab
  unfold erratumSwitchSchedule
  have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  linarith

/-- Single-pulse switching boundary control (`eq:1.2`) with $u_0 = 1$ and $t_n = n / 2$, which
equals $1$ on $[0, 1/2)$ and $0$ on $[1/2, 1)$. -/
noncomputable def erratumTestControl : ℝ → ℝ :=
  switchingControl 1 erratumSwitchSchedule

private lemma erratumTestControl_of_lt_half {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ < 1 / 2) :
    erratumTestControl τ = 1 := by
  refine switchingControl_of_even_stage (n := 0) ?_ ?_
  · simpa [erratumSwitchSchedule] using h0
  · simpa [erratumSwitchSchedule] using h1

private lemma erratumTestControl_of_ge_half_lt_one {τ : ℝ} (h1 : 1 / 2 ≤ τ) (h2 : τ < 1) :
    erratumTestControl τ = 0 := by
  refine switchingControl_of_odd_stage erratumSwitchSchedule_strictMono (n := 0) ?_ ?_
  · simpa [erratumSwitchSchedule] using h1
  · have ht2 : erratumSwitchSchedule 2 = 1 := by
      unfold erratumSwitchSchedule
      norm_num
    simpa [ht2] using h2

private lemma continuousOn_thetaDerivKernel_sub :
    ContinuousOn (fun p : ℝ × ℝ => thetaDerivKernel p.1 (1 - p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)) := by
  simp_rw [thetaDerivKernel_def]
  refine continuousOn_const.mul ?_
  refine continuousOn_tsum (fun k => by fun_prop)
    (summable_oddEigenval_mul_oddExp (by norm_num : (0 : ℝ) < 1 / 2)) (fun k p hp => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (oddEigenval_pos k),
    abs_of_pos (Real.exp_pos _)]
  have hp2 : p.2 ≤ 1 / 2 := hp.2.2
  calc
    oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * (1 - p.2)) * |Real.sin (oddEigenval k * p.1)|
      ≤ oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * (1 - p.2)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
          (mul_nonneg (oddEigenval_pos k).le (Real.exp_nonneg _))
    _ = oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * (1 - p.2)) := mul_one _
    _ ≤ oddEigenval k * Real.exp (-(oddEigenval k) ^ 2 * (1 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (sq_nonneg _))))
          (oddEigenval_pos k).le

private lemma rawEq22Solution_erratumTestControl_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    rawEq22Solution erratumTestControl x 1 =
      ∫ τ in (0 : ℝ)..(1 / 2), thetaDerivKernel x (1 - τ) := by
  rw [rawEq22Solution_def]
  have hcont : ContinuousOn (fun τ : ℝ => thetaDerivKernel x (1 - τ)) (Icc (0 : ℝ) (1 / 2)) :=
    continuousOn_thetaDerivKernel_sub.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun τ hτ => ⟨hx, hτ⟩)
  have hae1 : (fun τ => thetaDerivKernel x (1 - τ) * erratumTestControl τ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) (1 / 2))] fun τ => thetaDerivKernel x (1 - τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [erratumTestControl_of_lt_half hτ.1.le hτ.2, mul_one]
  have hae2 : (fun τ => thetaDerivKernel x (1 - τ) * erratumTestControl τ) =ᵐ[
      volume.restrict (Ioo (1 / 2 : ℝ) 1)] fun _ => (0 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [erratumTestControl_of_ge_half_lt_one hτ.1.le hτ.2, mul_zero]
  have hint1 : IntervalIntegrable
      (fun τ => thetaDerivKernel x (1 - τ) * erratumTestControl τ) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun_ae hae1.symm
  have hint2 : IntervalIntegrable
      (fun τ => thetaDerivKernel x (1 - τ) * erratumTestControl τ) volume (1 / 2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact (integrableOn_const (by simp)).congr_fun_ae hae2.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : ∫ τ in (0 : ℝ)..(1 / 2), thetaDerivKernel x (1 - τ) * erratumTestControl τ =
      ∫ τ in (0 : ℝ)..(1 / 2), thetaDerivKernel x (1 - τ) := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    exact integral_congr_ae hae1
  have h2 : ∫ τ in (1 / 2 : ℝ)..1, thetaDerivKernel x (1 - τ) * erratumTestControl τ = 0 := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    rw [integral_congr_ae hae2]
    simp
  rw [h1, h2, add_zero]

private lemma continuousOn_massKernel_sub :
    ContinuousOn (fun τ : ℝ => massKernel (1 - τ)) (Icc (0 : ℝ) (1 / 2)) := by
  simp_rw [massKernel_def]
  refine continuousOn_const.mul ?_
  refine continuousOn_tsum (fun k => by fun_prop)
    (summable_oddExp (by norm_num : (0 : ℝ) < 1 / 2)) (fun k τ hτ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hτ2 : τ ≤ 1 / 2 := hτ.2
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (sq_nonneg _)))

private lemma totalMass_erratumTestControl_eq :
    totalMass erratumTestControl 1 = ∫ τ in (0 : ℝ)..(1 / 2), massKernel (1 - τ) := by
  rw [totalMass_def]
  have hae1 : (fun τ => massKernel (1 - τ) * erratumTestControl τ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) (1 / 2))] fun τ => massKernel (1 - τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [erratumTestControl_of_lt_half hτ.1.le hτ.2, mul_one]
  have hae2 : (fun τ => massKernel (1 - τ) * erratumTestControl τ) =ᵐ[
      volume.restrict (Ioo (1 / 2 : ℝ) 1)] fun _ => (0 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [erratumTestControl_of_ge_half_lt_one hτ.1.le hτ.2, mul_zero]
  have hint1 : IntervalIntegrable
      (fun τ => massKernel (1 - τ) * erratumTestControl τ) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (continuousOn_massKernel_sub.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun_ae
      hae1.symm
  have hint2 : IntervalIntegrable
      (fun τ => massKernel (1 - τ) * erratumTestControl τ) volume (1 / 2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact (integrableOn_const (by simp)).congr_fun_ae hae2.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : ∫ τ in (0 : ℝ)..(1 / 2), massKernel (1 - τ) * erratumTestControl τ =
      ∫ τ in (0 : ℝ)..(1 / 2), massKernel (1 - τ) := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    exact integral_congr_ae hae1
  have h2 : ∫ τ in (1 / 2 : ℝ)..1, massKernel (1 - τ) * erratumTestControl τ = 0 := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    rw [integral_congr_ae hae2]
    simp
  rw [h1, h2, add_zero]

/-- Positivity of the total mass for `erratumTestControl` at $t = 1$. -/
theorem totalMass_erratumTestControl_pos : 0 < totalMass erratumTestControl 1 := by
  rw [totalMass_erratumTestControl_eq,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hpos : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), 0 < massKernel (1 - τ) := by
    intro τ hτ
    rw [massKernel_def]
    have hs : 0 < 1 - τ := by linarith [hτ.2]
    have hsum : 0 < ∑' k : ℕ, Real.exp (-(oddEigenval k) ^ 2 * (1 - τ)) :=
      (summable_oddExp hs).tsum_pos (fun k => Real.exp_nonneg _) 0 (Real.exp_pos _)
    linarith
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun τ => by
      rw [massKernel_def]
      exact mul_nonneg (by norm_num) (tsum_nonneg fun k => Real.exp_nonneg _))
    (continuousOn_massKernel_sub.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mpr (by
      have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Function.support (fun τ => massKernel (1 - τ)) ∩
          Ioo (0 : ℝ) (1 / 2) := fun τ hτ => ⟨(hpos τ hτ).ne', hτ⟩
      exact lt_of_lt_of_le (by simp) (measure_mono hsub))

/-- Counterexample to the uncorrected `eq:2.2` in `arXiv:2002.01536`: for the switching control
`erratumTestControl` at $t = 1$, the spatial integral of the uncorrected `rawEq22Solution` equals
half the total mass and therefore differs strictly from `totalMass erratumTestControl 1`. -/
theorem rawEq22Solution_erratum_counterexample :
    ∫ x in (0 : ℝ)..1, rawEq22Solution erratumTestControl x 1 =
      (1 / 2) * totalMass erratumTestControl 1 ∧
    ∫ x in (0 : ℝ)..1, rawEq22Solution erratumTestControl x 1 ≠
      totalMass erratumTestControl 1 := by
  have heq : ∫ x in (0 : ℝ)..1, rawEq22Solution erratumTestControl x 1 =
      (1 / 2) * totalMass erratumTestControl 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ x in Ioc (0 : ℝ) 1, rawEq22Solution erratumTestControl x 1 =
        ∫ x in Ioc (0 : ℝ) 1, ∫ τ in Ioc (0 : ℝ) (1 / 2), thetaDerivKernel x (1 - τ) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [rawEq22Solution_erratumTestControl_eq x (Ioc_subset_Icc_self hx),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [hcongr]
    have hint_prod : Integrable (fun p : ℝ × ℝ => thetaDerivKernel p.1 (1 - p.2))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) (1 / 2)))) := by
      have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)) :=
        isCompact_Icc.prod isCompact_Icc
      have hint_icc : IntegrableOn (fun p : ℝ × ℝ => thetaDerivKernel p.1 (1 - p.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)) volume :=
        continuousOn_thetaDerivKernel_sub.integrableOn_compact hcompact
      have hsub := hint_icc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      dsimp only [IntegrableOn] at hsub
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hsub
      exact hsub
    rw [integral_integral_swap hint_prod]
    rw [totalMass_erratumTestControl_eq,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_thetaDerivKernel (by linarith [hτ.2] : 0 < 1 - τ), massKernel_def]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos := totalMass_erratumTestControl_pos
  linarith

/-- Repair for `eq:2.2`: including the missing boundary-kernel factor $2$ (`heatSolution`) yields
$\int_0^1 u(x, 1)\,dx = \mu(1)$ identically. -/
theorem heatSolution_erratum_repair :
    ∫ x in (0 : ℝ)..1, heatSolution erratumTestControl x 1 =
      totalMass erratumTestControl 1 := by
  have h1 : ∀ x : ℝ, heatSolution erratumTestControl x 1 =
      2 * rawEq22Solution erratumTestControl x 1 := fun x =>
    heatSolution_eq_two_mul_rawEq22Solution erratumTestControl x 1
  simp_rw [h1, intervalIntegral.integral_const_mul]
  rw [rawEq22Solution_erratum_counterexample.1]
  ring

/-! ### Erratum 2: Missing $1/\pi^2$ Factor in `eq:4.8`–`eq:4.9` -/

/-- Counterexample to the unscaled `eq:4.8`–`eq:4.9` in `arXiv:2002.01536`: for the admissible
parameters $\alpha = \beta = 1/4$ ($\alpha > 0$, $\beta > 0$, $\alpha + \beta = 1/2 < 1$) and
$n = 1$, both switching intervals equal $\frac{1}{\pi^2}\ln 3$ rather than $\ln 3$. -/
theorem higherOrderSwitchTime_erratum_counterexample :
    higherOrderSwitchTime (1 / 4) (1 / 4) 2 - higherOrderSwitchTime (1 / 4) (1 / 4) 1 =
      (1 / Real.pi ^ 2) * Real.log 3 ∧
    higherOrderSwitchTime (1 / 4) (1 / 4) 2 - higherOrderSwitchTime (1 / 4) (1 / 4) 1 ≠
      Real.log 3 ∧
    higherOrderSwitchTime (1 / 4) (1 / 4) 3 - higherOrderSwitchTime (1 / 4) (1 / 4) 2 =
      (1 / Real.pi ^ 2) * Real.log 3 ∧
    higherOrderSwitchTime (1 / 4) (1 / 4) 3 - higherOrderSwitchTime (1 / 4) (1 / 4) 2 ≠
      Real.log 3 := by
  have hα0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hα1 : (1 / 4 : ℝ) < 1 := by norm_num
  have heven := higherOrderSwitchTime_even_sub_odd hα0 hα1 hα0 hα1 (n := 1) le_rfl
  have hodd := higherOrderSwitchTime_odd_sub_even hα0 hα1 hα0 hα1 (n := 1) le_rfl
  have hratio : ((1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) = 3 := by norm_num
  rw [hratio] at heven hodd
  have hlog_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hne : (1 / Real.pi ^ 2) * Real.log 3 ≠ Real.log 3 := by
    intro h
    have hmul : Real.log 3 = Real.pi ^ 2 * Real.log 3 := by
      calc
        Real.log 3 = Real.pi ^ 2 * ((1 / Real.pi ^ 2) * Real.log 3) := by
          field_simp
        _ = Real.pi ^ 2 * Real.log 3 := by rw [h]
    nlinarith
  refine ⟨heven, ?_, hodd, ?_⟩
  · rw [heven]; exact hne
  · rw [hodd]; exact hne

end Papers.arxiv_2002_01536
