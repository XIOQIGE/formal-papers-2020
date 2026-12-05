module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "Large Parts of Random
   Plane Partitions: a Poisson Limit Theorem", arXiv:2003.11577,
   https://arxiv.org/abs/2003.11577. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanePartition.MacMahonSaddle
public import Papers.arxiv_2003_11577.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2003_11577.Combinatorics

/-!
# Mutafchiev's Saddle-Point Transfer Lemma (Proposition 1) for `arxiv-2003.11577`

Formalizes and proves **Proposition 1** (`main.tex:474-505`, Mutafchiev 2018) on the asymptotic
behavior of the Taylor coefficients $[x^n] Q(x) F(x)$ where $Q(x)$ is MacMahon's plane-partition
generating function and $F(x)$ is analytic on the open unit disc satisfying Conditions (A) and (B),
together with the arc-width expansion `(\ref{delta})` and a non-degenerate witness.

All results are proved under standard Lean axioms only.
-/

namespace Papers.arxiv_2003_11577

public section

open Asymptotics Filter MeasureTheory
open scoped Topology

/-! ### Core definitions and Cauchy polar integral formula -/

/-- The `n`-th Taylor coefficient of a complex function `g : ℂ → ℂ` at `0`:
`iteratedDeriv n g 0 / (n ! : ℂ)`. -/
noncomputable def taylorCoeff (n : ℕ) (g : ℂ → ℂ) : ℂ :=
  iteratedDeriv n g 0 / (n.factorial : ℂ)

/-- Definitional expansion of `taylorCoeff`. -/
theorem taylorCoeff_def (n : ℕ) (g : ℂ → ℂ) :
    taylorCoeff n g = iteratedDeriv n g 0 / (n.factorial : ℂ) := by
  rfl

/-- Arc-width function $\delta_n = d_n^{5/3} / \log n$ from `(\ref{delta})`
(`main.tex:487-490`). -/
noncomputable def proposition1Delta (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  (d n) ^ (5 / 3 : ℝ) / Real.log (n : ℝ)

/-- Definitional expansion of `proposition1Delta`. -/
theorem proposition1Delta_def (d : ℕ → ℝ) (n : ℕ) :
    proposition1Delta d n = (d n) ^ (5 / 3 : ℝ) / Real.log (n : ℝ) := by
  rfl

/-- Cauchy polar integral formula on the circle `|z| = r` (`0 < r < 1`) for any function `g`
analytic on `Metric.ball 0 1`. -/
theorem taylorCoeff_eq_polar_integral {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (n : ℕ) :
    taylorCoeff n g = ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi,
        g ((r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * n * θ) := by
  have hc := (hg.differentiableOn.mono (Metric.closedBall_subset_ball hr1)
    ).circleIntegral_one_div_sub_center_pow_smul hr0 n
  rw [circleIntegral] at hc
  let h : ℝ → ℂ := fun θ ↦
    g ((r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * n * θ)
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 r) θ • ((1 / (circleMap 0 r θ - 0) ^ (n + 1)) • g (circleMap 0 r θ))) =
      Complex.I * ((r : ℂ) ^ n)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_circleMap, sub_zero]; simp only [circleMap, zero_add, smul_eq_mul, h]
    have hpow : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1) =
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) := by
      rw [pow_succ', mul_pow, ← Complex.exp_nat_mul]; congr 2; congr 1; ring
    have hinv : (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))⁻¹ =
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by rw [← Complex.exp_neg]; congr 1; ring
    rw [one_div, hpow, mul_comm Complex.I (θ : ℂ)]; simp only [mul_inv, hinv]
    field_simp [Complex.ofReal_ne_zero.mpr hr0.ne', Complex.exp_ne_zero ((θ : ℂ) * Complex.I)]
  have hper : Function.Periodic h (2 * Real.pi) := fun θ ↦ by
    simp only [h, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [show Complex.I * ((θ : ℂ) + 2 * Real.pi) =
          Complex.I * θ + (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
        show -Complex.I * n * ((θ : ℂ) + 2 * Real.pi) =
          -Complex.I * n * θ + (((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
          push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hint_per : ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ = ∫ θ in (-Real.pi)..Real.pi, h θ := by
    simpa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
  rw [hint_eq, hint_per, smul_eq_mul] at hc; rw [taylorCoeff_def]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc iteratedDeriv n g 0 / (n.factorial : ℂ)
      = (2 * Real.pi * Complex.I)⁻¹ *
          ((2 * Real.pi * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n g 0) := by
        field_simp [h2piI, hfac]
    _ = ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, h θ := by
        rw [← hc]; field_simp [Complex.I_ne_zero, Real.pi_ne_zero]

/-- MacMahon's generating function `(PowerSeries.macMahonSeries ℝ).evalAt` is complex analytic on
the open unit disc `Metric.ball 0 1`. -/
theorem analyticOnNhd_evalAt_macMahonSeries :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (PowerSeries.macMahonSeries ℝ).evalAt z)
      (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
  refine ((PlanePartition.analyticOnNhd_macMahonLog z hz).cexp).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  exact (PlanePartition.evalAt_macMahonSeries_eq_exp hw).symm

/-- The `n`-th Taylor coefficient of `(PowerSeries.macMahonSeries ℝ).evalAt` equals
`planePartitionCount n`. -/
theorem taylorCoeff_macMahonSeries (n : ℕ) :
    taylorCoeff n (fun z : ℂ ↦ (PowerSeries.macMahonSeries ℝ).evalAt z) =
      (planePartitionCount n : ℂ) := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h1 := taylorCoeff_eq_polar_integral analyticOnNhd_evalAt_macMahonSeries hr0 hr1 n
  have h2 : ((PowerSeries.coeff n (PowerSeries.macMahonSeries ℝ) : ℝ) : ℂ) =
      (((1 / 2 : ℝ) : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
        ∫ θ in (-Real.pi)..Real.pi,
          (PowerSeries.macMahonSeries ℝ).evalAt (((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) *
            Complex.exp (-Complex.I * n * θ) := by
    simpa only [show ∀ θ : ℝ, -(n : ℂ) * Complex.I * (θ : ℂ) = -Complex.I * (n : ℂ) * (θ : ℂ) by
      intro θ; ring] using
      PlanePartition.coeff_macMahonSeries_eq_polar_integral hr0 hr1 n
  rw [h1, ← h2, ← PlanePartition.generatingSeries_eq_macMahonSeries ℝ,
    PlanePartition.coeff_generatingSeries ℝ n, planePartitionCount_def]; norm_cast

/-! ### Elementary utilities and asymptotics of `d`, `proposition1Delta` -/

private noncomputable abbrev macM : PowerSeries ℝ := PowerSeries.macMahonSeries ℝ

private lemma macMahon_evalAt_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < macM.evalAt r :=
  PlanePartition.evalAt_macMahonSeries_pos hr0.le hr1

private lemma macMahon_tiltedVar_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < PlanePartition.macMahonVar r :=
  PlanePartition.macMahonVar_pos hr0 hr1

private lemma tendsto_nat_rpow_neg {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

private lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have h2 : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp [(by linarith : 0 < 1 + x).ne']; ring
  linarith

private lemma intervalIntegral_split_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Continuous g) (a b c d : ℝ) :
    ∫ θ in a..d, g θ = (∫ θ in a..b, g θ) + (∫ θ in b..c, g θ) + ∫ θ in c..d, g θ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable a c) (hg.intervalIntegrable c d),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable a b) (hg.intervalIntegrable b c)]

private lemma re_riemannZeta_three_pos : 0 < (riemannZeta 3).re := by
  have hs : Summable fun m : ℕ ↦ (((m + 1 : ℝ) ^ 3)⁻¹ : ℝ) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective
      Nat.succ_injective).congr fun m ↦ by simp [one_div]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : (1 : ℝ) < (3 : ℂ).re)]
  simp_rw [show ∀ m : ℕ, 1 / ((m : ℂ) + 1) ^ (3 : ℂ) = ((((m + 1 : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) from
    fun m ↦ by rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, one_div]
               push_cast; rfl]
  rw [Complex.re_tsum (Complex.summable_ofReal.mpr hs)]; simp only [Complex.ofReal_re]
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < (((0 : ℕ) + 1 : ℝ) ^ 3)⁻¹)
    (hs.le_tsum 0 fun _ _ ↦ by positivity)

private noncomputable def saddleMain (n : ℕ) : ℝ :=
  (2 * (riemannZeta 3).re / (n : ℝ)) ^ (1 / 3 : ℝ)

private def HasSaddleExp (d : ℕ → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ (fun n : ℕ ↦ d n - (saddleMain n - 1 / (36 * (n : ℝ))))
    =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 - β)

private lemma saddleMain_pos {n : ℕ} (hn : 1 ≤ n) : 0 < saddleMain n :=
  Real.rpow_pos_of_pos (div_pos (by linarith [re_riemannZeta_three_pos])
    (by exact_mod_cast hn : (0 : ℝ) < n)) _

private lemma saddleMain_eq_mul_rpow {n : ℕ} (hn : 1 ≤ n) :
    saddleMain n = (2 * (riemannZeta 3).re) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [saddleMain, div_eq_mul_inv,
    Real.mul_rpow (by positivity [re_riemannZeta_three_pos]) (by positivity),
    Real.inv_rpow hn0.le, ← Real.rpow_neg hn0.le]

private lemma saddleMain_pow_four {n : ℕ} (hn : 1 ≤ n) :
    (saddleMain n) ^ 4 = (2 * (riemannZeta 3).re) ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [saddleMain_eq_mul_rpow hn, mul_pow, ← Real.rpow_natCast ((2 * (riemannZeta 3).re) ^ _) 4,
    ← Real.rpow_mul (by positivity [re_riemannZeta_three_pos]),
    ← Real.rpow_natCast ((n : ℝ) ^ _) 4, ← Real.rpow_mul hn0.le]; norm_num

private lemma d_ratio_sub_one_isBigO {d : ℕ → ℝ} {β : ℝ} (h : HasSaddleExp d β) :
    (fun n : ℕ ↦ d n / saddleMain n - 1) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
  set α : ℝ := 2 * (riemannZeta 3).re; have hα : 0 < α := by positivity [re_riemannZeta_three_pos]
  set E : ℕ → ℝ := fun n ↦ d n - (saddleMain n - 1 / (36 * (n : ℝ)))
  have h_id : (fun n : ℕ ↦ d n / saddleMain n - 1) =ᶠ[atTop] fun n : ℕ ↦
      -(1 / (36 * α ^ (1 / 3 : ℝ))) * (n : ℝ) ^ (-(2 / 3 : ℝ)) +
        α ^ (-(1 / 3 : ℝ)) * (E n * (n : ℝ) ^ (1 / 3 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hinv_A : (saddleMain n)⁻¹ = α ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [saddleMain_eq_mul_rpow hn, mul_inv, ← Real.rpow_neg hα.le, ← Real.rpow_neg hn0.le,
        neg_neg]
    have hpow_n : (n : ℝ)⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn0]; norm_num
    rw [show d n / saddleMain n - 1 = (E n - 1 / (36 * (n : ℝ))) * (saddleMain n)⁻¹ by
        rw [show d n = saddleMain n - 1 / (36 * (n : ℝ)) + E n by simp only [E]; ring,
          div_eq_mul_inv]; field_simp [(saddleMain_pos hn).ne']; ring,
      hinv_A, ← hpow_n]; simp only [Real.rpow_neg hα.le]
    field_simp [(Real.rpow_pos_of_pos hα _).ne']; ring
  have h2_dom : (fun n : ℕ ↦ (n : ℝ) ^ (-1 - β) * (n : ℝ) ^ (1 / 3 : ℝ))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
    refine IsBigO.of_bound 1 (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [← Real.rpow_add hn0, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [h.1])
  exact (((isBigO_refl _ _).const_mul_left _).add
    (((h.2.mul (isBigO_refl _ _)).trans h2_dom).const_mul_left _)).congr' h_id.symm EventuallyEq.rfl

private lemma tendsto_d_div_saddleMain {d : ℕ → ℝ} {β : ℝ} (h : HasSaddleExp d β) :
    Tendsto (fun n : ℕ ↦ d n / saddleMain n) atTop (𝓝 1) := by
  simpa only [sub_add_cancel, zero_add] using ((d_ratio_sub_one_isBigO h).trans_tendsto
    (tendsto_nat_rpow_neg (by norm_num : (0 : ℝ) < 2 / 3))).add_const 1

private lemma abs_rpow_five_thirds_sub_one_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) ^ (5 / 3 : ℝ) - 1| ≤ 31 * |u| := by
  have hu_ge : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  set w : ℝ := (1 + u) ^ (1 / 3 : ℝ)
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by linarith) _
  have hw3 : w ^ 3 = 1 + u := by
    simp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hw5 : w ^ 5 = (1 + u) ^ (5 / 3 : ℝ) := by
    simp only [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hw_le2 : w ≤ 2 := by
    by_contra hlt; push Not at hlt
    linarith [(pow_lt_pow_left₀ hlt zero_le_two (by norm_num : 3 ≠ 0)).trans_eq'
      (by norm_num : (2 : ℝ) ^ 3 = 8), (abs_le.mp hu).2]
  have hw_diff1 : |w - 1| ≤ |u| := by
    rw [show u = (w - 1) * (w ^ 2 + w + 1) by linarith [hw3], abs_mul,
      abs_of_pos (by nlinarith [sq_nonneg w] : 0 < w ^ 2 + w + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [sq_nonneg w])
  have hw_poly5 : w ^ 4 + w ^ 3 + w ^ 2 + w + 1 ≤ 31 := by
    have h2 : w ^ 2 ≤ 4 := by nlinarith
    nlinarith [hw3]
  have hpoly_nn : 0 ≤ w ^ 4 + w ^ 3 + w ^ 2 + w + 1 := by positivity [hw0.le]
  rw [← hw5, show w ^ 5 - 1 = (w - 1) * (w ^ 4 + w ^ 3 + w ^ 2 + w + 1) by ring,
    abs_mul, abs_of_nonneg hpoly_nn]
  exact (mul_le_mul hw_diff1 hw_poly5 hpoly_nn (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- Equation `(\ref{delta})` (`main.tex:487-491`): if $d_n$ satisfies `(\ref{d})`, then
$\delta_n = \frac{1}{\log n}\left(\frac{2\zeta(3)}{n}\right)^{5/9}(1 + O(n^{-2/3}))$. -/
theorem proposition1Delta_asymptotic {d : ℕ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hd : (fun n : ℕ ↦ d n -
      (((2 * (riemannZeta 3).re / (n : ℝ)) ^ (1 / 3 : ℝ)) - 1 / (36 * (n : ℝ))))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 - β)) :
    ∃ r : ℕ → ℝ, (r =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) ∧
      ∀ n : ℕ, proposition1Delta d n =
        (1 / Real.log (n : ℝ)) * (2 * (riemannZeta 3).re / (n : ℝ)) ^ (5 / 9 : ℝ) *
          (1 + r n) := by
  have hu := d_ratio_sub_one_isBigO ⟨hβ, hd⟩
  have hu_zero := hu.trans_tendsto (tendsto_nat_rpow_neg (by norm_num : (0 : ℝ) < 2 / 3))
  set r : ℕ → ℝ := fun n ↦
    (d n) ^ (5 / 3 : ℝ) / (2 * (riemannZeta 3).re / (n : ℝ)) ^ (5 / 9 : ℝ) - 1
  refine ⟨r, (IsBigO.of_bound 31 ?_).trans hu, fun n ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1,
      hu_zero.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hball
    have hsm_pos := saddleMain_pos hn
    have hsm_pow : (saddleMain n) ^ (5 / 3 : ℝ) =
        (2 * (riemannZeta 3).re / (n : ℝ)) ^ (5 / 9 : ℝ) := by
      simp only [saddleMain]
      rw [← Real.rpow_mul (by positivity [re_riemannZeta_three_pos])]; norm_num
    rw [Real.dist_eq, sub_zero] at hball
    have hd_pos : 0 < d n :=
      (div_pos_iff_of_pos_right hsm_pos).mp (by linarith [(abs_le.mp hball.le).1])
    have hdiv : (d n) ^ (5 / 3 : ℝ) / (2 * (riemannZeta 3).re / (n : ℝ)) ^ (5 / 9 : ℝ) =
        (1 + (d n / saddleMain n - 1)) ^ (5 / 3 : ℝ) := by
      rw [← hsm_pow, ← Real.div_rpow hd_pos.le hsm_pos.le]; congr 1; ring
    simpa only [r, hdiv, Real.norm_eq_abs] using abs_rpow_five_thirds_sub_one_le hball.le
  · match n with
    | 0 | 1 => simp [proposition1Delta]
    | n + 2 =>
      have hlog_pos : 0 < Real.log ((n + 2 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 2 ≤ n + 2))
      have hden_pos : 0 < (2 * (riemannZeta 3).re / ((n + 2 : ℕ) : ℝ)) ^ (5 / 9 : ℝ) :=
        Real.rpow_pos_of_pos (div_pos (by linarith [re_riemannZeta_three_pos]) (by positivity)) _
      rw [proposition1Delta_def]; dsimp only [r]; field_simp [hlog_pos.ne', hden_pos.ne']; ring

private lemma tendsto_d_nhdsGT_zero {d : ℕ → ℝ} {β : ℝ} (h : HasSaddleExp d β) :
    Tendsto d atTop (𝓝[>] 0) := by
  have hratio := tendsto_d_div_saddleMain h
  have hsm_zero : Tendsto saddleMain atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (2 * (riemannZeta 3).re) ^ (1 / 3 : ℝ) *
        (n : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_nat_rpow_neg (by norm_num : (0 : ℝ) < 1 / 3))
    exact h0.congr' ((eventually_ge_atTop 1).mono fun _ hn ↦ (saddleMain_eq_mul_rpow hn).symm)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hm := hsm_zero.mul hratio; rw [mul_one] at hm
    exact hm.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      field_simp [(saddleMain_pos hn).ne'])
  · filter_upwards [eventually_ge_atTop 1,
      hratio.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn hpos
    exact Set.mem_Ioi.mpr ((div_pos_iff_of_pos_right (saddleMain_pos hn)).mp hpos)

private lemma tendsto_exp_neg_d_nhdsLT_one {d : ℕ → ℝ} {β : ℝ} (h : HasSaddleExp d β) :
    Tendsto (fun n : ℕ ↦ Real.exp (-d n)) atTop (𝓝[<] (1 : ℝ)) := by
  have hd_gt := tendsto_d_nhdsGT_zero h
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp
      (by simpa using (hd_gt.mono_right nhdsWithin_le_nhds).neg)
  · filter_upwards [hd_gt.eventually self_mem_nhdsWithin] with n hn
    exact Set.mem_Iio.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hn)))

/-! ### Saddle-point Hayman factor bounds -/

private noncomputable abbrev rSad (d : ℕ → ℝ) (n : ℕ) : ℝ := Real.exp (-d n)
private noncomputable abbrev decEnv (c : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-c * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2)

private lemma tendsto_saddle_quad_error {d : ℕ → ℝ} {β : ℝ} (h : HasSaddleExp d β) :
    Tendsto (fun n ↦ (2 * (riemannZeta 3).re / (d n) ^ 3 - (n : ℝ)) ^ 2 * (d n) ^ 4)
      atTop (𝓝 0) := by
  have hu := d_ratio_sub_one_isBigO h; obtain ⟨K, _, hK_mem⟩ := hu.exists_pos
  have hu_zero := hu.trans_tendsto (tendsto_nat_rpow_neg (by norm_num : (0 : ℝ) < 2 / 3))
  set α : ℝ := 2 * (riemannZeta 3).re; have hα : 0 < α := by positivity [re_riemannZeta_three_pos]
  set C_ub : ℝ := (40 * K) ^ 2 * 16 * α ^ (4 / 3 : ℝ)
  have h_ub0 : Tendsto (fun n : ℕ ↦ C_ub * (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_nat_rpow_neg (by norm_num : (0 : ℝ) < 2 / 3))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h_ub0
  filter_upwards [eventually_ge_atTop 1, hK_mem.bound,
    hu_zero.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hKn hball
  set u : ℝ := d n / saddleMain n - 1; have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsm_cub : (saddleMain n) ^ 3 = α / (n : ℝ) := by
    simp only [saddleMain]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hα hn0).le]; norm_num
  rw [Real.dist_eq, sub_zero] at hball; have hu_le : |u| ≤ 1 / 2 := hball.le
  have h1u : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu_le).1]
  have hd_eq : d n = saddleMain n * (1 + u) := by
    simp only [u]; field_simp [(saddleMain_pos hn).ne']; ring
  have hdiff_abs : |α / (d n) ^ 3 - (n : ℝ)| ≤ 40 * (n : ℝ) * |u| := by
    have hdiff_eq : α / (d n) ^ 3 - (n : ℝ) =
        -(n : ℝ) * u * (3 + 3 * u + u ^ 2) / (1 + u) ^ 3 := by
      rw [hd_eq, mul_pow, hsm_cub]; field_simp [hn0.ne', hα.ne', (by linarith : 0 < 1 + u)]; ring
    have hpoly : |3 + 3 * u + u ^ 2| ≤ 5 := by
      have hsq : u ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hu_le 2).trans_eq (by norm_num)
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hu_le).1, (abs_le.mp hu_le).2, sq_nonneg u]
    have hden : (1 / 8 : ℝ) ≤ (1 + u) ^ 3 :=
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h1u 3).trans_eq' (by norm_num)
    rw [hdiff_eq, abs_div, abs_of_pos (pow_pos (by linarith : 0 < 1 + u) 3), abs_mul, abs_mul,
      abs_neg, abs_of_pos hn0]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpoly (by positivity))
      (by norm_num) hden).trans_eq (by ring)
  have hKn' : |u| ≤ K * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
    simpa only [u, Real.norm_eq_abs, Real.abs_rpow_of_nonneg hn0.le, abs_of_pos hn0] using hKn
  have hd4 : (d n) ^ 4 ≤ 16 * α ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
    rw [hd_eq, mul_pow, saddleMain_pow_four hn]
    have hpow : (1 + u) ^ 4 ≤ 16 := (pow_le_pow_left₀ (by linarith)
      (by linarith [(abs_le.mp hu_le).2] : 1 + u ≤ 2) 4).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)
  have hsq_le : (α / (d n) ^ 3 - (n : ℝ)) ^ 2 ≤ (40 * K) ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← sq_abs (α / (d n) ^ 3 - (n : ℝ))]
    refine (pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2).trans ((pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hKn' (by positivity)) 2).trans_eq ?_)
    rw [show (40 * (n : ℝ) * (K * (n : ℝ) ^ (-(2 / 3 : ℝ)))) ^ 2 = (40 * K) ^ 2 *
      ((n : ℝ) ^ (-(2 / 3 : ℝ)) * (n : ℝ)) ^ 2 by ring, ← Real.rpow_add_one hn0.ne',
      show -(2 / 3 : ℝ) + 1 = 1 / 3 by norm_num, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 2,
      ← Real.rpow_mul hn0.le]; norm_num
  refine (mul_le_mul hsq_le hd4 (by positivity) (by positivity)).trans_eq ?_
  rw [show ((40 * K) ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) * (16 * α ^ (4 / 3 : ℝ) *
      (n : ℝ) ^ (-(4 / 3 : ℝ))) = C_ub * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ))) by
    simp only [C_ub]; ring, ← Real.rpow_add hn0]; norm_num

private def HasSaddleBds (d : ℕ → ℝ) (C₁ C₂ : ℝ) (n : ℕ) : Prop :=
  0 < d n ∧ d n < 1 ∧ 0 < PlanePartition.macMahonVar (rSad d n) ∧
    macM.evalAt (rSad d n) * ((rSad d n) ^ n)⁻¹ /
        ((planePartitionCount n : ℝ) * Real.sqrt (PlanePartition.macMahonVar (rSad d n))) ≤ C₁ ∧
    macM.evalAt (rSad d n) * ((rSad d n) ^ n)⁻¹ / (planePartitionCount n : ℝ) ≤
      C₂ * (n : ℝ) ^ (2 / 3 : ℝ)

private lemma eventually_saddle_factor_bounds {d : ℕ → ℝ} {β : ℝ} (h : HasSaddleExp d β) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n : ℕ in atTop, HasSaddleBds d C₁ C₂ n := by
  have hd_gt := tendsto_d_nhdsGT_zero h; have hratio := tendsto_d_div_saddleMain h
  have hequiv :=
    PlanePartition.isEquivalent_natCard_volume_hayman hd_gt (tendsto_saddle_quad_error h)
  have hvar_tend := PlanePartition.tendsto_macMahonVar_mul_pow.comp hd_gt
  set α : ℝ := 2 * (riemannZeta 3).re; have hα : 0 < α := by positivity [re_riemannZeta_three_pos]
  set C₁ : ℝ := 2 * Real.sqrt (2 * Real.pi)
  set C_var : ℝ := Real.sqrt (192 * (riemannZeta 3).re / α ^ (4 / 3 : ℝ)); set C₂ : ℝ := C₁ * C_var
  refine ⟨C₁, by positivity [Real.pi_pos], C₂,
    by positivity [Real.pi_pos, re_riemannZeta_three_pos], ?_⟩
  have hpos_rhs : ∀ᶠ n : ℕ in atTop, 0 < macM.evalAt (rSad d n) /
      Real.sqrt (2 * Real.pi * PlanePartition.macMahonVar (rSad d n)) * ((rSad d n) ^ n)⁻¹ := by
    filter_upwards [hd_gt.eventually (Ioo_mem_nhdsGT one_pos)] with n ⟨hd0, _⟩
    have hr1 : rSad d n < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd0)
    positivity [Real.pi_pos, macMahon_evalAt_pos (Real.exp_pos _) hr1,
      macMahon_tiltedVar_pos (Real.exp_pos _) hr1]
  filter_upwards [eventually_ge_atTop 1, hd_gt.eventually (Ioo_mem_nhdsGT one_pos),
    hpos_rhs, hequiv.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2),
    hvar_tend.eventually (gt_mem_nhds (by linarith [re_riemannZeta_three_pos] :
      6 * (riemannZeta 3).re < 12 * (riemannZeta 3).re)),
    hratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
    n hn ⟨hd0, hd1⟩ hrhs hbd hvar_ub hd_lo
  set r := rSad d n; set M := macM.evalAt r; set b := PlanePartition.macMahonVar r
  have hb_pos : 0 < b :=
    macMahon_tiltedVar_pos (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd0))
  have hq_pos : (0 : ℝ) < (planePartitionCount n : ℝ) :=
    Nat.cast_pos.mpr (planePartitionCount_pos n)
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hbd
  rw [show (Nat.card {π : PlanePartition // π.volume = n} : ℝ) = (planePartitionCount n : ℝ) from
    congrArg Nat.cast (planePartitionCount_def n).symm] at hbd
  change |(planePartitionCount n : ℝ) - M / Real.sqrt (2 * Real.pi * b) * (r ^ n)⁻¹| ≤
      1 / 2 * |M / Real.sqrt (2 * Real.pi * b) * (r ^ n)⁻¹| at hbd
  rw [abs_of_pos hrhs] at hbd
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hbound1 : M * (r ^ n)⁻¹ / ((planePartitionCount n : ℝ) * Real.sqrt b) ≤ C₁ := by
    have hrhs_le : M / Real.sqrt (2 * Real.pi * b) * (r ^ n)⁻¹ ≤
        2 * (planePartitionCount n : ℝ) := by linarith [(abs_le.mp hbd).1]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)] at hrhs_le
    rw [div_le_iff₀ (mul_pos hq_pos hsb)]
    have hmul := mul_le_mul_of_nonneg_right hrhs_le hsp.le
    rw [show M / (Real.sqrt (2 * Real.pi) * Real.sqrt b) * (r ^ n)⁻¹ * Real.sqrt (2 * Real.pi) =
      M * (r ^ n)⁻¹ / Real.sqrt b by field_simp [hsp.ne', hsb.ne'], div_le_iff₀ hsb] at hmul
    exact hmul.trans_eq (by simp only [C₁]; ring)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_le : Real.sqrt b ≤ C_var * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hd4_ge : α ^ (4 / 3 : ℝ) / 16 * (n : ℝ) ^ (-(4 / 3 : ℝ)) ≤ (d n) ^ 4 := by
      rw [← show (saddleMain n / 2) ^ 4 = α ^ (4 / 3 : ℝ) / 16 * (n : ℝ) ^ (-(4 / 3 : ℝ)) by
        rw [div_pow, saddleMain_pow_four hn]; ring]
      exact pow_le_pow_left₀ (by positivity [saddleMain_pos hn])
        (by have := (lt_div_iff₀ (saddleMain_pos hn)).mp hd_lo; linarith) 4
    have hvar_le : b ≤ (192 * (riemannZeta 3).re / α ^ (4 / 3 : ℝ)) * (n : ℝ) ^ (4 / 3 : ℝ) := by
      refine ((le_div_iff₀ (pow_pos hd0 4)).mpr hvar_ub.le).trans
        ((div_le_div_of_nonneg_left (by positivity [re_riemannZeta_three_pos])
          (by positivity) hd4_ge).trans_eq ?_)
      rw [Real.rpow_neg hn0.le]
      field_simp [(Real.rpow_pos_of_pos hα _).ne', (Real.rpow_pos_of_pos hn0 _).ne']; ring
    refine (Real.sqrt_le_sqrt hvar_le).trans_eq ?_
    rw [Real.sqrt_mul (by positivity [re_riemannZeta_three_pos])]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]; norm_num
  have hbound2 : M * (r ^ n)⁻¹ / (planePartitionCount n : ℝ) ≤ C₂ * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hbound1 hsb.le
    rw [show M * (r ^ n)⁻¹ / ((planePartitionCount n : ℝ) * Real.sqrt b) * Real.sqrt b =
      M * (r ^ n)⁻¹ / (planePartitionCount n : ℝ) by field_simp [hq_pos.ne', hsb.ne']] at hmul
    exact hmul.trans ((mul_le_mul_of_nonneg_left hsqrt_le (by positivity [Real.pi_pos])).trans_eq
      (by simp only [C₂]; ring))
  exact ⟨hd0, hd1, hb_pos, hbound1, hbound2⟩

/-! ### Minor-arc exponential decay and absorption bounds -/

private lemma abs_sin_half_ge_div_pi {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
  have hsin := Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2) (by linarith : |θ| / 2 ≤ Real.pi / 2)
  have hrew : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_nonneg h]))]
    · have hnn : 0 ≤ Real.sin (-θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonpos h])
      rw [abs_of_nonpos h, ← abs_neg, ← Real.sin_neg, ← neg_div, abs_of_nonneg hnn]
  rw [hrew]; exact hsin.trans_eq' (by ring)

private noncomputable def cPt (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
private noncomputable def eNeg (n : ℕ) (θ : ℝ) : ℂ := Complex.exp (-Complex.I * n * θ)
private noncomputable def mVal (r θ : ℝ) : ℂ := macM.evalAt (cPt r θ)

private lemma norm_cPt {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) : ‖cPt r θ‖ = r := by
  rw [cPt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma norm_eNeg (n : ℕ) (θ : ℝ) : ‖eNeg n θ‖ = 1 := by
  rw [eNeg, show -Complex.I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private def HasMinorDecay (d : ℕ → ℝ) (c₀ : ℝ) (n : ℕ) : Prop :=
  0 < proposition1Delta d n ∧ proposition1Delta d n < Real.pi ∧
    ∀ θ : ℝ, proposition1Delta d n ≤ |θ| → |θ| ≤ Real.pi →
      ‖mVal (rSad d n) θ‖ ≤ macM.evalAt (rSad d n) * decEnv c₀ n

private lemma minor_arc_decay_bound {d : ℕ → ℝ} {β : ℝ} (h : HasSaddleExp d β) :
    ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop, HasMinorDecay d c₀ n := by
  have hd_gt := tendsto_d_nhdsGT_zero h; have hratio := tendsto_d_div_saddleMain h
  have h_r_ge := tendsto_exp_neg_d_nhdsLT_one h
  set α : ℝ := 2 * (riemannZeta 3).re; have hα : 0 < α := by positivity [re_riemannZeta_three_pos]
  set c₀ : ℝ := (1 / (2 * Real.pi ^ 2)) * 2 ^ (-(2 / 3 : ℝ)) * α ^ (-(2 / 9 : ℝ))
  refine ⟨c₀, by positivity [Real.pi_pos], ?_⟩
  filter_upwards [eventually_ge_atTop 24, hd_gt.eventually (Ioo_mem_nhdsGT one_pos),
    hratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    (h_r_ge.mono_right nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn ⟨hd0, hd1⟩ hd_hi hr_half
  set δ := proposition1Delta d n
  have hlog2 : 2 ≤ Real.log (n : ℝ) := by
    have h12 : Real.exp (1 / 2) ≤ 2 := by
      have hle := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at hle; linarith
    have he2 : Real.exp 2 ≤ 16 := by
      rw [show (2 : ℝ) = (4 : ℕ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le h12 4).trans_eq (by norm_num)
    exact (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < n))).mpr
      (he2.trans (by exact_mod_cast (by omega : 16 ≤ n)))
  have hδ_pos : 0 < δ :=
    div_pos (Real.rpow_pos_of_pos hd0 _) (by linarith)
  have hδ_le_half_d : δ ≤ d n / 2 := by
    have hrpow : d n ^ (5 / 3 : ℝ) ≤ d n := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hd0 hd1.le (by norm_num : (1 : ℝ) ≤ 5 / 3)
    exact div_le_div₀ hd0.le hrpow (by norm_num) hlog2
  refine ⟨hδ_pos, by linarith [Real.two_le_pi], fun θ hθlo hθpi ↦ ?_⟩
  set r : ℝ := rSad d n; set s : ℝ := 1 - r
  have hr0 : 0 < r := Real.exp_pos _; have hr1 : r < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd0)
  have hfpos : 0 < macM.evalAt r := macMahon_evalAt_pos hr0 hr1
  have hs0 : 0 < s := sub_pos.mpr hr1; have hs_le_d : s ≤ d n := by
    linarith [Real.add_one_le_exp (-d n)]
  have hδ_le_s : δ ≤ s := hδ_le_half_d.trans
    ((div_le_div_of_nonneg_left hd0.le (by linarith)
      (by linarith)).trans (one_sub_exp_neg_ge hd0.le))
  set x₀ : ℝ := δ ^ 2 / Real.pi ^ 2; have hx₀_pos : 0 < x₀ := by positivity [Real.pi_pos]
  have hx₀_le_sin : x₀ ≤ Real.sin (θ / 2) ^ 2 := by
    simpa only [x₀, div_pow, sq_abs] using pow_le_pow_left₀ (by positivity)
      ((div_le_div_of_nonneg_right hθlo Real.pi_pos.le).trans (abs_sin_half_ge_div_pi hθpi)) 2
  have h4rx₀_le_s2 : 4 * r * x₀ ≤ s ^ 2 := by
    have h4pi : 4 * r / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith [Real.two_le_pi]
    exact (show 4 * r * x₀ = (4 * r / Real.pi ^ 2) * δ ^ 2 by simp only [x₀]; ring).trans_le
      ((mul_le_mul h4pi (pow_le_pow_left₀ hδ_pos.le hδ_le_s 2) (by positivity)
        zero_le_one).trans_eq (one_mul _))
  have hexp_ge1 : (1 / (2 * Real.pi ^ 2)) * (δ ^ 2 / (d n) ^ 4) ≤
      (4 * r ^ 2 * Real.sin (θ / 2) ^ 2) / (s ^ 2 * (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) := by
    have hmono : x₀ / (s ^ 2 + 4 * r * x₀) ≤
        Real.sin (θ / 2) ^ 2 / (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hs0]
    have hden_le : s ^ 2 * (s ^ 2 + 4 * r * x₀) ≤ 2 * (d n) ^ 4 := by
      have hs2_le : s ^ 2 ≤ (d n) ^ 2 := pow_le_pow_left₀ hs0.le hs_le_d 2
      nlinarith [sq_pos_of_pos hs0, pow_pos hd0 2]
    have hnum_ge : δ ^ 2 / Real.pi ^ 2 ≤ 4 * r ^ 2 * x₀ := by
      simpa only [x₀, one_mul] using mul_le_mul_of_nonneg_right (by nlinarith : (1 : ℝ) ≤
        4 * r ^ 2) hx₀_pos.le
    refine ((show (1 / (2 * Real.pi ^ 2)) * (δ ^ 2 / (d n) ^ 4) =
      (δ ^ 2 / Real.pi ^ 2) / (2 * (d n) ^ 4) by ring).trans_le
      (div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le)).trans ?_
    rw [show (4 * r ^ 2 * x₀) / (s ^ 2 * (s ^ 2 + 4 * r * x₀)) =
      (4 * r ^ 2 / s ^ 2) * (x₀ / (s ^ 2 + 4 * r * x₀)) by rw [div_mul_div_comm]]
    exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by rw [div_mul_div_comm])
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd_rpow_ge : 2 ^ (-(2 / 3 : ℝ)) * α ^ (-(2 / 9 : ℝ)) * (n : ℝ) ^ (2 / 9 : ℝ) ≤
      (d n) ^ (-(2 / 3 : ℝ)) := by
    have hd_le : d n ≤ 2 * saddleMain n := by
      have := (div_lt_iff₀ (saddleMain_pos (by omega : 1 ≤ n))).mp hd_hi; linarith
    refine (Real.rpow_le_rpow_of_nonpos hd0 hd_le (by norm_num : -(2 / 3 : ℝ) ≤ 0)).trans_eq' ?_
    rw [saddleMain_eq_mul_rpow (by omega : 1 ≤ n), Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hn_pos.le]; norm_num; simp only [α]; ring
  have hδ2_div_d4 : δ ^ 2 / (d n) ^ 4 = (d n) ^ (-(2 / 3 : ℝ)) / (Real.log (n : ℝ)) ^ 2 := by
    rw [show δ = proposition1Delta d n from rfl, proposition1Delta_def, div_pow,
      ← Real.rpow_natCast ((d n) ^ (5 / 3 : ℝ)) 2, ← Real.rpow_mul hd0.le,
      ← Real.rpow_natCast (d n) 4, div_div, mul_comm ((Real.log (n : ℝ)) ^ 2),
      ← div_div, ← Real.rpow_sub hd0]; norm_num
  have hexp_ge : c₀ * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤
      (4 * r ^ 2 * Real.sin (θ / 2) ^ 2) / (s ^ 2 * (s ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2)) := by
    have hstep : c₀ * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤
        (1 / (2 * Real.pi ^ 2)) * ((d n) ^ (-(2 / 3 : ℝ)) / (Real.log (n : ℝ)) ^ 2) :=
      (show c₀ * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2 = (1 / (2 * Real.pi ^ 2)) *
          ((2 ^ (-(2 / 3 : ℝ)) * α ^ (-(2 / 9 : ℝ)) * (n : ℝ) ^ (2 / 9 : ℝ)) /
            (Real.log (n : ℝ)) ^ 2) by simp only [c₀]; ring).trans_le (by gcongr)
    rw [← hδ2_div_d4] at hstep; exact hstep.trans hexp_ge1
  refine (PlanePartition.norm_evalAt_macMahonSeries_le hr0 hr1 θ).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hfpos.le)
  rw [neg_div, neg_mul, neg_div]; exact neg_le_neg hexp_ge

private lemma tendsto_rpow_mul_exp_sub_log_zero (p : ℝ) {C' : ℝ} (_hC' : 0 ≤ C')
    {η' a : ℝ} (hη' : η' < 2 / 9) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (C' * (n : ℝ) ^ η' -
      a * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2)) atTop (𝓝 0) := by
  set γ : ℝ := max (1 / 9 : ℝ) ((2 / 9 + η') / 2)
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hγ_lt : γ < 2 / 9 := max_lt (by norm_num) (by linarith)
  set ε : ℝ := 2 / 9 - γ
  have hlog_nat : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ (ε / 2)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((_root_.isLittleO_log_rpow_atTop (half_pos (sub_pos.mpr hγ_lt))).bound one_pos)
  have hη'_tend : Tendsto (fun n : ℕ ↦ C' * (n : ℝ) ^ (η' - γ)) atTop (𝓝 0) := by
    have hη'_lt : η' < γ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    simpa [neg_sub] using tendsto_const_nhds.mul (tendsto_nat_rpow_neg (sub_pos.mpr hη'_lt))
  have h_ub : Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ γ) ^ (p / γ) * Real.exp (-(a / 2) * (n : ℝ) ^ γ)) atTop (𝓝 0) :=
    (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / γ) (a / 2) (half_pos ha)).comp
      ((tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h_ub
  filter_upwards [eventually_ge_atTop 2, hlog_nat,
    hη'_tend.eventually (ge_mem_nhds (half_pos ha))] with n hn hln hCη
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
    simpa only [Real.norm_of_nonneg hlog_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), one_mul] using hln
  have hlog_sq : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ ε :=
    (pow_le_pow_left₀ hlog_pos.le hlog_le 2).trans_eq
      (by rw [← Real.rpow_natCast ((n : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul hn0.le]; norm_num)
  have ha_ge : a * (n : ℝ) ^ γ ≤ a * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    refine (div_le_div_of_nonneg_left (mul_nonneg ha.le (Real.rpow_nonneg hn0.le (2 / 9 : ℝ)))
      (sq_pos_of_pos hlog_pos) hlog_sq).trans_eq' ?_
    rw [mul_div_assoc, ← Real.rpow_sub hn0]; norm_num [ε]
  have hCη_le : C' * (n : ℝ) ^ η' ≤ (a / 2) * (n : ℝ) ^ γ := by
    have hmul := mul_le_mul_of_nonneg_right hCη (Real.rpow_nonneg hn0.le γ)
    rwa [mul_assoc, ← Real.rpow_add hn0, sub_add_cancel] at hmul
  rw [← show (n : ℝ) ^ p = ((n : ℝ) ^ γ) ^ (p / γ) by
    rw [← Real.rpow_mul hn0.le]; congr 1; field_simp [hγ_pos.ne']]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg hn0.le _)

/-! ### Integral decomposition and bounds for Proposition 1 -/

private noncomputable def prop1Pref (d : ℕ → ℝ) (n : ℕ) : ℂ :=
  ((rSad d n : ℂ) ^ n)⁻¹ / (2 * Real.pi * (planePartitionCount n : ℂ))

private noncomputable def prop1I1 (d : ℕ → ℝ) (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  prop1Pref d n * ∫ θ in (-proposition1Delta d n)..(proposition1Delta d n),
    mVal (rSad d n) θ * (F (cPt (rSad d n) θ) - F (Complex.exp (-(d n : ℂ)))) * eNeg n θ

private noncomputable def prop1I2 (d : ℕ → ℝ) (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  prop1Pref d n * ((∫ θ in (-Real.pi)..(-proposition1Delta d n),
      mVal (rSad d n) θ * F (cPt (rSad d n) θ) * eNeg n θ) +
    (∫ θ in (proposition1Delta d n)..Real.pi,
      mVal (rSad d n) θ * F (cPt (rSad d n) θ) * eNeg n θ))

private noncomputable def prop1I3 (d : ℕ → ℝ) (n : ℕ) : ℂ :=
  prop1Pref d n * ((∫ θ in (-Real.pi)..(-proposition1Delta d n), mVal (rSad d n) θ * eNeg n θ) +
    (∫ θ in (proposition1Delta d n)..Real.pi, mVal (rSad d n) θ * eNeg n θ))

private lemma norm_pref_eq {r : ℝ} (hr0 : 0 < r) (q n : ℕ) :
    ‖((r : ℂ) ^ n)⁻¹ / (2 * Real.pi * (q : ℂ))‖ = (r ^ n)⁻¹ / (2 * Real.pi * (q : ℝ)) := by
  simp only [norm_div, norm_inv, norm_pow, norm_mul, Complex.norm_real, Complex.norm_natCast,
    Complex.norm_ofNat, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg Real.pi_pos.le]

private lemma norm_pref_mul_outer_le {r δ B : ℝ} (q n : ℕ) (hr0 : 0 < r) (_hq : 0 < q)
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi) (hB : 0 ≤ B) {h : ℝ → ℂ}
    (hbd : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi → ‖h θ‖ ≤ B) :
    ‖(((r : ℂ) ^ n)⁻¹ / (2 * Real.pi * (q : ℂ))) *
        ((∫ θ in (-Real.pi)..(-δ), h θ) + (∫ θ in δ..Real.pi, h θ))‖ ≤
      (r ^ n)⁻¹ / (q : ℝ) * B := by
  have hseg : ∀ u v : ℝ, u ≤ v → v - u ≤ Real.pi →
      (∀ θ ∈ Set.Ioc u v, δ ≤ |θ| ∧ |θ| ≤ Real.pi) → ‖∫ θ in u..v, h θ‖ ≤ Real.pi * B :=
    fun u v huv hlen hmem ↦ by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := B)
        (f := h) fun θ hθ ↦ by
          rw [Set.uIoc_of_le huv] at hθ; exact hbd θ (hmem θ hθ).1 (hmem θ hθ).2
      rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left hlen hB)).trans_eq (mul_comm _ _)
  have hleft := hseg (-Real.pi) (-δ) (by linarith) (by linarith) fun θ hθ ↦
    ⟨by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2],
      abs_le.mpr ⟨hθ.1.le, by linarith [hθ.2, hδ0]⟩⟩
  have hright := hseg δ Real.pi hδpi.le (by linarith) fun θ hθ ↦
    ⟨by rw [abs_of_pos (hδ0.trans hθ.1)]; exact hθ.1.le,
      abs_le.mpr ⟨by linarith [hθ.1, hδ0], hθ.2⟩⟩
  rw [norm_mul, norm_pref_eq hr0 q n]
  exact (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (by linarith : _ ≤ 2 * Real.pi * B))
    (by positivity)).trans_eq (by field_simp [Real.pi_pos.ne'])

private noncomputable abbrev CondA (d : ℕ → ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ : ℝ, |θ| ≤ proposition1Delta d n →
    ‖F (Complex.exp (-(d n : ℂ) + Complex.I * θ)) / F (Complex.exp (-(d n : ℂ))) - 1‖ ≤ ε

private lemma eventually_F_saddle_ne_zero {d : ℕ → ℝ} {β : ℝ} (h : HasSaddleExp d β)
    {F : ℂ → ℂ} (hA : CondA d F) :
    ∀ᶠ n : ℕ in atTop, F (Complex.exp (-(d n : ℂ))) ≠ 0 := by
  obtain ⟨_, _, hdec⟩ := minor_arc_decay_bound h
  filter_upwards [hdec, hA (1 / 2) (by norm_num)] with n ⟨hδ0, _⟩ hAn hF0
  have h0 := hAn 0 (by simp [hδ0.le]); rw [hF0, div_zero, zero_sub, norm_neg, norm_one] at h0
  linarith

private lemma tendsto_I1_div_F_zero {d : ℕ → ℝ} {β : ℝ} (h : HasSaddleExp d β)
    {F : ℂ → ℂ} (hA : CondA d F) :
    Tendsto (fun n : ℕ ↦ prop1I1 d F n / F (Complex.exp (-(d n : ℂ)))) atTop (𝓝 0) := by
  obtain ⟨_, _, hdec⟩ := minor_arc_decay_bound h
  obtain ⟨C₁, hC₁, _, _, hsad⟩ := eventually_saddle_factor_bounds h
  obtain ⟨C_L1, hC_L1, hL1_ev⟩ := PlanePartition.exists_integral_norm_evalAt_macMahonSeries_le
  have hr_tend := tendsto_exp_neg_d_nhdsLT_one h; have hF_nz := eventually_F_saddle_ne_zero h hA
  rw [Metric.tendsto_nhds]; intro ε hε
  set K₁ : ℝ := (C_L1 / (2 * Real.pi)) * C₁
  have hK₁ : 0 < K₁ := by positivity [Real.pi_pos]
  filter_upwards [hsad, hdec, hr_tend.eventually hL1_ev, hF_nz,
    hA (ε / (2 * K₁)) (by positivity)] with
    n ⟨hd0, _, _, hfac1, _⟩ ⟨hδ0, hδpi, _⟩ hL1 hFnz hAn
  set r := Real.exp (-d n); set δ := proposition1Delta d n
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd0)
  have hcontM : Continuous fun θ : ℝ ↦ mVal r θ :=
    PlanePartition.continuous_evalAt_macMahonSeries_circle hr0.le hr1
  have hint_rew : prop1I1 d F n / F (Complex.exp (-(d n : ℂ))) =
      (((r : ℂ) ^ n)⁻¹ / (2 * Real.pi * (planePartitionCount n : ℂ))) *
        ∫ θ in (-δ)..δ, mVal r θ * (F (cPt r θ) / F (Complex.exp (-(d n : ℂ))) - 1) *
          eNeg n θ := by
    dsimp only [prop1I1, prop1Pref]
    rw [show rSad d n = r from rfl, show proposition1Delta d n = δ from rfl,
      mul_div_assoc, ← intervalIntegral.integral_div]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [mul_div_right_comm, mul_div_assoc (mVal r θ)]; congr 2; rw [sub_div, div_self hFnz]
  have hnorm_pt : ∀ θ ∈ Set.Icc (-δ) δ,
      ‖mVal r θ * (F (cPt r θ) / F (Complex.exp (-(d n : ℂ))) - 1) * eNeg n θ‖ ≤
        (ε / (2 * K₁)) * ‖mVal r θ‖ := fun θ hθ ↦ by
    have hcexp : Complex.exp (-(d n : ℂ) + Complex.I * θ) = cPt r θ := by
      rw [cPt, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have hAe' : ‖F (cPt r θ) / F (Complex.exp (-(d n : ℂ))) - 1‖ ≤ ε / (2 * K₁) := by
      simpa only [← hcexp] using hAn θ (abs_le.mpr hθ)
    rw [norm_mul, norm_mul, norm_eNeg, mul_one, mul_comm (ε / (2 * K₁))]
    exact mul_le_mul_of_nonneg_left hAe' (norm_nonneg _)
  have hint_le : ‖∫ θ in (-δ)..δ, mVal r θ * (F (cPt r θ) / F (Complex.exp (-(d n : ℂ))) - 1) *
        eNeg n θ‖ ≤ (ε / (2 * K₁)) * ∫ θ in (-δ)..δ, ‖mVal r θ‖ := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith)
      (ae_of_all volume fun θ hθ ↦ hnorm_pt θ ⟨hθ.1.le, hθ.2⟩)
      (hcontM.norm.const_mul (ε / (2 * K₁)) |>.intervalIntegrable _ _)
    rwa [intervalIntegral.integral_const_mul] at h1
  have hmono_int : ∫ θ in (-δ)..δ, ‖mVal r θ‖ ≤ ∫ θ in (-Real.pi)..Real.pi, ‖mVal r θ‖ := by
    have hsplit := intervalIntegral_split_three hcontM.norm (-Real.pi) (-δ) δ Real.pi
    have hnn1 : 0 ≤ ∫ θ in (-Real.pi)..(-δ), ‖mVal r θ‖ :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
    have hnn2 : 0 ≤ ∫ θ in δ..Real.pi, ‖mVal r θ‖ :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
    linarith
  rw [dist_zero_right, hint_rew, norm_mul, norm_pref_eq hr0 (planePartitionCount n) n]
  calc _ ≤ ((r ^ n)⁻¹ / (2 * Real.pi * (planePartitionCount n : ℝ))) *
          ((ε / (2 * K₁)) * (C_L1 * macM.evalAt r / Real.sqrt (PlanePartition.macMahonVar r))) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left
          (hmono_int.trans hL1) (by positivity))) (by positivity)
    _ ≤ (ε / (2 * K₁)) * (C_L1 / (2 * Real.pi)) * C₁ := by
        rw [show ((r ^ n)⁻¹ / (2 * Real.pi * (planePartitionCount n : ℝ))) *
            ((ε / (2 * K₁)) * (C_L1 * macM.evalAt r / Real.sqrt (PlanePartition.macMahonVar r))) =
            (ε / (2 * K₁)) * (C_L1 / (2 * Real.pi)) * (macM.evalAt r * (r ^ n)⁻¹ /
              ((planePartitionCount n : ℝ) * Real.sqrt (PlanePartition.macMahonVar r))) by ring]
        exact mul_le_mul_of_nonneg_left hfac1 (by positivity [Real.pi_pos])
    _ = ε / 2 := by simp only [K₁]; field_simp [hC₁.ne', hC_L1.ne', Real.pi_pos.ne']
    _ < ε := half_lt_self hε

private lemma tendsto_I3_zero {d : ℕ → ℝ} {c₀ C₁ C₂ : ℝ} (hc₀ : 0 < c₀)
    (hsad : ∀ᶠ n : ℕ in atTop, HasSaddleBds d C₁ C₂ n)
    (hdec : ∀ᶠ n : ℕ in atTop, HasMinorDecay d c₀ n) :
    Tendsto (prop1I3 d) atTop (𝓝 0) := by
  have h_ub : Tendsto (fun n : ℕ ↦ C₂ * ((n : ℝ) ^ (2 / 3 : ℝ) * Real.exp (0 * (n : ℝ) ^ (0 : ℝ) -
      c₀ * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_sub_log_zero (2 / 3) (C' := 0) (η' := 0)
      le_rfl (by norm_num) hc₀).const_mul C₂
  refine squeeze_zero_norm' ?_ h_ub
  filter_upwards [hsad, hdec] with n ⟨hd0, _, _, _, hfac2⟩ ⟨hδ0, hδpi, hdec_bd⟩
  set r := Real.exp (-d n); set M := macM.evalAt r
  set E₀ := Real.exp (-c₀ * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2)
  have hr0 : 0 < r := Real.exp_pos _
  have hM : 0 < M := macMahon_evalAt_pos hr0 (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd0))
  have hout := norm_pref_mul_outer_le (planePartitionCount n) n hr0 (planePartitionCount_pos n)
    hδ0 hδpi (by positivity : 0 ≤ M * E₀) (h := fun θ ↦ mVal r θ * eNeg n θ)
    fun θ h1 h2 ↦ by rw [norm_mul, norm_eNeg, mul_one]; exact hdec_bd θ h1 h2
  dsimp only [prop1I3, prop1Pref]
  refine hout.trans ((show (r ^ n)⁻¹ / (planePartitionCount n : ℝ) * (M * E₀) =
      (M * (r ^ n)⁻¹ / (planePartitionCount n : ℝ)) * E₀ by ring).trans_le
    ((mul_le_mul_of_nonneg_right hfac2 (Real.exp_pos _).le).trans_eq
      (by simp only [zero_mul, zero_sub, neg_div, neg_mul]; ring)))

private lemma isBigO_I2 {d : ℕ → ℝ} {β : ℝ} (h : HasSaddleExp d β)
    {F : ℂ → ℂ} {c₀ C_B η M_B r₀ : ℝ} (hc₀ : 0 < c₀) (hC_B : 0 < C_B)
    (hη0 : 0 < η) (hη23 : η < 2 / 3) (hM_B : 0 < M_B) (hr₀_lt1 : r₀ < 1)
    (hB_bd : ∀ z : ℂ, r₀ ≤ ‖z‖ → ‖z‖ < 1 → ‖F z‖ ≤ M_B * Real.exp (C_B / (1 - ‖z‖) ^ η))
    (hdec : ∀ᶠ n : ℕ in atTop, HasMinorDecay d c₀ n) :
    prop1I2 d F =O[atTop]
      fun n : ℕ ↦ Real.exp (-(c₀ / 2) * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨_, _, C₂, _, hsad⟩ := eventually_saddle_factor_bounds h
  have hr_tend := tendsto_exp_neg_d_nhdsLT_one h; have hratio := tendsto_d_div_saddleMain h
  set α : ℝ := 2 * (riemannZeta 3).re; have hα : 0 < α := by positivity [re_riemannZeta_three_pos]
  set C_B' : ℝ := C_B * (4 / α ^ (1 / 3 : ℝ)) ^ η
  have h_abs_tend := tendsto_rpow_mul_exp_sub_log_zero (2 / 3) (by positivity : 0 ≤ C_B')
    (show η / 3 < 2 / 9 by linarith) (half_pos hc₀)
  refine IsBigO.of_bound (C₂ * M_B) ?_
  filter_upwards [eventually_ge_atTop 1, hsad, hdec,
    hratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hr_tend.eventually (Ioo_mem_nhdsLT hr₀_lt1), h_abs_tend.eventually (ge_mem_nhds one_pos)] with
    n hn ⟨hd0, _, _, _, hfac2⟩ ⟨hδ0, hδpi, hdec_bd⟩ hd_lo ⟨hr₀_le, _⟩ h_abs_le
  set r := Real.exp (-d n); set M := macM.evalAt r
  set E₀ := Real.exp (-c₀ * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2)
  set E₂ := Real.exp (-(c₀ / 2) * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2)
  set E_diff := Real.exp (C_B' * (n : ℝ) ^ (η / 3) -
    (c₀ / 2) * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd0)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hB_exp : C_B / (1 - r) ^ η ≤ C_B' * (n : ℝ) ^ (η / 3) := by
    have hsm_le : (α ^ (1 / 3 : ℝ) / 4) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ d n / 2 :=
      (show (α ^ (1 / 3 : ℝ) / 4) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = saddleMain n / 4 by
        rw [saddleMain_eq_mul_rpow hn]; ring).trans_le
        (by have := (lt_div_iff₀ (saddleMain_pos hn)).mp hd_lo; linarith)
    have hs_ge : (α ^ (1 / 3 : ℝ) / 4) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 - r :=
      hsm_le.trans ((div_le_div_of_nonneg_left hd0.le (by linarith) (by linarith)).trans
        (one_sub_exp_neg_ge hd0.le))
    refine (div_le_div_of_nonneg_left hC_B.le (Real.rpow_pos_of_pos (by positivity) η)
      (Real.rpow_le_rpow (by positivity) hs_ge hη0.le)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn0.le _), ← Real.rpow_mul hn0.le,
      show -(1 / 3 : ℝ) * η = -(η / 3) by ring, Real.rpow_neg hn0.le, div_mul_eq_div_div,
      div_inv_eq_mul, div_eq_mul_inv C_B, ← Real.inv_rpow (by positivity), inv_div]
  have hF_bd : ∀ θ : ℝ, ‖F (cPt r θ)‖ ≤ M_B * Real.exp (C_B' * (n : ℝ) ^ (η / 3)) := fun θ ↦ by
    have hzn := norm_cPt hr0.le θ
    exact (hB_bd (cPt r θ) (by rw [hzn]; exact hr₀_le.le) (by rw [hzn]; exact hr1)).trans
      (by rw [hzn]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB_exp) hM_B.le)
  have hM : 0 < M := macMahon_evalAt_pos hr0 hr1
  have hout := norm_pref_mul_outer_le (planePartitionCount n) n hr0 (planePartitionCount_pos n)
    hδ0 hδpi (by positivity : 0 ≤ M * E₀ * (M_B * Real.exp (C_B' * (n : ℝ) ^ (η / 3))))
    (h := fun θ ↦ mVal r θ * F (cPt r θ) * eNeg n θ) fun θ h1 h2 ↦ by
      rw [norm_mul, norm_mul, norm_eNeg, mul_one]
      exact mul_le_mul (hdec_bd θ h1 h2) (hF_bd θ) (norm_nonneg _) (by positivity)
  have hexp_split : E₀ * Real.exp (C_B' * (n : ℝ) ^ (η / 3)) = E_diff * E₂ := by
    simp only [E₀, E_diff, E₂]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp only [prop1I2, prop1Pref]
  calc _ ≤ (r ^ n)⁻¹ / (planePartitionCount n : ℝ) *
          (M * E₀ * (M_B * Real.exp (C_B' * (n : ℝ) ^ (η / 3)))) := hout
    _ ≤ (C₂ * (n : ℝ) ^ (2 / 3 : ℝ)) * M_B * (E_diff * E₂) := by
        rw [show (r ^ n)⁻¹ / (planePartitionCount n : ℝ) *
            (M * E₀ * (M_B * Real.exp (C_B' * (n : ℝ) ^ (η / 3)))) =
            (M * (r ^ n)⁻¹ / (planePartitionCount n : ℝ)) * M_B * (E_diff * E₂) by
          rw [← hexp_split]; ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac2 hM_B.le) (by positivity)
    _ ≤ C₂ * M_B * E₂ := by
        rw [show (C₂ * (n : ℝ) ^ (2 / 3 : ℝ)) * M_B * (E_diff * E₂) =
          (C₂ * M_B) * ((n : ℝ) ^ (2 / 3 : ℝ) * E_diff) * E₂ by ring]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_abs_le (by positivity))
          (Real.exp_pos _).le).trans_eq (by ring)

/-! ### Main Proposition 1 and Non-Degenerate Witness -/

/-- **Proposition 1** (`main.tex:474-505`, Mutafchiev 2018): under the saddle-point expansion
`(\ref{d})` for $d_n$ and Conditions (A) and (B) for $F$ analytic on the open unit disc,
$[x^n] Q(x) F(x) / q(n) = F(e^{-d_n})(1 + o(1)) + O(e^{-c n^{2/9} / \log^2 n})$ for some
constant $c > 0$. -/
theorem proposition1_mutafchiev2018 {d : ℕ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hd : (fun n : ℕ ↦ d n -
      (((2 * (riemannZeta 3).re / (n : ℝ)) ^ (1 / 3 : ℝ)) - 1 / (36 * (n : ℝ))))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 - β))
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1))
    (hA : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ : ℝ, |θ| ≤ proposition1Delta d n →
      ‖F (Complex.exp (-(d n : ℂ) + Complex.I * θ)) /
        F (Complex.exp (-(d n : ℂ))) - 1‖ ≤ ε)
    (hB : ∃ C > 0, ∃ η ∈ Set.Ioo (0 : ℝ) (2 / 3), ∃ M > 0, ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z : ℂ, r₀ ≤ ‖z‖ → ‖z‖ < 1 → ‖F z‖ ≤ M * Real.exp (C / (1 - ‖z‖) ^ η)) :
    ∃ c > 0, ∃ (e₁ e₂ : ℕ → ℂ),
      Tendsto e₁ atTop (𝓝 0) ∧
      (e₂ =O[atTop] fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2)) ∧
      ∀ᶠ n in atTop,
        taylorCoeff n (fun z ↦ (PowerSeries.macMahonSeries ℝ).evalAt z * F z) /
          (planePartitionCount n : ℂ) =
        F (Complex.exp (-(d n : ℂ))) * (1 + e₁ n) + e₂ n := by
  have hExp : HasSaddleExp d β := ⟨hβ, hd⟩
  obtain ⟨c₀, hc₀, hdec⟩ := minor_arc_decay_bound hExp
  obtain ⟨C₁, _, C₂, _, hsad⟩ := eventually_saddle_factor_bounds hExp
  obtain ⟨C_B, hC_B, η, ⟨hη0, hη23⟩, M_B, hM_B, r₀, ⟨_, hr₀_lt1⟩, hB_bd⟩ := hB
  set e₁ : ℕ → ℂ := fun n ↦ prop1I1 d F n / F (Complex.exp (-(d n : ℂ))) - prop1I3 d n
  have he₁ : Tendsto e₁ atTop (𝓝 0) := by
    simpa only [sub_zero] using (tendsto_I1_div_F_zero hExp hA).sub (tendsto_I3_zero hc₀ hsad hdec)
  refine ⟨c₀ / 2, half_pos hc₀, e₁, prop1I2 d F, he₁,
    isBigO_I2 hExp hc₀ hC_B hη0 hη23 hM_B hr₀_lt1 hB_bd hdec, ?_⟩
  filter_upwards [hsad, hdec, eventually_F_saddle_ne_zero hExp hA] with
    n ⟨hd0, _, _, _, _⟩ ⟨_, _, _⟩ hFnz
  set r := Real.exp (-d n); set δ := proposition1Delta d n
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd0)
  have h1_eq : (1 : ℂ) = prop1Pref d n * ∫ θ in (-Real.pi)..Real.pi, mVal r θ * eNeg n θ := by
    have hcauchy_q' : (planePartitionCount n : ℂ) = ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
        ∫ θ in (-Real.pi)..Real.pi, mVal r θ * eNeg n θ := by
      rw [planePartitionCount_def]; change ((Nat.card {π : PlanePartition // π.volume =
        n} : ℝ) : ℂ) = _
      rw [← PlanePartition.coeff_generatingSeries ℝ n,
        PlanePartition.generatingSeries_eq_macMahonSeries ℝ]
      simpa only [mVal, cPt, eNeg, show ∀ θ : ℝ, -(n : ℂ) * Complex.I * (θ : ℂ) =
        -Complex.I * (n : ℂ) * (θ : ℂ) by intro θ; ring] using
        PlanePartition.coeff_macMahonSeries_eq_polar_integral hr0 hr1 n
    have hdiv := congrArg (· / (planePartitionCount n : ℂ)) hcauchy_q'
    rw [div_self (Nat.cast_ne_zero.mpr (planePartitionCount_pos n).ne')] at hdiv
    exact hdiv.trans (by dsimp only [prop1Pref]; ring)
  have hMF_eq : taylorCoeff n (fun z ↦ macM.evalAt z * F z) / (planePartitionCount n : ℂ) =
      prop1Pref d n * ∫ θ in (-Real.pi)..Real.pi, mVal r θ * F (cPt r θ) * eNeg n θ := by
    rw [taylorCoeff_eq_polar_integral (analyticOnNhd_evalAt_macMahonSeries.mul hF) hr0 hr1 n]
    dsimp only [prop1Pref, mVal, cPt, eNeg]; ring
  have hcontM : Continuous fun θ : ℝ ↦ mVal r θ :=
    PlanePartition.continuous_evalAt_macMahonSeries_circle hr0.le hr1
  have hcontF : Continuous fun θ : ℝ ↦ F (cPt r θ) :=
    hF.continuousOn.comp_continuous (by unfold cPt; fun_prop) fun θ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_cPt hr0.le]; exact hr1
  have hcont_MF : Continuous fun θ : ℝ ↦ mVal r θ * F (cPt r θ) * eNeg n θ :=
    (hcontM.mul hcontF).mul (by unfold eNeg; fun_prop)
  have hcont_M : Continuous fun θ : ℝ ↦ mVal r θ * eNeg n θ := hcontM.mul (by unfold eNeg; fun_prop)
  have h_mid : (∫ θ in (-δ)..δ, mVal r θ * F (cPt r θ) * eNeg n θ) -
      F (Complex.exp (-(d n : ℂ))) * (∫ θ in (-δ)..δ, mVal r θ * eNeg n θ) =
      ∫ θ in (-δ)..δ, mVal r θ * (F (cPt r θ) - F (Complex.exp (-(d n : ℂ)))) * eNeg n θ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hcont_MF.intervalIntegrable _ _) ((hcont_M.const_mul _).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have h_alg : taylorCoeff n (fun z ↦ macM.evalAt z * F z) / (planePartitionCount n : ℂ) -
        F (Complex.exp (-(d n : ℂ))) * 1 =
      prop1I1 d F n + prop1I2 d F n - F (Complex.exp (-(d n : ℂ))) * prop1I3 d n := by
    rw [hMF_eq, h1_eq, intervalIntegral_split_three hcont_MF (-Real.pi) (-δ) δ Real.pi,
      intervalIntegral_split_three hcont_M (-Real.pi) (-δ) δ Real.pi]
    dsimp only [prop1I1, prop1I2, prop1I3]; rw [← h_mid]; ring
  rw [show taylorCoeff n (fun z ↦ macM.evalAt z * F z) / (planePartitionCount n : ℂ) =
      F (Complex.exp (-(d n : ℂ))) * 1 + (taylorCoeff n (fun z ↦ macM.evalAt z * F z) /
        (planePartitionCount n : ℂ) - F (Complex.exp (-(d n : ℂ))) * 1) by ring, h_alg]
  dsimp only [e₁]; field_simp [hFnz]; ring

/-- **Non-degenerate joint-hypothesis witness for Proposition 1**: the canonical saddle-point
sequence $d_n = (2 \zeta(3) / n)^{1/3} - 1 / (36 n)$ ($\beta = 1$) and the nontrivial entire
function $F(z) = e^z$ jointly satisfy all hypotheses and the conclusion of
`proposition1_mutafchiev2018`. -/
theorem proposition1_nondegenerate_witness :
    let d : ℕ → ℝ := fun n ↦
      (2 * (riemannZeta 3).re / (n : ℝ)) ^ (1 / 3 : ℝ) - 1 / (36 * (n : ℝ))
    let F : ℂ → ℂ := Complex.exp
    F 0 ≠ F 1 ∧ (0 < (1 : ℝ)) ∧
    ((fun n : ℕ ↦ d n -
      (((2 * (riemannZeta 3).re / (n : ℝ)) ^ (1 / 3 : ℝ)) - 1 / (36 * (n : ℝ))))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 - (1 : ℝ))) ∧
    AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ θ : ℝ, |θ| ≤ proposition1Delta d n →
      ‖F (Complex.exp (-(d n : ℂ) + Complex.I * θ)) /
        F (Complex.exp (-(d n : ℂ))) - 1‖ ≤ ε) ∧
    (∃ C > 0, ∃ η ∈ Set.Ioo (0 : ℝ) (2 / 3), ∃ M > 0, ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z : ℂ, r₀ ≤ ‖z‖ → ‖z‖ < 1 → ‖F z‖ ≤ M * Real.exp (C / (1 - ‖z‖) ^ η)) ∧
    (∃ c > 0, ∃ (e₁ e₂ : ℕ → ℂ),
      Tendsto e₁ atTop (𝓝 0) ∧
      (e₂ =O[atTop] fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ (2 / 9 : ℝ) / (Real.log (n : ℝ)) ^ 2)) ∧
      ∀ᶠ n in atTop,
        taylorCoeff n (fun z ↦ (PowerSeries.macMahonSeries ℝ).evalAt z * F z) /
          (planePartitionCount n : ℂ) =
        F (Complex.exp (-(d n : ℂ))) * (1 + e₁ n) + e₂ n) := by
  dsimp only
  set d : ℕ → ℝ := fun n ↦ (2 * (riemannZeta 3).re / (n : ℝ)) ^ (1 / 3 : ℝ) - 1 / (36 * (n : ℝ))
  have hβ : (0 : ℝ) < 1 := zero_lt_one
  have hd : (fun n : ℕ ↦ d n - (((2 * (riemannZeta 3).re / (n : ℝ)) ^ (1 / 3 : ℝ)) -
      1 / (36 * (n : ℝ)))) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 - (1 : ℝ)) := by
    simpa only [d, sub_self] using (isBigO_zero (fun n : ℕ ↦ (n : ℝ) ^ (-1 - (1 : ℝ))) atTop)
  have hA : CondA d Complex.exp := by
    have hd_gt := tendsto_d_nhdsGT_zero ⟨hβ, hd⟩
    have hδ_zero : Tendsto (proposition1Delta d) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n : ℕ ↦ (d n) ^ (5 / 3 : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)] using
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 3)).tendsto 0).comp
            (hd_gt.mono_right nhdsWithin_le_nhds)
      simpa only [mul_zero] using (hnum.mul (tendsto_inv_atTop_zero.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).congr'
        (Eventually.of_forall fun n ↦ by simp [proposition1Delta_def, div_eq_mul_inv])
    intro ε hε
    filter_upwards [hd_gt.eventually self_mem_nhdsWithin, hδ_zero.eventually (Metric.ball_mem_nhds 0
        (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < ε / 4)))] with
        n hd0 hδ_bd θ hθ
    rw [Real.dist_eq, sub_zero] at hδ_bd
    have hθ_le : |θ| ≤ min (1 / 2) (ε / 4) := hθ.trans ((le_abs_self _).trans hδ_bd.le)
    have hθ_half : |θ| ≤ 1 / 2 := hθ_le.trans (min_le_left _ _)
    have hexp_diff : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 2 * |θ| := by
      simpa [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using
        Complex.norm_exp_sub_one_le (by
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          linarith : ‖Complex.I * (θ : ℂ)‖ ≤ 1)
    have hnorm_d : ‖Complex.exp (-(d n : ℂ))‖ ≤ 1 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Set.mem_Ioi.mp hd0).le)
    have hw : ‖Complex.exp (-(d n : ℂ)) * (Complex.exp (Complex.I * θ) - 1)‖ ≤ 2 * |θ| := by
      rw [norm_mul]
      exact (mul_le_mul hnorm_d hexp_diff (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [← Complex.exp_sub, show Complex.exp (-(d n : ℂ) + Complex.I * θ) -
        Complex.exp (-(d n : ℂ)) = Complex.exp (-(d n : ℂ)) * (Complex.exp (Complex.I * θ) - 1) by
      rw [Complex.exp_add]; ring]
    exact (Complex.norm_exp_sub_one_le (hw.trans (by linarith))).trans
      (by linarith [hw, hθ_le.trans (min_le_right _ _)])
  have hB : ∃ C > 0, ∃ η ∈ Set.Ioo (0 : ℝ) (2 / 3), ∃ M > 0, ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ z : ℂ, r₀ ≤ ‖z‖ → ‖z‖ < 1 → ‖Complex.exp z‖ ≤ M * Real.exp (C / (1 - ‖z‖) ^ η) := by
    refine ⟨1, one_pos, 1 / 3, ⟨by norm_num, by norm_num⟩, Real.exp 1, Real.exp_pos 1,
      1 / 2, ⟨by norm_num, by norm_num⟩, fun z _ hz1 ↦ ?_⟩
    have h1 : ‖Complex.exp z‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz1.le)
    have h2 : 1 ≤ Real.exp (1 / (1 - ‖z‖) ^ (1 / 3 : ℝ)) :=
      Real.one_le_exp (by positivity [sub_pos.mpr hz1])
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hne : Complex.exp 0 ≠ Complex.exp 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [Complex.exp_zero, Complex.one_re, ← Complex.ofReal_one, ← Complex.ofReal_exp,
      Complex.ofReal_re] at hre; linarith [Real.add_one_lt_exp one_ne_zero]
  exact ⟨hne, hβ, hd, analyticOnNhd_cexp, hA, hB,
    proposition1_mutafchiev2018 hβ hd analyticOnNhd_cexp hA hB⟩

end

end Papers.arxiv_2003_11577
