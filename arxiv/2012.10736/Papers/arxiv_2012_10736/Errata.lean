module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongliang Zhang, Boya Di, Zhu Han, H.
   Vincent Poor, Lingyang Song, "Reconfigurable Intelligent Surface assisted Multi-user
   Communications: How Many Reflective Elements Do We Need?", arXiv:2012.10736 (v1),
   https://arxiv.org/abs/2012.10736. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10736.SystemModel
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Statement Discrepancies and Counterexamples for `arXiv:2012.10736v1`

Formalizes concrete counterexamples under all standing positivity and domain assumptions for three
statement discrepancies in `RIS_Letter_r1.tex`:

1. `erratum_radial_integral_factor_of_two`: In Proposition `\ref{pro_channel}` (line 200) and
   Appendix B Eq. (29) (line 394), evaluating the improper radial aperture integral yields
   $\frac{A z_0^3 \lambda^2}{5\pi^2(z_0 + z_k)^5}$ (`asymptoticChannelGainLimit`), whereas the
   compiled text includes an extraneous factor of $2$.
2. `erratum_path_loss_reciprocal_convention`: Section II.B (line 115) defines $\beta_n^k$ as the
   free-space path-loss ratio `elementPathLossRatio`, whereas Appendix B Eq. (27) (line 379) and
   the subsequent capacity and rate formulas define $\beta_n^k$ as its reciprocal
   `elementChannelGain`.
3. `erratum_product_inequality_constant`: Section IV.B Eq. (21) (line 284) replaces the additive
   constant $1$ inside each factor by $K$ when exponentiating $\hat{\epsilon} \ge \eta$, breaking
   equivalence with $\hat{\epsilon} \ge \eta$ whenever $K \ge 2$.
-/

namespace Papers.arxiv_2012_10736

open MeasureTheory Filter Set
open scoped Topology

public section

private lemma radial_antideriv_hasDerivAt (ρ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(1 / 5 : ℝ) * (x ^ 2 + 1) ^ (-(5 : ℝ) / 2))
      (ρ / (ρ ^ 2 + 1) ^ ((7 : ℝ) / 2)) ρ := by
  have hbase : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * ρ) ρ := by
    simpa [sq, two_mul] using ((hasDerivAt_id ρ).mul (hasDerivAt_id ρ)).add_const (1 : ℝ)
  have hpos : 0 < ρ ^ 2 + 1 := by positivity
  have hrpow :
      HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 1) ^ (-(5 : ℝ) / 2))
        (2 * ρ * (-(5 : ℝ) / 2) * (ρ ^ 2 + 1) ^ (-(5 : ℝ) / 2 - 1)) ρ :=
    hbase.rpow_const (p := -(5 : ℝ) / 2) (Or.inl hpos.ne')
  convert hrpow.const_mul (-(1 / 5 : ℝ)) using 1
  have hexp : -(5 : ℝ) / 2 - 1 = -((7 : ℝ) / 2) := by norm_num
  rw [hexp, Real.rpow_neg hpos.le, div_eq_mul_inv]
  ring

private lemma radial_antideriv_tendsto_zero :
    Tendsto (fun ρ : ℝ ↦ -(1 / 5 : ℝ) * (ρ ^ 2 + 1) ^ (-(5 : ℝ) / 2)) atTop (𝓝 0) := by
  have hquad : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 + 1) atTop atTop :=
    Filter.Tendsto.atTop_add (tendsto_pow_atTop (by norm_num : 2 ≠ 0)) tendsto_const_nhds
  have hpow : Tendsto (fun ρ : ℝ ↦ (ρ ^ 2 + 1) ^ (-(5 : ℝ) / 2)) atTop (𝓝 0) := by
    have hneg : -(5 : ℝ) / 2 = -((5 : ℝ) / 2) := by norm_num
    rw [hneg]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).comp hquad
  simpa using hpow.const_mul (-(1 / 5 : ℝ))

private lemma radial_integral_unit_eq_one_fifth :
    ∫ ρ in Set.Ioi (0 : ℝ), ρ / (ρ ^ 2 + 1) ^ ((7 : ℝ) / 2) = 1 / 5 := by
  have hnonneg : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 ≤ ρ / (ρ ^ 2 + 1) ^ ((7 : ℝ) / 2) := by
    intro ρ hρ
    have hρ0 : 0 ≤ ρ := le_of_lt hρ
    have hden : 0 ≤ (ρ ^ 2 + 1) ^ ((7 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    exact div_nonneg hρ0 hden
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun ρ _ ↦ radial_antideriv_hasDerivAt ρ) hnonneg radial_antideriv_tendsto_zero]
  norm_num

/-- **Discrepancy 1 (Proposition `\ref{pro_channel}` / Appendix B Eq. (29))**:
For positive parameters $A = 1, z_0 = 1, z_k = 1, \lambda = 1$, the improper radial aperture
integral
$\frac{A z_0^3 \lambda^2}{32\pi^2} \int_0^\infty \frac{\rho}{(\rho^2 + (z_0 + z_k)^2/4)^{7/2}}
\, d\rho$
evaluates to $\frac{1}{160\pi^2}$ (`asymptoticChannelGainLimit A z₀ zₖ lam`), rather than the
paper's Eq. (29) expression $\frac{2 A z_0^3 \lambda^2}{5\pi^2(z_0 + z_k)^5} =
\frac{2}{160\pi^2}$. -/
theorem erratum_radial_integral_factor_of_two :
    let A : ℝ := 1
    let z₀ : ℝ := 1
    let zₖ : ℝ := 1
    let lam : ℝ := 1
    (0 < A ∧ 0 < z₀ ∧ 0 < zₖ ∧ 0 < lam) ∧
    (A * z₀ ^ 3 * lam ^ 2 / (32 * Real.pi ^ 2)) *
      ∫ ρ in Set.Ioi (0 : ℝ), ρ / (ρ ^ 2 + (z₀ + zₖ) ^ 2 / 4) ^ ((7 : ℝ) / 2) =
        1 / (160 * Real.pi ^ 2) ∧
    (A * z₀ ^ 3 * lam ^ 2 / (32 * Real.pi ^ 2)) *
      ∫ ρ in Set.Ioi (0 : ℝ), ρ / (ρ ^ 2 + (z₀ + zₖ) ^ 2 / 4) ^ ((7 : ℝ) / 2) =
        asymptoticChannelGainLimit A z₀ zₖ lam ∧
    2 * A * z₀ ^ 3 * lam ^ 2 / (5 * Real.pi ^ 2 * (z₀ + zₖ) ^ 5) =
      2 / (160 * Real.pi ^ 2) ∧
    (A * z₀ ^ 3 * lam ^ 2 / (32 * Real.pi ^ 2)) *
      ∫ ρ in Set.Ioi (0 : ℝ), ρ / (ρ ^ 2 + (z₀ + zₖ) ^ 2 / 4) ^ ((7 : ℝ) / 2) ≠
        2 * A * z₀ ^ 3 * lam ^ 2 / (5 * Real.pi ^ 2 * (z₀ + zₖ) ^ 5) := by
  dsimp only
  have hpos : (0 : ℝ) < 1 := zero_lt_one
  have hint_simp :
      ∫ ρ in Set.Ioi (0 : ℝ), ρ / (ρ ^ 2 + ((1 : ℝ) + 1) ^ 2 / 4) ^ ((7 : ℝ) / 2) = 1 / 5 := by
    have hcongr :
        (fun ρ : ℝ ↦ ρ / (ρ ^ 2 + ((1 : ℝ) + 1) ^ 2 / 4) ^ ((7 : ℝ) / 2)) =
          fun ρ : ℝ ↦ ρ / (ρ ^ 2 + 1) ^ ((7 : ℝ) / 2) := by
      ext ρ
      norm_num
    rw [hcongr, radial_integral_unit_eq_one_fifth]
  have hval :
      ((1 : ℝ) * 1 ^ 3 * 1 ^ 2 / (32 * Real.pi ^ 2)) *
        ∫ ρ in Set.Ioi (0 : ℝ), ρ / (ρ ^ 2 + ((1 : ℝ) + 1) ^ 2 / 4) ^ ((7 : ℝ) / 2) =
          1 / (160 * Real.pi ^ 2) := by
    rw [hint_simp]
    ring
  have hasymp :
      asymptoticChannelGainLimit 1 1 1 1 = 1 / (160 * Real.pi ^ 2) := by
    rw [asymptoticChannelGainLimit_def]
    ring
  have hpaper :
      2 * (1 : ℝ) * 1 ^ 3 * 1 ^ 2 / (5 * Real.pi ^ 2 * ((1 : ℝ) + 1) ^ 5) =
        2 / (160 * Real.pi ^ 2) := by
    ring
  have hpi_sq : 160 * Real.pi ^ 2 ≠ 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    positivity
  refine ⟨⟨hpos, hpos, hpos, hpos⟩, hval, hval.trans hasymp.symm, hpaper, ?_⟩
  rw [hval, hpaper]
  intro heq
  have h12 : (1 : ℝ) = 2 := by
    have hmul := congrArg (fun x : ℝ ↦ x * (160 * Real.pi ^ 2)) heq
    field_simp [hpi_sq] at hmul
    linarith
  norm_num at h12

/-- **Discrepancy 2 (Section II.B line 115 vs. Appendix B Eq. (27) line 379)**:
For positive geometry parameters $A = 1, a = 1/50, b = 1/50, z_0 = 25, z_k = 25, \lambda = 1/20,
x_0 = 50, x = 0, y = 0$ with $l = \sqrt{(x + x_0)^2 + y^2 + z_0^2}$ and
$d = \sqrt{(x - x_0)^2 + y^2 + z_k^2}$, the Section II.B path-loss ratio
`elementPathLossRatio A a b lam l d (z₀ / l)` and the Appendix B Eq. (27) channel gain
`elementChannelGain A a b z₀ lam x₀ zₖ x y` satisfy `ratio * gain = 1` and `ratio ≠ gain`. -/
theorem erratum_path_loss_reciprocal_convention :
    let A : ℝ := 1
    let a : ℝ := 1 / 50
    let b : ℝ := 1 / 50
    let z₀ : ℝ := 25
    let zₖ : ℝ := 25
    let lam : ℝ := 1 / 20
    let x₀ : ℝ := 50
    let x : ℝ := 0
    let y : ℝ := 0
    let l : ℝ := Real.sqrt (bsToElementDistSq x₀ z₀ x y)
    let d : ℝ := Real.sqrt (elementToUserDistSq x₀ zₖ x y)
    (0 < A ∧ 0 < a ∧ 0 < b ∧ 0 < z₀ ∧ 0 < zₖ ∧ 0 < lam ∧ 0 < l ∧ 0 < d) ∧
    elementPathLossRatio A a b lam l d (z₀ / l) *
      elementChannelGain A a b z₀ lam x₀ zₖ x y = 1 ∧
    elementPathLossRatio A a b lam l d (z₀ / l) ≠
      elementChannelGain A a b z₀ lam x₀ zₖ x y := by
  dsimp only
  have hl_sq_val : bsToElementDistSq 50 25 0 0 = 3125 := by
    rw [bsToElementDistSq_def]
    norm_num
  have hd_sq_val : elementToUserDistSq 50 25 0 0 = 3125 := by
    rw [elementToUserDistSq_def]
    norm_num
  have hl_pos : 0 < Real.sqrt (bsToElementDistSq 50 25 0 0) :=
    Real.sqrt_pos.mpr (by rw [hl_sq_val]; norm_num)
  have hd_pos : 0 < Real.sqrt (elementToUserDistSq 50 25 0 0) :=
    Real.sqrt_pos.mpr (by rw [hd_sq_val]; norm_num)
  have hl_sq : (Real.sqrt (bsToElementDistSq 50 25 0 0)) ^ 2 = bsToElementDistSq 50 25 0 0 :=
    Real.sq_sqrt (by rw [hl_sq_val]; norm_num)
  have hd_sq : (Real.sqrt (elementToUserDistSq 50 25 0 0)) ^ 2 = elementToUserDistSq 50 25 0 0 :=
    Real.sq_sqrt (by rw [hd_sq_val]; norm_num)
  have hprod :
      elementPathLossRatio 1 (1 / 50) (1 / 50) (1 / 20)
        (Real.sqrt (bsToElementDistSq 50 25 0 0))
        (Real.sqrt (elementToUserDistSq 50 25 0 0))
        (25 / Real.sqrt (bsToElementDistSq 50 25 0 0)) *
      elementChannelGain 1 (1 / 50) (1 / 50) 25 (1 / 20) 50 25 0 0 = 1 :=
    elementPathLossRatio_mul_elementChannelGain_eq_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl_pos hl_sq hd_sq
  have hgain_pos : 0 < elementChannelGain 1 (1 / 50) (1 / 50) 25 (1 / 20) 50 25 0 0 := by
    rw [elementChannelGain_def, hd_sq_val, hl_sq_val]
    have hpow : (0 : ℝ) < (3125 : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hgain_lt_one : elementChannelGain 1 (1 / 50) (1 / 50) 25 (1 / 20) 50 25 0 0 < 1 := by
    rw [elementChannelGain_def, hd_sq_val, hl_sq_val]
    have hpi3 : (8 : ℝ) ≤ Real.pi ^ 3 := by
      have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      nlinarith [sq_nonneg Real.pi]
    have hpow1 : (1 : ℝ) ≤ (3125 : ℝ) ^ ((5 : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hden_gt :
        (1 : ℝ) < 64 * Real.pi ^ 3 * 3125 * (3125 : ℝ) ^ ((5 : ℝ) / 2) := by
      nlinarith
    have hnum_eq :
        (1 : ℝ) * (1 / 50) * (1 / 50) * 25 ^ 3 * (1 / 20) ^ 2 = 1 / 64 := by
      norm_num
    rw [hnum_eq, div_lt_one (by linarith)]
    linarith
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, hl_pos, hd_pos⟩, hprod, ?_⟩
  intro heq
  rw [heq] at hprod
  nlinarith

/-- **Discrepancy 3 (Section IV.B Eq. (21) line 284)**:
For $K = 2$, $\eta = 1/2$, uniform $\Lambda_k = 1/2$, $P = 2$, $\sigma^2 = 1$, $\Gamma = 1$,
$\bar{\beta}^k = 1$, $\beta_\infty^k = 1$, and $\mu = 2$, clearing denominators in
$\hat{\epsilon} \ge \eta$ requires an additive constant $1$ rather than $K$ inside each factor:
(a) at $N = 1$, $\hat{\epsilon} \ge \eta$ holds while the Eq. (21) product equals $9/4 \ne 1$;
(b) at $N = 0$, $\hat{\epsilon} < \eta$ holds ($0 < 1/2$) while the Eq. (21) product equals
$1 \ge 1$, showing Eq. (21) fails to be equivalent to $\hat{\epsilon} \ge \eta$. -/
theorem erratum_product_inequality_constant :
    let K : ℕ := 2
    let η : ℝ := 1 / 2
    let Λ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let P : ℝ := 2
    let σSq : ℝ := 1
    let Γ : ℝ := 1
    let βbar : Fin 2 → ℝ := fun _ ↦ 1
    let βinf : Fin 2 → ℝ := fun _ ↦ 1
    let μ : ℝ := 2
    (0 < K ∧ 0 < η ∧ η < 1 ∧ (∀ k, 0 < Λ k) ∧ (∑ k : Fin 2, Λ k = 1) ∧
      0 < P ∧ 0 < σSq ∧ 0 < Γ ∧ (∀ k, 0 < βbar k) ∧ (∀ k, 0 < βinf k) ∧ 1 < μ) ∧
    (η ≤ rateToCapacityRatioLowerBound P σSq Γ 1 Λ βbar βinf μ ∧
      (∏ k : Fin 2,
        ((K : ℝ) + (P / σSq) * Λ k * Γ ^ 2 * βbar k * (1 : ℝ) * (μ - 1)) /
          ((K : ℝ) + (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η) = 9 / 4 ∧
      (∏ k : Fin 2,
        ((K : ℝ) + (P / σSq) * Λ k * Γ ^ 2 * βbar k * (1 : ℝ) * (μ - 1)) /
          ((K : ℝ) + (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η) ≠ 1) ∧
    (rateToCapacityRatioLowerBound P σSq Γ 0 Λ βbar βinf μ < η ∧
      (∏ k : Fin 2,
        ((K : ℝ) + (P / σSq) * Λ k * Γ ^ 2 * βbar k * (0 : ℝ) * (μ - 1)) /
          ((K : ℝ) + (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η) = 1 ∧
      1 ≤ ∏ k : Fin 2,
        ((K : ℝ) + (P / σSq) * Λ k * Γ ^ 2 * βbar k * (0 : ℝ) * (μ - 1)) /
          ((K : ℝ) + (P / σSq) * Λ k * Γ ^ 2 * μ * βinf k) ^ η) := by
  dsimp only
  have hfour_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog3_pos : 0 < Real.logb 2 3 :=
    Real.logb_pos (by norm_num) (by norm_num)
  have hlog3_le_two : Real.logb 2 3 ≤ 2 := by
    calc
      Real.logb 2 3 ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
        (Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
      _ = 2 := by
        rw [Real.logb_pow]
        simp
  have hbound1 :
      (1 / 2 : ℝ) ≤
        rateToCapacityRatioLowerBound 2 1 1 1 (fun _ : Fin 2 ↦ 1 / 2)
          (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) 2 := by
    rw [rateToCapacityRatioLowerBound_def, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [hlog2]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hprod1 :
      (∏ _k : Fin 2,
        (((2 : ℕ) : ℝ) + 2 / 1 * (1 / 2) * 1 ^ 2 * 1 * 1 * (2 - 1)) /
          (((2 : ℕ) : ℝ) + 2 / 1 * (1 / 2) * 1 ^ 2 * 2 * 1) ^ (1 / 2 : ℝ)) = 9 / 4 := by
    rw [Fin.prod_univ_two]
    norm_num [hfour_half]
  have hbound0 :
      rateToCapacityRatioLowerBound 2 1 1 0 (fun _ : Fin 2 ↦ 1 / 2)
        (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) 2 < 1 / 2 := by
    rw [rateToCapacityRatioLowerBound_def, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hprod0 :
      (∏ _k : Fin 2,
        (((2 : ℕ) : ℝ) + 2 / 1 * (1 / 2) * 1 ^ 2 * 1 * 0 * (2 - 1)) /
          (((2 : ℕ) : ℝ) + 2 / 1 * (1 / 2) * 1 ^ 2 * 2 * 1) ^ (1 / 2 : ℝ)) = 1 := by
    rw [Fin.prod_univ_two]
    norm_num [hfour_half]
  refine ⟨?_, ⟨hbound1, hprod1, by rw [hprod1]; norm_num⟩,
    ⟨hbound0, hprod0, by rw [hprod0]⟩⟩
  refine ⟨by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num⟩
  rw [Fin.sum_univ_two]
  norm_num

end

end Papers.arxiv_2012_10736
