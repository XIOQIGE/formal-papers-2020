module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel L. Schiff, "The Arithmetic Fourier
   Transform", arXiv:2012.06963, https://arxiv.org/abs/2012.06963v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.RadialLipschitz
public import Papers.arxiv_2012_06963.AnalyticHardyAFT
public import Papers.arxiv_2012_06963.MoebiusInversion
public import Papers.arxiv_2012_06963.Sampling

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Hardy Space $H^1$ Finite-AFT Truncation Error Bounds (Corollary 3)

This module formalizes the complex trapezoidal sampling bound and the Section 6 Corollary 3
finite-AFT truncation bounds of Joel L. Schiff, "The Arithmetic Fourier Transform"
(`main.tex`, lines 561–585, `arXiv:2012.06963`), in Lean with
standard Lean axioms:

1. **Complex trapezoidal sampling bound**: proves the sharp $C / (12 m^2)$ sampling error bound
   for complex-valued $1$-periodic functions with $C$-Lipschitz derivative
   (`proposition1_samplingAvgC_error_sharp`).
2. **Hardy $H^1$ finite-AFT error bounds**: proves the telescoping tail estimate
   `tsum_inv_sq_tail_le` and deduces the sharp `C / (12 n^2 N)` bound
   (`corollary3_hardy_one_aft_error_sharp`), the `C / (n^2 N)` bound
   (`corollary3_hardy_one_aft_error`), and the `2π`-periodic angular unit-circle `C / (n^2 N)`
   bound via Parseval's identity on finite differences of `deriv G`
   (`corollary3_hardy_one_aft_error_angular`).

## Main declarations

- `Papers.arxiv_2012_06963.proposition1_samplingAvgC_error_sharp`
- `Papers.arxiv_2012_06963.tsum_inv_sq_tail_le`
- `Papers.arxiv_2012_06963.corollary3_hardy_one_aft_error_sharp`
- `Papers.arxiv_2012_06963.corollary3_hardy_one_aft_error`
- `Papers.arxiv_2012_06963.corollary3_hardy_one_aft_error_angular`

## Source correspondence

- `main.tex` (`arXiv:2012.06963`):
  - Section 6, Corollary 3 (lines 561–585): `proposition1_samplingAvgC_error_sharp`,
    `corollary3_hardy_one_aft_error_sharp`, `corollary3_hardy_one_aft_error`,
    `corollary3_hardy_one_aft_error_angular`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06963

open Complex Filter Finset MeasureTheory Metric Real Set Topology PolydiscHardyCore
open scoped ArithmeticFunction.Moebius ENNReal NNReal

/-- Local `Fact (1 ≤ (1 : ℝ))` instance for `Complex.DiskHardySpace 1` inside this module. -/
local instance instFactOneLeOneRealError : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

private lemma lipschitzWith_of_norm_deriv_sub_le {F : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|) :
    LipschitzWith (Real.toNNReal C) (deriv F) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro t₁ t₂
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal C hC]
  exact hLip t₁ t₂

private lemma fourierCoeff_periodic_lift_eq_intervalIntegral' {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (k : ℤ) :
    fourierCoeff (hper.lift : AddCircle (1 : ℝ) → ℂ) k =
      ∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) * F t := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [fourierCoeff_eq_intervalIntegral _ k 0]
  simp only [zero_add, one_div, inv_one, one_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Function.Periodic.lift_coe, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 2
  push_cast
  ring

private lemma tendsto_finset_sum' {ι α β : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {l : Filter β} (s : Finset ι) {f : ι → β → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma complex_trapezoidal_interval_error_le {F : ℝ → ℂ}
    (hF : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ x y : ℝ, ‖deriv F x - deriv F y‖ ≤ C * |x - y|) {a b : ℝ} (hab : a ≤ b) :
    ‖(∫ t in a..b, F t) - (((b - a) / 2 : ℝ) : ℂ) * (F a + F b)‖ ≤ C * (b - a) ^ 3 / 12 := by
  have hcont_dF : Continuous (deriv F) := (lipschitzWith_of_norm_deriv_sub_le hC hLip).continuous
  let mid : ℝ := (a + b) / 2
  let v : ℝ → ℂ := fun t ↦ ((t - mid : ℝ) : ℂ)
  have hv_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt v 1 t := fun t _ ↦ by
    have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    exact (hof.sub_const (mid : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [v])
  have hF_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (deriv F t) t := fun t _ ↦
    (hF t).hasDerivAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hv_deriv hF_deriv (continuousOn_const.intervalIntegrable) (hcont_dF.intervalIntegrable a b)
  have hbdry : v b * F b - v a * F a = (((b - a) / 2 : ℝ) : ℂ) * (F a + F b) := by
    dsimp only [v, mid]
    push_cast
    ring
  have h_lin_zero : ∫ t in a..b, v t = 0 := by
    have hderiv_sq : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ ↦ (s - mid) ^ 2 / 2) (t - mid) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s - mid) 1 t := (hasDerivAt_id t).sub_const mid
        exact ((h1.pow 2).div_const 2).congr_deriv (by norm_num)
    have hR : ∫ t in a..b, (t - mid) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq
        ((continuous_id.sub continuous_const).intervalIntegrable a b)]
      dsimp only [mid]
      ring
    dsimp only [v]
    rw [intervalIntegral.integral_ofReal, hR, Complex.ofReal_zero]
  have hint_err :
      (∫ t in a..b, F t) - (((b - a) / 2 : ℝ) : ℂ) * (F a + F b) =
        - ∫ t in a..b, v t * (deriv F t - deriv F mid) := by
    have hsub :
        ∫ t in a..b, v t * (deriv F t - deriv F mid) =
          ∫ t in a..b, v t * deriv F t := by
      have h1 : IntervalIntegrable (fun t ↦ v t * deriv F t) volume a b :=
        ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul
          hcont_dF).intervalIntegrable a b
      have h2 : IntervalIntegrable (fun t ↦ v t * deriv F mid) volume a b :=
        ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul
          continuous_const).intervalIntegrable a b
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const, h_lin_zero,
        zero_mul, sub_zero]
    rw [hsub]
    simp only [one_mul] at hibp
    rw [hbdry] at hibp
    rw [hibp]
    ring
  have hsq_int : ∫ t in a..b, (t - mid) ^ 2 = (b - a) ^ 3 / 12 := by
    have hderiv_cube :
        ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ ↦ (s - mid) ^ 3 / 3) ((t - mid) ^ 2) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s - mid) 1 t := (hasDerivAt_id t).sub_const mid
        exact ((h1.pow 3).div_const 3).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_cube
      (((continuous_id.sub continuous_const).pow 2).intervalIntegrable a b)]
    dsimp only [mid]
    ring
  rw [hint_err, norm_neg]
  have hnorm :
      ‖∫ t in a..b, v t * (deriv F t - deriv F mid)‖ ≤
        ∫ t in a..b, ‖v t * (deriv F t - deriv F mid)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have hpt : ∀ t ∈ Set.Icc a b, ‖v t * (deriv F t - deriv F mid)‖ ≤ C * (t - mid) ^ 2 :=
    fun t _ ↦ by
      dsimp only [v]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        |t - mid| * ‖deriv F t - deriv F mid‖ ≤ |t - mid| * (C * |t - mid|) :=
          mul_le_mul_of_nonneg_left (hLip t mid) (abs_nonneg _)
        _ = C * (t - mid) ^ 2 := by rw [← sq_abs]; ring
  have hmono :
      ∫ t in a..b, ‖v t * (deriv F t - deriv F mid)‖ ≤ ∫ t in a..b, C * (t - mid) ^ 2 := by
    refine intervalIntegral.integral_mono_on hab ?_ ?_ hpt
    · exact (((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul
        (hcont_dF.sub continuous_const)).norm).intervalIntegrable a b
    · exact (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable
        a b
  calc
    ‖∫ t in a..b, v t * (deriv F t - deriv F mid)‖
      ≤ ∫ t in a..b, ‖v t * (deriv F t - deriv F mid)‖ := hnorm
    _ ≤ ∫ t in a..b, C * (t - mid) ^ 2 := hmono
    _ = C * ∫ t in a..b, (t - mid) ^ 2 := intervalIntegral.integral_const_mul _ _
    _ = C * (b - a) ^ 3 / 12 := by rw [hsq_int]; ring

/-- Complex-valued Proposition 1 (sharp trapezoidal sampling error bound): if `F : ℝ → ℂ` is
`1`-periodic, differentiable, and `deriv F` is `C`-Lipschitz (`0 ≤ C`), then
`‖(∫ t in 0..1, F t) - samplingAvgC F m x‖ ≤ C / (12 * m^2)` for all `m ≥ 1` and `x : ℝ`. -/
theorem proposition1_samplingAvgC_error_sharp {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hF : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ‖(∫ t in (0 : ℝ)..1, F t) - samplingAvgC F m x‖ ≤ C / (12 * (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let pt : ℕ → ℝ := fun j ↦ x + (j : ℝ) / (m : ℝ)
  have hint_shift : ∫ t in (0 : ℝ)..1, F t = ∫ t in pt 0..pt m, F t := by
    have hpt0 : pt 0 = x := by simp [pt]
    have hptm : pt m = x + 1 := by dsimp only [pt]; rw [div_self hm_pos.ne']
    rw [hpt0, hptm]
    exact ((hper.intervalIntegral_add_eq x 0).trans (by simp)).symm
  have hint_split : ∑ j ∈ Finset.range m, ∫ t in pt j..pt (j + 1), F t = ∫ t in pt 0..pt m, F t :=
    intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
      hF.continuous.intervalIntegrable (pt j) (pt (j + 1))
  have hsamp_trap :
      ∑ j ∈ Finset.range m, (((pt (j + 1) - pt j) / 2 : ℝ) : ℂ) * (F (pt j) + F (pt (j + 1))) =
        samplingAvgC F m x := by
    have hstep (j : ℕ) : pt (j + 1) - pt j = (m : ℝ)⁻¹ := by
      dsimp only [pt]; push_cast; field_simp [hm_pos.ne']; ring
    simp_rw [hstep, ← Finset.mul_sum]
    have hsum_pair :
        ∑ j ∈ Finset.range m, (F (pt j) + F (pt (j + 1))) =
          ∑ j ∈ Finset.range m, F (pt j) + ∑ j ∈ Finset.range m, F (pt (j + 1)) :=
      Finset.sum_add_distrib
    have hsum_shift : ∑ j ∈ Finset.range m, F (pt (j + 1)) = ∑ j ∈ Finset.Icc 1 m, F (pt j) :=
      sum_range_succ_eq_sum_Icc (fun j ↦ F (pt j)) m
    have hsum_range : ∑ j ∈ Finset.range m, F (pt j) = ∑ j ∈ Finset.Icc 1 m, F (pt j) := by
      have h1 : samplingAvgC F m x = (m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, F (pt j) := rfl
      have h2 := samplingAvgC_eq_range hper m x
      rw [h1] at h2
      have hm_ne_c : (m : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      exact (mul_left_cancel₀ hm_ne_c h2).symm
    rw [hsum_pair, hsum_shift, hsum_range, samplingAvgC_def]
    dsimp only [pt]
    push_cast
    ring
  rw [hint_shift, ← hint_split, ← hsamp_trap, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ j ∈ Finset.range m,
        ‖(∫ t in pt j..pt (j + 1), F t) -
          (((pt (j + 1) - pt j) / 2 : ℝ) : ℂ) * (F (pt j) + F (pt (j + 1)))‖
      ≤ ∑ j ∈ Finset.range m, C * (pt (j + 1) - pt j) ^ 3 / 12 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle : pt j ≤ pt (j + 1) := by dsimp only [pt]; gcongr; linarith
        exact complex_trapezoidal_interval_error_le hF hC hLip hle
    _ = ∑ _j ∈ Finset.range m, C * ((m : ℝ)⁻¹) ^ 3 / 12 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hstep : pt (j + 1) - pt j = (m : ℝ)⁻¹ := by
          dsimp only [pt]; push_cast; field_simp [hm_pos.ne']; ring
        rw [hstep]
    _ = C / (12 * (m : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hm_pos.ne']

/-- Telescoping tail bound `∑_{j=0}^∞ 1 / (j + N + 1)^2 ≤ 1 / N` for `N ≥ 1`. -/
theorem tsum_inv_sq_tail_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' j : ℕ, (((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let tele : ℕ → ℝ := fun j ↦ 1 / ((j + N : ℕ) : ℝ) - 1 / ((j + 1 + N : ℕ) : ℝ)
  have htele_hasSum : HasSum tele (1 / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hsum_eq : ∀ M : ℕ, ∑ j ∈ Finset.range M, tele j =
          1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [tele]
          push_cast
          ring
      simp_rw [hsum_eq]
      have htend_inv : Tendsto (fun M : ℕ ↦ 1 / ((M + N : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun M : ℕ ↦ ((M + N : ℕ) : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
        have h2 : Tendsto (fun M : ℕ ↦ (((M + N : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp h1
        simpa only [one_div] using h2
      simpa only [sub_zero] using tendsto_const_nhds.sub htend_inv
    · have hp2 : Summable (fun j : ℕ ↦ (((j + N : ℕ) : ℝ) ^ 2)⁻¹) := by
        have h0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
          simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two
        exact (summable_nat_add_iff N).mpr h0
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hp2
      dsimp only [tele]
      have ha : (0 : ℝ) < ((j + N : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((j + 1 + N : ℕ) : ℝ) := by positivity
      have hdiff : 1 / ((j + N : ℕ) : ℝ) - 1 / ((j + 1 + N : ℕ) : ℝ) =
          1 / (((j + N : ℕ) : ℝ) * ((j + 1 + N : ℕ) : ℝ)) := by
        rw [div_sub_div _ _ ha.ne' hb.ne']
        push_cast
        ring
      rw [hdiff, Real.norm_of_nonneg (by positivity), one_div]
      refine inv_anti₀ (by positivity) ?_
      push_cast
      nlinarith
  have hterm_le : ∀ j : ℕ, (((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ tele j := fun j ↦ by
    dsimp only [tele]
    have ha : (0 : ℝ) < ((j + N : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) < ((j + 1 + N : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ ha.ne' hb.ne']
    have hnum : (1 : ℝ) * ((j + 1 + N : ℕ) : ℝ) - ((j + N : ℕ) : ℝ) * 1 = 1 := by
      push_cast; ring
    rw [hnum, one_div]
    refine inv_anti₀ (mul_pos ha hb) ?_
    push_cast
    nlinarith
  have hp_tail : Summable (fun j : ℕ ↦ (((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (N + 1)).mpr h0
  exact (hp_tail.tsum_le_tsum hterm_le htele_hasSum.summable).trans_eq htele_hasSum.tsum_eq

private lemma hasSum_pnat_iff_nat {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (g : ℕ → α) (L : α) :
    HasSum (fun j : ℕ ↦ g (j + 1)) L ↔ HasSum (fun k : ℕ+ ↦ g (k : ℕ)) L := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun j ↦ ⟨j + 1, Nat.succ_pos j⟩
      invFun := fun k ↦ (k : ℕ) - 1
      left_inv := fun j ↦ by simp
      right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel (Nat.succ_le_of_lt k.2)) }
  exact ⟨fun h ↦ (Equiv.hasSum_iff e).mp (h.congr_fun fun _ ↦ rfl),
    fun h ↦ ((Equiv.hasSum_iff e).mpr h).congr_fun fun _ ↦ rfl⟩

/-- **Corollary 3 (sharp `C / (12 n^2 N)` truncation error bound, lines 565–581 of `main.tex`)**:
for `f : Complex.DiskHardySpace 1` with `1`-periodic differentiable boundary trace `F` whose
derivative is `C`-Lipschitz (`0 ≤ C`) and zero mean, the `N`-term finite AFT error is at most
`C / (12 * n^2 * N)` for all `n : ℕ+` and `N ≥ 1`. -/
theorem corollary3_hardy_one_aft_error_sharp {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift)
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0)
    (n : ℕ+) {N : ℕ} (hN : 1 ≤ N) :
    ‖Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f -
        ∑ k ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius k : ℂ) / ((k : ℂ) * ((n : ℕ) : ℂ))) *
            ∑ m ∈ Finset.Icc 1 (k * (n : ℕ)),
              F ((m : ℝ) / ((k : ℝ) * ((n : ℕ) : ℝ)))‖ ≤
      C / (12 * (n : ℝ) ^ 2 * (N : ℝ)) := by
  let g : ℕ → ℂ := fun k ↦
    ((ArithmeticFunction.moebius k : ℂ) / ((k : ℂ) * ((n : ℕ) : ℂ))) *
      ∑ m ∈ Finset.Icc 1 (k * (n : ℕ)),
        F ((m : ℝ) / ((k : ℝ) * ((n : ℕ) : ℝ)))
  have hthm6 := theorem6_hardy_one_aft hper hdiff hC hLip hb hzero n
  have hsum_nat : HasSum (fun j : ℕ ↦ g (j + 1))
      (Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f) :=
    (hasSum_pnat_iff_nat g _).mpr hthm6
  have hrem_eq :
      Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f - ∑ k ∈ Finset.Icc 1 N, g k =
        ∑' j : ℕ, g (j + N + 1) := by
    have hsplit := hsum_nat.summable.sum_add_tsum_nat_add N
    rw [hsum_nat.tsum_eq, sum_range_succ_eq_sum_Icc g N] at hsplit
    have hshift : (∑' j : ℕ, g (j + N + 1)) = ∑' j : ℕ, g ((j + N) + 1) :=
      tsum_congr fun j ↦ by rw [Nat.add_assoc]
    rw [hshift]
    linear_combination -hsplit
  have hint_zero : ∫ t in (0 : ℝ)..1, F t = 0 :=
    (taylorCoeffCLM_zero_eq_zero_iff_integral_eq_zero hper hb).mp hzero
  have hg_bd : ∀ k : ℕ, 1 ≤ k → ‖g k‖ ≤ (C / (12 * (n : ℝ) ^ 2)) * (((k : ℝ) ^ 2)⁻¹) := by
    intro k hk
    have hkn : 1 ≤ k * (n : ℕ) := Nat.mul_pos hk n.2
    have hprop := proposition1_samplingAvgC_error_sharp hper hdiff hC hLip hkn 0
    rw [hint_zero, zero_sub, norm_neg] at hprop
    have hgk_eq : g k = (ArithmeticFunction.moebius k : ℂ) * samplingAvgC F (k * (n : ℕ)) 0 := by
      dsimp only [g]
      rw [samplingAvgC_def]
      simp only [zero_add]
      push_cast
      ring
    rw [hgk_eq, norm_mul, Complex.norm_intCast]
    have hmu : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
    calc
      |(ArithmeticFunction.moebius k : ℝ)| * ‖samplingAvgC F (k * (n : ℕ)) 0‖
        ≤ 1 * (C / (12 * (((k * (n : ℕ) : ℕ) : ℝ) ^ 2))) :=
          mul_le_mul hmu hprop (norm_nonneg _) zero_le_one
      _ = (C / (12 * (n : ℝ) ^ 2)) * (((k : ℝ) ^ 2)⁻¹) := by
          push_cast
          ring
  have hmaj_tail : Summable (fun j : ℕ ↦
      (C / (12 * (n : ℝ) ^ 2)) * ((((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
    have h0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two
    exact (((summable_nat_add_iff (N + 1)).mpr h0).congr fun j ↦ by
      rw [Nat.add_assoc]).mul_left _
  have hg_tail_norm : Summable (fun j : ℕ ↦ ‖g (j + N + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ hg_bd (j + N + 1) (by omega)) hmaj_tail
  change ‖Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f - ∑ k ∈ Finset.Icc 1 N, g k‖ ≤ _
  rw [hrem_eq]
  calc
    ‖∑' j : ℕ, g (j + N + 1)‖
      ≤ ∑' j : ℕ, ‖g (j + N + 1)‖ := norm_tsum_le_tsum_norm hg_tail_norm
    _ ≤ ∑' j : ℕ, (C / (12 * (n : ℝ) ^ 2)) * ((((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
        hg_tail_norm.tsum_le_tsum (fun j ↦ hg_bd (j + N + 1) (by omega)) hmaj_tail
    _ = (C / (12 * (n : ℝ) ^ 2)) * ∑' j : ℕ, ((((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹) := tsum_mul_left
    _ ≤ (C / (12 * (n : ℝ) ^ 2)) * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (tsum_inv_sq_tail_le hN) (by positivity)
    _ = C / (12 * (n : ℝ) ^ 2 * (N : ℝ)) := by ring

/-- **Corollary 3 (`C / (n^2 N)` truncation bound as stated in lines 565–581 of `main.tex`)**:
under the hypotheses of `corollary3_hardy_one_aft_error_sharp`, the `N`-term finite AFT error is
at most `C / (n^2 * N)`. -/
theorem corollary3_hardy_one_aft_error {f : Complex.DiskHardySpace 1} {F : ℝ → ℂ}
    (hper : Function.Periodic F 1) (hdiff : Differentiable ℝ F) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ C * |t₁ - t₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hper.lift)
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0)
    (n : ℕ+) {N : ℕ} (hN : 1 ≤ N) :
    ‖Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f -
        ∑ k ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius k : ℂ) / ((k : ℂ) * ((n : ℕ) : ℂ))) *
            ∑ m ∈ Finset.Icc 1 (k * (n : ℕ)),
              F ((m : ℝ) / ((k : ℝ) * ((n : ℕ) : ℝ)))‖ ≤
      C / ((n : ℝ) ^ 2 * (N : ℝ)) := by
  refine (corollary3_hardy_one_aft_error_sharp hper hdiff hC hLip hb hzero n hN).trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact div_le_div_of_nonneg_left hC (by positivity)
    (by nlinarith [mul_pos (sq_pos_of_pos hn_pos) hN_pos])

private lemma card_divisors_filter_gt_le (m N : ℕ) (hN : 1 ≤ N) :
    (((m.divisors.filter (N < ·)).card : ℕ) : ℝ) ≤ (m : ℝ) / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hcard : (m.divisors.filter (N < ·)).card ≤ m / N := by
      calc
        (m.divisors.filter (N < ·)).card
          ≤ (Finset.Icc 1 (m / N)).card := by
            refine Finset.card_le_card_of_injOn (fun k ↦ m / k) (fun k hk ↦ ?_)
              (fun a ha b hb hab ↦ ?_)
            · rcases Finset.mem_filter.mp hk with ⟨hk_dvd, hkN⟩
              have hdvd : k ∣ m := Nat.dvd_of_mem_divisors hk_dvd
              have hk_pos : 0 < k := by omega
              exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
                ⟨Nat.div_pos (Nat.le_of_dvd hm hdvd) hk_pos, Nat.div_le_div_left hkN.le hN⟩)
            · rcases Finset.mem_filter.mp (Finset.mem_coe.mp ha) with ⟨ha_dvd, haN⟩
              rcases Finset.mem_filter.mp (Finset.mem_coe.mp hb) with ⟨hb_dvd, _⟩
              have had : a ∣ m := Nat.dvd_of_mem_divisors ha_dvd
              have hbd : b ∣ m := Nat.dvd_of_mem_divisors hb_dvd
              have ha_pos : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm had) (by omega)
              dsimp only at hab
              have hmul : a * (m / a) = b * (m / a) := by
                rw [Nat.mul_div_cancel' had, hab, Nat.mul_div_cancel' hbd]
              exact Nat.mul_right_cancel ha_pos hmul
        _ = m / N := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (Nat.cast_le.mpr hcard).trans Nat.cast_div_le

private lemma sum_Icc_pow_four_norm_taylorCoeffCLM_le {f : Complex.DiskHardySpace 1}
    {G : ℝ → ℂ} (hperG : Function.Periodic G (2 * Real.pi)) (hdiffG : Differentiable ℝ G)
    {C : ℝ} (hC : 0 ≤ C) (hLipG : ∀ θ₁ θ₂ : ℝ, ‖deriv G θ₁ - deriv G θ₂‖ ≤ C * |θ₁ - θ₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      (show Function.Periodic (fun t : ℝ ↦ G (2 * Real.pi * t)) 1 from fun t ↦ by
        dsimp only
        rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
        exact hperG _).lift)
    (M : ℕ) :
    ∑ r ∈ Finset.Icc 1 M,
      (r : ℝ) ^ 4 * ‖Complex.DiskHardySpace.taylorCoeffCLM 1 r f‖ ^ 2 ≤ C ^ 2 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let F : ℝ → ℂ := fun t ↦ G (2 * Real.pi * t)
  let dG : ℝ → ℂ := fun t ↦ deriv G (2 * Real.pi * t)
  have hperF : Function.Periodic F 1 := fun t ↦ by
    dsimp only [F]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
    exact hperG _
  have hderF : ∀ t : ℝ, HasDerivAt F ((2 * Real.pi : ℂ) * dG t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hc : HasDerivAt (fun s : ℝ ↦ G (2 * Real.pi * s)) ((2 * Real.pi : ℝ) • dG t) t :=
      (hdiffG (2 * Real.pi * t)).hasDerivAt.scomp t hlin
    exact hc.congr_deriv (by rw [Complex.real_smul]; push_cast; ring)
  have hper_dG : Function.Periodic dG 1 := by
    have hG_per : Function.Periodic (deriv G) (2 * Real.pi) := fun θ ↦ by
      rw [← deriv_comp_add_const G (2 * Real.pi), hperG.funext]
    exact fun t ↦ by
      dsimp only [dG]
      rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
      exact hG_per _
  have hlip_dG : LipschitzWith (Real.toNNReal (2 * Real.pi * C)) dG := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro t₁ t₂
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    refine (hLipG _ _).trans_eq ?_
    rw [show 2 * Real.pi * t₁ - 2 * Real.pi * t₂ = (2 * Real.pi) * (t₁ - t₂) by ring,
      abs_mul, abs_of_pos Real.two_pi_pos]
    ring
  have hcont_dG : Continuous dG := hlip_dG.continuous
  have hcont_dF : Continuous (deriv F) := by
    rw [show deriv F = fun t ↦ (2 * Real.pi : ℂ) * dG t from funext fun t ↦ (hderF t).deriv]
    exact continuous_const.mul hcont_dG
  let c : ℕ → ℂ := fun r ↦ Complex.DiskHardySpace.taylorCoeffCLM 1 r f
  have hfc_dG (r : ℕ) :
      fourierCoeff (hper_dG.lift : AddCircle (1 : ℝ) → ℂ) (r : ℤ) = Complex.I * (r : ℂ) * c r := by
    have hfc_F : fourierCoeff (hperF.lift : AddCircle (1 : ℝ) → ℂ) (r : ℤ) = c r := by
      have hcongr := fourierCoeff_congr_ae (T := 1) (by simpa only [unitCircleMeasure_def] using hb)
      exact (congrFun hcongr (r : ℤ)).symm.trans
        (Complex.DiskHardySpace.fourierCoeff_boundaryLp_nat 1 r f)
    rw [fourierCoeff_periodic_lift_eq_intervalIntegral' hper_dG (r : ℤ)]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    have hlhs :
        (∫ t in (0 : ℝ)..1,
            Complex.exp (-2 * Real.pi * Complex.I * ((r : ℤ) : ℂ) * (t : ℂ)) * dG t) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ t in (0 : ℝ)..1,
              Complex.exp (-2 * Real.pi * Complex.I * ((r : ℤ) : ℂ) * (t : ℂ)) * deriv F t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [(hderF t).deriv]
      field_simp [h2pi]
    let u : ℝ → ℂ := fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * ((r : ℤ) : ℂ) * (t : ℂ))
    let c₀ : ℂ := -2 * Real.pi * Complex.I * ((r : ℤ) : ℂ)
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (c₀ * u t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ c₀ * (s : ℂ)) c₀ t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c₀
      exact (hlin.cexp).congr_deriv (by dsimp [u, c₀]; ring)
    have hu_cont : Continuous (fun t : ℝ ↦ c₀ * u t) := by
      dsimp only [u]
      fun_prop
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun t _ ↦ (hderF t).differentiableAt.hasDerivAt)
      (hu_cont.intervalIntegrable 0 1) (hcont_dF.intervalIntegrable 0 1)
    have hbdy : u 1 * F 1 - u 0 * F 0 = 0 := by
      have hu1 : u 1 = 1 := by
        dsimp only [u]
        rw [Complex.ofReal_one, show -2 * (Real.pi : ℂ) * Complex.I * ((r : ℤ) : ℂ) * 1 =
            ((-r : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      have hu0 : u 0 = 1 := by simp [u]
      have hF1 : F 1 = F 0 := by simpa using hperF 0
      rw [hu1, hu0, hF1, sub_self]
    rw [hlhs, hibp, hbdy, zero_sub,
      show (fun t ↦ (c₀ * u t) * F t) = fun t ↦ c₀ * (u t * F t) from
        funext fun t ↦ mul_assoc _ _ _,
      intervalIntegral.integral_const_mul, ← fourierCoeff_periodic_lift_eq_intervalIntegral' hperF,
      hfc_F]
    dsimp only [c₀]
    push_cast
    field_simp [h2pi]
  have hbd_h : ∀ h : ℝ, 0 < h →
      ∑ r ∈ Finset.Icc 1 M,
        ‖((2 * Real.pi * h : ℝ) : ℂ)⁻¹ *
            (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (h : ℂ)) - 1)‖ ^ 2 *
          ((r : ℝ) ^ 2 * ‖c r‖ ^ 2) ≤ C ^ 2 := by
    intro h hh
    let ψ : ℝ → ℂ := fun t ↦ dG (t + h) - dG t
    have hper_ψ : Function.Periodic ψ 1 := fun t ↦ by
      dsimp only [ψ]
      rw [add_right_comm t 1 h, hper_dG (t + h), hper_dG t]
    have hcont_ψ : Continuous ψ := (hcont_dG.comp (continuous_id.add continuous_const)).sub hcont_dG
    have hψ_bd (t : ℝ) : ‖ψ t‖ ≤ 2 * Real.pi * h * C := by
      refine (hLipG (2 * Real.pi * (t + h)) (2 * Real.pi * t)).trans_eq ?_
      rw [show 2 * Real.pi * (t + h) - 2 * Real.pi * t = 2 * Real.pi * h by ring,
        abs_of_pos (mul_pos Real.two_pi_pos hh)]
      ring
    have hfc_ψ (r : ℕ) :
        fourierCoeff (hper_ψ.lift : AddCircle (1 : ℝ) → ℂ) (r : ℤ) =
          (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (h : ℂ)) - 1) *
            (Complex.I * (r : ℂ) * c r) := by
      rw [fourierCoeff_periodic_lift_eq_intervalIntegral' hper_ψ (r : ℤ)]
      let e : ℝ → ℂ := fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * ((r : ℤ) : ℂ) * (t : ℂ))
      have he_cont : Continuous e := by dsimp only [e]; fun_prop
      have hint1 : IntervalIntegrable (fun t ↦ e t * dG (t + h)) volume 0 1 :=
        (he_cont.mul (hcont_dG.comp (continuous_id.add continuous_const))).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun t ↦ e t * dG t) volume 0 1 :=
        (he_cont.mul hcont_dG).intervalIntegrable 0 1
      have hsub_int :
          (∫ t in (0 : ℝ)..1, e t * ψ t) =
            (∫ t in (0 : ℝ)..1, e t * dG (t + h)) - ∫ t in (0 : ℝ)..1, e t * dG t := by
        simp_rw [ψ, mul_sub]
        exact intervalIntegral.integral_sub hint1 hint2
      have hfirst :
          (∫ t in (0 : ℝ)..1, e t * dG (t + h)) =
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (h : ℂ)) *
              fourierCoeff (hper_dG.lift : AddCircle (1 : ℝ) → ℂ) (r : ℤ) := by
        let w : ℝ → ℂ := fun t ↦ e t * dG t
        have hw_per : Function.Periodic w 1 := fun t ↦ by
          dsimp only [w, e]
          have he1 : Complex.exp (-2 * Real.pi * Complex.I * ((r : ℤ) : ℂ) * ((t + 1 : ℝ) : ℂ)) =
              Complex.exp (-2 * Real.pi * Complex.I * ((r : ℤ) : ℂ) * (t : ℂ)) := by
            rw [show -2 * (Real.pi : ℂ) * Complex.I * ((r : ℤ) : ℂ) * ((t + 1 : ℝ) : ℂ) =
                -2 * (Real.pi : ℂ) * Complex.I * ((r : ℤ) : ℂ) * (t : ℂ) +
                  ((-r : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
              Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          rw [he1, hper_dG t]
        have hfac : (fun t : ℝ ↦ e t * dG (t + h)) =
            fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (h : ℂ)) * w (t + h) := by
          ext t
          dsimp only [w, e]
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [hfac, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right w h,
          zero_add, add_comm 1 h, hw_per.intervalIntegral_add_eq h 0, zero_add,
          ← fourierCoeff_periodic_lift_eq_intervalIntegral' hper_dG (r : ℤ)]
      rw [hsub_int, hfirst, ← fourierCoeff_periodic_lift_eq_intervalIntegral' hper_dG (r : ℤ),
        hfc_dG r]
      ring
    let cm : C(AddCircle (1 : ℝ), ℂ) := ⟨hper_ψ.lift, hcont_ψ.quotient_liftOn' _⟩
    let lp : Lp ℂ 2 AddCircle.haarAddCircle :=
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ cm
    have hparseval := hasSum_sq_fourierCoeff lp
    have h_ae : (lp : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle] hper_ψ.lift :=
      ContinuousMap.coeFn_toLp (p := 2) AddCircle.haarAddCircle (𝕜 := ℂ) cm
    have hint_le :
        (∫ θ : AddCircle (1 : ℝ), ‖(lp : AddCircle (1 : ℝ) → ℂ) θ‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
          (2 * Real.pi * h * C) ^ 2 := by
      have hcongr_int :
          (∫ θ : AddCircle (1 : ℝ), ‖(lp : AddCircle (1 : ℝ) → ℂ) θ‖ ^ 2 ∂AddCircle.haarAddCircle) =
            ∫ θ : AddCircle (1 : ℝ), ‖cm θ‖ ^ 2 ∂AddCircle.haarAddCircle :=
        integral_congr_ae (h_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; rfl)
      rw [hcongr_int]
      have hcm_le : ∀ θ : AddCircle (1 : ℝ), ‖cm θ‖ ^ 2 ≤ (2 * Real.pi * h * C) ^ 2 := fun θ ↦ by
        induction θ using QuotientAddGroup.induction_on with
        | H t =>
          change ‖ψ t‖ ^ 2 ≤ _
          exact pow_le_pow_left₀ (norm_nonneg _) (hψ_bd t) 2
      calc
        ∫ θ : AddCircle (1 : ℝ), ‖cm θ‖ ^ 2 ∂AddCircle.haarAddCircle
          ≤ ∫ _ : AddCircle (1 : ℝ), (2 * Real.pi * h * C) ^ 2 ∂AddCircle.haarAddCircle :=
            integral_mono ((cm.continuous.norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (integrable_const _) hcm_le
        _ = (2 * Real.pi * h * C) ^ 2 := by
            rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    have hfin_le :
        ∑ r ∈ Finset.Icc 1 M, ‖fourierCoeff (hper_ψ.lift : AddCircle (1 : ℝ) → ℂ) (r : ℤ)‖ ^ 2 ≤
          (2 * Real.pi * h * C) ^ 2 := by
      have hcongr_fc : ∀ r : ℤ,
          fourierCoeff (lp : AddCircle (1 : ℝ) → ℂ) r =
            fourierCoeff (hper_ψ.lift : AddCircle (1 : ℝ) → ℂ) r :=
        congrFun (fourierCoeff_congr_ae h_ae)
      have hsum_img :
          ∑ r ∈ Finset.Icc 1 M, ‖fourierCoeff (hper_ψ.lift : AddCircle (1 : ℝ) → ℂ) (r : ℤ)‖ ^ 2 =
            ∑ i ∈ (Finset.Icc 1 M).image (Int.ofNat : ℕ → ℤ),
              ‖fourierCoeff (lp : AddCircle (1 : ℝ) → ℂ) i‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ Int.ofNat.inj hab)]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [← hcongr_fc (r : ℤ)]; rfl
      rw [hsum_img]
      exact (sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) hparseval).trans hint_le
    have h2pih_pos : 0 < 2 * Real.pi * h := mul_pos Real.two_pi_pos hh
    have hmul_sum :
        ((2 * Real.pi * h) ^ 2) *
            ∑ r ∈ Finset.Icc 1 M,
              ‖((2 * Real.pi * h : ℝ) : ℂ)⁻¹ *
                  (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (h : ℂ)) - 1)‖ ^ 2 *
                ((r : ℝ) ^ 2 * ‖c r‖ ^ 2) =
          ∑ r ∈ Finset.Icc 1 M,
            ‖fourierCoeff (hper_ψ.lift : AddCircle (1 : ℝ) → ℂ) (r : ℤ)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hfc_ψ r, norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_I, one_mul,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg h2pih_pos.le]
      field_simp [h2pih_pos.ne']
    have hle_rhs :
        ((2 * Real.pi * h) ^ 2) *
            ∑ r ∈ Finset.Icc 1 M,
              ‖((2 * Real.pi * h : ℝ) : ℂ)⁻¹ *
                  (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (h : ℂ)) - 1)‖ ^ 2 *
                ((r : ℝ) ^ 2 * ‖c r‖ ^ 2) ≤ ((2 * Real.pi * h) ^ 2) * C ^ 2 :=
      hmul_sum.symm ▸ hfin_le.trans_eq (by ring)
    exact le_of_mul_le_mul_left hle_rhs (sq_pos_of_pos h2pih_pos)
  have htend :
      Tendsto (fun h : ℝ ↦ ∑ r ∈ Finset.Icc 1 M,
          ‖((2 * Real.pi * h : ℝ) : ℂ)⁻¹ *
              (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (h : ℂ)) - 1)‖ ^ 2 *
            ((r : ℝ) ^ 2 * ‖c r‖ ^ 2))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ r ∈ Finset.Icc 1 M, (r : ℝ) ^ 4 * ‖c r‖ ^ 2)) := by
    refine tendsto_finset_sum' _ fun r _ ↦ ?_
    let g : ℝ → ℂ := fun h ↦ Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (h : ℂ))
    have hder_g : HasDerivAt g (2 * Real.pi * Complex.I * (r : ℂ)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * (r : ℂ) * (s : ℂ))
          (2 * Real.pi * Complex.I * (r : ℂ)) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
          (2 * Real.pi * Complex.I * (r : ℂ))
      simpa [g] using hlin.cexp
    have hsl := (hder_g.tendsto_slope_zero).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
    have hsl2 :
        Tendsto (fun h : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (h⁻¹ • (g (0 + h) - g 0)))
          (𝓝[>] (0 : ℝ)) (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (2 * Real.pi * Complex.I * (r : ℂ)))) :=
      hsl.const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹
    have hsimp_lim : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (2 * Real.pi * Complex.I * (r : ℂ)) =
        Complex.I * (r : ℂ) := by
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
      push_cast
      field_simp [h2pi]
    rw [hsimp_lim] at hsl2
    have hsl3 :
        Tendsto (fun h : ℝ ↦ ((2 * Real.pi * h : ℝ) : ℂ)⁻¹ * (g h - 1))
          (𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * (r : ℂ))) := by
      refine hsl2.congr fun h ↦ ?_
      dsimp only [g]
      rw [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.real_smul]
      push_cast
      simp only [mul_inv]
      ring
    have hnorm_sq := ((hsl3.norm).pow 2).mul_const ((r : ℝ) ^ 2 * ‖c r‖ ^ 2)
    have hlim_val : ‖Complex.I * (r : ℂ)‖ ^ 2 * ((r : ℝ) ^ 2 * ‖c r‖ ^ 2) =
        (r : ℝ) ^ 4 * ‖c r‖ ^ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
      ring
    rwa [hlim_val] at hnorm_sq
  exact le_of_tendsto htend (Eventually.mono self_mem_nhdsWithin hbd_h)

private lemma summable_mul_taylorCoeffCLM_mul {f : Complex.DiskHardySpace 1} {C : ℝ}
    (n : ℕ+)
    (hc_four : ∀ M : ℕ,
      ∑ r ∈ Finset.Icc 1 M, (r : ℝ) ^ 4 * ‖Complex.DiskHardySpace.taylorCoeffCLM 1 r f‖ ^ 2 ≤
        C ^ 2) :
    (∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M,
        (m : ℝ) ^ 4 * ‖Complex.DiskHardySpace.taylorCoeffCLM 1 (m * (n : ℕ)) f‖ ^ 2 ≤
          C ^ 2 / (n : ℝ) ^ 4) ∧
      Summable (fun m : ℕ+ ↦
        ((m : ℕ) : ℝ) * ‖Complex.DiskHardySpace.taylorCoeffCLM 1 ((m : ℕ) * (n : ℕ)) f‖) ∧
      Summable (fun m : ℕ+ ↦
        Complex.DiskHardySpace.taylorCoeffCLM 1 ((m : ℕ) * (n : ℕ)) f) := by
  let c : ℕ → ℂ := fun j ↦ Complex.DiskHardySpace.taylorCoeffCLM 1 j f
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.2
  have hc_four_mul : ∀ M : ℕ,
      ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ 4 * ‖c (m * (n : ℕ))‖ ^ 2 ≤ C ^ 2 / (n : ℝ) ^ 4 := by
    intro M
    have hsub :
        (n : ℝ) ^ 4 * ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ 4 * ‖c (m * (n : ℕ))‖ ^ 2 ≤
          ∑ r ∈ Finset.Icc 1 (M * (n : ℕ)), (r : ℝ) ^ 4 * ‖c r‖ ^ 2 := by
      rw [Finset.mul_sum]
      have himg :
          ∑ m ∈ Finset.Icc 1 M, (n : ℝ) ^ 4 * ((m : ℝ) ^ 4 * ‖c (m * (n : ℕ))‖ ^ 2) =
            ∑ r ∈ (Finset.Icc 1 M).image (· * (n : ℕ)), (r : ℝ) ^ 4 * ‖c r‖ ^ 2 := by
        have himg_eq := (Finset.sum_image (f := fun r : ℕ ↦ (r : ℝ) ^ 4 * ‖c r‖ ^ 2)
          (g := fun m : ℕ ↦ m * (n : ℕ)) (s := Finset.Icc 1 M)
          (fun a _ b _ hab ↦ Nat.mul_right_cancel n.2 hab)).symm
        refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans himg_eq
        push_cast
        ring
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) (fun _ _ _ ↦ by positivity)
      rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
      rw [Finset.mem_Icc] at hm ⊢
      exact ⟨Nat.mul_pos hm.1 n.2, Nat.mul_le_mul_right _ hm.2⟩
    have hsub' :
        (∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ 4 * ‖c (m * (n : ℕ))‖ ^ 2) * (n : ℝ) ^ 4 ≤ C ^ 2 := by
      rw [mul_comm]
      exact hsub.trans (hc_four _)
    exact (le_div_iff₀ (pow_pos hn_pos 4)).mpr hsub'
  have h_inv_sq_sum : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two
  have h_sum_m_norm : Summable (fun m : ℕ+ ↦ ((m : ℕ) : ℝ) * ‖c ((m : ℕ) * (n : ℕ))‖) := by
    let S₂ : ℝ := ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹
    have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
    refine summable_of_sum_le (fun _ ↦ by positivity) (c := Real.sqrt (S₂ * (C ^ 2 / (n : ℝ) ^ 4)))
      fun s ↦ ?_
    let M : ℕ := s.sup PNat.val
    have hsub :
        ∑ m ∈ s, ((m : ℕ) : ℝ) * ‖c ((m : ℕ) * (n : ℕ))‖ ≤
          ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ‖c (m * (n : ℕ))‖ := by
      have himg :
          ∑ m ∈ s, ((m : ℕ) : ℝ) * ‖c ((m : ℕ) * (n : ℕ))‖ =
            ∑ m ∈ s.image PNat.val, (m : ℝ) * ‖c (m * (n : ℕ))‖ := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ PNat.coe_injective hab)]
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      exact Finset.mem_Icc.mpr ⟨p.2, Finset.le_sup (f := PNat.val) hp⟩
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M)
      (fun m : ℕ ↦ (m : ℝ)⁻¹) (fun m : ℕ ↦ (m : ℝ) ^ 2 * ‖c (m * (n : ℕ))‖)
    have h_lhs_eq :
        ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ * ((m : ℝ) ^ 2 * ‖c (m * (n : ℕ))‖) =
          ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * ‖c (m * (n : ℕ))‖ := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hm).1])
      field_simp [hm_ne]
    have h_inv_le : ∑ m ∈ Finset.Icc 1 M, ((m : ℝ)⁻¹) ^ 2 ≤ S₂ := by
      simp_rw [inv_pow]
      exact h_inv_sq_sum.sum_le_tsum (Finset.Icc 1 M) fun _ _ ↦ by positivity
    have h_norm_le :
        ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ 2 * ‖c (m * (n : ℕ))‖) ^ 2 ≤ C ^ 2 / (n : ℝ) ^ 4 := by
      simpa only [mul_pow, ← pow_mul] using hc_four_mul M
    have hsq_le :
        (∑ m ∈ s, ((m : ℕ) : ℝ) * ‖c ((m : ℕ) * (n : ℕ))‖) ^ 2 ≤ S₂ * (C ^ 2 / (n : ℝ) ^ 4) := by
      have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsub 2
      rw [← h_lhs_eq] at h1
      exact h1.trans (hcs.trans (mul_le_mul h_inv_le h_norm_le (by positivity) hS₂_nn))
    exact Real.le_sqrt_of_sq_le hsq_le
  have h_sum_norm : Summable (fun m : ℕ+ ↦ c ((m : ℕ) * (n : ℕ))) := by
    refine Summable.of_norm_bounded h_sum_m_norm fun m ↦ ?_
    have hm1 : (1 : ℝ) ≤ (m : ℕ) := by exact_mod_cast m.2
    exact le_mul_of_one_le_left (norm_nonneg _) hm1
  exact ⟨hc_four_mul, h_sum_m_norm, h_sum_norm⟩

private lemma samplingAvgC_eq_tsum_dvd_taylorCoeffCLM {f : Complex.DiskHardySpace 1}
    {F : ℝ → ℂ} (hperF : Function.Periodic F 1) (hdiffF : Differentiable ℝ F)
    (hcontF : Continuous (deriv F)) {K_F : ℝ≥0} (hlipF : LipschitzWith K_F (deriv F))
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      hperF.lift)
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0)
    (n : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    samplingAvgC F (k * (n : ℕ)) 0 =
      ∑' m : ℕ+, if k ∣ (m : ℕ) then
        Complex.DiskHardySpace.taylorCoeffCLM 1 ((m : ℕ) * (n : ℕ)) f else 0 := by
  let c : ℕ → ℂ := fun j ↦ Complex.DiskHardySpace.taylorCoeffCLM 1 j f
  have hkn : 1 ≤ k * (n : ℕ) := Nat.mul_pos hk n.2
  have hpt : ∀ r ∈ Finset.Icc 1 (k * (n : ℕ)),
      HasSum (fun j : ℕ+ ↦ c (j : ℕ) * Complex.exp
          (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) *
            (((r : ℝ) / ((k * (n : ℕ) : ℕ) : ℝ) : ℝ) : ℂ)))
        (F ((r : ℝ) / ((k * (n : ℕ) : ℕ) : ℝ))) := fun r _ ↦ by
    let t₀ : ℝ := (r : ℝ) / ((k * (n : ℕ) : ℕ) : ℝ)
    have hs := Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_exp_of_boundary_deriv
      hperF hdiffF hcontF hlipF f hb t₀
    change HasSum (fun j : ℕ+ ↦ c (j : ℕ) * Complex.exp
      (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) * (t₀ : ℂ))) (F t₀)
    rw [hasSum_pnat_iff (f := fun j : ℕ ↦ c j * Complex.exp
      (2 * Real.pi * Complex.I * (j : ℂ) * (t₀ : ℂ)))]
    simpa [c, hzero] using hs
  have hj_term : ∀ j : ℕ+,
      ((k * (n : ℕ) : ℕ) : ℂ)⁻¹ * ∑ r ∈ Finset.Icc 1 (k * (n : ℕ)), c (j : ℕ) *
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) *
            (((r : ℝ) / ((k * (n : ℕ) : ℕ) : ℝ) : ℝ) : ℂ)) =
        if k * (n : ℕ) ∣ (j : ℕ) then c (j : ℕ) else 0 := fun j ↦ by
    have hfact : ∀ r ∈ Finset.Icc 1 (k * (n : ℕ)),
        c (j : ℕ) * Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) *
          (((r : ℝ) / ((k * (n : ℕ) : ℕ) : ℝ) : ℝ) : ℂ)) =
        c (j : ℕ) * Complex.exp (Complex.I * ((j : ℕ) : ℂ) *
          (2 * Real.pi * (r : ℂ) / ((k * (n : ℕ) : ℕ) : ℂ))) := fun r _ ↦ by
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, lemma1_sum_roots_of_unity_nat hkn (j : ℕ)]
    have hkn0 : ((k * (n : ℕ) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    split_ifs
    · field_simp [hkn0]
    · simp
  have hfin' := ((hasSum_sum hpt).mul_left (((k * (n : ℕ) : ℕ) : ℂ)⁻¹)).congr_fun
    fun j ↦ (hj_term j).symm
  have hι_inj : Function.Injective (fun m : ℕ+ ↦ m * n) := mul_left_injective n
  have hsupp : ∀ j : ℕ+, j ∉ Set.range (fun m : ℕ+ ↦ m * n) →
      (if k * (n : ℕ) ∣ (j : ℕ) then c (j : ℕ) else 0) = 0 := fun j hj ↦ by
    rw [ite_eq_right_iff]
    rintro ⟨q, hq⟩
    exfalso
    apply hj
    have hkq0 : k * q ≠ 0 := by
      intro h0
      have h0' : k * (n : ℕ) * q = 0 := by
        calc k * (n : ℕ) * q = (k * q) * (n : ℕ) := by ring
        _ = 0 := by rw [h0, zero_mul]
      rw [h0'] at hq
      exact j.2.ne' hq
    refine ⟨⟨k * q, Nat.pos_of_ne_zero hkq0⟩, Subtype.ext ?_⟩
    change (k * q) * (n : ℕ) = (j : ℕ)
    rw [hq]
    ring
  have hcomp := (Function.Injective.hasSum_iff hι_inj hsupp).mpr hfin'
  have hsamp :
      ((k * (n : ℕ) : ℕ) : ℂ)⁻¹ *
          ∑ r ∈ Finset.Icc 1 (k * (n : ℕ)), F ((r : ℝ) / ((k * (n : ℕ) : ℕ) : ℝ)) =
        samplingAvgC F (k * (n : ℕ)) 0 := by
    rw [samplingAvgC_def]
    simp only [zero_add]
  rw [← hsamp, ← hcomp.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  have hn0 : 0 < (n : ℕ) := n.2
  simp only [PNat.mul_coe, Nat.mul_dvd_mul_iff_right hn0]
  rfl

private lemma hardy_one_aft_rem_tsum_eq {f : Complex.DiskHardySpace 1} {G : ℝ → ℂ}
    (hperG : Function.Periodic G (2 * Real.pi)) (hdiffG : Differentiable ℝ G)
    {C_G : ℝ} (hC_G : 0 ≤ C_G)
    (hLipG : ∀ θ₁ θ₂ : ℝ, ‖deriv G θ₁ - deriv G θ₂‖ ≤ C_G * |θ₁ - θ₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      (show Function.Periodic (fun t : ℝ ↦ G (2 * Real.pi * t)) 1 from fun t ↦ by
        dsimp only
        rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
        exact hperG _).lift)
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0)
    (n : ℕ+) (N : ℕ)
    (h_sum_norm : Summable (fun m : ℕ+ ↦
      Complex.DiskHardySpace.taylorCoeffCLM 1 ((m : ℕ) * (n : ℕ)) f)) :
    Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f - ∑ k ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius k : ℂ) / ((k : ℂ) * ((n : ℕ) : ℂ))) *
          ∑ m ∈ Finset.Icc 1 (k * (n : ℕ)),
            G (2 * Real.pi * (m : ℝ) / ((k : ℝ) * ((n : ℕ) : ℝ))) =
      ∑' m : ℕ+, (∑ k ∈ (m : ℕ).divisors.filter (N < ·),
          (ArithmeticFunction.moebius k : ℂ)) *
        Complex.DiskHardySpace.taylorCoeffCLM 1 ((m : ℕ) * (n : ℕ)) f := by
  let F : ℝ → ℂ := fun t ↦ G (2 * Real.pi * t)
  have hperF : Function.Periodic F 1 := fun t ↦ by
    dsimp only [F]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
    exact hperG _
  have hderF : ∀ t : ℝ, HasDerivAt F ((2 * Real.pi : ℂ) * deriv G (2 * Real.pi * t)) t :=
    fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hc : HasDerivAt (fun s : ℝ ↦ G (2 * Real.pi * s))
          ((2 * Real.pi : ℝ) • deriv G (2 * Real.pi * t)) t :=
        (hdiffG (2 * Real.pi * t)).hasDerivAt.scomp t hlin
      exact hc.congr_deriv (by rw [Complex.real_smul]; push_cast; ring)
  have hdiffF : Differentiable ℝ F := fun t ↦ (hderF t).differentiableAt
  have hLipF : ∀ t₁ t₂ : ℝ, ‖deriv F t₁ - deriv F t₂‖ ≤ ((2 * Real.pi) ^ 2 * C_G) * |t₁ - t₂| :=
    fun t₁ t₂ ↦ by
      rw [(hderF t₁).deriv, (hderF t₂).deriv, ← mul_sub, norm_mul,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
      calc
        2 * Real.pi * ‖deriv G (2 * Real.pi * t₁) - deriv G (2 * Real.pi * t₂)‖
          ≤ 2 * Real.pi * (C_G * |2 * Real.pi * t₁ - 2 * Real.pi * t₂|) :=
            mul_le_mul_of_nonneg_left (hLipG _ _) Real.two_pi_pos.le
        _ = ((2 * Real.pi) ^ 2 * C_G) * |t₁ - t₂| := by
            rw [show 2 * Real.pi * t₁ - 2 * Real.pi * t₂ = (2 * Real.pi) * (t₁ - t₂) by ring,
              abs_mul, abs_of_pos Real.two_pi_pos]
            ring
  have hlipF := lipschitzWith_of_norm_deriv_sub_le (by positivity) hLipF
  have hcontF : Continuous (deriv F) := hlipF.continuous
  let c : ℕ → ℂ := fun j ↦ Complex.DiskHardySpace.taylorCoeffCLM 1 j f
  have hterm_summable (k : ℕ) :
      Summable (fun m : ℕ+ ↦
        (ArithmeticFunction.moebius k : ℂ) *
          (if k ∣ (m : ℕ) then c ((m : ℕ) * (n : ℕ)) else 0)) := by
    refine Summable.mul_left _ (Summable.of_norm_bounded h_sum_norm.norm fun m ↦ ?_)
    change ‖if k ∣ (m : ℕ) then c ((m : ℕ) * (n : ℕ)) else 0‖ ≤ ‖c ((m : ℕ) * (n : ℕ))‖
    split_ifs
    · exact le_rfl
    · simp
  have hfin_tsum :
      ∑ k ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius k : ℂ) * samplingAvgC F (k * (n : ℕ)) 0 =
        ∑' m : ℕ+, (∑ k ∈ Finset.Icc 1 N,
            if k ∣ (m : ℕ) then (ArithmeticFunction.moebius k : ℂ) else 0) *
          c ((m : ℕ) * (n : ℕ)) := by
    have hs := hasSum_sum fun k (_ : k ∈ Finset.Icc 1 N) ↦ (hterm_summable k).hasSum
    have heq_lhs :
        ∑ k ∈ Finset.Icc 1 N,
            (ArithmeticFunction.moebius k : ℂ) * samplingAvgC F (k * (n : ℕ)) 0 =
          ∑ k ∈ Finset.Icc 1 N, ∑' m : ℕ+,
            (ArithmeticFunction.moebius k : ℂ) *
              (if k ∣ (m : ℕ) then c ((m : ℕ) * (n : ℕ)) else 0) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [samplingAvgC_eq_tsum_dvd_taylorCoeffCLM hperF hdiffF hcontF hlipF hb hzero n
          (Finset.mem_Icc.mp hk).1, tsum_mul_left]
    rw [heq_lhs, ← hs.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hsum_G :
      ∑ k ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius k : ℂ) / ((k : ℂ) * ((n : ℕ) : ℂ))) *
            ∑ m ∈ Finset.Icc 1 (k * (n : ℕ)),
              G (2 * Real.pi * (m : ℝ) / ((k : ℝ) * ((n : ℕ) : ℝ))) =
        ∑ k ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius k : ℂ) * samplingAvgC F (k * (n : ℕ)) 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [samplingAvgC_def]
    simp only [zero_add]
    have hG :
        ∑ m ∈ Finset.Icc 1 (k * (n : ℕ)),
            G (2 * Real.pi * (m : ℝ) / ((k : ℝ) * ((n : ℕ) : ℝ))) =
          ∑ m ∈ Finset.Icc 1 (k * (n : ℕ)),
            F ((m : ℝ) / (((k * (n : ℕ) : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp only [F]; push_cast; rw [mul_div_assoc]
    rw [hG]; push_cast; ring
  have h_one_hasSum :
      HasSum (fun m : ℕ+ ↦ (if m = 1 then (1 : ℂ) else 0) * c ((m : ℕ) * (n : ℕ))) (c (n : ℕ)) := by
    have hs := hasSum_single (1 : ℕ+)
      (f := fun m : ℕ+ ↦ (if m = 1 then (1 : ℂ) else 0) * c ((m : ℕ) * (n : ℕ)))
      (fun m hm ↦ by simp [hm])
    simpa using hs
  have hc_ite : c (n : ℕ) =
      ∑' m : ℕ+, (if m = 1 then (1 : ℂ) else 0) * c ((m : ℕ) * (n : ℕ)) :=
    h_one_hasSum.tsum_eq.symm
  have h_sub_summable1 :
      Summable (fun m : ℕ+ ↦ (if m = 1 then (1 : ℂ) else 0) * c ((m : ℕ) * (n : ℕ))) :=
    h_one_hasSum.summable
  have h_sub_summable2 :
      Summable (fun m : ℕ+ ↦ (∑ k ∈ Finset.Icc 1 N,
          if k ∣ (m : ℕ) then (ArithmeticFunction.moebius k : ℂ) else 0) *
        c ((m : ℕ) * (n : ℕ))) :=
    hasSum_sum (fun k (_ : k ∈ Finset.Icc 1 N) ↦ (hterm_summable k).hasSum) |>.summable.congr
      fun m ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  change c (n : ℕ) - _ = _
  rw [hsum_G, hfin_tsum, hc_ite, ← h_sub_summable1.tsum_sub h_sub_summable2]
  refine tsum_congr fun m ↦ ?_
  rw [← sub_mul]
  congr 1
  have hdiv_sum : ∑ k ∈ (m : ℕ).divisors, (ArithmeticFunction.moebius k : ℂ) =
      if m = 1 then 1 else 0 := by
    have hZ := sum_divisors_moebius_via_roots_of_unity (Nat.succ_le_of_lt m.2)
    have hC' : ((∑ d ∈ (m : ℕ).divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) =
        ((if (m : ℕ) = 1 then (1 : ℤ) else 0 : ℤ) : ℂ) := congrArg Int.cast hZ
    push_cast at hC'
    have hm1 : (m : ℕ) = 1 ↔ m = 1 :=
      ⟨fun h ↦ PNat.coe_injective h, fun h ↦ congrArg PNat.val h⟩
    simpa [hm1] using hC'
  have hfilt_eq :
      (∑ k ∈ Finset.Icc 1 N, if k ∣ (m : ℕ) then (ArithmeticFunction.moebius k : ℂ) else 0) =
        ∑ k ∈ (m : ℕ).divisors.filter (· ≤ N), (ArithmeticFunction.moebius k : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hk ⊢
      exact ⟨⟨hk.2, m.2.ne'⟩, hk.1.2⟩
    · simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hk ⊢
      exact ⟨k, ⟨⟨Nat.pos_of_dvd_of_pos hk.1.1 m.2, hk.2⟩, hk.1.1⟩, rfl⟩
  rw [← hdiv_sum, hfilt_eq]
  have hpart := (Finset.sum_filter_add_sum_filter_not (m : ℕ).divisors (· ≤ N)
    (fun k ↦ (ArithmeticFunction.moebius k : ℂ))).symm
  have hnot : (m : ℕ).divisors.filter (fun k ↦ ¬k ≤ N) = (m : ℕ).divisors.filter (N < ·) := by
    ext k; simp only [Finset.mem_filter, not_le]
  rw [hnot] at hpart
  linear_combination hpart

/-- **Corollary 3 (angular `2π`-periodic unit-circle `C / (n^2 N)` truncation bound,
lines 565–581 of `main.tex`)**: for `f : Complex.DiskHardySpace 1` whose boundary trace agrees
with `t ↦ G (2π t)` for a `2π`-periodic differentiable function `G : ℝ → ℂ` with `C`-Lipschitz
derivative (`0 ≤ C`) and zero mean, the `N`-term finite AFT error is at most `C / (n^2 * N)` for
all `n : ℕ+` and `N ≥ 1`. -/
theorem corollary3_hardy_one_aft_error_angular {f : Complex.DiskHardySpace 1} {G : ℝ → ℂ}
    (hperG : Function.Periodic G (2 * Real.pi)) (hdiffG : Differentiable ℝ G)
    {C : ℝ} (hC : 0 ≤ C) (hLipG : ∀ θ₁ θ₂ : ℝ, ‖deriv G θ₁ - deriv G θ₂‖ ≤ C * |θ₁ - θ₂|)
    (hb : (Complex.DiskHardySpace.boundaryLp 1 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      (show Function.Periodic (fun t : ℝ ↦ G (2 * Real.pi * t)) 1 from fun t ↦ by
        dsimp only
        rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring]
        exact hperG _).lift)
    (hzero : Complex.DiskHardySpace.taylorCoeffCLM 1 0 f = 0)
    (n : ℕ+) {N : ℕ} (hN : 1 ≤ N) :
    ‖Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f -
        ∑ k ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius k : ℂ) / ((k : ℂ) * ((n : ℕ) : ℂ))) *
            ∑ m ∈ Finset.Icc 1 (k * (n : ℕ)),
              G (2 * Real.pi * (m : ℝ) / ((k : ℝ) * ((n : ℕ) : ℝ)))‖ ≤
      C / ((n : ℝ) ^ 2 * (N : ℝ)) := by
  let c : ℕ → ℂ := fun j ↦ Complex.DiskHardySpace.taylorCoeffCLM 1 j f
  have hc_four : ∀ M : ℕ, ∑ r ∈ Finset.Icc 1 M, (r : ℝ) ^ 4 * ‖c r‖ ^ 2 ≤ C ^ 2 :=
    fun M ↦ sum_Icc_pow_four_norm_taylorCoeffCLM_le hperG hdiffG hC hLipG hb M
  obtain ⟨hc_four_mul, h_sum_m_norm, h_sum_norm⟩ := summable_mul_taylorCoeffCLM_mul n hc_four
  have hrem_tsum :=
    hardy_one_aft_rem_tsum_eq hperG hdiffG hC hLipG hb hzero n N h_sum_norm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h_inv_sq_sum : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) := by
    simpa only [one_div] using Real.summable_one_div_nat_pow.mpr one_lt_two
  let term : ℕ+ → ℂ := fun m ↦
    (∑ k ∈ (m : ℕ).divisors.filter (N < ·), (ArithmeticFunction.moebius k : ℂ)) *
      c ((m : ℕ) * (n : ℕ))
  have hterm_bd : ∀ m : ℕ+, ‖term m‖ ≤ ((m : ℕ) : ℝ) / (N : ℝ) * ‖c ((m : ℕ) * (n : ℕ))‖ := by
    intro m
    dsimp only [term]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      ‖∑ k ∈ (m : ℕ).divisors.filter (N < ·), (ArithmeticFunction.moebius k : ℂ)‖
        ≤ ∑ k ∈ (m : ℕ).divisors.filter (N < ·), ‖(ArithmeticFunction.moebius k : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ (m : ℕ).divisors.filter (N < ·), (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      _ = (((m : ℕ).divisors.filter (N < ·)).card : ℝ) := by simp
      _ ≤ ((m : ℕ) : ℝ) / (N : ℝ) := card_divisors_filter_gt_le (m : ℕ) N hN
  have hterm_summable_norm : Summable (fun m : ℕ+ ↦ ‖term m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h_sum_m_norm
    refine (hterm_bd m).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hN))
      (norm_nonneg _)
  change ‖Complex.DiskHardySpace.taylorCoeffCLM 1 (n : ℕ) f - _‖ ≤ _
  rw [hrem_tsum]
  refine (norm_tsum_le_tsum_norm hterm_summable_norm).trans ?_
  refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  let M : ℕ := max N (s.sup PNat.val)
  have hsum_s : ∑ m ∈ s, ‖term m‖ ≤
      ∑ m ∈ Finset.Icc (N + 1) M, ((m : ℝ) / (N : ℝ)) * ‖c (m * (n : ℕ))‖ := by
    have hsub_s : ∑ m ∈ s, ‖term m‖ ≤
        ∑ m ∈ (s.filter fun m : ℕ+ ↦ N < (m : ℕ)),
          ((m : ℕ) : ℝ) / (N : ℝ) * ‖c ((m : ℕ) * (n : ℕ))‖ := by
      calc
        ∑ m ∈ s, ‖term m‖ = ∑ m ∈ s.filter (fun m : ℕ+ ↦ N < (m : ℕ)), ‖term m‖ +
            ∑ m ∈ s.filter (fun m : ℕ+ ↦ ¬N < (m : ℕ)), ‖term m‖ :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ = ∑ m ∈ s.filter (fun m : ℕ+ ↦ N < (m : ℕ)), ‖term m‖ := by
            have h0 : ∑ m ∈ s.filter (fun m : ℕ+ ↦ ¬N < (m : ℕ)), ‖term m‖ = 0 :=
              Finset.sum_eq_zero fun m hm ↦ by
                have hm_le : (m : ℕ) ≤ N := not_lt.mp (Finset.mem_filter.mp hm).2
                have hemp : (m : ℕ).divisors.filter (N < ·) = ∅ :=
                  Finset.filter_eq_empty_iff.mpr fun k hk ↦
                    not_lt.mpr ((Nat.le_of_dvd m.2 (Nat.dvd_of_mem_divisors hk)).trans hm_le)
                simp [term, hemp]
            rw [h0, add_zero]
        _ ≤ ∑ m ∈ s.filter (fun m : ℕ+ ↦ N < (m : ℕ)),
              ((m : ℕ) : ℝ) / (N : ℝ) * ‖c ((m : ℕ) * (n : ℕ))‖ :=
            Finset.sum_le_sum fun m _ ↦ hterm_bd m
    refine hsub_s.trans ?_
    have himg :
        ∑ m ∈ s.filter (fun m : ℕ+ ↦ N < (m : ℕ)),
            ((m : ℕ) : ℝ) / (N : ℝ) * ‖c ((m : ℕ) * (n : ℕ))‖ =
          ∑ m ∈ (s.filter fun m : ℕ+ ↦ N < (m : ℕ)).image PNat.val,
            ((m : ℝ) / (N : ℝ)) * ‖c (m * (n : ℕ))‖ := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ PNat.coe_injective hab)]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2, le_max_of_le_right (Finset.le_sup (f := PNat.val) hp.1)⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (N + 1) M)
    (fun m : ℕ ↦ (m : ℝ)⁻¹) (fun m : ℕ ↦ (m : ℝ) ^ 2 * ‖c (m * (n : ℕ))‖)
  have h_inv_tail : ∑ m ∈ Finset.Icc (N + 1) M, ((m : ℝ)⁻¹) ^ 2 ≤ 1 / (N : ℝ) := by
    have hshift :
        ∑ m ∈ Finset.Icc (N + 1) M, ((m : ℝ)⁻¹) ^ 2 =
          ∑ j ∈ Finset.range (M - N), (((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_nbij (fun m ↦ m - (N + 1)) (fun m hm ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun j hj ↦ ?_) (fun m hm ↦ ?_)
      · simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
      · simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + N + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · simp only [Finset.mem_Icc] at hm
        rw [inv_pow, show m - (N + 1) + N + 1 = m by omega]
    have hp_tail : Summable (fun j : ℕ ↦ (((j + N + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      simpa only [Nat.add_assoc] using (summable_nat_add_iff (N + 1)).mpr h_inv_sq_sum
    rw [hshift]
    exact (hp_tail.sum_le_tsum _ fun _ _ ↦ by positivity).trans (tsum_inv_sq_tail_le hN)
  have h_tail_four :
      ∑ m ∈ Finset.Icc (N + 1) M, ((m : ℝ) ^ 2 * ‖c (m * (n : ℕ))‖) ^ 2 ≤ C ^ 2 / (n : ℝ) ^ 4 := by
    calc
      ∑ m ∈ Finset.Icc (N + 1) M, ((m : ℝ) ^ 2 * ‖c (m * (n : ℕ))‖) ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ 2 * ‖c (m * (n : ℕ))‖) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
            rw [Finset.mem_Icc] at hm ⊢; exact ⟨by omega, hm.2⟩) (fun _ _ _ ↦ by positivity)
      _ ≤ C ^ 2 / (n : ℝ) ^ 4 := by
          simpa only [mul_pow, ← pow_mul] using hc_four_mul M
  have h_sum_eq :
      ∑ m ∈ Finset.Icc (N + 1) M, ((m : ℝ) / (N : ℝ)) * ‖c (m * (n : ℕ))‖ =
        (N : ℝ)⁻¹ * ∑ m ∈ Finset.Icc (N + 1) M, (m : ℝ)⁻¹ * ((m : ℝ) ^ 2 * ‖c (m * (n : ℕ))‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hm).1])
    field_simp [hm_ne, hN_pos.ne']
  have hsq : (∑ m ∈ s, ‖term m‖) ^ 2 ≤ (C / ((n : ℝ) ^ 2 * (N : ℝ))) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_s 2
    rw [h_sum_eq, mul_pow] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul h_inv_tail h_tail_four
      (by positivity) (by positivity))) (by positivity)).trans ?_)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc
      ((N : ℝ)⁻¹) ^ 2 * ((1 / (N : ℝ)) * (C ^ 2 / (n : ℝ) ^ 4))
        = C ^ 2 / ((n : ℝ) ^ 4 * (N : ℝ) ^ 3) := by ring
      _ ≤ C ^ 2 / ((n : ℝ) ^ 4 * (N : ℝ) ^ 2) := by
          refine div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) ?_
          have hN23 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith [hN1, sq_nonneg (N : ℝ)]
          exact mul_le_mul_of_nonneg_left hN23 (by positivity)
      _ = (C / ((n : ℝ) ^ 2 * (N : ℝ))) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

end Papers.arxiv_2012_06963
