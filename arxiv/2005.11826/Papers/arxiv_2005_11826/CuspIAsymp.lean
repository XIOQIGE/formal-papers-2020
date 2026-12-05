module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Xin Dong, "Boundary asymptotics of
   the relative Bergman kernel metric for curves", arXiv:2005.11826v3,
   https://arxiv.org/abs/2005.11826, DOI: https://doi.org/10.1007/s00526-022-02347-9. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperellipticPeriod.RiemannBilinear
public import Papers.arxiv_2005_11826.Basic
public import Papers.arxiv_2005_11826.CuspIPeriods

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cusp I Column-Zero Period Asymptotics and Outer-Branch Factorization

This module establishes the column-`0` asymptotic expansions of `cuspIA a s` and `cuspIB a s` as
`s → 0` (`λ = s²` via `s = cuspISqrt lam`) together with the outer-circle branch factorization of
`spiralSqrt 1 (cuspIShiftedRoots a s)` used to prove the outer-column `O(‖s‖²)` (`O(‖λ‖)`)
asymptotics in `Papers.arxiv_2005_11826.CuspI` for Sections 5 and 6 of Robert Xin Dong,
*Boundary asymptotics of the relative Bergman kernel metric for curves* (`arXiv:2005.11826v3`).

## Main declarations

- **Square-root parametrization**: `cuspISqrt`, `cuspISqrt_def`, `cuspISqrt_sq`,
  `cuspISqrt_ne_zero`, `norm_cuspISqrt`, `norm_cuspISqrt_eq_rpow`, `tendsto_cuspISqrt_nhdsWithin`,
  `isBigO_comp_cuspISqrt_rpow`, `isBigO_comp_cuspISqrt_norm`, `isBigO_comp_cuspISqrt_norm_sq`.
- **Leading column-`0` vectors**: `cuspIStarCol`, `cuspIDiamondCol`.
- **Column-`0` asymptotics of `cuspIA` and `cuspIB`**:
  `cuspI_periodA_col0_isBigO`, `cuspI_periodA_zero_zero_isBigO`,
  `cuspI_periodA_zero_zero_norm_tendsto_s`, `cuspI_periodA_zero_zero_eventually_ne_zero`,
  `cuspI_periodA_zero_zero_inv_isBigO`, `cuspI_periodA_succ_zero_sub_isBigO`,
  `cuspI_periodB_col0_isBigO`, `cuspI_periodB_col0_sub_mul_periodA_isBigO`,
  `cuspI_periodB_div_periodA_zero_zero_isBigO_s`, `cuspI_periodB_succ_zero_sub_isBigO`.
- **Outer-branch factorization**: `evalPoly_cuspIShiftedRoots_add`, `segRaw`, `segDerivRaw`,
  `spiralSeg_eq_segRaw`, `spiralSegDeriv_eq_segDerivRaw`, `continuousAt_segRaw_pair`,
  `eq_one_of_isPreconnected_sq_eq_one`, `exists_spiralSqrt_cuspIShifted_outer_circle`.

## Source correspondence

Corresponds to the column-`0` asymptotics in Lemmas 5.2, 5.3, 6.1, and 6.2 in Sections 5 and 6
of `main.tex` (`arXiv:2005.11826v3`).

## Formalization notes

None in the column-`0` period asymptotics and branch factorizations established in this module.
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Interval Real

noncomputable section

namespace Papers.arxiv_2005_11826

/-! ### 1. Complex square-root parametrization `s = cuspISqrt lam` -/

section CuspISqrt

/-- Principal complex square root `lam ^ (1/2)` parametrizing `s` with `s² = lam` in the Cusp I
family `y² = x(x² - lam) P(x)`. -/
def cuspISqrt (lam : ℂ) : ℂ := lam ^ ((1 : ℂ) / 2)

theorem cuspISqrt_def (lam : ℂ) : cuspISqrt lam = lam ^ ((1 : ℂ) / 2) := rfl

@[simp, grind =]
theorem cuspISqrt_sq (lam : ℂ) : (cuspISqrt lam) ^ 2 = lam := by
  rw [cuspISqrt_def, show ((1 : ℂ) / 2) =
    (2⁻¹ : ℂ) by norm_num]; exact Complex.cpow_ofNat_inv_pow lam 2

theorem cuspISqrt_ne_zero {lam : ℂ} (hlam : lam ≠ 0) : cuspISqrt lam ≠ 0 := fun h0 ↦ by
  have hsq := cuspISqrt_sq lam; rw [h0, zero_pow two_ne_zero] at hsq; exact hlam hsq.symm

theorem norm_cuspISqrt (lam : ℂ) : ‖cuspISqrt lam‖ = Real.sqrt ‖lam‖ := by
  have hsq : ‖cuspISqrt lam‖ ^ 2 = ‖lam‖ := by rw [← norm_pow, cuspISqrt_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem norm_cuspISqrt_eq_rpow (lam : ℂ) : ‖cuspISqrt lam‖ = ‖lam‖ ^ ((1 : ℝ) / 2) := by
  rw [norm_cuspISqrt, Real.sqrt_eq_rpow]

theorem tendsto_cuspISqrt_nhdsWithin : Tendsto cuspISqrt (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (eventually_nhdsWithin_of_forall fun _ h ↦ cuspISqrt_ne_zero h)
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_cuspISqrt]
  have hnorm : Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hnorm

theorem isBigO_comp_cuspISqrt_rpow {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {p : ℝ}
    (hf : f =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ p) :
    (fun lam : ℂ ↦ f (cuspISqrt lam)) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (p / 2) := by
  refine (hf.comp_tendsto tendsto_cuspISqrt_nhdsWithin).congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with lam _
  dsimp only [Function.comp_def]
  rw [norm_cuspISqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg lam), show (1 / 2 : ℝ) * p =
    p / 2 by ring]

theorem isBigO_comp_cuspISqrt_norm {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : f =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖) :
    (fun lam : ℂ ↦ f (cuspISqrt lam)) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ ((1 : ℝ) / 2) := by
  simpa using isBigO_comp_cuspISqrt_rpow (p := 1) (by simpa [Real.rpow_one] using hf)

theorem isBigO_comp_cuspISqrt_norm_sq {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : f =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ 2) :
    (fun lam : ℂ ↦ f (cuspISqrt lam)) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  have h := isBigO_comp_cuspISqrt_rpow (p := 2) (by simpa [Real.rpow_two] using hf)
  simpa [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] using h

end CuspISqrt

/-! ### 2. Column-`0` asymptotics of `cuspIA` and `cuspIB` (Lemmas 5.2, 5.3, 6.1, 6.2) -/

section ColumnZeroAsymp

/-- Leading column vector `*` (`i ↦ cuspIA a s i.succ 0`) in Lemma 6.1:
`cuspILeadingConst hg a * cuspIMoment (i + 1) * (s ^ (i + 1) / s ^ (1/2))`. -/
def cuspIStarCol {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (s : ℂ) : Fin (g - 1) → ℂ :=
  fun i ↦ cuspILeadingConst hg a * (cuspIMoment (i.val + 1) : ℂ) *
    (s ^ (i.val + 1) / s ^ ((1 : ℂ) / 2))

theorem cuspIStarCol_def {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (s : ℂ) (i : Fin (g - 1)) :
    cuspIStarCol hg a s i = cuspILeadingConst hg a * (cuspIMoment (i.val + 1) : ℂ) *
      (s ^ (i.val + 1) / s ^ ((1 : ℂ) / 2)) := rfl

/-- Leading column vector `♦` (`i ↦ cuspIB a s i.succ 0`) in Lemma 6.2:
`(-1)^(i + 1) * I * cuspIStarCol hg a s i`. -/
def cuspIDiamondCol {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (s : ℂ) : Fin (g - 1) → ℂ :=
  fun i ↦ (-1 : ℂ) ^ (i.val + 1) * Complex.I * cuspIStarCol hg a s i

theorem cuspIDiamondCol_def {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (s : ℂ)
    (i : Fin (g - 1)) :
    cuspIDiamondCol hg a s i = (-1 : ℂ) ^ (i.val + 1) * Complex.I * cuspIStarCol hg a s i := rfl

private lemma ae_Ioo_uIoc_zero_one :
    ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩

private lemma ae_Ioo_Icc_zero_one :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
    compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht0 ht1 hmem
  exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm ht0), lt_of_le_of_ne hmem.2 ht1⟩

private lemma cpow_neg_half_eq_inv (z : ℂ) : z ^ (-(1 / 2 : ℂ)) = (z ^ ((1 : ℂ) / 2))⁻¹ := by
  rw [show -(1 / 2 : ℂ) = -((1 : ℂ) / 2) by ring, Complex.cpow_neg]

private lemma norm_cpow_half_eq_rpow (z : ℂ) : ‖z ^ ((1 : ℂ) / 2)‖ = ‖z‖ ^ ((1 : ℝ) / 2) :=
  norm_cuspISqrt_eq_rpow z

private lemma norm_pow_div_cpow_half {s : ℂ} (hs : s ≠ 0) (k : ℕ) :
    ‖s ^ k / s ^ ((1 : ℂ) / 2)‖ = ‖s‖ ^ ((k : ℝ) - 1 / 2) := by
  rw [norm_div, norm_pow, norm_cpow_half_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_sub (norm_pos_iff.mpr hs)]

private lemma cpow_half_one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - w) ^ ((1 : ℂ) / 2) ≠ 0 := fun h0 ↦ by
  have hsq : ((1 - w) ^ ((1 : ℂ) / 2)) ^ 2 = 1 - w := cuspISqrt_sq (1 - w)
  rw [h0, zero_pow two_ne_zero] at hsq
  have h1 := congrArg norm (sub_eq_zero.mp hsq.symm); rw [norm_one] at h1; linarith

private lemma cuspI_outerConstAt_ne_zero_of_bound {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s) ∧
      cuspIOuterConstAt hg a s ≠ 0 ∧
      ‖Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConstAt hg a s - cuspILeadingConst hg a‖ ≤
        C * ‖s‖ ∧
      ∀ k : Fin (2 * g - 2), ‖a k‖ / 2 ≤ ‖a k + s‖ := by
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hbd⟩ := exists_outerConst_bound_slit hg ha hslit
  have hK0_ne : cuspIOuterConst hg a ≠ 0 := cuspIOuterConst_ne_zero hg ha
  have hK0_pos : 0 < ‖cuspIOuterConst hg a‖ := norm_pos_iff.mpr hK0_ne
  set δ₂ := min δ₁ (min (‖a ⟨0, by omega⟩‖ / 2) (‖cuspIOuterConst hg a‖ / (2 * (C₁ + 1))))
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ (lt_min (half_pos (ha.1 ⟨0, by omega⟩))
    (div_pos hK0_pos (by positivity)))
  set C₂ := 2 * Real.sqrt 2 * C₁ / ‖cuspIOuterConst hg a‖ ^ 2
  refine ⟨δ₂, hδ₂, C₂, by positivity, fun s hs0 hsδ ↦ ?_⟩
  have hsδ₁ : ‖s‖ < δ₁ := lt_of_lt_of_le hsδ (min_le_left _ _)
  have hs_a0 : ‖s‖ < ‖a ⟨0, by omega⟩‖ / 2 :=
    lt_of_lt_of_le hsδ ((min_le_right _ _).trans (min_le_left _ _))
  have hs_K : ‖s‖ < ‖cuspIOuterConst hg a‖ / (2 * (C₁ + 1)) :=
    lt_of_lt_of_le hsδ ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hord, hKdiff⟩ := hbd s hs0 hsδ₁
  have hK_ge : ‖cuspIOuterConst hg a‖ / 2 ≤ ‖cuspIOuterConstAt hg a s‖ := by
    have htri := norm_sub_norm_le (cuspIOuterConst hg a) (cuspIOuterConstAt hg a s)
    rw [norm_sub_rev] at htri
    have hmul : C₁ * ‖s‖ < ‖cuspIOuterConst hg a‖ / 2 := by
      have h1 : C₁ * ‖s‖ ≤ (C₁ + 1) * ‖s‖ := by nlinarith
      have h2 : (C₁ + 1) * ‖s‖ < ‖cuspIOuterConst hg a‖ / 2 := by
        rw [lt_div_iff₀ (by positivity)] at hs_K; linarith
      linarith
    linarith
  have hKat_ne : cuspIOuterConstAt hg a s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hlead_diff : ‖Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConstAt hg a s -
      cuspILeadingConst hg a‖ ≤ C₂ * ‖s‖ := by
    rw [cuspILeadingConst_def]
    have heq : Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConstAt hg a s -
        Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConst hg a =
        -(Complex.I * (Real.sqrt 2 : ℂ)) * (cuspIOuterConstAt hg a s - cuspIOuterConst hg a) /
          (cuspIOuterConstAt hg a s * cuspIOuterConst hg a) := by
      field_simp [hKat_ne, hK0_ne]; ring
    rw [heq, norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), norm_mul]
    have hden_ge : ‖cuspIOuterConst hg a‖ ^ 2 / 2 ≤
        ‖cuspIOuterConstAt hg a s‖ * ‖cuspIOuterConst hg a‖ := by
      calc ‖cuspIOuterConst hg a‖ ^ 2 / 2
          = (‖cuspIOuterConst hg a‖ / 2) * ‖cuspIOuterConst hg a‖ := by ring
        _ ≤ ‖cuspIOuterConstAt hg a s‖ * ‖cuspIOuterConst hg a‖ :=
            mul_le_mul_of_nonneg_right hK_ge hK0_pos.le
    calc Real.sqrt 2 * ‖cuspIOuterConstAt hg a s - cuspIOuterConst hg a‖ /
          (‖cuspIOuterConstAt hg a s‖ * ‖cuspIOuterConst hg a‖)
        ≤ Real.sqrt 2 * (C₁ * ‖s‖) / (‖cuspIOuterConst hg a‖ ^ 2 / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hKdiff (Real.sqrt_nonneg 2))
            (by positivity) hden_ge
      _ = C₂ * ‖s‖ := by dsimp only [C₂]; field_simp [hK0_pos.ne']
  refine ⟨hord, hKat_ne, hlead_diff, fun k ↦ ?_⟩
  have hle := ha.2.monotone (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ k from Nat.zero_le _)
  have htri := norm_sub_norm_le (a k) (-s)
  rw [sub_neg_eq_add, norm_neg] at htri
  linarith

private lemma intervalIntegral_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ r ∈ S, IntervalIntegrable (f r) volume a b) :
    (∫ t in a..b, ∑ r ∈ S, f r t) = ∑ r ∈ S, ∫ t in a..b, f r t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert r s hrs ih =>
    simp_rw [Finset.sum_insert hrs]
    have hsum : IntervalIntegrable (fun t ↦ ∑ k ∈ s, f k t) volume a b := by
      have h := IntervalIntegrable.sum s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      convert h using 1; ext t; simp [Finset.sum_apply]
    rw [intervalIntegral.integral_add (hf r (Finset.mem_insert_self r s)) hsum,
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- Exact integral representation for column `0` of `cuspIA a s`:
`cuspIA a s i 0 = 2 (I √2 / K_s) (s^i / s^(1/2)) ∫_0^1 ((t - 1)^i / √(t(1-t)(2-t))) H_A(t)`. -/
private lemma cuspIA_col0_eq_integral {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ} {s : ℂ}
    (hs : s ≠ 0) (hr : Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s))
    (hKat : cuspIOuterConstAt hg a s ≠ 0) (i : Fin g) :
    cuspIA a s i ⟨0, by omega⟩ =
      2 * (Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConstAt hg a s) *
        (s ^ i.val / s ^ ((1 : ℂ) / 2)) *
        ∫ t in (0 : ℝ)..1,
          (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) *
            ∏ k : Fin (2 * g - 2), (1 - (t : ℂ) * s / (a k + s)) ^ (-(1 / 2 : ℂ)) := by
  have hA_col : ∀ r : Fin g,
      Hyperelliptic.periodA 1 (cuspIShiftedRoots a s) r ⟨0, by omega⟩ =
        -Hyperelliptic.evenCutPeriod 1 (cuspIShiftedRoots a s) r ⟨0, by omega⟩ := fun r ↦ by
    rw [Hyperelliptic.periodA_eq_neg_sum_evenCutPeriod one_ne_zero hr r ⟨0, by omega⟩]
    have hfilt : (Finset.univ.filter fun j : Fin g ↦ j ≤ (⟨0, by omega⟩ : Fin g)) =
        {⟨0, by omega⟩} := by
      ext j; simp [Fin.ext_iff, Fin.le_def]
    rw [hfilt, Finset.sum_singleton]
  have hint_even : ∀ r : Fin g, IntervalIntegrable
      (fun t : ℝ ↦ (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩ t) ^ r.val /
        Hyperelliptic.spiralSqrtPlus 1 (cuspIShiftedRoots a s)
          ‖Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩ t‖ *
        Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩ t) volume 0 1 := fun r ↦
    Hyperelliptic.intervalIntegrable_evenCutPeriod one_ne_zero hr r ⟨0, by omega⟩
  rw [cuspIA_def, Matrix.mul_apply]
  simp_rw [hA_col, Hyperelliptic.evenCutPeriod_apply]
  have hpull : (∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r *
      -(2 * ∫ t in (0 : ℝ)..1,
          (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * 0, by omega⟩ t) ^ r.val /
            Hyperelliptic.spiralSqrtPlus 1 (cuspIShiftedRoots a s)
              ‖Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * 0, by omega⟩ t‖ *
            Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * 0, by omega⟩ t)) =
      -2 * ∫ t in (0 : ℝ)..1,
        (∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r *
            (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩ t) ^ r.val) /
          Hyperelliptic.spiralSqrtPlus 1 (cuspIShiftedRoots a s)
            ‖Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩ t‖ *
          Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩ t := by
    have hrew : ∀ r : Fin g,
        Hyperelliptic.shiftMatrix g s i r *
          -(2 * ∫ t in (0 : ℝ)..1,
              (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * 0, by omega⟩ t) ^ r.val /
                Hyperelliptic.spiralSqrtPlus 1 (cuspIShiftedRoots a s)
                  ‖Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * 0, by omega⟩ t‖ *
                Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * 0, by omega⟩ t) =
          -2 * ∫ t in (0 : ℝ)..1, Hyperelliptic.shiftMatrix g s i r *
              ((Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩ t) ^ r.val /
                Hyperelliptic.spiralSqrtPlus 1 (cuspIShiftedRoots a s)
                  ‖Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩ t‖ *
                Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨0, by omega⟩ t) := fun r ↦ by
      rw [intervalIntegral.integral_const_mul]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [← intervalIntegral_finset_sum Finset.univ fun r _ ↦ (hint_even r).const_mul _]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hpull, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hs_half_ne : s ^ ((1 : ℂ) / 2) ≠ 0 := cuspISqrt_ne_zero hs
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp ae_Ioo_uIoc_zero_one] with t ht_imp hmem
  have ht : t ∈ Ioo (0 : ℝ) 1 := ht_imp hmem
  have hshift : (∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r *
      (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩ t) ^ r.val) =
      (((t - 1 : ℝ) : ℂ) ^ i.val) * s ^ i.val := by
    have hmv := congrFun (Hyperelliptic.shiftMatrix_mulVec_monomialVec g s
      (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩ t)) i
    simp only [Matrix.mulVec, dotProduct, Hyperelliptic.monomialVec_apply] at hmv
    rw [hmv, spiralSeg_cuspIShifted_zero hg a s t]
    rw [show (t : ℂ) * s - s = ((t - 1 : ℝ) : ℂ) * s by push_cast; ring, mul_pow]
  have hnorm_seg : ‖Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨0, by omega⟩ t‖ = t * ‖s‖ := by
    rw [spiralSeg_cuspIShifted_zero hg a s t, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1]
  have hrad_ne : (Real.sqrt (t * (1 - t) * (2 - t)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (by linarith [ht.2]))).ne'
  have hprod_ne : (∏ k : Fin (2 * g - 2), (1 - (t : ℂ) * s / (a k + s)) ^ ((1 : ℂ) / 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ cpow_half_one_sub_ne_zero ?_
    have hlt : ‖cuspIShiftedRoots a s ⟨1, by omega⟩‖ <
        ‖cuspIShiftedRoots a s ⟨k.val + 3, by omega⟩‖ :=
      hr (show (⟨1, by omega⟩ : Fin (2 * g + 1)) < ⟨k.val + 3, by omega⟩ from by
        change 1 < k.val + 3; omega)
    rw [cuspIShiftedRoots_one (by omega), cuspIShiftedRoots_add_three] at hlt
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
      div_lt_one ((norm_pos_iff.mpr hs).trans hlt)]
    nlinarith [ht.2, norm_pos_iff.mpr hs]
  have hprod_inv : (∏ k : Fin (2 * g - 2), (1 - (t : ℂ) * s / (a k + s)) ^ (-(1 / 2 : ℂ))) =
      (∏ k : Fin (2 * g - 2), (1 - (t : ℂ) * s / (a k + s)) ^ ((1 : ℂ) / 2))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ cpow_neg_half_eq_inv _
  rw [hshift, hnorm_seg, spiralSegDeriv_cuspIShifted_zero hg a s t,
    spiralSqrtPlus_cuspIShifted_even hg hs hr ht, hprod_inv, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hs, hs_half_ne, hKat, hsq2_ne, hrad_ne, hprod_ne, hI_ne]
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  ring

/-- Exact integral representation for column `0` of `cuspIB a s`. -/
private lemma cuspIB_col0_eq_integral {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ} {s : ℂ}
    (hs : s ≠ 0) (hr : Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s))
    (hKat : cuspIOuterConstAt hg a s ≠ 0) (i : Fin g) :
    cuspIB a s i ⟨0, by omega⟩ =
      2 * (-1 : ℂ) ^ i.val * Complex.I *
        (Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConstAt hg a s) *
        (s ^ i.val / s ^ ((1 : ℂ) / 2)) *
        ∫ u in (0 : ℝ)..1,
          (((u - 1) ^ i.val / Real.sqrt (u * (1 - u) * (2 - u)) : ℝ) : ℂ) *
            ∏ k : Fin (2 * g - 2),
              (1 - ((2 - u : ℝ) : ℂ) * s / (a k + s)) ^ (-(1 / 2 : ℂ)) := by
  have hint_B : ∀ r : Fin g, IntervalIntegrable
      (fun t : ℝ ↦ (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨1, by omega⟩ t) ^ r.val /
        Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s)
          (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨1, by omega⟩ t) *
        Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨1, by omega⟩ t) volume 0 1 := fun r ↦
    Hyperelliptic.intervalIntegrable_periodB one_ne_zero hr r ⟨0, by omega⟩
  rw [cuspIB_def, Matrix.mul_apply]
  simp_rw [Hyperelliptic.periodB_apply]
  have hpull : (∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r *
      (-2 * ∫ t in (0 : ℝ)..1,
          (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * 0 + 1, by omega⟩ t) ^ r.val /
            Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s)
              (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * 0 + 1, by omega⟩ t) *
            Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * 0 + 1, by omega⟩ t)) =
      -2 * ∫ t in (0 : ℝ)..1,
        (∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r *
            (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨1, by omega⟩ t) ^ r.val) /
          Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s)
            (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨1, by omega⟩ t) *
          Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨1, by omega⟩ t := by
    have hrew : ∀ r : Fin g,
        Hyperelliptic.shiftMatrix g s i r *
          (-2 * ∫ t in (0 : ℝ)..1,
              (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * 0 + 1, by omega⟩ t) ^ r.val /
                Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s)
                  (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * 0 + 1, by omega⟩ t) *
                Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * 0 + 1, by omega⟩ t) =
          -2 * ∫ t in (0 : ℝ)..1, Hyperelliptic.shiftMatrix g s i r *
              ((Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨1, by omega⟩ t) ^ r.val /
                Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s)
                  (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨1, by omega⟩ t) *
                Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨1, by omega⟩ t) := fun r ↦ by
      rw [intervalIntegral.integral_const_mul]; ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [← intervalIntegral_finset_sum Finset.univ fun r _ ↦ (hint_B r).const_mul _]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hpull]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ (∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r *
        (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨1, by omega⟩ t) ^ r.val) /
      Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s)
        (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨1, by omega⟩ t) *
      Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨1, by omega⟩ t)
    (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hs_half_ne : s ^ ((1 : ℂ) / 2) ≠ 0 := cuspISqrt_ne_zero hs
  have hsq2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp ae_Ioo_uIoc_zero_one] with u hu_imp hmem
  have hu : u ∈ Ioo (0 : ℝ) 1 := hu_imp hmem
  have h1u : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  have hshift : (∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r *
      (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨1, by omega⟩ (1 - u)) ^ r.val) =
      (-1 : ℂ) ^ i.val * (((u - 1 : ℝ) : ℂ) ^ i.val) * s ^ i.val := by
    have hmv := congrFun (Hyperelliptic.shiftMatrix_mulVec_monomialVec g s
      (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨1, by omega⟩ (1 - u))) i
    simp only [Matrix.mulVec, dotProduct, Hyperelliptic.monomialVec_apply] at hmv
    rw [hmv, spiralSeg_cuspIShifted_one hg a s (1 - u)]
    rw [show ((1 + (1 - u) : ℝ) : ℂ) * s - s = (-1 : ℂ) * ((u - 1 : ℝ) : ℂ) * s by
      push_cast; ring, mul_pow, mul_pow]
  have hrad_eq : (1 - u) * (1 + (1 - u)) * (1 - (1 - u)) = u * (1 - u) * (2 - u) := by ring
  have hrad_ne : (Real.sqrt (u * (1 - u) * (2 - u)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (mul_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) (by linarith [hu.2]))).ne'
  have hprod_ne : (∏ k : Fin (2 * g - 2),
      (1 - ((2 - u : ℝ) : ℂ) * s / (a k + s)) ^ ((1 : ℂ) / 2)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ cpow_half_one_sub_ne_zero ?_
    have hlt : ‖cuspIShiftedRoots a s ⟨2, by omega⟩‖ <
        ‖cuspIShiftedRoots a s ⟨k.val + 3, by omega⟩‖ :=
      hr (show (⟨2, by omega⟩ : Fin (2 * g + 1)) < ⟨k.val + 3, by omega⟩ from by
        change 2 < k.val + 3; omega)
    rw [cuspIShiftedRoots_two (by omega), cuspIShiftedRoots_add_three, norm_mul,
      Complex.norm_ofNat] at hlt
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hu.2]),
      div_lt_one ((by positivity : (0 : ℝ) < 2 * ‖s‖).trans hlt)]
    nlinarith [hu.1, norm_pos_iff.mpr hs]
  have hprod_inv : (∏ k : Fin (2 * g - 2),
      (1 - ((2 - u : ℝ) : ℂ) * s / (a k + s)) ^ (-(1 / 2 : ℂ))) =
      (∏ k : Fin (2 * g - 2),
        (1 - ((2 - u : ℝ) : ℂ) * s / (a k + s)) ^ ((1 : ℂ) / 2))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ cpow_neg_half_eq_inv _
  rw [hshift, spiralSeg_cuspIShifted_one hg a s (1 - u),
    spiralSegDeriv_cuspIShifted_one hg a s (1 - u),
    spiralSqrt_cuspIShifted_odd hg hs hr h1u, hrad_eq,
    show (1 + (1 - u) : ℝ) = 2 - u by ring, hprod_inv, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one]
  field_simp [hs, hs_half_ne, hKat, hsq2_ne, hrad_ne, hprod_ne]
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  push_cast; ring

private lemma cuspI_col0_perturbation_bound {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i : Fin g)
    (c_t : ℝ → ℝ) (hc_cont : Continuous c_t) (hc_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖c_t t‖ ≤ 2) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s) ∧
      cuspIOuterConstAt hg a s ≠ 0 ∧
      ‖2 * (Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConstAt hg a s) *
          (∫ t in (0 : ℝ)..1,
            (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) *
              ∏ k : Fin (2 * g - 2), (1 - (c_t t : ℂ) * s / (a k + s)) ^ (-(1 / 2 : ℂ))) -
        cuspILeadingConst hg a * (cuspIMoment i.val : ℂ)‖ ≤ C * ‖s‖ := by
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hK⟩ := cuspI_outerConstAt_ne_zero_of_bound hg ha hslit
  set a0 := ‖a ⟨0, by omega⟩‖
  have ha0_pos : 0 < a0 := ha.1 ⟨0, by omega⟩
  set δ := min δ₀ (min (a0 / 8) 1)
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (by positivity) one_pos)
  set N : ℝ := ((2 * g - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * g - 2) * (4 / a0)
  set I_abs : ℝ := ∫ t in (0 : ℝ)..1, |(t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t))|
  have hI_abs_nn : 0 ≤ I_abs :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  set L0 := ‖cuspILeadingConst hg a‖
  set C := (L0 + C₀) * (2 * N * I_abs) + C₀ * |cuspIMoment i.val|
  refine ⟨δ, hδ, C, by positivity, fun s hs0 hsδ ↦ ?_⟩
  have hsδ₀ : ‖s‖ < δ₀ := lt_of_lt_of_le hsδ (min_le_left _ _)
  have hs_a : ‖s‖ < a0 / 8 := lt_of_lt_of_le hsδ ((min_le_right _ _).trans (min_le_left _ _))
  have hs_1 : ‖s‖ < 1 := lt_of_lt_of_le hsδ ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hord, hKat_ne, hLdiff, hage⟩ := hK s hs0 hsδ₀
  refine ⟨hord, hKat_ne, ?_⟩
  let P : ℝ → ℂ := fun t ↦
    ∏ k : Fin (2 * g - 2), (1 - (c_t t : ℂ) * s / (a k + s)) ^ (-(1 / 2 : ℂ))
  have hw_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin (2 * g - 2),
      ‖(c_t t : ℂ) * s / (a k + s)‖ ≤ (4 / a0) * ‖s‖ ∧ ‖(c_t t : ℂ) * s / (a k + s)‖ ≤ 1 / 2 := by
    intro t ht k
    have hle_ak : a0 / 2 ≤ ‖a k + s‖ := by
      have h1 := ha.2.monotone (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ k from Nat.zero_le _)
      linarith [hage k]
    have hnum : ‖(c_t t : ℂ) * s‖ ≤ 2 * ‖s‖ := by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hc_bd t ht) (norm_nonneg s)
    have hdiv : ‖(c_t t : ℂ) * s / (a k + s)‖ ≤ (4 / a0) * ‖s‖ := by
      rw [norm_div]
      calc ‖(c_t t : ℂ) * s‖ / ‖a k + s‖
          ≤ (2 * ‖s‖) / (a0 / 2) := div_le_div₀ (by positivity) hnum (by positivity) hle_ak
        _ = (4 / a0) * ‖s‖ := by field_simp [ha0_pos.ne']; ring
    exact ⟨hdiv, hdiv.trans (by rw [mul_comm, ← le_div_iff₀ (by positivity)]; linarith)⟩
  have hP_sub : ∀ t ∈ Icc (0 : ℝ) 1, ‖P t - 1‖ ≤ N * ‖s‖ := fun t ht ↦ by
    have h := norm_prod_cpow_neg_half_sub_one_le (Finset.univ : Finset (Fin (2 * g - 2)))
      (M := (4 / a0) * ‖s‖) (by positivity) (fun k _ ↦ (hw_le t ht k).2)
      (fun k _ ↦ (hw_le t ht k).1)
    simpa [P, N, mul_assoc] using h
  have hP_cont : ContinuousOn P (Icc 0 1) := by
    refine continuousOn_finsetProd _ fun k _ ↦ fun t ht ↦ ?_
    have hlt : ‖(c_t t : ℂ) * s / (a k + s)‖ < 1 := lt_of_le_of_lt (hw_le t ht k).2 (by norm_num)
    have hd : ContinuousAt (fun z : ℂ ↦ z ^ (-(1 / 2 : ℂ)))
        ((1 : ℂ) - (c_t t : ℂ) * s / (a k + s)) :=
      ((hasDerivAt_id ((1 : ℂ) - (c_t t : ℂ) * s / (a k + s))).cpow_const (c := -(1 / 2 : ℂ))
        (one_sub_mem_slitPlane_of_norm_lt_one hlt)).continuousAt
    have harg : Continuous fun u : ℝ ↦ (1 : ℂ) - (c_t u : ℂ) * s / (a k + s) :=
      continuous_const.sub
        (((Complex.continuous_ofReal.comp hc_cont).mul continuous_const).div_const _)
    exact (hd.comp (x := t) harg.continuousAt).continuousWithinAt
  have hbase_int : IntervalIntegrable
      (fun t : ℝ ↦ (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ))
      volume 0 1 :=
    ⟨Complex.ofRealCLM.integrable_comp (intervalIntegrable_cuspI_moment i.val).1,
      Complex.ofRealCLM.integrable_comp (intervalIntegrable_cuspI_moment i.val).2⟩
  have hfull_int : IntervalIntegrable
      (fun t : ℝ ↦ (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) * P t)
      volume 0 1 := by
    have hcont_u : ContinuousOn P (uIcc 0 1) := by rwa [Set.uIcc_of_le zero_le_one]
    exact hbase_int.mul_continuousOn hcont_u
  have hdiff_int : IntervalIntegrable
      (fun t : ℝ ↦ (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) * (P t - 1))
      volume 0 1 := (hfull_int.sub hbase_int).congr fun _ _ ↦ by ring
  have hint_err : ‖(∫ t in (0 : ℝ)..1,
      (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) * P t) -
      (∫ t in (0 : ℝ)..1,
        (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ))‖ ≤ N * I_abs * ‖s‖ := by
    rw [← intervalIntegral.integral_sub hfull_int hbase_int]
    have hcongr : (∫ t in (0 : ℝ)..1,
        ((((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) * P t -
          (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ))) =
        ∫ t in (0 : ℝ)..1,
          (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) * (P t - 1) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hcongr]
    calc ‖∫ t in (0 : ℝ)..1,
            (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) * (P t - 1)‖
        ≤ ∫ t in (0 : ℝ)..1,
            ‖(((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) * (P t - 1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1,
            (N * ‖s‖) * |(t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t))| := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one hdiff_int.norm
            ((intervalIntegrable_cuspI_moment i.val).abs.const_mul _) ?_
          filter_upwards [ae_Ioo_Icc_zero_one] with t ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hP_sub t (Ioo_subset_Icc_self ht)) (abs_nonneg _)
      _ = N * I_abs * ‖s‖ := by rw [intervalIntegral.integral_const_mul]; dsimp only [I_abs]; ring
  set L_s := Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConstAt hg a s
  have hLs_le : ‖L_s‖ ≤ L0 + C₀ := by
    have htri := norm_sub_norm_le L_s (cuspILeadingConst hg a)
    dsimp only [L0]
    nlinarith
  have hbase_val : 2 * (∫ t in (0 : ℝ)..1,
      (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ)) =
      (cuspIMoment i.val : ℂ) := by
    rw [intervalIntegral.integral_ofReal, cuspIMoment_def, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hsplit : 2 * L_s * (∫ t in (0 : ℝ)..1,
        (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) * P t) -
      cuspILeadingConst hg a * (cuspIMoment i.val : ℂ) =
      L_s * (2 * ((∫ t in (0 : ℝ)..1,
          (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) * P t) -
        (∫ t in (0 : ℝ)..1,
          (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ)))) +
      (L_s - cuspILeadingConst hg a) * (cuspIMoment i.val : ℂ) := by
    rw [← hbase_val]; ring
  rw [hsplit]
  calc ‖L_s * (2 * ((∫ t in (0 : ℝ)..1,
            (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) * P t) -
          (∫ t in (0 : ℝ)..1,
            (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ)))) +
        (L_s - cuspILeadingConst hg a) * (cuspIMoment i.val : ℂ)‖
      ≤ ‖L_s‖ * (2 * ‖(∫ t in (0 : ℝ)..1,
            (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) * P t) -
          (∫ t in (0 : ℝ)..1,
            (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ))‖) +
        ‖L_s - cuspILeadingConst hg a‖ * |cuspIMoment i.val| := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (L0 + C₀) * (2 * (N * I_abs * ‖s‖)) + (C₀ * ‖s‖) * |cuspIMoment i.val| :=
        add_le_add
          (mul_le_mul hLs_le (mul_le_mul_of_nonneg_left hint_err zero_le_two)
            (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_right hLdiff (abs_nonneg _))
    _ = C * ‖s‖ := by dsimp only [C]; ring

/-- **Column-`0` $A$-period asymptotic (Lemmas 5.2 & 6.1)**: for every `i : Fin g`,
`cuspIA a s i 0 = cuspILeadingConst hg a * cuspIMoment i * (s^i / s^(1/2)) + O(‖s‖^(i + 1/2))`. -/
theorem cuspI_periodA_col0_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i : Fin g) :
    (fun s : ℂ ↦ cuspIA a s i ⟨0, by omega⟩ -
        cuspILeadingConst hg a * (cuspIMoment i.val : ℂ) * (s ^ i.val / s ^ ((1 : ℂ) / 2)))
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((i.val : ℝ) + 1 / 2) := by
  obtain ⟨δ, hδ, C, _, hbd⟩ := cuspI_col0_perturbation_bound hg ha hslit i id continuous_id
    (fun t ht ↦ by rw [id_eq, Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2])
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s hs_ne hball
  rw [mem_ball_zero_iff] at hball
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  obtain ⟨hord, hKat, hle⟩ := hbd s hs0 hball
  rw [cuspIA_col0_eq_integral hg hs_ne hord hKat i, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
  have hfac : 2 * (Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConstAt hg a s) *
        (s ^ i.val / s ^ ((1 : ℂ) / 2)) *
        (∫ t in (0 : ℝ)..1,
          (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) *
            ∏ k : Fin (2 * g - 2), (1 - (t : ℂ) * s / (a k + s)) ^ (-(1 / 2 : ℂ))) -
        cuspILeadingConst hg a * (cuspIMoment i.val : ℂ) * (s ^ i.val / s ^ ((1 : ℂ) / 2)) =
      (2 * (Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConstAt hg a s) *
        (∫ t in (0 : ℝ)..1,
          (((t - 1) ^ i.val / Real.sqrt (t * (1 - t) * (2 - t)) : ℝ) : ℂ) *
            ∏ k : Fin (2 * g - 2), (1 - (t : ℂ) * s / (a k + s)) ^ (-(1 / 2 : ℂ))) -
        cuspILeadingConst hg a * (cuspIMoment i.val : ℂ)) * (s ^ i.val / s ^ ((1 : ℂ) / 2)) := by
    ring
  rw [hfac, norm_mul, norm_pow_div_cpow_half hs_ne i.val]
  calc _ ≤ (C * ‖s‖) * ‖s‖ ^ ((i.val : ℝ) - 1 / 2) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs0.le _)
    _ = C * ‖s‖ ^ ((i.val : ℝ) + 1 / 2) := by
        have hrpow : ‖s‖ * ‖s‖ ^ ((i.val : ℝ) - 1 / 2) = ‖s‖ ^ ((i.val : ℝ) + 1 / 2) := by
          rw [show (i.val : ℝ) + 1 / 2 = 1 + ((i.val : ℝ) - 1 / 2) by ring,
            Real.rpow_add hs0, Real.rpow_one]
        rw [mul_assoc, hrpow]

/-- Leading asymptotic of `cuspIA a s 0 0`:
`cuspIA a s 0 0 = cuspILeadingConst hg a * cuspIConstC5 * (s^(1/2))⁻¹ + O(‖s‖^(1/2))`. -/
theorem cuspI_periodA_zero_zero_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun s : ℂ ↦ cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩ -
        cuspILeadingConst hg a * (cuspIConstC5 : ℂ) * (s ^ ((1 : ℂ) / 2))⁻¹)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((1 : ℝ) / 2) := by
  simpa [cuspIMoment_zero, one_div] using cuspI_periodA_col0_isBigO hg ha hslit ⟨0, by omega⟩

/-- Leading magnitude of `cuspIA a s 0 0` in `s`:
`‖cuspIA a s 0 0‖ * ‖s‖^(1/2) → cuspIConstC5 / √‖outerPoly a 0‖`. -/
theorem cuspI_periodA_zero_zero_norm_tendsto_s {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    Tendsto (fun s : ℂ ↦ ‖cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩‖ * ‖s‖ ^ ((1 : ℝ) / 2))
      (𝓝[≠] (0 : ℂ)) (𝓝 (cuspIConstC5 / Real.sqrt ‖outerPoly a 0‖)) := by
  have hmul : (fun s : ℂ ↦ cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩ * s ^ ((1 : ℂ) / 2) -
      cuspILeadingConst hg a * (cuspIConstC5 : ℂ)) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
    have h1 := (cuspI_periodA_zero_zero_isBigO hg ha hslit).mul
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s : ℂ ↦ by
        rw [one_mul, norm_cpow_half_eq_rpow,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg s) _)]))
    refine h1.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs_ne
      have hsh_ne : s ^ ((1 : ℂ) / 2) ≠ 0 := cuspISqrt_ne_zero hs_ne
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ hsh_ne, mul_one]
    · filter_upwards [self_mem_nhdsWithin] with s hs_ne
      have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
      rw [← Real.rpow_add hs0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hlim : Tendsto (fun s : ℂ ↦ cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩ * s ^ ((1 : ℂ) / 2))
      (𝓝[≠] (0 : ℂ)) (𝓝 (cuspILeadingConst hg a * (cuspIConstC5 : ℂ))) := by
    have h0 := hmul.trans_tendsto
      (by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
    simpa using h0.add_const (cuspILeadingConst hg a * (cuspIConstC5 : ℂ))
  have hnorm_lead : ‖cuspILeadingConst hg a‖ = (Real.sqrt ‖outerPoly a 0‖)⁻¹ := by
    have hsq : ‖cuspILeadingConst hg a‖ ^ 2 = ‖outerPoly a 0‖⁻¹ := by
      rw [← norm_pow, cuspILeadingConst_sq hg ha, norm_inv]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_inv]
  have hlim_n := hlim.norm
  rw [norm_mul, hnorm_lead, Complex.norm_real, Real.norm_eq_abs, abs_of_pos cuspIConstC5_pos,
    inv_mul_eq_div] at hlim_n
  exact hlim_n.congr fun s ↦ by rw [norm_mul, norm_cpow_half_eq_rpow]

/-- `cuspIA a s 0 0` is eventually nonzero as `s → 0` (`s ≠ 0`). -/
theorem cuspI_periodA_zero_zero_eventually_ne_zero {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    ∀ᶠ s : ℂ in 𝓝[≠] (0 : ℂ), cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
  have hpos : 0 < cuspIConstC5 / Real.sqrt ‖outerPoly a 0‖ :=
    div_pos cuspIConstC5_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr (outerPoly_zero_ne_zero ha)))
  filter_upwards [(cuspI_periodA_zero_zero_norm_tendsto_s hg ha hslit).eventually
    (Ioi_mem_nhds hpos)] with s hgt h0
  rw [h0, norm_zero, zero_mul] at hgt; exact lt_irrefl 0 hgt

/-- Reciprocal bound `(cuspIA a s 0 0)⁻¹ = O(‖s‖^(1/2))` as `s → 0`. -/
theorem cuspI_periodA_zero_zero_inv_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun s : ℂ ↦ (cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((1 : ℝ) / 2) := by
  set L := cuspIConstC5 / Real.sqrt ‖outerPoly a 0‖
  have hL : 0 < L :=
    div_pos cuspIConstC5_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr (outerPoly_zero_ne_zero ha)))
  refine Asymptotics.IsBigO.of_bound (2 / L) ?_
  filter_upwards [self_mem_nhdsWithin,
    (cuspI_periodA_zero_zero_norm_tendsto_s hg ha hslit).eventually
      (Ioi_mem_nhds (half_lt_self hL))] with s hs_ne hgt
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  have hpow_pos : 0 < ‖s‖ ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hs0 _
  rw [norm_inv, Real.norm_of_nonneg hpow_pos.le]
  have h1 := inv_anti₀ (half_pos hL) hgt.le
  rw [show (L / 2)⁻¹ = 2 / L by field_simp [hL.ne'], mul_inv] at h1
  calc ‖cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩‖⁻¹
      = (‖cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩‖⁻¹ * (‖s‖ ^ ((1 : ℝ) / 2))⁻¹) *
          ‖s‖ ^ ((1 : ℝ) / 2) := by field_simp [hpow_pos.ne']
    _ ≤ (2 / L) * ‖s‖ ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right h1 hpow_pos.le

/-- Sub-diagonal asymptotic `cuspIA a s i.succ 0 - cuspIStarCol hg a s i = O(‖s‖^(i + 3/2))`. -/
theorem cuspI_periodA_succ_zero_sub_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i : Fin (g - 1)) :
    (fun s : ℂ ↦ cuspIA a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ - cuspIStarCol hg a s i)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((i.val : ℝ) + 3 / 2) := by
  have h := cuspI_periodA_col0_isBigO hg ha hslit ⟨i.val + 1, by omega⟩
  simpa only [cuspIStarCol_def, Nat.cast_add, Nat.cast_one, add_assoc,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using h

/-- **Column-`0` $B$-period asymptotic (Lemmas 5.3 & 6.2)**: for every `i : Fin g`,
`cuspIB a s i 0 = (-1)^i * I * L_0 * M_i * (s^i / s^(1/2)) + O(‖s‖^(i + 1/2))`. -/
theorem cuspI_periodB_col0_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i : Fin g) :
    (fun s : ℂ ↦ cuspIB a s i ⟨0, by omega⟩ -
        (-1 : ℂ) ^ i.val * Complex.I * cuspILeadingConst hg a * (cuspIMoment i.val : ℂ) *
          (s ^ i.val / s ^ ((1 : ℂ) / 2)))
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((i.val : ℝ) + 1 / 2) := by
  obtain ⟨δ, hδ, C, _, hbd⟩ := cuspI_col0_perturbation_bound hg ha hslit i (fun u ↦ 2 - u)
    (continuous_const.sub continuous_id)
    (fun u hu ↦ by rw [Real.norm_eq_abs, abs_of_pos (by linarith [hu.2])]; linarith [hu.1])
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s hs_ne hball
  rw [mem_ball_zero_iff] at hball
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  obtain ⟨hord, hKat, hle⟩ := hbd s hs0 hball
  rw [cuspIB_col0_eq_integral hg hs_ne hord hKat i, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
  have hfac : 2 * (-1 : ℂ) ^ i.val * Complex.I *
        (Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConstAt hg a s) *
        (s ^ i.val / s ^ ((1 : ℂ) / 2)) *
        (∫ u in (0 : ℝ)..1,
          (((u - 1) ^ i.val / Real.sqrt (u * (1 - u) * (2 - u)) : ℝ) : ℂ) *
            ∏ k : Fin (2 * g - 2),
              (1 - ((2 - u : ℝ) : ℂ) * s / (a k + s)) ^ (-(1 / 2 : ℂ))) -
        (-1 : ℂ) ^ i.val * Complex.I * cuspILeadingConst hg a * (cuspIMoment i.val : ℂ) *
          (s ^ i.val / s ^ ((1 : ℂ) / 2)) =
      ((-1 : ℂ) ^ i.val * Complex.I) *
        (2 * (Complex.I * (Real.sqrt 2 : ℂ) / cuspIOuterConstAt hg a s) *
          (∫ u in (0 : ℝ)..1,
            (((u - 1) ^ i.val / Real.sqrt (u * (1 - u) * (2 - u)) : ℝ) : ℂ) *
              ∏ k : Fin (2 * g - 2),
                (1 - ((2 - u : ℝ) : ℂ) * s / (a k + s)) ^ (-(1 / 2 : ℂ))) -
          cuspILeadingConst hg a * (cuspIMoment i.val : ℂ)) *
        (s ^ i.val / s ^ ((1 : ℂ) / 2)) := by
    ring
  rw [hfac, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_I,
    mul_one, one_mul, norm_pow_div_cpow_half hs_ne i.val]
  calc _ ≤ (C * ‖s‖) * ‖s‖ ^ ((i.val : ℝ) - 1 / 2) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs0.le _)
    _ = C * ‖s‖ ^ ((i.val : ℝ) + 1 / 2) := by
        have hrpow : ‖s‖ * ‖s‖ ^ ((i.val : ℝ) - 1 / 2) = ‖s‖ ^ ((i.val : ℝ) + 1 / 2) := by
          rw [show (i.val : ℝ) + 1 / 2 = 1 + ((i.val : ℝ) - 1 / 2) by ring,
            Real.rpow_add hs0, Real.rpow_one]
        rw [mul_assoc, hrpow]

/-- Exact column-`0` relation `cuspIB a s i 0 = (-1)^i * I * cuspIA a s i 0 + O(‖s‖^(i + 1/2))`
(Lemmas 5.3 and 6.2). -/
theorem cuspI_periodB_col0_sub_mul_periodA_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i : Fin g) :
    (fun s : ℂ ↦ cuspIB a s i ⟨0, by omega⟩ -
        (-1 : ℂ) ^ i.val * Complex.I * cuspIA a s i ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((i.val : ℝ) + 1 / 2) := by
  have hB := cuspI_periodB_col0_isBigO hg ha hslit i
  have hA := (cuspI_periodA_col0_isBigO hg ha hslit i).const_mul_left ((-1 : ℂ) ^ i.val * Complex.I)
  exact (hB.sub hA).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

/-- Exact ratio `cuspIB a s 0 0 / cuspIA a s 0 0 = I + O(‖s‖)` as `s → 0`. -/
theorem cuspI_periodB_div_periodA_zero_zero_isBigO_s {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun s : ℂ ↦ cuspIB a s ⟨0, by omega⟩ ⟨0, by omega⟩ /
        cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩ - Complex.I)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ := by
  have hsub : (fun s : ℂ ↦ cuspIB a s ⟨0, by omega⟩ ⟨0, by omega⟩ -
      Complex.I * cuspIA a s ⟨0, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((1 : ℝ) / 2) := by
    simpa using cuspI_periodB_col0_sub_mul_periodA_isBigO hg ha hslit ⟨0, by omega⟩
  have hmul := hsub.mul (cuspI_periodA_zero_zero_inv_isBigO hg ha hslit)
  refine hmul.congr' ?_ ?_
  · filter_upwards [cuspI_periodA_zero_zero_eventually_ne_zero hg ha hslit] with s hne
    rw [sub_mul, mul_assoc, mul_inv_cancel₀ hne, mul_one, div_eq_mul_inv]
  · filter_upwards [self_mem_nhdsWithin] with s hs_ne
    have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    rw [← Real.rpow_add hs0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

/-- Exact ratio
`cuspIB a (cuspISqrt lam) 0 0 / cuspIA a (cuspISqrt lam) 0 0 = I + O(‖lam‖^(1/2))`. -/
theorem cuspI_periodB_div_periodA_zero_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) :
    (fun lam : ℂ ↦ cuspIB a (cuspISqrt lam) ⟨0, by omega⟩ ⟨0, by omega⟩ /
        cuspIA a (cuspISqrt lam) ⟨0, by omega⟩ ⟨0, by omega⟩ - Complex.I)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ ((1 : ℝ) / 2) :=
  isBigO_comp_cuspISqrt_norm (cuspI_periodB_div_periodA_zero_zero_isBigO_s hg ha hslit)

/-- Sub-diagonal asymptotic `cuspIB a s i.succ 0 - cuspIDiamondCol hg a s i = O(‖s‖^(i + 3/2))`. -/
theorem cuspI_periodB_succ_zero_sub_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i : Fin (g - 1)) :
    (fun s : ℂ ↦ cuspIB a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ - cuspIDiamondCol hg a s i)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((i.val : ℝ) + 3 / 2) := by
  have h := cuspI_periodB_col0_isBigO hg ha hslit ⟨i.val + 1, by omega⟩
  refine h.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun s ↦ ?_)
  · simp only [cuspIDiamondCol_def, cuspIStarCol_def]; ring
  · push_cast; ring_nf

private lemma isBigO_norm_rpow_of_le {p q : ℝ} (h : q ≤ p) :
    (fun s : ℂ ↦ ‖s‖ ^ p) =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ q := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs_ne hball
  rw [mem_ball_zero_iff] at hball
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hs0 hball.le h

/-- Sub-diagonal bound `cuspIB a s i.succ 0 = O(‖s‖^(i + 1/2))`. -/
theorem cuspI_periodB_succ_zero_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i : Fin (g - 1)) :
    (fun s : ℂ ↦ cuspIB a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((i.val : ℝ) + 1 / 2) := by
  have hsub := (cuspI_periodB_succ_zero_sub_isBigO hg ha hslit i).trans
    (isBigO_norm_rpow_of_le (q := (i.val : ℝ) + 1 / 2) (by linarith))
  have hdiam : (fun s : ℂ ↦ cuspIDiamondCol hg a s i) =O[𝓝[≠] (0 : ℂ)]
      fun s : ℂ ↦ ‖s‖ ^ ((i.val : ℝ) + 1 / 2) := by
    refine Asymptotics.IsBigO.of_bound ‖cuspILeadingConst hg a * (cuspIMoment (i.val + 1) : ℂ)‖ ?_
    filter_upwards [self_mem_nhdsWithin] with s hs_ne
    rw [cuspIDiamondCol_def, cuspIStarCol_def,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg s) _),
      norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_I, one_mul, one_mul,
      norm_mul, norm_pow_div_cpow_half hs_ne (i.val + 1)]
    push_cast; ring_nf; exact le_rfl
  exact (hsub.add hdiam).congr' (Eventually.of_forall fun _ ↦ sub_add_cancel _ _) EventuallyEq.rfl

/-- Uniform sub-diagonal bound `cuspIB a s i.succ 0 = O(‖s‖^(1/2))`. -/
theorem cuspI_periodB_succ_zero_isBigO_half {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i : Fin (g - 1)) :
    (fun s : ℂ ↦ cuspIB a s ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ ((1 : ℝ) / 2) :=
  (cuspI_periodB_succ_zero_isBigO hg ha hslit i).trans
    (isBigO_norm_rpow_of_le (by linarith [Nat.cast_nonneg (α := ℝ) i.val]))

end ColumnZeroAsymp

/-! ### 3. Outer branch factorization, circle shift, and outer-column $A$-period asymptotics -/

section OuterBranchAndPeriodA

theorem evalPoly_cuspIShiftedRoots_add {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (s : ℂ) {x : ℂ} (hx : x ≠ 0) :
    Hyperelliptic.evalPoly 1 (cuspIShiftedRoots a s) (x + s) =
      x ^ 2 * (1 - s ^ 2 / x ^ 2) * Hyperelliptic.evalPoly 1 (cuspNormRoots a) x := by
  rw [evalPoly_cuspIShiftedRoots (by omega : 1 ≤ g), evalPoly_cuspNormRoots]; field_simp [hx]

/-- Raw spiral segment formula for nonzero endpoints where `spiralArg = Complex.arg`. -/
def segRaw (p q : ℂ) (t : ℝ) : ℂ :=
  (((1 - t) * ‖p‖ + t * ‖q‖ : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((1 - t) * p.arg + t * q.arg : ℝ) : ℂ))
/-- Definitional unfolding of `segRaw`. -/
theorem segRaw_def (p q : ℂ) (t : ℝ) : segRaw p q t =
    (((1 - t) * ‖p‖ + t * ‖q‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((1 - t) * p.arg + t * q.arg : ℝ) : ℂ)) := rfl
/-- Raw spiral segment derivative formula for nonzero endpoints. -/
def segDerivRaw (p q : ℂ) (t : ℝ) : ℂ :=
  (((‖q‖ - ‖p‖ : ℝ) : ℂ) + (((1 - t) * ‖p‖ + t * ‖q‖ : ℝ) : ℂ) *
      (Complex.I * ((q.arg - p.arg : ℝ) : ℂ))) *
    Complex.exp (Complex.I * (((1 - t) * p.arg + t * q.arg : ℝ) : ℂ))

private lemma spiralArg_castSucc_eq {n : ℕ} {r : Fin (2 * n + 1) → ℂ} (k : Fin (2 * n))
    (hk0 : 0 < ‖r k.castSucc‖) : Hyperelliptic.spiralArg r k.castSucc = (r k.castSucc).arg := by
  have h0_ne : r k.castSucc ≠ 0 := norm_pos_iff.mp hk0
  rw [Hyperelliptic.spiralArg_def]
  exact ite_eq_right_iff.mpr fun h ↦ by
    have : k.castSucc = 0 := Fin.ext h.1; rw [this, h.2] at h0_ne; exact absurd rfl h0_ne

theorem spiralSeg_eq_segRaw {n : ℕ} {r : Fin (2 * n + 1) → ℂ}
    (k : Fin (2 * n)) (hk0 : 0 < ‖r k.castSucc‖) (t : ℝ) :
    Hyperelliptic.spiralSeg r k t = segRaw (r k.castSucc) (r k.succ) t := by
  rw [Hyperelliptic.spiralSeg_def, segRaw, spiralArg_castSucc_eq k hk0]
  simp [Hyperelliptic.spiralArg_def]

theorem spiralSegDeriv_eq_segDerivRaw {n : ℕ} {r : Fin (2 * n + 1) → ℂ}
    (k : Fin (2 * n)) (hk0 : 0 < ‖r k.castSucc‖) (t : ℝ) :
    Hyperelliptic.spiralSegDeriv r k t = segDerivRaw (r k.castSucc) (r k.succ) t := by
  have harg1 : Hyperelliptic.spiralArg r k.succ = (r k.succ).arg := by
    simp [Hyperelliptic.spiralArg_def]
  rw [Hyperelliptic.spiralSegDeriv_def, segDerivRaw, spiralArg_castSucc_eq k hk0, harg1]; ring

theorem continuousAt_segRaw_pair {w₀ w₁ : ℂ} (hw₀ : w₀ ∈ Complex.slitPlane)
    (hw₁ : w₁ ∈ Complex.slitPlane) (t : ℝ) :
    ContinuousAt (fun p : ℂ × ℝ ↦ segRaw (w₀ + p.1) (w₁ + p.1) p.2) (0, t) ∧
    ContinuousAt (fun p : ℂ × ℝ ↦ segDerivRaw (w₀ + p.1) (w₁ + p.1) p.2) (0, t) := by
  have h0 : ContinuousAt (fun p : ℂ × ℝ ↦ w₀ + p.1) (0, t) := by fun_prop
  have h1 : ContinuousAt (fun p : ℂ × ℝ ↦ w₁ + p.1) (0, t) := by fun_prop
  have ha0 := (Complex.continuousAt_arg (by simpa using hw₀)).comp h0
  have ha1 := (Complex.continuousAt_arg (by simpa using hw₁)).comp h1
  have hn0 := continuous_norm.continuousAt.comp h0
  have hn1 := continuous_norm.continuousAt.comp h1
  have ht : ContinuousAt (fun p : ℂ × ℝ ↦ p.2) (0, t) := continuous_snd.continuousAt
  have hρ := ((continuousAt_const (y := (1 : ℝ))).sub ht).mul hn0 |>.add (ht.mul hn1)
  have hθ := ((continuousAt_const (y := (1 : ℝ))).sub ht).mul ha0 |>.add (ht.mul ha1)
  have hexp := Complex.continuous_exp.continuousAt.comp
    ((continuousAt_const (y := Complex.I)).mul (Complex.continuous_ofReal.continuousAt.comp hθ))
  refine ⟨(Complex.continuous_ofReal.continuousAt.comp hρ).mul hexp, ?_⟩
  exact ((Complex.continuous_ofReal.continuousAt.comp (hn1.sub hn0)).add
    ((Complex.continuous_ofReal.continuousAt.comp hρ).mul
      ((continuousAt_const (y := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt.comp (ha1.sub ha0))))).mul hexp

/-- Continuity of `cutSqrt ... 0` at `s = 0` for outer even branch cuts `j ≥ 1`. -/
private lemma tendsto_cutSqrt_outer_zero {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (j : Fin (g - 1)) (hj : j.val ≠ 0) :
    Tendsto (fun s : ℂ ↦
        Hyperelliptic.cutSqrt
          (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
          (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
          (cuspIShiftedRoots a s ⟨2 * (j.val + 1) + 1, by omega⟩) 0)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (Hyperelliptic.cutSqrt
        (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
        (cuspNormRoots a ⟨2 * j.val + 1, by omega⟩) 0)) := by
  obtain ⟨δ_ord, hδ_ord, hord⟩ := exists_cuspIShiftedRoots_ordered ha
  let w₀ := a ⟨2 * j.val - 1, by omega⟩
  let w₁ := a ⟨2 * j.val, by omega⟩
  have hw₀_pos : 0 < ‖w₀‖ := ha.1 ⟨2 * j.val - 1, by omega⟩
  have hw₀_lt : ‖w₀‖ < ‖w₁‖ := ha.2 (show (⟨2 * j.val - 1, by omega⟩ : Fin (2 * g - 2)) <
    ⟨2 * j.val, by omega⟩ from by change 2 * j.val - 1 < 2 * j.val; omega)
  set δ₀ : ℝ := ‖w₀‖ / 2
  have hδ₀ : 0 < δ₀ := half_pos hw₀_pos
  have hρ_lo : ∀ s : ℂ, ‖s‖ < δ₀ → ∀ t ∈ Icc (0 : ℝ) 1, δ₀ ≤ ‖segRaw (w₀ + s) (w₁ + s) t‖ := by
    intro s hs t ht
    have h0 : δ₀ ≤ ‖w₀ + s‖ := by
      have := norm_sub_norm_le w₀ (-s); rw [sub_neg_eq_add, norm_neg] at this
      dsimp only [δ₀] at hs ⊢; linarith
    have h1 : δ₀ ≤ ‖w₁ + s‖ := by
      have := norm_sub_norm_le w₁ (-s); rw [sub_neg_eq_add, norm_neg] at this
      dsimp only [δ₀] at hs ⊢; linarith
    rw [segRaw, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      abs_of_nonneg (by nlinarith [ht.1, ht.2, h0, h1, hδ₀])]
    nlinarith [ht.1, ht.2, h0, h1]
  set B : ℝ := ((‖w₁‖ + ‖w₀‖ + 2 * δ₀) + (‖w₁‖ + δ₀) * (2 * Real.pi)) / δ₀
  have hlog_lim : Tendsto (fun s : ℂ ↦
      ∫ t in (0 : ℝ)..1, segDerivRaw (w₀ + s) (w₁ + s) t / (0 - segRaw (w₀ + s) (w₁ + s) t))
      (𝓝 0) (𝓝 (∫ t in (0 : ℝ)..1, segDerivRaw w₀ w₁ t / (0 - segRaw w₀ w₁ t))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ₀] with s hs
      rw [mem_ball_zero_iff] at hs
      rw [Set.uIoc_of_le zero_le_one]
      have hc : ContinuousOn (fun t ↦ segDerivRaw (w₀ + s) (w₁ + s) t /
          (0 - segRaw (w₀ + s) (w₁ + s) t)) (Icc 0 1) :=
        (by unfold segDerivRaw; fun_prop : Continuous _).continuousOn.div
          (by unfold segRaw; fun_prop : Continuous _).continuousOn fun t ht ↦ by
            simp [norm_pos_iff.mp (hδ₀.trans_le (hρ_lo s hs t ht))]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ₀] with s hs
      rw [mem_ball_zero_iff] at hs
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      have h0_le : ‖w₀ + s‖ ≤ ‖w₀‖ + δ₀ := (norm_add_le w₀ s).trans (by linarith)
      have h1_le : ‖w₁ + s‖ ≤ ‖w₁‖ + δ₀ := (norm_add_le w₁ s).trans (by linarith)
      have hρ_le : (1 - t) * ‖w₀ + s‖ + t * ‖w₁ + s‖ ≤ ‖w₁‖ + δ₀ := by
        nlinarith [ht'.1, ht'.2, h0_le, h1_le, hw₀_lt]
      have harg_le : |(w₁ + s).arg - (w₀ + s).arg| ≤ 2 * Real.pi := by
        have ha1 := Complex.neg_pi_lt_arg (w₁ + s); have ha2 := Complex.arg_le_pi (w₁ + s)
        have hb1 := Complex.neg_pi_lt_arg (w₀ + s); have hb2 := Complex.arg_le_pi (w₀ + s)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hexp1 : ‖Complex.exp (Complex.I *
          (((1 - t) * (w₀ + s).arg + t * (w₁ + s).arg : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have hd_le : ‖segDerivRaw (w₀ + s) (w₁ + s) t‖ ≤
          (‖w₁‖ + ‖w₀‖ + 2 * δ₀) + (‖w₁‖ + δ₀) * (2 * Real.pi) := by
        rw [segDerivRaw, norm_mul, hexp1, mul_one]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          have := abs_sub ‖w₁ + s‖ ‖w₀ + s‖
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at this; linarith
        · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by nlinarith [ht'.1, ht'.2, norm_nonneg (w₀ + s), norm_nonneg (w₁ + s)])]
          exact mul_le_mul hρ_le harg_le (abs_nonneg _) (by positivity)
      rw [norm_div, zero_sub, norm_neg]
      exact div_le_div₀ (by positivity) hd_le hδ₀ (hρ_lo s hs t ht')
    · refine Eventually.of_forall fun t ht ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hpair := continuousAt_segRaw_pair (hslit ⟨2 * j.val - 1, by omega⟩)
        (hslit ⟨2 * j.val, by omega⟩) t
      have hcomp : ContinuousAt (fun s : ℂ ↦ (s, t)) 0 :=
        continuousAt_id.prodMk continuousAt_const
      have h1 : Tendsto (fun s : ℂ ↦ segDerivRaw (w₀ + s) (w₁ + s) t) (𝓝 0)
          (𝓝 (segDerivRaw w₀ w₁ t)) := by
        simpa [Function.comp_def] using (hpair.2.comp (f := fun s : ℂ ↦ (s, t)) hcomp).tendsto
      have h2 : Tendsto (fun s : ℂ ↦ (0 : ℂ) - segRaw (w₀ + s) (w₁ + s) t) (𝓝 0)
          (𝓝 (0 - segRaw w₀ w₁ t)) :=
        tendsto_const_nhds.sub (by
          simpa [Function.comp_def] using (hpair.1.comp (f := fun s : ℂ ↦ (s, t)) hcomp).tendsto)
      have hne0 : (0 : ℂ) - segRaw w₀ w₁ t ≠ 0 := by
        have hpos := hρ_lo 0 (by simpa using hδ₀) t (Ioc_subset_Icc_self ht)
        simp only [add_zero] at hpos; simp [norm_pos_iff.mp (hδ₀.trans_le hpos)]
      exact h1.div h2 hne0
  have hraw : Tendsto (fun s : ℂ ↦ (0 - (w₁ + s)) * Complex.exp ((1 / 2 : ℂ) *
      ∫ t in (0 : ℝ)..1, segDerivRaw (w₀ + s) (w₁ + s) t / (0 - segRaw (w₀ + s) (w₁ + s) t)))
      (𝓝[≠] (0 : ℂ)) (𝓝 ((0 - w₁) * Complex.exp ((1 / 2 : ℂ) *
        ∫ t in (0 : ℝ)..1, segDerivRaw w₀ w₁ t / (0 - segRaw w₀ w₁ t)))) := by
    have hsub : Tendsto (fun s : ℂ ↦ (0 : ℂ) - (w₁ + s)) (𝓝[≠] (0 : ℂ)) (𝓝 (0 - w₁)) :=
      tendsto_const_nhds.sub (by
        simpa using (tendsto_const_nhds (x := w₁)).add
          ((tendsto_id (x := 𝓝 (0 : ℂ))).mono_left nhdsWithin_le_nhds))
    exact hsub.mul ((Complex.continuous_exp.tendsto _).comp
      ((hlog_lim.mono_left nhdsWithin_le_nhds).const_mul _))
  have hrhs : Hyperelliptic.cutSqrt
      (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
      (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
      (cuspNormRoots a ⟨2 * j.val + 1, by omega⟩) 0 =
      (0 - w₁) * Complex.exp ((1 / 2 : ℂ) *
        ∫ t in (0 : ℝ)..1, segDerivRaw w₀ w₁ t / (0 - segRaw w₀ w₁ t)) := by
    let kj : Fin (2 * (g - 1)) := ⟨2 * j.val, by omega⟩
    have h1 : cuspNormRoots a kj.castSucc = w₀ := by
      have : kj.castSucc = ⟨(⟨2 * j.val - 1, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ :=
        Fin.ext (by dsimp [kj]; omega)
      rw [this, cuspNormRoots_succ]
    have h2 : cuspNormRoots a kj.succ = w₁ := by
      have : kj.succ = ⟨(⟨2 * j.val, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ := rfl
      rw [this, cuspNormRoots_succ]
    have hint_eq : (∫ t in (0 : ℝ)..1, Hyperelliptic.spiralSegDeriv (cuspNormRoots a) kj t /
          (0 - Hyperelliptic.spiralSeg (cuspNormRoots a) kj t)) =
        ∫ t in (0 : ℝ)..1, segDerivRaw w₀ w₁ t / (0 - segRaw w₀ w₁ t) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [spiralSeg_eq_segRaw kj (by rw [h1]; exact hw₀_pos),
          spiralSegDeriv_eq_segDerivRaw kj (by rw [h1]; exact hw₀_pos), h1, h2]
    change Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspNormRoots a) kj)
      (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) kj) (cuspNormRoots a kj.succ) 0 = _
    rw [Hyperelliptic.cutSqrt_def, Hyperelliptic.cutLog_def, h2, hint_eq]
  rw [hrhs]; refine hraw.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ_ord)] with s hs_ne hball
  rw [mem_ball_zero_iff] at hball
  have hrs := hord s (norm_pos_iff.mpr hs_ne) hball
  let kj : Fin (2 * g) := ⟨2 * (j.val + 1), by omega⟩
  have h1 : cuspIShiftedRoots a s kj.castSucc = w₀ + s := by
    have : kj.castSucc = ⟨(⟨2 * j.val - 1, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ :=
      Fin.ext (by dsimp [kj]; omega)
    rw [this, cuspIShiftedRoots_add_three]
  have h2 : cuspIShiftedRoots a s kj.succ = w₁ + s := by
    have : kj.succ = ⟨(⟨2 * j.val, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ :=
      Fin.ext (by dsimp [kj]; omega)
    rw [this, cuspIShiftedRoots_add_three]
  have hpos : 0 < ‖cuspIShiftedRoots a s kj.castSucc‖ :=
    hrs.norm_pos_of_ne_zero fun h ↦ by have := congrArg Fin.val h; simp [kj] at this
  have hint_eq : (∫ t in (0 : ℝ)..1, Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) kj t /
        (0 - Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) kj t)) =
      ∫ t in (0 : ℝ)..1, segDerivRaw (w₀ + s) (w₁ + s) t / (0 - segRaw (w₀ + s) (w₁ + s) t) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [spiralSeg_eq_segRaw kj hpos, spiralSegDeriv_eq_segDerivRaw kj hpos, h1, h2]
  change _ = Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) kj)
    (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) kj) (cuspIShiftedRoots a s kj.succ) 0
  rw [Hyperelliptic.cutSqrt_def, Hyperelliptic.cutLog_def, h2, hint_eq]

/-- Connectedness lemma: a continuous map from a preconnected set into `{1, -1} ⊆ ℂ` taking the
value `1` at one point is identically `1`. -/
theorem eq_one_of_isPreconnected_sq_eq_one {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {q : X → ℂ} (hq : ContinuousOn q S)
    (hsq : ∀ x ∈ S, q x ^ 2 = 1) {x₀ : X} (hx₀ : x₀ ∈ S) (h1 : q x₀ = 1) :
    ∀ x ∈ S, q x = 1 := by
  intro x hx; rcases sq_eq_one_iff.mp (hsq x hx) with h | h
  · exact h
  · exfalso
    obtain ⟨z, _, hz1, hzm1⟩ := (hS.image q hq) (Metric.ball (1 : ℂ) 1) (Metric.ball (-1 : ℂ) 1)
      Metric.isOpen_ball Metric.isOpen_ball
      (fun _ ⟨y, hy, hyz⟩ ↦ by
        subst hyz; rcases sq_eq_one_iff.mp (hsq y hy) with h' | h'
        · exact Or.inl (h' ▸ Metric.mem_ball_self one_pos)
        · exact Or.inr (h' ▸ Metric.mem_ball_self one_pos))
      ⟨1, ⟨x₀, hx₀, h1⟩, Metric.mem_ball_self one_pos⟩
      ⟨-1, ⟨x, hx, h⟩, Metric.mem_ball_self one_pos⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz1 hzm1
    have htri : ‖(1 : ℂ) - (-1 : ℂ)‖ ≤ ‖z - 1‖ + ‖z - (-1 : ℂ)‖ := by
      rw [norm_sub_rev z 1]
      simpa only [sub_add_sub_cancel] using norm_add_le ((1 : ℂ) - z) (z - (-1 : ℂ))
    have : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by norm_num
    linarith

/-- Outer branch factorization on the separating circle `‖x‖ = midRadius (cuspNormRoots a) m`. -/
theorem exists_spiralSqrt_cuspIShifted_outer_circle {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (m : Fin (g - 1)) :
    let R := Hyperelliptic.midRadius (cuspNormRoots a) m
    ∃ δ > 0, ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s) ∧
      ‖s‖ < R / 2 ∧
      (∀ x : ℂ, ‖x‖ = R → ∀ u ∈ Icc (0 : ℝ) 1,
        ‖cuspIShiftedRoots a s ⟨2 * m.val + 3, by omega⟩‖ < ‖x + (u : ℂ) * s‖ ∧
        ‖x + (u : ℂ) * s‖ < ‖cuspIShiftedRoots a s ⟨2 * m.val + 4, by omega⟩‖) ∧
      (∀ x : ℂ, ‖x‖ = R →
        Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (x + s) =
          x * (1 - s ^ 2 / x ^ 2) ^ ((1 : ℂ) / 2) *
            Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x) := by
  intro R
  have hr0 := isOrderedModuli_cuspNormRoots ha
  obtain ⟨δ_ord, hδ_ord, hord⟩ := exists_cuspIShiftedRoots_ordered ha
  have hR_Ioo := Hyperelliptic.midRadius_mem_Ioo hr0 m
  have ha_lo : cuspNormRoots a ⟨2 * m.val + 1, by omega⟩ = a ⟨2 * m.val, by omega⟩ :=
    cuspNormRoots_succ a ⟨2 * m.val, by omega⟩
  have ha_hi : cuspNormRoots a ⟨2 * m.val + 2, by omega⟩ = a ⟨2 * m.val + 1, by omega⟩ :=
    cuspNormRoots_succ a ⟨2 * m.val + 1, by omega⟩
  rw [ha_lo, ha_hi] at hR_Ioo
  have hR_pos : 0 < R := (ha.1 ⟨2 * m.val, by omega⟩).trans hR_Ioo.1
  set gap : ℝ := min (R - ‖a ⟨2 * m.val, by omega⟩‖) (‖a ⟨2 * m.val + 1, by omega⟩‖ - R)
  have hgap : 0 < gap := lt_min (sub_pos.mpr hR_Ioo.1) (sub_pos.mpr hR_Ioo.2)
  set δ_ann : ℝ := min δ_ord (min (R / 2) (gap / 4))
  have hδ_ann : 0 < δ_ann := lt_min hδ_ord (lt_min (half_pos hR_pos) (by positivity))
  have hann_prop : ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ_ann →
      Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s) ∧ ‖s‖ < R / 2 ∧
      ∀ x : ℂ, ‖x‖ = R → ∀ u ∈ Icc (0 : ℝ) 1,
        ‖cuspIShiftedRoots a s ⟨2 * m.val + 3, by omega⟩‖ < ‖x + (u : ℂ) * s‖ ∧
        ‖x + (u : ℂ) * s‖ < ‖cuspIShiftedRoots a s ⟨2 * m.val + 4, by omega⟩‖ := by
    intro s hs0 hs_lt
    have hsR : ‖s‖ < R / 2 := hs_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hsg : ‖s‖ < gap / 4 := hs_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hg1 : gap ≤ R - ‖a ⟨2 * m.val, by omega⟩‖ := min_le_left _ _
    have hg2 : gap ≤ ‖a ⟨2 * m.val + 1, by omega⟩‖ - R := min_le_right _ _
    refine ⟨hord s hs0 (hs_lt.trans_le (min_le_left _ _)), hsR, fun x hx u hu ↦ ?_⟩
    rw [cuspIShiftedRoots_add_three a s ⟨2 * m.val, by omega⟩,
      cuspIShiftedRoots_add_three a s ⟨2 * m.val + 1, by omega⟩]
    have hus : ‖(u : ℂ) * s‖ ≤ ‖s‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact mul_le_of_le_one_left (norm_nonneg s) hu.2
    have h1 := norm_add_le (a ⟨2 * m.val, by omega⟩) s
    have h2 := norm_sub_norm_le x (-((u : ℂ) * s)); rw [sub_neg_eq_add, norm_neg, hx] at h2
    have h3 := norm_add_le x ((u : ℂ) * s); rw [hx] at h3
    have h4 := norm_sub_norm_le (a ⟨2 * m.val +
      1, by omega⟩) (-s); rw [sub_neg_eq_add, norm_neg] at h4
    exact ⟨by linarith, by linarith⟩
  set x₀ : ℂ := (R : ℂ)
  have hx₀_norm : ‖x₀‖ = R := by simp [x₀, abs_of_pos hR_pos]
  have hx₀_ne : x₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hx₀_not : x₀ ∉ Hyperelliptic.spiralBranchCuts (cuspNormRoots a) :=
    Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hr0 m (by
      rw [hx₀_norm, ha_lo, ha_hi]; exact hR_Ioo)
  have hy0_ne : Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x₀ ≠ 0 :=
    Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hr0 hx₀_not
  have hadd_lim : ∀ c : ℂ, Tendsto (fun s : ℂ ↦ c + s) (𝓝[≠] (0 : ℂ)) (𝓝 c) := fun c ↦ by
    simpa using (tendsto_const_nhds (x := c)).add
      ((tendsto_id (x := 𝓝 (0 : ℂ))).mono_left nhdsWithin_le_nhds)
  have hlim_x0 : Tendsto (fun s : ℂ ↦ Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (x₀ + s))
      (𝓝[≠] (0 : ℂ)) (𝓝 (x₀ * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x₀)) := by
    have hray_lim : Tendsto (fun s : ℂ ↦
        Hyperelliptic.raySqrt (cuspIShiftedRoots a s (Fin.last (2 * g)))
          (Hyperelliptic.spiralArg (cuspIShiftedRoots a s) (Fin.last (2 * g))) 0)
        (𝓝[≠] (0 : ℂ))
        (𝓝 (Hyperelliptic.raySqrt (cuspNormRoots a (Fin.last (2 * (g - 1))))
          (Hyperelliptic.spiralArg (cuspNormRoots a) (Fin.last (2 * (g - 1)))) 0)) := by
      let wL := a ⟨2 * g - 3, by omega⟩
      have hargL : Tendsto (fun s : ℂ ↦ (wL + s).arg) (𝓝[≠] (0 : ℂ)) (𝓝 wL.arg) :=
        (Complex.continuousAt_arg (hslit ⟨2 * g - 3, by omega⟩)).tendsto.comp (hadd_lim wL)
      have hval : (0 - wL) * Complex.exp (-Complex.I * ((wL.arg + Real.pi : ℝ) : ℂ)) =
        (‖wL‖ : ℂ) := by
        rw [zero_sub, Complex.ofReal_add, mul_add, Complex.exp_add,
          show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one,
          mul_neg, neg_mul, neg_neg]
        conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I wL]
        rw [mul_assoc, ← Complex.exp_add,
          show (wL.arg : ℂ) * Complex.I + -Complex.I * (wL.arg : ℂ) = 0 by ring,
          Complex.exp_zero, mul_one]
      have hraw : Tendsto (fun s : ℂ ↦ Hyperelliptic.raySqrt (wL + s) (wL + s).arg 0)
          (𝓝[≠] (0 : ℂ)) (𝓝 (Hyperelliptic.raySqrt wL wL.arg 0)) := by
        have h_in := ((tendsto_const_nhds (x := (0 : ℂ))).sub (hadd_lim wL)).mul
          ((Complex.continuous_exp.tendsto _).comp
            (((Complex.continuous_ofReal.tendsto _).comp
              (hargL.add_const Real.pi)).const_mul (-Complex.I)))
        have hsl : (0 - wL) * Complex.exp (-Complex.I * ((wL.arg + Real.pi : ℝ) : ℂ)) ∈
            Complex.slitPlane := by
          rw [hval]; exact Complex.ofReal_mem_slitPlane.mpr (ha.1 ⟨2 * g - 3, by omega⟩)
        have hexp := (Complex.continuous_exp.tendsto _).comp
          (((Complex.continuous_ofReal.tendsto _).comp
            ((hargL.add_const Real.pi).div_const 2)).const_mul Complex.I)
        simpa only [Hyperelliptic.raySqrt_def, Function.comp_def, id_eq] using hexp.mul
          (((hasDerivAt_id _).cpow_const hsl).differentiableAt.continuousAt.tendsto.comp h_in)
      have hl0 : cuspNormRoots a (Fin.last (2 * (g - 1))) = wL := by
        have : (Fin.last (2 * (g - 1)) : Fin (2 * (g - 1) + 1)) =
            ⟨(⟨2 * g - 3, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ := by
          ext; simp [Fin.val_last]; omega
        rw [this, cuspNormRoots_succ]
      have ha0 : Hyperelliptic.spiralArg (cuspNormRoots a) (Fin.last (2 * (g - 1))) = wL.arg := by
        rw [Hyperelliptic.spiralArg_def, hl0]
        exact ite_eq_right_iff.mpr fun h ↦ by simp [Fin.val_last] at h; omega
      rw [hl0, ha0]; refine hraw.congr fun s ↦ ?_
      have hls : cuspIShiftedRoots a s (Fin.last (2 * g)) = wL + s := by
        have : (Fin.last (2 * g) : Fin (2 * g + 1)) =
            ⟨(⟨2 * g - 3, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ := by
          ext; simp [Fin.val_last]; omega
        rw [this, cuspIShiftedRoots_add_three]
      have has : Hyperelliptic.spiralArg (cuspIShiftedRoots a s) (Fin.last (2 * g)) =
          (wL + s).arg := by
        rw [Hyperelliptic.spiralArg_def, hls]
        exact ite_eq_right_iff.mpr fun h ↦ by simp [Fin.val_last] at h; omega
      rw [hls, has]
    have hcuts_lim : Tendsto (fun s : ℂ ↦
        ∏ j : Fin g with (⟨m.val + 1, by omega⟩ : Fin g) < j,
          Hyperelliptic.cutSqrt
            (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
            (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
            (cuspIShiftedRoots a s ⟨2 * j.val + 1, by omega⟩) 0)
        (𝓝[≠] (0 : ℂ))
        (𝓝 (∏ j : Fin (g - 1) with m < j,
          Hyperelliptic.cutSqrt
            (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
            (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
            (cuspNormRoots a ⟨2 * j.val + 1, by omega⟩) 0)) := by
      have hrew : ∀ s : ℂ, (∏ j : Fin g with (⟨m.val + 1, by omega⟩ : Fin g) < j,
            Hyperelliptic.cutSqrt
              (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
              (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * j.val, by omega⟩)
              (cuspIShiftedRoots a s ⟨2 * j.val + 1, by omega⟩) 0) =
          ∏ j : Fin (g - 1) with m < j,
            Hyperelliptic.cutSqrt
              (Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
              (Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) ⟨2 * (j.val + 1), by omega⟩)
              (cuspIShiftedRoots a s ⟨2 * (j.val + 1) + 1, by omega⟩) 0 := fun s ↦
        Finset.prod_bij (fun j hj ↦ ⟨j.val - 1, by
            have := (Finset.mem_filter.mp hj).2; change m.val + 1 < j.val at this; omega⟩)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hj).2; change m.val + 1 < j.val at this
            change m.val < j.val - 1; omega⟩)
          (fun u hu v hv h ↦ Fin.ext <| by
            have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2
            change m.val + 1 < u.val at *; change m.val + 1 < v.val at *
            have hv0 := congrArg Fin.val h; dsimp at hv0; omega)
          (fun j hj ↦ ⟨⟨j.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hj).2; change m.val < j.val at this
            change m.val + 1 < j.val + 1; omega⟩, Fin.ext (by simp)⟩)
          (fun j hj ↦ by
            have h1 := (Finset.mem_filter.mp hj).2; change m.val + 1 < j.val at h1
            have e1 : (⟨2 * j.val, by omega⟩ : Fin (2 * g)) = ⟨2 * (j.val - 1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have e2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * g + 1)) =
                ⟨2 * (j.val - 1 + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [e1, e2])
      simp_rw [hrew]
      exact tendsto_finsetProd _ fun j hj ↦ tendsto_cutSqrt_outer_zero hg ha hslit j (by
        have := (Finset.mem_filter.mp hj).2; change m.val < j.val at this; omega)
    have hout_lim : Tendsto (fun s : ℂ ↦
        ∏ k : Fin (2 * g + 1) with k.val ≤ 2 * (m.val + 1) + 1,
          (1 - cuspIShiftedRoots a s k / (x₀ + s)) ^ ((1 : ℂ) / 2))
        (𝓝[≠] (0 : ℂ))
        (𝓝 (∏ k : Fin (2 * (g - 1) + 1) with k.val ≤ 2 * m.val + 1,
          (1 - cuspNormRoots a k / x₀) ^ ((1 : ℂ) / 2))) := by
      have hprod : Tendsto (fun s : ℂ ↦ ∏ k : Fin (2 * g + 1) with k.val ≤ 2 * (m.val + 1) + 1,
            (1 - cuspIShiftedRoots a s k / (x₀ + s)) ^ ((1 : ℂ) / 2))
          (𝓝[≠] (0 : ℂ))
          (𝓝 (∏ k : Fin (2 * g + 1) with k.val ≤ 2 * (m.val + 1) + 1,
            if _ : k.val < 3 then (1 : ℂ)
            else (1 - a ⟨k.val - 3, by omega⟩ / x₀) ^ ((1 : ℂ) / 2))) := by
        refine tendsto_finsetProd _ fun k hk ↦ ?_
        have hk_le : k.val ≤ 2 * (m.val + 1) + 1 := (Finset.mem_filter.mp hk).2
        split_ifs with hlt
        · have hroot : Tendsto (fun s : ℂ ↦ cuspIShiftedRoots a s k) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
            interval_cases hv : k.val
            · have : k = 0 := Fin.ext hv; simp [this, cuspIShiftedRoots_zero]
            · have hk1 : k = ⟨1, by omega⟩ := Fin.ext hv
              exact ((tendsto_id (x := 𝓝 (0 : ℂ))).mono_left nhdsWithin_le_nhds).congr fun s ↦ by
                rw [hk1]; exact (cuspIShiftedRoots_one (by omega) a s).symm
            · have hk2 : k = ⟨2, by omega⟩ := Fin.ext hv
              have h2s : Tendsto (fun s : ℂ ↦ 2 * s) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
                simpa using ((tendsto_id (x := 𝓝 (0 : ℂ))).mono_left nhdsWithin_le_nhds).const_mul 2
              exact h2s.congr fun s ↦ by rw [hk2]; exact (cuspIShiftedRoots_two (by omega) a s).symm
          have h1 : Tendsto (fun s : ℂ ↦ 1 - cuspIShiftedRoots a s k / (x₀ + s))
              (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
            simpa using tendsto_const_nhds.sub (hroot.div (hadd_lim x₀) hx₀_ne)
          simpa [Function.comp_def] using ((hasDerivAt_id _).cpow_const
            (by simp [Complex.slitPlane] : (1 : ℂ) ∈ Complex.slitPlane)
            ).differentiableAt.continuousAt.tendsto.comp h1
        · have hidx : k = ⟨(⟨k.val - 3, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hnorm_lt : ‖a ⟨k.val - 3, by omega⟩ / x₀‖ < 1 := by
            rw [norm_div, hx₀_norm, div_lt_one hR_pos]
            exact (ha.2.monotone (show (⟨k.val - 3, by omega⟩ : Fin (2 * g - 2)) ≤
              ⟨2 * m.val, by omega⟩ from by change k.val - 3 ≤ 2 * m.val; omega)).trans_lt hR_Ioo.1
          have harg := (tendsto_const_nhds (x := (1 : ℂ))).sub
            ((hadd_lim (a ⟨k.val - 3, by omega⟩)).div (hadd_lim x₀) hx₀_ne)
          exact (((hasDerivAt_id _).cpow_const (one_sub_mem_slitPlane_of_norm_lt_one hnorm_lt)
            ).differentiableAt.continuousAt.tendsto.comp harg).congr fun s ↦ by
              dsimp only [Function.comp_def, id_eq, Pi.sub_apply, Pi.div_apply]
              conv_rhs => rw [hidx, cuspIShiftedRoots_add_three]
      suffices hlim_eq :
          (∏ k : Fin (2 * g + 1) with k.val ≤ 2 * (m.val + 1) + 1,
            if _ : k.val < 3 then (1 : ℂ)
            else (1 - a ⟨k.val - 3, by omega⟩ / x₀) ^ ((1 : ℂ) / 2)) =
          ∏ k : Fin (2 * (g - 1) + 1) with k.val ≤ 2 * m.val + 1,
            (1 - cuspNormRoots a k / x₀) ^ ((1 : ℂ) / 2) by rwa [← hlim_eq]
      rw [← Finset.prod_filter_mul_prod_filter_not (p := fun k : Fin (2 * g + 1) ↦ k.val < 3),
        Finset.prod_eq_one (fun k hk ↦ dite_eq_left (Finset.mem_filter.mp hk).2), one_mul]
      have h0s : (∏ k : Fin (2 * (g - 1) + 1) with k.val ≤ 2 * m.val + 1,
            (1 - cuspNormRoots a k / x₀) ^ ((1 : ℂ) / 2)) =
          ∏ k : Fin (2 * (g - 1) + 1) with k.val ≤ 2 * m.val + 1 ∧ 1 ≤ k.val,
            (1 - cuspNormRoots a k / x₀) ^ ((1 : ℂ) / 2) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (p :=
          fun k : Fin (2 * (g - 1) + 1) ↦ k.val = 0),
          Finset.prod_eq_one (fun k hk ↦ by
            have hk0 : k = 0 := Fin.ext (Finset.mem_filter.mp hk).2
            simp [hk0, cuspNormRoots_zero]), one_mul]
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [h0s]
      refine Finset.prod_bij (fun k hk ↦ ⟨k.val - 2, by simp only [Finset.mem_filter] at hk; omega⟩)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_filter] at hk; dsimp; omega⟩)
        (fun u hu v hv h ↦ Fin.ext <| by
          simp only [Finset.mem_filter] at hu hv; have := congrArg Fin.val h; dsimp at this; omega)
        (fun k hk ↦ ⟨⟨k.val + 2, by simp only [Finset.mem_filter] at hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Finset.mem_filter] at hk; dsimp; omega⟩, by
            simp only [Finset.mem_filter] at hk; dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
        (fun k hk ↦ by
          have h2 : ¬ k.val < 3 := (Finset.mem_filter.mp hk).2
          rw [dite_eq_right h2]
          have hidx : (⟨k.val - 2, by simp only [Finset.mem_filter] at hk; omega⟩ :
              Fin (2 * (g - 1) + 1)) =
            ⟨(⟨k.val - 3, by simp only [Finset.mem_filter] at hk; omega⟩ :
              Fin (2 * g - 2)).val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, cuspNormRoots_succ])
    have hinn_lim : Tendsto (fun s : ℂ ↦
        ∏ k : Fin (2 * g + 1) with 2 * (m.val + 1) + 2 ≤ k.val,
          (1 - (x₀ + s) / cuspIShiftedRoots a s k) ^ ((1 : ℂ) / 2))
        (𝓝[≠] (0 : ℂ))
        (𝓝 (∏ k : Fin (2 * (g - 1) + 1) with 2 * m.val + 2 ≤ k.val,
          (1 - x₀ / cuspNormRoots a k) ^ ((1 : ℂ) / 2))) := by
      have hrew : ∀ s : ℂ, (∏ k : Fin (2 * g + 1) with 2 * (m.val + 1) + 2 ≤ k.val,
            (1 - (x₀ + s) / cuspIShiftedRoots a s k) ^ ((1 : ℂ) / 2)) =
          ∏ k : Fin (2 * (g - 1) + 1) with 2 * m.val + 2 ≤ k.val,
            (1 - (x₀ + s) / (cuspNormRoots a k + s)) ^ ((1 : ℂ) / 2) := fun s ↦
        Finset.prod_bij (fun k hk ↦ ⟨k.val - 2, by have := (Finset.mem_filter.mp hk).2; omega⟩)
          (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hk).2; dsimp; omega⟩)
          (fun u hu v hv h ↦ Fin.ext <| by
            simp only [Finset.mem_filter] at hu hv; have :=
              congrArg Fin.val h; dsimp at this; omega)
          (fun k hk ↦ ⟨⟨k.val + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hk).2; dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun k hk ↦ by
            have hge := (Finset.mem_filter.mp hk).2
            have h1 : cuspIShiftedRoots a s k = a ⟨k.val - 3, by omega⟩ + s := by
              have : k = ⟨(⟨k.val - 3, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              conv_lhs => rw [this, cuspIShiftedRoots_add_three]
            have h2 : cuspNormRoots a ⟨k.val - 2, by omega⟩ = a ⟨k.val - 3, by omega⟩ := by
              have : (⟨k.val - 2, by omega⟩ : Fin (2 * (g - 1) + 1)) =
                  ⟨(⟨k.val - 3, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [this, cuspNormRoots_succ]
            rw [h1, h2])
      simp_rw [hrew]
      refine tendsto_finsetProd _ fun k hk ↦ ?_
      have hge := (Finset.mem_filter.mp hk).2
      have hk_gt : R < ‖cuspNormRoots a k‖ := by
        have hle := hr0.monotone (show (⟨2 * m.val + 2, by omega⟩ : Fin (2 * (g - 1) + 1)) ≤
          k from hge)
        rw [ha_hi] at hle; exact hR_Ioo.2.trans_le hle
      have hnorm_lt : ‖x₀ / cuspNormRoots a k‖ < 1 := by
        rw [norm_div, hx₀_norm, div_lt_one (hR_pos.trans hk_gt)]; exact hk_gt
      have hne : cuspNormRoots a k ≠ 0 := norm_pos_iff.mp (hR_pos.trans hk_gt)
      exact ((hasDerivAt_id _).cpow_const
        (one_sub_mem_slitPlane_of_norm_lt_one hnorm_lt)).differentiableAt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ((hadd_lim x₀).div (hadd_lim (cuspNormRoots a k)) hne))
    have hpow_lim : Tendsto (fun s : ℂ ↦ (x₀ + s) ^ (m.val + 2)) (𝓝[≠] (0 : ℂ))
        (𝓝 (x₀ ^ (m.val + 2))) := (hadd_lim x₀).pow (m.val + 2)
    have hprod_all := (((hray_lim.mul hcuts_lim).mul hpow_lim).mul hout_lim).mul hinn_lim
    have hy0_eq := Hyperelliptic.spiralSqrt_outer_inner_eq 1 hr0 m
      (by rw [ha_lo]; exact hR_Ioo.1) (by rw [ha_hi]; exact hR_Ioo.2) hx₀_norm
    rw [Complex.one_cpow, one_mul] at hy0_eq
    refine (hprod_all.congr' ?_).trans
      (le_of_eq (congrArg 𝓝 (by rw [hy0_eq, pow_succ' x₀ (m.val + 1)]; ring)))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ_ann)] with s hs_ne hball
    rw [mem_ball_zero_iff] at hball
    obtain ⟨hrs, _, hann⟩ := hann_prop s (norm_pos_iff.mpr hs_ne) hball
    have h1 := hann x₀ hx₀_norm 1 ⟨zero_le_one, le_rfl⟩
    simp only [Complex.ofReal_one, one_mul] at h1
    have hsp := Hyperelliptic.spiralSqrt_outer_inner_eq 1 hrs ⟨m.val + 1, by omega⟩ h1.1 h1.2 rfl
    rw [Complex.one_cpow, one_mul] at hsp; exact hsp.symm
  have hq0_lim : Tendsto (fun s : ℂ ↦
      Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (x₀ + s) /
        (x₀ * (1 - s ^ 2 / x₀ ^ 2) ^ ((1 : ℂ) / 2) *
          Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x₀)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have h1 : Tendsto (fun s : ℂ ↦ 1 - s ^ 2 / x₀ ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
        ((((tendsto_id (x := 𝓝 (0 : ℂ))).mono_left nhdsWithin_le_nhds).pow 2).div_const (x₀ ^ 2))
    have hcp : Tendsto (fun s : ℂ ↦ (1 - s ^ 2 / x₀ ^ 2) ^ ((1 : ℂ) / 2)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      simpa [Function.comp_def] using ((hasDerivAt_id _).cpow_const
        (by simp [Complex.slitPlane] : (1 : ℂ) ∈ Complex.slitPlane)
        ).differentiableAt.continuousAt.tendsto.comp h1
    have hden : Tendsto (fun s : ℂ ↦ x₀ * (1 - s ^ 2 / x₀ ^ 2) ^ ((1 : ℂ) / 2) *
        Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x₀) (𝓝[≠] (0 : ℂ))
        (𝓝 (x₀ * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x₀)) := by
      simpa using (hcp.const_mul x₀).mul_const (Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x₀)
    simpa [Pi.div_def, div_self (mul_ne_zero hx₀_ne hy0_ne)] using
      hlim_x0.div hden (mul_ne_zero hx₀_ne hy0_ne)
  obtain ⟨δ_q, hδ_q, hball_q⟩ := Metric.mem_nhdsWithin_iff.mp
    (hq0_lim.eventually (Metric.ball_mem_nhds (1 : ℂ) one_pos))
  refine ⟨min δ_ann δ_q, lt_min hδ_ann hδ_q, fun s hs0 hs_lt ↦ ?_⟩
  obtain ⟨hrs, hsR, hann⟩ := hann_prop s hs0 (hs_lt.trans_le (min_le_left _ _))
  refine ⟨hrs, hsR, hann, ?_⟩
  let q : ℂ → ℂ := fun x ↦ Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (x + s) /
    (x * (1 - s ^ 2 / x ^ 2) ^ ((1 : ℂ) / 2) * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x)
  have hlt_sq : ∀ x : ℂ, ‖x‖ = R → ‖s ^ 2 / x ^ 2‖ < 1 := fun x hx ↦ by
    rw [norm_div, norm_pow, norm_pow, hx, div_lt_one (sq_pos_of_pos hR_pos)]
    nlinarith [hsR, hR_pos]
  have hq_sq : ∀ x : ℂ, ‖x‖ = R → q x ^ 2 = 1 := fun x hx ↦ by
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hR_pos)
    have h1 := hann x hx 1 ⟨zero_le_one, le_rfl⟩; simp only [Complex.ofReal_one, one_mul] at h1
    have hns := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hrs ⟨m.val + 1, by omega⟩ h1
    have hn0 := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hr0 m (by
      rw [hx, ha_lo, ha_hi]; exact hR_Ioo)
    have hden_ne := mul_ne_zero (mul_ne_zero hx_ne (cpow_half_one_sub_ne_zero (hlt_sq x hx)))
      (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hr0 hn0)
    dsimp only [q]
    have hev := evalPoly_cuspIShiftedRoots_add hg a s hx_ne
    simp only [Hyperelliptic.evalPoly_def] at hev
    have hden_sq_ne : x ^ 2 * (1 - s ^ 2 / x ^ 2) * (1 * ∏ k, (x - cuspNormRoots a k)) ≠ 0 := by
      have h2 := pow_ne_zero 2 hden_ne
      rwa [mul_pow, mul_pow, Hyperelliptic.spiralSqrt_sq 1 hr0 hn0,
        show ((1 - s ^ 2 / x ^ 2) ^ ((1 : ℂ) / 2)) ^ 2 = 1 - s ^ 2 / x ^ 2 from cuspISqrt_sq _]
        at h2
    rw [div_pow, mul_pow, mul_pow, Hyperelliptic.spiralSqrt_sq 1 hrs hns,
      Hyperelliptic.spiralSqrt_sq 1 hr0 hn0,
      show ((1 - s ^ 2 / x ^ 2) ^ ((1 : ℂ) / 2)) ^ 2 = 1 - s ^ 2 / x ^ 2 from cuspISqrt_sq _,
      hev, div_self hden_sq_ne]
  have hq_x0 : q x₀ = 1 := by
    have hlt1 : ‖q x₀ - 1‖ < 1 := by
      have hmem : s ∈ Metric.ball (0 : ℂ) δ_q ∩ ({0}ᶜ : Set ℂ) :=
        ⟨by simpa [Metric.mem_ball, dist_zero_right] using hs_lt.trans_le (min_le_right _ _),
          norm_pos_iff.mp hs0⟩
      simpa [Metric.mem_ball, dist_eq_norm, q] using hball_q hmem
    rcases sq_eq_one_iff.mp (hq_sq x₀ hx₀_norm) with h | h
    · exact h
    · exfalso; rw [h] at hlt1; norm_num at hlt1
  have hq_cont : Continuous (fun θ : ℝ ↦ q (circleMap 0 R θ)) :=
    continuous_iff_continuousAt.mpr fun θ ↦ by
    set x := circleMap 0 R θ
    have hx : ‖x‖ = R := by simp [x, abs_of_pos hR_pos]
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hR_pos)
    have h1 := hann x hx 1 ⟨zero_le_one, le_rfl⟩; simp only [Complex.ofReal_one, one_mul] at h1
    have hns := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hrs ⟨m.val + 1, by omega⟩ h1
    have hn0 := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hr0 m (by
      rw [hx, ha_lo, ha_hi]; exact hR_Ioo)
    have hnum : ContinuousAt (fun φ : ℝ ↦
        Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (circleMap 0 R φ + s)) θ :=
      (Hyperelliptic.differentiableAt_spiralSqrt 1 (cuspIShiftedRoots a s) hns).continuousAt.comp
        (f := fun φ : ℝ ↦ circleMap 0 R φ + s)
        ((continuous_circleMap 0 R).add continuous_const).continuousAt
    have hcp : ContinuousAt (fun φ : ℝ ↦ (1 - s ^ 2 / (circleMap 0 R φ) ^ 2) ^ ((1 : ℂ) / 2)) θ :=
      ((hasDerivAt_id _).cpow_const (one_sub_mem_slitPlane_of_norm_lt_one
        (hlt_sq x hx))).differentiableAt.continuousAt.comp
        (f := fun φ : ℝ ↦ 1 - s ^ 2 / (circleMap 0 R φ) ^ 2)
        (continuousAt_const.sub (continuousAt_const.div
          ((continuous_circleMap 0 R).continuousAt.pow 2) (pow_ne_zero 2 hx_ne)))
    have hy0 : ContinuousAt (fun φ : ℝ ↦
        Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (circleMap 0 R φ)) θ :=
      (Hyperelliptic.differentiableAt_spiralSqrt 1 (cuspNormRoots a) hn0).continuousAt.comp
        (f := circleMap 0 R) (continuous_circleMap 0 R).continuousAt
    exact hnum.div (((continuous_circleMap 0 R).continuousAt.mul hcp).mul hy0)
      (mul_ne_zero (mul_ne_zero hx_ne (cpow_half_one_sub_ne_zero (hlt_sq x hx)))
        (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hr0 hn0))
  have hq_all := eq_one_of_isPreconnected_sq_eq_one isPreconnected_univ hq_cont.continuousOn
    (fun θ _ ↦ hq_sq (circleMap 0 R θ) (by simp [abs_of_pos hR_pos]))
    (Set.mem_univ 0) (by simpa [circleMap, x₀] using hq_x0)
  intro x hx
  have hx_eq : x = circleMap 0 R x.arg := by
    rw [circleMap, zero_add, ← hx, Complex.norm_mul_exp_arg_mul_I]
  have h1 := hq_all x.arg (Set.mem_univ _); rw [← hx_eq] at h1
  have hnot_0 := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hr0 m (by
    rw [hx, ha_lo, ha_hi]; exact hR_Ioo)
  exact (div_eq_one_iff_eq (mul_ne_zero
    (mul_ne_zero (norm_pos_iff.mp (hx.symm ▸ hR_pos)) (cpow_half_one_sub_ne_zero (hlt_sq x hx)))
    (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hr0 hnot_0))).mp h1
end OuterBranchAndPeriodA
end Papers.arxiv_2005_11826
end
