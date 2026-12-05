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
public import Papers.arxiv_2005_11826.AsymptoticEngine
public import Papers.arxiv_2005_11826.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cusp II $A$-Period Matrix Asymptotics

This module establishes the inner/outer branch-cut factorizations and complete $A$-period
asymptotics for the Cusp II hyperelliptic degeneration family
`y² = x(x - λ)(x - λ²) P(x)` (`cuspIIRoots a lam`) as `λ → 0` (`λ ≠ 0`), corresponding to
Lemmas 7.2 and 8.1 of Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel
metric for curves* (`arXiv:2005.11826v3`).

## Main declarations

- **Leading branch constant and outer factorizations**:
  `cuspIILeadingConst`, `cuspIILeadingConst_def`, `cuspIILeadingConst_sq`,
  `norm_cuspIILeadingConst`, `cuspIILeadingConst_ne_zero`, `cuspII_cpow_neg_half_eq_inv`,
  `spiralSqrt_cuspIIRoots_inner`, `spiralSeg_cuspIIRoots_outer_eq`,
  `spiralSqrt_cuspIIRoots_outer_eq`, `eventually_cuspII_ordered`, `cuspIIA0Col`, `cuspIIB0Col`.
- **$A$-period asymptotics (Lemmas 8.1 & 7.2)**:
  `cuspII_periodA_zero_zero_mul_const_isBigO`, `cuspII_periodA_zero_zero_norm_tendsto`,
  `cuspII_periodA_zero_zero_eventually_ne_zero`, `cuspII_periodA_zero_zero_inv_isBigO`,
  `cuspII_periodA_one_zero_mul_const_isBigO`, `cuspII_periodA_one_zero_norm_tendsto`,
  `cuspII_periodA_succ_zero_isBigO`, `cuspII_periodA_succ_zero_isBigO_three_halves`,
  `cuspII_periodA_zero_succ_isBigO`, `cuspII_periodA_succ_succ_isBigO`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2005.11826v3`):
- Lemma 7.2 (Section 7) and Lemma 8.1 (Section 8).

## Formalization notes

None in the $A$-period asymptotics proved here.
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators Interval Real

noncomputable section

namespace Papers.arxiv_2005_11826

/-! ### 1. Leading branch constant, outer comparison, and complex binomial helpers -/

section SetupAndHelpers

/-- Squaring identity for the principal square root `z ^ (1 / 2)`. -/
theorem cuspII_cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  rw [show ((1 : ℂ) / 2) = (2⁻¹ : ℂ) by norm_num]
  exact Complex.cpow_ofNat_inv_pow z 2

/-- Reciprocal identity `z ^ (-1/2) = (z ^ (1/2))⁻¹`. -/
theorem cuspII_cpow_neg_half_eq_inv (z : ℂ) :
    z ^ (-(1 / 2 : ℂ)) = (z ^ ((1 : ℂ) / 2))⁻¹ := by
  rw [show -(1 / 2 : ℂ) = -((1 : ℂ) / 2) by ring, Complex.cpow_neg]

private lemma norm_cpow_ofReal' {ζ : ℂ} (hζ : ζ ≠ 0) (r : ℝ) : ‖ζ ^ (r : ℂ)‖ = ‖ζ‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hζ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hζ), mul_comm]

/-- Uniform upper bound `‖(1 - w)^(-1/2)‖ ≤ (√(1 - ‖w‖))⁻¹` on the open unit disk `‖w‖ < 1`. -/
theorem cuspII_norm_one_sub_cpow_neg_half_le {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(1 - w) ^ (-(1 / 2 : ℂ))‖ ≤ (Real.sqrt (1 - ‖w‖))⁻¹ := by
  have h1w_ge : 1 - ‖w‖ ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at this; linarith
  have hpos : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  have h1w_ne : 1 - w ≠ 0 := norm_pos_iff.mp (hpos.trans_le h1w_ge)
  have h := norm_cpow_ofReal' h1w_ne (-(1 / 2 : ℝ))
  rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
  rw [h, Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow]
  exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt h1w_ge)

/-- Upper bound `‖(1 - w)^(-1/2) - 1‖ ≤ 2 * (√(1 - ‖w‖))⁻¹` on `‖w‖ < 1`. -/
theorem cuspII_norm_one_sub_cpow_neg_half_sub_one_le {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(1 - w) ^ (-(1 / 2 : ℂ)) - 1‖ ≤ 2 * (Real.sqrt (1 - ‖w‖))⁻¹ := by
  have hle := cuspII_norm_one_sub_cpow_neg_half_le hw
  have hsqrt_le : Real.sqrt (1 - ‖w‖) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith [norm_nonneg w])).trans_eq Real.sqrt_one
  have hinv_ge : 1 ≤ (Real.sqrt (1 - ‖w‖))⁻¹ :=
    (one_le_inv₀ (Real.sqrt_pos.mpr (sub_pos.mpr hw))).mpr hsqrt_le
  calc ‖(1 - w) ^ (-(1 / 2 : ℂ)) - 1‖
      ≤ ‖(1 - w) ^ (-(1 / 2 : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ (Real.sqrt (1 - ‖w‖))⁻¹ + 1 := by rw [norm_one]; linarith
    _ ≤ 2 * (Real.sqrt (1 - ‖w‖))⁻¹ := by linarith

/-- Uniform Taylor and magnitude bounds for the outer root product
`∏ k, (1 - x / b k) ^ (-1/2)` near `x = 0`. -/
theorem cuspII_norm_prod_one_sub_cpow_neg_half_bounds {n : ℕ} (b : Fin n → ℂ)
    (hb : ∀ k : Fin n, 0 < ‖b k‖) :
    ∃ δ > 0, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ x : ℂ, ‖x‖ ≤ δ →
        (∀ k : Fin n, ‖x / b k‖ ≤ 1 / 2) ∧
        ‖∏ k : Fin n, (1 - x / b k) ^ (-(1 / 2 : ℂ))‖ ≤ C₁ ∧
        ‖(∏ k : Fin n, (1 - x / b k) ^ (-(1 / 2 : ℂ))) - 1‖ ≤ C₂ * ‖x‖ := by
  have hmin : ∃ m > 0, ∀ k : Fin n, m ≤ ‖b k‖ := by
    by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
    · obtain ⟨k₀, _, hk₀⟩ := Finset.univ.exists_min_image (fun k ↦ ‖b k‖) hne
      exact ⟨‖b k₀‖, hb k₀, fun k ↦ hk₀ k (Finset.mem_univ k)⟩
    · exact ⟨1, one_pos, fun k ↦ absurd ⟨k, Finset.mem_univ k⟩ hne⟩
  obtain ⟨m, hm_pos, hm_le⟩ := hmin
  refine ⟨m / 2, half_pos hm_pos, (Real.sqrt 2) ^ n,
    ((n : ℝ) + 1) * (Real.sqrt 2) ^ n * (2 / m), by positivity, by positivity, fun x hx ↦ ?_⟩
  have hdiv_le : ∀ k : Fin n, ‖x / b k‖ ≤ 1 / 2 := fun k ↦ by
    rw [norm_div, div_le_iff₀ (hb k)]; linarith [hm_le k]
  have hfac_le : ∀ k : Fin n, ‖(1 - x / b k) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 := fun k ↦ by
    have h1 := cuspII_norm_one_sub_cpow_neg_half_le (lt_of_le_of_lt (hdiv_le k) (by norm_num))
    have hsq : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖x / b k‖) :=
      Real.sqrt_le_sqrt (by linarith [hdiv_le k])
    have hinv := inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hsq
    rw [one_div, Real.sqrt_inv, inv_inv] at hinv
    exact h1.trans hinv
  have hprod_le : ∀ s : Finset (Fin n),
      ‖∏ k ∈ s, (1 - x / b k) ^ (-(1 / 2 : ℂ))‖ ≤ (Real.sqrt 2) ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, norm_mul, Finset.card_insert_of_notMem hk, pow_succ']
      exact mul_le_mul (hfac_le k) ih (norm_nonneg _) (Real.sqrt_nonneg 2)
  have hdiff_le : ∀ s : Finset (Fin n),
      ‖(∏ k ∈ s, (1 - x / b k) ^ (-(1 / 2 : ℂ))) - 1‖ ≤
        (s.card : ℝ) * (Real.sqrt 2) ^ s.card * (2 / m) * ‖x‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
      set f_k := (1 - x / b k) ^ (-(1 / 2 : ℂ))
      set P_s := ∏ j ∈ s, (1 - x / b j) ^ (-(1 / 2 : ℂ))
      rw [show f_k * P_s - 1 = (f_k - 1) * P_s + (P_s - 1) by ring]
      have hfk_diff : ‖f_k - 1‖ ≤ (2 / m) * ‖x‖ := by
        have h1 := norm_cpow_neg_half_sub_one_le (hdiv_le k)
        rw [norm_div] at h1
        have hinv : ‖b k‖⁻¹ ≤ m⁻¹ := inv_anti₀ hm_pos (hm_le k)
        calc ‖f_k - 1‖ ≤ 2 * (‖x‖ / ‖b k‖) := h1
          _ = 2 * ‖b k‖⁻¹ * ‖x‖ := by ring
          _ ≤ 2 * m⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv two_pos.le) (norm_nonneg x)
          _ = (2 / m) * ‖x‖ := by ring
      have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by norm_num))
      have hpow : (Real.sqrt 2) ^ s.card ≤ (Real.sqrt 2) ^ (s.card + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (Real.sqrt_nonneg 2) s.card]
      have h1 : ‖(f_k - 1) * P_s‖ ≤ (Real.sqrt 2) ^ (s.card + 1) * (2 / m) * ‖x‖ := by
        rw [norm_mul]
        calc ‖f_k - 1‖ * ‖P_s‖
            ≤ (2 / m) * ‖x‖ * (Real.sqrt 2) ^ s.card :=
              mul_le_mul hfk_diff (hprod_le s) (norm_nonneg _)
                (mul_nonneg (by positivity) (norm_nonneg x))
          _ ≤ (2 / m) * ‖x‖ * (Real.sqrt 2) ^ (s.card + 1) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (Real.sqrt 2) ^ (s.card + 1) * (2 / m) * ‖x‖ := by ring
      have h2 : ‖P_s - 1‖ ≤ (s.card : ℝ) * (Real.sqrt 2) ^ (s.card + 1) * (2 / m) * ‖x‖ :=
        ih.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg s.card)) (by positivity))
          (norm_nonneg x))
      calc ‖(f_k - 1) * P_s + (P_s - 1)‖
          ≤ ‖(f_k - 1) * P_s‖ + ‖P_s - 1‖ := norm_add_le _ _
        _ ≤ (Real.sqrt 2) ^ (s.card + 1) * (2 / m) * ‖x‖ +
            (s.card : ℝ) * (Real.sqrt 2) ^ (s.card + 1) * (2 / m) * ‖x‖ := add_le_add h1 h2
        _ = ((s.card + 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ (s.card + 1) * (2 / m) * ‖x‖ := by
            push_cast; ring
  refine ⟨hdiv_le, ?_, ?_⟩
  · simpa [Finset.card_univ, Fintype.card_fin] using hprod_le Finset.univ
  · have h := hdiff_le Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (by
      have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity))
        (norm_nonneg x))

/-- Eventual ordered-modulus and small-parameter bounds for `cuspIIRoots a lam` along `𝓝[≠] 0`. -/
theorem eventually_cuspII_ordered {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) :
    ∀ᶠ lam : ℂ in 𝓝[≠] 0,
      0 < ‖lam‖ ∧ ‖lam‖ < 1 / 4 ∧ ‖lam‖ < ‖a ⟨0, by omega⟩‖ / 2 ∧
      Hyperelliptic.IsOrderedModuli (cuspIIRoots a lam) := by
  set δ := min (1 / 4 : ℝ) (‖a ⟨0, by omega⟩‖ / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos (ha.1 ⟨0, by omega⟩))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with lam hne hball
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hne
  have h1 : ‖lam‖ < 1 / 4 := lt_of_lt_of_le hball (min_le_left _ _)
  have h2 : ‖lam‖ < ‖a ⟨0, by omega⟩‖ / 2 := lt_of_lt_of_le hball (min_le_right _ _)
  exact ⟨hpos, h1, h2,
    isOrderedModuli_cuspIIRoots_of_first hg ha hpos (by linarith) (by linarith)⟩

/-- The leading branch constant `C₀(λ)` appearing in the inner-annulus factorization
`spiralSqrt 1 (cuspIIRoots a lam) x = C₀(λ) * x * (1 - λ²/x)^(1/2) * (1 - x/λ)^(1/2) *
∏ k, (1 - x / a k)^(1/2)` on `‖λ‖² < ‖x‖ < ‖λ‖`. It satisfies `C₀(λ)² = -λ * P(0)`. -/
def cuspIILeadingConst {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) : ℂ :=
  (1 : ℂ) ^ ((1 : ℂ) / 2) *
    Hyperelliptic.raySqrt (cuspIIRoots a lam (Fin.last (2 * g)))
      (Hyperelliptic.spiralArg (cuspIIRoots a lam) (Fin.last (2 * g))) 0 *
    ∏ j : Fin g with (⟨0, by omega⟩ : Fin g) < j,
      Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨2 * j.val, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨2 * j.val, by omega⟩)
        (cuspIIRoots a lam ⟨2 * j.val + 1, by omega⟩) 0

theorem cuspIILeadingConst_def {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ) :
    cuspIILeadingConst hg a lam =
      (1 : ℂ) ^ ((1 : ℂ) / 2) *
        Hyperelliptic.raySqrt (cuspIIRoots a lam (Fin.last (2 * g)))
          (Hyperelliptic.spiralArg (cuspIIRoots a lam) (Fin.last (2 * g))) 0 *
        ∏ j : Fin g with (⟨0, by omega⟩ : Fin g) < j,
          Hyperelliptic.cutSqrt
            (Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨2 * j.val, by omega⟩)
            (Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨2 * j.val, by omega⟩)
            (cuspIIRoots a lam ⟨2 * j.val + 1, by omega⟩) 0 := rfl

/-- Explicit inner-annulus factorization of `spiralSqrt 1 (cuspIIRoots a lam) x` on
`‖λ‖² < ‖x‖ < ‖λ‖`. -/
theorem spiralSqrt_cuspIIRoots_inner {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {lam : ℂ} (hord : Hyperelliptic.IsOrderedModuli (cuspIIRoots a lam))
    {x : ℂ} (hlo : ‖lam‖ ^ 2 < ‖x‖) (hhi : ‖x‖ < ‖lam‖) :
    Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) x =
      cuspIILeadingConst hg a lam * x *
        (1 - lam ^ 2 / x) ^ ((1 : ℂ) / 2) * (1 - x / lam) ^ ((1 : ℂ) / 2) *
        ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ ((1 : ℂ) / 2) := by
  have hlo' : ‖cuspIIRoots a lam ⟨1, by omega⟩‖ < ‖x‖ := by
    simpa [cuspIIRoots_one (by omega : 1 ≤ g), norm_pow] using hlo
  have hhi' : ‖x‖ < ‖cuspIIRoots a lam ⟨2, by omega⟩‖ := by
    simpa [cuspIIRoots_two (by omega : 1 ≤ g)] using hhi
  have hfac := Hyperelliptic.spiralSqrt_outer_inner_eq 1 hord ⟨0, by omega⟩ hlo' hhi' rfl
  rw [hfac, ← cuspIILeadingConst_def hg]
  have hle_prod : (∏ k : Fin (2 * g + 1) with k.val ≤ 1,
      (1 - cuspIIRoots a lam k / x) ^ ((1 : ℂ) / 2)) = (1 - lam ^ 2 / x) ^ ((1 : ℂ) / 2) := by
    have hset : (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ k.val ≤ 1) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hset, Finset.prod_pair (by intro h; have := congrArg Fin.val h; simp at this)]
    change (1 - cuspIIRoots a lam 0 / x) ^ ((1 : ℂ) / 2) *
        (1 - cuspIIRoots a lam ⟨1, by omega⟩ / x) ^ ((1 : ℂ) / 2) = _
    simp [cuspIIRoots_zero, cuspIIRoots_one (by omega : 1 ≤ g)]
  have hge_prod : (∏ k : Fin (2 * g + 1) with 2 ≤ k.val,
      (1 - x / cuspIIRoots a lam k) ^ ((1 : ℂ) / 2)) =
      (1 - x / lam) ^ ((1 : ℂ) / 2) * ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ ((1 : ℂ) / 2) := by
    have hset : (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ 2 ≤ k.val) =
        insert ⟨2, by omega⟩ (Finset.univ.filter fun k : Fin (2 * g + 1) ↦ 3 ≤ k.val) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hset, Finset.prod_insert (by simp)]
    refine congrArg₂ (· * ·) (by simp only [cuspIIRoots_two (by omega : 1 ≤ g)]) ?_
    refine Finset.prod_bij (fun k hk ↦ ⟨k.val - 3, by
        have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u hu v hv h ↦ Fin.ext <| by
        have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2
        have hv0 := congrArg Fin.val h; dsimp at hv0; omega)
      (fun j _ ↦ ⟨⟨j.val + 3, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        have hroot : cuspIIRoots a lam k = a ⟨k.val - 3, by omega⟩ :=
          (congrArg (cuspIIRoots a lam)
            (Fin.ext (by dsimp; omega) :
              k = ⟨(⟨k.val - 3, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩)).trans
            (cuspIIRoots_add_three _ _ _)
        rw [hroot])
  simp only [Nat.mul_zero, zero_add, pow_one] at hle_prod hge_prod ⊢
  rw [hle_prod, hge_prod]
  ring

/-- Exact squaring identity for `cuspIILeadingConst`: `(cuspIILeadingConst hg a lam) ^ 2 =
-lam * outerPoly a 0`. -/
theorem cuspIILeadingConst_sq {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {lam : ℂ} (ha : IsCuspOuterRoots a)
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) (hlama : ‖lam‖ < ‖a ⟨0, by omega⟩‖) :
    (cuspIILeadingConst hg a lam) ^ 2 = -lam * outerPoly a 0 := by
  have hord := isOrderedModuli_cuspIIRoots_of_first hg ha hlam0 hlam1 hlama
  set R : ℝ := (‖lam‖ ^ 2 + ‖lam‖) / 2
  have hlo : ‖lam‖ ^ 2 < R := by dsimp [R]; nlinarith
  have hhi : R < ‖lam‖ := by dsimp [R]; nlinarith
  have hR_pos : 0 < R := lt_trans (sq_pos_of_pos hlam0) hlo
  have hR_norm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  have hnot : (R : ℂ) ∉ Hyperelliptic.spiralBranchCuts (cuspIIRoots a lam) :=
    Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hord ⟨0, by omega⟩ (by
      rw [hR_norm]; simpa [cuspIIRoots_one (by omega : 1 ≤ g), cuspIIRoots_two (by omega : 1 ≤ g),
        norm_pow] using And.intro hlo hhi)
  have hsq1 := Hyperelliptic.spiralSqrt_sq 1 hord hnot
  rw [← Hyperelliptic.evalPoly_def, evalPoly_cuspIIRoots (by omega : 1 ≤ g)] at hsq1
  rw [spiralSqrt_cuspIIRoots_inner hg hord (by rwa [hR_norm]) (by rwa [hR_norm])] at hsq1
  have hsq2 :
      (cuspIILeadingConst hg a lam * (R : ℂ) * (1 - lam ^ 2 / (R : ℂ)) ^ ((1 : ℂ) / 2) *
        (1 - (R : ℂ) / lam) ^ ((1 : ℂ) / 2) *
        ∏ k : Fin (2 * g - 2), (1 - (R : ℂ) / a k) ^ ((1 : ℂ) / 2)) ^ 2 =
      (cuspIILeadingConst hg a lam) ^ 2 * (R : ℂ) ^ 2 * (1 - lam ^ 2 / (R : ℂ)) *
        (1 - (R : ℂ) / lam) * ∏ k : Fin (2 * g - 2), (1 - (R : ℂ) / a k) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, cuspII_cpow_half_sq, cuspII_cpow_half_sq,
      ← Finset.prod_pow]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ cuspII_cpow_half_sq _
  rw [hsq2] at hsq1
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hlam_ne : lam ≠ 0 := norm_pos_iff.mp hlam0
  have hpoly_eq :
      (R : ℂ) * ((R : ℂ) - lam) * ((R : ℂ) - lam ^ 2) * outerPoly a (R : ℂ) =
      (-lam * outerPoly a 0) * (R : ℂ) ^ 2 * (1 - lam ^ 2 / (R : ℂ)) *
        (1 - (R : ℂ) / lam) * ∏ k : Fin (2 * g - 2), (1 - (R : ℂ) / a k) := by
    have houter : outerPoly a (R : ℂ) =
        outerPoly a 0 * ∏ k : Fin (2 * g - 2), (1 - (R : ℂ) / a k) := by
      rw [outerPoly_def, outerPoly_zero, ← Finset.prod_mul_distrib]
      have hneg : ∏ k : Fin (2 * g - 2), ((R : ℂ) - a k) =
          (-1 : ℂ) ^ (2 * g - 2) * ∏ k : Fin (2 * g - 2), (a k - (R : ℂ)) := by
        calc ∏ k : Fin (2 * g - 2), ((R : ℂ) - a k)
            = ∏ k : Fin (2 * g - 2), (-(a k - (R : ℂ))) :=
              Finset.prod_congr rfl fun _ _ ↦ by ring
          _ = (-1 : ℂ) ^ (2 * g - 2) * ∏ k : Fin (2 * g - 2), (a k - (R : ℂ)) := by
              simp only [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      have heven : (-1 : ℂ) ^ (2 * g - 2) = 1 := by
        rw [show 2 * g - 2 = 2 * (g - 1) by omega, pow_mul]; norm_num
      rw [hneg, heven, one_mul]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hak : a k ≠ 0 := ha.ne_zero k
      field_simp [hak]
    rw [houter]; field_simp [hR0, hlam_ne]; ring
  rw [hpoly_eq] at hsq1
  have hfac_ne : (R : ℂ) ^ 2 * (1 - lam ^ 2 / (R : ℂ)) * (1 - (R : ℂ) / lam) *
      ∏ k : Fin (2 * g - 2), (1 - (R : ℂ) / a k) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hR0) ?_) ?_) ?_
    · exact sub_ne_zero.mpr fun h ↦ by
        have := congrArg norm h
        rw [norm_one, norm_div, norm_pow, hR_norm, eq_div_iff hR_pos.ne', one_mul] at this
        linarith
    · exact sub_ne_zero.mpr fun h ↦ by
        have := congrArg norm h
        rw [norm_one, norm_div, hR_norm, eq_div_iff hlam0.ne', one_mul] at this
        linarith
    · refine Finset.prod_ne_zero_iff.mpr fun k _ h ↦ ?_
      have := congrArg norm (sub_eq_zero.mp h)
      rw [norm_one, norm_div, hR_norm, eq_div_iff (ha.1 k).ne', one_mul] at this
      have hle := ha.2.monotone (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ k from Nat.zero_le k.val)
      linarith
  apply mul_right_cancel₀ hfac_ne
  simpa only [mul_assoc] using hsq1

/-- Exact norm of `cuspIILeadingConst`: `‖cuspIILeadingConst hg a lam‖ = √(‖lam‖ * ‖P(0)‖)`. -/
theorem norm_cuspIILeadingConst {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {lam : ℂ} (ha : IsCuspOuterRoots a)
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) (hlama : ‖lam‖ < ‖a ⟨0, by omega⟩‖) :
    ‖cuspIILeadingConst hg a lam‖ = Real.sqrt (‖lam‖ * ‖outerPoly a 0‖) := by
  have hsq := congrArg norm (cuspIILeadingConst_sq hg ha hlam0 hlam1 hlama)
  rw [norm_pow, norm_mul, norm_neg] at hsq
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Nonvanishing of `cuspIILeadingConst` for small `lam ≠ 0`. -/
theorem cuspIILeadingConst_ne_zero {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {lam : ℂ} (ha : IsCuspOuterRoots a)
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) (hlama : ‖lam‖ < ‖a ⟨0, by omega⟩‖) :
    cuspIILeadingConst hg a lam ≠ 0 := by
  rw [← norm_pos_iff, norm_cuspIILeadingConst hg ha hlam0 hlam1 hlama]
  exact Real.sqrt_pos.mpr (mul_pos hlam0 (norm_pos_iff.mpr (outerPoly_zero_ne_zero ha)))

/-- Pointwise agreement of outer spiral segments between `cuspIIRoots a lam` and
`cuspNormRoots a`. -/
theorem spiralSeg_cuspIIRoots_outer_eq {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (lam : ℂ) (k : Fin (2 * (g - 1))) (hk : 1 ≤ k.val) :
    Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨k.val + 2, by omega⟩ =
      Hyperelliptic.spiralSeg (cuspNormRoots a) k ∧
    Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨k.val + 2, by omega⟩ =
      Hyperelliptic.spiralSegDeriv (cuspNormRoots a) k := by
  have hr0 : cuspIIRoots a lam (⟨k.val + 2, by omega⟩ : Fin (2 * g)).castSucc =
      cuspNormRoots a k.castSucc := by
    have h1 : k.val + 2 = (k.val - 1) + 3 := by omega
    have h2 : k.val = (k.val - 1) + 1 := by omega
    change cuspIIRoots a lam ⟨k.val + 2, by omega⟩ = cuspNormRoots a ⟨k.val, by omega⟩
    rw [show (⟨k.val + 2, by omega⟩ : Fin (2 * g + 1)) =
      ⟨(⟨k.val - 1, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ from Fin.ext h1,
      cuspIIRoots_add_three,
      show (⟨k.val, by omega⟩ : Fin (2 * (g - 1) + 1)) =
      ⟨(⟨k.val - 1, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ from Fin.ext h2,
      cuspNormRoots_succ]
  have hr1 : cuspIIRoots a lam (⟨k.val + 2, by omega⟩ : Fin (2 * g)).succ =
      cuspNormRoots a k.succ := by
    change cuspIIRoots a lam ⟨k.val + 3, by omega⟩ = cuspNormRoots a ⟨k.val + 1, by omega⟩
    rw [show (⟨k.val + 3, by omega⟩ : Fin (2 * g + 1)) =
      ⟨(⟨k.val, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ from Fin.ext rfl,
      cuspIIRoots_add_three,
      show (⟨k.val + 1, by omega⟩ : Fin (2 * (g - 1) + 1)) =
      ⟨(⟨k.val, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ from Fin.ext rfl,
      cuspNormRoots_succ]
  have harg0 : Hyperelliptic.spiralArg (cuspIIRoots a lam)
      (⟨k.val + 2, by omega⟩ : Fin (2 * g)).castSucc =
      Hyperelliptic.spiralArg (cuspNormRoots a) k.castSucc := by
    have hne1 : ((⟨k.val + 2, by omega⟩ : Fin (2 * g)).castSucc : Fin (2 * g + 1)).val ≠ 0 := by
      simp
    have hne2 : (k.castSucc : Fin (2 * (g - 1) + 1)).val ≠ 0 := by simp; omega
    rw [Hyperelliptic.spiralArg_def, Hyperelliptic.spiralArg_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne2), hr0]
  have harg1 : Hyperelliptic.spiralArg (cuspIIRoots a lam)
      (⟨k.val + 2, by omega⟩ : Fin (2 * g)).succ =
      Hyperelliptic.spiralArg (cuspNormRoots a) k.succ := by
    have hne1 : ((⟨k.val + 2, by omega⟩ : Fin (2 * g)).succ : Fin (2 * g + 1)).val ≠ 0 := by
      simp
    have hne2 : (k.succ : Fin (2 * (g - 1) + 1)).val ≠ 0 := by simp
    rw [Hyperelliptic.spiralArg_def, Hyperelliptic.spiralArg_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne2), hr1]
  constructor
  · ext t; simp only [Hyperelliptic.spiralSeg_def]; rw [hr0, hr1, harg0, harg1]
  · ext t; simp only [Hyperelliptic.spiralSegDeriv_def]; rw [hr0, hr1, harg0, harg1]

/-- Exact outer factorization linking `spiralSqrt 1 (cuspIIRoots a lam)` to
`spiralSqrt 1 (cuspNormRoots a)` for all `x` with `‖a 0‖ < ‖x‖`. -/
theorem spiralSqrt_cuspIIRoots_outer_eq {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {lam : ℂ} (ha : IsCuspOuterRoots a)
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) (hlama : ‖lam‖ < ‖a ⟨0, by omega⟩‖)
    {x : ℂ} (hx : ‖a ⟨0, by omega⟩‖ < ‖x‖) :
    Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) x =
      x * (1 - lam ^ 2 / x) ^ ((1 : ℂ) / 2) * (1 - lam / x) ^ ((1 : ℂ) / 2) *
        Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x := by
  have hord := isOrderedModuli_cuspIIRoots_of_first hg ha hlam0 hlam1 hlama
  have hord0 := isOrderedModuli_cuspNormRoots ha
  rw [Hyperelliptic.spiralSqrt_def, Hyperelliptic.spiralSqrt_def]
  have hlast_eq : cuspIIRoots a lam (Fin.last (2 * g)) =
      cuspNormRoots a (Fin.last (2 * (g - 1))) := by
    have h1 : (Fin.last (2 * g) : Fin (2 * g + 1)) =
        ⟨(⟨2 * g - 3, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ := Fin.ext (by simp; omega)
    have h2 : (Fin.last (2 * (g - 1)) : Fin (2 * (g - 1) + 1)) =
        ⟨(⟨2 * g - 3, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [h1, cuspIIRoots_add_three, h2, cuspNormRoots_succ]
  have hlast_arg : Hyperelliptic.spiralArg (cuspIIRoots a lam) (Fin.last (2 * g)) =
      Hyperelliptic.spiralArg (cuspNormRoots a) (Fin.last (2 * (g - 1))) := by
    have hne1 : (Fin.last (2 * g) : Fin (2 * g + 1)).val ≠ 0 := by simp; omega
    have hne2 : (Fin.last (2 * (g - 1)) : Fin (2 * (g - 1) + 1)).val ≠ 0 := by simp; omega
    rw [Hyperelliptic.spiralArg_def, Hyperelliptic.spiralArg_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne2), hlast_eq]
  rw [hlast_eq, hlast_arg]
  have hsplit_g : ∀ f : Fin g → ℂ,
      ∏ m : Fin g, f m = f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
        ∏ j : Fin (g - 1) with 1 ≤ j.val, f ⟨j.val + 1, by omega⟩ := fun f ↦ by
    have huniv : (Finset.univ : Finset (Fin g)) =
        insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
          (Finset.univ.filter fun m : Fin g ↦ 2 ≤ m.val)) := by
      ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, Fin.ext_iff,
        true_and, true_iff]; omega
    conv_lhs => rw [huniv]
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), ← mul_assoc]
    congr 1
    refine Finset.prod_bij (fun m hm ↦ ⟨m.val - 1, by
        have := (Finset.mem_filter.mp hm).2; omega⟩)
      (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hm).2; dsimp; omega⟩)
      (fun u hu v hv h ↦ Fin.ext <| by
        have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2
        have hv0 := congrArg Fin.val h; dsimp at hv0; omega)
      (fun j hj ↦ ⟨⟨j.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩, Fin.ext (by simp)⟩)
      (fun m hm ↦ by
        have := (Finset.mem_filter.mp hm).2
        congr 1; exact Fin.ext (by dsimp; omega))
  have hsplit_g1 : ∀ f : Fin (g - 1) → ℂ,
      ∏ j : Fin (g - 1), f j = f ⟨0, by omega⟩ * ∏ j : Fin (g - 1) with 1 ≤ j.val, f j := fun f ↦ by
    have huniv : (Finset.univ : Finset (Fin (g - 1))) =
        insert ⟨0, by omega⟩ (Finset.univ.filter fun j : Fin (g - 1) ↦ 1 ≤ j.val) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, Fin.ext_iff,
        true_and, true_iff]; omega
    conv_lhs => rw [huniv]
    rw [Finset.prod_insert (by simp)]
  rw [hsplit_g, hsplit_g1]
  have htail_eq :
      (∏ j : Fin (g - 1) with 1 ≤ j.val,
        Hyperelliptic.cutSqrt
          (Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨2 * (j.val + 1), by omega⟩)
          (Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨2 * (j.val + 1), by omega⟩)
          (cuspIIRoots a lam ⟨2 * (j.val + 1) + 1, by omega⟩) x) =
      ∏ j : Fin (g - 1) with 1 ≤ j.val,
        Hyperelliptic.cutSqrt
          (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
          (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * j.val, by omega⟩)
          (cuspNormRoots a ⟨2 * j.val + 1, by omega⟩) x := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ (⟨2 * j.val, by omega⟩ : Fin (2 * (g - 1))).val := by
      have := (Finset.mem_filter.mp hj).2; dsimp; omega
    have hseg := spiralSeg_cuspIIRoots_outer_eq hg a lam ⟨2 * j.val, by omega⟩ hj1
    have hpt : cuspIIRoots a lam ⟨2 * (j.val + 1) + 1, by omega⟩ =
        cuspNormRoots a ⟨2 * j.val + 1, by omega⟩ := by
      rw [show (⟨2 * (j.val + 1) + 1, by omega⟩ : Fin (2 * g + 1)) =
        ⟨(⟨2 * j.val, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ from
          Fin.ext (by dsimp; omega),
        cuspIIRoots_add_three,
        show (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (g - 1) + 1)) =
        ⟨(⟨2 * j.val, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ from Fin.ext rfl,
        cuspNormRoots_succ]
    rw [show (⟨2 * (j.val + 1), by omega⟩ : Fin (2 * g)) =
      ⟨(⟨2 * j.val, by omega⟩ : Fin (2 * (g - 1))).val + 2, by omega⟩ from
        Fin.ext (by dsimp; omega),
      hseg.1, hseg.2, hpt]
  have hcut0 : Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨0, by omega⟩)
      (Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨0, by omega⟩)
      (cuspIIRoots a lam ⟨1, by omega⟩) x = x * (1 - lam ^ 2 / x) ^ ((1 : ℂ) / 2) := by
    have hx0 : ‖cuspIIRoots a lam (⟨0, by omega⟩ : Fin (2 * g)).succ‖ < ‖x‖ := by
      change ‖cuspIIRoots a lam ⟨1, by omega⟩‖ < ‖x‖
      rw [cuspIIRoots_one (by omega : 1 ≤ g), norm_pow]; nlinarith
    have h := Hyperelliptic.cutSqrt_eq_outer hord ⟨0, by omega⟩ hx0
    change Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨0, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨0, by omega⟩)
        (cuspIIRoots a lam ⟨1, by omega⟩) x =
      x * (1 - cuspIIRoots a lam 0 / x) ^ ((1 : ℂ) / 2) *
        (1 - cuspIIRoots a lam ⟨1, by omega⟩ / x) ^ ((1 : ℂ) / 2) at h
    simpa [cuspIIRoots_zero, cuspIIRoots_one (by omega : 1 ≤ g)] using h
  have hcut1 : Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨2, by omega⟩)
      (Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨2, by omega⟩)
      (cuspIIRoots a lam ⟨3, by omega⟩) x =
      x * (1 - lam / x) ^ ((1 : ℂ) / 2) * (1 - a ⟨0, by omega⟩ / x) ^ ((1 : ℂ) / 2) := by
    have h3 : cuspIIRoots a lam ⟨3, by omega⟩ = a ⟨0, by omega⟩ :=
      cuspIIRoots_add_three a lam ⟨0, by omega⟩
    have hx1 : ‖cuspIIRoots a lam (⟨2, by omega⟩ : Fin (2 * g)).succ‖ < ‖x‖ := by
      change ‖cuspIIRoots a lam ⟨3, by omega⟩‖ < ‖x‖; rwa [h3]
    have h := Hyperelliptic.cutSqrt_eq_outer hord ⟨2, by omega⟩ hx1
    change Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨2, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨2, by omega⟩)
        (cuspIIRoots a lam ⟨3, by omega⟩) x =
      x * (1 - cuspIIRoots a lam ⟨2, by omega⟩ / x) ^ ((1 : ℂ) / 2) *
        (1 - cuspIIRoots a lam ⟨3, by omega⟩ / x) ^ ((1 : ℂ) / 2) at h
    simpa [cuspIIRoots_two (by omega : 1 ≤ g), h3] using h
  have hcut0' : Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨0, by omega⟩)
      (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨0, by omega⟩)
      (cuspNormRoots a ⟨1, by omega⟩) x = x * (1 - a ⟨0, by omega⟩ / x) ^ ((1 : ℂ) / 2) := by
    have h1 : cuspNormRoots a ⟨1, by omega⟩ = a ⟨0, by omega⟩ :=
      cuspNormRoots_succ a ⟨0, by omega⟩
    have hx0' : ‖cuspNormRoots a (⟨0, by omega⟩ : Fin (2 * (g - 1))).succ‖ < ‖x‖ := by
      change ‖cuspNormRoots a ⟨1, by omega⟩‖ < ‖x‖; rwa [h1]
    have h := Hyperelliptic.cutSqrt_eq_outer hord0 ⟨0, by omega⟩ hx0'
    change Hyperelliptic.cutSqrt (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨0, by omega⟩)
        (Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨0, by omega⟩)
        (cuspNormRoots a ⟨1, by omega⟩) x =
      x * (1 - cuspNormRoots a 0 / x) ^ ((1 : ℂ) / 2) *
        (1 - cuspNormRoots a ⟨1, by omega⟩ / x) ^ ((1 : ℂ) / 2) at h
    simpa [cuspNormRoots_zero, h1] using h
  rw [htail_eq]
  simp only [Nat.mul_zero, zero_add, Nat.mul_one]
  rw [hcut0, hcut1, hcut0']
  ring

/-- Uniform outer-factor perturbation bound on `‖x‖ ≥ a0`. -/
theorem cuspII_norm_outer_two_factors_sub_one_le {a0 : ℝ} (ha0 : 0 < a0) {lam x : ℂ}
    (hlam1 : ‖lam‖ ≤ 1) (hlam_a : ‖lam‖ ≤ a0 / 2) (hx : a0 ≤ ‖x‖) :
    ‖(1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ)) * (1 - lam / x) ^ (-(1 / 2 : ℂ)) - 1‖ ≤
      (2 * Real.sqrt 2 + 2) / a0 * ‖lam‖ := by
  have hx_pos : 0 < ‖x‖ := ha0.trans_le hx
  have h1 : ‖lam / x‖ ≤ 1 / 2 := by rw [norm_div, div_le_iff₀ hx_pos]; linarith
  have h2 : ‖lam ^ 2 / x‖ ≤ 1 / 2 := by
    rw [norm_div, norm_pow, div_le_iff₀ hx_pos]; nlinarith [norm_nonneg lam]
  set f1 := (1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ))
  set f2 := (1 - lam / x) ^ (-(1 / 2 : ℂ))
  rw [show f1 * f2 - 1 = (f1 - 1) * f2 + (f2 - 1) by ring]
  have hf2_le : ‖f2‖ ≤ Real.sqrt 2 := by
    have h := cuspII_norm_one_sub_cpow_neg_half_le (lt_of_le_of_lt h1 (by norm_num))
    have hsq : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖lam / x‖) := Real.sqrt_le_sqrt (by linarith)
    have hinv := inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) hsq
    rw [one_div, Real.sqrt_inv, inv_inv] at hinv
    exact h.trans hinv
  have hf1_diff : ‖f1 - 1‖ ≤ (2 / a0) * ‖lam‖ := by
    have h : ‖f1 - 1‖ ≤ 2 * (‖lam‖ ^ 2 / ‖x‖) := by
      simpa [f1, norm_div, norm_pow] using norm_cpow_neg_half_sub_one_le h2
    have hle : ‖lam‖ ^ 2 / ‖x‖ ≤ ‖lam‖ / a0 := by
      have hinv : ‖x‖⁻¹ ≤ a0⁻¹ := inv_anti₀ ha0 hx
      calc ‖lam‖ ^ 2 / ‖x‖ = (‖lam‖ * ‖lam‖) * ‖x‖⁻¹ := by ring
        _ ≤ (1 * ‖lam‖) * a0⁻¹ := mul_le_mul (by nlinarith [norm_nonneg lam]) hinv
            (inv_nonneg.mpr hx_pos.le) (mul_nonneg zero_le_one (norm_nonneg lam))
        _ = ‖lam‖ / a0 := by ring
    calc ‖f1 - 1‖ ≤ 2 * (‖lam‖ ^ 2 / ‖x‖) := h
      _ ≤ 2 * (‖lam‖ / a0) := mul_le_mul_of_nonneg_left hle two_pos.le
      _ = (2 / a0) * ‖lam‖ := by ring
  have hf2_diff : ‖f2 - 1‖ ≤ (2 / a0) * ‖lam‖ := by
    have h : ‖f2 - 1‖ ≤ 2 * (‖lam‖ / ‖x‖) := by
      simpa [f2, norm_div] using norm_cpow_neg_half_sub_one_le h1
    have hinv : ‖x‖⁻¹ ≤ a0⁻¹ := inv_anti₀ ha0 hx
    calc ‖f2 - 1‖ ≤ 2 * (‖lam‖ * ‖x‖⁻¹) := by rwa [← div_eq_mul_inv]
      _ ≤ 2 * (‖lam‖ * a0⁻¹) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinv (norm_nonneg lam)) two_pos.le
      _ = (2 / a0) * ‖lam‖ := by ring
  calc ‖(f1 - 1) * f2 + (f2 - 1)‖
      ≤ ‖f1 - 1‖ * ‖f2‖ + ‖f2 - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ (2 / a0 * ‖lam‖) * Real.sqrt 2 + (2 / a0) * ‖lam‖ :=
        add_le_add (mul_le_mul hf1_diff hf2_le (norm_nonneg _) (by positivity)) hf2_diff
    _ = (2 * Real.sqrt 2 + 2) / a0 * ‖lam‖ := by ring

/-- Limit of the first row outer $A$-period `A_{0, m.succ}(λ)` as `λ → 0` (the constant `c_6` in
Lemma 7.2 for `g = 2` and `m = 0`). -/
def cuspIIA0Col {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) : ℂ :=
  ∮ x in C(0, Hyperelliptic.midRadius (cuspNormRoots a) m),
    x⁻¹ / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x

theorem cuspIIA0Col_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) :
    cuspIIA0Col a m =
      ∮ x in C(0, Hyperelliptic.midRadius (cuspNormRoots a) m),
        x⁻¹ / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x := rfl

/-- Limit of the first row outer $B$-period `B_{0, m.succ}(λ)` as `λ → 0` (the constant `d_3` in
Lemma 7.3 for `g = 2` and `m = 0`). -/
def cuspIIB0Col {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) : ℂ :=
  -2 * ∫ t in (0 : ℝ)..1,
    (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t)⁻¹ /
      Hyperelliptic.spiralSqrt 1 (cuspNormRoots a)
        (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t) *
      Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t

theorem cuspIIB0Col_def {g : ℕ} (a : Fin (2 * g - 2) → ℂ) (m : Fin (g - 1)) :
    cuspIIB0Col a m =
      -2 * ∫ t in (0 : ℝ)..1,
        (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t)⁻¹ /
          Hyperelliptic.spiralSqrt 1 (cuspNormRoots a)
            (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t) *
          Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t := rfl

end SetupAndHelpers

/-! ### 2. Exact circle integrals and Cusp II $A$-period asymptotics (Lemmas 8.1 & 7.2) -/

section CuspIIPeriodA

private lemma circleIntegral_scale_mul {c : ℂ} {R : ℝ} (f : ℂ → ℂ) :
    (∮ x in C(0, ‖c‖ * R), f x) = c * ∮ w in C(0, R), f (c * w) := by
  rw [circleIntegral, circleIntegral, ← intervalIntegral.integral_const_mul]
  let g : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 (‖c‖ * R)) θ • f (circleMap 0 (‖c‖ * R) θ)
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp only [g]
    rw [(hasDerivAt_circleMap 0 (‖c‖ * R) (θ + 2 * Real.pi)).deriv,
      (hasDerivAt_circleMap 0 (‖c‖ * R) θ).deriv, periodic_circleMap]
  have hshift := hper.intervalIntegral_add_eq (Complex.arg c) 0
  rw [zero_add] at hshift
  have hcomp := intervalIntegral.integral_comp_add_left g (Complex.arg c)
    (a := 0) (b := 2 * Real.pi)
  rw [add_zero] at hcomp
  rw [← hshift, ← hcomp]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hcm : circleMap 0 (‖c‖ * R) (Complex.arg c + θ) = c * circleMap 0 R θ := by
    rw [circleMap, circleMap, zero_add, zero_add, Complex.ofReal_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    calc (‖c‖ : ℂ) * (R : ℂ) * (Complex.exp ((Complex.arg c : ℂ) * Complex.I) *
            Complex.exp ((θ : ℂ) * Complex.I))
        = ((‖c‖ : ℂ) * Complex.exp ((Complex.arg c : ℂ) * Complex.I)) *
            ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
      _ = c * ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I]
  dsimp only [g]
  rw [(hasDerivAt_circleMap 0 (‖c‖ * R) (Complex.arg c + θ)).deriv,
    (hasDerivAt_circleMap 0 R θ).deriv, hcm, smul_eq_mul, smul_eq_mul]
  ring

private lemma differentiableAt_one_sub_inv_cpow_neg_half {w : ℂ} (hw : 1 < ‖w‖) :
    DifferentiableAt ℂ (fun z : ℂ ↦ (1 - z⁻¹) ^ (-(1 / 2 : ℂ))) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hlt : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw
  have hsub : HasDerivAt (fun z : ℂ ↦ 1 - z⁻¹) (w ^ 2)⁻¹ w := by
    simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_inv hw0)
  exact (hsub.cpow_const (one_sub_mem_slitPlane_of_norm_lt_one hlt)).differentiableAt

private lemma circleIntegral_inv_mul_one_sub_inv_cpow_neg_half :
    (∮ w in C(0, 2), w⁻¹ * (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) = 2 * Real.pi * Complex.I := by
  have hdeform : ∀ R : ℝ, 2 ≤ R →
      (∮ w in C(0, 2), w⁻¹ * (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) =
        ∮ w in C(0, R), w⁻¹ * (1 - w⁻¹) ^ (-(1 / 2 : ℂ)) := fun R hR ↦ by
    have hdiff : ∀ z ∈ closedBall (0 : ℂ) R \ ball (0 : ℂ) 2,
        DifferentiableAt ℂ (fun w : ℂ ↦ w⁻¹ * (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) z := fun z hz ↦ by
      rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
      have hz1 : 1 < ‖z‖ := by linarith [hz.2]
      exact (differentiableAt_inv (norm_pos_iff.mp (zero_lt_one.trans hz1))).mul
        (differentiableAt_one_sub_inv_cpow_neg_half hz1)
    exact (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable two_pos hR
      countable_empty (fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt) fun z hz ↦
        hdiff z ⟨ball_subset_closedBall hz.1.1, fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩).symm
  have hbound : ∀ R : ℝ, 2 ≤ R →
      ‖(∮ w in C(0, 2), w⁻¹ * (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) - 2 * Real.pi * Complex.I‖ ≤
        4 * Real.pi / R := fun R hR ↦ by
    have hR_pos : 0 < R := by linarith
    have hbase : (∮ w in C(0, R), w⁻¹) = 2 * Real.pi * Complex.I := by
      simpa using circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := 0)
        (mem_ball_self hR_pos)
    have hcont1 : ContinuousOn (fun w : ℂ ↦ w⁻¹ * (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) (sphere 0 R) :=
      fun w hw ↦ by
        have hwn : 1 < ‖w‖ := by rw [mem_sphere_zero_iff_norm.mp hw]; linarith
        exact ((differentiableAt_inv (norm_pos_iff.mp (zero_lt_one.trans hwn))).mul
          (differentiableAt_one_sub_inv_cpow_neg_half hwn)).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn (fun w : ℂ ↦ w⁻¹) (sphere 0 R) := fun w hw ↦
      (differentiableAt_inv (𝕜 := ℂ) (norm_pos_iff.mp
        (by rw [mem_sphere_zero_iff_norm.mp hw]; linarith))).continuousAt.continuousWithinAt
    rw [hdeform R hR, ← hbase,
      ← circleIntegral.integral_sub (hcont1.circleIntegrable hR_pos.le)
        (hcont2.circleIntegrable hR_pos.le)]
    have hnorm := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := R)
      hR_pos.le (C := 2 / R ^ 2) (f := fun w : ℂ ↦ w⁻¹ * (1 - w⁻¹) ^ (-(1 / 2 : ℂ)) - w⁻¹)
      (fun w hw ↦ by
        rw [mem_sphere_zero_iff_norm] at hw
        have hinv : ‖w⁻¹‖ ≤ 1 / 2 := by
          rw [norm_inv, hw, one_div]; exact inv_anti₀ two_pos hR
        rw [show w⁻¹ * (1 - w⁻¹) ^ (-(1 / 2 : ℂ)) - w⁻¹ =
            w⁻¹ * ((1 - w⁻¹) ^ (-(1 / 2 : ℂ)) - 1) by ring, norm_mul, norm_inv, hw]
        calc R⁻¹ * ‖(1 - w⁻¹) ^ (-(1 / 2 : ℂ)) - 1‖
            ≤ R⁻¹ * (2 * ‖w⁻¹‖) := mul_le_mul_of_nonneg_left
                (norm_cpow_neg_half_sub_one_le hinv) (inv_nonneg.mpr hR_pos.le)
          _ = 2 / R ^ 2 := by rw [norm_inv, hw]; field_simp [hR_pos.ne'])
    calc ‖∮ w in C(0, R), (w⁻¹ * (1 - w⁻¹) ^ (-(1 / 2 : ℂ)) - w⁻¹)‖
        ≤ 2 * Real.pi * R * (2 / R ^ 2) := hnorm
      _ = 4 * Real.pi / R := by field_simp [hR_pos.ne']; ring
  have hlim0 : Tendsto (fun R : ℝ ↦ 4 * Real.pi / R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4 * Real.pi)
  have hzero : ‖(∮ w in C(0, 2), w⁻¹ * (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) -
      2 * Real.pi * Complex.I‖ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim0
      (eventually_atTop.mpr ⟨2, hbound⟩)) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma circleIntegral_one_sub_inv_cpow_neg_half :
    (∮ w in C(0, 2), (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) = Real.pi * Complex.I := by
  have hdeform : ∀ R : ℝ, 2 ≤ R →
      (∮ w in C(0, 2), (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) =
        ∮ w in C(0, R), (1 - w⁻¹) ^ (-(1 / 2 : ℂ)) := fun R hR ↦ by
    have hdiff : ∀ z ∈ closedBall (0 : ℂ) R \ ball (0 : ℂ) 2,
        DifferentiableAt ℂ (fun w : ℂ ↦ (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) z := fun z hz ↦ by
      rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
      exact differentiableAt_one_sub_inv_cpow_neg_half (by linarith [hz.2])
    exact (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable two_pos hR
      countable_empty (fun z hz ↦ (hdiff z hz).continuousAt.continuousWithinAt) fun z hz ↦
        hdiff z ⟨ball_subset_closedBall hz.1.1, fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩).symm
  have hbound : ∀ R : ℝ, 2 ≤ R →
      ‖(∮ w in C(0, 2), (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) - Real.pi * Complex.I‖ ≤
        10 * Real.pi / R := fun R hR ↦ by
    have hR_pos : 0 < R := by linarith
    have hbase : (∮ w in C(0, R), ((1 : ℂ) + w⁻¹ / 2)) = Real.pi * Complex.I := by
      have h0 : (∮ w in C(0, R), (1 : ℂ)) = 0 :=
        (differentiableOn_const (1 : ℂ)).diffContOnCl.circleIntegral_eq_zero hR_pos.le
      have h1 : (∮ w in C(0, R), w⁻¹ / 2) = Real.pi * Complex.I := by
        rw [show (fun w : ℂ ↦ w⁻¹ / 2) = fun w ↦ (1 / 2 : ℂ) * w⁻¹ from funext fun _ ↦ by ring,
          circleIntegral.integral_const_mul]
        have hi : (∮ w in C(0, R), w⁻¹) = 2 * Real.pi * Complex.I := by
          simpa using circleIntegral.integral_sub_inv_of_mem_ball (c := (0 : ℂ)) (w := 0)
            (mem_ball_self hR_pos)
        rw [hi]; ring
      have hc1 : ContinuousOn (fun _ : ℂ ↦ (1 : ℂ)) (sphere 0 R) := continuousOn_const
      have hc2 : ContinuousOn (fun w : ℂ ↦ w⁻¹ / 2) (sphere 0 R) := fun w hw ↦
        ((differentiableAt_inv (𝕜 := ℂ) (norm_pos_iff.mp
          (by rw [mem_sphere_zero_iff_norm.mp hw]; linarith))).div_const
          2).continuousAt.continuousWithinAt
      rw [circleIntegral.integral_add (hc1.circleIntegrable hR_pos.le)
        (hc2.circleIntegrable hR_pos.le), h0, h1, zero_add]
    have hcont1 : ContinuousOn (fun w : ℂ ↦ (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) (sphere 0 R) :=
      fun w hw ↦ (differentiableAt_one_sub_inv_cpow_neg_half
        (by rw [mem_sphere_zero_iff_norm.mp hw]; linarith)).continuousAt.continuousWithinAt
    have hcont2 : ContinuousOn (fun w : ℂ ↦ (1 : ℂ) + w⁻¹ / 2) (sphere 0 R) := fun w hw ↦
      ((differentiableAt_const _).add ((differentiableAt_inv (𝕜 := ℂ) (norm_pos_iff.mp
        (by rw [mem_sphere_zero_iff_norm.mp hw]; linarith))).div_const
        2)).continuousAt.continuousWithinAt
    rw [hdeform R hR, ← hbase,
      ← circleIntegral.integral_sub (hcont1.circleIntegrable hR_pos.le)
        (hcont2.circleIntegrable hR_pos.le)]
    have hnorm := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := R)
      hR_pos.le (C := 5 / R ^ 2) (fun w hw ↦ by
        rw [mem_sphere_zero_iff_norm] at hw
        have hinv : ‖w⁻¹‖ ≤ 1 / 2 := by
          rw [norm_inv, hw, one_div]; exact inv_anti₀ two_pos hR
        calc ‖(1 - w⁻¹) ^ (-(1 / 2 : ℂ)) - (1 + w⁻¹ / 2)‖
            ≤ 5 * ‖w⁻¹‖ ^ 2 := norm_cpow_neg_half_sub_linear_le hinv
          _ = 5 / R ^ 2 := by rw [norm_inv, hw, inv_pow, div_eq_mul_inv])
    calc ‖∮ w in C(0, R), ((1 - w⁻¹) ^ (-(1 / 2 : ℂ)) - (1 + w⁻¹ / 2))‖
        ≤ 2 * Real.pi * R * (5 / R ^ 2) := hnorm
      _ = 10 * Real.pi / R := by field_simp [hR_pos.ne']; ring
  have hlim0 : Tendsto (fun R : ℝ ↦ 10 * Real.pi / R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (10 * Real.pi)
  have hzero : ‖(∮ w in C(0, 2), (1 - w⁻¹) ^ (-(1 / 2 : ℂ))) - Real.pi * Complex.I‖ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim0
      (eventually_atTop.mpr ⟨2, hbound⟩)) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private lemma cuspII_periodA_col0_circle_eq {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) {lam : ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1 / 4)
    (hlama : ‖lam‖ < ‖a ⟨0, by omega⟩‖) (i : Fin g) :
    Hyperelliptic.periodA 1 (cuspIIRoots a lam) i ⟨0, by omega⟩ * cuspIILeadingConst hg a lam =
      ∮ x in C(0, 2 * ‖lam‖ ^ 2),
        x ^ i.val * x⁻¹ * (1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ)) *
          ((1 - x / lam) ^ (-(1 / 2 : ℂ)) *
            ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ (-(1 / 2 : ℂ))) := by
  have hord := isOrderedModuli_cuspIIRoots_of_first hg ha hlam0 (by linarith) hlama
  have hlo : ‖cuspIIRoots a lam ⟨1, by omega⟩‖ < 2 * ‖lam‖ ^ 2 := by
    rw [cuspIIRoots_one (by omega : 1 ≤ g), norm_pow]; nlinarith [sq_pos_of_pos hlam0]
  have hhi : 2 * ‖lam‖ ^ 2 < ‖cuspIIRoots a lam ⟨2, by omega⟩‖ := by
    rw [cuspIIRoots_two (by omega : 1 ≤ g)]; nlinarith
  rw [Hyperelliptic.periodA_eq_circleIntegral one_ne_zero hord i ⟨0, by omega⟩ hlo hhi,
    mul_comm, ← circleIntegral.integral_const_mul]
  refine circleIntegral.integral_congr (by positivity) fun x hx ↦ ?_
  rw [mem_sphere_zero_iff_norm] at hx
  have hlo' : ‖lam‖ ^ 2 < ‖x‖ := by rw [hx]; nlinarith [sq_pos_of_pos hlam0]
  have hhi' : ‖x‖ < ‖lam‖ := by rw [hx]; nlinarith
  have hc0 : cuspIILeadingConst hg a lam ≠ 0 :=
    cuspIILeadingConst_ne_zero hg ha hlam0 (by linarith) hlama
  rw [spiralSqrt_cuspIIRoots_inner hg hord hlo' hhi']
  have hprod_inv : (∏ k : Fin (2 * g - 2), (1 - x / a k) ^ ((1 : ℂ) / 2))⁻¹ =
      ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ (-(1 / 2 : ℂ)) := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ (cuspII_cpow_neg_half_eq_inv _).symm
  rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, hprod_inv,
    ← cuspII_cpow_neg_half_eq_inv, ← cuspII_cpow_neg_half_eq_inv]
  field_simp [hc0]

private lemma cuspII_col0_holo_factor_bound {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) :
    ∃ δ > 0, ∃ C > 0, ∀ lam : ℂ, 0 < ‖lam‖ → ‖lam‖ < δ →
      ∀ x : ℂ, ‖x‖ = 2 * ‖lam‖ ^ 2 →
        ‖(1 - x / lam) ^ (-(1 / 2 : ℂ)) *
          (∏ k : Fin (2 * g - 2), (1 - x / a k) ^ (-(1 / 2 : ℂ))) - 1‖ ≤ C * ‖lam‖ := by
  obtain ⟨δ₀, hδ₀, C₁, C₂, hC₁, hC₂, hP⟩ := cuspII_norm_prod_one_sub_cpow_neg_half_bounds a ha.1
  set δ := min (1 / 4 : ℝ) (min (δ₀ / 2) (‖a ⟨0, by omega⟩‖ / 2))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hδ₀) (half_pos (ha.1 ⟨0, by omega⟩)))
  refine ⟨δ, hδ, 4 * C₁ + 2 * C₂, by positivity, fun lam hlam0 hlamδ x hx ↦ ?_⟩
  have hlam14 : ‖lam‖ < 1 / 4 := lt_of_lt_of_le hlamδ (min_le_left _ _)
  have hlam_d0 : ‖lam‖ < δ₀ / 2 :=
    lt_of_lt_of_le hlamδ ((min_le_right _ _).trans (min_le_left _ _))
  have hx_le : ‖x‖ ≤ δ₀ := by rw [hx]; nlinarith
  have hxlam_eq : ‖x / lam‖ = 2 * ‖lam‖ := by
    rw [norm_div, hx]; field_simp [hlam0.ne']
  have hxlam : ‖x / lam‖ ≤ 1 / 2 := by rw [hxlam_eq]; linarith
  have hP' := hP x hx_le
  set f1 := (1 - x / lam) ^ (-(1 / 2 : ℂ))
  set P := ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ (-(1 / 2 : ℂ))
  rw [show f1 * P - 1 = (f1 - 1) * P + (P - 1) by ring]
  have hf1 : ‖f1 - 1‖ ≤ 4 * ‖lam‖ := by
    have h := norm_cpow_neg_half_sub_one_le hxlam
    rw [hxlam_eq] at h; linarith
  have hx2 : ‖x‖ ≤ 2 * ‖lam‖ := by rw [hx]; nlinarith
  calc ‖(f1 - 1) * P + (P - 1)‖
      ≤ ‖f1 - 1‖ * ‖P‖ + ‖P - 1‖ := (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ (4 * ‖lam‖) * C₁ + C₂ * (2 * ‖lam‖) :=
        add_le_add (mul_le_mul hf1 hP'.2.1 (norm_nonneg _) (by positivity))
          (hP'.2.2.trans (mul_le_mul_of_nonneg_left hx2 hC₂.le))
    _ = (4 * C₁ + 2 * C₂) * ‖lam‖ := by ring

private lemma cuspII_col0_circle_factor_le {lam x : ℂ} (hlam0 : 0 < ‖lam‖)
    (hx : ‖x‖ = 2 * ‖lam‖ ^ 2) :
    ‖(1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 := by
  have hl2x : ‖lam ^ 2 / x‖ = 1 / 2 := by
    rw [norm_div, norm_pow, hx]; field_simp [hlam0.ne']
  have h2 : (Real.sqrt (1 - ‖lam ^ 2 / x‖))⁻¹ = Real.sqrt 2 := by
    rw [hl2x, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
  exact (cuspII_norm_one_sub_cpow_neg_half_le (by rw [hl2x]; norm_num)).trans_eq h2

/-- **Cusp II $A_{0, 0}$ asymptotic (Lemmas 8.1 & 7.2)**:
`A_{0, 0}(λ) * cuspIILeadingConst hg a lam = 2πi + O(‖λ‖)`. -/
theorem cuspII_periodA_zero_zero_mul_const_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ *
        cuspIILeadingConst hg a lam - 2 * Real.pi * Complex.I) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ ‖lam‖ := by
  obtain ⟨δ, hδ, C, hC, hH⟩ := cuspII_col0_holo_factor_bound hg ha
  refine Asymptotics.IsBigO.of_bound (2 * Real.pi * Real.sqrt 2 * C) ?_
  filter_upwards [eventually_cuspII_ordered hg ha,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with lam ⟨hlam0, hlam14, hlama, _⟩ hball
  rw [Metric.mem_ball, dist_zero_right] at hball
  rw [cuspII_periodA_col0_circle_eq hg ha hlam0 hlam14 (by linarith) ⟨0, by omega⟩]
  have hmain : (∮ x in C(0, 2 * ‖lam‖ ^ 2), x⁻¹ * (1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ))) =
      2 * Real.pi * Complex.I := by
    have hR : 2 * ‖lam‖ ^ 2 = ‖lam ^ 2‖ * 2 := by rw [norm_pow]; ring
    rw [hR, circleIntegral_scale_mul]
    have hcongr : (∮ w in C(0, 2),
        (lam ^ 2 * w)⁻¹ * (1 - lam ^ 2 / (lam ^ 2 * w)) ^ (-(1 / 2 : ℂ))) =
        (lam ^ 2)⁻¹ * ∮ w in C(0, 2), w⁻¹ * (1 - w⁻¹) ^ (-(1 / 2 : ℂ)) := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr two_pos.le fun w hw ↦ ?_
      have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mp hlam0)
      rw [mul_inv, div_mul_eq_div_div, div_self hl2, one_div]; ring
    rw [hcongr, circleIntegral_inv_mul_one_sub_inv_cpow_neg_half, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 (norm_pos_iff.mp hlam0)), one_mul]
  rw [← hmain]
  have hR_pos : 0 < 2 * ‖lam‖ ^ 2 := by positivity
  let f1 : ℂ → ℂ := fun x ↦ x ^ 0 * x⁻¹ * (1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ)) *
    ((1 - x / lam) ^ (-(1 / 2 : ℂ)) * ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ (-(1 / 2 : ℂ)))
  let f2 : ℂ → ℂ := fun x ↦ x⁻¹ * (1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ))
  have hc2 : ContinuousOn f2 (sphere 0 (2 * ‖lam‖ ^ 2)) := fun x hx ↦ by
    rw [mem_sphere_zero_iff_norm] at hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hl2_eq : ‖lam ^ 2 / x‖ = 1 / 2 := by
      rw [norm_div, norm_pow, hx]; field_simp [hlam0.ne']
    have hlt : ‖lam ^ 2 / x‖ < 1 := by rw [hl2_eq]; norm_num
    have hd : DifferentiableAt ℂ (fun z ↦ (1 - lam ^ 2 / z) ^ (-(1 / 2 : ℂ))) x :=
      (((hasDerivAt_const x (1 : ℂ)).fun_sub ((hasDerivAt_const x (lam ^ 2)).fun_div
        (hasDerivAt_id x) hx0)).cpow_const
        (one_sub_mem_slitPlane_of_norm_lt_one hlt)).differentiableAt
    exact ((differentiableAt_inv hx0).mul hd).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn f1 (sphere 0 (2 * ‖lam‖ ^ 2)) := fun x hx ↦ by
    rw [mem_sphere_zero_iff_norm] at hx
    have hlt1 : ‖x / lam‖ < 1 := by
      have hdiv : ‖x / lam‖ = 2 * ‖lam‖ := by rw [norm_div, hx]; field_simp [hlam0.ne']
      rw [hdiv]; linarith
    have hd1 : DifferentiableAt ℂ (fun z ↦ (1 - z / lam) ^ (-(1 / 2 : ℂ))) x :=
      (((hasDerivAt_const x (1 : ℂ)).fun_sub ((hasDerivAt_id x).div_const lam)).cpow_const
        (one_sub_mem_slitPlane_of_norm_lt_one hlt1)).differentiableAt
    have hdP : DifferentiableAt ℂ
        (fun z ↦ ∏ k : Fin (2 * g - 2), (1 - z / a k) ^ (-(1 / 2 : ℂ))) x :=
      DifferentiableAt.fun_finsetProd fun k _ ↦ by
        have hlt_k : ‖x / a k‖ < 1 := by
          rw [norm_div, hx, div_lt_one (ha.1 k)]
          have hle := ha.2.monotone
            (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ k from Nat.zero_le k.val)
          nlinarith
        exact (((hasDerivAt_const x (1 : ℂ)).fun_sub
          ((hasDerivAt_id x).div_const (a k))).cpow_const
          (one_sub_mem_slitPlane_of_norm_lt_one hlt_k)).differentiableAt
    have h1 := (hc2 x (mem_sphere_zero_iff_norm.mpr hx)).mul
      (hd1.mul hdP).continuousAt.continuousWithinAt
    exact h1.congr (fun z _ ↦ by simp only [Pi.mul_apply, f1, f2, pow_zero, one_mul])
      (by simp only [Pi.mul_apply, f1, f2, pow_zero, one_mul])
  change ‖(∮ x in C(0, 2 * ‖lam‖ ^ 2), f1 x) - (∮ x in C(0, 2 * ‖lam‖ ^ 2), f2 x)‖ ≤ _
  rw [← circleIntegral.integral_sub (hc1.circleIntegrable hR_pos.le)
    (hc2.circleIntegrable hR_pos.le), Real.norm_of_nonneg hlam0.le]
  have hnorm := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ))
    (R := 2 * ‖lam‖ ^ 2) hR_pos.le (C := (2 * ‖lam‖ ^ 2)⁻¹ * Real.sqrt 2 * (C * ‖lam‖))
    (f := fun x ↦ f1 x - f2 x)
    (fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm] at hx
      have heq : f1 x - f2 x = x⁻¹ * (1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ)) *
          ((1 - x / lam) ^ (-(1 / 2 : ℂ)) *
            (∏ k : Fin (2 * g - 2), (1 - x / a k) ^ (-(1 / 2 : ℂ))) - 1) := by
        dsimp only [f1, f2]; rw [pow_zero, one_mul]; ring
      rw [heq, norm_mul, norm_mul, norm_inv, hx]
      have hfac := cuspII_col0_circle_factor_le hlam0 hx
      exact mul_le_mul (mul_le_mul_of_nonneg_left hfac (by positivity))
        (hH lam hlam0 hball x hx) (norm_nonneg _) (by positivity))
  calc ‖∮ x in C(0, 2 * ‖lam‖ ^ 2), (f1 x - f2 x)‖
      ≤ 2 * Real.pi * (2 * ‖lam‖ ^ 2) * ((2 * ‖lam‖ ^ 2)⁻¹ * Real.sqrt 2 * (C * ‖lam‖)) := hnorm
    _ = 2 * Real.pi * Real.sqrt 2 * C * ‖lam‖ := by field_simp [hR_pos.ne']

/-- Leading magnitude of `A_{0, 0}(λ)`:
`‖A_{0, 0}(λ)‖ * √‖λ‖ → 2π / √‖P(0)‖` as `λ → 0` (`λ ≠ 0`). -/
theorem cuspII_periodA_zero_zero_norm_tendsto {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    Tendsto (fun lam : ℂ ↦
        ‖Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩‖ *
          Real.sqrt ‖lam‖)
      (𝓝[≠] (0 : ℂ)) (𝓝 (2 * Real.pi / Real.sqrt ‖outerPoly a 0‖)) := by
  have hlim : Tendsto (fun lam : ℂ ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ *
        cuspIILeadingConst hg a lam)
      (𝓝[≠] (0 : ℂ)) (𝓝 (2 * Real.pi * Complex.I)) := by
    have h0 := (cuspII_periodA_zero_zero_mul_const_isBigO hg ha).trans_tendsto
      (by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
    simpa using h0.add_const (2 * Real.pi * Complex.I)
  have hnorm_lim : Tendsto (fun lam : ℂ ↦
      ‖Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ *
        cuspIILeadingConst hg a lam‖ / Real.sqrt ‖outerPoly a 0‖)
      (𝓝[≠] (0 : ℂ)) (𝓝 (2 * Real.pi / Real.sqrt ‖outerPoly a 0‖)) := by
    have h := hlim.norm.div_const (Real.sqrt ‖outerPoly a 0‖)
    rwa [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at h
  refine hnorm_lim.congr' ?_
  filter_upwards [eventually_cuspII_ordered hg ha] with lam ⟨hlam0, hlam14, hlama, _⟩
  rw [norm_mul, norm_cuspIILeadingConst hg ha hlam0 (by linarith) (by linarith),
    Real.sqrt_mul hlam0.le]
  have hp0 : 0 < Real.sqrt ‖outerPoly a 0‖ :=
    Real.sqrt_pos.mpr (norm_pos_iff.mpr (outerPoly_zero_ne_zero ha))
  field_simp [hp0.ne']

/-- `A_{0, 0}(λ)` is eventually nonzero as `λ → 0` (`λ ≠ 0`). -/
theorem cuspII_periodA_zero_zero_eventually_ne_zero {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ),
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
  have hpos : 0 < 2 * Real.pi / Real.sqrt ‖outerPoly a 0‖ :=
    div_pos (by positivity) (Real.sqrt_pos.mpr (norm_pos_iff.mpr (outerPoly_zero_ne_zero ha)))
  filter_upwards [(cuspII_periodA_zero_zero_norm_tendsto hg ha).eventually (Ioi_mem_nhds hpos)]
    with lam hgt
  intro h0; rw [h0, norm_zero, zero_mul] at hgt; exact lt_irrefl 0 hgt

/-- Reciprocal bound `(A_{0, 0}(λ))⁻¹ = O(‖λ‖^(1/2))` as `λ → 0` (`λ ≠ 0`). -/
theorem cuspII_periodA_zero_zero_inv_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦ (Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩)⁻¹)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (1 / 2 : ℝ) := by
  set L := 2 * Real.pi / Real.sqrt ‖outerPoly a 0‖
  have hL : 0 < L :=
    div_pos (by positivity) (Real.sqrt_pos.mpr (norm_pos_iff.mpr (outerPoly_zero_ne_zero ha)))
  refine Asymptotics.IsBigO.of_bound (2 / L) ?_
  filter_upwards [eventually_cuspII_ordered hg ha,
    (cuspII_periodA_zero_zero_norm_tendsto hg ha).eventually (Ioi_mem_nhds (half_lt_self hL))]
    with lam ⟨hlam0, _, _, _⟩ hgt
  rw [norm_inv, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg lam) _), ← Real.sqrt_eq_rpow]
  have h1 := inv_anti₀ (half_pos hL) hgt.le
  have h2 : (L / 2)⁻¹ = 2 / L := by field_simp [hL.ne']
  rw [h2, mul_inv] at h1
  have hsq_pos : 0 < Real.sqrt ‖lam‖ := Real.sqrt_pos.mpr hlam0
  calc ‖Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩‖⁻¹
      = (‖Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩‖⁻¹ *
          (Real.sqrt ‖lam‖)⁻¹) * Real.sqrt ‖lam‖ := by field_simp [hsq_pos.ne']
    _ ≤ (2 / L) * Real.sqrt ‖lam‖ := mul_le_mul_of_nonneg_right h1 hsq_pos.le

/-- **Cusp II $A_{1, 0}$ asymptotic (Lemmas 8.1 & 7.2)**:
`A_{1, 0}(λ) * cuspIILeadingConst hg a lam = π i λ² + O(‖λ‖³)`, where
`π = 2 ∫_0^1 √(v⁻¹ - 1) dv`. -/
theorem cuspII_periodA_one_zero_mul_const_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨1, by omega⟩ ⟨0, by omega⟩ *
        cuspIILeadingConst hg a lam - Real.pi * Complex.I * lam ^ 2) =O[𝓝[≠] (0 : ℂ)]
      fun lam : ℂ ↦ ‖lam‖ ^ 3 := by
  obtain ⟨δ, hδ, C, hC, hH⟩ := cuspII_col0_holo_factor_bound hg ha
  refine Asymptotics.IsBigO.of_bound (4 * Real.pi * Real.sqrt 2 * C) ?_
  filter_upwards [eventually_cuspII_ordered hg ha,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with lam ⟨hlam0, hlam14, hlama, _⟩ hball
  rw [Metric.mem_ball, dist_zero_right] at hball
  rw [cuspII_periodA_col0_circle_eq hg ha hlam0 hlam14 (by linarith) ⟨1, by omega⟩]
  have hmain : (∮ x in C(0, 2 * ‖lam‖ ^ 2), (1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ))) =
      Real.pi * Complex.I * lam ^ 2 := by
    have hR : 2 * ‖lam‖ ^ 2 = ‖lam ^ 2‖ * 2 := by rw [norm_pow]; ring
    rw [hR, circleIntegral_scale_mul]
    have hcongr : (∮ w in C(0, 2), (1 - lam ^ 2 / (lam ^ 2 * w)) ^ (-(1 / 2 : ℂ))) =
        ∮ w in C(0, 2), (1 - w⁻¹) ^ (-(1 / 2 : ℂ)) := by
      refine circleIntegral.integral_congr two_pos.le fun w _ ↦ ?_
      have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mp hlam0)
      rw [div_mul_eq_div_div, div_self hl2, one_div]
    rw [hcongr, circleIntegral_one_sub_inv_cpow_neg_half]; ring
  rw [← hmain]
  have hR_pos : 0 < 2 * ‖lam‖ ^ 2 := by positivity
  let f1 : ℂ → ℂ := fun x ↦ x ^ 1 * x⁻¹ * (1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ)) *
    ((1 - x / lam) ^ (-(1 / 2 : ℂ)) * ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ (-(1 / 2 : ℂ)))
  let f2 : ℂ → ℂ := fun x ↦ (1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ))
  have hc2 : ContinuousOn f2 (sphere 0 (2 * ‖lam‖ ^ 2)) := fun x hx ↦ by
    rw [mem_sphere_zero_iff_norm] at hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hl2_eq : ‖lam ^ 2 / x‖ = 1 / 2 := by
      rw [norm_div, norm_pow, hx]; field_simp [hlam0.ne']
    have hlt : ‖lam ^ 2 / x‖ < 1 := by rw [hl2_eq]; norm_num
    exact (((hasDerivAt_const x (1 : ℂ)).fun_sub ((hasDerivAt_const x (lam ^ 2)).fun_div
      (hasDerivAt_id x) hx0)).cpow_const
      (one_sub_mem_slitPlane_of_norm_lt_one hlt)).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn f1 (sphere 0 (2 * ‖lam‖ ^ 2)) := fun x hx ↦ by
    rw [mem_sphere_zero_iff_norm] at hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hlt1 : ‖x / lam‖ < 1 := by
      have hdiv : ‖x / lam‖ = 2 * ‖lam‖ := by rw [norm_div, hx]; field_simp [hlam0.ne']
      rw [hdiv]; linarith
    have hd1 : DifferentiableAt ℂ (fun z ↦ (1 - z / lam) ^ (-(1 / 2 : ℂ))) x :=
      (((hasDerivAt_const x (1 : ℂ)).fun_sub ((hasDerivAt_id x).div_const lam)).cpow_const
        (one_sub_mem_slitPlane_of_norm_lt_one hlt1)).differentiableAt
    have hdP : DifferentiableAt ℂ
        (fun z ↦ ∏ k : Fin (2 * g - 2), (1 - z / a k) ^ (-(1 / 2 : ℂ))) x :=
      DifferentiableAt.fun_finsetProd fun k _ ↦ by
        have hlt_k : ‖x / a k‖ < 1 := by
          rw [norm_div, hx, div_lt_one (ha.1 k)]
          have hle := ha.2.monotone
            (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ k from Nat.zero_le k.val)
          nlinarith
        exact (((hasDerivAt_const x (1 : ℂ)).fun_sub
          ((hasDerivAt_id x).div_const (a k))).cpow_const
          (one_sub_mem_slitPlane_of_norm_lt_one hlt_k)).differentiableAt
    have h1 := ((differentiableAt_id (𝕜 := ℂ)).pow 1 |>.mul
      (differentiableAt_inv hx0)).continuousAt.continuousWithinAt.mul
      ((hc2 x (mem_sphere_zero_iff_norm.mpr hx)).mul (hd1.mul hdP).continuousAt.continuousWithinAt)
    exact h1.congr
      (fun z _ ↦ by simp only [Pi.mul_apply, Pi.pow_apply, id_eq, f1, f2]; ring)
      (by simp only [Pi.mul_apply, Pi.pow_apply, id_eq, f1, f2]; ring)
  change ‖(∮ x in C(0, 2 * ‖lam‖ ^ 2), f1 x) - (∮ x in C(0, 2 * ‖lam‖ ^ 2), f2 x)‖ ≤ _
  rw [← circleIntegral.integral_sub (hc1.circleIntegrable hR_pos.le)
    (hc2.circleIntegrable hR_pos.le), Real.norm_of_nonneg (pow_nonneg hlam0.le 3)]
  have hnorm := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ))
    (R := 2 * ‖lam‖ ^ 2) hR_pos.le (C := Real.sqrt 2 * (C * ‖lam‖))
    (f := fun x ↦ f1 x - f2 x)
    (fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm] at hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
      have heq : f1 x - f2 x = (1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ)) *
          ((1 - x / lam) ^ (-(1 / 2 : ℂ)) *
            (∏ k : Fin (2 * g - 2), (1 - x / a k) ^ (-(1 / 2 : ℂ))) - 1) := by
        dsimp only [f1, f2]; rw [pow_one, mul_inv_cancel₀ hx0, one_mul]; ring
      rw [heq, norm_mul]
      have hfac := cuspII_col0_circle_factor_le hlam0 hx
      exact mul_le_mul hfac (hH lam hlam0 hball x hx) (norm_nonneg _) (Real.sqrt_nonneg 2))
  calc ‖∮ x in C(0, 2 * ‖lam‖ ^ 2), (f1 x - f2 x)‖
      ≤ 2 * Real.pi * (2 * ‖lam‖ ^ 2) * (Real.sqrt 2 * (C * ‖lam‖)) := hnorm
    _ = 4 * Real.pi * Real.sqrt 2 * C * ‖lam‖ ^ 3 := by ring

/-- Leading magnitude of `A_{1, 0}(λ)` expressed via `∫_0^1 √(v⁻¹ - 1) dv = π / 2` (matching
`c_7` in Lemma 7.2): `‖A_{1, 0}(λ)‖ / ‖λ‖^(3/2) → (2 ∫_0^1 √(v⁻¹ - 1) dv) / √‖P(0)‖`. -/
theorem cuspII_periodA_one_zero_norm_tendsto {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    Tendsto (fun lam : ℂ ↦
        ‖Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨1, by omega⟩ ⟨0, by omega⟩‖ /
          ‖lam‖ ^ (3 / 2 : ℝ))
      (𝓝[≠] (0 : ℂ))
      (𝓝 (2 * (∫ v in (0 : ℝ)..1, Real.sqrt (v⁻¹ - 1)) / Real.sqrt ‖outerPoly a 0‖)) := by
  rw [integral_sqrt_inv_sub_one, show 2 * (Real.pi / 2) = Real.pi by ring]
  have hdiv : Tendsto (fun lam : ℂ ↦
      (Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨1, by omega⟩ ⟨0, by omega⟩ *
        cuspIILeadingConst hg a lam - Real.pi * Complex.I * lam ^ 2) / lam ^ 2)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hO : (fun lam : ℂ ↦
        (Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨1, by omega⟩ ⟨0, by omega⟩ *
          cuspIILeadingConst hg a lam - Real.pi * Complex.I * lam ^ 2) / lam ^ 2)
        =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
      obtain ⟨C, hC⟩ := (cuspII_periodA_one_zero_mul_const_isBigO hg ha).bound
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [self_mem_nhdsWithin, hC] with lam hne hx
      have hpos : 0 < ‖lam‖ := norm_pos_iff.mpr hne
      rw [Real.norm_of_nonneg (pow_nonneg hpos.le 3)] at hx
      rw [norm_div, norm_pow, Real.norm_of_nonneg hpos.le, div_le_iff₀ (sq_pos_of_pos hpos)]
      nlinarith
    exact hO.trans_tendsto
      (by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
  have hlim : Tendsto (fun lam : ℂ ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨1, by omega⟩ ⟨0, by omega⟩ *
        cuspIILeadingConst hg a lam / lam ^ 2) (𝓝[≠] (0 : ℂ)) (𝓝 (Real.pi * Complex.I)) := by
    have hadd := hdiv.add_const (Real.pi * Complex.I)
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hne
    have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hne
    rw [sub_div, mul_div_cancel_right₀ _ hl2, sub_add_cancel]
  have hnorm_lim : Tendsto (fun lam : ℂ ↦
      ‖Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨1, by omega⟩ ⟨0, by omega⟩ *
        cuspIILeadingConst hg a lam / lam ^ 2‖ / Real.sqrt ‖outerPoly a 0‖)
      (𝓝[≠] (0 : ℂ)) (𝓝 (Real.pi / Real.sqrt ‖outerPoly a 0‖)) := by
    have h := hlim.norm.div_const (Real.sqrt ‖outerPoly a 0‖)
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one] at h
  refine hnorm_lim.congr' ?_
  filter_upwards [eventually_cuspII_ordered hg ha] with lam ⟨hlam0, hlam14, hlama, _⟩
  rw [norm_div, norm_mul, norm_pow, norm_cuspIILeadingConst hg ha hlam0 (by linarith) (by linarith),
    Real.sqrt_mul hlam0.le]
  have hp0 : 0 < Real.sqrt ‖outerPoly a 0‖ :=
    Real.sqrt_pos.mpr (norm_pos_iff.mpr (outerPoly_zero_ne_zero ha))
  have hrpow : ‖lam‖ ^ (3 / 2 : ℝ) = ‖lam‖ ^ 2 / Real.sqrt ‖lam‖ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ‖lam‖ 2, ← Real.rpow_sub hlam0]; norm_num
  rw [hrpow]; field_simp [hp0.ne', (Real.sqrt_pos.mpr hlam0).ne', hlam0.ne']

/-- **Cusp II higher sub-diagonal $A$-period bound (Lemma 8.1)**:
for every `i : Fin (g - 1)`, `A_{i.succ, 0}(λ) = O(‖λ‖ ^ (2 * i + 3 / 2))`. -/
theorem cuspII_periodA_succ_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (i : Fin (g - 1)) :
    (fun lam : ℂ ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ ((2 * i.val : ℝ) + 3 / 2) := by
  obtain ⟨δ, hδ, C, hC, hH⟩ := cuspII_col0_holo_factor_bound hg ha
  set K := 2 * Real.pi * 2 ^ (i.val + 1) * Real.sqrt 2 * (1 + C) / Real.sqrt ‖outerPoly a 0‖
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_cuspII_ordered hg ha,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (lt_min hδ one_pos))] with lam
    ⟨hlam0, hlam14, hlama, _⟩ hball
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hlamδ : ‖lam‖ < δ := lt_of_lt_of_le hball (min_le_left _ _)
  have hlam1 : ‖lam‖ < 1 := lt_of_lt_of_le hball (min_le_right _ _)
  have heq := cuspII_periodA_col0_circle_eq hg ha hlam0 hlam14 (by linarith) ⟨i.val + 1, by omega⟩
  have hR_pos : 0 < 2 * ‖lam‖ ^ 2 := by positivity
  have hnorm := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ))
    (R := 2 * ‖lam‖ ^ 2) hR_pos.le (C := (2 * ‖lam‖ ^ 2) ^ i.val * Real.sqrt 2 * (1 + C))
    (f := fun x ↦ x ^ (i.val + 1) * x⁻¹ * (1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ)) *
      ((1 - x / lam) ^ (-(1 / 2 : ℂ)) *
        ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ (-(1 / 2 : ℂ))))
    (fun x hx ↦ by
      rw [mem_sphere_zero_iff_norm] at hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
      have hpow : x ^ (i.val + 1) * x⁻¹ = x ^ i.val := by
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
      rw [hpow, norm_mul, norm_mul, norm_pow, hx]
      have hfac := cuspII_col0_circle_factor_le hlam0 hx
      have hH_bd : ‖(1 - x / lam) ^ (-(1 / 2 : ℂ)) *
          ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ (-(1 / 2 : ℂ))‖ ≤ 1 + C := by
        have h1 := hH lam hlam0 hlamδ x hx
        have htri := norm_sub_norm_le ((1 - x / lam) ^ (-(1 / 2 : ℂ)) *
          ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ (-(1 / 2 : ℂ))) 1
        rw [norm_one] at htri
        nlinarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left hfac (by positivity)) hH_bd (norm_nonneg _)
        (by positivity))
  rw [← heq, norm_mul, norm_cuspIILeadingConst hg ha hlam0 (by linarith) (by linarith),
    Real.sqrt_mul hlam0.le] at hnorm
  have hp0 : 0 < Real.sqrt ‖outerPoly a 0‖ :=
    Real.sqrt_pos.mpr (norm_pos_iff.mpr (outerPoly_zero_ne_zero ha))
  have hsq_pos : 0 < Real.sqrt ‖lam‖ := Real.sqrt_pos.mpr hlam0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _)]
  have hrpow : ‖lam‖ ^ ((2 * i.val : ℝ) + 3 / 2) = (‖lam‖ ^ 2) ^ (i.val + 1) / Real.sqrt ‖lam‖ := by
    rw [Real.sqrt_eq_rpow, ← pow_mul, ← Real.rpow_natCast ‖lam‖ (2 * (i.val + 1)),
      ← Real.rpow_sub hlam0]
    congr 1; push_cast; ring
  rw [hrpow]
  rw [← le_div_iff₀ (mul_pos hsq_pos hp0)] at hnorm
  refine hnorm.trans_eq ?_
  dsimp only [K]
  rw [mul_pow, pow_succ, pow_succ]
  field_simp [hp0.ne', hsq_pos.ne']; ring

/-- Uniform sub-diagonal bound `A_{i.succ, 0}(λ) = O(‖λ‖^(3/2))` (Lemma 8.1). -/
theorem cuspII_periodA_succ_zero_isBigO_three_halves {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (i : Fin (g - 1)) :
    (fun lam : ℂ ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ ^ (3 / 2 : ℝ) := by
  refine (cuspII_periodA_succ_zero_isBigO hg ha i).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_cuspII_ordered hg ha] with lam ⟨hlam0, hlam14, _, _⟩
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hlam0 (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) i.val])

private lemma midRadius_cuspIIRoots_succ_eq {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    (lam : ℂ) (m : Fin (g - 1)) :
    Hyperelliptic.midRadius (cuspIIRoots a lam) ⟨m.val + 1, by omega⟩ =
      Hyperelliptic.midRadius (cuspNormRoots a) m := by
  simp only [Hyperelliptic.midRadius_def]
  have h1 : cuspIIRoots a lam ⟨2 * (m.val + 1) + 1, by omega⟩ =
      cuspNormRoots a ⟨2 * m.val + 1, by omega⟩ := by
    rw [show (⟨2 * (m.val + 1) + 1, by omega⟩ : Fin (2 * g + 1)) =
      ⟨(⟨2 * m.val, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ from Fin.ext (by dsimp; omega),
      cuspIIRoots_add_three,
      show (⟨2 * m.val + 1, by omega⟩ : Fin (2 * (g - 1) + 1)) =
      ⟨(⟨2 * m.val, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ from Fin.ext rfl,
      cuspNormRoots_succ]
  have h2 : cuspIIRoots a lam ⟨2 * (m.val + 1) + 2, by omega⟩ =
      cuspNormRoots a ⟨2 * m.val + 2, by omega⟩ := by
    rw [show (⟨2 * (m.val + 1) + 2, by omega⟩ : Fin (2 * g + 1)) =
      ⟨(⟨2 * m.val + 1, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ from
        Fin.ext (by dsimp; omega),
      cuspIIRoots_add_three,
      show (⟨2 * m.val + 2, by omega⟩ : Fin (2 * (g - 1) + 1)) =
      ⟨(⟨2 * m.val + 1, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩ from Fin.ext rfl,
      cuspNormRoots_succ]
  rw [h1, h2]

private lemma cuspII_periodA_outer_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (m : Fin (g - 1)) (F : ℂ → ℂ)
    (hF_cont : ContinuousOn F (sphere 0 (Hyperelliptic.midRadius (cuspNormRoots a) m))) :
    (fun lam : ℂ ↦
      (∮ x in C(0, Hyperelliptic.midRadius (cuspNormRoots a) m),
          x * F x / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) x) -
        (∮ x in C(0, Hyperelliptic.midRadius (cuspNormRoots a) m),
          F x / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x))
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  set R := Hyperelliptic.midRadius (cuspNormRoots a) m
  have hR_mem := Hyperelliptic.midRadius_mem_Ioo hord0 m
  have ha0_lt_R : ‖a ⟨0, by omega⟩‖ < R := by
    have h1 : ‖cuspNormRoots a ⟨1, by omega⟩‖ ≤ ‖cuspNormRoots a ⟨2 * m.val + 1, by omega⟩‖ :=
      hord0.monotone (show (⟨1, by omega⟩ : Fin (2 * (g - 1) + 1)) ≤ ⟨2 * m.val + 1, by omega⟩ from
        by change 1 ≤ 2 * m.val + 1; omega)
    rw [cuspNormRoots_succ a ⟨0, by omega⟩] at h1
    exact h1.trans_lt hR_mem.1
  have hR_pos : 0 < R := (ha.1 ⟨0, by omega⟩).trans ha0_lt_R
  have hbase_cont : ContinuousOn (fun x ↦ F x / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x)
      (sphere 0 R) := fun x hx ↦ by
    have hnot := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hord0 m
      (by rw [mem_sphere_zero_iff_norm.mp hx]; exact hR_mem)
    exact (hF_cont x hx).div
      (Hyperelliptic.differentiableAt_spiralSqrt 1
        (cuspNormRoots a) hnot).continuousAt.continuousWithinAt
      (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hord0 hnot)
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : ℂ) R).image_of_continuousOn
    hbase_cont).isBounded.subset_closedBall 0
  have hM_bd : ∀ x ∈ sphere (0 : ℂ) R,
      ‖F x / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x‖ ≤ max M 0 := fun x hx ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨x, hx, rfl⟩ :
      ‖F x / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x‖ ≤ M).trans (le_max_left _ _)
  set K := 2 * Real.pi * R * (max M 0 * ((2 * Real.sqrt 2 + 2) / ‖a ⟨0, by omega⟩‖))
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_cuspII_ordered hg ha] with lam ⟨hlam0, hlam14, hlama, hord⟩
  have hlam_cont : ContinuousOn
      (fun x ↦ x * F x / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) x) (sphere 0 R) :=
    fun x hx ↦ by
      have hR_eq : R = Hyperelliptic.midRadius (cuspIIRoots a lam) ⟨m.val + 1, by omega⟩ :=
        (midRadius_cuspIIRoots_succ_eq hg a lam m).symm
      have hnot := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hord ⟨m.val + 1, by omega⟩
        (by
          rw [mem_sphere_zero_iff_norm.mp hx, hR_eq]
          exact Hyperelliptic.midRadius_mem_Ioo hord _)
      exact (continuousOn_id.mul hF_cont x hx).div
        (Hyperelliptic.differentiableAt_spiralSqrt 1
          (cuspIIRoots a lam) hnot).continuousAt.continuousWithinAt
        (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hord hnot)
  rw [← circleIntegral.integral_sub (hlam_cont.circleIntegrable hR_pos.le)
    (hbase_cont.circleIntegrable hR_pos.le), Real.norm_of_nonneg hlam0.le]
  have hnorm := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := R)
    hR_pos.le (C := max M 0 * (((2 * Real.sqrt 2 + 2) / ‖a ⟨0, by omega⟩‖) * ‖lam‖))
    (f := fun x ↦ x * F x / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) x -
      F x / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x)
    (fun x hx ↦ by
      have hxn : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
      have hx0 : x ≠ 0 := norm_pos_iff.mp (hxn.symm ▸ hR_pos)
      rw [spiralSqrt_cuspIIRoots_outer_eq hg ha hlam0 (by linarith) (by linarith) (by rwa [hxn])]
      have heq : x * F x / (x * (1 - lam ^ 2 / x) ^ ((1 : ℂ) / 2) *
            (1 - lam / x) ^ ((1 : ℂ) / 2) *
            Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x) -
          F x / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x =
          (F x / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x) *
            ((1 - lam ^ 2 / x) ^ (-(1 / 2 : ℂ)) * (1 - lam / x) ^ (-(1 / 2 : ℂ)) - 1) := by
        rw [cuspII_cpow_neg_half_eq_inv, cuspII_cpow_neg_half_eq_inv]
        have h1 : (1 - lam ^ 2 / x) ^ ((1 : ℂ) / 2) ≠ 0 := by
          intro h0; have := cuspII_cpow_half_sq (1 - lam ^ 2 / x)
          rw [h0, zero_pow two_ne_zero] at this
          have hnorm_lt : ‖lam ^ 2 / x‖ < 1 := by
            rw [norm_div, norm_pow, hxn, div_lt_one hR_pos]; nlinarith
          have := congrArg norm (sub_eq_zero.mp this.symm); rw [norm_one] at this; linarith
        have h2 : (1 - lam / x) ^ ((1 : ℂ) / 2) ≠ 0 := by
          intro h0; have := cuspII_cpow_half_sq (1 - lam / x)
          rw [h0, zero_pow two_ne_zero] at this
          have hnorm_lt : ‖lam / x‖ < 1 := by rw [norm_div, hxn, div_lt_one hR_pos]; linarith
          have := congrArg norm (sub_eq_zero.mp this.symm); rw [norm_one] at this; linarith
        field_simp [hx0, h1, h2]
      rw [heq, norm_mul]
      exact mul_le_mul (hM_bd x hx)
        (cuspII_norm_outer_two_factors_sub_one_le (ha.1 ⟨0, by omega⟩) (by linarith) hlama.le
          (hxn.symm ▸ ha0_lt_R.le))
        (norm_nonneg _) (le_max_right M 0))
  calc ‖∮ x in C(0, R), (x * F x / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) x -
          F x / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x)‖
      ≤ 2 * Real.pi * R *
          (max M 0 * (((2 * Real.sqrt 2 + 2) / ‖a ⟨0, by omega⟩‖) * ‖lam‖)) := hnorm
    _ = K * ‖lam‖ := by dsimp only [K]; ring

/-- **Cusp II first-row outer $A$-period asymptotic (Lemmas 8.1 & 7.2)**:
`A_{0, m.succ}(λ) = cuspIIA0Col a m + O(‖λ‖)`. -/
theorem cuspII_periodA_zero_succ_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (m : Fin (g - 1)) :
    (fun lam : ℂ ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩ -
        cuspIIA0Col a m) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  have hR_pos : 0 < Hyperelliptic.midRadius (cuspNormRoots a) m :=
    (norm_nonneg _).trans_lt (Hyperelliptic.midRadius_mem_Ioo hord0 m).1
  have hcont : ContinuousOn (fun x : ℂ ↦ x⁻¹)
      (sphere 0 (Hyperelliptic.midRadius (cuspNormRoots a) m)) := fun x hx ↦
    (differentiableAt_inv (𝕜 := ℂ) (norm_pos_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp hx]; exact hR_pos))).continuousAt.continuousWithinAt
  refine (cuspII_periodA_outer_isBigO hg ha m (fun x ↦ x⁻¹) hcont).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_cuspII_ordered hg ha] with lam _
  rw [Hyperelliptic.periodA_apply, midRadius_cuspIIRoots_succ_eq hg a lam m, cuspIIA0Col_def]
  congr 1
  refine circleIntegral.integral_congr hR_pos.le fun x hx ↦ ?_
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hx]; exact hR_pos)
  rw [pow_zero, mul_inv_cancel₀ hx0]

/-- **Cusp II lower-right $A$-period block asymptotic (Lemmas 8.1 & 7.2)**:
`A_{i.succ, m.succ}(λ) = A_0 i m + O(‖λ‖)`. -/
theorem cuspII_periodA_succ_succ_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (i m : Fin (g - 1)) :
    (fun lam : ℂ ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
        Hyperelliptic.periodA 1 (cuspNormRoots a) i m) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  have hR_pos : 0 < Hyperelliptic.midRadius (cuspNormRoots a) m :=
    (norm_nonneg _).trans_lt (Hyperelliptic.midRadius_mem_Ioo hord0 m).1
  have hcont : ContinuousOn (fun x : ℂ ↦ x ^ i.val)
      (sphere 0 (Hyperelliptic.midRadius (cuspNormRoots a) m)) :=
    (continuous_pow i.val).continuousOn
  refine (cuspII_periodA_outer_isBigO hg ha m (fun x ↦ x ^ i.val) hcont).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_cuspII_ordered hg ha] with lam _
  rw [Hyperelliptic.periodA_apply, Hyperelliptic.periodA_apply,
    midRadius_cuspIIRoots_succ_eq hg a lam m]
  congr 1
  refine circleIntegral.integral_congr hR_pos.le fun x _ ↦ ?_
  rw [pow_succ']

end CuspIIPeriodA

end Papers.arxiv_2005_11826

end
