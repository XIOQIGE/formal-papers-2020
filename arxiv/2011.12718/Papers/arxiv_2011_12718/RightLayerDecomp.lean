module

/- Source paper attribution (adapted work):
   Adapted from: Jin Zhang and Yanhui Lv, "Finite element method for singularly perturbed
   problems with two parameters on a Bakhvalov-type mesh in 2D", arXiv:2011.12718 (v1),
   https://arxiv.org/abs/2011.12718. Copyright (c) 2020 Jin Zhang and Yanhui Lv, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied. -/

public import Papers.arxiv_2011_12718.RightLayerBump

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic Perturbed Right-Layer Decomposition for Erratum 3 (`arXiv:2011.12718v1`, §5)

Constructs the dyadic parameter family `(errN K, errEps1 K, errEps2 K)` and the perturbed
nine-term boundary-layer decomposition `bumpDecomp` (`u = u_ex + xBump * y_ex`) satisfying every
hypothesis of Zhang and Lv (`InExampleParamRange`, coercivity, `IsAssumption1Regime`,
`IsBakhvalovMeshParams`, `IsClassicalSolution`, `IsZeroAtCorners`, `IsAssumption1`, and
`IsExpRightBounded` with `C_u = 2`), together with the right-layer mesh estimates and `e11Ex`
second-derivative bounds needed in `RightLayerChi` and `ConvectionErratum`.

## Main declarations
- `errN`, `errEps2`, `errEps1`, `errParams_ok`
- `exp_half_right_node_eq`, `hx_right_step_s_bounds`, `hx_right_cell_bounds`
- `e11Ex`, `e11Bump`, `bumpDecomp`, `bumpDecomp_E11`, `bumpDecomp_total_eq`,
  `bumpDecomp_properties`, `abs_iteratedPartialDeriv_e11Ex_le`

## Source correspondence
- `V6-11-20.tex`: §5, Lemma 10 (`\label{eq:convection item-IV}`,
  line 1812 vs proof line 2040).

## Formalization notes
- Supports Note 3 (`ConvectionErratum.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2011_12718

open FiniteElement.AnisotropicLagrange MeasureTheory Set

/-! ### 1. Dyadic Parameter Family, `IsBakhvalovMeshParams`, and Right-Layer Mesh Bounds -/

section ParamAndMeshSetup

/-- Dyadic mesh size `N = 8 * 2 ^ K` for the Erratum 3 counterexample family. -/
@[expose] def errN (K : ℕ) : ℕ := 8 * 2 ^ K

/-- Choice `ε₂ = 10⁻⁴ N⁻²` ensuring `3 ε₂ ≤ N⁻¹` and `ε₁ ≪ ε₂²`. -/
@[expose] def errEps2 (K : ℕ) : ℝ := (1 / 100 : ℝ) ^ 2 * ((errN K : ℝ)⁻¹) ^ 2

/-- Choice `ε₁ = 10⁻⁶ ε₂²` ensuring `μ₁⁻¹ ≤ ε₁ / ε₂ = 10⁻⁶ ε₂` and `√ε₁ = 10⁻³ ε₂`. -/
@[expose] def errEps1 (K : ℕ) : ℝ := (1 / 1000 : ℝ) ^ 2 * (errEps2 K) ^ 2

theorem errN_def (K : ℕ) : errN K = 8 * 2 ^ K := rfl
theorem errEps2_def (K : ℕ) : errEps2 K = (1 / 100 : ℝ) ^ 2 * ((errN K : ℝ)⁻¹) ^ 2 := rfl
theorem errEps1_def (K : ℕ) : errEps1 K = (1 / 1000 : ℝ) ^ 2 * (errEps2 K) ^ 2 := rfl

theorem errN_ge {K : ℕ} (hK : 4 ≤ K) : 128 ≤ errN K := by
  have h1 : 2 ^ 4 ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
  rw [errN_def]; linarith

theorem errN_dvd8 (K : ℕ) : 8 ∣ errN K := ⟨2 ^ K, rfl⟩
theorem errN_dvd4 (K : ℕ) : 4 ∣ errN K := ⟨2 * 2 ^ K, by rw [errN_def]; ring⟩

/-- Verification of all standing hypotheses and quantitative scale relations for
`(errN K, errEps1 K, errEps2 K)` whenever `4 ≤ K`. -/
theorem errParams_ok {K : ℕ} (hK : 4 ≤ K) :
    let N := errN K
    let ε₁ := errEps1 K
    let ε₂ := errEps2 K
    let μ₀ := mu0 exampleCoeffs.maxB 1 ε₁ ε₂
    let μ₁ := mu1 1 1 ε₁ ε₂
    InExampleParamRange ε₁ ε₂ ∧
      exampleCoeffs.IsCoerciveCoeffs 1 1 1 ε₂ ∧
      IsAssumption1Regime exampleCoeffs (1 / 2) (1 / 4) 1 (1 / 4) ε₂ ∧
      IsBakhvalovMeshParams N 1 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁ ∧
      8000 ≤ μ₀ ∧ μ₀ ≤ μ₁ ∧
      ε₂ / ε₁ ≤ μ₁ ∧ μ₁ ≤ (2001 / 2000 : ℝ) * (ε₂ / ε₁) ∧
      μ₁⁻¹ ≤ (N : ℝ)⁻¹ ∧ μ₁⁻¹ ≤ 1 / 8 ∧
      ε₁ * μ₁ ≤ 2 * ε₂ ∧ μ₁⁻¹ ≤ ε₁ / ε₂ ∧
      ε₂ * (N : ℝ)⁻¹ + ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-((1 + 1 : ℕ) : ℝ)) ≤
        2 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) := by
  intro N ε₁ ε₂ μ₀ μ₁
  have hN128 : 128 ≤ N := errN_ge hK
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN128R : (128 : ℝ) ≤ N := by exact_mod_cast hN128
  have hε₂_eq : ε₂ = (1 / 100 : ℝ) ^ 2 * ((N : ℝ)⁻¹) ^ 2 := errEps2_def K
  have hε₁_eq : ε₁ = (1 / 1000 : ℝ) ^ 2 * ε₂ ^ 2 := errEps1_def K
  have hε₂_pos : 0 < ε₂ := by rw [hε₂_eq]; positivity
  have hε₁_pos : 0 < ε₁ := by rw [hε₁_eq]; positivity
  have hε₂_tiny : ε₂ ≤ 1 / 100000000 := by
    have hNi : (N : ℝ)⁻¹ ≤ 1 / 128 := by rw [one_div]; exact inv_anti₀ (by norm_num) hN128R
    have hsq : ((N : ℝ)⁻¹) ^ 2 ≤ (1 / 128 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hNpos.le) hNi 2
    rw [hε₂_eq]; norm_num at hsq ⊢; linarith
  have hε₂_le : ε₂ ≤ (10 : ℝ) ^ (-3 : ℤ) :=
    hε₂_tiny.trans (by norm_num)
  have hε₁_le : ε₁ ≤ (10 : ℝ) ^ (-6 : ℤ) := by
    have hε₂_le1 : ε₂ ≤ 1 := hε₂_le.trans (by norm_num)
    have hsq : ε₂ ^ 2 ≤ 1 := by nlinarith
    rw [hε₁_eq]
    calc (1 / 1000 : ℝ) ^ 2 * ε₂ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 * 1 := by gcongr
      _ = (10 : ℝ) ^ (-6 : ℤ) := by norm_num
  have hR : InExampleParamRange ε₁ ε₂ := ⟨hε₁_pos, hε₁_le, hε₂_pos, hε₂_le⟩
  have hco := hR.coercive_and_assumption1Regime
  have hrad1 : ε₂ ^ 2 + 4 * ε₁ ≤ ((1001 / 1000 : ℝ) * ε₂) ^ 2 := by
    rw [hε₁_eq]
    have hc : (1 + 4 * (1 / 1000 : ℝ) ^ 2 : ℝ) ≤ (1001 / 1000 : ℝ) ^ 2 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg ε₂)
    linarith
  have hsqrt1_lo : ε₂ ≤ Real.sqrt (ε₂ ^ 2 + 4 * ε₁) := by
    calc ε₂ = Real.sqrt (ε₂ ^ 2) := (Real.sqrt_sq hε₂_pos.le).symm
      _ ≤ Real.sqrt (ε₂ ^ 2 + 4 * ε₁) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt1_hi : Real.sqrt (ε₂ ^ 2 + 4 * ε₁) ≤ (1001 / 1000 : ℝ) * ε₂ :=
    (Real.sqrt_le_sqrt hrad1).trans_eq (Real.sqrt_sq (by positivity))
  have hμ₁_eq : μ₁ = (ε₂ + Real.sqrt (ε₂ ^ 2 + 4 * ε₁)) / (2 * ε₁) := by
    dsimp [μ₁]; rw [mu1_def]; ring_nf
  have hμ₁_lo : ε₂ / ε₁ ≤ μ₁ := by
    rw [hμ₁_eq, div_le_div_iff₀ hε₁_pos (by positivity)]
    nlinarith
  have hμ₁_hi : μ₁ ≤ (2001 / 2000 : ℝ) * (ε₂ / ε₁) := by
    rw [hμ₁_eq]
    calc (ε₂ + Real.sqrt (ε₂ ^ 2 + 4 * ε₁)) / (2 * ε₁)
        ≤ (ε₂ + (1001 / 1000 : ℝ) * ε₂) / (2 * ε₁) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (2001 / 2000 : ℝ) * (ε₂ / ε₁) := by ring
  have hμ₁_pos : 0 < μ₁ := mu1_pos hε₁_pos zero_lt_one
  have hμ₀_pos : 0 < μ₀ := mu0_pos hε₁_pos zero_lt_one
  have hμ₀_le_μ₁ : μ₀ ≤ μ₁ := by
    dsimp [μ₀, μ₁]; rw [maxB_exampleCoeffs]
    exact mu0_le_mu1 hε₁_pos hε₂_pos.le zero_lt_one (by norm_num) zero_lt_one
  have hinv_μ₀_le : μ₀⁻¹ ≤ 3 * ε₂ := by
    dsimp [μ₀]; rw [maxB_exampleCoeffs, inv_mu0_eq hε₁_pos zero_lt_one]
    have hrad0 : (ε₂ * 2) ^ 2 + 4 * ε₁ * 1 ≤ (3 * ε₂) ^ 2 := by
      rw [hε₁_eq]
      have hc : (4 + 4 * (1 / 1000 : ℝ) ^ 2 : ℝ) ≤ 9 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg ε₂)
      linarith
    have hs0 : Real.sqrt ((ε₂ * 2) ^ 2 + 4 * ε₁ * 1) ≤ 3 * ε₂ :=
      (Real.sqrt_le_sqrt hrad0).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  have hε₂_N : 3 * ε₂ ≤ (N : ℝ)⁻¹ := by
    have hNi : (N : ℝ)⁻¹ ≤ 1 / 128 := by rw [one_div]; exact inv_anti₀ (by norm_num) hN128R
    calc 3 * ε₂ = (3 / 10000 : ℝ) * (N : ℝ)⁻¹ * (N : ℝ)⁻¹ := by rw [hε₂_eq]; ring
      _ ≤ (3 / 10000 : ℝ) * (1 / 128 : ℝ) * (N : ℝ)⁻¹ := by gcongr
      _ ≤ (N : ℝ)⁻¹ := by nlinarith [inv_nonneg.mpr hNpos.le]
  have hinv_μ₀_N : μ₀⁻¹ ≤ (N : ℝ)⁻¹ := hinv_μ₀_le.trans hε₂_N
  have hinv_μ₀_8000 : μ₀⁻¹ ≤ 1 / 8000 := by
    have h3 : 3 * ε₂ ≤ 1 / 8000 := by linarith
    exact hinv_μ₀_le.trans h3
  have h8000_μ₀ : 8000 ≤ μ₀ := by
    have h1 := mul_le_mul_of_nonneg_left hinv_μ₀_8000 hμ₀_pos.le
    rw [mul_inv_cancel₀ hμ₀_pos.ne'] at h1; linarith
  have hsε₁ : Real.sqrt ε₁ = (1 / 1000 : ℝ) * ε₂ := by
    rw [hε₁_eq, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hsε₁_34 : Real.sqrt ε₁ ≤ 3 / 4 := by rw [hsε₁]; linarith
  have hsε₁_pos : 0 < Real.sqrt ε₁ := Real.sqrt_pos.mpr hε₁_pos
  have hsε₁_inv : 10000 ≤ (Real.sqrt ε₁)⁻¹ := by
    rw [hsε₁]
    have hle : (1 / 1000 : ℝ) * ε₂ ≤ 1 / 10000 := by linarith
    exact (by norm_num : (10000 : ℝ) ≤ ((1 / 10000 : ℝ))⁻¹).trans
      (inv_anti₀ (by positivity) hle)
  have hsig_x : ∀ x : ℝ, 8000 ≤ x → sigmaX 2 (1 / 2) x ≤ 1 / 4 := fun x hx ↦ by
    have hxpos : 0 < x := by linarith
    have hpow : (64 : ℝ) ^ (4 : ℝ) ≤ x ^ (3 : ℝ) := by
      have h1 : (64 : ℝ) ^ (4 : ℝ) ≤ (8000 : ℝ) ^ (3 : ℝ) := by norm_num
      have h2 : (8000 : ℝ) ^ (3 : ℝ) ≤ x ^ (3 : ℝ) := by
        exact_mod_cast pow_le_pow_left₀ (by norm_num) hx 3
      exact h1.trans h2
    have hdiv := log_div_le_of_rpow_ge_erratum3 hxpos (by norm_num : (0 : ℝ) < 64) hpow
    rw [sigmaX_def]; linarith [show (2 : ℝ) / ((1 / 2 : ℝ) * x) * Real.log x =
      4 * (Real.log x / x) by ring]
  have hsig_y : sigmaY 2 (1 / 4) ε₁ ≤ 1 / 4 := by
    set x := (Real.sqrt ε₁)⁻¹
    have hxpos : 0 < x := inv_pos.mpr hsε₁_pos
    have hpow : (128 : ℝ) ^ (4 : ℝ) ≤ x ^ (3 : ℝ) := by
      have h1 : (128 : ℝ) ^ (4 : ℝ) ≤ (10000 : ℝ) ^ (3 : ℝ) := by norm_num
      have h2 : (10000 : ℝ) ^ (3 : ℝ) ≤ x ^ (3 : ℝ) := by
        exact_mod_cast pow_le_pow_left₀ (by norm_num) hsε₁_inv 3
      exact h1.trans h2
    have hdiv := log_div_le_of_rpow_ge_erratum3 hxpos (by norm_num : (0 : ℝ) < 128) hpow
    rw [sigmaY_def]
    have hrew : (2 / (1 / 4 : ℝ)) * Real.sqrt ε₁ * Real.log (Real.sqrt ε₁)⁻¹ =
        8 * (Real.log x / x) := by
      dsimp [x]; rw [div_eq_mul_inv (Real.log _), inv_inv]; ring
    linarith
  have hinv_μ₁_eps : μ₁⁻¹ ≤ ε₁ / ε₂ :=
    (inv_anti₀ (div_pos hε₂_pos hε₁_pos) hμ₁_lo).trans_eq (inv_div ε₂ ε₁)
  have hinv_μ₁_μ₀ : μ₁⁻¹ ≤ μ₀⁻¹ := inv_anti₀ hμ₀_pos hμ₀_le_μ₁
  have hinv_μ₁_N : μ₁⁻¹ ≤ (N : ℝ)⁻¹ := hinv_μ₁_μ₀.trans hinv_μ₀_N
  have hinv_μ₁_8 : μ₁⁻¹ ≤ 1 / 8 := hinv_μ₁_μ₀.trans (hinv_μ₀_8000.trans (by norm_num))
  have hε₁μ₁ : ε₁ * μ₁ ≤ 2 * ε₂ := by
    calc ε₁ * μ₁ ≤ ε₁ * ((2001 / 2000 : ℝ) * (ε₂ / ε₁)) :=
          mul_le_mul_of_nonneg_left hμ₁_hi hε₁_pos.le
      _ = (2001 / 2000 : ℝ) * ε₂ := by field_simp [hε₁_pos.ne']
      _ ≤ 2 * ε₂ := by linarith
  have hmesh : IsBakhvalovMeshParams N 1 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁ :=
    ⟨by omega, errN_dvd4 K, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
      hε₁_pos, hsε₁_34, hμ₀_pos, hμ₁_pos, hinv_μ₁_μ₀, hinv_μ₀_N,
      hsig_x μ₀ h8000_μ₀, hsig_x μ₁ (h8000_μ₀.trans hμ₀_le_μ₁), hsig_y⟩
  have hrate_eps2 : ε₂ * (N : ℝ)⁻¹ + ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-((1 + 1 : ℕ) : ℝ)) ≤
      2 * ε₂ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) := by
    have hs2 : ε₂ ^ (1 / 2 : ℝ) = (1 / 100 : ℝ) * (N : ℝ)⁻¹ := by
      rw [← Real.sqrt_eq_rpow, hε₂_eq, ← mul_pow, Real.sqrt_sq (by positivity)]
    have hpow2 : (N : ℝ) ^ (-(2 : ℝ)) = ((N : ℝ)⁻¹) ^ 2 := by
      rw [Real.rpow_neg hNpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        inv_pow]
    have hpow11 : (N : ℝ) ^ (-((1 + 1 : ℕ) : ℝ)) = ((N : ℝ)⁻¹) ^ 2 := by
      rw [Real.rpow_neg hNpos.le, Real.rpow_natCast, inv_pow]
    rw [hs2, hpow2, hpow11]
    have h_eq1 : ε₂ * (N : ℝ)⁻¹ = (1 / 10000 : ℝ) * ((N : ℝ)⁻¹) ^ 3 := by rw [hε₂_eq]; ring
    have h_eq2 : ((1 / 100 : ℝ) * (N : ℝ)⁻¹) * ((N : ℝ)⁻¹) ^ 2 =
        (1 / 100 : ℝ) * ((N : ℝ)⁻¹) ^ 3 := by ring
    rw [h_eq1, h_eq2]
    have hcub : (0 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 3 := by positivity
    linarith
  exact ⟨hR, hco.1, hco.2, hmesh, h8000_μ₀, hμ₀_le_μ₁, hμ₁_lo, hμ₁_hi,
    hinv_μ₁_N, hinv_μ₁_8, hε₁μ₁, hinv_μ₁_eps, hrate_eps2⟩

private lemma rightDenom_pos_of_mem {μ₁ : ℝ} (hμ₁ : 0 < μ₁) (hμ₁_8 : μ₁⁻¹ ≤ 1 / 8)
    {N m : ℕ} (hN4 : 4 ∣ N) (hN : 0 < N) (hm1 : 3 * N / 4 ≤ m) (hm2 : m ≤ N) :
    0 < rightDenom μ₁ N m := by
  rcases hN4 with ⟨q, rfl⟩
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hm_frac : (0 : ℝ) ≤ 1 - (m : ℝ) / ((4 * q : ℕ) : ℝ) ∧
      1 - (m : ℝ) / ((4 * q : ℕ) : ℝ) ≤ 1 / 4 := by
    have h3q : 3 * q ≤ m := by omega
    have h1 : (3 * q : ℝ) / (4 * q : ℝ) ≤ (m : ℝ) / ((4 * q : ℕ) : ℝ) := by
      push_cast; exact div_le_div_of_nonneg_right (by exact_mod_cast h3q) (by positivity)
    have h2 : (m : ℝ) / ((4 * q : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hm2
    have h34 : (3 * q : ℝ) / (4 * q : ℝ) = 3 / 4 := by field_simp [hqpos.ne']
    exact ⟨by linarith, by linarith⟩
  have h1m_pos : 0 < 1 - μ₁⁻¹ := by linarith
  have h1m_le1 : 1 - μ₁⁻¹ ≤ 1 := by linarith [inv_pos.mpr hμ₁]
  rw [rightDenom_def]
  have hmul : 4 * (1 - μ₁⁻¹) * (1 - (m : ℝ) / ((4 * q : ℕ) : ℝ)) ≤ 1 - μ₁⁻¹ := by nlinarith
  linarith [inv_pos.mpr hμ₁]

/-- Exact evaluation `exp(-(1/2) μ₁ (1 - x_m)) = (rightDenom μ₁ N m)²` in the right layer. -/
theorem exp_half_right_node_eq {N : ℕ} {μ₀ μ₁ ε₁ : ℝ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (hμ₁ : 0 < μ₁) (hμ₁_8 : μ₁⁻¹ ≤ 1 / 8)
    {m : ℕ} (hm1 : 3 * N / 4 ≤ m) (hm2 : m ≤ N) :
    let T := bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁
    Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x m)) = (rightDenom μ₁ N m) ^ 2 := by
  intro T
  have hd_pos := rightDenom_pos_of_mem hμ₁ hμ₁_8 hN4 hN hm1 hm2
  have hx_eq : T.x m = 1 + (4 / μ₁) * Real.log (rightDenom μ₁ N m) := by
    rw [show T.x m = bakhvalovX N 2 (1 / 2) μ₀ μ₁ m from
        congrFun (bakhvalovMesh_x N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁) m,
      bakhvalovX_eq_right hN4 hN hm1, phiBakhvalov1_def, ← rightDenom_def]
    field_simp [hμ₁.ne']; ring
  rw [hx_eq, show -(1 / 2 : ℝ) * μ₁ * (1 - (1 + (4 / μ₁) * Real.log (rightDenom μ₁ N m))) =
    (2 : ℕ) * Real.log (rightDenom μ₁ N m) by push_cast; field_simp [hμ₁.ne']; ring,
    Real.exp_nat_mul, Real.exp_log hd_pos]

/-- Two-sided step-size bounds on right-layer intervals `[x_{3N/4+s}, x_{3N/4+s+1}]`. -/
theorem hx_right_step_s_bounds {N s : ℕ} {μ₀ μ₁ ε₁ : ℝ}
    (hN4 : 4 ∣ N) (hN : 0 < N) (hμ₁ : 0 < μ₁) (hμ₁_N : μ₁⁻¹ ≤ (N : ℝ)⁻¹)
    (hμ₁_8 : μ₁⁻¹ ≤ 1 / 8) (hs2 : 2 ≤ s) (hsm : 3 * N / 4 + s + 1 ≤ N) :
    let T := bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁
    (14 / (5 * ((s : ℝ) + 1))) * μ₁⁻¹ ≤ T.hx (3 * N / 4 + s) ∧
      T.hx (3 * N / 4 + s) ≤ (32 / (7 * (s : ℝ))) * μ₁⁻¹ := by
  intro T
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ha := rightDenom_pos_of_mem hμ₁ hμ₁_8 hN4 hN (by omega : 3 * N / 4 ≤ 3 * N / 4 + s)
    (by omega)
  have hb := rightDenom_pos_of_mem hμ₁ hμ₁_8 hN4 hN (by omega : 3 * N / 4 ≤ 3 * N / 4 + (s + 1))
    (by omega)
  have h1m_lo : 7 / 8 ≤ 1 - μ₁⁻¹ := by linarith
  have h1m_hi : 1 - μ₁⁻¹ ≤ 1 := by linarith [inv_pos.mpr hμ₁]
  have hdiff : rightDenom μ₁ N (3 * N / 4 + (s + 1)) - rightDenom μ₁ N (3 * N / 4 + s) =
      4 * (1 - μ₁⁻¹) * (N : ℝ)⁻¹ := by
    rw [rightDenom_shift hN4 hN, rightDenom_shift hN4 hN]; push_cast; ring
  have hba_le : rightDenom μ₁ N (3 * N / 4 + s) ≤ rightDenom μ₁ N (3 * N / 4 + (s + 1)) := by
    linarith [hdiff, show 0 ≤ 4 * (1 - μ₁⁻¹) * (N : ℝ)⁻¹ by positivity]
  have hhx_log : T.hx (3 * N / 4 + s) =
      (4 / μ₁) * Real.log (rightDenom μ₁ N (3 * N / 4 + (s + 1)) /
        rightDenom μ₁ N (3 * N / 4 + s)) := by
    dsimp [T]
    rw [TensorMesh.hx_def, bakhvalovMesh_x, bakhvalovX_eq_right hN4 hN (by omega),
      bakhvalovX_eq_right hN4 hN (by omega), phiBakhvalov1_def, phiBakhvalov1_def,
      show 3 * N / 4 + s + 1 = 3 * N / 4 + (s + 1) by omega,
      ← rightDenom_def, ← rightDenom_def, Real.log_div hb.ne' ha.ne']
    field_simp [hμ₁.ne']; ring
  have hlog_lo : (4 * (1 - μ₁⁻¹) * (N : ℝ)⁻¹) / rightDenom μ₁ N (3 * N / 4 + (s + 1)) ≤
      Real.log (rightDenom μ₁ N (3 * N / 4 + (s + 1)) / rightDenom μ₁ N (3 * N / 4 + s)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [show Real.log (rightDenom μ₁ N (3 * N / 4 + s) /
          rightDenom μ₁ N (3 * N / 4 + (s + 1))) =
        -Real.log (rightDenom μ₁ N (3 * N / 4 + (s + 1)) /
          rightDenom μ₁ N (3 * N / 4 + s)) by rw [← Real.log_inv, inv_div]] at h1
    have h2 : 1 - rightDenom μ₁ N (3 * N / 4 + s) / rightDenom μ₁ N (3 * N / 4 + (s + 1)) =
        (4 * (1 - μ₁⁻¹) * (N : ℝ)⁻¹) / rightDenom μ₁ N (3 * N / 4 + (s + 1)) := by
      rw [← hdiff]; field_simp [hb.ne']
    linarith
  have hlog_hi : Real.log (rightDenom μ₁ N (3 * N / 4 + (s + 1)) /
        rightDenom μ₁ N (3 * N / 4 + s)) ≤
      (4 * (1 - μ₁⁻¹) * (N : ℝ)⁻¹) / rightDenom μ₁ N (3 * N / 4 + s) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have h2 : rightDenom μ₁ N (3 * N / 4 + (s + 1)) / rightDenom μ₁ N (3 * N / 4 + s) - 1 =
        (4 * (1 - μ₁⁻¹) * (N : ℝ)⁻¹) / rightDenom μ₁ N (3 * N / 4 + s) := by
      rw [← hdiff]; field_simp [ha.ne']
    linarith
  have hbd_a := rightDenom_bounds hμ₁ hN4 hN hμ₁_N hμ₁_8 hs2
  have hbd_b := rightDenom_bounds hμ₁ hN4 hN hμ₁_N hμ₁_8 (by omega : 2 ≤ s + 1)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  rw [hhx_log]
  constructor
  · have hb_hi : rightDenom μ₁ N (3 * N / 4 + (s + 1)) ≤ 5 * (((s : ℝ) + 1) / (N : ℝ)) := by
      simpa using hbd_b.2
    have hfrac : (7 / 2 : ℝ) * (N : ℝ)⁻¹ / (5 * (((s : ℝ) + 1) / (N : ℝ))) ≤
        (4 * (1 - μ₁⁻¹) * (N : ℝ)⁻¹) / rightDenom μ₁ N (3 * N / 4 + (s + 1)) :=
      div_le_div₀ (by positivity) (by nlinarith [inv_pos.mpr hNpos]) hb hb_hi
    have hstep : (7 / 2 : ℝ) * (N : ℝ)⁻¹ / (5 * (((s : ℝ) + 1) / (N : ℝ))) =
        7 / (10 * ((s : ℝ) + 1)) := by field_simp [hNpos.ne']; ring
    calc (14 / (5 * ((s : ℝ) + 1))) * μ₁⁻¹
        = (4 / μ₁) * (7 / (10 * ((s : ℝ) + 1))) := by field_simp [hμ₁.ne']; ring
      _ ≤ (4 / μ₁) * Real.log _ :=
          mul_le_mul_of_nonneg_left ((hstep ▸ hfrac).trans hlog_lo) (by positivity)
  · have hfrac : (4 * (1 - μ₁⁻¹) * (N : ℝ)⁻¹) / rightDenom μ₁ N (3 * N / 4 + s) ≤
        (4 * (N : ℝ)⁻¹) / ((7 / 2 : ℝ) * ((s : ℝ) / (N : ℝ))) :=
      div_le_div₀ (by positivity) (by nlinarith [inv_pos.mpr hNpos]) (by positivity) hbd_a.1
    have hstep : (4 * (N : ℝ)⁻¹) / ((7 / 2 : ℝ) * ((s : ℝ) / (N : ℝ))) = 8 / (7 * (s : ℝ)) := by
      field_simp [hNpos.ne', hs_pos.ne']; ring
    calc (4 / μ₁) * Real.log _
        ≤ (4 / μ₁) * (8 / (7 * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left (hlog_hi.trans (hfrac.trans_eq hstep)) (by positivity)
      _ = (32 / (7 * (s : ℝ))) * μ₁⁻¹ := by ring

/-- Paired even/odd right-layer cell step-size, aspect-ratio, and exponential-weight bounds for
`r ∈ Ico 1 (2^K)` (`j = 3N/8 + r`). -/
theorem hx_right_cell_bounds {K : ℕ} (hK : 4 ≤ K) {r : ℕ}
    (hr : r ∈ Finset.Ico (1 : ℕ) (2 ^ K)) :
    let N := errN K
    let ε₁ := errEps1 K
    let ε₂ := errEps2 K
    let μ₁ := mu1 1 1 ε₁ ε₂
    let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    let j := 3 * N / 8 + r
    (14 / (15 * (r : ℝ))) * μ₁⁻¹ ≤ T.hx (2 * j) ∧
      T.hx (2 * j) ≤ (16 / (7 * (r : ℝ))) * μ₁⁻¹ ∧
      T.hx (2 * j) ≤ 4 * μ₁⁻¹ ∧
      (7 / (10 * (r : ℝ))) * μ₁⁻¹ ≤ T.hx (2 * j + 1) ∧
      T.hx (2 * j + 1) ≤ (16 / (7 * (r : ℝ))) * μ₁⁻¹ ∧
      T.hx (2 * j) / T.hx (2 * j + 1) ≤ 4 ∧
      49 * ((r : ℝ) / (N : ℝ)) ^ 2 ≤ Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - T.x (2 * j))) := by
  intro N ε₁ ε₂ μ₁ T j
  let μ₀ := mu0 exampleCoeffs.maxB 1 ε₁ ε₂
  rcases errParams_ok hK with ⟨hR, _, _, _, _, _, _, _, hμ₁_N, hμ₁_8, _, _, _⟩
  have hμ₁ : 0 < μ₁ := mu1_pos hR.eps1_pos zero_lt_one
  have hr' := Finset.mem_Ico.mp hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr'.1
  have hr_pos : (0 : ℝ) < r := by linarith
  have hNpos : 0 < N := by dsimp [N]; rw [errN_def]; positivity
  have hN4 : 4 ∣ N := errN_dvd4 K
  have h2j : 2 * j = 3 * N / 4 + 2 * r := by dsimp [j, N]; rw [errN_def]; omega
  have h2j1 : 2 * j + 1 = 3 * N / 4 + (2 * r + 1) := by dsimp [j, N]; rw [errN_def]; omega
  have hbd2 : 3 * N / 4 + 2 * r + 1 ≤ N := by dsimp [N]; rw [errN_def]; omega
  have hbd3 : 3 * N / 4 + (2 * r + 1) + 1 ≤ N := by dsimp [N]; rw [errN_def]; omega
  have hT_eq : T = bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def exampleCoeffs N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
  rw [hT_eq]
  have heven := hx_right_step_s_bounds (μ₀ := μ₀) (μ₁ := μ₁) (ε₁ := ε₁) hN4 hNpos hμ₁ hμ₁_N
    hμ₁_8 (by omega : 2 ≤ 2 * r) hbd2
  have hodd := hx_right_step_s_bounds (μ₀ := μ₀) (μ₁ := μ₁) (ε₁ := ε₁) hN4 hNpos hμ₁ hμ₁_N
    hμ₁_8 (by omega : 2 ≤ 2 * r + 1) hbd3
  rw [← h2j] at heven; rw [← h2j1] at hodd
  have h2r1_le : (2 * r : ℕ) + 1 ≤ 3 * (r : ℝ) := by push_cast; linarith
  have h2r2_le : ((2 * r + 1 : ℕ) : ℝ) + 1 ≤ 4 * (r : ℝ) := by push_cast; linarith
  have heven_lo : (14 / (15 * (r : ℝ))) * μ₁⁻¹ ≤
      (bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁).hx (2 * j) := by
    refine le_trans ?_ heven.1
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by nlinarith)) (inv_nonneg.mpr hμ₁.le)
  have heven_hi : (bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁).hx (2 * j) ≤
      (16 / (7 * (r : ℝ))) * μ₁⁻¹ := by
    refine heven.2.trans_eq ?_; push_cast; ring
  have heven_4 : (bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁).hx (2 * j) ≤ 4 * μ₁⁻¹ := by
    refine heven_hi.trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hμ₁.le))
    rw [div_le_iff₀ (by positivity)]; linarith
  have hodd_lo : (7 / (10 * (r : ℝ))) * μ₁⁻¹ ≤
      (bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁).hx (2 * j + 1) := by
    refine le_trans ?_ hodd.1
    have hfrac : (7 / (10 * (r : ℝ))) = 14 / (5 * (4 * (r : ℝ))) := by ring
    rw [hfrac]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
      (inv_nonneg.mpr hμ₁.le)
  have hodd_hi : (bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁).hx (2 * j + 1) ≤
      (16 / (7 * (r : ℝ))) * μ₁⁻¹ := by
    refine hodd.2.trans ?_
    rw [show (16 / (7 * (r : ℝ))) = 32 / (7 * (2 * (r : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (by push_cast; linarith)) (inv_nonneg.mpr hμ₁.le)
  have hratio : (bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁).hx (2 * j) /
      (bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁).hx (2 * j + 1) ≤ 4 := by
    calc (bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁).hx (2 * j) /
          (bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁).hx (2 * j + 1)
        ≤ ((16 / (7 * (r : ℝ))) * μ₁⁻¹) / ((7 / (10 * (r : ℝ))) * μ₁⁻¹) :=
          div_le_div₀ (by positivity) heven_hi (by positivity) hodd_lo
      _ = 160 / 49 := by field_simp [hr_pos.ne', hμ₁.ne']; ring
      _ ≤ 4 := by norm_num
  have hexp_eq := exp_half_right_node_eq (μ₀ := μ₀) (μ₁ := μ₁) (ε₁ := ε₁) hN4 hNpos hμ₁ hμ₁_8
    (m := 2 * j) (by omega) (by omega)
  have hden_lo := (rightDenom_bounds hμ₁ hN4 hNpos hμ₁_N hμ₁_8 (s := 2 * r) (by omega)).1
  rw [← h2j] at hden_lo
  have h49 : 7 * ((r : ℝ) / (N : ℝ)) ≤ rightDenom μ₁ N (2 * j) := by
    refine le_trans ?_ hden_lo; push_cast; ring_nf; rfl
  have hexp_lo : 49 * ((r : ℝ) / (N : ℝ)) ^ 2 ≤
      Real.exp (-(1 / 2 : ℝ) * μ₁ *
        (1 - (bakhvalovMesh N 2 (1 / 2) (1 / 4) μ₀ μ₁ ε₁).x (2 * j))) := by
    rw [hexp_eq]
    calc 49 * ((r : ℝ) / (N : ℝ)) ^ 2 = (7 * ((r : ℝ) / (N : ℝ))) ^ 2 := by ring
      _ ≤ (rightDenom μ₁ N (2 * j)) ^ 2 := pow_le_pow_left₀ (by positivity) h49 2
  exact ⟨heven_lo, heven_hi, heven_4, hodd_lo, hodd_hi, hratio, hexp_lo⟩

end ParamAndMeshSetup

/-! ### 2. Perturbed Layer Decomposition, Classical BVP, and $E_{11}$ Derivatives -/

section BumpDecompositionSection

/-- Exact benchmark right exponential-layer component `E₁₁^ex = X₁₁(x) Y_S(y)`. -/
@[expose] def e11Ex (ε₁ ε₂ : ℝ) (q : ℝ × ℝ) : ℝ :=
  exampleX11 ε₁ ε₂ q.1 * exampleYS ε₁ q.2

/-- Perturbing right-layer bubble component `E₁₁^bump = xBump(x) Y_S(y)`. -/
@[expose] def e11Bump (T : TensorMesh) (N : ℕ) (μ₁ ε₁ : ℝ) (q : ℝ × ℝ) : ℝ :=
  xBump T N μ₁ q.1 * exampleYS ε₁ q.2

theorem e11Ex_def (ε₁ ε₂ : ℝ) (q : ℝ × ℝ) :
    e11Ex ε₁ ε₂ q = exampleX11 ε₁ ε₂ q.1 * exampleYS ε₁ q.2 := rfl

theorem e11Ex_eq_exampleDecomp_E11 (ε₁ ε₂ : ℝ) :
    e11Ex ε₁ ε₂ = (exampleDecomp ε₁ ε₂).E11 := rfl

theorem e11Bump_def (T : TensorMesh) (N : ℕ) (μ₁ ε₁ : ℝ) (q : ℝ × ℝ) :
    e11Bump T N μ₁ ε₁ q = xBump T N μ₁ q.1 * exampleYS ε₁ q.2 := rfl

/-- Perturbed nine-term decomposition obtained by adding `xBump(x) (Y_S + Y₂₀ + Y₂₁)(y)` across
`E₁₁`, `E₃₂`, and `E₃₃`. -/
@[expose] def bumpDecomp (T : TensorMesh) (N : ℕ) (μ₁ ε₁ ε₂ : ℝ) : NineTermDecomp where
  S := (exampleDecomp ε₁ ε₂).S
  E10 := (exampleDecomp ε₁ ε₂).E10
  E11 := fun q ↦ e11Ex ε₁ ε₂ q + e11Bump T N μ₁ ε₁ q
  E20 := (exampleDecomp ε₁ ε₂).E20
  E21 := (exampleDecomp ε₁ ε₂).E21
  E31 := (exampleDecomp ε₁ ε₂).E31
  E32 := fun q ↦ (exampleDecomp ε₁ ε₂).E32 q + xBump T N μ₁ q.1 * exampleY20 ε₁ q.2
  E33 := fun q ↦ (exampleDecomp ε₁ ε₂).E33 q + xBump T N μ₁ q.1 * exampleY21 ε₁ q.2
  E34 := (exampleDecomp ε₁ ε₂).E34

theorem bumpDecomp_E11 (T : TensorMesh) (N : ℕ) (μ₁ ε₁ ε₂ : ℝ) (q : ℝ × ℝ) :
    (bumpDecomp T N μ₁ ε₁ ε₂).E11 q = e11Ex ε₁ ε₂ q + e11Bump T N μ₁ ε₁ q := rfl

private lemma contDiff_sepProd {n : WithTop ℕ∞} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ f q.1 * g q.2) :=
  (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)

/-- Pointwise identity for the total solution of `bumpDecomp`. -/
theorem bumpDecomp_total_eq (T : TensorMesh) (N : ℕ) (μ₁ ε₁ ε₂ : ℝ) (q : ℝ × ℝ) :
    (bumpDecomp T N μ₁ ε₁ ε₂).total q = exampleExactSol ε₁ ε₂ q +
      xBump T N μ₁ q.1 * (exampleYS ε₁ q.2 + exampleY20 ε₁ q.2 + exampleY21 ε₁ q.2) := by
  have hsum : (exampleDecomp ε₁ ε₂).total q = exampleExactSol ε₁ ε₂ q :=
    total_exampleDecomp_eq ε₁ ε₂ q
  rw [NineTermDecomp.total_def] at hsum ⊢
  change (exampleDecomp ε₁ ε₂).S q + (exampleDecomp ε₁ ε₂).E10 q +
      (e11Ex ε₁ ε₂ q + e11Bump T N μ₁ ε₁ q) + (exampleDecomp ε₁ ε₂).E20 q +
      (exampleDecomp ε₁ ε₂).E21 q + (exampleDecomp ε₁ ε₂).E31 q +
      ((exampleDecomp ε₁ ε₂).E32 q + xBump T N μ₁ q.1 * exampleY20 ε₁ q.2) +
      ((exampleDecomp ε₁ ε₂).E33 q + xBump T N μ₁ q.1 * exampleY21 ε₁ q.2) +
      (exampleDecomp ε₁ ε₂).E34 q = _
  rw [e11Ex_eq_exampleDecomp_E11, e11Bump_def]
  linarith

private lemma iteratedPartialDeriv_add {i j : ℕ} {u v : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ((i + j : ℕ) : WithTop ℕ∞) u)
    (hv : ContDiff ℝ ((i + j : ℕ) : WithTop ℕ∞) v) (q : ℝ × ℝ) :
    iteratedPartialDeriv i j (fun p ↦ u p + v p) q =
      iteratedPartialDeriv i j u q + iteratedPartialDeriv i j v q := by
  have hu0j : ContDiff ℝ (i : WithTop ℕ∞) (iteratedPartialDeriv 0 j u) :=
    contDiff_iteratedPartialDeriv (m := i) (i := 0) (j := j) (by simpa [zero_add] using hu)
  have hv0j : ContDiff ℝ (i : WithTop ℕ∞) (iteratedPartialDeriv 0 j v) :=
    contDiff_iteratedPartialDeriv (m := i) (i := 0) (j := j) (by simpa [zero_add] using hv)
  have hinner : (fun s ↦ iteratedDeriv j (fun t ↦ u (s, t) + v (s, t)) q.2) =
      fun s ↦ iteratedPartialDeriv 0 j u (s, q.2) + iteratedPartialDeriv 0 j v (s, q.2) := by
    ext s
    have hus : ContDiff ℝ (j : WithTop ℕ∞) (fun t ↦ u (s, t)) :=
      (hu.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast Nat.le_add_left j i)
    have hvs : ContDiff ℝ (j : WithTop ℕ∞) (fun t ↦ v (s, t)) :=
      (hv.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast Nat.le_add_left j i)
    change iteratedDeriv j ((fun t ↦ u (s, t)) + (fun t ↦ v (s, t))) q.2 = _
    rw [iteratedDeriv_add hus.contDiffAt hvs.contDiffAt, iteratedPartialDeriv_def,
      iteratedPartialDeriv_def, iteratedDeriv_zero, iteratedDeriv_zero]
  have hu_eq : (fun s ↦ iteratedPartialDeriv 0 j u (s, q.2)) =
      fun s ↦ iteratedDeriv j (fun t ↦ u (s, t)) q.2 := by
    ext s; simp [iteratedPartialDeriv_def]
  have hv_eq : (fun s ↦ iteratedPartialDeriv 0 j v (s, q.2)) =
      fun s ↦ iteratedDeriv j (fun t ↦ v (s, t)) q.2 := by
    ext s; simp [iteratedPartialDeriv_def]
  rw [iteratedPartialDeriv_def, hinner]
  change iteratedDeriv i ((fun s ↦ iteratedPartialDeriv 0 j u (s, q.2)) +
      (fun s ↦ iteratedPartialDeriv 0 j v (s, q.2))) q.1 = _
  have hu_cd : ContDiffAt ℝ i (fun s ↦ iteratedPartialDeriv 0 j u (s, q.2)) q.1 :=
    (hu0j.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hv_cd : ContDiffAt ℝ i (fun s ↦ iteratedPartialDeriv 0 j v (s, q.2)) q.1 :=
    (hv0j.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  rw [iteratedDeriv_add hu_cd hv_cd, hu_eq, hv_eq, iteratedPartialDeriv_def,
    iteratedPartialDeriv_def]

/-- Full classical BVP, corner compatibility, Assumption 1 (`C_u = 2`), $C^2$ regularity, and
`IsExpRightBounded` verification for `bumpDecomp` at `K ≥ 4`. -/
theorem bumpDecomp_properties {K : ℕ} (hK : 4 ≤ K) :
    let N := errN K
    let ε₁ := errEps1 K
    let ε₂ := errEps2 K
    let μ₁ := mu1 1 1 ε₁ ε₂
    let T := exampleCoeffs.bakhvalovMesh N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
    let d := bumpDecomp T N μ₁ ε₁ ε₂
    let u := d.total
    let f := exampleCoeffs.pdeOp ε₁ ε₂ u
    exampleCoeffs.IsClassicalSolution ε₁ ε₂ f u ∧
      IsZeroAtCorners f ∧
      d.IsAssumption1 exampleCoeffs u 1 (1 / 2) 1 1 ε₁ ε₂ (1 / 4) 2 ∧
      ContDiff ℝ 2 d.E11 ∧
      IsExpRightBounded d.E11 1 (1 / 2) μ₁ 2 := by
  intro N ε₁ ε₂ μ₁ T d u f
  rcases errParams_ok hK with ⟨hR, _, _, hmesh, _, _, _, _, _, _, _, _, _⟩
  have hε₁ := hR.eps1_pos
  have hε₂ := hR.eps2_pos
  have hμ₁ : 0 < μ₁ := hmesh.mu1_pos
  have hT_eq : T = bakhvalovMesh N 2 (1 / 2) (1 / 4)
      (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) μ₁ ε₁ :=
    TwoParamCoeffs.bakhvalovMesh_def exampleCoeffs N 2 (1 / 2) (1 / 4) 1 1 ε₁ ε₂
  have hT : T.IsRegular := hT_eq ▸ isRegular_bakhvalovMesh hmesh
  have hTN : T.N = N := by rw [hT_eq, bakhvalovMesh_N]
  have hN128 : 128 ≤ N := errN_ge hK
  have hx_lt_L : 0 < T.x (3 * N / 4 + 2) := by
    rw [← hT.2.2.2.1]; exact hT.x_lt_x (by omega) (by rw [hTN]; omega)
  have hx_lt_R : T.x (N - 1) < 1 := by
    rw [← hT.2.2.2.2.1, hTN]; exact hT.x_lt_x (by omega) (by omega)
  have hxb_0 : xBump T N μ₁ =ᶠ[nhds (0 : ℝ)] 0 :=
    Filter.mem_of_superset (Iio_mem_nhds hx_lt_L) fun x hx ↦
      xBump_eq_zero_near_ends hT (errN_dvd8 K) (by rw [hTN]) μ₁ (Or.inl hx.le)
  have hxb_1 : xBump T N μ₁ =ᶠ[nhds (1 : ℝ)] 0 :=
    Filter.mem_of_superset (Ioi_mem_nhds hx_lt_R) fun x hx ↦
      xBump_eq_zero_near_ends hT (errN_dvd8 K) (by rw [hTN]) μ₁ (Or.inr hx.le)
  have hbc : IsDirichletBC u := by
    rw [isDirichletBC_iff_sides]
    have hy_sum : ∀ y : ℝ,
        exampleYS ε₁ y + exampleY20 ε₁ y + exampleY21 ε₁ y =
          (1 - Real.exp (-y / Real.sqrt ε₁)) * (1 - Real.exp (-(1 - y) / Real.sqrt ε₁)) :=
      fun y ↦ by simp only [exampleYS_apply, exampleY20_def, exampleY21_def]
                 rw [show Real.exp (-1 / Real.sqrt ε₁) =
                   Real.exp (-y / Real.sqrt ε₁) * Real.exp (-(1 - y) / Real.sqrt ε₁) by
                   rw [← Real.exp_add]; congr 1; rw [← add_div]; congr 1; ring]; ring
    have hsol0 := isDirichletBC_iff_sides.mp (isDirichletBC_exampleExactSol ε₁ ε₂)
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp [u]; rw [bumpDecomp_total_eq, hxb_0.eq_of_nhds]; simp [hsol0.1 y hy]
    · dsimp [u]; rw [bumpDecomp_total_eq, hxb_1.eq_of_nhds]; simp [hsol0.2.1 y hy]
    · dsimp [u]; rw [bumpDecomp_total_eq, hy_sum 0]; simp [hsol0.2.2.1 x hx]
    · dsimp [u]; rw [bumpDecomp_total_eq, hy_sum 1]; simp [hsol0.2.2.2 x hx]
  have hsol : exampleCoeffs.IsClassicalSolution ε₁ ε₂ f u :=
    exampleCoeffs.isClassicalSolution_of_f_eq_pdeOp ε₁ ε₂ hbc
  have hcorner : IsZeroAtCorners f := by
    have h_at : ∀ x y : ℝ, x ∈ ({0, 1} : Set ℝ) → y ∈ ({0, 1} : Set ℝ) →
        f (x, y) = exampleRHS ε₁ ε₂ (x, y) := fun x y hx hy ↦ by
      have hxb_eq : xBump T N μ₁ =ᶠ[nhds x] 0 := by
        rcases hx with rfl | rfl <;> assumption
      have hx_slice : (fun s ↦ u (s, y)) =ᶠ[nhds x] fun s ↦ exampleExactSol ε₁ ε₂ (s, y) :=
        hxb_eq.mono fun s hs ↦ by
          have hs' : xBump T N μ₁ s = 0 := hs
          dsimp [u]; rw [bumpDecomp_total_eq, hs', zero_mul, add_zero]
      have hxb_x0 : xBump T N μ₁ x = 0 := hxb_eq.eq_of_nhds
      have hy_slice : (fun t ↦ u (x, t)) = fun t ↦ exampleExactSol ε₁ ε₂ (x, t) := by
        ext t; dsimp [u]; rw [bumpDecomp_total_eq, hxb_x0, zero_mul, add_zero]
      have hu_eq : u (x, y) = exampleExactSol ε₁ ε₂ (x, y) := congrFun hy_slice y
      have hdx : partialDerivX u (x, y) = partialDerivX (exampleExactSol ε₁ ε₂) (x, y) :=
        hx_slice.deriv_eq
      have hxx : iteratedPartialDeriv 2 0 u (x, y) =
          iteratedPartialDeriv 2 0 (exampleExactSol ε₁ ε₂) (x, y) := by
        simp only [iteratedPartialDeriv_def, iteratedDeriv_succ]
        exact Filter.EventuallyEq.deriv_eq
          ((eventually_eventually_nhds.mpr hx_slice).mono fun _ h ↦ Filter.EventuallyEq.deriv_eq h)
      have hyy : iteratedPartialDeriv 0 2 u (x, y) =
          iteratedPartialDeriv 0 2 (exampleExactSol ε₁ ε₂) (x, y) := by
        simp only [iteratedPartialDeriv_def, iteratedDeriv_zero]; rw [hy_slice]
      dsimp [f]; rw [TwoParamCoeffs.pdeOp_def, exampleRHS_def, TwoParamCoeffs.pdeOp_def,
        laplacian2D_def, laplacian2D_def, hxx, hyy, hdx, hu_eq]
    have hc0 := isZeroAtCorners_exampleRHS ε₁ ε₂
    exact ⟨(h_at 0 0 (Or.inl rfl) (Or.inl rfl)).trans hc0.1,
      (h_at 0 1 (Or.inl rfl) (Or.inr rfl)).trans hc0.2.1,
      (h_at 1 1 (Or.inr rfl) (Or.inr rfl)).trans hc0.2.2.1,
      (h_at 1 0 (Or.inr rfl) (Or.inl rfl)).trans hc0.2.2.2⟩
  have hsm_ex := smoothComponents_exampleDecomp 1 ε₁ ε₂
  have hxb_sm : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (xBump T N μ₁) := contDiff_xBump T N μ₁
  have hyS_sm : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (exampleYS ε₁) := contDiff_const
  have hy20_sm : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (exampleY20 ε₁) :=
    (Real.contDiff_exp.comp (contDiff_id.neg.div_const _)).neg
  have hy21_sm : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (exampleY21 ε₁) :=
    (Real.contDiff_exp.comp ((contDiff_const.sub contDiff_id).neg.div_const _)).neg
  have hsm : d.SmoothComponents 1 :=
    ⟨hsm_ex.1, hsm_ex.2.1, hsm_ex.2.2.1.add (contDiff_sepProd hxb_sm hyS_sm),
      hsm_ex.2.2.2.1, hsm_ex.2.2.2.2.1, hsm_ex.2.2.2.2.2.1,
      hsm_ex.2.2.2.2.2.2.1.add (contDiff_sepProd hxb_sm hy20_sm),
      hsm_ex.2.2.2.2.2.2.2.1.add (contDiff_sepProd hxb_sm hy21_sm),
      hsm_ex.2.2.2.2.2.2.2.2⟩
  have hhx : ∀ j ∈ Finset.Ico (3 * N / 8 + 1) (N / 2), T.hx (2 * j) ≤ 4 * μ₁⁻¹ := fun j hj ↦ by
    have hj' := Finset.mem_Ico.mp hj
    have hN_eq : N = 8 * 2 ^ K := errN_def K
    have hr : j - 3 * N / 8 ∈ Finset.Ico (1 : ℕ) (2 ^ K) := Finset.mem_Ico.mpr
      ⟨by omega, by rw [hN_eq] at hj' ⊢; omega⟩
    have hb : T.hx (2 * (3 * N / 8 + (j - 3 * N / 8))) ≤ 4 * μ₁⁻¹ :=
      (hx_right_cell_bounds hK hr).2.2.1
    rwa [show 3 * N / 8 + (j - 3 * N / 8) = j by omega] at hb
  have hb_xBump : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i : ℕ, i ≤ 1 + 1 →
      |iteratedDeriv i (xBump T N μ₁) x| ≤
        (1 / 2 : ℝ) * μ₁ ^ i * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - x)) := fun x hx i hi ↦
    iteratedDeriv_xBump_le hT (by rw [hTN]) hμ₁ hhx hx hi
  have hb_bump_e11 : IsExpRightBounded (e11Bump T N μ₁ ε₁) 1 (1 / 2) μ₁ 1 := by
    have h1 := isExpRightBounded_sepProd hb_xBump
      (fun y hy j _ ↦ (exampleY_deriv_bounds hε₁ y hy j).1)
    rw [show e11Bump T N μ₁ ε₁ = fun q ↦ xBump T N μ₁ q.1 * exampleYS ε₁ q.2 from rfl]
    simpa only [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using h1
  have hb_bump_e32 :
      IsCorner32Bounded (fun q ↦ xBump T N μ₁ q.1 * exampleY20 ε₁ q.2) 1 (1 / 2) μ₁ ε₁ (1 / 4) 1 :=
    (isCorner32Bounded_sepProd hb_xBump
      (fun y hy j _ ↦ (exampleY_deriv_bounds hε₁ y hy j).2.1)).mono_const hμ₁.le hε₁.le
      (by norm_num)
  have hb_bump_e33 :
      IsCorner33Bounded (fun q ↦ xBump T N μ₁ q.1 * exampleY21 ε₁ q.2) 1 (1 / 2) μ₁ ε₁ (1 / 4) 1 :=
    (isCorner33Bounded_sepProd hb_xBump
      (fun y hy j _ ↦ (exampleY_deriv_bounds hε₁ y hy j).2.2)).mono_const hμ₁.le hε₁.le
      (by norm_num)
  have hcb_ex := hasComponentBounds_exampleDecomp 1 (pParam := (1 / 2 : ℝ)) (delta := (1 / 4 : ℝ))
    hε₁ hε₂ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hE11_bd : IsExpRightBounded d.E11 1 (1 / 2) μ₁ 2 := fun q hq i j hij ↦ by
    have hsm_a : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (e11Ex ε₁ ε₂) := hsm_ex.2.2.1
    have hsm_b : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (e11Bump T N μ₁ ε₁) :=
      contDiff_sepProd hxb_sm hyS_sm
    have hadd_p : iteratedPartialDeriv i j (fun p ↦ e11Ex ε₁ ε₂ p + e11Bump T N μ₁ ε₁ p) q =
        iteratedPartialDeriv i j (e11Ex ε₁ ε₂) q +
          iteratedPartialDeriv i j (e11Bump T N μ₁ ε₁) q :=
      iteratedPartialDeriv_add (hsm_a.of_le (by exact_mod_cast hij))
        (hsm_b.of_le (by exact_mod_cast hij)) q
    have h1 : |iteratedPartialDeriv i j (e11Ex ε₁ ε₂) q| ≤
        1 * μ₁ ^ i * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - q.1)) := hcb_ex.2.2.1 q hq i j hij
    have h2 : |iteratedPartialDeriv i j (e11Bump T N μ₁ ε₁) q| ≤
        1 * μ₁ ^ i * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - q.1)) := hb_bump_e11 q hq i j hij
    change |iteratedPartialDeriv i j (fun p ↦ e11Ex ε₁ ε₂ p + e11Bump T N μ₁ ε₁ p) q| ≤ _
    rw [hadd_p]; refine (abs_add_le _ _).trans ?_; linarith
  have hE32_bd : IsCorner32Bounded d.E32 1 (1 / 2) μ₁ ε₁ (1 / 4) 2 := fun q hq i j hij ↦ by
    have hsm_a : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) ((exampleDecomp ε₁ ε₂).E32) :=
      hsm_ex.2.2.2.2.2.2.1
    have hsm_b : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞)
        (fun p : ℝ × ℝ ↦ xBump T N μ₁ p.1 * exampleY20 ε₁ p.2) :=
      contDiff_sepProd hxb_sm hy20_sm
    have hadd_p : iteratedPartialDeriv i j (fun p ↦ (exampleDecomp ε₁ ε₂).E32 p +
          xBump T N μ₁ p.1 * exampleY20 ε₁ p.2) q =
        iteratedPartialDeriv i j ((exampleDecomp ε₁ ε₂).E32) q +
          iteratedPartialDeriv i j (fun p ↦ xBump T N μ₁ p.1 * exampleY20 ε₁ p.2) q :=
      iteratedPartialDeriv_add (hsm_a.of_le (by exact_mod_cast hij))
        (hsm_b.of_le (by exact_mod_cast hij)) q
    have h1 : |iteratedPartialDeriv i j (exampleDecomp ε₁ ε₂).E32 q| ≤
        1 * ε₁ ^ (-(j : ℝ) / 2) * μ₁ ^ i * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - q.1)) *
          Real.exp (-(1 / 4 : ℝ) * q.2 / Real.sqrt ε₁) := hcb_ex.2.2.2.2.2.2.1 q hq i j hij
    have h2 : |iteratedPartialDeriv i j (fun p ↦ xBump T N μ₁ p.1 * exampleY20 ε₁ p.2) q| ≤
        1 * ε₁ ^ (-(j : ℝ) / 2) * μ₁ ^ i * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - q.1)) *
          Real.exp (-(1 / 4 : ℝ) * q.2 / Real.sqrt ε₁) := hb_bump_e32 q hq i j hij
    change |iteratedPartialDeriv i j (fun p ↦ (exampleDecomp ε₁ ε₂).E32 p +
      xBump T N μ₁ p.1 * exampleY20 ε₁ p.2) q| ≤ _
    rw [hadd_p]; refine (abs_add_le _ _).trans ?_; linarith
  have hE33_bd : IsCorner33Bounded d.E33 1 (1 / 2) μ₁ ε₁ (1 / 4) 2 := fun q hq i j hij ↦ by
    have hsm_a : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) ((exampleDecomp ε₁ ε₂).E33) :=
      hsm_ex.2.2.2.2.2.2.2.1
    have hsm_b : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞)
        (fun p : ℝ × ℝ ↦ xBump T N μ₁ p.1 * exampleY21 ε₁ p.2) :=
      contDiff_sepProd hxb_sm hy21_sm
    have hadd_p : iteratedPartialDeriv i j (fun p ↦ (exampleDecomp ε₁ ε₂).E33 p +
          xBump T N μ₁ p.1 * exampleY21 ε₁ p.2) q =
        iteratedPartialDeriv i j ((exampleDecomp ε₁ ε₂).E33) q +
          iteratedPartialDeriv i j (fun p ↦ xBump T N μ₁ p.1 * exampleY21 ε₁ p.2) q :=
      iteratedPartialDeriv_add (hsm_a.of_le (by exact_mod_cast hij))
        (hsm_b.of_le (by exact_mod_cast hij)) q
    have h1 : |iteratedPartialDeriv i j (exampleDecomp ε₁ ε₂).E33 q| ≤
        1 * ε₁ ^ (-(j : ℝ) / 2) * μ₁ ^ i * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - q.1)) *
          Real.exp (-(1 / 4 : ℝ) * (1 - q.2) / Real.sqrt ε₁) := hcb_ex.2.2.2.2.2.2.2.1 q hq i j hij
    have h2 : |iteratedPartialDeriv i j (fun p ↦ xBump T N μ₁ p.1 * exampleY21 ε₁ p.2) q| ≤
        1 * ε₁ ^ (-(j : ℝ) / 2) * μ₁ ^ i * Real.exp (-(1 / 2 : ℝ) * μ₁ * (1 - q.1)) *
          Real.exp (-(1 / 4 : ℝ) * (1 - q.2) / Real.sqrt ε₁) := hb_bump_e33 q hq i j hij
    change |iteratedPartialDeriv i j (fun p ↦ (exampleDecomp ε₁ ε₂).E33 p +
      xBump T N μ₁ p.1 * exampleY21 ε₁ p.2) q| ≤ _
    rw [hadd_p]; refine (abs_add_le _ _).trans ?_; linarith
  have hcb : d.HasComponentBounds 1 (1 / 2) (mu0 exampleCoeffs.maxB 1 ε₁ ε₂) μ₁ ε₁ (1 / 4) 2 := by
    rw [maxB_exampleCoeffs]
    exact ⟨hcb_ex.1.mono_const (by norm_num),
      hcb_ex.2.1.mono_const (mu0_pos hε₁ zero_lt_one).le (by norm_num),
      hE11_bd,
      hcb_ex.2.2.2.1.mono_const hε₁.le (by norm_num),
      hcb_ex.2.2.2.2.1.mono_const hε₁.le (by norm_num),
      hcb_ex.2.2.2.2.2.1.mono_const (mu0_pos hε₁ zero_lt_one).le hε₁.le (by norm_num),
      hE32_bd, hE33_bd,
      hcb_ex.2.2.2.2.2.2.2.2.mono_const (mu0_pos hε₁ zero_lt_one).le hε₁.le (by norm_num)⟩
  have hassump : d.IsAssumption1 exampleCoeffs u 1 (1 / 2) 1 1 ε₁ ε₂ (1 / 4) 2 :=
    ⟨fun _ _ ↦ rfl, hsm, hcb⟩
  exact ⟨hsol, hcorner, hassump, hsm.2.2.1, hE11_bd⟩

private lemma iteratedDeriv_two_exp_affine (c a b x : ℝ) :
    iteratedDeriv 2 (fun t ↦ c * Real.exp (a * t + b)) x = c * a ^ 2 * Real.exp (a * x + b) := by
  have hd1 : deriv (fun t ↦ c * Real.exp (a * t + b)) =
      fun t ↦ (c * a) * Real.exp (a * t + b) := by
    ext t
    have hlin : HasDerivAt (fun s ↦ a * s + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).fun_add (hasDerivAt_const t b)
    exact ((hlin.exp.const_mul c).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun t ↦ (c * a) * Real.exp (a * t + b)) =
      fun t ↦ (c * a) * a * Real.exp (a * t + b) := by
    ext t
    have hlin : HasDerivAt (fun s ↦ a * s + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).fun_add (hasDerivAt_const t b)
    exact ((hlin.exp.const_mul (c * a)).congr_deriv (by ring)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]; ring

/-- Second-order partial derivative estimates for `e11Ex`: only `∂²_x` is nonzero
(`O(μ₁² e^{-μ₁(1-x)})`). -/
theorem abs_iteratedPartialDeriv_e11Ex_le {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 ≤ ε₂)
    {q : ℝ × ℝ} (hq : q ∈ unitSquareClosed) :
    let μ₁ := mu1 1 1 ε₁ ε₂
    |iteratedPartialDeriv 2 0 (e11Ex ε₁ ε₂) q| ≤ μ₁ ^ 2 * Real.exp (-μ₁ * (1 - q.1)) ∧
      iteratedPartialDeriv 1 1 (e11Ex ε₁ ε₂) q = 0 ∧
      iteratedPartialDeriv 0 2 (e11Ex ε₁ ε₂) q = 0 := by
  intro μ₁
  set μ₀ := mu0 2 1 ε₁ ε₂
  have hm₀ : 0 ≤ μ₀ := (mu0_pos hε₁ zero_lt_one).le
  have hm₀₁ : μ₀ ≤ μ₁ := mu0_le_mu1 hε₁ hε₂ zero_lt_one (by norm_num) zero_lt_one
  have hm₁ : 0 ≤ μ₁ := hm₀.trans hm₀₁
  have hYS0 : ∀ t, iteratedDeriv 1 (exampleYS ε₁) t = 0 := fun t ↦ by
    rw [iteratedDeriv_one]; simp [exampleYS_def]
  have hYS2 : ∀ t, iteratedDeriv 2 (exampleYS ε₁) t = 0 := fun t ↦ by
    rw [iteratedDeriv_succ, funext hYS0]; simp
  have h11 : iteratedPartialDeriv 1 1 (e11Ex ε₁ ε₂) q = 0 := by
    rw [show e11Ex ε₁ ε₂ = fun p ↦ exampleX11 ε₁ ε₂ p.1 * exampleYS ε₁ p.2 from rfl,
      iteratedPartialDeriv_sepProd, hYS0 q.2, mul_zero]
  have h02 : iteratedPartialDeriv 0 2 (e11Ex ε₁ ε₂) q = 0 := by
    rw [show e11Ex ε₁ ε₂ = fun p ↦ exampleX11 ε₁ ε₂ p.1 * exampleYS ε₁ p.2 from rfl,
      iteratedPartialDeriv_sepProd, hYS2 q.2, mul_zero]
  have hX11_cd1 : ContDiff ℝ 2 (fun t ↦ -(1 / 4 : ℝ) * Real.exp (μ₁ * t + (-μ₁))) :=
    contDiff_const.mul
      (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hX11_cd2 : ContDiff ℝ 2 (fun t ↦ (1 / 4 : ℝ) * Real.exp ((μ₁ - μ₀) * t + (-μ₁))) :=
    contDiff_const.mul
      (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hX11_eq : exampleX11 ε₁ ε₂ =
      (fun t ↦ -(1 / 4 : ℝ) * Real.exp (μ₁ * t + (-μ₁))) +
        (fun t ↦ (1 / 4 : ℝ) * Real.exp ((μ₁ - μ₀) * t + (-μ₁))) := by
    ext t; simp only [exampleX11_def, Pi.add_apply, μ₀, μ₁]; congr 2 <;> congr 1 <;> ring
  have hX11_2 : |iteratedDeriv 2 (exampleX11 ε₁ ε₂) q.1| ≤
      (1 / 2 : ℝ) * μ₁ ^ 2 * Real.exp (-μ₁ * (1 - q.1)) := by
    rw [hX11_eq, iteratedDeriv_add hX11_cd1.contDiffAt hX11_cd2.contDiffAt,
      iteratedDeriv_two_exp_affine, iteratedDeriv_two_exp_affine]
    have hq' := mem_unitSquareClosed_iff.mp hq
    have harg1 : μ₁ * q.1 + -μ₁ = -μ₁ * (1 - q.1) := by ring
    have harg2 : (μ₁ - μ₀) * q.1 + -μ₁ ≤ -μ₁ * (1 - q.1) := by nlinarith [hq'.1]
    have hd1 : |-(1 / 4 : ℝ) * μ₁ ^ 2 * Real.exp (μ₁ * q.1 + -μ₁)| =
        (1 / 4 : ℝ) * μ₁ ^ 2 * Real.exp (-μ₁ * (1 - q.1)) := by
      rw [harg1, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
        abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hdiff_sq : (μ₁ - μ₀) ^ 2 ≤ μ₁ ^ 2 := by nlinarith
    have hd2 : |(1 / 4 : ℝ) * (μ₁ - μ₀) ^ 2 * Real.exp ((μ₁ - μ₀) * q.1 + -μ₁)| ≤
        (1 / 4 : ℝ) * μ₁ ^ 2 * Real.exp (-μ₁ * (1 - q.1)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
        abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff_sq (by norm_num))
        (Real.exp_le_exp.mpr harg2) (Real.exp_pos _).le (by positivity)
    linarith [abs_add_le (-(1 / 4 : ℝ) * μ₁ ^ 2 * Real.exp (μ₁ * q.1 + -μ₁))
      ((1 / 4 : ℝ) * (μ₁ - μ₀) ^ 2 * Real.exp ((μ₁ - μ₀) * q.1 + -μ₁))]
  have hYS_bd : |exampleYS ε₁ q.2| ≤ 2 :=
    (exampleY_deriv_bounds hε₁ q.2 ⟨(mem_unitSquareClosed_iff.mp hq).2.2.1,
      (mem_unitSquareClosed_iff.mp hq).2.2.2⟩ 0).1
  have h20 : |iteratedPartialDeriv 2 0 (e11Ex ε₁ ε₂) q| ≤ μ₁ ^ 2 * Real.exp (-μ₁ * (1 - q.1)) := by
    rw [show e11Ex ε₁ ε₂ = fun p ↦ exampleX11 ε₁ ε₂ p.1 * exampleYS ε₁ p.2 from rfl,
      iteratedPartialDeriv_sepProd, iteratedDeriv_zero, abs_mul]
    calc |iteratedDeriv 2 (exampleX11 ε₁ ε₂) q.1| * |exampleYS ε₁ q.2|
        ≤ ((1 / 2 : ℝ) * μ₁ ^ 2 * Real.exp (-μ₁ * (1 - q.1))) * 2 :=
          mul_le_mul hX11_2 hYS_bd (abs_nonneg _) (by positivity)
      _ = μ₁ ^ 2 * Real.exp (-μ₁ * (1 - q.1)) := by ring
  exact ⟨h20, h11, h02⟩

end BumpDecompositionSection

end Papers.arxiv_2011_12718
end
