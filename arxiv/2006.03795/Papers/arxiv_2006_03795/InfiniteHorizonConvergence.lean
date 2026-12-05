module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Naoya Takeishi, "An MCMC
   Method for Uncertainty Set Generation via Operator-Theoretic Metrics", arXiv:2006.03795 (v1),
   https://arxiv.org/abs/2006.03795, DOI: https://doi.org/10.1109/CDC42340.2020.9304222.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Papers.arxiv_2006_03795.KoopmanKernel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Infinite-Horizon Convergence of the Discounted Koopman Kernel

This module formalizes the infinite-horizon convergence analysis in Section IV.A of Srinivasan and
Takeishi (*An MCMC Method for Uncertainty Set Generation via Operator-Theoretic Metrics*,
`arXiv:2006.03795v1`, lines 240–266, Eq. (6) as `T → ∞`) under standard Lean axioms.

Given real `d × d` Koopman operator approximations `K₁` and `K₂` with spectral radii
`ρ(Kᵢ) = matrixSpectralRadius Kᵢ`, whenever the discount rate `lambda` satisfies
`lambda > 2 * Real.log (matrixSpectralRadius Kᵢ)` (or `matrixSpectralRadius Kᵢ = 0`, for any
`lambda : ℝ`), Gelfand's spectral radius formula yields geometric decay of
`Real.exp (-lambda * t / 2) • Kᵢ ^ t` in Frobenius norm, absolute summability of the discounted
Koopman Gram series `∑' t : ℕ, Real.exp (-lambda * t) • ((K₁ ^ t)ᵀ * (K₂ ^ t))`, and convergence of
the finite-horizon kernel `koopmanKernel m T lambda K₁ K₂` to the infinite-horizon discounted
Koopman kernel `infKoopmanKernel m lambda K₁ K₂`.

## Main declarations

* `Papers.arxiv_2006_03795.matrixSpectralRadius`, `matrixSpectralRadius_def`,
  `matrixSpectralRadius_eq_gelfandRadius`, `matrixSpectralRadius_nonneg`,
  `matrixSpectralRadius_zero`, `matrixSpectralRadius_one`, `matrixSpectralRadius_smul`,
  `matrixSpectralRadius_le_frobeniusNorm`, `matrixSpectralRadius_transpose`: real spectral radius
  of a `d × d` real matrix via complexification, and its core algebraic and norm bounds.
* `Papers.arxiv_2006_03795.tendsto_frobeniusNorm_pow_one_div`,
  `eventually_frobeniusNorm_pow_le`, `exists_frobeniusNorm_pow_le`,
  `exists_discounted_pow_geom_bound`, `tendsto_discounted_pow_zero`: Gelfand asymptotic growth
  bound and geometric decay of discounted matrix powers.
* `Papers.arxiv_2006_03795.infKoopmanGram`, `infKoopmanGram_def`,
  `infKoopmanKernel`, `infKoopmanKernel_def`, `summable_koopmanGramTerm`,
  `tendsto_koopmanGram`, `tendsto_koopmanKernel`, `infKoopmanKernel_eq_sum_principalMinor`:
  infinite-horizon discounted Koopman Gram matrix and kernel and convergence of the finite-horizon
  approximations as `T → ∞`.
* `Papers.arxiv_2006_03795.infKoopmanKernel_symm`, `infKoopmanKernel_self_nonneg`,
  `infKoopmanKernel_sq_le`, `choose_le_infKoopmanKernel_self`, `one_le_infKoopmanKernel_self`:
  symmetry, non-negativity, Cauchy–Schwarz inequality, and strict positivity lower bounds inherited
  in the infinite-horizon limit.
* `Papers.arxiv_2006_03795.koopmanKernel_one_zero_one`,
  `tendsto_koopmanKernel_one_zero_one_atTop`, `infKoopmanKernel_one_pos_one`: sharpness witness at
  `lambda = 0`, `K = 1` (`ρ(1) = 1`) showing divergence to `+∞` without strict discounting and
  exact geometric evaluation `d / (1 - exp (-lambda))` for `lambda > 0`.

## Source correspondence

* `root.tex`, Section IV.A (Eqs. (5)–(6), lines 245–266):
  - Spectral radius `ρ(K)` and Gelfand growth bound -> `matrixSpectralRadius`,
    `tendsto_frobeniusNorm_pow_one_div`, `eventually_frobeniusNorm_pow_le`,
    `exists_frobeniusNorm_pow_le`.
  - Exponential decay `‖e^{-λ t / 2} K^t‖_F → 0` for `λ > 2 log ρ(K)` ->
    `exists_discounted_pow_geom_bound`, `tendsto_discounted_pow_zero`.
  - Convergence of `k_K^{m, T, λ}` as `T → ∞` -> `infKoopmanGram`, `infKoopmanKernel`,
    `summable_koopmanGramTerm`, `tendsto_koopmanGram`, `tendsto_koopmanKernel`.
  - Necessity of `λ > 0` on the boundary `ρ(K) = 1` -> `koopmanKernel_one_zero_one`,
    `tendsto_koopmanKernel_one_zero_one_atTop`, `infKoopmanKernel_one_pos_one`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the Section IV.A undiscounted convergence boundary
(`ρ(K) < 1` vs. `ρ(K) ≤ 1`), the Gelfand geometric decay bound replacing `‖K^t‖_F < ρ(K)^t`, and
the nilpotent guard `ρ(K) = 0`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2006_03795

open scoped Matrix.Norms.Frobenius

/-! ### Spectral radius of real matrices -/

/-- The spectral radius of a `d × d` real matrix `K`, defined as the real value of the complex
spectral radius of its complexification `K.map (algebraMap ℝ ℂ)`. -/
noncomputable def matrixSpectralRadius {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (spectralRadius ℂ (K.map (algebraMap ℝ ℂ))).toReal

/-- Definitional equation for `matrixSpectralRadius`. -/
theorem matrixSpectralRadius_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    matrixSpectralRadius K = (spectralRadius ℂ (K.map (algebraMap ℝ ℂ))).toReal :=
  rfl

private lemma map_algebraMap_pow {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    (K.map (algebraMap ℝ ℂ)) ^ n = (K ^ n).map (algebraMap ℝ ℂ) := by
  induction n with
  | zero =>
    ext i j
    simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      RingHom.mapMatrix_apply]

/-- The real spectral radius `matrixSpectralRadius K` coincides with the Gelfand spectral radius
`gelfandRadius K` in the Frobenius norm. -/
theorem matrixSpectralRadius_eq_gelfandRadius {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    matrixSpectralRadius K = gelfandRadius K := by
  let Kℂ : Matrix (Fin d) (Fin d) ℂ := K.map (algebraMap ℝ ℂ)
  have hgelf : gelfandRadius Kℂ = gelfandRadius K := by
    refine gelfandRadius_eq_of_norm_pow_eq fun n ↦ ?_
    change ‖(K.map (algebraMap ℝ ℂ)) ^ n‖ = ‖K ^ n‖
    rw [map_algebraMap_pow]
    exact Matrix.frobenius_norm_map_eq (K ^ n) (algebraMap ℝ ℂ) fun x ↦ Complex.norm_real x
  rw [matrixSpectralRadius_def]
  change (spectralRadius ℂ Kℂ).toReal = gelfandRadius K
  rw [spectrum.spectralRadius_eq_gelfandRadius Kℂ, hgelf,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg K)]

/-- The spectral radius of any `d × d` real matrix is non-negative. -/
theorem matrixSpectralRadius_nonneg {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ matrixSpectralRadius K := by
  rw [matrixSpectralRadius_eq_gelfandRadius]
  exact gelfandRadius_nonneg K

/-- The spectral radius of the `d × d` zero matrix is `0`. -/
@[simp]
theorem matrixSpectralRadius_zero (d : ℕ) :
    matrixSpectralRadius (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  rw [matrixSpectralRadius_eq_gelfandRadius]
  exact gelfandRadius_zero

/-- The spectral radius of the `d × d` identity matrix is `1` whenever `1 ≤ d`. -/
@[simp]
theorem matrixSpectralRadius_one {d : ℕ} (hd : 1 ≤ d) :
    matrixSpectralRadius (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  rw [matrixSpectralRadius_eq_gelfandRadius]
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  have hnorm_pos : 0 < ‖I‖ := by
    have h00 : (0 : ℝ) < ‖I ⟨0, hd⟩ ⟨0, hd⟩‖ := by simp [I]
    exact h00.trans_le (Matrix.norm_apply_le_frobenius_norm I ⟨0, hd⟩ ⟨0, hd⟩)
  have hlim : Tendsto (fun k : ℕ+ ↦ ‖I ^ (k : ℕ)‖ ^ (k : ℝ)⁻¹) atTop (nhds 1) := by
    have hpow : (fun k : ℕ+ ↦ ‖I ^ (k : ℕ)‖ ^ (k : ℝ)⁻¹) =
        fun k : ℕ+ ↦ ‖I‖ ^ (k : ℝ)⁻¹ := by
      ext k
      simp [I]
    rw [hpow]
    exact ((Real.continuous_const_rpow hnorm_pos.ne').tendsto' 0 1 (Real.rpow_zero ‖I‖)).comp
      (tendsto_inv_atTop_nhds_zero_nat.comp tendsto_PNat_val_atTop_atTop)
  exact tendsto_nhds_unique (tendsto_gelfandRadius' I) hlim

/-- Scaling a real matrix `K` by `c : ℝ` scales its spectral radius by `|c|`. -/
theorem matrixSpectralRadius_smul {d : ℕ} (c : ℝ) (K : Matrix (Fin d) (Fin d) ℝ) :
    matrixSpectralRadius (c • K) = |c| * matrixSpectralRadius K := by
  rw [matrixSpectralRadius_eq_gelfandRadius, matrixSpectralRadius_eq_gelfandRadius,
    gelfandRadius_smul, Real.norm_eq_abs]

/-- The spectral radius of a real matrix is bounded above by its Frobenius norm. -/
theorem matrixSpectralRadius_le_frobeniusNorm {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    matrixSpectralRadius K ≤ ‖K‖ := by
  rw [matrixSpectralRadius_eq_gelfandRadius]
  exact gelfandRadius_le_norm K

/-- Transposing a real matrix preserves its spectral radius. -/
theorem matrixSpectralRadius_transpose {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    matrixSpectralRadius Kᵀ = matrixSpectralRadius K := by
  rw [matrixSpectralRadius_eq_gelfandRadius, matrixSpectralRadius_eq_gelfandRadius]
  refine gelfandRadius_eq_of_norm_pow_eq fun n ↦ ?_
  rw [← Matrix.transpose_pow, Matrix.frobenius_norm_transpose]

/-! ### Gelfand asymptotic growth bound and exponential decay of discounted powers -/

/-- **Gelfand's formula for real matrices in Frobenius norm:** `‖K ^ t‖ ^ (1 / t)` converges to
`matrixSpectralRadius K` as `t → ∞`. -/
theorem tendsto_frobeniusNorm_pow_one_div {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun t : ℕ ↦ ‖K ^ t‖ ^ (1 / (t : ℝ))) atTop (nhds (matrixSpectralRadius K)) := by
  let Kℂ : Matrix (Fin d) (Fin d) ℂ := K.map (algebraMap ℝ ℂ)
  have hspec : spectralRadius ℂ Kℂ ≠ ⊤ := by
    rw [spectrum.spectralRadius_eq_gelfandRadius Kℂ]
    exact ENNReal.ofReal_ne_top
  have htoReal := (ENNReal.tendsto_toReal hspec).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius Kℂ)
  refine htoReal.congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  have hnorm_eq : ‖Kℂ ^ t‖ = ‖K ^ t‖ := by
    change ‖(K.map (algebraMap ℝ ℂ)) ^ t‖ = ‖K ^ t‖
    rw [map_algebraMap_pow]
    exact Matrix.frobenius_norm_map_eq (K ^ t) (algebraMap ℝ ℂ) fun x ↦ Complex.norm_real x
  rw [hnorm_eq, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

/-- For any real matrix `K` and any `r > matrixSpectralRadius K`, eventually `‖K ^ t‖ ≤ r ^ t`
as `t → ∞`. -/
theorem eventually_frobeniusNorm_pow_le {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    {r : ℝ} (hr : matrixSpectralRadius K < r) :
    ∀ᶠ t : ℕ in atTop, ‖K ^ t‖ ≤ r ^ t := by
  have hr_pos : 0 < r := (matrixSpectralRadius_nonneg K).trans_lt hr
  filter_upwards [(tendsto_frobeniusNorm_pow_one_div K).eventually_lt_const hr,
    eventually_gt_atTop 0] with t ht ht0
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht0
  have hpow : (‖K ^ t‖ ^ (1 / (t : ℝ))) ^ (t : ℝ) ≤ r ^ (t : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) ht.le ht_pos.le
  rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel ht_pos.ne', Real.rpow_one,
    Real.rpow_natCast] at hpow
  exact hpow

/-- For any real matrix `K` and any `r > matrixSpectralRadius K`, there exists `C > 0` such that
`‖K ^ t‖ ≤ C * r ^ t` for all `t : ℕ`. -/
theorem exists_frobeniusNorm_pow_le {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    {r : ℝ} (hr : matrixSpectralRadius K < r) :
    ∃ C > 0, ∀ t : ℕ, ‖K ^ t‖ ≤ C * r ^ t := by
  have hr_pos : 0 < r := (matrixSpectralRadius_nonneg K).trans_lt hr
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_frobeniusNorm_pow_le K hr)
  let C : ℝ := 1 + ∑ t ∈ Finset.range N, ‖K ^ t‖ / r ^ t
  have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.range N, ‖K ^ t‖ / r ^ t :=
    Finset.sum_nonneg fun t _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le t)
  have h1leC : 1 ≤ C := by
    dsimp [C]
    linarith
  refine ⟨C, by linarith, fun t ↦ ?_⟩
  by_cases ht : N ≤ t
  · calc
      ‖K ^ t‖ ≤ 1 * r ^ t := by simpa using hN t ht
      _ ≤ C * r ^ t := mul_le_mul_of_nonneg_right h1leC (pow_nonneg hr_pos.le t)
  · push Not at ht
    have hterm : ‖K ^ t‖ / r ^ t ≤ ∑ s ∈ Finset.range N, ‖K ^ s‖ / r ^ s :=
      Finset.single_le_sum (fun s _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le s))
        (Finset.mem_range.mpr ht)
    have hleC : ‖K ^ t‖ / r ^ t ≤ C := by
      dsimp [C]
      linarith
    exact (div_le_iff₀ (pow_pos hr_pos t)).mp hleC

/-- Equivalence between `matrixSpectralRadius K < Real.exp (lambda / 2)` and the logarithmic
discounting threshold `matrixSpectralRadius K = 0 ∨ 2 * Real.log (matrixSpectralRadius K) < lambda`.
-/
theorem matrixSpectralRadius_lt_exp_half_iff {d : ℕ} (lambda : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) :
    matrixSpectralRadius K < Real.exp (lambda / 2) ↔
      matrixSpectralRadius K = 0 ∨ 2 * Real.log (matrixSpectralRadius K) < lambda := by
  constructor
  · intro hlt
    rcases eq_or_lt_of_le (matrixSpectralRadius_nonneg K) with h0 | hpos
    · exact Or.inl h0.symm
    · right
      have hlog : Real.log (matrixSpectralRadius K) < lambda / 2 :=
        (Real.log_lt_iff_lt_exp hpos).mpr hlt
      linarith
  · rintro (h0 | hlog)
    · rw [h0]
      exact Real.exp_pos _
    · rcases eq_or_lt_of_le (matrixSpectralRadius_nonneg K) with h0 | hpos
      · rw [← h0]
        exact Real.exp_pos _
      · exact (Real.log_lt_iff_lt_exp hpos).mp (by linarith)

/-- **Geometric decay bound for discounted matrix powers:** whenever
`lambda > 2 * Real.log (matrixSpectralRadius K)` (or `matrixSpectralRadius K = 0`, for any
`lambda : ℝ`), there exist `C > 0` and `0 ≤ q < 1` such that
`‖Real.exp (-lambda * t / 2) • K ^ t‖ ≤ C * q ^ t` for all `t : ℕ`. -/
theorem exists_discounted_pow_geom_bound {d : ℕ} {lambda : ℝ}
    {K : Matrix (Fin d) (Fin d) ℝ}
    (h : matrixSpectralRadius K = 0 ∨ 2 * Real.log (matrixSpectralRadius K) < lambda) :
    ∃ C > 0, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ t : ℕ, ‖Real.exp (-lambda * (t : ℝ) / 2) • (K ^ t)‖ ≤ C * q ^ t := by
  have hlt : matrixSpectralRadius K < Real.exp (lambda / 2) :=
    (matrixSpectralRadius_lt_exp_half_iff lambda K).mpr h
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlt
  have hr_pos : 0 < r := (matrixSpectralRadius_nonneg K).trans_lt hr_gt
  obtain ⟨C, hC_pos, hC⟩ := exists_frobeniusNorm_pow_le K hr_gt
  let q : ℝ := Real.exp (-lambda / 2) * r
  have hq_nonneg : 0 ≤ q := mul_nonneg (Real.exp_nonneg _) hr_pos.le
  have hq_lt_one : q < 1 := by
    calc
      q = Real.exp (-lambda / 2) * r := rfl
      _ < Real.exp (-lambda / 2) * Real.exp (lambda / 2) :=
        mul_lt_mul_of_pos_left hr_lt (Real.exp_pos _)
      _ = Real.exp (-lambda / 2 + lambda / 2) := (Real.exp_add _ _).symm
      _ = 1 := by simp [neg_div]
  refine ⟨C, hC_pos, q, hq_nonneg, hq_lt_one, fun t ↦ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hexp_pow : Real.exp (-lambda * (t : ℝ) / 2) = (Real.exp (-lambda / 2)) ^ t := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    Real.exp (-lambda * (t : ℝ) / 2) * ‖K ^ t‖
      ≤ Real.exp (-lambda * (t : ℝ) / 2) * (C * r ^ t) :=
        mul_le_mul_of_nonneg_left (hC t) (Real.exp_nonneg _)
    _ = C * ((Real.exp (-lambda / 2)) ^ t * r ^ t) := by
        rw [hexp_pow]
        ring
    _ = C * q ^ t := by
        rw [← mul_pow]

/-- **Convergence of Frobenius norms of discounted matrix powers to zero:** whenever
`lambda > 2 * Real.log (matrixSpectralRadius K)` (or `matrixSpectralRadius K = 0`, for any
`lambda : ℝ`), `‖Real.exp (-lambda * t / 2) • K ^ t‖ → 0` as `t → ∞`. -/
theorem tendsto_frobeniusNorm_discounted_pow_zero {d : ℕ} {lambda : ℝ}
    {K : Matrix (Fin d) (Fin d) ℝ}
    (h : matrixSpectralRadius K = 0 ∨ 2 * Real.log (matrixSpectralRadius K) < lambda) :
    Tendsto (fun t : ℕ ↦ ‖Real.exp (-lambda * (t : ℝ) / 2) • (K ^ t)‖) atTop (nhds 0) := by
  obtain ⟨C, _, q, hq_nonneg, hq_lt_one, hbound⟩ := exists_discounted_pow_geom_bound h
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).const_mul C

/-- **Exponential convergence of discounted matrix powers to zero:** whenever
`lambda > 2 * Real.log (matrixSpectralRadius K)` (or `matrixSpectralRadius K = 0`, for any
`lambda : ℝ`), `Real.exp (-lambda * t / 2) • K ^ t → 0` as `t → ∞`. -/
theorem tendsto_discounted_pow_zero {d : ℕ} {lambda : ℝ}
    {K : Matrix (Fin d) (Fin d) ℝ}
    (h : matrixSpectralRadius K = 0 ∨ 2 * Real.log (matrixSpectralRadius K) < lambda) :
    Tendsto (fun t : ℕ ↦ Real.exp (-lambda * (t : ℝ) / 2) • (K ^ t)) atTop (nhds 0) := by
  have hnorm := tendsto_frobeniusNorm_discounted_pow_zero h
  change Tendsto (fun (t : ℕ) (i j : Fin d) ↦ (Real.exp (-lambda * (t : ℝ) / 2) • (K ^ t)) i j)
    atTop (nhds 0)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  change Tendsto (fun t : ℕ ↦ (Real.exp (-lambda * (t : ℝ) / 2) • (K ^ t)) i j) atTop (nhds 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hnorm
  simpa using Matrix.norm_apply_le_frobenius_norm
    (Real.exp (-lambda * (t : ℝ) / 2) • (K ^ t)) i j

/-! ### Infinite-horizon discounted Koopman Gram matrix and kernel -/

/-- The infinite-horizon discounted Koopman Gram matrix of two `d × d` real Koopman operator
approximations `K₁` and `K₂` with discount rate `lambda`:
`∑' t : ℕ, Real.exp (-lambda * t) • ((K₁ ^ t)ᵀ * (K₂ ^ t))`. -/
noncomputable def infKoopmanGram {d : ℕ} (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑' t : ℕ, Real.exp (-lambda * (t : ℝ)) • ((K₁ ^ t)ᵀ * (K₂ ^ t))

/-- Definitional equation for `infKoopmanGram`. -/
theorem infKoopmanGram_def {d : ℕ} (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    infKoopmanGram lambda K₁ K₂ =
      ∑' t : ℕ, Real.exp (-lambda * (t : ℝ)) • ((K₁ ^ t)ᵀ * (K₂ ^ t)) :=
  rfl

/-- The order-`m` infinite-horizon discounted Koopman kernel of `K₁` and `K₂` with discount rate
`lambda`, defined as the trace of the order-`m` compound matrix of `infKoopmanGram lambda K₁ K₂`.
-/
noncomputable def infKoopmanKernel (m : ℕ) {d : ℕ} (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (Matrix.compound m (infKoopmanGram lambda K₁ K₂)).trace

/-- Definitional equation for `infKoopmanKernel`. -/
theorem infKoopmanKernel_def (m : ℕ) {d : ℕ} (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    infKoopmanKernel m lambda K₁ K₂ = (Matrix.compound m (infKoopmanGram lambda K₁ K₂)).trace :=
  rfl

/-- **Absolute summability of the discounted Koopman Gram series:** whenever
`lambda > 2 * Real.log (matrixSpectralRadius Kᵢ)` (or `matrixSpectralRadius Kᵢ = 0`) for both
`i = 1, 2`, the series `∑' t : ℕ, Real.exp (-lambda * t) • ((K₁ ^ t)ᵀ * (K₂ ^ t))` is summable in
the Frobenius Banach space `Matrix (Fin d) (Fin d) ℝ`. -/
theorem summable_koopmanGramTerm {d : ℕ} {lambda : ℝ}
    {K₁ K₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : matrixSpectralRadius K₁ = 0 ∨ 2 * Real.log (matrixSpectralRadius K₁) < lambda)
    (h₂ : matrixSpectralRadius K₂ = 0 ∨ 2 * Real.log (matrixSpectralRadius K₂) < lambda) :
    Summable (fun t : ℕ ↦ Real.exp (-lambda * (t : ℝ)) • ((K₁ ^ t)ᵀ * (K₂ ^ t))) := by
  obtain ⟨C₁, hC₁, q₁, hq₁_nonneg, hq₁_lt, hb₁⟩ := exists_discounted_pow_geom_bound h₁
  obtain ⟨C₂, hC₂, q₂, hq₂_nonneg, hq₂_lt, hb₂⟩ := exists_discounted_pow_geom_bound h₂
  have hq_nonneg : 0 ≤ q₁ * q₂ := mul_nonneg hq₁_nonneg hq₂_nonneg
  have hq_lt : q₁ * q₂ < 1 := by
    calc
      q₁ * q₂ ≤ 1 * q₂ := mul_le_mul_of_nonneg_right hq₁_lt.le hq₂_nonneg
      _ = q₂ := one_mul q₂
      _ < 1 := hq₂_lt
  have hgeom : Summable (fun t : ℕ ↦ (C₁ * C₂) * (q₁ * q₂) ^ t) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left (C₁ * C₂)
  refine Summable.of_norm_bounded hgeom fun t ↦ ?_
  have hsplit : Real.exp (-lambda * (t : ℝ)) • ((K₁ ^ t)ᵀ * (K₂ ^ t)) =
      (Real.exp (-lambda * (t : ℝ) / 2) • (K₁ ^ t))ᵀ *
        (Real.exp (-lambda * (t : ℝ) / 2) • (K₂ ^ t)) := by
    rw [Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [hsplit]
  calc
    ‖(Real.exp (-lambda * (t : ℝ) / 2) • (K₁ ^ t))ᵀ *
        (Real.exp (-lambda * (t : ℝ) / 2) • (K₂ ^ t))‖
      ≤ ‖(Real.exp (-lambda * (t : ℝ) / 2) • (K₁ ^ t))ᵀ‖ *
          ‖Real.exp (-lambda * (t : ℝ) / 2) • (K₂ ^ t)‖ := Matrix.frobenius_norm_mul _ _
    _ = ‖Real.exp (-lambda * (t : ℝ) / 2) • (K₁ ^ t)‖ *
          ‖Real.exp (-lambda * (t : ℝ) / 2) • (K₂ ^ t)‖ := by
        rw [Matrix.frobenius_norm_transpose]
    _ ≤ (C₁ * q₁ ^ t) * (C₂ * q₂ ^ t) :=
        mul_le_mul (hb₁ t) (hb₂ t) (norm_nonneg _) (mul_nonneg hC₁.le (pow_nonneg hq₁_nonneg t))
    _ = (C₁ * C₂) * (q₁ * q₂) ^ t := by
        rw [mul_pow]
        ring

/-- **Convergence of the discounted Koopman Gram matrix:** as the horizon `T → ∞`,
`koopmanGram T lambda K₁ K₂` converges to `infKoopmanGram lambda K₁ K₂` whenever `lambda` exceeds
`2 * Real.log (matrixSpectralRadius Kᵢ)` (or `matrixSpectralRadius Kᵢ = 0`) for `i = 1, 2`. -/
theorem tendsto_koopmanGram {d : ℕ} {lambda : ℝ}
    {K₁ K₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : matrixSpectralRadius K₁ = 0 ∨ 2 * Real.log (matrixSpectralRadius K₁) < lambda)
    (h₂ : matrixSpectralRadius K₂ = 0 ∨ 2 * Real.log (matrixSpectralRadius K₂) < lambda) :
    Tendsto (fun T : ℕ ↦ koopmanGram T lambda K₁ K₂) atTop
      (nhds (infKoopmanGram lambda K₁ K₂)) :=
  (summable_koopmanGramTerm h₁ h₂).hasSum.tendsto_sum_nat

private lemma continuous_sum {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod {α β : Type*} [TopologicalSpace α] {s : Finset β}
    {f : β → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_compound_trace (m d : ℕ) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Matrix.compound m A).trace) := by
  unfold Matrix.trace Matrix.diag
  refine continuous_sum fun r _ ↦ ?_
  simp_rw [Matrix.compound_apply, Matrix.det_apply, Matrix.submatrix_apply]
  refine continuous_sum fun σ _ ↦ Continuous.const_smul ?_ _
  refine continuous_prod fun k _ ↦ ?_
  exact (continuous_apply _).comp (continuous_apply _)

/-- **Infinite-horizon convergence of the discounted Koopman kernel (Eq. (6)):** for every
exterior degree `m`, dimension `d`, and operators `K₁, K₂ : Matrix (Fin d) (Fin d) ℝ`, whenever
`lambda > 2 * Real.log (matrixSpectralRadius Kᵢ)` (or `matrixSpectralRadius Kᵢ = 0`) for
`i = 1, 2`, `koopmanKernel m T lambda K₁ K₂` converges to `infKoopmanKernel m lambda K₁ K₂` as
`T → ∞`. -/
theorem tendsto_koopmanKernel (m : ℕ) {d : ℕ} {lambda : ℝ}
    {K₁ K₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : matrixSpectralRadius K₁ = 0 ∨ 2 * Real.log (matrixSpectralRadius K₁) < lambda)
    (h₂ : matrixSpectralRadius K₂ = 0 ∨ 2 * Real.log (matrixSpectralRadius K₂) < lambda) :
    Tendsto (fun T : ℕ ↦ koopmanKernel m T lambda K₁ K₂) atTop
      (nhds (infKoopmanKernel m lambda K₁ K₂)) :=
  ((continuous_compound_trace m d).tendsto (infKoopmanGram lambda K₁ K₂)).comp
    (tendsto_koopmanGram h₁ h₂)

/-- Principal-minor expansion of the infinite-horizon discounted Koopman kernel. -/
theorem infKoopmanKernel_eq_sum_principalMinor (m : ℕ) {d : ℕ} (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    infKoopmanKernel m lambda K₁ K₂ =
      ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard m,
        (infKoopmanGram lambda K₁ K₂).principalMinor I :=
  Matrix.trace_compound_eq_sum_principalMinor m (infKoopmanGram lambda K₁ K₂)

/-! ### Inherited kernel properties and sharpness at `lambda = 0`, `ρ(K) = 1` -/

/-- Symmetry of the infinite-horizon discounted Koopman kernel in its two operator arguments. -/
theorem infKoopmanKernel_symm (m : ℕ) {d : ℕ} {lambda : ℝ}
    {K₁ K₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : matrixSpectralRadius K₁ = 0 ∨ 2 * Real.log (matrixSpectralRadius K₁) < lambda)
    (h₂ : matrixSpectralRadius K₂ = 0 ∨ 2 * Real.log (matrixSpectralRadius K₂) < lambda) :
    infKoopmanKernel m lambda K₁ K₂ = infKoopmanKernel m lambda K₂ K₁ := by
  refine tendsto_nhds_unique (tendsto_koopmanKernel m h₁ h₂) ?_
  simpa only [koopmanKernel_symm m _ lambda K₁ K₂] using tendsto_koopmanKernel m h₂ h₁

/-- Non-negativity of the infinite-horizon self-kernel `infKoopmanKernel m lambda K K`. -/
theorem infKoopmanKernel_self_nonneg (m : ℕ) {d : ℕ} {lambda : ℝ}
    {K : Matrix (Fin d) (Fin d) ℝ}
    (h : matrixSpectralRadius K = 0 ∨ 2 * Real.log (matrixSpectralRadius K) < lambda) :
    0 ≤ infKoopmanKernel m lambda K K :=
  ge_of_tendsto' (tendsto_koopmanKernel m h h) fun T ↦ koopmanKernel_self_nonneg m T lambda K

/-- **Cauchy–Schwarz inequality for the infinite-horizon discounted Koopman kernel:**
`infKoopmanKernel m lambda K₁ K₂ ^ 2 ≤
infKoopmanKernel m lambda K₁ K₁ * infKoopmanKernel m lambda K₂ K₂`. -/
theorem infKoopmanKernel_sq_le (m : ℕ) {d : ℕ} {lambda : ℝ}
    {K₁ K₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : matrixSpectralRadius K₁ = 0 ∨ 2 * Real.log (matrixSpectralRadius K₁) < lambda)
    (h₂ : matrixSpectralRadius K₂ = 0 ∨ 2 * Real.log (matrixSpectralRadius K₂) < lambda) :
    infKoopmanKernel m lambda K₁ K₂ ^ 2 ≤
      infKoopmanKernel m lambda K₁ K₁ * infKoopmanKernel m lambda K₂ K₂ :=
  le_of_tendsto_of_tendsto' ((tendsto_koopmanKernel m h₁ h₂).pow 2)
    ((tendsto_koopmanKernel m h₁ h₁).mul (tendsto_koopmanKernel m h₂ h₂))
    fun T ↦ koopmanKernel_sq_le m T lambda K₁ K₂

/-- **Combinatorial lower bound on the infinite-horizon self-kernel:**
`(d.choose m : ℝ) ≤ infKoopmanKernel m lambda K K`. -/
theorem choose_le_infKoopmanKernel_self (m : ℕ) {d : ℕ} {lambda : ℝ}
    {K : Matrix (Fin d) (Fin d) ℝ}
    (h : matrixSpectralRadius K = 0 ∨ 2 * Real.log (matrixSpectralRadius K) < lambda) :
    (d.choose m : ℝ) ≤ infKoopmanKernel m lambda K K := by
  refine ge_of_tendsto (tendsto_koopmanKernel m h h) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact choose_le_koopmanKernel_self hT lambda K

/-- **Strict positivity lower bound on the infinite-horizon self-kernel:** whenever `m ≤ d` and
`lambda > 2 * Real.log (matrixSpectralRadius K)` (or `matrixSpectralRadius K = 0`),
`1 ≤ infKoopmanKernel m lambda K K`. -/
theorem one_le_infKoopmanKernel_self {m d : ℕ} (hmd : m ≤ d) {lambda : ℝ}
    {K : Matrix (Fin d) (Fin d) ℝ}
    (h : matrixSpectralRadius K = 0 ∨ 2 * Real.log (matrixSpectralRadius K) < lambda) :
    1 ≤ infKoopmanKernel m lambda K K := by
  have hpos : (1 : ℝ) ≤ (d.choose m : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hmd)
  exact hpos.trans (choose_le_infKoopmanKernel_self m h)

/-- Exact evaluation of the undiscounted (`lambda = 0`) finite-horizon Koopman Gram matrix at the
identity operator `K = 1`. -/
theorem koopmanGram_zero_one {d : ℕ} (T : ℕ) :
    koopmanGram T 0 (1 : Matrix (Fin d) (Fin d) ℝ) 1 =
      (T : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  simp [koopmanGram_def, Finset.sum_const, nsmul_eq_mul, Matrix.one_apply]

/-- **Exact sharpness witness at `lambda = 0`, `K = 1`:** in degree `m = 1`, the undiscounted
finite-horizon Koopman kernel at the identity operator evaluates to `(T : ℝ) * (d : ℝ)`. -/
theorem koopmanKernel_one_zero_one {d : ℕ} (T : ℕ) :
    koopmanKernel 1 T 0 (1 : Matrix (Fin d) (Fin d) ℝ) 1 = (T : ℝ) * (d : ℝ) := by
  rw [koopmanKernel_one, koopmanGram_zero_one, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]

/-- **Divergence without strict discounting on the boundary `ρ(K) = 1`:** for `1 ≤ d`, the
identity operator `K = 1` satisfies `matrixSpectralRadius (1 : Matrix (Fin d) (Fin d) ℝ) = 1`, yet
its undiscounted (`lambda = 0`) degree-`1` Koopman kernel diverges to `+∞` as `T → ∞`. -/
theorem tendsto_koopmanKernel_one_zero_one_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun T : ℕ ↦ koopmanKernel 1 T 0 (1 : Matrix (Fin d) (Fin d) ℝ) 1) atTop atTop := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have heq : (fun T : ℕ ↦ koopmanKernel 1 T 0 (1 : Matrix (Fin d) (Fin d) ℝ) 1) =
      fun T : ℕ ↦ (T : ℝ) * (d : ℝ) :=
    funext koopmanKernel_one_zero_one
  rw [heq]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const hd_pos

/-- Exact closed-form evaluation of the degree-`1` infinite-horizon Koopman kernel at `K = 1` for
any positive discount rate `lambda > 0`. -/
theorem infKoopmanKernel_one_pos_one {d : ℕ} {lambda : ℝ} (hlam : 0 < lambda) :
    infKoopmanKernel 1 lambda (1 : Matrix (Fin d) (Fin d) ℝ) 1 =
      (d : ℝ) / (1 - Real.exp (-lambda)) := by
  have hrad : matrixSpectralRadius (1 : Matrix (Fin d) (Fin d) ℝ) = 0 ∨
      2 * Real.log (matrixSpectralRadius (1 : Matrix (Fin d) (Fin d) ℝ)) < lambda := by
    rcases eq_or_ne d 0 with rfl | hd0
    · left
      have h10 : (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := Subsingleton.elim _ _
      rw [h10, matrixSpectralRadius_zero]
    · right
      rw [matrixSpectralRadius_one (Nat.one_le_iff_ne_zero.mpr hd0)]
      simpa using hlam
  have hlim := tendsto_koopmanKernel 1 hrad hrad
  have hq_nonneg : 0 ≤ Real.exp (-lambda) := Real.exp_nonneg _
  have hq_lt : Real.exp (-lambda) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Tendsto (fun T : ℕ ↦ koopmanKernel 1 T lambda (1 : Matrix (Fin d) (Fin d) ℝ) 1)
      atTop (nhds ((d : ℝ) / (1 - Real.exp (-lambda)))) := by
    have hformula (T : ℕ) :
        koopmanKernel 1 T lambda (1 : Matrix (Fin d) (Fin d) ℝ) 1 =
          (∑ t ∈ Finset.range T, (Real.exp (-lambda)) ^ t) * (d : ℝ) := by
      rw [koopmanKernel_one_eq_sum_trace, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Real.exp_nat_mul]
      simp [Matrix.trace_one, mul_comm]
    simp_rw [hformula]
    rw [div_eq_mul_inv]
    simpa [mul_comm] using ((hasSum_geometric_of_lt_one hq_nonneg hq_lt).tendsto_sum_nat).mul_const
      (d : ℝ)
  exact tendsto_nhds_unique hlim hgeom

end Papers.arxiv_2006_03795
