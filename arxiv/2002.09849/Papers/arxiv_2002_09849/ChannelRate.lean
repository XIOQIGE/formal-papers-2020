module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Zhang, Yong Zeng, Rui Zhang,
   "Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization",
   arXiv:2002.09849 (v1), https://arxiv.org/abs/2002.09849. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09849.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Multi-Antenna UAV Data Harvesting: ZF/MRC Beamforming and Ergodic Rate Bounds

Algebraic identities for zero-forcing (ZF) and maximal-ratio combining (MRC) receive beamforming,
second-moment analysis and normalization repair for Rician small-scale fading, Jensen's lower bound
for the ergodic achievable rate, and the exact Rayleigh inverse-Gram expectation in *Multi-Antenna
UAV Data Harvesting: Joint Trajectory and Communication Optimization* by Jingwei Zhang, Yong Zeng,
and Rui Zhang (`arXiv:2002.09849v1`, Section II-A, eqs. (4)–(15)).

All declarations live in `namespace Papers.arxiv_2002_09849` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **ZF and MRC beamforming (`Section II-A`, eqs. (6)–(10))**:
  - `zfRawMatrix_conjTranspose_mul`, `conjTranspose_mul_zfRawMatrix`: left and right pseudo-inverse
    identities `W̄^H H = I` and `H^H W̄ = I` when `H^H H` is invertible.
  - `vecInner_zfBeamVec_col_of_ne`, `vecInner_zfBeamVec_self`, `vecNorm2_zfBeamVec`: unit-norm
    normalization `‖w_k‖ = 1` and exact inter-user interference cancellation `w_k^H h_l = 0`
    (`l ≠ k`).
  - `sq_vecNorm2_zfRawVec`, `beamSNR_zfBeamVec`, `linearCombiner_zfBeamMatrix_rxSignal`:
    inverse-Gram squared norm `‖w̄_k‖^2 = [(H^H H)⁻¹]_{k,k}`, exact ZF SNR formula (eq. (10)), and
    interference-free linear combiner output (eq. (7)).
  - `beamSNR_mrcBeamVec`, `beamSNR_le_beamSNR_mrcBeamVec`: MRC receive SNR and Cauchy–Schwarz
    optimality for single-user reception (`K_n = 1`).
- **Rician fading second moment & normalization repair (`Section II-A`, eq. (4))**:
  - `integral_sq_vecNorm2_ricianSmallScale`, `ricianSmallScale_norm_sq_counterexample`: shows
    `𝔼[‖g_k‖^2] = M` (so `𝔼[‖g_k‖^2] = 2 ≠ 1` at `M = 2, G = 1`).
  - `normalizedRicianSmallScale`, `integral_sq_vecNorm2_normalizedRicianSmallScale`: `1 / √M`
    scaling restoring `𝔼[‖g_k‖^2] = 1`.
- **Jensen convexity & complex Gaussian inverse-chi-squared primitives (`Section II-A`, eq. (13))**:
  - `convexOn_logb_one_add_div`, `jensen_logb_one_add_div`: convexity of `x ↦ log_2(1 + c / x)` on
    `(0, ∞)` and Jensen's lower bound on any probability space.
  - `map_sq_vecNorm2_stdComplexGaussian`, `integral_inv_sq_vecNorm2_stdComplexGaussian`,
    `rayleigh_inv_gram_expectation_formula`: `Gamma(ν, 1)` squared-norm law and exact
    inverse-chi-squared expectation `𝔼[(‖z‖^2)⁻¹] = 1 / (ν - 1)` for `z ~ 𝒞𝒩(0, I_ν)` (`ν ≥ 2`).
    The end-to-end Wishart Schur-complement proof of eq. (13) and its distributional counterexamples
    live in `Papers.arxiv_2002_09849.ErgodicRate`.
-/

public section

namespace Papers.arxiv_2002_09849

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### 1. Zero-Forcing and MRC Receive Beamforming Identities (eqs. (6)–(10)) -/

/-- Normalized zero-forcing receive beamforming matrix `W = [w_1, ..., w_{K_n}]` whose `k`-th
column is `w_k = w̄_k / ‖w̄_k‖` (eqs. (7)–(9)). -/
noncomputable def zfBeamMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) : Matrix (Fin M) ι ℂ :=
  Matrix.of fun m k ↦ zfBeamVec H k m

theorem zfBeamMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) :
    zfBeamMatrix H = Matrix.of fun m k ↦ zfBeamVec H k m := by rfl

@[simp, grind =]
theorem zfBeamMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (H : Matrix (Fin M) ι ℂ) (m : Fin M) (k : ι) :
    zfBeamMatrix H m k = zfBeamVec H k m := by rfl

/-- Left pseudo-inverse identity `W̄^H H = I` for `W̄ = H (H^H H)⁻¹` when `H^H H` is invertible. -/
theorem zfRawMatrix_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) :
    (zfRawMatrix H)ᴴ * H = 1 := by
  have hdet : IsUnit (Hᴴ * H).det := (Matrix.isUnit_iff_isUnit_det _).mp hGram
  have hself : (Hᴴ * H)ᴴ = Hᴴ * H := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [zfRawMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hself,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Right pseudo-inverse identity `H^H W̄ = I` for `W̄ = H (H^H H)⁻¹` when `H^H H` is invertible. -/
theorem conjTranspose_mul_zfRawMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) :
    Hᴴ * zfRawMatrix H = 1 := by
  have hdet : IsUnit (Hᴴ * H).det := (Matrix.isUnit_iff_isUnit_det _).mp hGram
  rw [zfRawMatrix_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]

/-- Hermitian inner product `w̄_k^H h_l = δ_{k,l}` between unnormalized ZF column `w̄_k` and channel
column `h_l` when `H^H H` is invertible. -/
theorem vecInner_zfRawVec_col {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k l : ι) :
    vecInner (zfRawVec H k) (fun m ↦ H m l) = if k = l then 1 else 0 := by
  have hid := congrFun (congrFun (zfRawMatrix_conjTranspose_mul hGram) k) l
  simpa [vecInner_apply, zfRawVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply] using hid

/-- Desired-user inner product `w̄_k^H h_k = 1` for unnormalized ZF beamforming. -/
theorem vecInner_zfRawVec_self {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k : ι) :
    vecInner (zfRawVec H k) (fun m ↦ H m k) = 1 := by
  rw [vecInner_zfRawVec_col hGram]
  simp

/-- Inter-user orthogonality `w̄_k^H h_l = 0` for `l ≠ k` before normalization. -/
theorem vecInner_zfRawVec_col_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) {k l : ι} (hkl : l ≠ k) :
    vecInner (zfRawVec H k) (fun m ↦ H m l) = 0 := by
  rw [vecInner_zfRawVec_col hGram, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hkl)]

/-- Every column `w̄_k` of `W̄ = H (H^H H)⁻¹` is nonzero when `H^H H` is invertible. -/
theorem zfRawVec_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k : ι) :
    zfRawVec H k ≠ 0 := by
  intro h0
  have h1 := vecInner_zfRawVec_self hGram k
  simp [vecInner_apply, h0] at h1

/-- Strict positivity of `‖w̄_k‖` when `H^H H` is invertible. -/
theorem vecNorm2_zfRawVec_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k : ι) :
    0 < vecNorm2 (zfRawVec H k) := by
  by_contra hle
  push Not at hle
  have h0 : vecNorm2 (zfRawVec H k) = 0 := le_antisymm hle (vecNorm2_nonneg _)
  have hsq : ∑ m : Fin M, ‖zfRawVec H k m‖ ^ 2 = 0 := by
    rw [← sq_vecNorm2, h0]
    norm_num
  have hentry : ∀ m : Fin M, zfRawVec H k m = 0 := by
    intro m
    have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq m
      (Finset.mem_univ m)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
  exact zfRawVec_ne_zero hGram k (funext hentry)

/-- Each normalized ZF beamforming vector `w_k = w̄_k / ‖w̄_k‖` has unit Euclidean norm `‖w_k‖ = 1`
(eq. (9)). -/
theorem vecNorm2_zfBeamVec {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k : ι) :
    vecNorm2 (zfBeamVec H k) = 1 := by
  have hpos : 0 < vecNorm2 (zfRawVec H k) := vecNorm2_zfRawVec_pos hGram k
  have hne : vecNorm2 (zfRawVec H k) ≠ 0 := hpos.ne'
  have hsq : vecNorm2 (zfBeamVec H k) ^ 2 = 1 := by
    rw [sq_vecNorm2]
    calc
      ∑ m : Fin M, ‖zfBeamVec H k m‖ ^ 2
          = ∑ m : Fin M, ‖zfRawVec H k m‖ ^ 2 / vecNorm2 (zfRawVec H k) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [zfBeamVec_apply, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (vecNorm2_nonneg _), div_pow]
      _ = (∑ m : Fin M, ‖zfRawVec H k m‖ ^ 2) / vecNorm2 (zfRawVec H k) ^ 2 := by
        rw [← Finset.sum_div]
      _ = vecNorm2 (zfRawVec H k) ^ 2 / vecNorm2 (zfRawVec H k) ^ 2 := by
        rw [← sq_vecNorm2]
      _ = 1 := div_self (pow_ne_zero 2 hne)
  nlinarith [vecNorm2_nonneg (zfBeamVec H k)]

/-- Inner product `w_k^H h_l` of the normalized ZF beamformer `w_k` with channel column `h_l`. -/
theorem vecInner_zfBeamVec_col {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k l : ι) :
    vecInner (zfBeamVec H k) (fun m ↦ H m l) =
      if k = l then (1 : ℂ) / (vecNorm2 (zfRawVec H k) : ℂ) else 0 := by
  have hlin : vecInner (zfBeamVec H k) (fun m ↦ H m l) =
      vecInner (zfRawVec H k) (fun m ↦ H m l) / (vecNorm2 (zfRawVec H k) : ℂ) := by
    rw [vecInner_apply, vecInner_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [zfBeamVec_apply, star_div₀, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hlin, vecInner_zfRawVec_col hGram k l]
  split_ifs <;> simp

/-- Complete inter-user interference cancellation `w_k^H h_l = 0` for `l ≠ k` under ZF
beamforming. -/
theorem vecInner_zfBeamVec_col_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) {k l : ι} (hkl : l ≠ k) :
    vecInner (zfBeamVec H k) (fun m ↦ H m l) = 0 := by
  rw [vecInner_zfBeamVec_col hGram, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hkl)]

/-- Desired-signal projection `w_k^H h_k = 1 / ‖w̄_k‖` under normalized ZF beamforming. -/
theorem vecInner_zfBeamVec_self {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k : ι) :
    vecInner (zfBeamVec H k) (fun m ↦ H m k) = (1 : ℂ) / (vecNorm2 (zfRawVec H k) : ℂ) := by
  rw [vecInner_zfBeamVec_col hGram]
  simp

/-- Gram identity `W̄^H W̄ = (H^H H)⁻¹` for the unnormalized ZF beamforming matrix `W̄`. -/
theorem zfRawMatrix_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) :
    (zfRawMatrix H)ᴴ * zfRawMatrix H = (Hᴴ * H)⁻¹ := by
  calc
    (zfRawMatrix H)ᴴ * zfRawMatrix H
        = (zfRawMatrix H)ᴴ * (H * (Hᴴ * H)⁻¹) := by rw [zfRawMatrix_def]
    _ = ((zfRawMatrix H)ᴴ * H) * (Hᴴ * H)⁻¹ := by rw [Matrix.mul_assoc]
    _ = 1 * (Hᴴ * H)⁻¹ := by rw [zfRawMatrix_conjTranspose_mul hGram]
    _ = (Hᴴ * H)⁻¹ := Matrix.one_mul _

/-- Complex diagonal identity `((‖w̄_k‖^2 : ℝ) : ℂ) = [(H^H H)⁻¹]_{k,k}`. -/
theorem sq_vecNorm2_zfRawVec_eq_inv_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k : ι) :
    ((vecNorm2 (zfRawVec H k) ^ 2 : ℝ) : ℂ) = (Hᴴ * H)⁻¹ k k := by
  have hdiag := congrFun (congrFun (zfRawMatrix_conjTranspose_mul_self hGram) k) k
  have hsum : ((zfRawMatrix H)ᴴ * zfRawMatrix H) k k =
      ((vecNorm2 (zfRawVec H k) ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, sq_vecNorm2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.conjTranspose_apply, ← zfRawVec_apply, Complex.star_def,
      Complex.conj_mul', Complex.ofReal_pow]
  exact hsum.symm.trans hdiag

/-- Real-part inverse-Gram norm identity `‖w̄_k‖^2 = Re([(H^H H)⁻¹]_{k,k})`. -/
theorem sq_vecNorm2_zfRawVec {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k : ι) :
    vecNorm2 (zfRawVec H k) ^ 2 = ((Hᴴ * H)⁻¹ k k).re := by
  have h := congrArg Complex.re (sq_vecNorm2_zfRawVec_eq_inv_gram hGram k)
  rwa [Complex.ofReal_re] at h

/-- Vanishing imaginary part `Im([(H^H H)⁻¹]_{k,k}) = 0` of the Hermitian inverse-Gram diagonal. -/
theorem inv_gram_diag_im {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k : ι) :
    ((Hᴴ * H)⁻¹ k k).im = 0 := by
  have h := congrArg Complex.im (sq_vecNorm2_zfRawVec_eq_inv_gram hGram k)
  rw [Complex.ofReal_im] at h
  exact h.symm

/-- Strict positivity `0 < Re([(H^H H)⁻¹]_{k,k})` when `H^H H` is invertible. -/
theorem inv_gram_diag_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k : ι) :
    0 < ((Hᴴ * H)⁻¹ k k).re := by
  rw [← sq_vecNorm2_zfRawVec hGram k]
  exact sq_pos_of_pos (vecNorm2_zfRawVec_pos hGram k)

/-- Exact zero-forcing post-combining SNR identity
`p_k |w_k^H h_k|^2 / σ^2 = p_k / ([(H^H H)⁻¹]_{k,k} σ^2)` (eq. (10)). -/
theorem beamSNR_zfBeamVec {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (p σSq : ℝ) {H : Matrix (Fin M) ι ℂ} (hGram : IsUnit (Hᴴ * H)) (k : ι) :
    beamSNR p σSq (zfBeamVec H k) (fun m ↦ H m k) = zfSNRFormula p σSq H k := by
  rw [beamSNR_apply, zfSNRFormula_apply, vecInner_zfBeamVec_self hGram k,
    ← sq_vecNorm2_zfRawVec hGram k]
  have hnorm : ‖(1 : ℂ) / (vecNorm2 (zfRawVec H k) : ℂ)‖ ^ 2 = 1 / vecNorm2 (zfRawVec H k) ^ 2 := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (vecNorm2_nonneg _), div_pow,
      one_pow]
  rw [hnorm]
  ring

/-- Linear receive combiner output `s̃_k = w_k^H y` under ZF beamforming (eq. (7)): all inter-user
interference `l ≠ k` vanishes identically, leaving only `(√p_k / ‖w̄_k‖) s_k + w_k^H z`. -/
theorem linearCombiner_zfBeamMatrix_rxSignal {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    {h : ι → Fin M → ℂ} (hGram : IsUnit ((activeChannelMatrix h)ᴴ * activeChannelMatrix h))
    (p : ι → ℝ) (s : ι → ℂ) (z : Fin M → ℂ) (k : ι) :
    linearCombiner (zfBeamMatrix (activeChannelMatrix h)) (rxSignal h p s z) k =
      ((Real.sqrt (p k) : ℂ) / (vecNorm2 (zfRawVec (activeChannelMatrix h) k) : ℂ)) * s k +
        vecInner (zfBeamVec (activeChannelMatrix h) k) z := by
  rw [linearCombiner_apply]
  have hsplit : (∑ m : Fin M, star (zfBeamMatrix (activeChannelMatrix h) m k) *
      rxSignal h p s z m) =
      (∑ l : ι, (Real.sqrt (p l) : ℂ) * s l *
        vecInner (zfBeamVec (activeChannelMatrix h) k)
          (fun m ↦ activeChannelMatrix h m l)) +
      vecInner (zfBeamVec (activeChannelMatrix h) k) z := by
    simp only [zfBeamMatrix_apply, rxSignal_apply, vecInner_apply, activeChannelMatrix_apply,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hsplit]
  congr 1
  rw [Finset.sum_eq_single k]
  · rw [vecInner_zfBeamVec_self hGram k]
    ring
  · intro l _ hlk
    rw [vecInner_zfBeamVec_col_of_ne hGram hlk, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Strict positivity of `vecNorm2 h` for any nonzero channel vector `h`. -/
theorem vecNorm2_pos_of_ne_zero {M : ℕ} {h : Fin M → ℂ} (hh : h ≠ 0) :
    0 < vecNorm2 h := by
  by_contra hle
  push Not at hle
  have h0 : vecNorm2 h = 0 := le_antisymm hle (vecNorm2_nonneg _)
  have hsq : ∑ m : Fin M, ‖h m‖ ^ 2 = 0 := by
    rw [← sq_vecNorm2, h0]
    norm_num
  have hentry : ∀ m : Fin M, h m = 0 := by
    intro m
    have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq m
      (Finset.mem_univ m)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hm)
  exact hh (funext hentry)

/-- Unit Euclidean norm `‖w_k‖ = 1` of the MRC beamformer `w_k = h_k / ‖h_k‖` for `h_k ≠ 0`
(`K_n = 1`). -/
theorem vecNorm2_mrcBeamVec {M : ℕ} {h : Fin M → ℂ} (hh : h ≠ 0) :
    vecNorm2 (mrcBeamVec h) = 1 := by
  have hpos : 0 < vecNorm2 h := vecNorm2_pos_of_ne_zero hh
  have hsq : vecNorm2 (mrcBeamVec h) ^ 2 = 1 := by
    rw [sq_vecNorm2]
    calc
      ∑ m : Fin M, ‖mrcBeamVec h m‖ ^ 2
          = ∑ m : Fin M, ‖h m‖ ^ 2 / vecNorm2 h ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mrcBeamVec_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (vecNorm2_nonneg _),
          div_pow]
      _ = (∑ m : Fin M, ‖h m‖ ^ 2) / vecNorm2 h ^ 2 := by rw [← Finset.sum_div]
      _ = vecNorm2 h ^ 2 / vecNorm2 h ^ 2 := by rw [← sq_vecNorm2]
      _ = 1 := div_self (pow_ne_zero 2 hpos.ne')
  nlinarith [vecNorm2_nonneg (mrcBeamVec h)]

/-- Inner product `(h / ‖h‖)^H h = ‖h‖` for MRC beamforming. -/
theorem vecInner_mrcBeamVec_self {M : ℕ} {h : Fin M → ℂ} (hh : h ≠ 0) :
    vecInner (mrcBeamVec h) h = (vecNorm2 h : ℂ) := by
  have hpos : 0 < vecNorm2 h := vecNorm2_pos_of_ne_zero hh
  have hne : (vecNorm2 h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [vecInner_apply]
  calc
    ∑ m : Fin M, star (mrcBeamVec h m) * h m
        = (∑ m : Fin M, star (h m) * h m) / (vecNorm2 h : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mrcBeamVec_apply, star_div₀, Complex.star_def, Complex.conj_ofReal]
      ring
    _ = ((vecNorm2 h ^ 2 : ℝ) : ℂ) / (vecNorm2 h : ℂ) := by
      congr 1
      rw [sq_vecNorm2, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    _ = (vecNorm2 h : ℂ) := by
      rw [Complex.ofReal_pow]
      field_simp [hne]

/-- Post-combining receive SNR `p ‖h‖^2 / σ^2` under MRC beamforming for `K_n = 1`. -/
theorem beamSNR_mrcBeamVec {M : ℕ} (p σSq : ℝ) {h : Fin M → ℂ} (hh : h ≠ 0) :
    beamSNR p σSq (mrcBeamVec h) h = p * vecNorm2 h ^ 2 / σSq := by
  rw [beamSNR_apply, vecInner_mrcBeamVec_self hh, Complex.norm_real,
    Real.norm_of_nonneg (vecNorm2_nonneg _)]

/-- Cauchy–Schwarz inequality `|w^H h| ≤ ‖w‖ ‖h‖` on `Fin M → ℂ`. -/
theorem norm_vecInner_le {M : ℕ} (w h : Fin M → ℂ) :
    ‖vecInner w h‖ ≤ vecNorm2 w * vecNorm2 h := by
  let uw : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 w
  let uh : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 h
  have hinner : inner ℂ uw uh = vecInner w h := by
    simp only [uw, uh, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, vecInner_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [mul_comm]
  have hnorm_w : ‖uw‖ = vecNorm2 w := by
    rw [EuclideanSpace.norm_eq, vecNorm2_apply]
  have hnorm_h : ‖uh‖ = vecNorm2 h := by
    rw [EuclideanSpace.norm_eq, vecNorm2_apply]
  rw [← hinner, ← hnorm_w, ← hnorm_h]
  exact norm_inner_le_norm uw uh

/-- Cauchy–Schwarz optimality of MRC beamforming: among all unit-norm receive beamformers
`‖w‖ = 1`, `w = h / ‖h‖` maximizes the post-combining SNR `p |w^H h|^2 / σ^2`. -/
theorem beamSNR_le_beamSNR_mrcBeamVec {M : ℕ} {p σSq : ℝ} (hp : 0 ≤ p) (hσ : 0 < σSq)
    {w h : Fin M → ℂ} (hw : vecNorm2 w = 1) (hh : h ≠ 0) :
    beamSNR p σSq w h ≤ beamSNR p σSq (mrcBeamVec h) h := by
  rw [beamSNR_apply, beamSNR_mrcBeamVec p σSq hh]
  have hcs : ‖vecInner w h‖ ≤ vecNorm2 h := by
    have h1 := norm_vecInner_le w h
    rw [hw, one_mul] at h1
    exact h1
  have hcs2 : ‖vecInner w h‖ ^ 2 ≤ vecNorm2 h ^ 2 := by
    nlinarith [norm_nonneg (vecInner w h), vecNorm2_nonneg h]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcs2 hp) hσ.le

/-! ### 2. Rician Fading Second Moment and Normalization Discrepancy (eq. (4)) -/

/-- Each coordinate of `g̃ ~ 𝒞𝒩(0, I_M)` has zero expectation. -/
theorem integral_stdComplexGaussian_apply (M : ℕ) (m : Fin M) :
    ∫ gTilde : Fin M → ℂ, gTilde m ∂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)) = 0 := by
  let μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)
  have hint : Integrable (fun gTilde : Fin M → ℂ ↦ gTilde) μ :=
    IsGaussian.integrable_id (μ := μ)
  have hid := congrFun (integral_id_properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)) m
  have hproj : ∫ gTilde : Fin M → ℂ, gTilde m ∂μ = (∫ gTilde : Fin M → ℂ, gTilde ∂μ) m := by
    simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ ℂ) m).integral_comp_comm
      hint
  simpa [μ] using hproj.trans hid

/-- Expected squared norm `𝔼[‖g̃‖^2] = M` for standard proper complex Gaussian `g̃ ~ 𝒞𝒩(0, I_M)`. -/
theorem integral_sq_vecNorm2_stdComplexGaussian (M : ℕ) :
    ∫ gTilde : Fin M → ℂ, vecNorm2 gTilde ^ 2 ∂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)) = (M : ℝ) := by
  let μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)
  have hint : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun gTilde : Fin M → ℂ ↦ ‖gTilde m‖ ^ 2) μ := by
    intro m _
    simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      0 (1 : Matrix (Fin M) (Fin M) ℂ) m
  have hfn : (fun gTilde : Fin M → ℂ ↦ vecNorm2 gTilde ^ 2) =
      fun gTilde ↦ ∑ m : Fin M, ‖gTilde m‖ ^ 2 := by
    funext gTilde
    exact sq_vecNorm2 gTilde
  calc
    ∫ gTilde : Fin M → ℂ, vecNorm2 gTilde ^ 2 ∂μ
        = ∫ gTilde : Fin M → ℂ, ∑ m : Fin M, ‖gTilde m‖ ^ 2 ∂μ := by rw [hfn]
    _ = ∑ m : Fin M, ∫ gTilde : Fin M → ℂ, ‖gTilde m‖ ^ 2 ∂μ :=
      integral_finsetSum Finset.univ hint
    _ = ∑ m : Fin M, (((1 : Matrix (Fin M) (Fin M) ℂ) m m).re) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simpa using integral_norm_sq_sub_eval_properComplexGaussianMeasure
        0 (Matrix.PosSemidef.one (n := Fin M) (R := ℂ)) m
    _ = (M : ℝ) := by
      simp

private lemma norm_sq_rician_coord {G : ℝ} (hG : 0 ≤ G) (u v : ℂ) :
    ‖(Real.sqrt (G / (G + 1)) : ℂ) * u + (Real.sqrt (1 / (G + 1)) : ℂ) * v‖ ^ 2 =
      (G / (G + 1)) * ‖u‖ ^ 2 + (1 / (G + 1)) * ‖v‖ ^ 2 +
        2 * Real.sqrt (G / (G + 1)) * Real.sqrt (1 / (G + 1)) * (u * star v).re := by
  have hG1 : 0 < G + 1 := by linarith
  have ha : Real.sqrt (G / (G + 1)) ^ 2 = G / (G + 1) := Real.sq_sqrt (div_nonneg hG hG1.le)
  have hb : Real.sqrt (1 / (G + 1)) ^ 2 = 1 / (G + 1) :=
    Real.sq_sqrt (div_nonneg zero_le_one hG1.le)
  set a : ℝ := Real.sqrt (G / (G + 1))
  set b : ℝ := Real.sqrt (1 / (G + 1))
  calc
    ‖(a : ℂ) * u + (b : ℂ) * v‖ ^ 2
        = ((a : ℂ) * u + (b : ℂ) * v).re ^ 2 + ((a : ℂ) * u + (b : ℂ) * v).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    _ = a ^ 2 * (u.re ^ 2 + u.im ^ 2) + b ^ 2 * (v.re ^ 2 + v.im ^ 2) +
          2 * a * b * (u.re * v.re + u.im * v.im) := by
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    _ = (G / (G + 1)) * ‖u‖ ^ 2 + (1 / (G + 1)) * ‖v‖ ^ 2 +
          2 * a * b * (u * star v).re := by
      rw [ha, hb]
      have hu : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have huv : (u * star v).re = u.re * v.re + u.im * v.im := by
        simp [Complex.mul_re]
      rw [hu, hv, huv]

/-- Under eq. (4) (`g_k = √(G/(G+1)) ḡ_k + √(1/(G+1)) g̃_k` with `|ḡ_{k,m}| = 1` and
`g̃_k ~ 𝒞𝒩(0, I_M)`), the expected squared norm equals `M` rather than `1`. -/
theorem integral_sq_vecNorm2_ricianSmallScale {M : ℕ} {G : ℝ} (hG : 0 ≤ G)
    {gBar : Fin M → ℂ} (hgBar : ∀ m, ‖gBar m‖ = 1) :
    ∫ gTilde : Fin M → ℂ, vecNorm2 (ricianSmallScale G gBar gTilde) ^ 2 ∂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)) = (M : ℝ) := by
  let μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)
  have hG1 : (G + 1) ≠ 0 := by linarith
  have hint_coord : ∀ m : Fin M, Integrable (fun gTilde : Fin M → ℂ ↦ gTilde m) μ := fun m ↦
    (memLp_apply_properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ) m 1
      ENNReal.one_ne_top).integrable le_rfl
  have hint_re : ∀ m : Fin M,
      Integrable (fun gTilde : Fin M → ℂ ↦ (gBar m * star (gTilde m)).re) μ := by
    intro m
    have hre : (fun gTilde : Fin M → ℂ ↦ (gBar m * star (gTilde m)).re) =
        fun gTilde ↦ (gBar m).re * (gTilde m).re + (gBar m).im * (gTilde m).im := by
      funext gTilde
      simp [Complex.mul_re]
    rw [hre]
    exact ((Complex.reCLM.integrable_comp (hint_coord m)).const_mul _).add
      ((Complex.imCLM.integrable_comp (hint_coord m)).const_mul _)
  have hint_norm : ∀ m : Fin M, Integrable (fun gTilde : Fin M → ℂ ↦ ‖gTilde m‖ ^ 2) μ := fun m ↦ by
    simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      0 (1 : Matrix (Fin M) (Fin M) ℂ) m
  have hint_term : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun gTilde : Fin M → ℂ ↦ ‖ricianSmallScale G gBar gTilde m‖ ^ 2) μ := by
    intro m _
    have heq : (fun gTilde : Fin M → ℂ ↦ ‖ricianSmallScale G gBar gTilde m‖ ^ 2) =
        fun gTilde ↦ (G / (G + 1)) * ‖gBar m‖ ^ 2 + (1 / (G + 1)) * ‖gTilde m‖ ^ 2 +
          2 * Real.sqrt (G / (G + 1)) * Real.sqrt (1 / (G + 1)) *
            (gBar m * star (gTilde m)).re := by
      funext gTilde
      rw [ricianSmallScale_apply]
      exact norm_sq_rician_coord hG (gBar m) (gTilde m)
    rw [heq]
    exact ((integrable_const _).add ((hint_norm m).const_mul _)).add
      ((hint_re m).const_mul _)
  have hfn : (fun gTilde : Fin M → ℂ ↦ vecNorm2 (ricianSmallScale G gBar gTilde) ^ 2) =
      fun gTilde ↦ ∑ m : Fin M, ‖ricianSmallScale G gBar gTilde m‖ ^ 2 := by
    funext gTilde
    exact sq_vecNorm2 _
  calc
    ∫ gTilde : Fin M → ℂ, vecNorm2 (ricianSmallScale G gBar gTilde) ^ 2 ∂μ
        = ∫ gTilde : Fin M → ℂ, ∑ m : Fin M, ‖ricianSmallScale G gBar gTilde m‖ ^ 2 ∂μ := by
      rw [hfn]
    _ = ∑ m : Fin M, ∫ gTilde : Fin M → ℂ, ‖ricianSmallScale G gBar gTilde m‖ ^ 2 ∂μ :=
      integral_finsetSum Finset.univ hint_term
    _ = ∑ m : Fin M, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have heq : (fun gTilde : Fin M → ℂ ↦ ‖ricianSmallScale G gBar gTilde m‖ ^ 2) =
          fun gTilde ↦ ((G / (G + 1)) * ‖gBar m‖ ^ 2 + (1 / (G + 1)) * ‖gTilde m‖ ^ 2) +
            2 * Real.sqrt (G / (G + 1)) * Real.sqrt (1 / (G + 1)) *
              (gBar m * star (gTilde m)).re := by
        funext gTilde
        rw [ricianSmallScale_apply]
        exact norm_sq_rician_coord hG (gBar m) (gTilde m)
      have hi1 : Integrable (fun gTilde : Fin M → ℂ ↦
          (G / (G + 1)) * ‖gBar m‖ ^ 2 + (1 / (G + 1)) * ‖gTilde m‖ ^ 2) μ :=
        (integrable_const _).add ((hint_norm m).const_mul _)
      have hi2 : Integrable (fun gTilde : Fin M → ℂ ↦
          2 * Real.sqrt (G / (G + 1)) * Real.sqrt (1 / (G + 1)) *
            (gBar m * star (gTilde m)).re) μ :=
        (hint_re m).const_mul _
      rw [heq, integral_add hi1 hi2,
        integral_add (integrable_const _) ((hint_norm m).const_mul _),
        integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
        integral_const_mul, integral_const_mul]
      have hnorm1 : ∫ gTilde : Fin M → ℂ, ‖gTilde m‖ ^ 2 ∂μ = 1 := by
        simpa [μ] using integral_norm_sq_sub_eval_properComplexGaussianMeasure
          0 (Matrix.PosSemidef.one (n := Fin M) (R := ℂ)) m
      have hre0 : ∫ gTilde : Fin M → ℂ, (gBar m * star (gTilde m)).re ∂μ = 0 := by
        have hre_int : Integrable (fun gTilde : Fin M → ℂ ↦ (gTilde m).re) μ :=
          Complex.reCLM.integrable_comp (hint_coord m)
        have him_int : Integrable (fun gTilde : Fin M → ℂ ↦ (gTilde m).im) μ :=
          Complex.imCLM.integrable_comp (hint_coord m)
        have hre_val : ∫ gTilde : Fin M → ℂ, (gTilde m).re ∂μ = 0 := by
          have hc := Complex.reCLM.integral_comp_comm (hint_coord m)
          simpa [μ, integral_stdComplexGaussian_apply M m] using hc
        have him_val : ∫ gTilde : Fin M → ℂ, (gTilde m).im ∂μ = 0 := by
          have hc := Complex.imCLM.integral_comp_comm (hint_coord m)
          simpa [μ, integral_stdComplexGaussian_apply M m] using hc
        have hre_fn : (fun gTilde : Fin M → ℂ ↦ (gBar m * star (gTilde m)).re) =
            fun gTilde ↦ (gBar m).re * (gTilde m).re + (gBar m).im * (gTilde m).im := by
          funext gTilde
          simp [Complex.mul_re]
        calc
          ∫ gTilde : Fin M → ℂ, (gBar m * star (gTilde m)).re ∂μ
              = ∫ gTilde : Fin M → ℂ,
                  ((gBar m).re * (gTilde m).re + (gBar m).im * (gTilde m).im) ∂μ := by
            rw [hre_fn]
          _ = (∫ gTilde : Fin M → ℂ, (gBar m).re * (gTilde m).re ∂μ) +
                ∫ gTilde : Fin M → ℂ, (gBar m).im * (gTilde m).im ∂μ :=
            integral_add (hre_int.const_mul _) (him_int.const_mul _)
          _ = (gBar m).re * (∫ gTilde : Fin M → ℂ, (gTilde m).re ∂μ) +
                (gBar m).im * (∫ gTilde : Fin M → ℂ, (gTilde m).im ∂μ) := by
            rw [integral_const_mul, integral_const_mul]
          _ = 0 := by simp [hre_val, him_val]
      rw [hnorm1, hre0, hgBar m]
      field_simp [hG1]
      ring
    _ = (M : ℝ) := by simp

/-- Counterexample (`M = 2, G = 1`, `θ_m = 0`) to eq. (4)'s claim `𝔼[‖g_k‖^2] = 1`:
without the `1 / √M` factor, `𝔼[‖g_k‖^2] = 2 ≠ 1`. -/
theorem ricianSmallScale_norm_sq_counterexample :
    ∫ gTilde : Fin 2 → ℂ,
        vecNorm2 (ricianSmallScale 1 (losVec fun _ : Fin 2 ↦ (0 : ℝ)) gTilde) ^ 2 ∂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 2 ∧
    ∫ gTilde : Fin 2 → ℂ,
        vecNorm2 (ricianSmallScale 1 (losVec fun _ : Fin 2 ↦ (0 : ℝ)) gTilde) ^ 2 ∂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 1 := by
  rw [integral_sq_vecNorm2_ricianSmallScale (by norm_num) (norm_losVec_apply _)]
  norm_num

/-- Repaired Rician small-scale fading vector `(1 / √M) g_k` normalized to unit average channel
power `𝔼[‖g_k‖^2] = 1` for `M ≥ 1`. -/
noncomputable def normalizedRicianSmallScale {M : ℕ} (G : ℝ) (gBar gTilde : Fin M → ℂ) :
    Fin M → ℂ :=
  fun m ↦ ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ricianSmallScale G gBar gTilde m

theorem normalizedRicianSmallScale_def {M : ℕ} (G : ℝ) (gBar gTilde : Fin M → ℂ) :
    normalizedRicianSmallScale G gBar gTilde =
      fun m ↦ ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ricianSmallScale G gBar gTilde m := by rfl

@[simp, grind =]
theorem normalizedRicianSmallScale_apply {M : ℕ} (G : ℝ) (gBar gTilde : Fin M → ℂ) (m : Fin M) :
    normalizedRicianSmallScale G gBar gTilde m =
      ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ricianSmallScale G gBar gTilde m := by rfl

/-- Repaired unit-power property `𝔼[‖(1 / √M) g_k‖^2] = 1` for `M ≥ 1` and `0 ≤ G`. -/
theorem integral_sq_vecNorm2_normalizedRicianSmallScale {M : ℕ} (hM : 1 ≤ M) {G : ℝ} (hG : 0 ≤ G)
    {gBar : Fin M → ℂ} (hgBar : ∀ m, ‖gBar m‖ = 1) :
    ∫ gTilde : Fin M → ℂ, vecNorm2 (normalizedRicianSmallScale G gBar gTilde) ^ 2 ∂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)) = 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_scale : (1 / Real.sqrt (M : ℝ)) ^ 2 = 1 / (M : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hMpos.le]
  have hvec : ∀ gTilde : Fin M → ℂ,
      vecNorm2 (normalizedRicianSmallScale G gBar gTilde) ^ 2 =
        (1 / (M : ℝ)) * vecNorm2 (ricianSmallScale G gBar gTilde) ^ 2 := by
    intro gTilde
    rw [sq_vecNorm2, sq_vecNorm2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [normalizedRicianSmallScale_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, hsq_scale]
  simp_rw [hvec]
  rw [integral_const_mul, integral_sq_vecNorm2_ricianSmallScale hG hgBar]
  field_simp [hMpos.ne']

/-! ### 3. Jensen Lower Bound and Rayleigh Inverse-Gram Expectation (eq. (13)) -/

private lemma hasDerivAt_logb_one_add_div {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.logb 2 (1 + c / t))
      ((-c / (x * (x + c))) / Real.log 2) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hxc : 0 < x + c := by linarith
  have harg : 0 < 1 + c / x := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + c / t) (-c / x ^ 2) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv hx0).const_mul c).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + c / t))
      ((1 + c / x)⁻¹ * (-c / x ^ 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log harg.ne').comp x h1
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + c / t) / Real.log 2)
      (((1 + c / x)⁻¹ * (-c / x ^ 2)) / Real.log 2) x :=
    h2.div_const (Real.log 2)
  have hfn : (fun t : ℝ ↦ Real.logb 2 (1 + c / t)) =
      fun t ↦ Real.log (1 + c / t) / Real.log 2 := by
    funext t
    rw [Real.logb]
  have hval : ((1 + c / x)⁻¹ * (-c / x ^ 2)) / Real.log 2 =
      (-c / (x * (x + c))) / Real.log 2 := by
    have h1xc : 1 + c / x = (x + c) / x := by
      field_simp [hx0]
    rw [h1xc]
    field_simp [hx0, hxc.ne']
  rw [hfn, ← hval]
  exact h3

private lemma hasDerivAt_deriv_logb_one_add_div {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    HasDerivAt (fun t ↦ (-c / (t * (t + c))) / Real.log 2)
      ((c * (2 * x + c) / (x * (x + c)) ^ 2) / Real.log 2) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hxc : 0 < x + c := by linarith
  have hden : x * (x + c) ≠ 0 := mul_ne_zero hx0 hxc.ne'
  have hp : HasDerivAt (fun t : ℝ ↦ t * (t + c)) (1 * (x + c) + x * 1) x :=
    (hasDerivAt_id' x).mul ((hasDerivAt_id' x).add_const c)
  have hinv := ((hp.inv hden).const_mul (-c)).div_const (Real.log 2)
  have hfn : (fun y : ℝ ↦ (-c * (y * (y + c))⁻¹) / Real.log 2) =
      fun t : ℝ ↦ (-c / (t * (t + c))) / Real.log 2 := by
    funext y
    ring
  have hval : (-c * (-(1 * (x + c) + x * 1) / (x * (x + c)) ^ 2)) / Real.log 2 =
      (c * (2 * x + c) / (x * (x + c)) ^ 2) / Real.log 2 := by
    ring
  rw [← hfn, ← hval]
  exact hinv

/-- Convexity of `x ↦ log_2(1 + c / x)` on `(0, ∞)` for `c ≥ 0` (eq. (13)). -/
theorem convexOn_logb_one_add_div {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ Real.logb 2 (1 + c / x)) := by
  let f : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + c / x)
  let f' : ℝ → ℝ := fun x ↦ (-c / (x * (x + c))) / Real.log 2
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x :=
    fun x hx ↦ hasDerivAt_logb_one_add_div hc hx
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)) :=
    fun x hx ↦ (hf_deriv x hx).differentiableAt.differentiableWithinAt
  have hderiv_eq : Set.EqOn (deriv f) f' (Set.Ioi (0 : ℝ)) := by
    intro x hx
    exact (hf_deriv x hx).deriv
  have hf'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f' ((c * (2 * x + c) / (x * (x + c)) ^ 2) / Real.log 2) x :=
    fun x hx ↦ hasDerivAt_deriv_logb_one_add_div hc hx
  have hf''_diff : DifferentiableOn ℝ (deriv f) (Set.Ioi (0 : ℝ)) := by
    refine DifferentiableOn.congr ?_ hderiv_eq
    exact fun x hx ↦ (hf'_deriv x hx).differentiableAt.differentiableWithinAt
  refine convexOn_of_deriv2_nonneg' (convex_Ioi (0 : ℝ)) hf_diff hf''_diff ?_
  intro x hx
  have hxpos : 0 < x := hx
  have hxc : 0 < x + c := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd2 : deriv (deriv f) x = (c * (2 * x + c) / (x * (x + c)) ^ 2) / Real.log 2 := by
    have hcongr : deriv (deriv f) x = deriv f' x :=
      Filter.EventuallyEq.deriv_eq (hderiv_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx))
    rw [hcongr, (hf'_deriv x hx).deriv]
  change 0 ≤ deriv (deriv f) x
  rw [hd2]
  positivity

/-- Jensen's lower bound `log_2(1 + c / 𝔼[X]) ≤ 𝔼[log_2(1 + c / X)]` for positive integrable
random variables `X` on any probability space (eq. (13), first step). -/
theorem jensen_logb_one_add_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) {X : Ω → ℝ}
    (hX_pos : ∀ᵐ ω ∂μ, 0 < X ω) (hX_int : Integrable X μ)
    (hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + c / X ω)) μ) :
    Real.logb 2 (1 + c / ∫ ω, X ω ∂μ) ≤ ∫ ω, Real.logb 2 (1 + c / X ω) ∂μ := by
  let f : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + c / x)
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f := convexOn_logb_one_add_div hc
  have hx₀_nonneg : 0 ≤ ∫ ω, X ω ∂μ :=
    integral_nonneg_of_ae (hX_pos.mono fun _ h ↦ h.le)
  have hx₀_pos : 0 < ∫ ω, X ω ∂μ := by
    refine lt_of_le_of_ne hx₀_nonneg ?_
    intro h0
    have hae0 : X =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hX_pos.mono fun _ h ↦ h.le) hX_int).mp h0.symm
    obtain ⟨ω, hpos, hzero⟩ := (hX_pos.and hae0).exists
    simp [hzero] at hpos
  set x₀ : ℝ := ∫ ω, X ω ∂μ
  have hdiff_x₀ : DifferentiableAt ℝ f x₀ :=
    (hasDerivAt_logb_one_add_div hc hx₀_pos).differentiableAt
  have hsupp : ∀ x ∈ Set.Ioi (0 : ℝ), f x₀ + deriv f x₀ * (x - x₀) ≤ f x := by
    intro x hx
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · have hsl := hconv.slope_le_deriv hx hx₀_pos hlt hdiff_x₀
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl
      linarith
    · simp
    · have hsl := hconv.deriv_le_slope hx₀_pos hx hgt hdiff_x₀
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hsl
      linarith
  have hae_supp : ∀ᵐ ω ∂μ, f x₀ + deriv f x₀ * (X ω - x₀) ≤ f (X ω) :=
    hX_pos.mono fun ω hω ↦ hsupp (X ω) hω
  have hint_lhs : Integrable (fun ω ↦ f x₀ + deriv f x₀ * (X ω - x₀)) μ :=
    (integrable_const _).add ((hX_int.sub (integrable_const _)).const_mul _)
  have hmono : ∫ ω, (f x₀ + deriv f x₀ * (X ω - x₀)) ∂μ ≤ ∫ ω, f (X ω) ∂μ :=
    integral_mono_ae hint_lhs hlog_int hae_supp
  have hlhs_val : ∫ ω, (f x₀ + deriv f x₀ * (X ω - x₀)) ∂μ = f x₀ := by
    calc
      ∫ ω, (f x₀ + deriv f x₀ * (X ω - x₀)) ∂μ
          = (∫ _ω, f x₀ ∂μ) + ∫ ω, deriv f x₀ * (X ω - x₀) ∂μ :=
        integral_add (integrable_const _) ((hX_int.sub (integrable_const _)).const_mul _)
      _ = f x₀ + deriv f x₀ * ((∫ ω, X ω ∂μ) - ∫ _ω, x₀ ∂μ) := by
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
          integral_const_mul, integral_sub hX_int (integrable_const _)]
      _ = f x₀ := by
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
        simp [x₀]
  change f x₀ ≤ ∫ ω, f (X ω) ∂μ
  linarith

/-- For `ν ≥ 1`, the squared Euclidean norm `‖z‖^2` of `z ~ 𝒞𝒩(0, I_ν)` has `Gamma(ν, 1)`
distribution. -/
theorem map_sq_vecNorm2_stdComplexGaussian {ν : ℕ} (hν : 1 ≤ ν) :
    (properComplexGaussianMeasure 0 (1 : Matrix (Fin ν) (Fin ν) ℂ)).map
      (fun z ↦ vecNorm2 z ^ 2) = gammaMeasure (ν : ℝ) 1 := by
  let κ := Fin ν ⊕ Fin ν
  have hnorm : (fun z : Fin ν → ℂ ↦ vecNorm2 z ^ 2) =
      (fun x : EuclideanSpace ℝ κ ↦ ‖x‖ ^ 2) ∘ complexToRealEuclidean (Fin ν) := by
    funext z
    rw [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, sq_vecNorm2,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hcov : complexGaussianRealCovariance (1 : Matrix (Fin ν) (Fin ν) ℂ) =
      (Real.sqrt (2⁻¹)) ^ 2 • (1 : Matrix κ κ ℝ) := by
    rw [Real.sq_sqrt (by norm_num)]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.one_apply, div_eq_mul_inv] <;> split_ifs <;> simp
  have hgauss : multivariateGaussian (0 : EuclideanSpace ℝ κ)
      (complexGaussianRealCovariance (1 : Matrix (Fin ν) (Fin ν) ℂ)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ κ) (1 : Matrix κ κ ℝ)).map
        (fun w : EuclideanSpace ℝ κ ↦ (0 : EuclideanSpace ℝ κ) + Real.sqrt (2⁻¹) • w) := by
    have hmap := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ κ)
      (Matrix.PosSemidef.one (n := κ) (R := ℝ)) (0 : EuclideanSpace ℝ κ) (Real.sqrt (2⁻¹))
    simp only [smul_zero, add_zero] at hmap
    rw [hcov, ← hmap]
  have hmeas1 : Measurable (complexToRealEuclidean (Fin ν)) := by fun_prop
  have hmeas2 : Measurable (fun x : EuclideanSpace ℝ κ ↦ ‖x‖ ^ 2) := by fun_prop
  have hmeas3 : Measurable (fun w : EuclideanSpace ℝ κ ↦
      (0 : EuclideanSpace ℝ κ) + Real.sqrt (2⁻¹) • w) := by fun_prop
  have hmeas4 : Measurable (fun t : ℝ ↦ (2⁻¹ : ℝ) * t) := by fun_prop
  rw [hnorm, ← Measure.map_map hmeas2 hmeas1,
    map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero, hgauss,
    Measure.map_map hmeas2 hmeas3]
  have hscale : ((fun x : EuclideanSpace ℝ κ ↦ ‖x‖ ^ 2) ∘
      fun w : EuclideanSpace ℝ κ ↦ (0 : EuclideanSpace ℝ κ) + Real.sqrt (2⁻¹) • w) =
      (fun t : ℝ ↦ (2⁻¹ : ℝ) * t) ∘ (fun w : EuclideanSpace ℝ κ ↦ ‖w‖ ^ 2) := by
    funext w
    simp [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
  rw [hscale, ← Measure.map_map hmeas4 hmeas2, multivariateGaussian_one_eq_map_pi,
    Measure.map_map hmeas2 (by fun_prop)]
  have hpi : ((fun w : EuclideanSpace ℝ κ ↦ ‖w‖ ^ 2) ∘ WithLp.toLp 2) =
      fun y : κ → ℝ ↦ ∑ i : κ, y i ^ 2 := by
    funext y
    simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y)
  have hzero_pi : (Measure.pi fun i : κ ↦ gaussianReal ((0 : EuclideanSpace ℝ κ).ofLp i) 1) =
      Measure.pi fun _ : κ ↦ gaussianReal 0 1 := by
    congr
  rw [hpi, hzero_pi, map_sum_sq_pi_gaussianReal 1, Measure.map_map hmeas4 (by fun_prop)]
  have hcard : (Fintype.card κ : ℝ) = 2 * (ν : ℝ) := by
    simp [κ, Fintype.card_sum, two_mul]
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2ν : 0 < 2 * (ν : ℝ) := by positivity
  rw [hcard, chiSquaredMeasure_eq_gammaMeasure h2ν]
  have hid : ((fun t : ℝ ↦ (2⁻¹ : ℝ) * t) ∘ fun x : ℝ ↦ ((1 : NNReal) : ℝ) * x) =
      fun x : ℝ ↦ (2⁻¹ : ℝ) * x := by
    funext x
    simp
  rw [hid, gammaMeasure_map_const_mul (by norm_num : (0 : ℝ) < 2⁻¹)]
  congr 1 <;> norm_num

/-- Exact inverse-chi-squared / Rayleigh expectation identity (`G = 0`): for `ν ≥ 2` and
`z ~ 𝒞𝒩(0, I_ν)`, `𝔼[(‖z‖^2)⁻¹] = 1 / (ν - 1)` (eq. (13), second step). -/
theorem integral_inv_sq_vecNorm2_stdComplexGaussian {ν : ℕ} (hν : 2 ≤ ν) :
    ∫ z : Fin ν → ℂ, (vecNorm2 z ^ 2)⁻¹ ∂
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin ν) (Fin ν) ℂ)) =
      1 / ((ν : ℝ) - 1) := by
  have hν1 : 1 ≤ ν := by omega
  have hmeas_sq : Measurable (fun z : Fin ν → ℂ ↦ vecNorm2 z ^ 2) := by
    have hfn : (fun z : Fin ν → ℂ ↦ vecNorm2 z ^ 2) = fun z ↦ ∑ m : Fin ν, ‖z m‖ ^ 2 := by
      funext z
      exact sq_vecNorm2 z
    rw [hfn]
    fun_prop
  have hmeas_inv : Measurable (fun t : ℝ ↦ t⁻¹) := measurable_inv
  have hmap := integral_map hmeas_sq.aemeasurable
    (μ := properComplexGaussianMeasure 0 (1 : Matrix (Fin ν) (Fin ν) ℂ))
    hmeas_inv.aestronglyMeasurable
  rw [← hmap, map_sq_vecNorm2_stdComplexGaussian hν1]
  have h1ν_nat : ((1 : ℕ) : ℝ) < (ν : ℝ) := by exact_mod_cast (show 1 < ν by omega)
  have h1ν : (1 : ℝ) < (ν : ℝ) := by simpa using h1ν_nat
  have hpow : (fun t : ℝ ↦ t⁻¹) = fun t : ℝ ↦ (t ^ (1 : ℕ))⁻¹ := by
    funext t
    simp
  rw [hpow, integral_inv_pow_gammaMeasure zero_lt_one 1 h1ν_nat]
  simp only [Nat.cast_one, pow_one, one_mul]
  have hsub : (ν : ℝ) - 1 ≠ 0 := by linarith
  have hΓ : Real.Gamma (ν : ℝ) = ((ν : ℝ) - 1) * Real.Gamma ((ν : ℝ) - 1) := by
    have hstep := Real.Gamma_add_one hsub
    have hadd : (ν : ℝ) - 1 + 1 = (ν : ℝ) := sub_add_cancel (ν : ℝ) 1
    rwa [hadd] at hstep
  have hΓ_ne : Real.Gamma ((ν : ℝ) - 1) ≠ 0 := by
    refine Real.Gamma_ne_zero fun m ↦ ?_
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  rw [hΓ]
  field_simp [hsub, hΓ_ne]

/-- Algebraic simplification of `1 / (β_k (M - K_n)) = d_k^α / (β_0 (M - K_n))` when
`ν = M - K_n + 1` and `K_n < M` (eq. (13)). -/
theorem rayleigh_inv_gram_expectation_formula {M Kn : ℕ} (hKn : Kn < M)
    {β₀ : ℝ} (hβ₀ : β₀ ≠ 0) (α : ℝ) (q d : PlanePos) {z : ℝ} (hz : z ≠ 0) :
    (1 / pathLossGain β₀ α q d z) * (1 / (((M - Kn + 1 : ℕ) : ℝ) - 1)) =
      uavDist q d z ^ α / (β₀ * ((M : ℝ) - (Kn : ℝ))) := by
  have hd : 0 < uavDist q d z := uavDist_pos_of_ne_zero q d hz
  have hd_rpow : uavDist q d z ^ α ≠ 0 := (Real.rpow_pos_of_pos hd α).ne'
  have hlt_cast : (Kn : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hKn
  have hMK : (M : ℝ) - (Kn : ℝ) ≠ 0 := by linarith
  have hcast : (((M - Kn + 1 : ℕ) : ℝ) - 1) = (M : ℝ) - (Kn : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hKn.le, Nat.cast_one]
    ring
  rw [pathLossGain_def, hcast, Real.rpow_neg hd.le]
  field_simp [hβ₀, hd_rpow, hMK]

end Papers.arxiv_2002_09849
