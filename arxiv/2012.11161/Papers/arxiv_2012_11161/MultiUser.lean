module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Yong Zeng, Shi Jin, Chao-Kai Wen,
   Pingping Xu, "Communication and Localization with Extremely Large Lens Antenna Array",
   arXiv:2012.11161 (v1), https://arxiv.org/abs/2012.11161. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11161.Geometry
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Multi-User ExLens Communication, Linear Receivers, and ULA Benchmark

This module formalizes Section V ("Multi-user Communication") of `arXiv:2012.11161v1` under
standard Lean axioms: the multi-path user channel model, RF-chain antenna selection `W_RF` and its
preservation of proper complex Gaussian noise covariance, per-user SINR and achievable sum-rate,
MRC and MMSE linear combiners together with their unit-sphere optimality theorems, Erratum 5 on the
unit-sphere MSE objective, and the spherical-wave benchmark ULA array response with its far-field
convergence.

## Main declarations

* `userChannel`, `transmittedSignal`, `receivedUplinkSignal`: multi-path ExLens uplink model.
* `antennaSelectionMatrix`, `antennaSelectionMatrixC`, `selectedChannel`,
  `conjTranspose_mul_antennaSelectionMatrixC`,
  `map_antennaSelection_noise_properComplexGaussianMeasure`: binary antenna-selection matrix `W_RF`,
  isometric column property for injective selections, entrywise channel restriction, and noise
  covariance invariance under `properComplexGaussianMeasure`.
* `sinr`, `achievableRate`, `sumRate`: bandwidth-normalized per-user achievable rate and sum-rate.
* `mrcCombiner`, `norm_inner_sq_le_mrcCombiner`: maximal ratio combining and unit-sphere signal
  power maximization.
* `vecRankOne`, `rxAutocorr`, `rxCrosscorr`, `rxAutocorr_posDef`, `mmseUnnormalizedCombiner`,
  `mmseCombiner`, `combiningMSE`, `integral_norm_sq_combining_eq_combiningMSE`,
  `unconstrained_mmse_optimal`, `sinr_le_mmseCombiner`, `achievableRate_le_mmseCombiner`,
  `sumRate_le_mmseCombiner`, `mmseCombiner_finOne_eq_mrcCombiner`: positive definiteness of `R_rr`,
  statistical expectation identity, unconstrained MSE optimality of `R_rr⁻¹ R_rs`, unit-sphere SINR
  and rate optimality of normalized MMSE, and single-user equivalence with MRC.
* `not_mmseCombiner_minimizes_unitSphere_mse`,
  `exists_exLens_not_mmseCombiner_minimizes_unitSphere_mse`: Erratum 5 counterexample both on
  explicit vectors and realized on genuine Design 2 ExLens parameters.
* `ulaDistance`, `ulaArrayResponseEntry`, `ulaArrayResponseVec`, `ulaFarFieldEntry`,
  `ulaFarFieldVec`, `tendsto_div_ulaDistance`, `tendsto_ulaDistance_sub`,
  `tendsto_ulaArrayResponseEntry`, `tendsto_ulaArrayResponseVec`: spherical-wave ULA response and
  far-field convergence as `d → ∞`.

## Source correspondence

* `paper.tex` (`arXiv:2012.11161v1`), Section V:
  - `\eqref{h}`–`\eqref{mu4}`: `userChannel`, `transmittedSignal`, `receivedUplinkSignal`,
    `antennaSelectionMatrix`, `antennaSelectionMatrixC`, `selectedChannel`,
    `conjTranspose_mul_antennaSelectionMatrixC`,
    `map_antennaSelection_noise_properComplexGaussianMeasure`, `selectedSignal_eq`,
    `selectedSignal_split`.
  - `\eqref{rate1}`–`\eqref{sum-rate}`: `sinr`, `achievableRate`, `sumRate`.
  - `\eqref{mu5}`–`\eqref{mu6}`: `mrcCombiner`, `norm_inner_sq_le_mrcCombiner`.
  - `\eqref{mu7}`–`\eqref{mu8}`: `rxAutocorr`, `rxCrosscorr`, `combiningMSE`,
    `integral_norm_sq_combining_eq_combiningMSE`, `mmseUnnormalizedCombiner`, `mmseCombiner`,
    `unconstrained_mmse_optimal`, `sinr_le_mmseCombiner`, `achievableRate_le_mmseCombiner`,
    `sumRate_le_mmseCombiner`.
  - Section VI-B (single-user equality): `mmseCombiner_finOne_eq_mrcCombiner`,
    `sinr_finOne_mmseCombiner_eq_mrcCombiner`, `achievableRate_finOne_mmseCombiner_eq_mrcCombiner`.
  - `\eqref{ula}` (Section V-B): `ulaDistance`, `ulaArrayResponseEntry`, `ulaArrayResponseVec`,
    `ulaFarFieldEntry`, `ulaFarFieldVec`, and far-field limit theorems.

## Formalization Notes

* Note 5 (`paper.tex` `arXiv:2012.11161v1`, eq. (45)):
  Equation (45) writes `u_k^* = argmin_{‖u_k‖=1} E{|u_k^H r̃_s - s_k|^2}`, and
  eq. (46) gives `u_k^* = R_{rr}^{-1} R_{rs} / ‖R_{rr}^{-1} R_{rs}‖`. While eq. (46)
  maximizes the unit-sphere SINR and achievable rate (`sinr_le_mmseCombiner`,
  `achievableRate_le_mmseCombiner`), it does not in general minimize the unit-sphere constrained MSE
  (unlike the unconstrained MMSE solution `R_{rr}^{-1} R_{rs}`, which solves the unconstrained MSE
  problem `unconstrained_mmse_optimal`). Formalized counterexamples are provided in
  `not_mmseCombiner_minimizes_unitSphere_mse` and
  `exists_exLens_not_mmseCombiner_minimizes_unitSphere_mse`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology Matrix ComplexOrder

namespace Papers.arxiv_2012_11161

private lemma euclideanSpace_sum_apply {ι M : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ M) (j : M) : (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, PiLp.add_apply, ih]

/-! ### 1. Multi-User ExLens Channel and Antenna Selection -/

/-- Multi-path ExLens uplink channel vector `h_k = ∑_{l=1}^{L_k} g_{k,l} a(d_{k,l}, φ_{k,l})`. -/
def userChannel {K : ℕ} (design : LensDesign) (lam F Dy : ℝ) (L : Fin K → ℕ)
    (g : (k : Fin K) → Fin (L k) → ℂ) (d φ : (k : Fin K) → Fin (L k) → ℝ)
    (k : Fin K) : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) :=
  ∑ l : Fin (L k), g k l • arrayResponseVec design lam F Dy (d k l) (φ k l)

/-- Defining formula for `userChannel`. -/
theorem userChannel_def {K : ℕ} (design : LensDesign) (lam F Dy : ℝ) (L : Fin K → ℕ)
    (g : (k : Fin K) → Fin (L k) → ℂ) (d φ : (k : Fin K) → Fin (L k) → ℝ) (k : Fin K) :
    userChannel design lam F Dy L g d φ k =
      ∑ l : Fin (L k), g k l • arrayResponseVec design lam F Dy (d k l) (φ k l) := by rfl

/-- Entrywise evaluation of `userChannel` at antenna index `i`. -/
@[simp, grind =]
theorem userChannel_apply {K : ℕ} (design : LensDesign) (lam F Dy : ℝ) (L : Fin K → ℕ)
    (g : (k : Fin K) → Fin (L k) → ℂ) (d φ : (k : Fin K) → Fin (L k) → ℝ) (k : Fin K)
    (i : Fin (discreteNumAntennas Dy lam)) :
    userChannel design lam F Dy L g d φ k i =
      ∑ l : Fin (L k),
        g k l * arrayResponseEntry design lam F Dy (d k l) (φ k l)
          (centeredAntennaIndex Dy lam i) := by
  rw [userChannel_def, euclideanSpace_sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, arrayResponseVec_apply]

/-- Transmitted user symbol scaled by square-root power `x_k = √p_k s_k`. -/
def transmittedSignal {K : ℕ} (p : Fin K → ℝ) (s : Fin K → ℂ) (k : Fin K) : ℂ :=
  ((Real.sqrt (p k) : ℝ) : ℂ) * s k

/-- Defining formula for `transmittedSignal`. -/
theorem transmittedSignal_def {K : ℕ} (p : Fin K → ℝ) (s : Fin K → ℂ) (k : Fin K) :
    transmittedSignal p s k = ((Real.sqrt (p k) : ℝ) : ℂ) * s k := by rfl

/-- Uplink received signal vector `r̃ = ∑_k h_k x_k + n` at the full array. -/
def receivedUplinkSignal {K Na : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin Na))
    (x : Fin K → ℂ) (n : EuclideanSpace ℂ (Fin Na)) : EuclideanSpace ℂ (Fin Na) :=
  ∑ k : Fin K, x k • h k + n

/-- Defining formula for `receivedUplinkSignal`. -/
theorem receivedUplinkSignal_def {K Na : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin Na))
    (x : Fin K → ℂ) (n : EuclideanSpace ℂ (Fin Na)) :
    receivedUplinkSignal h x n = ∑ k : Fin K, x k • h k + n := by rfl

/-- Multi-path expansion of `receivedUplinkSignal` when `h = userChannel ...`. -/
theorem receivedUplinkSignal_userChannel {K : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (L : Fin K → ℕ) (g : (k : Fin K) → Fin (L k) → ℂ) (d φ : (k : Fin K) → Fin (L k) → ℝ)
    (x : Fin K → ℂ) (n : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) :
    receivedUplinkSignal (userChannel design lam F Dy L g d φ) x n =
      ∑ k : Fin K, ∑ l : Fin (L k),
        (x k * g k l) • arrayResponseVec design lam F Dy (d k l) (φ k l) + n := by
  rw [receivedUplinkSignal_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [userChannel_def, Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ ↦ smul_smul _ _ _

/-- Binary antenna-selection matrix `W_RF ∈ ℝ^{N_a × M_RF}` selecting indices `sel`. -/
def antennaSelectionMatrix {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na) :
    Matrix (Fin Na) (Fin M_RF) ℝ := Matrix.of fun i j ↦ if i = sel j then 1 else 0

/-- Defining formula for `antennaSelectionMatrix`. -/
theorem antennaSelectionMatrix_def {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na) :
    antennaSelectionMatrix sel = Matrix.of fun i j ↦ if i = sel j then 1 else 0 := by rfl

/-- Entrywise evaluation of `antennaSelectionMatrix`. -/
@[simp, grind =]
theorem antennaSelectionMatrix_apply {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (i : Fin Na) (j : Fin M_RF) :
    antennaSelectionMatrix sel i j = if i = sel j then 1 else 0 := by rfl

/-- Complex cast `W_RF ∈ ℂ^{N_a × M_RF}` of the real antenna-selection matrix. -/
def antennaSelectionMatrixC {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na) :
    Matrix (Fin Na) (Fin M_RF) ℂ := (antennaSelectionMatrix sel).map Complex.ofReal

/-- Defining formula for `antennaSelectionMatrixC`. -/
theorem antennaSelectionMatrixC_def {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na) :
    antennaSelectionMatrixC sel = (antennaSelectionMatrix sel).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `antennaSelectionMatrixC`. -/
@[simp, grind =]
theorem antennaSelectionMatrixC_apply {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (i : Fin Na) (j : Fin M_RF) :
    antennaSelectionMatrixC sel i j = if i = sel j then 1 else 0 := by
  rw [antennaSelectionMatrixC_def, Matrix.map_apply, antennaSelectionMatrix_apply]
  split_ifs <;> simp

/-- Every entry of `antennaSelectionMatrix sel` is `0` or `1`. -/
theorem antennaSelectionMatrix_apply_eq_zero_or_one {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (i : Fin Na) (j : Fin M_RF) :
    antennaSelectionMatrix sel i j = 0 ∨ antennaSelectionMatrix sel i j = 1 := by
  rw [antennaSelectionMatrix_apply]; split_ifs <;> simp

/-- Every entry of `antennaSelectionMatrixC sel` is `0` or `1`. -/
theorem antennaSelectionMatrixC_apply_eq_zero_or_one {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (i : Fin Na) (j : Fin M_RF) :
    antennaSelectionMatrixC sel i j = 0 ∨ antennaSelectionMatrixC sel i j = 1 := by
  rw [antennaSelectionMatrixC_apply]; split_ifs <;> simp

/-- For an injective antenna selection `sel`, `W_RFᵀ * W_RF = I` over `ℝ`. -/
theorem transpose_mul_antennaSelectionMatrix {Na M_RF : ℕ} {sel : Fin M_RF → Fin Na}
    (hsel : Function.Injective sel) :
    (antennaSelectionMatrix sel)ᵀ * antennaSelectionMatrix sel = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, antennaSelectionMatrix_apply,
    Matrix.one_apply]
  by_cases hjj' : j = j'
  · subst hjj'; simp
  · rw [ite_eq_right hjj', Finset.sum_eq_zero]; intro i _
    by_cases hi : i = sel j' <;> simp [hi, Ne.symm hjj', hsel.eq_iff]

/-- For an injective antenna selection `sel`, `W_RFᴴ * W_RF = I` over `ℂ`. -/
theorem conjTranspose_mul_antennaSelectionMatrixC {Na M_RF : ℕ} {sel : Fin M_RF → Fin Na}
    (hsel : Function.Injective sel) :
    (antennaSelectionMatrixC sel)ᴴ * antennaSelectionMatrixC sel = 1 := by
  ext j j'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, antennaSelectionMatrixC_apply,
    Matrix.one_apply]
  by_cases hjj' : j = j'
  · subst hjj'; simp
  · rw [ite_eq_right hjj', Finset.sum_eq_zero]; intro i _
    by_cases hi : i = sel j' <;> simp [hi, Ne.symm hjj', hsel.eq_iff]

/-- Conjugating any `N_a × N_a` matrix `C` by `W_RF` extracts the principal submatrix along
`sel`. -/
theorem conjTranspose_mul_cov_mul_antennaSelectionMatrixC {Na M_RF : ℕ}
    (sel : Fin M_RF → Fin Na) (C : Matrix (Fin Na) (Fin Na) ℂ) :
    (antennaSelectionMatrixC sel)ᴴ * C * antennaSelectionMatrixC sel = C.submatrix sel sel := by
  ext j j'; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, antennaSelectionMatrixC_apply]

/-- For an injective antenna selection `sel`, isotropic noise covariance `(σ² : ℂ) • I` is
preserved under `W_RFᴴ (·) W_RF`. -/
theorem conjTranspose_mul_smul_one_mul_antennaSelectionMatrixC {Na M_RF : ℕ}
    {sel : Fin M_RF → Fin Na} (hsel : Function.Injective sel) (σSq : ℝ) :
    (antennaSelectionMatrixC sel)ᴴ * ((σSq : ℂ) • (1 : Matrix (Fin Na) (Fin Na) ℂ)) *
        antennaSelectionMatrixC sel = ((σSq : ℂ) • (1 : Matrix (Fin M_RF) (Fin M_RF) ℂ)) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    conjTranspose_mul_antennaSelectionMatrixC hsel]

/-- Proper complex Gaussian noise with covariance `C` transforms under `W_RFᴴ` to a proper complex
Gaussian with covariance `C.submatrix sel sel`. -/
theorem map_antennaSelection_properComplexGaussianMeasure {Na M_RF : ℕ}
    (sel : Fin M_RF → Fin Na) {C : Matrix (Fin Na) (Fin Na) ℂ} (hC : C.PosSemidef) :
    (properComplexGaussianMeasure 0 C).map (fun z ↦ (antennaSelectionMatrixC sel)ᴴ *ᵥ z) =
      properComplexGaussianMeasure 0 (C.submatrix sel sel) := by
  simpa [Matrix.mulVec_zero, add_zero, Matrix.conjTranspose_conjTranspose,
    conjTranspose_mul_cov_mul_antennaSelectionMatrixC] using
    map_affine_properComplexGaussianMeasure (0 : Fin Na → ℂ) hC (antennaSelectionMatrixC sel)ᴴ 0

private lemma smul_one_complex_posDef {M : ℕ} {σSq : ℝ} (hσ : 0 < σSq) :
    ((σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, Ne.symm]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    have hsum : (0 : ℝ) < ∑ j : Fin M, ‖x j‖ ^ 2 := Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk)⟩
    have hval : star x ⬝ᵥ (((σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ x) =
        ((σSq * ∑ j : Fin M, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply]
      rw [show (∑ i : Fin M, star (x i) * ((σSq : ℂ) * x i)) =
          (σSq : ℂ) * ∑ i : Fin M, star (x i) * x i by simp only [mul_left_comm, Finset.mul_sum]]
      push_cast; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.star_def, Complex.conj_mul']
    rw [hval]; exact_mod_cast mul_pos hσ hsum

private lemma smul_one_complex_posSemidef {M : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ((σSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  rcases hσ.eq_or_lt with rfl | hpos
  · simpa using Matrix.PosSemidef.zero
  · exact (smul_one_complex_posDef hpos).posSemidef

/-- For an injective antenna selection `sel` and `0 ≤ σ²`, proper complex Gaussian noise
`CN(0, σ² I)` maps under `W_RFᴴ` to `CN(0, σ² I)` on the selected `M_RF` RF chains. -/
theorem map_antennaSelection_noise_properComplexGaussianMeasure {Na M_RF : ℕ}
    {sel : Fin M_RF → Fin Na} (hsel : Function.Injective sel) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (properComplexGaussianMeasure 0 ((σSq : ℂ) • (1 : Matrix (Fin Na) (Fin Na) ℂ))).map
        (fun z ↦ (antennaSelectionMatrixC sel)ᴴ *ᵥ z) =
      properComplexGaussianMeasure 0 ((σSq : ℂ) • (1 : Matrix (Fin M_RF) (Fin M_RF) ℂ)) := by
  rw [map_antennaSelection_properComplexGaussianMeasure sel (smul_one_complex_posSemidef hσ)]
  congr 1; rw [← conjTranspose_mul_cov_mul_antennaSelectionMatrixC sel,
    conjTranspose_mul_smul_one_mul_antennaSelectionMatrixC hsel σSq]

/-- Vector selection `W_RFᴴ v ∈ EuclideanSpace ℂ (Fin M_RF)` applied to a vector `v`. -/
def selectedChannel {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (v : EuclideanSpace ℂ (Fin Na)) : EuclideanSpace ℂ (Fin M_RF) :=
  WithLp.toLp 2 ((antennaSelectionMatrixC sel)ᴴ *ᵥ v.ofLp)

/-- Defining formula for `selectedChannel`. -/
theorem selectedChannel_def {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (v : EuclideanSpace ℂ (Fin Na)) :
    selectedChannel sel v = WithLp.toLp 2 ((antennaSelectionMatrixC sel)ᴴ *ᵥ v.ofLp) := by rfl

/-- Entrywise evaluation: `W_RFᴴ v` restricts `v` to the selected indices `sel j`. -/
@[simp, grind =]
theorem selectedChannel_apply {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (v : EuclideanSpace ℂ (Fin Na)) (j : Fin M_RF) : selectedChannel sel v j = v (sel j) := by
  rw [selectedChannel_def]; change ((antennaSelectionMatrixC sel)ᴴ *ᵥ v.ofLp) j = v (sel j)
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, antennaSelectionMatrixC_apply]

/-- Selected-antenna decomposition `r̃_s = ∑_k h_{k,s} x_k + n_s` of the received signal. -/
theorem selectedSignal_eq {K Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (h : Fin K → EuclideanSpace ℂ (Fin Na)) (x : Fin K → ℂ) (n : EuclideanSpace ℂ (Fin Na)) :
    selectedChannel sel (receivedUplinkSignal h x n) =
      ∑ k : Fin K, x k • selectedChannel sel (h k) + selectedChannel sel n := by
  ext j; rw [selectedChannel_apply, receivedUplinkSignal_def, PiLp.add_apply, PiLp.add_apply,
    euclideanSpace_sum_apply, euclideanSpace_sum_apply, selectedChannel_apply]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, selectedChannel_apply]

/-- Signal-plus-interference decomposition `r̃_s = h_{k,s} x_k + ∑_{k'≠k} h_{k',s} x_{k'} + n_s`. -/
theorem selectedSignal_split {K Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (h : Fin K → EuclideanSpace ℂ (Fin Na)) (x : Fin K → ℂ) (n : EuclideanSpace ℂ (Fin Na))
    (k : Fin K) :
    selectedChannel sel (receivedUplinkSignal h x n) =
      x k • selectedChannel sel (h k) +
        ∑ k' ∈ Finset.univ.erase k, x k' • selectedChannel sel (h k') +
        selectedChannel sel n := by
  rw [selectedSignal_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]

/-! ### 2. Per-User SINR, Achievable Rate, and Sum-Rate -/

/-- Instantaneous SINR for user `k` under linear combining vector `u`, channel powers `p`,
effective channels `h`, and noise variance `σSq`. -/
def sinr {K M_RF : ℕ} (p : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M_RF))
    (σSq : ℝ) (u : EuclideanSpace ℂ (Fin M_RF)) (k : Fin K) : ℝ :=
  (p k * ‖inner ℂ u (h k)‖ ^ 2) /
    (∑ k' ∈ Finset.univ.erase k, p k' * ‖inner ℂ u (h k')‖ ^ 2 + σSq)

/-- Defining formula for `sinr`. -/
theorem sinr_def {K M_RF : ℕ} (p : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M_RF))
    (σSq : ℝ) (u : EuclideanSpace ℂ (Fin M_RF)) (k : Fin K) :
    sinr p h σSq u k = (p k * ‖inner ℂ u (h k)‖ ^ 2) /
      (∑ k' ∈ Finset.univ.erase k, p k' * ‖inner ℂ u (h k')‖ ^ 2 + σSq) := by rfl

/-- In the single-user case `K = 1`, the interference sum vanishes and `sinr` equals the SNR. -/
@[simp, grind =]
theorem sinr_finOne {M_RF : ℕ} (p : Fin 1 → ℝ) (h : Fin 1 → EuclideanSpace ℂ (Fin M_RF))
    (σSq : ℝ) (u : EuclideanSpace ℂ (Fin M_RF)) :
    sinr p h σSq u 0 = (p 0 * ‖inner ℂ u (h 0)‖ ^ 2) / σSq := by rw [sinr_def]; simp

/-- Nonnegativity of `sinr` under nonnegative powers and noise variance. -/
theorem sinr_nonneg {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (u : EuclideanSpace ℂ (Fin M_RF)) (k : Fin K) : 0 ≤ sinr p h σSq u k :=
  div_nonneg (mul_nonneg (hp k) (sq_nonneg _))
    (add_nonneg (Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hp k') (sq_nonneg _)) hσ)

/-- Bandwidth-normalized achievable rate `R_k = log₂(1 + SINR_k)` for user `k`. -/
def achievableRate {K M_RF : ℕ} (p : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M_RF))
    (σSq : ℝ) (u : EuclideanSpace ℂ (Fin M_RF)) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + sinr p h σSq u k)

/-- Defining formula for `achievableRate`. -/
theorem achievableRate_def {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) (u : EuclideanSpace ℂ (Fin M_RF))
    (k : Fin K) : achievableRate p h σSq u k = Real.logb 2 (1 + sinr p h σSq u k) := by rfl

/-- Nonnegativity of `achievableRate` under nonnegative powers and noise variance. -/
theorem achievableRate_nonneg {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (u : EuclideanSpace ℂ (Fin M_RF)) (k : Fin K) : 0 ≤ achievableRate p h σSq u k :=
  Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (sinr_nonneg hp h hσ u k))

/-- Monotonicity of `achievableRate` with respect to `sinr`. -/
theorem achievableRate_le_of_sinr_le {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 ≤ σSq)
    {u v : EuclideanSpace ℂ (Fin M_RF)} {k : Fin K}
    (hle : sinr p h σSq u k ≤ sinr p h σSq v k) :
    achievableRate p h σSq u k ≤ achievableRate p h σSq v k :=
  Real.logb_le_logb_of_le (by norm_num) (by linarith [sinr_nonneg hp h hσ u k]) (by linarith)

/-- Multi-user achievable sum-rate `R = ∑_k R_k` for combining family `U`. -/
def sumRate {K M_RF : ℕ} (p : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M_RF))
    (σSq : ℝ) (U : Fin K → EuclideanSpace ℂ (Fin M_RF)) : ℝ :=
  ∑ k : Fin K, achievableRate p h σSq (U k) k

/-- Defining formula for `sumRate`. -/
theorem sumRate_def {K M_RF : ℕ} (p : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M_RF))
    (σSq : ℝ) (U : Fin K → EuclideanSpace ℂ (Fin M_RF)) :
    sumRate p h σSq U = ∑ k : Fin K, achievableRate p h σSq (U k) k := by rfl

/-- Nonnegativity of `sumRate`. -/
theorem sumRate_nonneg {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (U : Fin K → EuclideanSpace ℂ (Fin M_RF)) : 0 ≤ sumRate p h σSq U :=
  Finset.sum_nonneg fun k _ ↦ achievableRate_nonneg hp h hσ (U k) k

/-! ### 3. Linear Receivers: MRC and MMSE -/

/-- Maximal ratio combining (MRC) unit-norm vector `u_k^* = h / ‖h‖`. -/
def mrcCombiner {M_RF : ℕ} (h : EuclideanSpace ℂ (Fin M_RF)) : EuclideanSpace ℂ (Fin M_RF) :=
  ((‖h‖⁻¹ : ℝ) : ℂ) • h

/-- Defining formula for `mrcCombiner`. -/
theorem mrcCombiner_def {M_RF : ℕ} (h : EuclideanSpace ℂ (Fin M_RF)) :
    mrcCombiner h = ((‖h‖⁻¹ : ℝ) : ℂ) • h := by rfl

/-- `mrcCombiner h` has unit Euclidean norm whenever `h ≠ 0`. -/
@[simp, grind =]
theorem norm_mrcCombiner {M_RF : ℕ} {h : EuclideanSpace ℂ (Fin M_RF)} (hh : h ≠ 0) :
    ‖mrcCombiner h‖ = 1 := by
  rw [mrcCombiner_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh)]

/-- Inner product `⟨mrcCombiner h, h⟩ = ‖h‖` when `h ≠ 0`. -/
@[simp]
theorem inner_mrcCombiner {M_RF : ℕ} {h : EuclideanSpace ℂ (Fin M_RF)} (hh : h ≠ 0) :
    inner ℂ (mrcCombiner h) h = (‖h‖ : ℂ) := by
  have hreal : (‖h‖⁻¹ : ℝ) * ‖h‖ ^ 2 = ‖h‖ := by
    rw [sq]; exact inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hh) ‖h‖
  rw [mrcCombiner_def, inner_smul_left, starRingEnd_apply, Complex.star_def,
    Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
  exact (congrArg (Complex.ofReal (‖h‖⁻¹) * ·) (Complex.ofReal_pow ‖h‖ 2).symm).trans
    ((Complex.ofReal_mul _ _).symm.trans (congrArg Complex.ofReal hreal))

/-- `mrcCombiner h` maximizes `|uᴴ h|²` over all vectors `u` with `‖u‖ ≤ 1` (and in particular
over the unit sphere `‖u‖ = 1`). -/
theorem norm_inner_sq_le_mrcCombiner {M_RF : ℕ} (h : EuclideanSpace ℂ (Fin M_RF))
    {u : EuclideanSpace ℂ (Fin M_RF)} (hu : ‖u‖ ≤ 1) :
    ‖inner ℂ u h‖ ^ 2 ≤ ‖inner ℂ (mrcCombiner h) h‖ ^ 2 := by
  by_cases hh : h = 0
  · subst hh; simp
  · have hcs : ‖inner ℂ u h‖ ≤ ‖h‖ :=
      (norm_inner_le_norm u h).trans (by simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg h))
    simpa [inner_mrcCombiner hh, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg h)] using
      pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- Rank-one Hermitian outer product matrix `v vᴴ` for `v : EuclideanSpace ℂ (Fin M_RF)`. -/
def vecRankOne {M_RF : ℕ} (v : EuclideanSpace ℂ (Fin M_RF)) :
    Matrix (Fin M_RF) (Fin M_RF) ℂ :=
  Matrix.vecMulVec v.ofLp (star v.ofLp)

/-- Defining formula for `vecRankOne`. -/
theorem vecRankOne_def {M_RF : ℕ} (v : EuclideanSpace ℂ (Fin M_RF)) :
    vecRankOne v = Matrix.vecMulVec v.ofLp (star v.ofLp) := by rfl

/-- Entrywise evaluation `(v vᴴ)_{ij} = v_i star(v_j)`. -/
@[simp, grind =]
theorem vecRankOne_apply {M_RF : ℕ} (v : EuclideanSpace ℂ (Fin M_RF)) (i j : Fin M_RF) :
    vecRankOne v i j = v i * star (v j) := by rfl

/-- `vecRankOne v` is Hermitian. -/
theorem vecRankOne_isHermitian {M_RF : ℕ} (v : EuclideanSpace ℂ (Fin M_RF)) :
    (vecRankOne v).IsHermitian := by ext i j; simp [Matrix.conjTranspose_apply, mul_comm]

/-- `vecRankOne v` is positive semidefinite. -/
theorem vecRankOne_posSemidef {M_RF : ℕ} (v : EuclideanSpace ℂ (Fin M_RF)) :
    (vecRankOne v).PosSemidef := by
  rw [vecRankOne_def]; exact Matrix.posSemidef_vecMulVec_self_star v.ofLp

/-- Action of `vecRankOne v` on a vector `w`: `(v vᴴ) w = ⟨v, w⟩ v`. -/
theorem vecRankOne_mulVec {M_RF : ℕ} (v w : EuclideanSpace ℂ (Fin M_RF)) :
    vecRankOne v *ᵥ w.ofLp = (inner ℂ v w) • v.ofLp := by
  ext i; simp only [Matrix.mulVec, dotProduct, vecRankOne_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [show (∑ j : Fin M_RF, v i * star (v j) * w j) =
      v i * ∑ j : Fin M_RF, star (v j) * w j by simp_rw [mul_assoc, ← Finset.mul_sum], mul_comm]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Quadratic form of `vecRankOne v`: `uᴴ (v vᴴ) u = |⟨u, v⟩|²`. -/
theorem dotProduct_mulVec_vecRankOne {M_RF : ℕ} (u v : EuclideanSpace ℂ (Fin M_RF)) :
    star u.ofLp ⬝ᵥ (vecRankOne v *ᵥ u.ofLp) = ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) := by
  rw [vecRankOne_mulVec, dotProduct_smul, smul_eq_mul,
    show star u.ofLp ⬝ᵥ v.ofLp = inner ℂ u v by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm],
    ← inner_conj_symm v u, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]

private def covSum {K M_RF : ℕ} (s : Finset (Fin K)) (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) : Matrix (Fin M_RF) (Fin M_RF) ℂ :=
  (∑ m ∈ s, ((p m : ℝ) : ℂ) • vecRankOne (h m)) + ((σSq : ℝ) : ℂ) • 1

private lemma covSum_isHermitian {K M_RF : ℕ} (s : Finset (Fin K)) (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) : (covSum s p h σSq).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, covSum, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, star_add, star_sum, star_mul', vecRankOne_apply,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Matrix.one_apply]
  congr 1
  · exact Finset.sum_congr rfl fun m _ ↦ by ring
  · by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma dotProduct_mulVec_covSum {K M_RF : ℕ} (s : Finset (Fin K)) (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) (u : EuclideanSpace ℂ (Fin M_RF)) :
    star u.ofLp ⬝ᵥ (covSum s p h σSq *ᵥ u.ofLp) =
      ((∑ m ∈ s, p m * ‖inner ℂ u (h m)‖ ^ 2 + σSq * ‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [covSum, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ m ∈ s, star u.ofLp ⬝ᵥ ((((p m : ℝ) : ℂ) • vecRankOne (h m)) *ᵥ u.ofLp) =
      ((p m * ‖inner ℂ u (h m)‖ ^ 2 : ℝ) : ℂ) := fun m _ ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_vecRankOne]
    push_cast; rfl
  have hnoise :
      star u.ofLp ⬝ᵥ ((((σSq : ℝ) : ℂ) • (1 : Matrix (Fin M_RF) (Fin M_RF) ℂ)) *ᵥ u.ofLp) =
        ((σSq * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      show star u.ofLp ⬝ᵥ u.ofLp = ((‖u‖ ^ 2 : ℝ) : ℂ) by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Complex.conj_mul']]; push_cast; rfl
  rw [Finset.sum_congr rfl hterm, hnoise]; push_cast; rfl

private lemma covSum_posDef {K M_RF : ℕ} (s : Finset (Fin K)) {p : Fin K → ℝ}
    (hp : ∀ m, 0 ≤ p m) (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq) :
    (covSum s p h σSq).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨covSum_isHermitian s p h σSq, fun x hx ↦ ?_⟩
  let u : EuclideanSpace ℂ (Fin M_RF) := WithLp.toLp 2 x
  have hquad := dotProduct_mulVec_covSum s p h σSq u
  change star x ⬝ᵥ (covSum s p h σSq *ᵥ x) = _ at hquad; rw [hquad]
  exact_mod_cast add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hp m) (sq_nonneg _))
    (mul_pos hσ (sq_pos_of_pos (norm_pos_iff.mpr (fun h0 ↦ hx (congrArg WithLp.ofLp h0)))))

/-- Received-signal autocorrelation matrix `R_{rr} = ∑_m p_m h_m h_mᴴ + σ² I`. -/
def rxAutocorr {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) : Matrix (Fin M_RF) (Fin M_RF) ℂ :=
  (∑ m : Fin K, ((p m : ℝ) : ℂ) • vecRankOne (h m)) + ((σSq : ℝ) : ℂ) • 1

/-- Defining formula for `rxAutocorr`. -/
theorem rxAutocorr_def {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) :
    rxAutocorr p h σSq =
      (∑ m : Fin K, ((p m : ℝ) : ℂ) • vecRankOne (h m)) + ((σSq : ℝ) : ℂ) • 1 := by rfl

/-- Cross-correlation vector `R_{rs} = √p_k h_k` between `r̃_s` and `s_k`. -/
def rxCrosscorr {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (k : Fin K) : EuclideanSpace ℂ (Fin M_RF) :=
  ((Real.sqrt (p k) : ℝ) : ℂ) • h k

/-- Defining formula for `rxCrosscorr`. -/
theorem rxCrosscorr_def {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (k : Fin K) :
    rxCrosscorr p h k = ((Real.sqrt (p k) : ℝ) : ℂ) • h k := by rfl

/-- `rxAutocorr p h σSq` is Hermitian for all real `p` and `σSq`. -/
theorem rxAutocorr_isHermitian {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) : (rxAutocorr p h σSq).IsHermitian :=
  covSum_isHermitian Finset.univ p h σSq

/-- Exact quadratic form of `rxAutocorr`: `uᴴ R_{rr} u = ∑_m p_m |uᴴ h_m|² + σ² ‖u‖²`. -/
theorem dotProduct_mulVec_rxAutocorr {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) (u : EuclideanSpace ℂ (Fin M_RF)) :
    star u.ofLp ⬝ᵥ (rxAutocorr p h σSq *ᵥ u.ofLp) =
      ((∑ m : Fin K, p m * ‖inner ℂ u (h m)‖ ^ 2 + σSq * ‖u‖ ^ 2 : ℝ) : ℂ) :=
  dotProduct_mulVec_covSum Finset.univ p h σSq u

/-- `rxAutocorr p h σSq` is positive definite whenever `∀ m, 0 ≤ p m` and `0 < σSq`. -/
theorem rxAutocorr_posDef {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq) :
    (rxAutocorr p h σSq).PosDef := covSum_posDef Finset.univ hp h hσ

/-- `rxAutocorr p h σSq` is invertible (`IsUnit`) whenever `∀ m, 0 ≤ p m` and `0 < σSq`. -/
theorem rxAutocorr_isUnit {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq) :
    IsUnit (rxAutocorr p h σSq) := (rxAutocorr_posDef hp h hσ).isUnit

/-- Unnormalized MMSE combiner `R_{rr}⁻¹ R_{rs}`. -/
def mmseUnnormalizedCombiner {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) (k : Fin K) :
    EuclideanSpace ℂ (Fin M_RF) :=
  WithLp.toLp 2 ((rxAutocorr p h σSq)⁻¹ *ᵥ (rxCrosscorr p h k).ofLp)

/-- Defining formula for `mmseUnnormalizedCombiner`. -/
theorem mmseUnnormalizedCombiner_def {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) (k : Fin K) :
    mmseUnnormalizedCombiner p h σSq k =
      WithLp.toLp 2 ((rxAutocorr p h σSq)⁻¹ *ᵥ (rxCrosscorr p h k).ofLp) := by rfl

/-- Unit-normalized MMSE combiner `u_k^* = (R_{rr}⁻¹ R_{rs}) / ‖R_{rr}⁻¹ R_{rs}‖`. -/
def mmseCombiner {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) (k : Fin K) :
    EuclideanSpace ℂ (Fin M_RF) :=
  ((‖mmseUnnormalizedCombiner p h σSq k‖⁻¹ : ℝ) : ℂ) • mmseUnnormalizedCombiner p h σSq k

/-- Defining formula for `mmseCombiner`. -/
theorem mmseCombiner_def {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ) (k : Fin K) :
    mmseCombiner p h σSq k =
      ((‖mmseUnnormalizedCombiner p h σSq k‖⁻¹ : ℝ) : ℂ) •
        mmseUnnormalizedCombiner p h σSq k := by rfl

private lemma rxAutocorr_mulVec_mmseUnnormalizedCombiner {K M_RF : ℕ} {p : Fin K → ℝ}
    (hp : ∀ m, 0 ≤ p m) (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq)
    (k : Fin K) :
    rxAutocorr p h σSq *ᵥ (mmseUnnormalizedCombiner p h σSq k).ofLp = (rxCrosscorr p h k).ofLp := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (rxAutocorr_isUnit hp h hσ)
  rw [mmseUnnormalizedCombiner_def]
  change rxAutocorr p h σSq *ᵥ ((rxAutocorr p h σSq)⁻¹ *ᵥ (rxCrosscorr p h k).ofLp) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- When `0 < p k`, `∀ m, 0 ≤ p m`, `0 < σSq`, and `h k ≠ 0`, `mmseUnnormalizedCombiner` is
nonzero. -/
theorem mmseUnnormalizedCombiner_ne_zero {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq) {k : Fin K}
    (hpk : 0 < p k) (hhk : h k ≠ 0) : mmseUnnormalizedCombiner p h σSq k ≠ 0 := by
  intro hzero
  have hmul := rxAutocorr_mulVec_mmseUnnormalizedCombiner hp h hσ k
  rw [hzero, WithLp.ofLp_zero, Matrix.mulVec_zero] at hmul
  have hcross0 : rxCrosscorr p h k = 0 := WithLp.ofLp_injective 2 hmul.symm
  rw [rxCrosscorr_def, smul_eq_zero] at hcross0
  rcases hcross0 with hsqrt | hh0
  · linarith [Real.sqrt_pos.mpr hpk, Complex.ofReal_eq_zero.mp hsqrt]
  · exact hhk hh0

/-- `mmseCombiner` has unit Euclidean norm whenever `0 < p k`, `∀ m, 0 ≤ p m`, `0 < σSq`, and
`h k ≠ 0`. -/
@[simp]
theorem norm_mmseCombiner {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq) {k : Fin K}
    (hpk : 0 < p k) (hhk : h k ≠ 0) : ‖mmseCombiner p h σSq k‖ = 1 := by
  rw [mmseCombiner_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (mmseUnnormalizedCombiner_ne_zero hp h hσ hpk hhk))]

/-- Mean square error `Re(uᴴ R_{rr} u) - 2 Re(uᴴ R_{rs}) + 1` of linear combiner `u` for user
`k`. -/
def combiningMSE {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ)
    (u : EuclideanSpace ℂ (Fin M_RF)) (k : Fin K) : ℝ :=
  (star u.ofLp ⬝ᵥ (rxAutocorr p h σSq *ᵥ u.ofLp)).re -
    2 * (inner ℂ u (rxCrosscorr p h k)).re + 1

/-- Defining formula for `combiningMSE`. -/
theorem combiningMSE_def {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ)
    (u : EuclideanSpace ℂ (Fin M_RF)) (k : Fin K) :
    combiningMSE p h σSq u k =
      (star u.ofLp ⬝ᵥ (rxAutocorr p h σSq *ᵥ u.ofLp)).re -
        2 * (inner ℂ u (rxCrosscorr p h k)).re + 1 := by rfl

/-- Quadratic expansion equality `combiningMSE p h σSq u k =
∑_{k'≠k} p_{k'} |uᴴ h_{k'}|² + |√p_k uᴴ h_k - 1|² + σ² ‖u‖²` for `0 ≤ p k`. -/
theorem combiningMSE_eq_sum {K M_RF : ℕ} (p : Fin K → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) (σSq : ℝ)
    (u : EuclideanSpace ℂ (Fin M_RF)) {k : Fin K} (hpk : 0 ≤ p k) :
    combiningMSE p h σSq u k =
      ∑ k' ∈ Finset.univ.erase k, p k' * ‖inner ℂ u (h k')‖ ^ 2 +
        ‖((Real.sqrt (p k) : ℝ) : ℂ) * inner ℂ u (h k) - 1‖ ^ 2 + σSq * ‖u‖ ^ 2 := by
  rw [combiningMSE_def, dotProduct_mulVec_rxAutocorr, Complex.ofReal_re]
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun m ↦ p m * ‖inner ℂ u (h m)‖ ^ 2) (Finset.mem_univ k)).symm
  have hcross : inner ℂ u (rxCrosscorr p h k) =
      ((Real.sqrt (p k) : ℝ) : ℂ) * inner ℂ u (h k) := by rw [rxCrosscorr_def, inner_smul_right]
  set z : ℂ := ((Real.sqrt (p k) : ℝ) : ℂ) * inner ℂ u (h k)
  have hnormz : ‖z‖ ^ 2 = p k * ‖inner ℂ u (h k)‖ ^ 2 := by
    dsimp only [z]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hpk]
  have hzre : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * z.re + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hz2 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [hz2]; ring
  rw [hnormz] at hzre; rw [hsplit, hcross, hzre]; ring

/-- Statistical expectation identity for `E[|uᴴ r̃_s - s_k|²]` when symbols `s` have unit variance,
zero pairwise correlation, and are uncorrelated with proper complex Gaussian noise `n ~ CN(0, σ² I)`
on the selected antennas. -/
theorem integral_norm_sq_combining_eq_combiningMSE {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (u : EuclideanSpace ℂ (Fin M_RF)) (k : Fin K)
    (s : Fin K → Ω → ℂ) (n : Ω → Fin M_RF → ℂ)
    (hs_mem : ∀ m, MemLp (s m) 2 P)
    (hs_corr : ∀ m m', ∫ ω, s m ω * star (s m' ω) ∂P = if m = m' then 1 else 0)
    (hn_law : HasLaw n (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) P)
    (hsn : ∀ m j, ∫ ω, s m ω * star (n ω j) ∂P = 0) :
    ∫ ω, ‖inner ℂ u
        (∑ m : Fin K, (((Real.sqrt (p m) : ℝ) : ℂ) * s m ω) • h m + WithLp.toLp 2 (n ω)) -
        s k ω‖ ^ 2 ∂P = combiningMSE p h σSq u k := by
  let c : Fin K → ℂ := fun m ↦ ((Real.sqrt (p m) : ℝ) : ℂ) * inner ℂ u (h m) -
    (if m = k then 1 else 0)
  let un : Ω → ℂ := fun ω ↦ ∑ j : Fin M_RF, star (u j) * n ω j
  let Z : Ω → ℂ := fun ω ↦ ∑ m : Fin K, c m * s m ω + un ω
  have hpoint : ∀ ω,
      inner ℂ u
          (∑ m : Fin K, (((Real.sqrt (p m) : ℝ) : ℂ) * s m ω) • h m + WithLp.toLp 2 (n ω)) -
          s k ω = Z ω := fun ω ↦ by
    rw [inner_add_right, inner_sum]; simp_rw [inner_smul_right]
    have hun : inner ℂ u (WithLp.toLp 2 (n ω)) = un ω := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, un, mul_comm]
    have hsub : s k ω = ∑ m : Fin K, (if m = k then (1 : ℂ) else 0) * s m ω := by simp
    dsimp only [Z]; rw [hun, add_sub_right_comm]
    conv_lhs => rw [hsub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [c]; ring
  simp_rw [hpoint]
  have hn_mem : ∀ j : Fin M_RF, MemLp (fun ω ↦ n ω j) 2 P := fun j ↦ by
    have hlaw_j := memLp_apply_properComplexGaussianMeasure 0 ((σSq : ℂ) • (1 : Matrix _ _ ℂ)) j 2
      (by simp)
    rw [← hn_law.map_eq] at hlaw_j
    exact (memLp_map_measure_iff (Measurable.aestronglyMeasurable (measurable_pi_apply j))
      hn_law.aemeasurable).mp hlaw_j
  have hun_mem : MemLp un 2 P := memLp_finsetSum Finset.univ fun j _ ↦ (hn_mem j).const_mul _
  have hZ_mem : MemLp Z 2 P :=
    (memLp_finsetSum Finset.univ fun m _ ↦ (hs_mem m).const_mul (c m)).add hun_mem
  have hnorm_re : ∀ ω, ‖Z ω‖ ^ 2 = (Z ω * star (Z ω)).re := fun ω ↦ by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hnorm_re]
  rw [← RCLike.re_eq_complex_re,
    integral_re (f := fun ω ↦ Z ω * star (Z ω)) (hZ_mem.integrable_mul hZ_mem.star),
    RCLike.re_eq_complex_re]
  have hss_int : ∀ m m', Integrable (fun ω ↦ s m ω * star (s m' ω)) P :=
    fun m m' ↦ (hs_mem m).integrable_mul (hs_mem m').star
  have hsn_int : ∀ m j, Integrable (fun ω ↦ s m ω * star (n ω j)) P :=
    fun m j ↦ (hs_mem m).integrable_mul (hn_mem j).star
  have hnn_int : ∀ i j, Integrable (fun ω ↦ n ω i * star (n ω j)) P :=
    fun i j ↦ (hn_mem i).integrable_mul (hn_mem j).star
  have hsun_zero : ∀ m, ∫ ω, s m ω * star (un ω) ∂P = 0 := fun m ↦ by
    have hexp : ∀ ω, s m ω * star (un ω) = ∑ j : Fin M_RF, u j * (s m ω * star (n ω j)) :=
      fun ω ↦ by
        simp only [un, star_sum, star_mul', star_star, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]; rw [integral_finsetSum Finset.univ fun j _ ↦ (hsn_int m j).const_mul (u j)]
    simp_rw [integral_const_mul, hsn, mul_zero, Finset.sum_const_zero]
  have huns_zero : ∀ m, ∫ ω, un ω * star (s m ω) ∂P = 0 := fun m ↦ by
    have hcomp := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      ((hs_mem m).integrable_mul hun_mem.star)
    dsimp only [Pi.mul_apply, Pi.star_apply] at hcomp
    rw [hsun_zero m, map_zero] at hcomp
    simpa [mul_comm] using hcomp
  have hnn_cov : ∀ i j, ∫ ω, n ω i * star (n ω j) ∂P = if i = j then (σSq : ℂ) else 0 :=
    fun i j ↦ by
      have hmap := integral_map hn_law.aemeasurable
        (f := fun z : Fin M_RF → ℂ ↦ z i * star (z j)) (by fun_prop)
      rw [hn_law.map_eq] at hmap
      have hcov := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin M_RF → ℂ)
        (smul_one_complex_posSemidef hσ) i j
      simp only [Pi.zero_apply, sub_zero] at hcov
      rw [← hmap, hcov, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> simp
  let T1 : Ω → ℂ := fun ω ↦ ∑ m : Fin K, ∑ m' : Fin K, (c m * star (c m')) * (s m ω * star (s m' ω))
  let T2 : Ω → ℂ := fun ω ↦ ∑ m : Fin K, c m * (s m ω * star (un ω))
  let T3 : Ω → ℂ := fun ω ↦ ∑ m' : Fin K, star (c m') * (un ω * star (s m' ω))
  let T4 : Ω → ℂ := fun ω ↦
    ∑ i : Fin M_RF, ∑ j : Fin M_RF, (star (u i) * u j) * (n ω i * star (n ω j))
  have hZ_expand : ∀ ω, Z ω * star (Z ω) = T1 ω + T2 ω + T3 ω + T4 ω := fun ω ↦ by
    dsimp only [Z, T1, T2, T3, T4, un]; rw [star_add, add_mul, mul_add, mul_add]
    have h1 : (∑ m : Fin K, c m * s m ω) * star (∑ m' : Fin K, c m' * s m' ω) =
        ∑ m : Fin K, ∑ m' : Fin K, (c m * star (c m')) * (s m ω * star (s m' ω)) := by
      rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m' _ ↦ by simp only [star_mul']; ring
    have h2 : (∑ m : Fin K, c m * s m ω) * star (∑ j : Fin M_RF, star (u j) * n ω j) =
        ∑ m : Fin K, c m * (s m ω * star (∑ j : Fin M_RF, star (u j) * n ω j)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    have h3 : (∑ j : Fin M_RF, star (u j) * n ω j) * star (∑ m' : Fin K, c m' * s m' ω) =
        ∑ m' : Fin K, star (c m') * ((∑ j : Fin M_RF, star (u j) * n ω j) * star (s m' ω)) := by
      rw [star_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m' _ ↦ by simp only [star_mul']; ring
    have h4 : (∑ i : Fin M_RF, star (u i) * n ω i) * star (∑ j : Fin M_RF, star (u j) * n ω j) =
        ∑ i : Fin M_RF, ∑ j : Fin M_RF, (star (u i) * u j) * (n ω i * star (n ω j)) := by
      rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [star_mul', star_star]; ring
    rw [h1, h2, h3, h4, ← add_assoc]
  have hT1_int : Integrable T1 P := integrable_finsetSum _ fun m _ ↦
    integrable_finsetSum _ fun m' _ ↦ (hss_int m m').const_mul _
  have hT2_int : Integrable T2 P :=
    integrable_finsetSum _ fun m _ ↦ ((hs_mem m).integrable_mul hun_mem.star).const_mul _
  have hT3_int : Integrable T3 P :=
    integrable_finsetSum _ fun m' _ ↦ (hun_mem.integrable_mul (hs_mem m').star).const_mul _
  have hT4_int : Integrable T4 P := integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hnn_int i j).const_mul _
  simp_rw [hZ_expand]
  rw [integral_add (f := fun ω ↦ T1 ω + T2 ω + T3 ω) ((hT1_int.add hT2_int).add hT3_int) hT4_int,
    integral_add (f := fun ω ↦ T1 ω + T2 ω) (hT1_int.add hT2_int) hT3_int,
    integral_add hT1_int hT2_int]
  have hT1 : ∫ ω, T1 ω ∂P = ∑ m : Fin K, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [T1]
    rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun m' _ ↦ (hss_int m m').const_mul _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum _ fun m' _ ↦ (hss_int m m').const_mul _]
    simp_rw [integral_const_mul, hs_corr]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have hT2 : ∫ ω, T2 ω ∂P = 0 := by
    have hs : ∫ ω, (∑ m : Fin K, c m * (s m ω * star (un ω))) ∂P =
        ∑ m : Fin K, ∫ ω, c m * (s m ω * star (un ω)) ∂P :=
      integral_finsetSum _ fun m _ ↦ ((hs_mem m).integrable_mul hun_mem.star).const_mul _
    exact hs.trans (by simp_rw [integral_const_mul, hsun_zero, mul_zero, Finset.sum_const_zero])
  have hT3 : ∫ ω, T3 ω ∂P = 0 := by
    have hs : ∫ ω, (∑ m' : Fin K, star (c m') * (un ω * star (s m' ω))) ∂P =
        ∑ m' : Fin K, ∫ ω, star (c m') * (un ω * star (s m' ω)) ∂P :=
      integral_finsetSum _ fun m' _ ↦ (hun_mem.integrable_mul (hs_mem m').star).const_mul _
    exact hs.trans (by simp_rw [integral_const_mul, huns_zero, mul_zero, Finset.sum_const_zero])
  have hT4 : ∫ ω, T4 ω ∂P = ((σSq * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [T4]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hnn_int i j).const_mul _]
    have hstep : ∀ i : Fin M_RF,
        ∫ ω, (∑ j : Fin M_RF, (star (u i) * u j) * (n ω i * star (n ω j))) ∂P =
          (σSq : ℂ) * ((‖u i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ (hnn_int i j).const_mul _]
      simp_rw [integral_const_mul, hnn_cov]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      exact mul_comm _ _
    simp_rw [hstep, ← Finset.mul_sum, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq,
      ← Complex.ofReal_mul]
  rw [hT1, hT2, hT3, hT4, add_zero, add_zero, Complex.add_re, Complex.ofReal_re,
    show (∑ m : Fin K, ((‖c m‖ ^ 2 : ℝ) : ℂ)).re = ∑ m : Fin K, ‖c m‖ ^ 2 by
      rw [← Complex.ofReal_sum, Complex.ofReal_re],
    combiningMSE_eq_sum p h σSq u (hp k),
    ← Finset.add_sum_erase Finset.univ (fun m ↦ ‖c m‖ ^ 2) (Finset.mem_univ k)]
  have hck' : ∀ k' ∈ Finset.univ.erase k, ‖c k'‖ ^ 2 = p k' * ‖inner ℂ u (h k')‖ ^ 2 :=
    fun k' hk' ↦ by
      dsimp only [c]; rw [ite_eq_right (Finset.mem_erase.mp hk').1,
        sub_zero, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp k')]
  rw [Finset.sum_congr rfl hck', show ‖c k‖ ^ 2 =
    ‖((Real.sqrt (p k) : ℝ) : ℂ) * inner ℂ u (h k) - 1‖ ^ 2 by dsimp only [c]; simp]; ring

/-- Quadratic error identity for unconstrained MMSE:
`combiningMSE(u) - combiningMSE(u_opt) = (u - u_opt)ᴴ R_{rr} (u - u_opt)`. -/
theorem combiningMSE_sub_mmseUnnormalizedCombiner {K M_RF : ℕ} {p : Fin K → ℝ}
    (hp : ∀ m, 0 ≤ p m) (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq)
    (u : EuclideanSpace ℂ (Fin M_RF)) (k : Fin K) :
    combiningMSE p h σSq u k - combiningMSE p h σSq (mmseUnnormalizedCombiner p h σSq k) k =
      (star (u - mmseUnnormalizedCombiner p h σSq k).ofLp ⬝ᵥ
        (rxAutocorr p h σSq *ᵥ (u - mmseUnnormalizedCombiner p h σSq k).ofLp)).re := by
  let u₀ := mmseUnnormalizedCombiner p h σSq k
  let R := rxAutocorr p h σSq; let b := rxCrosscorr p h k
  have hR := rxAutocorr_isHermitian p h σSq
  have hRu₀ := rxAutocorr_mulVec_mmseUnnormalizedCombiner hp h hσ k
  have hinner_b : ∀ v : EuclideanSpace ℂ (Fin M_RF), star v.ofLp ⬝ᵥ b.ofLp = inner ℂ v b :=
    fun v ↦ by rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hcomm := (hR.star_dotProduct_mulVec_comm u.ofLp u₀.ofLp).symm
  have hquad : star (u - u₀).ofLp ⬝ᵥ (R *ᵥ (u - u₀).ofLp) =
      star u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) - star u.ofLp ⬝ᵥ (R *ᵥ u₀.ofLp) -
        star u₀.ofLp ⬝ᵥ (R *ᵥ u.ofLp) + star u₀.ofLp ⬝ᵥ (R *ᵥ u₀.ofLp) := by
    change star (u.ofLp - u₀.ofLp) ⬝ᵥ (R *ᵥ (u.ofLp - u₀.ofLp)) = _
    rw [star_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]; ring
  rw [hquad, hcomm, hRu₀, hinner_b u, hinner_b u₀]
  have hre_conj : (star (inner ℂ u b)).re = (inner ℂ u b).re := by
    rw [Complex.star_def, Complex.conj_re]
  rw [combiningMSE_def, combiningMSE_def]; simp only [Complex.add_re, Complex.sub_re]
  dsimp only [u₀, R, b]
  rw [hre_conj, rxAutocorr_mulVec_mmseUnnormalizedCombiner hp h hσ k, hinner_b]; ring

/-- Unconstrained MMSE optimality: `R_{rr}⁻¹ R_{rs}` globally minimizes `combiningMSE` over all
combining vectors `u ∈ ℂ^{M_RF}`. -/
theorem unconstrained_mmse_optimal {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq)
    (u : EuclideanSpace ℂ (Fin M_RF)) (k : Fin K) :
    combiningMSE p h σSq (mmseUnnormalizedCombiner p h σSq k) k ≤ combiningMSE p h σSq u k := by
  have hdiff := combiningMSE_sub_mmseUnnormalizedCombiner hp h hσ u k
  have hnonneg : 0 ≤ (star (u - mmseUnnormalizedCombiner p h σSq k).ofLp ⬝ᵥ
      (rxAutocorr p h σSq *ᵥ (u - mmseUnnormalizedCombiner p h σSq k).ofLp)).re :=
    (rxAutocorr_posDef hp h hσ).posSemidef.re_dotProduct_nonneg _
  linarith

/-- Strict uniqueness of the unconstrained MMSE combiner: any `u ≠ R_{rr}⁻¹ R_{rs}` yields
strictly larger MSE. -/
theorem unconstrained_mmse_strict_optimal {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq)
    {u : EuclideanSpace ℂ (Fin M_RF)} (k : Fin K)
    (hne : u ≠ mmseUnnormalizedCombiner p h σSq k) :
    combiningMSE p h σSq (mmseUnnormalizedCombiner p h σSq k) k < combiningMSE p h σSq u k := by
  have hdiff := combiningMSE_sub_mmseUnnormalizedCombiner hp h hσ u k
  have hpos : 0 < (star (u - mmseUnnormalizedCombiner p h σSq k).ofLp ⬝ᵥ
      (rxAutocorr p h σSq *ᵥ (u - mmseUnnormalizedCombiner p h σSq k).ofLp)).re :=
    (rxAutocorr_posDef hp h hσ).re_dotProduct_pos fun h0 ↦
      hne (sub_eq_zero.mp (WithLp.ofLp_injective 2 h0))
  linarith

private lemma posDef_cauchy_schwarz {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosDef) (x y : Fin M → ℂ) :
    ‖star x ⬝ᵥ (A *ᵥ y)‖ ^ 2 ≤ (star x ⬝ᵥ (A *ᵥ x)).re * (star y ⬝ᵥ (A *ᵥ y)).re := by
  by_cases hy : y = 0
  · subst hy; simp
  · let a : ℝ := (star y ⬝ᵥ (A *ᵥ y)).re
    have ha : 0 < a := hA.re_dotProduct_pos hy
    let z : ℂ := star x ⬝ᵥ (A *ᵥ y)
    have hAy : star y ⬝ᵥ (A *ᵥ y) = (a : ℂ) := by
      have hre := hA.isHermitian.star_dotProduct_mulVec_comm y y
      apply Complex.ext
      · rfl
      · have him := congrArg Complex.im hre
        simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢; linarith
    have hcomm : star y ⬝ᵥ (A *ᵥ x) = star z :=
      (hA.isHermitian.star_dotProduct_mulVec_comm x y).symm
    let v : Fin M → ℂ := (a : ℂ) • x - star z • y
    have hv_nonneg : 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re := hA.posSemidef.re_dotProduct_nonneg v
    have hv_eq : star v ⬝ᵥ (A *ᵥ v) =
        (a : ℂ) * ((a : ℂ) * (star x ⬝ᵥ (A *ᵥ x)) - ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp only [v]
      rw [star_sub, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def, star_star, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hz2 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      change (a : ℂ) * ((a : ℂ) * (star x ⬝ᵥ A *ᵥ x)) -
          (a : ℂ) * (z * (star y ⬝ᵥ A *ᵥ x)) -
          (star z * ((a : ℂ) * (star x ⬝ᵥ A *ᵥ y)) - star z * (z * (star y ⬝ᵥ A *ᵥ y))) = _
      rw [hAy, hcomm, hz2]; ring
    rw [hv_eq] at hv_nonneg
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hv_nonneg
    linarith [nonneg_of_mul_nonneg_right hv_nonneg ha]

/-- Unit-sphere SINR optimality of normalized MMSE (`mmseCombiner`): for every `u` on the unit
sphere `‖u‖ = 1`, `sinr p h σSq u k ≤ sinr p h σSq (mmseCombiner p h σSq k) k`. -/
theorem sinr_le_mmseCombiner {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq)
    {u : EuclideanSpace ℂ (Fin M_RF)} (hu : ‖u‖ = 1) (k : Fin K) :
    sinr p h σSq u k ≤ sinr p h σSq (mmseCombiner p h σSq k) k := by
  by_cases hpk0 : p k = 0
  · simp [sinr_def, hpk0]
  have hpk : 0 < p k := lt_of_le_of_ne (hp k) (Ne.symm hpk0)
  by_cases hhk : h k = 0
  · simp [sinr_def, hhk]
  let Rik := covSum (Finset.univ.erase k) p h σSq
  have hRik : Rik.PosDef := covSum_posDef (Finset.univ.erase k) hp h hσ
  let w : EuclideanSpace ℂ (Fin M_RF) := WithLp.toLp 2 ((rxAutocorr p h σSq)⁻¹ *ᵥ (h k).ofLp)
  have hRw : rxAutocorr p h σSq *ᵥ w.ofLp = (h k).ofLp := by
    have hdet : IsUnit (rxAutocorr p h σSq).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (rxAutocorr_isUnit hp h hσ)
    dsimp only [w]
    change rxAutocorr p h σSq *ᵥ ((rxAutocorr p h σSq)⁻¹ *ᵥ (h k).ofLp) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hw0, WithLp.ofLp_zero, Matrix.mulVec_zero] at hRw
    exact hhk (WithLp.ofLp_injective 2 hRw.symm)
  have hR_split : rxAutocorr p h σSq = Rik + ((p k : ℝ) : ℂ) • vecRankOne (h k) := by
    rw [rxAutocorr_def]; dsimp only [Rik, covSum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; abel
  let c : ℂ := 1 - ((p k : ℝ) : ℂ) * inner ℂ (h k) w
  have hRikw : Rik *ᵥ w.ofLp = c • (h k).ofLp := by
    have h1 := hRw
    rw [hR_split, Matrix.add_mulVec, Matrix.smul_mulVec, vecRankOne_mulVec, smul_smul] at h1
    rw [eq_sub_of_add_eq h1, sub_smul, one_smul]
  set Dw : ℝ := (star w.ofLp ⬝ᵥ (Rik *ᵥ w.ofLp)).re
  set Du : ℝ := (star u.ofLp ⬝ᵥ (Rik *ᵥ u.ofLp)).re
  have hDw_pos : 0 < Dw := hRik.re_dotProduct_pos (fun h0 ↦ hw_ne (WithLp.ofLp_injective 2 h0))
  have hDu_pos : 0 < Du := hRik.re_dotProduct_pos (fun h0 ↦ by
    have : u = 0 := WithLp.ofLp_injective 2 h0; rw [this, norm_zero] at hu; norm_num at hu)
  have hinner_eq : ∀ v : EuclideanSpace ℂ (Fin M_RF),
      star v.ofLp ⬝ᵥ (Rik *ᵥ w.ofLp) = c * inner ℂ v (h k) := fun v ↦ by
    rw [hRikw, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have h0 := hinner_eq w; rw [hc0, zero_mul] at h0
    have h0_re : Dw = 0 := by simpa [Dw] using congrArg Complex.re h0
    linarith [hDw_pos, h0_re]
  have hcs := posDef_cauchy_schwarz hRik u.ofLp w.ofLp
  rw [hinner_eq u, norm_mul, mul_pow] at hcs
  have hDw_sq : Dw ^ 2 = ‖c‖ ^ 2 * ‖inner ℂ w (h k)‖ ^ 2 := by
    have hDw_c : star w.ofLp ⬝ᵥ (Rik *ᵥ w.ofLp) = (Dw : ℂ) := by
      dsimp only [Dw, Rik]; rw [dotProduct_mulVec_covSum]; rfl
    have h := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ((hDw_c.symm).trans (hinner_eq w))
    rw [Complex.norm_real, Real.norm_of_nonneg hDw_pos.le, norm_mul, mul_pow] at h
    exact h
  have hkey : ‖inner ℂ u (h k)‖ ^ 2 * Dw ≤ Du * ‖inner ℂ w (h k)‖ ^ 2 := by
    have hmul : ‖c‖ ^ 2 * (‖inner ℂ u (h k)‖ ^ 2 * Dw) ≤
        ‖c‖ ^ 2 * (Du * ‖inner ℂ w (h k)‖ ^ 2) := by
      calc ‖c‖ ^ 2 * (‖inner ℂ u (h k)‖ ^ 2 * Dw)
          = (‖c‖ ^ 2 * ‖inner ℂ u (h k)‖ ^ 2) * Dw := by ring
        _ ≤ (Du * Dw) * Dw := mul_le_mul_of_nonneg_right hcs hDw_pos.le
        _ = Du * Dw ^ 2 := by ring
        _ = ‖c‖ ^ 2 * (Du * ‖inner ℂ w (h k)‖ ^ 2) := by rw [hDw_sq]; ring
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos (norm_pos_iff.mpr hc_ne))
  have hDu_val : Du = ∑ m ∈ Finset.univ.erase k, p m * ‖inner ℂ u (h m)‖ ^ 2 + σSq := by
    dsimp only [Du, Rik]; rw [dotProduct_mulVec_covSum, Complex.ofReal_re, hu, one_pow, mul_one]
  have hDw_val : Dw = ∑ m ∈ Finset.univ.erase k, p m * ‖inner ℂ w (h m)‖ ^ 2 + σSq * ‖w‖ ^ 2 := by
    dsimp only [Dw, Rik]; rw [dotProduct_mulVec_covSum, Complex.ofReal_re]
  set t : ℝ := Real.sqrt (p k) / ‖mmseUnnormalizedCombiner p h σSq k‖
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hpk)
    (norm_pos_iff.mpr (mmseUnnormalizedCombiner_ne_zero hp h hσ hpk hhk))
  have hmmse_eq : mmseCombiner p h σSq k = (t : ℂ) • w := by
    have hunnorm : mmseUnnormalizedCombiner p h σSq k = ((Real.sqrt (p k) : ℝ) : ℂ) • w := by
      ext j; rw [mmseUnnormalizedCombiner_def, rxCrosscorr_def]
      change ((rxAutocorr p h σSq)⁻¹ *ᵥ (((Real.sqrt (p k) : ℝ) : ℂ) • (h k).ofLp)) j =
        (((Real.sqrt (p k) : ℝ) : ℂ) * ((rxAutocorr p h σSq)⁻¹ *ᵥ (h k).ofLp) j)
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [mmseCombiner_def]
    conv_lhs => rhs; rw [hunnorm]
    rw [smul_smul]; dsimp only [t]; push_cast; rw [mul_comm, ← div_eq_mul_inv]
  have hmmse_norm : ‖mmseCombiner p h σSq k‖ = 1 := norm_mmseCombiner hp h hσ hpk hhk
  have hDmmse : (star (mmseCombiner p h σSq k).ofLp ⬝ᵥ
      (Rik *ᵥ (mmseCombiner p h σSq k).ofLp)).re =
      ∑ m ∈ Finset.univ.erase k, p m * ‖inner ℂ (mmseCombiner p h σSq k) (h m)‖ ^ 2 + σSq := by
    dsimp only [Rik]; rw [dotProduct_mulVec_covSum, Complex.ofReal_re, hmmse_norm, one_pow, mul_one]
  have hDmmse_scale : (star (mmseCombiner p h σSq k).ofLp ⬝ᵥ
      (Rik *ᵥ (mmseCombiner p h σSq k).ofLp)).re = t ^ 2 * Dw := by
    rw [hmmse_eq]; dsimp only [Rik]; rw [dotProduct_mulVec_covSum, Complex.ofReal_re]
    have hinner_s : ∀ m : Fin K, ‖inner ℂ ((t : ℂ) • w) (h m)‖ ^ 2 =
        t ^ 2 * ‖inner ℂ w (h m)‖ ^ 2 := fun m ↦ by
      rw [inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, norm_mul,
        mul_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hnorm_s : ‖(t : ℂ) • w‖ ^ 2 = t ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    simp_rw [hinner_s, hnorm_s]
    rw [show (∑ m ∈ Finset.univ.erase k, p m * (t ^ 2 * ‖inner ℂ w (h m)‖ ^ 2)) =
        t ^ 2 * ∑ m ∈ Finset.univ.erase k, p m * ‖inner ℂ w (h m)‖ ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring,
      mul_left_comm σSq, ← mul_add, ← hDw_val]
  have hnum_scale : ‖inner ℂ (mmseCombiner p h σSq k) (h k)‖ ^ 2 =
      t ^ 2 * ‖inner ℂ w (h k)‖ ^ 2 := by
    rw [hmmse_eq, inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  rw [sinr_def, sinr_def, ← hDu_val, ← hDmmse, hDmmse_scale, hnum_scale]
  have hfrac : ‖inner ℂ u (h k)‖ ^ 2 / Du ≤ (t ^ 2 * ‖inner ℂ w (h k)‖ ^ 2) / (t ^ 2 * Dw) := by
    rw [mul_div_mul_left _ _ (sq_pos_of_pos ht_pos).ne']
    exact (div_le_div_iff₀ hDu_pos hDw_pos).mpr (by linarith [hkey])
  calc p k * ‖inner ℂ u (h k)‖ ^ 2 / Du
      = p k * (‖inner ℂ u (h k)‖ ^ 2 / Du) := by ring
    _ ≤ p k * ((t ^ 2 * ‖inner ℂ w (h k)‖ ^ 2) / (t ^ 2 * Dw)) :=
        mul_le_mul_of_nonneg_left hfrac hpk.le
    _ = p k * (t ^ 2 * ‖inner ℂ w (h k)‖ ^ 2) / (t ^ 2 * Dw) := by ring

/-- Unit-sphere achievable rate optimality of normalized MMSE: for every `u` with `‖u‖ = 1`,
`achievableRate p h σSq u k ≤ achievableRate p h σSq (mmseCombiner p h σSq k) k`. -/
theorem achievableRate_le_mmseCombiner {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq)
    {u : EuclideanSpace ℂ (Fin M_RF)} (hu : ‖u‖ = 1) (k : Fin K) :
    achievableRate p h σSq u k ≤ achievableRate p h σSq (mmseCombiner p h σSq k) k :=
  achievableRate_le_of_sinr_le hp h hσ.le (sinr_le_mmseCombiner hp h hσ hu k)

/-- Normalized MMSE outperforms MRC in per-user SINR. -/
theorem sinr_mrcCombiner_le_mmseCombiner {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    sinr p h σSq (mrcCombiner (h k)) k ≤ sinr p h σSq (mmseCombiner p h σSq k) k := by
  by_cases hhk : h k = 0
  · simp [sinr_def, hhk]
  · exact sinr_le_mmseCombiner hp h hσ (norm_mrcCombiner hhk) k

/-- Normalized MMSE outperforms MRC in per-user achievable rate. -/
theorem achievableRate_mrcCombiner_le_mmseCombiner {K M_RF : ℕ} {p : Fin K → ℝ}
    (hp : ∀ m, 0 ≤ p m) (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq)
    (k : Fin K) :
    achievableRate p h σSq (mrcCombiner (h k)) k ≤
      achievableRate p h σSq (mmseCombiner p h σSq k) k :=
  achievableRate_le_of_sinr_le hp h hσ.le (sinr_mrcCombiner_le_mmseCombiner hp h hσ k)

/-- Unit-sphere sum-rate optimality of normalized MMSE across all `K` users. -/
theorem sumRate_le_mmseCombiner {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq)
    {U : Fin K → EuclideanSpace ℂ (Fin M_RF)} (hU : ∀ k, ‖U k‖ = 1) :
    sumRate p h σSq U ≤ sumRate p h σSq (fun k ↦ mmseCombiner p h σSq k) :=
  Finset.sum_le_sum fun k _ ↦ achievableRate_le_mmseCombiner hp h hσ (hU k) k

/-- Normalized MMSE achieves at least the sum-rate of MRC across all `K` users. -/
theorem sumRate_mrcCombiner_le_mmseCombiner {K M_RF : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m)
    (h : Fin K → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq) :
    sumRate p h σSq (fun k ↦ mrcCombiner (h k)) ≤
      sumRate p h σSq (fun k ↦ mmseCombiner p h σSq k) :=
  Finset.sum_le_sum fun k _ ↦ achievableRate_mrcCombiner_le_mmseCombiner hp h hσ k

/-- In the single-user case (`K = 1`), normalized MMSE equals MRC as combining vectors whenever
`0 < p 0`, `0 < σSq`, and `h 0 ≠ 0`. -/
theorem mmseCombiner_finOne_eq_mrcCombiner {M_RF : ℕ} {p : Fin 1 → ℝ} (hp : 0 < p 0)
    (h : Fin 1 → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq) (hh : h 0 ≠ 0) :
    mmseCombiner p h σSq 0 = mrcCombiner (h 0) := by
  have hpall : ∀ m : Fin 1, 0 ≤ p m := fun m ↦ by rw [Fin.eq_zero m]; exact hp.le
  set s : ℝ := p 0 * ‖h 0‖ ^ 2 + σSq
  have hs_pos : 0 < s := add_pos_of_nonneg_of_pos (mul_nonneg hp.le (sq_nonneg _)) hσ
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hRh : rxAutocorr p h σSq *ᵥ (h 0).ofLp = (s : ℂ) • (h 0).ofLp := by
    rw [rxAutocorr_def, Fin.sum_univ_one, Matrix.add_mulVec, Matrix.smul_mulVec,
      vecRankOne_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, inner_self_eq_norm_sq_to_K,
      smul_smul, ← add_smul]
    congr 1; dsimp only [s]; push_cast; rfl
  have hdet : IsUnit (rxAutocorr p h σSq).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (rxAutocorr_isUnit hpall h hσ)
  have hinv_h : (rxAutocorr p h σSq)⁻¹ *ᵥ (h 0).ofLp = ((s : ℂ)⁻¹) • (h 0).ofLp := by
    have hmul := congrArg (fun v ↦ (rxAutocorr p h σSq)⁻¹ *ᵥ v) hRh
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hmul
    have hmul2 := congrArg (fun v ↦ (s : ℂ)⁻¹ • v) hmul
    rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul] at hmul2
    exact hmul2.symm
  have hunnorm : mmseUnnormalizedCombiner p h σSq 0 =
      ((Real.sqrt (p 0) / s : ℝ) : ℂ) • h 0 := by
    ext j; rw [mmseUnnormalizedCombiner_def, rxCrosscorr_def]
    change ((rxAutocorr p h σSq)⁻¹ *ᵥ (((Real.sqrt (p 0) : ℝ) : ℂ) • (h 0).ofLp)) j = _
    rw [Matrix.mulVec_smul, hinv_h]
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
  set α : ℝ := Real.sqrt (p 0) / s
  have hα_pos : 0 < α := div_pos (Real.sqrt_pos.mpr hp) hs_pos
  have hnorm_unnorm : ‖mmseUnnormalizedCombiner p h σSq 0‖ = α * ‖h 0‖ := by
    rw [hunnorm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
  rw [mmseCombiner_def, hnorm_unnorm, hunnorm, smul_smul, mrcCombiner_def]
  congr 1; have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  push_cast; field_simp [hαc]

/-- In the single-user case (`K = 1`), MMSE and MRC achieve identical SINR. -/
theorem sinr_finOne_mmseCombiner_eq_mrcCombiner {M_RF : ℕ} {p : Fin 1 → ℝ} (hp : 0 ≤ p 0)
    (h : Fin 1 → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq) (hh : h 0 ≠ 0) :
    sinr p h σSq (mmseCombiner p h σSq 0) 0 = sinr p h σSq (mrcCombiner (h 0)) 0 := by
  rcases hp.eq_or_lt with hp0 | hpos
  · simp [sinr_finOne, ← hp0]
  · rw [mmseCombiner_finOne_eq_mrcCombiner hpos h hσ hh]

/-- In the single-user case (`K = 1`), MMSE and MRC achieve identical achievable rates. -/
theorem achievableRate_finOne_mmseCombiner_eq_mrcCombiner {M_RF : ℕ} {p : Fin 1 → ℝ}
    (hp : 0 ≤ p 0) (h : Fin 1 → EuclideanSpace ℂ (Fin M_RF)) {σSq : ℝ} (hσ : 0 < σSq)
    (hh : h 0 ≠ 0) :
    achievableRate p h σSq (mmseCombiner p h σSq 0) 0 =
      achievableRate p h σSq (mrcCombiner (h 0)) 0 := by
  rw [achievableRate_def, achievableRate_def, sinr_finOne_mmseCombiner_eq_mrcCombiner hp h hσ hh]

/-! ### 4. Erratum 5: Unit-Sphere MSE Counterexamples -/

/-- Counterexample showing that normalized MMSE `R_{rr}⁻¹ R_{rs} / ‖R_{rr}⁻¹ R_{rs}‖` does not in
general minimize the unit-sphere constrained MSE `combiningMSE p h σSq u k` over `‖u‖ = 1`. -/
theorem not_mmseCombiner_minimizes_unitSphere_mse :
    let p : Fin 2 → ℝ := ![1, 100]
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![!₂[1, 1], !₂[0, 1]]
    let uTest : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
    ‖uTest‖ = 1 ∧ ‖mmseCombiner p h 1 0‖ = 1 ∧
      combiningMSE p h 1 uTest 0 < combiningMSE p h 1 (mmseCombiner p h 1 0) 0 := by
  intro p h uTest
  have hp : ∀ m : Fin 2, 0 ≤ p m := fun m ↦ by fin_cases m <;> norm_num [p]
  have huTest_norm : ‖uTest‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [uTest]
  have hh0 : h 0 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0; simp [h] at this
  have hmmse_norm : ‖mmseCombiner p h 1 0‖ = 1 :=
    norm_mmseCombiner hp h (by norm_num) (by norm_num [p]) hh0
  have hR : rxAutocorr p h 1 = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (2 : ℂ) else 1) else (if j = 0 then 1 else 102) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rxAutocorr_def, Fin.sum_univ_two, p, h, vecRankOne_apply] <;> norm_num
  let Rinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (102 / 203 : ℂ) else -1 / 203)
    else (if j = 0 then -1 / 203 else 2 / 203)
  have hRinv_eq : (rxAutocorr p h 1)⁻¹ = Rinv := Matrix.inv_eq_right_inv (by
    rw [hR]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Rinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hunnorm : mmseUnnormalizedCombiner p h 1 0 = !₂[(101 / 203 : ℂ), 1 / 203] := by
    ext i; rw [mmseUnnormalizedCombiner_def, rxCrosscorr_def, hRinv_eq]
    fin_cases i <;> simp [Rinv, p, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hnorm_unnorm : ‖mmseUnnormalizedCombiner p h 1 0‖ = Real.sqrt 10202 / 203 := by
    have hsq : ‖mmseUnnormalizedCombiner p h 1 0‖ ^ 2 = 10202 / 203 ^ 2 := by
      rw [hunnorm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hmmse_vec : mmseCombiner p h 1 0 =
      !₂[(101 / Real.sqrt 10202 : ℂ), (1 / Real.sqrt 10202 : ℂ)] := by
    ext i; rw [mmseCombiner_def, hnorm_unnorm, hunnorm]
    fin_cases i
    · simp [PiLp.smul_apply, smul_eq_mul]
    · simp [PiLp.smul_apply, smul_eq_mul]; ring
  have hmse_test : combiningMSE p h 1 uTest 0 = 1 := by
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [combiningMSE_eq_sum p h 1 uTest (by norm_num [p]), herase, huTest_norm]
    simp [uTest, p, h, PiLp.inner_apply, Fin.sum_univ_two]
  have hmse_mmse : combiningMSE p h 1 (mmseCombiner p h 1 0) 0 =
      20706 / 10202 - 204 / Real.sqrt 10202 + 1 := by
    rw [combiningMSE_def, dotProduct_mulVec_rxAutocorr, Complex.ofReal_re]
    have hi0 : inner ℂ (mmseCombiner p h 1 0) (h 0) = ((102 / Real.sqrt 10202 : ℝ) : ℂ) := by
      rw [hmmse_vec, PiLp.inner_apply, Fin.sum_univ_two]
      simp [h, map_ofNat, Complex.conj_ofReal]; ring
    have hi1 : inner ℂ (mmseCombiner p h 1 0) (h 1) = ((1 / Real.sqrt 10202 : ℝ) : ℂ) := by
      rw [hmmse_vec, PiLp.inner_apply, Fin.sum_univ_two]; simp [h, Complex.conj_ofReal]
    have hcross : inner ℂ (mmseCombiner p h 1 0) (rxCrosscorr p h 0) =
        ((102 / Real.sqrt 10202 : ℝ) : ℂ) := by
      rw [rxCrosscorr_def, inner_smul_right, hi0]; simp [p]
    have hsq0 : ‖inner ℂ (mmseCombiner p h 1 0) (h 0)‖ ^ 2 = 10404 / 10202 := by
      rw [hi0, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    have hsq1 : ‖inner ℂ (mmseCombiner p h 1 0) (h 1)‖ ^ 2 = 1 / 10202 := by
      rw [hi1, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    rw [Fin.sum_univ_two, hmmse_norm, one_pow, mul_one, hsq0, hsq1, hcross, Complex.ofReal_re]
    dsimp only [p]; norm_num; ring
  have hsqrt_pos : 0 < Real.sqrt 10202 := Real.sqrt_pos.mpr (by norm_num)
  have hstrict : 1 < 20706 / 10202 - 204 / Real.sqrt 10202 + 1 := by
    have hlt_sq : (204 * 10202 : ℝ) ^ 2 < (20706 * Real.sqrt 10202) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlt : 204 * 10202 < 20706 * Real.sqrt 10202 := by
      nlinarith [sq_nonneg (20706 * Real.sqrt 10202 - 204 * 10202)]
    linarith [(div_lt_div_iff₀ hsqrt_pos (by norm_num)).mpr hlt]
  refine ⟨huTest_norm, hmmse_norm, ?_⟩; rw [hmse_test, hmse_mmse]; exact hstrict

/-- Genuine Design 2 ExLens counterexample to unit-sphere MSE optimality of `mmseCombiner`: all
physical ExLens parameters (`0 < lam`, `0 < F`, `0 < F₀`, `0 < Dy`, `2 < N_a`, injective `sel`,
`0 < d_{k,l}`, `φ_{k,l} ∈ (-π/2, π/2)`, `0 < p_k`, `0 < σ²`) hold simultaneously while
`mmseCombiner` fails to minimize `combiningMSE` on the unit sphere. -/
theorem exists_exLens_not_mmseCombiner_minimizes_unitSphere_mse :
    ∃ (design : LensDesign) (lam F Dy : ℝ) (sel : Fin 2 → Fin (discreteNumAntennas Dy lam))
      (L : Fin 2 → ℕ) (g : (k : Fin 2) → Fin (L k) → ℂ) (d φ : (k : Fin 2) → Fin (L k) → ℝ)
      (p : Fin 2 → ℝ) (σSq : ℝ) (uTest : EuclideanSpace ℂ (Fin 2)),
      0 < lam ∧ 0 < F ∧ 0 < Dy ∧ 2 < discreteNumAntennas Dy lam ∧ Function.Injective sel ∧
      (∀ k, 0 < L k) ∧ (∀ k l, 0 < d k l) ∧
      (∀ k l, φ k l ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) ∧
      (∀ k, 0 < p k) ∧ 0 < σSq ∧ ‖uTest‖ = 1 ∧
      let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
        fun k ↦ selectedChannel sel (userChannel design lam F Dy L g d φ k)
      ‖mmseCombiner p h σSq 0‖ = 1 ∧
      combiningMSE p h σSq uTest 0 < combiningMSE p h σSq (mmseCombiner p h σSq 0) 0 := by
  let design : LensDesign := .design2 15
  let lam : ℝ := 1; let F : ℝ := 5; let Dy : ℝ := 9 / 4
  have hN : discreteN Dy lam = 2 := by
    rw [discreteN_def]
    exact (Nat.floor_eq_iff (by norm_num [Dy, lam])).mpr
      ⟨by norm_num [Dy, lam], by norm_num [Dy, lam]⟩
  have hNa : discreteNumAntennas Dy lam = 5 := by rw [discreteNumAntennas_def, hN]
  let idx0 : Fin (discreteNumAntennas Dy lam) := ⟨0, by rw [hNa]; norm_num⟩
  let idx4 : Fin (discreteNumAntennas Dy lam) := ⟨4, by rw [hNa]; norm_num⟩
  let sel : Fin 2 → Fin (discreteNumAntennas Dy lam) := ![idx0, idx4]
  have hsel : Function.Injective sel := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try rfl
    · exfalso; have h04 := congrArg Fin.val hab; norm_num [sel, idx0, idx4] at h04
    · exfalso; have h40 := congrArg Fin.val hab; norm_num [sel, idx0, idx4] at h40
  have hsin_m2 : discreteSinTheta Dy lam (centeredAntennaIndex Dy lam idx0) = -1 := by
    rw [discreteSinTheta_def, centeredAntennaIndex_def, hN]; norm_num [idx0]
  have hsin_p2 : discreteSinTheta Dy lam (centeredAntennaIndex Dy lam idx4) = 1 := by
    rw [discreteSinTheta_def, centeredAntennaIndex_def, hN]; norm_num [idx4]
  let c1 : ℂ := ((Dy * Real.sinc (Real.pi * Dy * 1) : ℝ) : ℂ)
  have hc1_ne : c1 ≠ 0 := by
    have hsin_ne : Real.sin (Real.pi * Dy * 1) ≠ 0 := by
      rw [show Real.pi * Dy * 1 = 2 * Real.pi + Real.pi / 4 by dsimp only [Dy]; ring,
        Real.sin_add]
      simp [Real.sin_pi_div_four]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity)
      (by rw [Real.sinc_of_ne_zero (by positivity)]; exact div_ne_zero hsin_ne (by positivity)))
  let phi1 : ℝ := Real.arcsin (-5 / 9)
  have hphi1_mem : phi1 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by rw [show -Real.pi / 2 = -(Real.pi / 2) by ring]
        exact Real.neg_pi_div_two_lt_arcsin.mpr (by norm_num),
      Real.arcsin_lt_pi_div_two.mpr (by norm_num)⟩
  have hsin_phi1 : Real.sin phi1 = -5 / 9 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcos_phi1 : Real.cos phi1 ^ 2 = 56 / 81 := by
    have := Real.sin_sq_add_cos_sq phi1; rw [hsin_phi1] at this; linarith
  let c2 : ℂ := ((Dy * Real.sinc (Real.pi * Dy * (14 / 9)) : ℝ) : ℂ)
  have hc2_ne : c2 ≠ 0 := by
    have hsin_ne : Real.sin (Real.pi * Dy * (14 / 9)) ≠ 0 := by
      rw [show Real.pi * Dy * (14 / 9) = ((3 : ℕ) : ℝ) * Real.pi + Real.pi / 2 by
        dsimp only [Dy]; ring, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; norm_num
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity)
      (by rw [Real.sinc_of_ne_zero (by positivity)]; exact div_ne_zero hsin_ne (by positivity)))
  let L : Fin 2 → ℕ := fun _ ↦ 1
  let d : (k : Fin 2) → Fin (L k) → ℝ := fun k _ ↦ if k = 0 then 15 / 4 else 70 / 27
  let φ : (k : Fin 2) → Fin (L k) → ℝ := fun k _ ↦ if k = 0 then 0 else phi1
  let g : (k : Fin 2) → Fin (L k) → ℂ := fun k _ ↦ if k = 0 then c1⁻¹ else c2⁻¹
  let p : Fin 2 → ℝ := ![1, 100]; let σSq : ℝ := 1
  let uTest : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
  have ha0_0 : arrayResponseEntry design lam F Dy (d 0 (0 : Fin 1))
      (φ 0 (0 : Fin 1)) (centeredAntennaIndex Dy lam idx0) = c1 := by
    rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, hsin_m2,
      show alphaParamOfSin design lam F (-1) (d 0 (0 : Fin 1))
        (φ 0 (0 : Fin 1)) = 0 by
        rw [alphaParamOfSin_def, lensCurvatureParam_design2]; dsimp only [d, φ, lam, F]; simp; ring,
      show betaParamOfSin lam (-1) (φ 0 (0 : Fin 1)) = -1 by
        rw [betaParamOfSin_def]; dsimp only [φ, lam]; simp, jaClosed_zero]
    dsimp only [c1]; congr 2
    rw [show Real.pi * Dy * (-1) = -(Real.pi * Dy * 1) by ring, Real.sinc_neg]
  have ha0_1 : arrayResponseEntry design lam F Dy (d 0 (0 : Fin 1))
      (φ 0 (0 : Fin 1)) (centeredAntennaIndex Dy lam idx4) = c1 := by
    rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, hsin_p2,
      show alphaParamOfSin design lam F 1 (d 0 (0 : Fin 1))
        (φ 0 (0 : Fin 1)) = 0 by
        rw [alphaParamOfSin_def, lensCurvatureParam_design2]; dsimp only [d, φ, lam, F]; simp; ring,
      show betaParamOfSin lam 1 (φ 0 (0 : Fin 1)) = 1 by
        rw [betaParamOfSin_def]; dsimp only [φ, lam]; simp, jaClosed_zero]
  have ha1_0 : arrayResponseEntry design lam F Dy (d 1 (0 : Fin 1))
      (φ 1 (0 : Fin 1)) (centeredAntennaIndex Dy lam idx0) = 0 := by
    rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, hsin_m2,
      show alphaParamOfSin design lam F (-1) (d 1 (0 : Fin 1))
        (φ 1 (0 : Fin 1)) = 0 by
        rw [alphaParamOfSin_def, lensCurvatureParam_design2]
        dsimp only [d, φ, lam, F]; simp [hcos_phi1]; ring,
      show betaParamOfSin lam (-1) (φ 1 (0 : Fin 1)) = -4 / 9 by
        rw [betaParamOfSin_def]; dsimp only [φ, lam]; simp [hsin_phi1]; norm_num,
      jaClosed_zero, show Real.pi * Dy * (-4 / 9) = -Real.pi by dsimp only [Dy]; ring,
      Real.sinc_neg, Real.sinc_pi, mul_zero, Complex.ofReal_zero]
  have ha1_1 : arrayResponseEntry design lam F Dy (d 1 (0 : Fin 1))
      (φ 1 (0 : Fin 1)) (centeredAntennaIndex Dy lam idx4) = c2 := by
    rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, hsin_p2,
      show alphaParamOfSin design lam F 1 (d 1 (0 : Fin 1))
        (φ 1 (0 : Fin 1)) = 0 by
        rw [alphaParamOfSin_def, lensCurvatureParam_design2]
        dsimp only [d, φ, lam, F]; simp [hcos_phi1]; ring,
      show betaParamOfSin lam 1 (φ 1 (0 : Fin 1)) = 14 / 9 by
        rw [betaParamOfSin_def]; dsimp only [φ, lam]; simp [hsin_phi1]; norm_num, jaClosed_zero]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hh_eq : (fun k ↦ selectedChannel sel (userChannel design lam F Dy L g d φ k)) =
      ![!₂[1, 1], !₂[0, 1]] := by
    ext k j
    rcases hfin2 k with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;>
      simp only [selectedChannel_apply, userChannel_apply, L, Fin.sum_univ_one]
    · rw [show sel 0 = idx0 from rfl, ha0_0]; simp [g, inv_mul_cancel₀ hc1_ne]
    · rw [show sel 1 = idx4 from rfl, ha0_1]; simp [g, inv_mul_cancel₀ hc1_ne]
    · rw [show sel 0 = idx0 from rfl, ha1_0]; simp
    · rw [show sel 1 = idx4 from rfl, ha1_1]; simp [g, inv_mul_cancel₀ hc2_ne]
  obtain ⟨hu_norm, hmmse_norm, hmse_lt⟩ := not_mmseCombiner_minimizes_unitSphere_mse
  refine ⟨design, lam, F, Dy, sel, L, g, d, φ, p, σSq, uTest, by norm_num [lam], by norm_num [F],
    by norm_num [Dy], by rw [hNa]; norm_num, hsel, fun _ ↦ zero_lt_one,
    fun k _ ↦ by fin_cases k <;> norm_num [d],
    fun k _ ↦ by
      rcases hfin2 k with rfl | rfl
      · dsimp only [φ]; rw [ite_eq_left rfl]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · dsimp only [φ]; rw [ite_eq_right one_ne_zero]; exact hphi1_mem,
    fun k ↦ by fin_cases k <;> norm_num [p], by norm_num [σSq], hu_norm, ?_⟩
  dsimp only; rw [hh_eq]; exact ⟨hmmse_norm, hmse_lt⟩

/-! ### 5. Benchmark ULA Model and Far-Field Convergence -/

/-- Distance `d_n = √(d² + n² (λ/2)² - 2 n d (λ/2) sin φ)` from source `(d, φ)` to the `n`-th ULA
element along the `y`-axis with half-wavelength spacing `Δd = λ / 2`. -/
def ulaDistance (lam d φ : ℝ) (n : ℤ) : ℝ :=
  Real.sqrt (d ^ 2 + (n : ℝ) ^ 2 * (lam / 2) ^ 2 - 2 * (n : ℝ) * d * (lam / 2) * Real.sin φ)

/-- Defining formula for `ulaDistance`. -/
theorem ulaDistance_def (lam d φ : ℝ) (n : ℤ) : ulaDistance lam d φ n = Real.sqrt
    (d ^ 2 + (n : ℝ) ^ 2 * (lam / 2) ^ 2 - 2 * (n : ℝ) * d * (lam / 2) * Real.sin φ) := by rfl

/-- Geometric identity: `ulaDistance lam d φ n` equals the 2D Euclidean distance between
`sourcePoint d φ` and `lensPoint (n * (λ / 2))`. -/
theorem ulaDistance_eq_norm (lam d φ : ℝ) (n : ℤ) :
    ulaDistance lam d φ n = ‖sourcePoint d φ - lensPoint ((n : ℝ) * (lam / 2))‖ := by
  rw [norm_sourcePoint_sub_lensPoint, ulaDistance_def]; congr 1; ring

/-- At the center element `n = 0` and `0 ≤ d`, `ulaDistance lam d φ 0 = d`. -/
@[simp, grind =]
theorem ulaDistance_zero (lam : ℝ) {d : ℝ} (hd : 0 ≤ d) (φ : ℝ) :
    ulaDistance lam d φ 0 = d := by rw [ulaDistance_def]; simp [Real.sqrt_sq hd]

/-- Entry `a_n(d, φ) = (d / d_n) exp(-i k₀ (d_n - d))` of the spherical-wave ULA array response. -/
def ulaArrayResponseEntry (lam d φ : ℝ) (n : ℤ) : ℂ :=
  ((d / ulaDistance lam d φ n : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((waveNumber lam * (ulaDistance lam d φ n - d) : ℝ) : ℂ))

/-- Defining formula for `ulaArrayResponseEntry`. -/
theorem ulaArrayResponseEntry_def (lam d φ : ℝ) (n : ℤ) : ulaArrayResponseEntry lam d φ n =
    ((d / ulaDistance lam d φ n : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((waveNumber lam * (ulaDistance lam d φ n - d) : ℝ) : ℂ)) := by
  rfl

/-- At the center element `n = 0` and `0 < d`, `ulaArrayResponseEntry lam d φ 0 = 1`. -/
@[simp, grind =]
theorem ulaArrayResponseEntry_zero (lam : ℝ) {d : ℝ} (hd : 0 < d) (φ : ℝ) :
    ulaArrayResponseEntry lam d φ 0 = 1 := by
  rw [ulaArrayResponseEntry_def, ulaDistance_zero lam hd.le φ, div_self hd.ne', sub_self,
    mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]

/-- Spherical-wave ULA array response vector `a(d, φ) ∈ EuclideanSpace ℂ (Fin N_a)` with
`N_a = 2 ⌊D_y / λ⌋ + 1`. -/
def ulaArrayResponseVec (lam Dy d φ : ℝ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) :=
  WithLp.toLp 2 fun k ↦ ulaArrayResponseEntry lam d φ (centeredAntennaIndex Dy lam k)

/-- Defining formula for `ulaArrayResponseVec`. -/
theorem ulaArrayResponseVec_def (lam Dy d φ : ℝ) : ulaArrayResponseVec lam Dy d φ =
    WithLp.toLp 2 fun k ↦ ulaArrayResponseEntry lam d φ (centeredAntennaIndex Dy lam k) := by
  rfl

/-- Entrywise evaluation of `ulaArrayResponseVec`. -/
@[simp, grind =]
theorem ulaArrayResponseVec_apply (lam Dy d φ : ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    ulaArrayResponseVec lam Dy d φ k =
      ulaArrayResponseEntry lam d φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Far-field plane-wave ULA array response entry `exp(i π n sin φ)` for half-wavelength
spacing `Δd = λ / 2`. -/
def ulaFarFieldEntry (φ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((Real.pi * (n : ℝ) * Real.sin φ : ℝ) : ℂ))

/-- Defining formula for `ulaFarFieldEntry`. -/
theorem ulaFarFieldEntry_def (φ : ℝ) (n : ℤ) : ulaFarFieldEntry φ n =
    Complex.exp (Complex.I * ((Real.pi * (n : ℝ) * Real.sin φ : ℝ) : ℂ)) := by rfl

/-- At the center element `n = 0`, `ulaFarFieldEntry φ 0 = 1`. -/
@[simp, grind =]
theorem ulaFarFieldEntry_zero (φ : ℝ) : ulaFarFieldEntry φ 0 = 1 := by
  simp [ulaFarFieldEntry_def]

/-- Far-field plane-wave ULA array response vector in `EuclideanSpace ℂ (Fin N_a)`. -/
def ulaFarFieldVec (lam Dy φ : ℝ) : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) :=
  WithLp.toLp 2 fun k ↦ ulaFarFieldEntry φ (centeredAntennaIndex Dy lam k)

/-- Defining formula for `ulaFarFieldVec`. -/
theorem ulaFarFieldVec_def (lam Dy φ : ℝ) : ulaFarFieldVec lam Dy φ =
    WithLp.toLp 2 fun k ↦ ulaFarFieldEntry φ (centeredAntennaIndex Dy lam k) := by rfl

/-- Entrywise evaluation of `ulaFarFieldVec`. -/
@[simp, grind =]
theorem ulaFarFieldVec_apply (lam Dy φ : ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    ulaFarFieldVec lam Dy φ k = ulaFarFieldEntry φ (centeredAntennaIndex Dy lam k) := by rfl

private lemma ulaDistance_radicand_nonneg (lam d φ : ℝ) (n : ℤ) :
    0 ≤ d ^ 2 + (n : ℝ) ^ 2 * (lam / 2) ^ 2 - 2 * (n : ℝ) * d * (lam / 2) * Real.sin φ := by
  have htrig := Real.sin_sq_add_cos_sq φ
  have hid : d ^ 2 + (n : ℝ) ^ 2 * (lam / 2) ^ 2 - 2 * (n : ℝ) * d * (lam / 2) * Real.sin φ =
      (d - (n : ℝ) * (lam / 2) * Real.sin φ) ^ 2 + ((n : ℝ) * (lam / 2) * Real.cos φ) ^ 2 := by
    linear_combination -(((n : ℝ) * (lam / 2)) ^ 2 * htrig)
  rw [hid]; positivity

private lemma tendsto_ulaDistance_div (lam φ : ℝ) (n : ℤ) :
    Tendsto (fun d ↦ ulaDistance lam d φ n / d) atTop (𝓝 1) := by
  let y : ℝ := (n : ℝ) * (lam / 2)
  have hf : Tendsto (fun d ↦ Real.sqrt (1 + y ^ 2 / d ^ 2 - 2 * y * Real.sin φ / d))
      atTop (𝓝 1) := by
    have h2 : Tendsto (fun d : ℝ ↦ y ^ 2 / d ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    have h3 : Tendsto (fun d : ℝ ↦ 2 * y * Real.sin φ / d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hrad : Tendsto (fun d : ℝ ↦ 1 + y ^ 2 / d ^ 2 - 2 * y * Real.sin φ / d) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add h2).sub h3
    simpa [Real.sqrt_one] using hrad.sqrt
  refine hf.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hsq : d ^ 2 + (n : ℝ) ^ 2 * (lam / 2) ^ 2 - 2 * (n : ℝ) * d * (lam / 2) * Real.sin φ =
      d ^ 2 * (1 + y ^ 2 / d ^ 2 - 2 * y * Real.sin φ / d) := by
    dsimp only [y]; field_simp [hd.ne']
  rw [ulaDistance_def, hsq, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le,
    mul_div_cancel_left₀ _ hd.ne']

/-- Far-field amplitude ratio convergence `d / d_n → 1` as `d → ∞`. -/
theorem tendsto_div_ulaDistance (lam φ : ℝ) (n : ℤ) :
    Tendsto (fun d ↦ d / ulaDistance lam d φ n) atTop (𝓝 1) := by
  have hinv := (tendsto_ulaDistance_div lam φ n).inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  rw [inv_one] at hinv
  refine hinv.congr' ?_; filter_upwards [eventually_gt_atTop 0] with d _; rw [inv_div]

/-- Far-field path-difference convergence `d_n - d → -n (λ / 2) sin φ` as `d → ∞`. -/
theorem tendsto_ulaDistance_sub (lam φ : ℝ) (n : ℤ) :
    Tendsto (fun d ↦ ulaDistance lam d φ n - d) atTop
      (𝓝 (-(n : ℝ) * (lam / 2) * Real.sin φ)) := by
  let y : ℝ := (n : ℝ) * (lam / 2)
  let g : ℝ → ℝ := fun d ↦ (y ^ 2 / d - 2 * y * Real.sin φ) / (ulaDistance lam d φ n / d + 1)
  have hg : Tendsto g atTop (𝓝 (-(n : ℝ) * (lam / 2) * Real.sin φ)) := by
    have hnum : Tendsto (fun d : ℝ ↦ y ^ 2 / d - 2 * y * Real.sin φ) atTop
        (𝓝 (0 - 2 * y * Real.sin φ)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).sub tendsto_const_nhds
    have hden : Tendsto (fun d : ℝ ↦ ulaDistance lam d φ n / d + 1) atTop (𝓝 (1 + 1)) :=
      (tendsto_ulaDistance_div lam φ n).add tendsto_const_nhds
    have hdiv := hnum.div hden (by norm_num : (1 + 1 : ℝ) ≠ 0)
    rw [show (0 - 2 * y * Real.sin φ) / (1 + 1) = -(n : ℝ) * (lam / 2) * Real.sin φ by
      dsimp only [y]; ring] at hdiv
    exact hdiv
  refine hg.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hsum_pos : 0 < ulaDistance lam d φ n + d := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hd
  have hdiff_sq : (ulaDistance lam d φ n - d) * (ulaDistance lam d φ n + d) =
      y ^ 2 - 2 * d * y * Real.sin φ := by
    have hsq := Real.sq_sqrt (ulaDistance_radicand_nonneg lam d φ n)
    calc (ulaDistance lam d φ n - d) * (ulaDistance lam d φ n + d)
        = ulaDistance lam d φ n ^ 2 - d ^ 2 := by ring
      _ = y ^ 2 - 2 * d * y * Real.sin φ := by rw [ulaDistance_def, hsq]; dsimp only [y]; ring
  rw [eq_div_of_mul_eq hsum_pos.ne' hdiff_sq]; dsimp only [g]; field_simp [hd.ne', hsum_pos.ne']

/-- Entrywise far-field convergence of the spherical-wave ULA array response as `d → ∞` whenever
`λ ≠ 0`. -/
theorem tendsto_ulaArrayResponseEntry {lam : ℝ} (hlam : lam ≠ 0) (φ : ℝ) (n : ℤ) :
    Tendsto (fun d ↦ ulaArrayResponseEntry lam d φ n) atTop (𝓝 (ulaFarFieldEntry φ n)) := by
  have hamp : Tendsto (fun d ↦ ((d / ulaDistance lam d φ n : ℝ) : ℂ)) atTop (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto 1).comp (tendsto_div_ulaDistance lam φ n)
  have hphase_r : Tendsto (fun d ↦ waveNumber lam * (ulaDistance lam d φ n - d)) atTop
      (𝓝 (waveNumber lam * (-(n : ℝ) * (lam / 2) * Real.sin φ))) :=
    tendsto_const_nhds.mul (tendsto_ulaDistance_sub lam φ n)
  have hlim : -Complex.I * ((waveNumber lam * (-(n : ℝ) * (lam / 2) * Real.sin φ) : ℝ) : ℂ) =
      Complex.I * ((Real.pi * (n : ℝ) * Real.sin φ : ℝ) : ℂ) := by
    rw [waveNumber_def]; push_cast; field_simp [hlam]
  have hphase_c : Tendsto
      (fun d ↦ -Complex.I * ((waveNumber lam * (ulaDistance lam d φ n - d) : ℝ) : ℂ)) atTop
      (𝓝 (Complex.I * ((Real.pi * (n : ℝ) * Real.sin φ : ℝ) : ℂ))) := by
    rw [← hlim]
    exact (tendsto_const_nhds (x := -Complex.I)).mul
      ((Complex.continuous_ofReal.tendsto _).comp hphase_r)
  have hexp : Tendsto
      (fun d ↦ Complex.exp (-Complex.I * ((waveNumber lam * (ulaDistance lam d φ n - d) : ℝ) : ℂ)))
      atTop (𝓝 (ulaFarFieldEntry φ n)) := by
    rw [ulaFarFieldEntry_def]; exact (Complex.continuous_exp.tendsto _).comp hphase_c
  simpa [ulaArrayResponseEntry_def] using hamp.mul hexp

/-- Vector-valued far-field convergence of the spherical-wave ULA array response in
`EuclideanSpace ℂ (Fin N_a)` as `d → ∞` whenever `λ ≠ 0`. -/
theorem tendsto_ulaArrayResponseVec {lam : ℝ} (hlam : lam ≠ 0) (Dy φ : ℝ) :
    Tendsto (fun d ↦ ulaArrayResponseVec lam Dy d φ) atTop (𝓝 (ulaFarFieldVec lam Dy φ)) := by
  have hcoord : Tendsto (fun d (k : Fin (discreteNumAntennas Dy lam)) ↦
      ulaArrayResponseEntry lam d φ (centeredAntennaIndex Dy lam k)) atTop
      (𝓝 (fun k : Fin (discreteNumAntennas Dy lam) ↦
        ulaFarFieldEntry φ (centeredAntennaIndex Dy lam k))) :=
    tendsto_pi_nhds.mpr fun k ↦ tendsto_ulaArrayResponseEntry hlam φ (centeredAntennaIndex Dy lam k)
  exact ((EuclideanSpace.equiv (Fin (discreteNumAntennas Dy lam)) ℂ).symm.continuous.tendsto _).comp
    hcoord

end Papers.arxiv_2012_11161

end
