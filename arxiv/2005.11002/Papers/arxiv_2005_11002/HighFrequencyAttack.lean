module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mutaz Melhem, Christiana Chamon, Shahriar
   Ferdous, Laszlo B. Kish, "AC Loop Current Attacks Against The KLJN Secure Key Exchange
   Scheme", arXiv:2005.11002, https://arxiv.org/abs/2005.11002, DOI:
   https://doi.org/10.1142/S0219477521500504. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_11002.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Frequency Spectral-Domain AC Loop Current Attack (Sections 3.2 and 4.3)

Formalizes the high-frequency spectral-domain attack of Melhem, Chamon, Ferdous, and Kish
(`arXiv:2005.11002`, Sections 3.2 and 4.3, Equations (12)–(15)) using the unitary Discrete
Fourier Transform `unitaryDFT`:

- **DFT & Parseval scaling**: unitarity `(unitaryDFT N)ᴴ * unitaryDFT N = 1`, linearity of
  `dftCoeff`, exact Parseval identity `∑ k, |Û(k)|² = ∑ n, U(n)²`, and full-band spectral average
  scaling with the time-domain mean-square voltage (`paper.md:167`).
- **Noise background spectrum (`paper.md:153`)**: for i.i.d. zero-mean Gaussian wire noise
  `N(0, σ_u²)`, the expected power spectrum `E[|N̂(k)|²] = σ_u²` is flat across frequency bins
  and identical in the `LH` and `HL` states.
- **Unbiasedness of Equation (13)**: on every nonempty frequency band `W ⊆ Fin N`, subtracting the
  exact noise background yields an unbiased estimator of `⟨|AC_i(f)|²⟩_W`.
- **Equation (12) threshold separation and ratio**: for `0 < R_L < R_H` and positive AC spectral
  power, `⟨|AC_HL|²⟩_W < ⟨|AC_th|²⟩_W < ⟨|AC_LH|²⟩_W` with ratio `(R_H / R_L)²` (`= 100` for
  `R_L = 1 kΩ, R_H = 10 kΩ`) and exact symmetric margin `κ · ⟨|U_AAC|²⟩_W`.
- **Formalization Note (`paper.md:37`)**: under `R_H < R_L`, Equations (14)–(15) are inverted.
- **Closed-form variance & low-noise vulnerability (`paper.md:215–216`)**: exact variance
  `(4 α² σ² E_AAC + 2 σ⁴) / N` of the full-band Equation (13) estimator, Chebyshev error bound,
  convergence `p_HF(T_eff) → 1` as `T_eff → 0⁺`, and discrete sinusoidal witness showing that
  zero-mean high-frequency tones (where the low-frequency attack fails identically) still yield
  `p_HF → 1` as `T_eff → 0⁺`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Complex Matrix
open scoped Topology NNReal BigOperators

namespace Papers.arxiv_2005_11002

/-! ### Section 1: Unitary DFT, Power Spectrum, and Attack Definitions (Equations (12)–(15)) -/

/-- The unitary `N × N` Discrete Fourier Transform matrix over `ℂ` with entries
`(√N)⁻¹ exp(-2π i · k · j / N)`. -/
def unitaryDFT (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k j ↦
    ((Real.sqrt N : ℂ)⁻¹) *
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ))

lemma unitaryDFT_apply (N : ℕ) (k j : Fin N) :
    unitaryDFT N k j =
      ((Real.sqrt N : ℂ)⁻¹) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) := by
  unfold unitaryDFT; rfl

private lemma sum_exp_fin_eq_ite {N : ℕ} [NeZero N] (m : ℤ) :
    ∑ r : Fin N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with hm
  · obtain ⟨q, rfl⟩ := hm
    have h1 (r : Fin N) :
        Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (q : ℂ)) * (r : ℂ) / (N : ℂ)) = 1 := by
      have harg : 2 * Real.pi * Complex.I * ((N : ℂ) * (q : ℂ)) * (r : ℂ) / (N : ℂ) =
          ((q * (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hNne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [h1]
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
    have hz_pow (r : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (N : ℂ)) = z ^ r := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hz_ne_one : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmq : (m : ℂ) / (N : ℂ) = (q : ℂ) :=
        mul_left_cancel₀ h2piI <| by linear_combination hq
      exact hm ⟨q, by
        exact_mod_cast (show (m : ℂ) = (N : ℂ) * (q : ℂ) by rw [← hmq]; field_simp [hNne])⟩
    have hzN : z ^ N = 1 := by
      rw [← hz_pow N]
      have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (N : ℂ) / (N : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hNne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [show ∑ r : Fin N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / (N : ℂ)) =
        ∑ r ∈ Finset.range N, z ^ r by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun r _ ↦ hz_pow r.1,
      geom_sum_eq hz_ne_one, hzN, sub_self, zero_div]

/-- Unitarity of the normalized DFT matrix: `(unitaryDFT N)ᴴ * unitaryDFT N = 1` for `N ≠ 0`. -/
theorem unitaryDFT_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (unitaryDFT N)ᴴ * unitaryDFT N = 1 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt_sq : ((Real.sqrt N : ℂ)⁻¹) * ((Real.sqrt N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
      Complex.ofReal_natCast]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (r : Fin N) :
      (unitaryDFT N)ᴴ i r * unitaryDFT N r j = (N : ℂ)⁻¹ * Complex.exp
        (2 * Real.pi * Complex.I * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (r : ℂ) / (N : ℂ)) := by
    simp only [Matrix.conjTranspose_apply, unitaryDFT_apply, RCLike.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-2 * Real.pi * Complex.I * (r : ℂ) * (i : ℂ) / (N : ℂ)) =
        2 * Real.pi * Complex.I * (r : ℂ) * (i : ℂ) / (N : ℂ) := by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [hconj, mul_mul_mul_comm, hsqrt_sq, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_fin_eq_ite]
  have hdvd : (N : ℤ) ∣ ((i : ℤ) - (j : ℤ)) ↔ i = j :=
    ⟨fun ⟨q, hq⟩ ↦ Fin.ext <| by
      have hq0 : q = 0 := by nlinarith [Int.ofNat_lt.mpr i.2, Int.ofNat_lt.mpr j.2]
      rw [hq0, mul_zero] at hq; omega, fun h ↦ by subst h; simp⟩
  by_cases hij : i = j <;> simp [hdvd, hij, hNne]

/-- Unitary Discrete Fourier Transform coefficient `k` of a real-valued `N`-sample signal `x`. -/
def dftCoeff (N : ℕ) (x : Fin N → ℝ) (k : Fin N) : ℂ :=
  ((unitaryDFT N).mulVec fun j ↦ (x j : ℂ)) k

/-- Discrete power spectrum `|X̂(k)|²` at frequency bin `k`. -/
def powerSpectrum (N : ℕ) (x : Fin N → ℝ) (k : Fin N) : ℝ :=
  ‖dftCoeff N x k‖ ^ 2

/-- Spectral average `⟨S(f)⟩_W = (1 / |W|) ∑_{k ∈ W} S(k)` over a finite frequency band `W`. -/
def spectralAvg {N : ℕ} (W : Finset (Fin N)) (S : Fin N → ℝ) : ℝ :=
  (1 / (W.card : ℝ)) * ∑ k ∈ W, S k

/-- Time-domain mean-square power `(1 / N) ∑_{n} x(n)²` of an `N`-sample waveform. -/
def meanSquarePower {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, (x n) ^ 2

/-- Simulated AC spectral average `⟨|AC_{s,cfg}(f)|²⟩_W` in resistor state `cfg`
(Section 3.2(i)(c)). -/
def acSpectralPower (p : KLJNParams) (cfg : ResistorPair) {N : ℕ}
    (W : Finset (Fin N)) (uAAC : Fin N → ℝ) : ℝ :=
  spectralAvg W (powerSpectrum N fun n ↦ p.wireACVoltage cfg (uAAC n))

/-- High-frequency AC threshold `⟨|AC_th(f)|²⟩_W = (⟨|AC_{s,LH}|²⟩_W + ⟨|AC_{s,HL}|²⟩_W) / 2`
(Equation (12)). -/
def acThreshold (p : KLJNParams) {N : ℕ} (W : Finset (Fin N)) (uAAC : Fin N → ℝ) : ℝ :=
  (acSpectralPower p .LH W uAAC + acSpectralPower p .HL W uAAC) / 2

/-- Background-subtracted AC spectral estimator `⟨|U_i(f)|² - ⟨|N_s(f)|²⟩_M⟩_W` (Equation (13)). -/
def estimatedACPower {N : ℕ} (W : Finset (Fin N)) (noiseBg : Fin N → ℝ) (u : Fin N → ℝ) : ℝ :=
  spectralAvg W fun k ↦ powerSpectrum N u k - noiseBg k

/-- Eve's high-frequency guessing rule comparing `⟨|AC_i(f)|²⟩_W` against `⟨|AC_th(f)|²⟩_W`
(Equations (14) and (15)). -/
def highFreqGuess (acEst acTh : ℝ) : EveGuess :=
  if acTh < acEst then .lh
  else if acEst < acTh then .hl
  else .undetermined

/-- Event that Eve's high-frequency spectral decision matches the true secure state `cfg`. -/
def highFreqCorrectEvent {N : ℕ} (W : Finset (Fin N)) (noiseBg : Fin N → ℝ)
    (acTh : ℝ) (cfg : ResistorPair) : Set (Fin N → ℝ) :=
  {u | highFreqGuess (estimatedACPower W noiseBg u) acTh = EveGuess.ofSecure cfg}

/-- Eve's overall correct-guessing probability under the high-frequency attack across equiprobable
secure states `LH` and `HL`, using the exact noise background `σ_u²` and Equation (12) threshold. -/
def highFreqCorrectProb (p : KLJNParams) {N : ℕ} (W : Finset (Fin N)) (uAAC : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p.wireSampleMeasure .LH uAAC).real
      (highFreqCorrectEvent W (fun _ ↦ p.wireNoiseVar .LH) (acThreshold p W uAAC) .LH) +
    (1 / 2 : ℝ) * (p.wireSampleMeasure .HL uAAC).real
      (highFreqCorrectEvent W (fun _ ↦ p.wireNoiseVar .HL) (acThreshold p W uAAC) .HL)

lemma highFreqGuess_eq_lh_iff (acEst acTh : ℝ) :
    highFreqGuess acEst acTh = .lh ↔ acTh < acEst := by
  unfold highFreqGuess
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · constructor <;> intro h
    · cases h
    · exact absurd h h1
  · constructor <;> intro h
    · cases h
    · exact absurd h h1

lemma highFreqGuess_eq_hl_iff (acEst acTh : ℝ) :
    highFreqGuess acEst acTh = .hl ↔ acEst < acTh := by
  unfold highFreqGuess
  split_ifs with h1 h2
  · constructor <;> intro h
    · cases h
    · linarith
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · constructor <;> intro h
    · cases h
    · exact absurd h h2

lemma meanSquarePower_eq {N : ℕ} (x : Fin N → ℝ) :
    meanSquarePower x = (1 / (N : ℝ)) * ∑ n : Fin N, (x n) ^ 2 := by
  unfold meanSquarePower; rfl

lemma mem_highFreqCorrectEvent_iff {N : ℕ} (W : Finset (Fin N)) (noiseBg : Fin N → ℝ)
    (acTh : ℝ) (cfg : ResistorPair) (u : Fin N → ℝ) :
    u ∈ highFreqCorrectEvent W noiseBg acTh cfg ↔
      highFreqGuess (estimatedACPower W noiseBg u) acTh = EveGuess.ofSecure cfg := by
  unfold highFreqCorrectEvent; rfl

lemma highFreqCorrectProb_eq (p : KLJNParams) {N : ℕ} (W : Finset (Fin N)) (uAAC : Fin N → ℝ) :
    highFreqCorrectProb p W uAAC =
      (1 / 2 : ℝ) * (p.wireSampleMeasure .LH uAAC).real
          (highFreqCorrectEvent W (fun _ ↦ p.wireNoiseVar .LH) (acThreshold p W uAAC) .LH) +
        (1 / 2 : ℝ) * (p.wireSampleMeasure .HL uAAC).real
          (highFreqCorrectEvent W (fun _ ↦ p.wireNoiseVar .HL) (acThreshold p W uAAC) .HL) := by
  unfold highFreqCorrectProb; rfl

/-! ### Section 2: DFT Linearity, Parseval Identity, and Mean-Square Scaling -/

private lemma norm_sq_eq_re_mul_star (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [RCLike.star_def, Complex.mul_conj']
  norm_cast

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [RCLike.star_def, Complex.conj_mul']
  norm_cast

lemma dftCoeff_add {N : ℕ} (x y : Fin N → ℝ) (k : Fin N) :
    dftCoeff N (fun n ↦ x n + y n) k = dftCoeff N x k + dftCoeff N y k := by
  unfold dftCoeff
  have hcast : (fun j : Fin N ↦ ((x j + y j : ℝ) : ℂ)) =
      (fun j ↦ (x j : ℂ)) + (fun j ↦ (y j : ℂ)) := by
    ext j; simp
  rw [hcast, Matrix.mulVec_add, Pi.add_apply]

lemma dftCoeff_const_mul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) (k : Fin N) :
    dftCoeff N (fun n ↦ c * x n) k = (c : ℂ) * dftCoeff N x k := by
  unfold dftCoeff
  have hcast : (fun j : Fin N ↦ ((c * x j : ℝ) : ℂ)) = (c : ℂ) • fun j ↦ (x j : ℂ) := by
    ext j; simp
  rw [hcast, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

lemma powerSpectrum_const_mul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) (k : Fin N) :
    powerSpectrum N (fun n ↦ c * x n) k = c ^ 2 * powerSpectrum N x k := by
  unfold powerSpectrum
  rw [dftCoeff_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma powerSpectrum_add {N : ℕ} (x y : Fin N → ℝ) (k : Fin N) :
    powerSpectrum N (fun n ↦ x n + y n) k =
      powerSpectrum N x k + powerSpectrum N y k +
        2 * (dftCoeff N x k * star (dftCoeff N y k)).re := by
  unfold powerSpectrum
  rw [dftCoeff_add, norm_sq_eq_re_mul_star, norm_sq_eq_re_mul_star, norm_sq_eq_re_mul_star]
  have hconj : (dftCoeff N y k * star (dftCoeff N x k)).re =
      (dftCoeff N x k * star (dftCoeff N y k)).re := by
    simp [RCLike.star_def, mul_comm]
  have hexp :
      (dftCoeff N x k + dftCoeff N y k) * star (dftCoeff N x k + dftCoeff N y k) =
        dftCoeff N x k * star (dftCoeff N x k) + dftCoeff N y k * star (dftCoeff N y k) +
          dftCoeff N x k * star (dftCoeff N y k) + dftCoeff N y k * star (dftCoeff N x k) := by
    rw [star_add]; ring
  rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, hconj]
  ring

/-- Discrete Parseval / Plancherel identity for `unitaryDFT N`: total spectral power equals
total time-domain energy `∑ k, |X̂(k)|² = ∑ n, x(n)²`. -/
theorem sum_powerSpectrum_eq_sum_sq {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    ∑ k : Fin N, powerSpectrum N x k = ∑ n : Fin N, (x n) ^ 2 := by
  let v : Fin N → ℂ := fun j ↦ (x j : ℂ)
  let w : Fin N → ℂ := (unitaryDFT N).mulVec v
  have hdot : dotProduct (star w) w = dotProduct (star v) v := by
    calc
      dotProduct (star w) w
        = dotProduct (star ((unitaryDFT N).mulVec v)) ((unitaryDFT N).mulVec v) := rfl
      _ = dotProduct (star v) (((unitaryDFT N)ᴴ * unitaryDFT N).mulVec v) := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
            Matrix.dotProduct_mulVec]
      _ = dotProduct (star v) ((1 : Matrix (Fin N) (Fin N) ℂ).mulVec v) := by
          rw [unitaryDFT_conjTranspose_mul_self N]
      _ = dotProduct (star v) v := by rw [Matrix.one_mulVec]
  have hre := congrArg Complex.re hdot
  simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
  have hlhs : ∀ k : Fin N, (star (w k) * w k).re = powerSpectrum N x k := fun k ↦ by
    unfold powerSpectrum dftCoeff
    exact re_star_mul_self (w k)
  have hrhs : ∀ n : Fin N, (star (v n) * v n).re = (x n) ^ 2 := fun n ↦ by
    dsimp only [v]
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  simpa only [hlhs, hrhs] using hre

/-- Full-band spectral average scaling (Section 3.2, `paper.md:167`): over the full discrete
bandwidth `W = Finset.univ`, `⟨|X̂(f)|²⟩_W` equals the time-domain mean-square voltage
`(1 / N) ∑ n, x(n)²`. -/
theorem spectralAvg_univ_powerSpectrum_eq_meanSquarePower {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    spectralAvg Finset.univ (powerSpectrum N x) = meanSquarePower x := by
  unfold spectralAvg meanSquarePower
  rw [Finset.card_univ, Fintype.card_fin, sum_powerSpectrum_eq_sum_sq]

/-- Full-band Equation (13) estimator rewritten via Parseval as time-domain mean-square power minus
the constant noise background `v`. -/
theorem estimatedACPower_univ_const_eq {N : ℕ} [NeZero N] (v : ℝ) (u : Fin N → ℝ) :
    estimatedACPower Finset.univ (fun _ ↦ v) u = meanSquarePower u - v := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  unfold estimatedACPower spectralAvg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_powerSpectrum_eq_sum_sq, mul_sub]
  have hcancel : (1 / (N : ℝ)) * ((N : ℝ) * v) = v := by field_simp [hNpos.ne']
  rw [hcancel]
  rfl

/-! ### Section 3: Equation (12) Threshold Separation, Ratio, and Ordering Counterexample -/

/-- Exact voltage-divider scaling of AC spectral power:
`⟨|AC_{s,cfg}(f)|²⟩_W = α_cfg² · ⟨|U_AAC(f)|²⟩_W`. -/
theorem acSpectralPower_eq_sq_mul (p : KLJNParams) (cfg : ResistorPair) {N : ℕ}
    (W : Finset (Fin N)) (uAAC : Fin N → ℝ) :
    acSpectralPower p cfg W uAAC =
      (p.acDivider cfg) ^ 2 * spectralAvg W (powerSpectrum N uAAC) := by
  unfold acSpectralPower spectralAvg
  simp_rw [p.wireACVoltage_eq, powerSpectrum_const_mul, ← Finset.mul_sum]
  ring

/-- Spectral power ratio between `LH` and `HL`: `⟨|AC_{s,LH}|²⟩_W / ⟨|AC_{s,HL}|²⟩_W = (R_H / R_L)²`
whenever `⟨|U_AAC|²⟩_W > 0` (`= 100` for `R_L = 1 kΩ, R_H = 10 kΩ`). -/
theorem acSpectralPower_LH_div_HL (p : KLJNParams) {N : ℕ} (W : Finset (Fin N))
    (uAAC : Fin N → ℝ) (hE : 0 < spectralAvg W (powerSpectrum N uAAC)) :
    acSpectralPower p .LH W uAAC / acSpectralPower p .HL W uAAC = (p.rH / p.rL) ^ 2 := by
  rw [acSpectralPower_eq_sq_mul, acSpectralPower_eq_sq_mul]
  have hsum : p.rL + p.rH ≠ 0 := (add_pos p.hrL p.hrH).ne'
  have hrL : p.rL ≠ 0 := p.hrL.ne'
  simp only [KLJNParams.acDivider_eq, KLJNParams.rA_LH, KLJNParams.rB_LH,
    KLJNParams.rA_HL, KLJNParams.rB_HL]
  rw [add_comm p.rH p.rL]
  field_simp [hE.ne', hsum, hrL]

/-- Exact Equation (12) threshold separation (`paper.md:157`, `171`, `176`): for `0 < R_L < R_H`
and positive AC spectral energy `E_AAC > 0`, `⟨|AC_HL|²⟩_W < ⟨|AC_th|²⟩_W < ⟨|AC_LH|²⟩_W` with
exact symmetric margin `κ · E_AAC = ((R_H - R_L) / (2 (R_L + R_H))) · E_AAC > 0`. -/
theorem acThreshold_separation (p : KLJNParams) (hlt : p.rL < p.rH) {N : ℕ}
    (W : Finset (Fin N)) (uAAC : Fin N → ℝ) (hE : 0 < spectralAvg W (powerSpectrum N uAAC)) :
    acSpectralPower p .HL W uAAC < acThreshold p W uAAC ∧
      acThreshold p W uAAC < acSpectralPower p .LH W uAAC ∧
      acSpectralPower p .LH W uAAC - acThreshold p W uAAC =
        p.resistorContrast * spectralAvg W (powerSpectrum N uAAC) ∧
      acThreshold p W uAAC - acSpectralPower p .HL W uAAC =
        p.resistorContrast * spectralAvg W (powerSpectrum N uAAC) := by
  set E : ℝ := spectralAvg W (powerSpectrum N uAAC)
  have hsq : (p.acDivider .LH) ^ 2 - (p.acDivider .HL) ^ 2 = 2 * p.resistorContrast := by
    calc
      (p.acDivider .LH) ^ 2 - (p.acDivider .HL) ^ 2
        = (p.acDivider .LH + p.acDivider .HL) * (p.acDivider .LH - p.acDivider .HL) := by ring
      _ = 1 * (2 * p.resistorContrast) := by rw [p.acDivider_LH_add_HL, p.acDivider_LH_sub_HL]
      _ = 2 * p.resistorContrast := one_mul _
  have hLH_sub : acSpectralPower p .LH W uAAC - acThreshold p W uAAC = p.resistorContrast * E := by
    unfold acThreshold
    rw [acSpectralPower_eq_sq_mul, acSpectralPower_eq_sq_mul]
    calc
      (p.acDivider .LH) ^ 2 * E - ((p.acDivider .LH) ^ 2 * E + (p.acDivider .HL) ^ 2 * E) / 2
        = (((p.acDivider .LH) ^ 2 - (p.acDivider .HL) ^ 2) / 2) * E := by ring
      _ = ((2 * p.resistorContrast) / 2) * E := by rw [hsq]
      _ = p.resistorContrast * E := by ring
  have hHL_sub : acThreshold p W uAAC - acSpectralPower p .HL W uAAC = p.resistorContrast * E := by
    unfold acThreshold at hLH_sub ⊢
    linarith
  have hmargin : 0 < p.resistorContrast * E := mul_pos (p.resistorContrast_pos hlt) hE
  exact ⟨by linarith, by linarith, hLH_sub, hHL_sub⟩

/-- Formalization Note (`paper.md:37`, Section 1.1 resistor ordering `R_L > R_H`): under `R_H < R_L`
and positive AC spectral energy `E_AAC > 0`, `⟨|AC_LH|²⟩_W < ⟨|AC_th|²⟩_W < ⟨|AC_HL|²⟩_W`, so
Equations (14)–(15) guess `HL` on noiseless `LH` and `LH` on noiseless `HL`. -/
theorem literal_rL_gt_rH_inverts_highFreq_attack (p : KLJNParams) (hgt : p.rH < p.rL) {N : ℕ}
    (W : Finset (Fin N)) (uAAC : Fin N → ℝ) (hE : 0 < spectralAvg W (powerSpectrum N uAAC)) :
    acSpectralPower p .LH W uAAC < acThreshold p W uAAC ∧
      acThreshold p W uAAC < acSpectralPower p .HL W uAAC ∧
      highFreqGuess (acSpectralPower p .LH W uAAC) (acThreshold p W uAAC) = .hl ∧
      highFreqGuess (acSpectralPower p .HL W uAAC) (acThreshold p W uAAC) = .lh := by
  set E : ℝ := spectralAvg W (powerSpectrum N uAAC)
  have hκ_neg : p.resistorContrast < 0 := by
    rw [p.resistorContrast_eq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hgt) (by linarith [p.hrL, p.hrH])
  have hsq : (p.acDivider .LH) ^ 2 - (p.acDivider .HL) ^ 2 = 2 * p.resistorContrast := by
    calc
      (p.acDivider .LH) ^ 2 - (p.acDivider .HL) ^ 2
        = (p.acDivider .LH + p.acDivider .HL) * (p.acDivider .LH - p.acDivider .HL) := by ring
      _ = 1 * (2 * p.resistorContrast) := by rw [p.acDivider_LH_add_HL, p.acDivider_LH_sub_HL]
      _ = 2 * p.resistorContrast := one_mul _
  have hdiff : acSpectralPower p .LH W uAAC - acSpectralPower p .HL W uAAC < 0 := by
    rw [acSpectralPower_eq_sq_mul, acSpectralPower_eq_sq_mul, ← sub_mul, hsq]
    nlinarith
  have h1 : acSpectralPower p .LH W uAAC < acThreshold p W uAAC := by
    unfold acThreshold; linarith
  have h2 : acThreshold p W uAAC < acSpectralPower p .HL W uAAC := by
    unfold acThreshold; linarith
  exact ⟨h1, h2, (highFreqGuess_eq_hl_iff _ _).mpr h1, (highFreqGuess_eq_lh_iff _ _).mpr h2⟩

/-! ### Section 4: Centered Gaussian Moments and Product-Measure Expectations -/

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa only [integral_id_gaussianReal, sub_zero] using h

private lemma integral_cube_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v = 0 := by
  have hmap : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  have heq : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v = ∫ x : ℝ, (-x) ^ 3 ∂gaussianReal 0 v := by
    conv_lhs => rw [← hmap]
    exact integral_map (by fun_prop) (by fun_prop)
  have hneg : ∫ x : ℝ, (-x) ^ 3 ∂gaussianReal 0 v = -(∫ x : ℝ, x ^ 3 ∂gaussianReal 0 v) := by
    have : (fun x : ℝ ↦ (-x) ^ 3) = fun x ↦ -(x ^ 3) := by ext x; ring
    rw [this, integral_neg]
  linarith

private lemma integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hmgf : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v =
      iteratedDeriv 4 (mgf (fun x : ℝ ↦ x) (gaussianReal 0 v)) 0 := by
    have h := (iteratedDeriv_mgf_zero (X := fun x : ℝ ↦ x) (μ := gaussianReal 0 v)
      (by simp) 4).symm
    exact h
  rw [hmgf, mgf_fun_id_gaussianReal]
  set c : ℝ := (v : ℝ)
  let f₀ : ℝ → ℝ := fun t ↦ Real.exp (c * t ^ 2 / 2)
  let f₁ : ℝ → ℝ := fun t ↦ c * t * f₀ t
  let f₂ : ℝ → ℝ := fun t ↦ (c + c ^ 2 * t ^ 2) * f₀ t
  let f₃ : ℝ → ℝ := fun t ↦ (3 * c ^ 2 * t + c ^ 3 * t ^ 3) * f₀ t
  have hf₀_eq : (fun t : ℝ ↦ Real.exp (0 * t + c * t ^ 2 / 2)) = f₀ := by
    ext t; simp [f₀]
  have hd0 : ∀ t : ℝ, HasDerivAt f₀ (f₁ t) t := fun t ↦ by
    have hpoly : HasDerivAt (fun x : ℝ ↦ c * x ^ 2 / 2) (c * t) t :=
      (((hasDerivAt_pow 2 t).const_mul c).div_const 2).congr_deriv (by ring)
    exact hpoly.exp.congr_deriv (by dsimp only [f₁, f₀]; ring)
  have hd1 : ∀ t : ℝ, HasDerivAt f₁ (f₂ t) t := fun t ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ c * x) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    exact (hlin.mul (hd0 t)).congr_deriv (by dsimp only [f₂, f₁, f₀]; ring)
  have hd2 : ∀ t : ℝ, HasDerivAt f₂ (f₃ t) t := fun t ↦ by
    have hpoly : HasDerivAt (fun x : ℝ ↦ c + c ^ 2 * x ^ 2) (2 * c ^ 2 * t) t :=
      (((hasDerivAt_pow 2 t).const_mul (c ^ 2)).const_add c).congr_deriv (by ring)
    exact (hpoly.mul (hd0 t)).congr_deriv (by dsimp only [f₃, f₂, f₁, f₀]; ring)
  have hd3 : HasDerivAt f₃ (3 * c ^ 2) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 3 * c ^ 2 * x) (3 * c ^ 2 * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_mul (3 * c ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ c ^ 3 * x ^ 3) (c ^ 3 * (3 * (0 : ℝ) ^ 2)) 0 :=
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (c ^ 3)).congr_deriv (by norm_num)
    have hpoly : HasDerivAt (fun x : ℝ ↦ 3 * c ^ 2 * x + c ^ 3 * x ^ 3) (3 * c ^ 2) 0 :=
      (h1.add h2).congr_deriv (by ring)
    exact (hpoly.mul (hd0 0)).congr_deriv (by dsimp only [f₁, f₀]; simp)
  have hiter : iteratedDeriv 4 f₀ 0 = deriv f₃ 0 := by
    have h1 : deriv f₀ = f₁ := funext fun t ↦ (hd0 t).deriv
    have h2 : deriv f₁ = f₂ := funext fun t ↦ (hd1 t).deriv
    have h3 : deriv f₂ = f₃ := funext fun t ↦ (hd2 t).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      h1, h2, h3]
  rw [hf₀_eq, hiter, hd3.deriv]

private lemma integrable_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal μ v) := by
  have hmem : MemLp id (k : ℝ≥0) (gaussianReal μ v) := memLp_id_gaussianReal (k : ℝ≥0)
  by_cases hk : k = 0
  · subst hk; simp
  · have hnorm : Integrable (fun x : ℝ ↦ ‖x‖ ^ k) (gaussianReal μ v) := by
      have h := hmem.integrable_norm_rpow (by exact_mod_cast hk) ENNReal.coe_ne_top
      simpa using h
    refine hnorm.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs]

private lemma integrable_id_gaussianReal (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) := by
  simpa using integrable_pow_gaussianReal 0 v 1

private lemma integrable_coord_pow_pi_gaussianReal {N : ℕ} (v : ℝ≥0) (i : Fin N) (k : ℕ) :
    Integrable (fun w : Fin N → ℝ ↦ (w i) ^ k) (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) :=
  integrable_comp_eval (integrable_pow_gaussianReal 0 v k)

private lemma integral_coord_pi_gaussianReal {N : ℕ} (v : ℝ≥0) (i : Fin N)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ w : Fin N → ℝ, g (w i) ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) =
      ∫ x : ℝ, g x ∂gaussianReal 0 v :=
  integral_comp_eval hg.aestronglyMeasurable

private lemma indepFun_coord_pi_gaussianReal {N : ℕ} (v : ℝ≥0) {i j : Fin N} (hij : i ≠ j) :
    IndepFun (fun w : Fin N → ℝ ↦ w i) (fun w : Fin N → ℝ ↦ w j)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) :=
  (iIndepFun_pi (fun _ : Fin N ↦ aemeasurable_id)).indepFun hij

private lemma integral_mul_coord_pi_gaussianReal {N : ℕ} (v : ℝ≥0) {i j : Fin N} (hij : i ≠ j)
    {g₁ g₂ : ℝ → ℝ} (hm₁ : Measurable g₁) (hm₂ : Measurable g₂) :
    ∫ w : Fin N → ℝ, g₁ (w i) * g₂ (w j) ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) =
      (∫ x : ℝ, g₁ x ∂gaussianReal 0 v) * (∫ y : ℝ, g₂ y ∂gaussianReal 0 v) := by
  have hind : IndepFun (fun w : Fin N → ℝ ↦ g₁ (w i)) (fun w ↦ g₂ (w j))
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) :=
    (indepFun_coord_pi_gaussianReal v hij).comp hm₁ hm₂
  rw [hind.integral_fun_mul_eq_mul_integral
      (hm₁.comp (measurable_pi_apply i)).aestronglyMeasurable
      (hm₂.comp (measurable_pi_apply j)).aestronglyMeasurable,
    integral_coord_pi_gaussianReal v i hm₁, integral_coord_pi_gaussianReal v j hm₂]

private lemma integrable_mul_coord_pi_gaussianReal {N : ℕ} (v : ℝ≥0) {i j : Fin N} (hij : i ≠ j)
    {g₁ g₂ : ℝ → ℝ} (hm₁ : Measurable g₁) (hm₂ : Measurable g₂)
    (hi₁ : Integrable g₁ (gaussianReal 0 v)) (hi₂ : Integrable g₂ (gaussianReal 0 v)) :
    Integrable (fun w : Fin N → ℝ ↦ g₁ (w i) * g₂ (w j))
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) := by
  have hind : IndepFun (fun w : Fin N → ℝ ↦ g₁ (w i)) (fun w ↦ g₂ (w j))
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) :=
    (indepFun_coord_pi_gaussianReal v hij).comp hm₁ hm₂
  exact hind.integrable_mul (integrable_comp_eval hi₁) (integrable_comp_eval hi₂)

private lemma map_pi_gaussianReal_add {N : ℕ} (a : Fin N → ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v).map (fun w n ↦ a n + w n) =
      Measure.pi fun n : Fin N ↦ gaussianReal (a n) v := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hm : Measurable fun (w : Fin N → ℝ) (n : Fin N) ↦ a n + w n :=
    measurable_pi_iff.mpr fun n ↦ measurable_const.add (measurable_pi_apply n)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show (fun w n ↦ a n + w n) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun n ↦ (fun e ↦ a n + e) ⁻¹' s n by ext w; simp, Measure.pi_pi]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hm1 : Measurable fun e : ℝ ↦ a n + e := measurable_const.add measurable_id
  rw [← Measure.map_apply hm1 (hs n), gaussianReal_map_const_add, zero_add]

/-! ### Section 5: Noise Background Flatness, LH/HL Invariance, and Unbiasedness of Eq. (13) -/

private lemma powerSpectrum_expand {N : ℕ} (w : Fin N → ℝ) (k : Fin N) :
    powerSpectrum N w k =
      ∑ i : Fin N, ∑ j : Fin N,
        (unitaryDFT N k i * star (unitaryDFT N k j)).re * (w i * w j) := by
  unfold powerSpectrum dftCoeff
  rw [norm_sq_eq_re_mul_star]
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', RCLike.star_def,
    Complex.conj_ofReal]
  rw [Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : unitaryDFT N k i * (w i : ℂ) * ((starRingEnd ℂ) (unitaryDFT N k j) * (w j : ℂ)) =
      (unitaryDFT N k i * (starRingEnd ℂ) (unitaryDFT N k j)) * ((w i * w j : ℝ) : ℂ) := by
    push_cast; ring
  rw [hterm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Expected per-bin noise power spectrum (`paper.md:153`): for `N` i.i.d. zero-mean Gaussian noise
samples `w ~ N(0, v)^N`, every DFT frequency bin has expected power `E[|N̂(k)|²] = v`. -/
theorem integral_powerSpectrum_noise {N : ℕ} [NeZero N] (v : ℝ≥0) (k : Fin N) :
    ∫ w : Fin N → ℝ, powerSpectrum N w k ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 v) =
      (v : ℝ) := by
  set P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v
  let c : Fin N → ℂ := fun i ↦ unitaryDFT N k i
  have hint_pair : ∀ i j : Fin N, Integrable (fun w : Fin N → ℝ ↦ w i * w j) P := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simpa [sq] using integrable_coord_pow_pi_gaussianReal (N := N) v i 2
    · exact integrable_mul_coord_pi_gaussianReal v hij measurable_id measurable_id
        (integrable_id_gaussianReal v) (integrable_id_gaussianReal v)
  simp_rw [powerSpectrum_expand]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hint_pair i j).const_mul _]
  have hinner : ∀ i : Fin N,
      (∫ w, ∑ j : Fin N, (c i * star (c j)).re * (w i * w j) ∂P) = ‖c i‖ ^ 2 * (v : ℝ) := by
    intro i
    rw [integral_finsetSum _ fun j _ ↦ (hint_pair i j).const_mul _]
    rw [Finset.sum_eq_single i]
    · rw [integral_const_mul, ← norm_sq_eq_re_mul_star (c i)]
      have hsq : (fun w : Fin N → ℝ ↦ w i * w i) = fun w ↦ (w i) ^ 2 := by ext w; ring
      rw [hsq, integral_coord_pi_gaussianReal v i (g := fun x : ℝ ↦ x ^ 2)
        (measurable_id.pow_const 2), integral_sq_gaussianReal_zero]
    · intro j _ hji
      rw [integral_const_mul,
        integral_mul_coord_pi_gaussianReal v hji.symm (g₁ := fun x : ℝ ↦ x) (g₂ := fun x : ℝ ↦ x)
          measurable_id measurable_id,
        integral_id_gaussianReal, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum : (∑ i : Fin N, ∫ w, ∑ j : Fin N,
        (unitaryDFT N k i * star (unitaryDFT N k j)).re * (w i * w j) ∂P) =
      ∑ i : Fin N, ‖c i‖ ^ 2 * (v : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ hinner i
  rw [hsum]
  have hnorm : ∀ i : Fin N, ‖c i‖ ^ 2 = (N : ℝ)⁻¹ := fun i ↦ by
    dsimp only [c]
    rw [unitaryDFT_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg N)]
    have hexp_norm :
        ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ))‖ = 1 := by
      have harg : -2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / (N : ℂ) =
          ((-2 * Real.pi * (k : ℝ) * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp_rw [hnorm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [mul_inv_cancel₀ hNne, one_mul]

/-- Invariance of the simulated noise-background spectrum across `LH` and `HL` (`paper.md:153`):
using only `LH` or only `HL` bit periods gives the exact same expected noise background. -/
theorem noiseBackground_LH_eq_HL (p : KLJNParams) {N : ℕ} [NeZero N] (k : Fin N) :
    (∫ w : Fin N → ℝ, powerSpectrum N w k ∂(p.wireSampleMeasure .LH (fun _ ↦ 0))) =
      ∫ w : Fin N → ℝ, powerSpectrum N w k ∂(p.wireSampleMeasure .HL (fun _ ↦ 0)) := by
  simp only [KLJNParams.wireSampleMeasure_eq, KLJNParams.wireACVoltage_zero]
  rw [integral_powerSpectrum_noise, integral_powerSpectrum_noise,
    p.wireNoiseVarNN_coe, p.wireNoiseVarNN_coe, p.wireNoiseVar_LH_eq_HL]

/-- Unbiasedness of Equation (13) on every nonempty frequency band `W ⊆ Fin N`: subtracting the
wire noise background `σ_u²` from `|U_i(f)|²` and averaging over `W` recovers the exact AC
spectral average `⟨|AC_i(f)|²⟩_W` in expectation. -/
theorem integral_estimatedACPower_eq_acSpectralPower (p : KLJNParams) (cfg : ResistorPair)
    {N : ℕ} [NeZero N] (W : Finset (Fin N)) (uAAC : Fin N → ℝ) :
    ∫ u : Fin N → ℝ, estimatedACPower W (fun _ ↦ p.wireNoiseVar cfg) u
        ∂(p.wireSampleMeasure cfg uAAC) =
      acSpectralPower p cfg W uAAC := by
  set a : Fin N → ℝ := fun n ↦ p.wireACVoltage cfg (uAAC n)
  set v : ℝ≥0 := p.wireNoiseVarNN cfg
  set P₀ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v
  have hmap : p.wireSampleMeasure cfg uAAC = P₀.map (fun w n ↦ a n + w n) := by
    rw [p.wireSampleMeasure_eq, map_pi_gaussianReal_add]
  have hm_add : Measurable fun (w : Fin N → ℝ) (n : Fin N) ↦ a n + w n :=
    measurable_pi_iff.mpr fun n ↦ measurable_const.add (measurable_pi_apply n)
  have hm_est : Measurable (estimatedACPower W (fun _ ↦ p.wireNoiseVar cfg)) := by
    unfold estimatedACPower spectralAvg powerSpectrum dftCoeff
    have hm_dft : ∀ k : Fin N, Measurable fun u : Fin N → ℝ ↦
        ((unitaryDFT N).mulVec fun j ↦ (u j : ℂ)) k := fun k ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (Complex.measurable_ofReal.comp (measurable_pi_apply j))
    exact measurable_const.mul (Finset.measurable_sum W fun k _ ↦
      (((hm_dft k).norm.pow_const 2).sub measurable_const))
  rw [hmap, integral_map hm_add.aemeasurable hm_est.aestronglyMeasurable]
  unfold estimatedACPower acSpectralPower spectralAvg
  rw [integral_const_mul]
  congr 1
  have hint_bin : ∀ k : Fin N,
      Integrable
        (fun w : Fin N → ℝ ↦ powerSpectrum N (fun n ↦ a n + w n) k - p.wireNoiseVar cfg) P₀ ∧
      (∫ w : Fin N → ℝ, (powerSpectrum N (fun n ↦ a n + w n) k - p.wireNoiseVar cfg) ∂P₀) =
        powerSpectrum N a k := by
    intro k
    have hpow_int : Integrable (fun w : Fin N → ℝ ↦ powerSpectrum N w k) P₀ := by
      simp_rw [powerSpectrum_expand]
      refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
      refine Integrable.const_mul ?_ _
      by_cases hij : i = j
      · subst hij; simpa [sq] using integrable_coord_pow_pi_gaussianReal (N := N) v i 2
      · exact integrable_mul_coord_pi_gaussianReal v hij measurable_id measurable_id
          (integrable_id_gaussianReal v) (integrable_id_gaussianReal v)
    have hcross_eq : ∀ w : Fin N → ℝ,
        2 * (dftCoeff N a k * star (dftCoeff N w k)).re =
          ∑ j : Fin N, (2 * (dftCoeff N a k * star (unitaryDFT N k j)).re) * w j := fun w ↦ by
      have hmul : dftCoeff N a k * star (dftCoeff N w k) =
          ∑ j : Fin N, (dftCoeff N a k * star (unitaryDFT N k j)) * (w j : ℂ) := by
        unfold dftCoeff
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', RCLike.star_def,
          Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    have hcross_int : Integrable (fun w : Fin N → ℝ ↦
        2 * (dftCoeff N a k * star (dftCoeff N w k)).re) P₀ := by
      simp_rw [hcross_eq]
      exact integrable_finsetSum _ fun j _ ↦
        Integrable.const_mul
          (by simpa using integrable_coord_pow_pi_gaussianReal (N := N) v j 1) _
    have hcross_zero :
        (∫ w : Fin N → ℝ, 2 * (dftCoeff N a k * star (dftCoeff N w k)).re ∂P₀) = 0 := by
      simp_rw [hcross_eq]
      rw [integral_finsetSum _ fun j _ ↦
        Integrable.const_mul
          (by simpa using integrable_coord_pow_pi_gaussianReal (N := N) v j 1) _]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul,
        integral_coord_pi_gaussianReal v j (g := fun x : ℝ ↦ x) measurable_id,
        integral_id_gaussianReal, mul_zero]
    simp_rw [powerSpectrum_add a _ k]
    constructor
    · exact (((integrable_const _).add hpow_int).add hcross_int).sub (integrable_const _)
    · rw [integral_sub (f := fun w ↦ powerSpectrum N a k + powerSpectrum N w k +
            2 * (dftCoeff N a k * star (dftCoeff N w k)).re) (g := fun _ ↦ p.wireNoiseVar cfg)
          (((integrable_const _).add hpow_int).add hcross_int) (integrable_const _),
        integral_add (f := fun w ↦ powerSpectrum N a k + powerSpectrum N w k)
          (g := fun w ↦ 2 * (dftCoeff N a k * star (dftCoeff N w k)).re)
          ((integrable_const _).add hpow_int) hcross_int,
        integral_add (f := fun _ ↦ powerSpectrum N a k) (g := fun w ↦ powerSpectrum N w k)
          (integrable_const _) hpow_int,
        integral_const, integral_const, probReal_univ, one_smul, one_smul,
        integral_powerSpectrum_noise v k, hcross_zero, p.wireNoiseVarNN_coe]
      ring
  rw [integral_finsetSum W fun k _ ↦ (hint_bin k).1]
  exact Finset.sum_congr rfl fun k _ ↦ (hint_bin k).2

/-! ### Section 6: Full-Band Estimator Variance and Low-Noise Vulnerability (§4.3) -/

/-- Exact closed-form variance of the full-band Equation (13) spectral estimator under i.i.d.
Gaussian wire noise:
`Var(⟨|AC_i|²⟩_univ) = (4 α_cfg² σ_u² E_AAC + 2 σ_u⁴) / N`. -/
theorem variance_estimatedACPower_univ (p : KLJNParams) (cfg : ResistorPair)
    {N : ℕ} [NeZero N] (uAAC : Fin N → ℝ) :
    ∫ u : Fin N → ℝ,
        (estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar cfg) u -
          acSpectralPower p cfg Finset.univ uAAC) ^ 2 ∂(p.wireSampleMeasure cfg uAAC) =
      (4 * (p.acDivider cfg) ^ 2 * p.wireNoiseVar cfg * meanSquarePower uAAC +
        2 * (p.wireNoiseVar cfg) ^ 2) / (N : ℝ) := by
  set a : Fin N → ℝ := fun n ↦ p.wireACVoltage cfg (uAAC n)
  set v : ℝ≥0 := p.wireNoiseVarNN cfg
  set P₀ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hmap : p.wireSampleMeasure cfg uAAC = P₀.map (fun w n ↦ a n + w n) := by
    rw [p.wireSampleMeasure_eq, map_pi_gaussianReal_add]
  have hm_add : Measurable fun (w : Fin N → ℝ) (n : Fin N) ↦ a n + w n :=
    measurable_pi_iff.mpr fun n ↦ measurable_const.add (measurable_pi_apply n)
  have hdiff_eq : ∀ u : Fin N → ℝ,
      estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar cfg) u -
        acSpectralPower p cfg Finset.univ uAAC =
        meanSquarePower u - p.wireNoiseVar cfg - meanSquarePower a := fun u ↦ by
    rw [estimatedACPower_univ_const_eq]
    unfold acSpectralPower
    rw [spectralAvg_univ_powerSpectrum_eq_meanSquarePower]
  have hm_sq : Measurable fun u : Fin N → ℝ ↦
      (estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar cfg) u -
        acSpectralPower p cfg Finset.univ uAAC) ^ 2 := by
    simp_rw [hdiff_eq]
    unfold meanSquarePower
    exact ((((measurable_const.mul (Finset.measurable_sum _ fun n _ ↦
      (measurable_pi_apply n).pow_const 2)).sub measurable_const).sub measurable_const).pow_const 2)
  rw [hmap, integral_map hm_add.aemeasurable hm_sq.aestronglyMeasurable]
  let Y : Fin N → (ℝ → ℝ) := fun n x ↦ 2 * a n * x + (x ^ 2 - (v : ℝ))
  have i1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) := integrable_id_gaussianReal v
  have i2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := integrable_pow_gaussianReal 0 v 2
  have i3 : Integrable (fun x : ℝ ↦ x ^ 3) (gaussianReal 0 v) := integrable_pow_gaussianReal 0 v 3
  have i4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 v) := integrable_pow_gaussianReal 0 v 4
  have hY_meas : ∀ n : Fin N, Measurable (Y n) := fun n ↦ by dsimp only [Y]; fun_prop
  have hY_int : ∀ n : Fin N, Integrable (Y n) (gaussianReal 0 v) := fun n ↦
    (i1.const_mul _).add (i2.sub (integrable_const _))
  have hY_zero : ∀ n : Fin N, ∫ x : ℝ, Y n x ∂gaussianReal 0 v = 0 := fun n ↦ by
    dsimp only [Y]
    rw [integral_add (f := fun x ↦ 2 * a n * x) (g := fun x ↦ x ^ 2 - (v : ℝ))
        (i1.const_mul _) (i2.sub (integrable_const _)),
      integral_const_mul, integral_id_gaussianReal, mul_zero, zero_add,
      integral_sub (f := fun x ↦ x ^ 2) (g := fun _ ↦ (v : ℝ)) i2 (integrable_const _),
      integral_sq_gaussianReal_zero, integral_const, probReal_univ, one_smul, sub_self]
  have hY_sq_int : ∀ n : Fin N, Integrable (fun x : ℝ ↦ (Y n x) ^ 2) (gaussianReal 0 v) := by
    intro n
    have hexp : (fun x : ℝ ↦ (Y n x) ^ 2) = fun x ↦
        4 * (a n) ^ 2 * x ^ 2 + 4 * a n * x ^ 3 - 4 * a n * (v : ℝ) * x +
          x ^ 4 - 2 * (v : ℝ) * x ^ 2 + (v : ℝ) ^ 2 := by
      ext x; dsimp only [Y]; ring
    rw [hexp]
    exact ((((((i2.const_mul _).add (i3.const_mul _)).sub (i1.const_mul _)).add i4).sub
      (i2.const_mul _)).add (integrable_const _))
  have hY_sq : ∀ n : Fin N,
      ∫ x : ℝ, (Y n x) ^ 2 ∂gaussianReal 0 v = 4 * (a n) ^ 2 * (v : ℝ) + 2 * (v : ℝ) ^ 2 := by
    intro n
    have hexp : (fun x : ℝ ↦ (Y n x) ^ 2) = fun x ↦
        4 * (a n) ^ 2 * x ^ 2 + 4 * a n * x ^ 3 - 4 * a n * (v : ℝ) * x +
          x ^ 4 - 2 * (v : ℝ) * x ^ 2 + (v : ℝ) ^ 2 := by
      ext x; dsimp only [Y]; ring
    rw [hexp]
    have h12 : Integrable (fun x : ℝ ↦ 4 * (a n) ^ 2 * x ^ 2 + 4 * a n * x ^ 3)
        (gaussianReal 0 v) := (i2.const_mul _).add (i3.const_mul _)
    have h123 : Integrable (fun x : ℝ ↦
        4 * (a n) ^ 2 * x ^ 2 + 4 * a n * x ^ 3 - 4 * a n * (v : ℝ) * x) (gaussianReal 0 v) :=
      h12.sub (i1.const_mul _)
    have h1234 : Integrable (fun x : ℝ ↦
        4 * (a n) ^ 2 * x ^ 2 + 4 * a n * x ^ 3 - 4 * a n * (v : ℝ) * x + x ^ 4)
        (gaussianReal 0 v) := h123.add i4
    have h12345 : Integrable (fun x : ℝ ↦
        4 * (a n) ^ 2 * x ^ 2 + 4 * a n * x ^ 3 - 4 * a n * (v : ℝ) * x + x ^ 4 -
          2 * (v : ℝ) * x ^ 2) (gaussianReal 0 v) := h1234.sub (i2.const_mul _)
    rw [integral_add (f := fun x ↦ 4 * (a n) ^ 2 * x ^ 2 + 4 * a n * x ^ 3 -
          4 * a n * (v : ℝ) * x + x ^ 4 - 2 * (v : ℝ) * x ^ 2) (g := fun _ ↦ (v : ℝ) ^ 2)
        h12345 (integrable_const _),
      integral_sub (f := fun x ↦ 4 * (a n) ^ 2 * x ^ 2 + 4 * a n * x ^ 3 -
          4 * a n * (v : ℝ) * x + x ^ 4) (g := fun x ↦ 2 * (v : ℝ) * x ^ 2)
        h1234 (i2.const_mul _),
      integral_add (f := fun x ↦ 4 * (a n) ^ 2 * x ^ 2 + 4 * a n * x ^ 3 -
          4 * a n * (v : ℝ) * x) (g := fun x ↦ x ^ 4) h123 i4,
      integral_sub (f := fun x ↦ 4 * (a n) ^ 2 * x ^ 2 + 4 * a n * x ^ 3)
        (g := fun x ↦ 4 * a n * (v : ℝ) * x) h12 (i1.const_mul _),
      integral_add (f := fun x ↦ 4 * (a n) ^ 2 * x ^ 2) (g := fun x ↦ 4 * a n * x ^ 3)
        (i2.const_mul _) (i3.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_id_gaussianReal, integral_sq_gaussianReal_zero, integral_cube_gaussianReal_zero,
      integral_pow_four_gaussianReal_zero, integral_const, probReal_univ, one_smul]
    ring
  have hrew : ∀ w : Fin N → ℝ,
      (estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar cfg) (fun n ↦ a n + w n) -
        acSpectralPower p cfg Finset.univ uAAC) ^ 2 =
        (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, Y i (w i) * Y j (w j) := fun w ↦ by
    rw [hdiff_eq]
    have hlin : meanSquarePower (fun n ↦ a n + w n) - p.wireNoiseVar cfg - meanSquarePower a =
        (1 / (N : ℝ)) * ∑ i : Fin N, Y i (w i) := by
      unfold meanSquarePower
      have hv_eq : p.wireNoiseVar cfg = (1 / (N : ℝ)) * ∑ _i : Fin N, (v : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          p.wireNoiseVarNN_coe]
        field_simp [hNpos.ne']
      rw [hv_eq, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Y]; ring
    rw [hlin, mul_pow, one_div, inv_pow, ← one_div, sq (∑ i : Fin N, Y i (w i)),
      Finset.sum_mul_sum]
  simp_rw [hrew]
  rw [integral_const_mul]
  have hint_Ypair : ∀ i j : Fin N, Integrable (fun w : Fin N → ℝ ↦ Y i (w i) * Y j (w j)) P₀ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa [sq] using integrable_comp_eval (μ := fun _ : Fin N ↦ gaussianReal 0 v)
        (i := i) (hY_sq_int i)
    · exact integrable_mul_coord_pi_gaussianReal v hij (hY_meas i) (hY_meas j) (hY_int i) (hY_int j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_Ypair i j]
  have hdiag : ∀ i : Fin N,
      (∫ w : Fin N → ℝ, ∑ j : Fin N, Y i (w i) * Y j (w j) ∂P₀) =
        4 * (a i) ^ 2 * (v : ℝ) + 2 * (v : ℝ) ^ 2 := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint_Ypair i j, Finset.sum_eq_single i]
    · have hsq : (fun w : Fin N → ℝ ↦ Y i (w i) * Y i (w i)) = fun w ↦ (Y i (w i)) ^ 2 := by
        ext w; ring
      rw [hsq, integral_coord_pi_gaussianReal v i ((hY_meas i).pow_const 2), hY_sq i]
    · intro j _ hji
      rw [integral_mul_coord_pi_gaussianReal v hji.symm (hY_meas i) (hY_meas j),
        hY_zero i, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_a : ∑ i : Fin N, 4 * (a i) ^ 2 * (v : ℝ) =
      4 * (p.acDivider cfg) ^ 2 * (v : ℝ) * ((N : ℝ) * meanSquarePower uAAC) := by
    unfold meanSquarePower
    have hmul : (N : ℝ) * ((1 / (N : ℝ)) * ∑ i : Fin N, (uAAC i) ^ 2) =
        ∑ i : Fin N, (uAAC i) ^ 2 := by
      field_simp [hNpos.ne']
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [a]
    rw [p.wireACVoltage_eq]
    ring
  rw [hsum_a, p.wireNoiseVarNN_coe]
  field_simp [hNpos.ne']

private lemma chebyshev_deviation_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (μ : ℝ)
    (hint : Integrable (fun ω ↦ (f ω - μ) ^ 2) P) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ |f ω - μ|} ≤ (∫ ω, (f ω - μ) ^ 2 ∂P) / δ ^ 2 := by
  have hmeas : MeasurableSet {ω | δ ≤ |f ω - μ|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hf.sub measurable_const))
  have hle : ∫ _ω in {ω | δ ≤ |f ω - μ|}, (δ ^ 2 : ℝ) ∂P ≤ ∫ ω, (f ω - μ) ^ 2 ∂P :=
    (setIntegral_mono_on integrableOn_const hint.integrableOn hmeas fun ω hω ↦ by
      have hsq : δ ^ 2 ≤ |f ω - μ| ^ 2 := by
        have h1 : δ ≤ |f ω - μ| := hω
        nlinarith
      simpa [sq_abs] using hsq).trans
      (setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _))
  rw [setIntegral_const, smul_eq_mul] at hle
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).mpr hle

/-- Explicit Chebyshev lower bound on the full-band high-frequency attack's correct-guessing
probability for any `0 < R_L < R_H`, `N ≥ 1`, and nonzero AC signal `uAAC`. -/
theorem highFreqCorrectProb_univ_ge_chebyshev (p : KLJNParams) (hlt : p.rL < p.rH)
    {N : ℕ} [NeZero N] (uAAC : Fin N → ℝ) (hE : 0 < meanSquarePower uAAC) :
    1 - (((4 * ((p.acDivider .LH) ^ 2 + (p.acDivider .HL) ^ 2) * p.wireNoiseVar .LH *
        meanSquarePower uAAC + 4 * (p.wireNoiseVar .LH) ^ 2) / (2 * (N : ℝ))) /
        (p.resistorContrast * meanSquarePower uAAC) ^ 2) ≤
      highFreqCorrectProb p Finset.univ uAAC := by
  set E : ℝ := meanSquarePower uAAC
  set v : ℝ := p.wireNoiseVar .LH
  set δ : ℝ := p.resistorContrast * E
  have hE_spec : spectralAvg Finset.univ (powerSpectrum N uAAC) = E :=
    spectralAvg_univ_powerSpectrum_eq_meanSquarePower uAAC
  have hE_pos : 0 < spectralAvg Finset.univ (powerSpectrum N uAAC) := hE_spec.symm ▸ hE
  obtain ⟨_, _, hgapLH, hgapHL⟩ := acThreshold_separation p hlt Finset.univ uAAC hE_pos
  rw [hE_spec] at hgapLH hgapHL
  have hδ : 0 < δ := mul_pos (p.resistorContrast_pos hlt) hE
  have hm_est : ∀ c : ℝ, Measurable (estimatedACPower Finset.univ (fun _ : Fin N ↦ c)) := fun c ↦ by
    have hfun : estimatedACPower Finset.univ (fun _ : Fin N ↦ c) =
        fun u ↦ meanSquarePower u - c := funext fun u ↦ estimatedACPower_univ_const_eq c u
    rw [hfun]
    unfold meanSquarePower
    exact (measurable_const.mul (Finset.measurable_sum _ fun n _ ↦
      (measurable_pi_apply n).pow_const 2)).sub measurable_const
  have hint_sq : ∀ cfg : ResistorPair,
      Integrable (fun u : Fin N → ℝ ↦
        (estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar cfg) u -
          acSpectralPower p cfg Finset.univ uAAC) ^ 2)
        (p.wireSampleMeasure cfg uAAC) := fun cfg ↦ by
    set a : Fin N → ℝ := fun n ↦ p.wireACVoltage cfg (uAAC n)
    set vnn : ℝ≥0 := p.wireNoiseVarNN cfg
    set P₀ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 vnn
    have hmap : p.wireSampleMeasure cfg uAAC = P₀.map (fun w n ↦ a n + w n) := by
      rw [p.wireSampleMeasure_eq, map_pi_gaussianReal_add]
    have hm_add : Measurable fun (w : Fin N → ℝ) (n : Fin N) ↦ a n + w n :=
      measurable_pi_iff.mpr fun n ↦ measurable_const.add (measurable_pi_apply n)
    have hm_f : Measurable fun u : Fin N → ℝ ↦
        (estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar cfg) u -
          acSpectralPower p cfg Finset.univ uAAC) ^ 2 :=
      ((hm_est _).sub measurable_const).pow_const 2
    rw [hmap, integrable_map_measure hm_f.aestronglyMeasurable hm_add.aemeasurable]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    let Y : Fin N → (ℝ → ℝ) := fun n x ↦ 2 * a n * x + (x ^ 2 - (vnn : ℝ))
    have hrew : (fun w : Fin N → ℝ ↦
        (estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar cfg) (fun n ↦ a n + w n) -
          acSpectralPower p cfg Finset.univ uAAC) ^ 2) =
        fun w ↦ (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, Y i (w i) * Y j (w j) := by
      ext w
      rw [estimatedACPower_univ_const_eq]
      unfold acSpectralPower
      rw [spectralAvg_univ_powerSpectrum_eq_meanSquarePower]
      have hlin : meanSquarePower (fun n ↦ a n + w n) - p.wireNoiseVar cfg - meanSquarePower a =
          (1 / (N : ℝ)) * ∑ i : Fin N, Y i (w i) := by
        unfold meanSquarePower
        have hv_eq : p.wireNoiseVar cfg = (1 / (N : ℝ)) * ∑ _i : Fin N, (vnn : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            p.wireNoiseVarNN_coe]
          field_simp [hNpos.ne']
        rw [hv_eq, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [Y]; ring
      rw [hlin, mul_pow, one_div, inv_pow, ← one_div, sq (∑ i : Fin N, Y i (w i)),
        Finset.sum_mul_sum]
    change Integrable (fun w : Fin N → ℝ ↦
        (estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar cfg) (fun n ↦ a n + w n) -
          acSpectralPower p cfg Finset.univ uAAC) ^ 2) P₀
    rw [hrew]
    refine Integrable.const_mul (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ ?_) _
    have i1 := integrable_id_gaussianReal vnn
    have i2 := integrable_pow_gaussianReal 0 vnn 2
    have i3 := integrable_pow_gaussianReal 0 vnn 3
    have i4 := integrable_pow_gaussianReal 0 vnn 4
    have hY_int : ∀ n : Fin N, Integrable (Y n) (gaussianReal 0 vnn) := fun n ↦
      (i1.const_mul _).add (i2.sub (integrable_const _))
    by_cases hij : i = j
    · subst hij
      have hsq : (fun w : Fin N → ℝ ↦ Y i (w i) * Y i (w i)) = fun w ↦ (Y i (w i)) ^ 2 := by
        ext w; ring
      rw [hsq]
      have hY2 : Integrable (fun x : ℝ ↦ (Y i x) ^ 2) (gaussianReal 0 vnn) := by
        have hexp : (fun x : ℝ ↦ (Y i x) ^ 2) = fun x ↦
            4 * (a i) ^ 2 * x ^ 2 + 4 * a i * x ^ 3 - 4 * a i * (vnn : ℝ) * x +
              x ^ 4 - 2 * (vnn : ℝ) * x ^ 2 + (vnn : ℝ) ^ 2 := by
          ext x; dsimp only [Y]; ring
        rw [hexp]
        exact ((((((i2.const_mul _).add (i3.const_mul _)).sub (i1.const_mul _)).add i4).sub
          (i2.const_mul _)).add (integrable_const _))
      exact integrable_comp_eval (μ := fun _ : Fin N ↦ gaussianReal 0 vnn) (i := i) hY2
    · exact integrable_mul_coord_pi_gaussianReal vnn hij (by dsimp only [Y]; fun_prop)
        (by dsimp only [Y]; fun_prop) (hY_int i) (hY_int j)
  have hLH_err :
      (p.wireSampleMeasure .LH uAAC).real
        (highFreqCorrectEvent Finset.univ (fun _ ↦ p.wireNoiseVar .LH)
          (acThreshold p Finset.univ uAAC) .LH)ᶜ ≤
      ((4 * (p.acDivider .LH) ^ 2 * v * E + 2 * v ^ 2) / (N : ℝ)) / δ ^ 2 := by
    have hsub : (highFreqCorrectEvent Finset.univ (fun _ ↦ p.wireNoiseVar .LH)
          (acThreshold p Finset.univ uAAC) .LH)ᶜ ⊆
        {u : Fin N → ℝ | δ ≤ |estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar .LH) u -
          acSpectralPower p .LH Finset.univ uAAC|} := by
      intro u hu
      simp only [Set.mem_compl_iff, highFreqCorrectEvent, Set.mem_ofPred_eq, EveGuess.ofSecure_LH,
        highFreqGuess_eq_lh_iff, not_lt] at hu
      simp only [Set.mem_ofPred_eq]
      have h1 : δ ≤ acSpectralPower p .LH Finset.univ uAAC -
          estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar .LH) u := by linarith
      exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    have hmono := measureReal_mono (μ := p.wireSampleMeasure .LH uAAC) hsub
    have hcheb := chebyshev_deviation_bound (P := p.wireSampleMeasure .LH uAAC)
      (hm_est (p.wireNoiseVar .LH)) (acSpectralPower p .LH Finset.univ uAAC) (hint_sq .LH) hδ
    rw [variance_estimatedACPower_univ p .LH uAAC] at hcheb
    exact hmono.trans hcheb
  have hHL_err :
      (p.wireSampleMeasure .HL uAAC).real
        (highFreqCorrectEvent Finset.univ (fun _ ↦ p.wireNoiseVar .HL)
          (acThreshold p Finset.univ uAAC) .HL)ᶜ ≤
      ((4 * (p.acDivider .HL) ^ 2 * v * E + 2 * v ^ 2) / (N : ℝ)) / δ ^ 2 := by
    have hsub : (highFreqCorrectEvent Finset.univ (fun _ ↦ p.wireNoiseVar .HL)
          (acThreshold p Finset.univ uAAC) .HL)ᶜ ⊆
        {u : Fin N → ℝ | δ ≤ |estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar .HL) u -
          acSpectralPower p .HL Finset.univ uAAC|} := by
      intro u hu
      simp only [Set.mem_compl_iff, highFreqCorrectEvent, Set.mem_ofPred_eq, EveGuess.ofSecure_HL,
        highFreqGuess_eq_hl_iff, not_lt] at hu
      simp only [Set.mem_ofPred_eq]
      have h1 : δ ≤ estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar .HL) u -
          acSpectralPower p .HL Finset.univ uAAC := by linarith
      exact h1.trans (le_abs_self _)
    have hmono := measureReal_mono (μ := p.wireSampleMeasure .HL uAAC) hsub
    have hcheb := chebyshev_deviation_bound (P := p.wireSampleMeasure .HL uAAC)
      (hm_est (p.wireNoiseVar .HL)) (acSpectralPower p .HL Finset.univ uAAC) (hint_sq .HL) hδ
    have hvarHL := variance_estimatedACPower_univ p .HL uAAC
    conv_rhs at hvarHL => rw [← p.wireNoiseVar_LH_eq_HL]
    rw [hvarHL] at hcheb
    exact hmono.trans hcheb
  have hmLH : MeasurableSet (highFreqCorrectEvent (N := N) Finset.univ
      (fun _ ↦ p.wireNoiseVar .LH) (acThreshold p Finset.univ uAAC) .LH) := by
    have hset : highFreqCorrectEvent (N := N) Finset.univ (fun _ ↦ p.wireNoiseVar .LH)
        (acThreshold p Finset.univ uAAC) .LH =
        {u | acThreshold p Finset.univ uAAC <
          estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar .LH) u} := by
      ext u; simp [highFreqCorrectEvent, highFreqGuess_eq_lh_iff]
    rw [hset]
    exact measurableSet_lt measurable_const (hm_est _)
  have hmHL : MeasurableSet (highFreqCorrectEvent (N := N) Finset.univ
      (fun _ ↦ p.wireNoiseVar .HL) (acThreshold p Finset.univ uAAC) .HL) := by
    have hset : highFreqCorrectEvent (N := N) Finset.univ (fun _ ↦ p.wireNoiseVar .HL)
        (acThreshold p Finset.univ uAAC) .HL =
        {u | estimatedACPower Finset.univ (fun _ ↦ p.wireNoiseVar .HL) u <
          acThreshold p Finset.univ uAAC} := by
      ext u; simp [highFreqCorrectEvent, highFreqGuess_eq_hl_iff]
    rw [hset]
    exact measurableSet_lt (hm_est _) measurable_const
  have hcLH : (p.wireSampleMeasure .LH uAAC).real
      (highFreqCorrectEvent Finset.univ (fun _ ↦ p.wireNoiseVar .LH)
        (acThreshold p Finset.univ uAAC) .LH) =
      1 - (p.wireSampleMeasure .LH uAAC).real
        (highFreqCorrectEvent Finset.univ (fun _ ↦ p.wireNoiseVar .LH)
          (acThreshold p Finset.univ uAAC) .LH)ᶜ := by
    rw [measureReal_compl hmLH, probReal_univ]; ring
  have hcHL : (p.wireSampleMeasure .HL uAAC).real
      (highFreqCorrectEvent Finset.univ (fun _ ↦ p.wireNoiseVar .HL)
        (acThreshold p Finset.univ uAAC) .HL) =
      1 - (p.wireSampleMeasure .HL uAAC).real
        (highFreqCorrectEvent Finset.univ (fun _ ↦ p.wireNoiseVar .HL)
          (acThreshold p Finset.univ uAAC) .HL)ᶜ := by
    rw [measureReal_compl hmHL, probReal_univ]; ring
  unfold highFreqCorrectProb
  rw [hcLH, hcHL]
  have halg :
      (1 / 2 : ℝ) * (((4 * (p.acDivider .LH) ^ 2 * v * E + 2 * v ^ 2) / (N : ℝ)) / δ ^ 2) +
        (1 / 2 : ℝ) * (((4 * (p.acDivider .HL) ^ 2 * v * E + 2 * v ^ 2) / (N : ℝ)) / δ ^ 2) =
      ((4 * ((p.acDivider .LH) ^ 2 + (p.acDivider .HL) ^ 2) * v * E + 4 * v ^ 2) / (2 * (N : ℝ))) /
        δ ^ 2 := by
    ring
  linarith

/-- Low-noise vulnerability limit for the high-frequency attack (Section 4.3): for `0 < R_L < R_H`,
any `N ≥ 1`, and ANY AC waveform `uAAC` with positive mean-square energy `E_AAC > 0` (including
zero-mean high-frequency sinusoids!), Eve's high-frequency correct-guessing probability converges
to `1` as `T_eff → 0⁺` (`U_eff → 0⁺`). -/
theorem tendsto_highFreqCorrectProb_one_as_temp_zero (p : KLJNParams) (hlt : p.rL < p.rH)
    {N : ℕ} [NeZero N] (uAAC : Fin N → ℝ) (hE : 0 < meanSquarePower uAAC) :
    Tendsto (fun T : ℝ ↦ if hT : 0 < T then
        highFreqCorrectProb (p.withTemp T hT) Finset.univ uAAC else 0)
      (𝓝[>] 0) (𝓝 1) := by
  set E : ℝ := meanSquarePower uAAC
  set v₀ : ℝ := p.wireNoiseVar .LH
  set δ : ℝ := p.resistorContrast * E
  set c₁ : ℝ := 4 * ((p.acDivider .LH) ^ 2 + (p.acDivider .HL) ^ 2) * E
  let lb : ℝ → ℝ := fun T ↦
    1 - (((c₁ * ((T / p.tEff) * v₀) + 4 * ((T / p.tEff) * v₀) ^ 2) / (2 * (N : ℝ))) / δ ^ 2)
  have hlb : Tendsto lb (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous lb := by dsimp only [lb]; fun_prop
    have h0 : lb 0 = 1 := by simp [lb]
    rw [← h0]
    exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have hpos : 0 < T := hT
    rw [dite_eq_left hpos]
    have hcheb := highFreqCorrectProb_univ_ge_chebyshev (p.withTemp T hpos)
      (by simpa using hlt) uAAC hE
    rw [p.acDivider_withTemp .LH T hpos, p.acDivider_withTemp .HL T hpos,
      p.resistorContrast_withTemp T hpos, p.wireNoiseVar_withTemp .LH T hpos] at hcheb
    simpa only [lb, c₁, E, v₀, δ, mul_assoc, mul_left_comm, mul_comm] using hcheb
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have hpos : 0 < T := hT
    rw [dite_eq_left hpos]
    unfold highFreqCorrectProb
    set pT := p.withTemp T hpos
    have h1 : (pT.wireSampleMeasure .LH uAAC).real
        (highFreqCorrectEvent Finset.univ (fun _ ↦ pT.wireNoiseVar .LH)
          (acThreshold pT Finset.univ uAAC) .LH) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have h2 : (pT.wireSampleMeasure .HL uAAC).real
        (highFreqCorrectEvent Finset.univ (fun _ ↦ pT.wireNoiseVar .HL)
          (acThreshold pT Finset.univ uAAC) .HL) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith

/-! ### Section 7: Discrete Zero-Mean Sinusoidal Separation (Section 3.2 vs Section 3.1) -/

/-- Discrete sinusoidal AC waveform `u_n = A cos(2π m n / N)` with `m` integer cycles over `N`
samples (modeling Section 4.3 where `f_C = 500 Hz`, `f_A ∈ {2, 16, 32} kHz`, so
`m = f_A / f_C ∈ {4, 32, 64}`). -/
def discreteCosineWave (N m : ℕ) (A : ℝ) (n : Fin N) : ℝ :=
  A * Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (N : ℝ))

/-- A discrete sinusoidal tone with `1 ≤ m < N` complete cycles has identically zero sample mean
(causing the low-frequency threshold to vanish) yet strictly positive mean-square energy
`E_AAC ≥ A² / N > 0`, so the high-frequency spectral attack succeeds with `p_HF → 1` as
`T_eff → 0⁺`. -/
theorem discreteCosineWave_zero_mean_pos_energy {N m : ℕ} [NeZero N] (hm0 : 1 ≤ m) (hmN : m < N)
    {A : ℝ} (hA : A ≠ 0) :
    (∑ n : Fin N, discreteCosineWave N m A n) = 0 ∧
      0 < meanSquarePower (discreteCosineWave N m A) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
    have hz_ne : z ≠ 1 := by
      intro hz1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmk : (m : ℂ) / (N : ℂ) = (k : ℂ) :=
        mul_left_cancel₀ h2piI <| by linear_combination hk
      have hm_eq : (m : ℤ) = (N : ℤ) * k := by
        exact_mod_cast (show (m : ℂ) = (N : ℂ) * (k : ℂ) by rw [← hmk]; field_simp [hNne])
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hm_eq
      omega
    have hzN : z ^ N = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hNne]
      rw [harg]
      exact_mod_cast Complex.exp_int_mul_two_pi_mul_I (m : ℤ)
    have hsum_z : ∑ n : Fin N, z ^ (n : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ z ^ r), geom_sum_eq hz_ne, hzN, sub_self, zero_div]
    have hre := congrArg Complex.re hsum_z
    rw [Complex.re_sum, Complex.zero_re] at hre
    have hterm : ∀ n : Fin N, (z ^ (n : ℕ)).re =
        Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (N : ℝ)) := fun n ↦ by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
          ((2 * Real.pi * (m : ℝ) * (n : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    simp_rw [hterm] at hre
    unfold discreteCosineWave
    rw [← Finset.mul_sum, hre, mul_zero]
  · unfold meanSquarePower
    refine mul_pos (div_pos one_pos hNpos) ?_
    let idx0 : Fin N := ⟨0, NeZero.pos N⟩
    have hpos0 : 0 < (discreteCosineWave N m A idx0) ^ 2 := by
      unfold discreteCosineWave
      simp only [idx0, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
      exact sq_pos_of_ne_zero hA
    exact lt_of_lt_of_le hpos0
      (Finset.single_le_sum (fun n _ ↦ sq_nonneg (discreteCosineWave N m A n))
        (Finset.mem_univ idx0))

end Papers.arxiv_2005_11002
