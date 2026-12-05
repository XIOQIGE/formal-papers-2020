module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saulo Queiroz, João P. Vilela, Edmundo
   Monteiro, "Is FFT Fast Enough for Beyond-5G Communications?", arXiv:2012.07497 (v1),
   https://arxiv.org/abs/2012.07497v1, DOI: https://doi.org/10.1109/ACCESS.2022.3210519. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07497.SpectroComputational

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta

/-!
# FFT Throughput Nullification and the Nyquist--Fourier Sampling Trade-Off

Complete formalization under standard Lean axioms of Subsections II-B
and II-C of Queiroz, Vilela, and Monteiro, *Is FFT Fast Enough for
Beyond 5G Communications? A Throughput-Complexity Analysis for OFDM Signals*
(`arXiv:2012.07497v1`):

1. **Spectro-computational analysis of the FFT**:
   - Even/odd time-domain decimation (`evenHalf`, `oddHalf`) and exact Danielson--Lanczos
     butterfly identities (`dftFin_two_mul_lt`, `dftFin_two_mul_add`) backed by
     `ZMod.dft_two_mul_cast` and `ZMod.dft_two_mul_cast_add`.
   - Radix-2 Cooley--Tukey recurrence upper bound $T(2^i) \le 2^i (a i + T(1)) = O(2^i \cdot i)$
     and model complexity `fftModelComplexity` ($N \log_2 N$).
   - Asymptotic nullification of FFT spectro-computational throughput across constant-SNR
     constellations, power-of-two subcarriers $N = 2^i$, and unbounded-SNR constellations with
     at-least-linear $d$-bit multiplication cost, together with strict decrease for $N \ge 2$.
2. **Sampling-complexity Nyquist--Fourier trade-off**:
   - Strict decrease and zero limit of `nyquistInterval`, establishing `NyquistFourierTradeoff`.
   - Real-time symbol-duration upper bound $T_{DFT}(N) = O(1)$ under the Nyquist constraint.
   - Infeasibility of meeting the Nyquist interval asymptotically for any $\Omega(N)$ DFT
     algorithm and unconditionally for any family of exact `dftFin` or `unnormalizedIDFTFin`
     straight-line circuits, together with the realistic OFDM non-vacuity witness
     `spectroComputational_ofdm_witness`.

## Main declarations

* `Papers.arxiv_2012_07497.evenHalf`, `Papers.arxiv_2012_07497.oddHalf`,
  `Papers.arxiv_2012_07497.dftFin_two_mul_lt`, `Papers.arxiv_2012_07497.dftFin_two_mul_add`,
  `Papers.arxiv_2012_07497.danielsonLanczos_double_twiddle_counterexample`
* `Papers.arxiv_2012_07497.fftModelComplexity`,
  `Papers.arxiv_2012_07497.cooleyTukey_recurrence_le`,
  `Papers.arxiv_2012_07497.tendsto_scThroughputConst_zero_of_fft_lower`,
  `Papers.arxiv_2012_07497.tendsto_scThroughput_zero_of_fft_unbounded_snr`,
  `Papers.arxiv_2012_07497.strictAntiOn_scThroughputConst_fftModelComplexity`
* `Papers.arxiv_2012_07497.nyquistFourierTradeoff_of_omega_id`,
  `Papers.arxiv_2012_07497.isBigO_one_of_nyquist_deadline`,
  `Papers.arxiv_2012_07497.not_nyquist_deadline_of_omega_id`,
  `Papers.arxiv_2012_07497.not_nyquist_deadline_circuitInputReads`,
  `Papers.arxiv_2012_07497.not_nyquist_deadline_circuitGates`,
  `Papers.arxiv_2012_07497.spectroComputational_ofdm_witness`

## Source correspondence

* `pdft.tex` (`arXiv:2012.07497v1`, Subsections II-B & II-C,
  lines 399--611):
  - Eqs. -- & lines 420--431: `evenHalf`, `oddHalf`,
    `dftFin_two_mul_lt`, `dftFin_two_mul_add`, `fftModelComplexity`,
    `fftModelComplexity_two_pow`, `fftModelComplexity_recurrence`, `cooleyTukey_recurrence_le`,
    `cooleyTukey_recurrence_isBigO_two_pow_mul`.
  - Corollary 1 & Fig. 1: `tendsto_div_fftModelComplexity_zero`,
    `tendsto_ratio_zero_of_fft_lower`, `tendsto_scThroughputConst_zero_of_fft_lower`,
    `not_isSCScalable_and_not_nonNullifyingSC_of_fft_lower`,
    `tendsto_scThroughputConst_two_pow_zero_of_fft_lower`,
    `tendsto_scThroughput_zero_of_fft_unbounded_snr`,
    `tendsto_scThroughput_zero_of_tendsto_constellation_atTop`,
    `strictAntiOn_scThroughputConst_fftModelComplexity`.
  - Def. 2, Lemma 2 (,
    --), & Corollary 2:
    `nyquistInterval_eq_inv_ofdmBandwidth`, `strictAntiOn_nyquistInterval`,
    `tendsto_nyquistInterval_zero`, `nyquistFourierTradeoff_of_omega_id`,
    `nyquistFourierTradeoff_circuit`, `eventually_le_ofdmSymbolDuration_iff_nyquist_deadline`,
    `eventually_le_ofdmSymbolDuration_of_nyquist_deadline`, `isBigO_one_of_nyquist_deadline`,
    `not_isBigO_id_and_isBigO_one`, `not_nyquist_deadline_of_omega_id`,
    `not_nyquist_deadline_circuitInputReads`, `not_nyquist_deadline_circuitInputReads_idft`,
    `not_nyquist_deadline_circuitGates`.

## Formalization Notes

* In `pdft.tex` line 409, $O_k$ is written with the leading twiddle factor
  $e^{-j 2\pi k / N}$, whereas line 411 defines $O_k$ in prose as the $(N/2)$-point DFT of the
  odd-indexed time samples and Eqs. -- (lines
  416--417) multiply $O_k$ again by $e^{-j 2\pi k / N}$. Defining $O_k$ as the un-twiddled
  $(N/2)$-point odd-sample DFT matches line 411 and makes Eqs.  and
   exact (`dftFin_two_mul_lt`, `dftFin_two_mul_add`); see
  `danielsonLanczos_double_twiddle_counterexample` for $N = 4, k = 1$.
-/

public section

namespace Papers.arxiv_2012_07497

open scoped BigOperators ZMod

/-! ### Subsection II-B: Spectro-Computational Analysis of the FFT Algorithm -/

section FFTAnalysis

/-- Even-indexed time-domain half-array $t \mapsto Y_{2t}$ of a $(2M)$-point signal. -/
def evenHalf (M : ℕ) (Y : Fin (2 * M) → ℂ) (t : Fin M) : ℂ :=
  Y ⟨2 * t.val, by omega⟩

/-- Definitional equality for `evenHalf`. -/
theorem evenHalf_def (M : ℕ) (Y : Fin (2 * M) → ℂ) :
    evenHalf M Y = fun t : Fin M ↦ Y ⟨2 * t.val, by omega⟩ := by rfl

/-- Pointwise evaluation of `evenHalf`. -/
@[simp, grind =]
theorem evenHalf_apply (M : ℕ) (Y : Fin (2 * M) → ℂ) (t : Fin M) :
    evenHalf M Y t = Y ⟨2 * t.val, by omega⟩ := by rfl

/-- Odd-indexed time-domain half-array $t \mapsto Y_{2t+1}$ of a $(2M)$-point signal. -/
def oddHalf (M : ℕ) (Y : Fin (2 * M) → ℂ) (t : Fin M) : ℂ :=
  Y ⟨2 * t.val + 1, by omega⟩

/-- Definitional equality for `oddHalf`. -/
theorem oddHalf_def (M : ℕ) (Y : Fin (2 * M) → ℂ) :
    oddHalf M Y = fun t : Fin M ↦ Y ⟨2 * t.val + 1, by omega⟩ := by rfl

/-- Pointwise evaluation of `oddHalf`. -/
@[simp, grind =]
theorem oddHalf_apply (M : ℕ) (Y : Fin (2 * M) → ℂ) (t : Fin M) :
    oddHalf M Y t = Y ⟨2 * t.val + 1, by omega⟩ := by rfl

private lemma evenSubsignal_eq_evenHalf (M : ℕ) [NeZero M] (Y : Fin (2 * M) → ℂ) :
    ZMod.evenSubsignal (fun t : ZMod (2 * M) ↦ Y ⟨t.val, t.val_lt⟩) =
      fun t : ZMod M ↦ evenHalf M Y ⟨t.val, t.val_lt⟩ := by
  ext t
  rw [ZMod.evenSubsignal_apply, evenHalf_apply]
  have hlt : 2 * t.val < 2 * M := by have := t.val_lt; omega
  have hcast : (2 * (t.val : ZMod (2 * M))) = ((2 * t.val : ℕ) : ZMod (2 * M)) := by
    push_cast; rfl
  refine congrArg Y (Fin.ext ?_)
  change (2 * (t.val : ZMod (2 * M))).val = 2 * t.val
  rw [hcast, ZMod.val_natCast_of_lt hlt]

private lemma oddSubsignal_eq_oddHalf (M : ℕ) [NeZero M] (Y : Fin (2 * M) → ℂ) :
    ZMod.oddSubsignal (fun t : ZMod (2 * M) ↦ Y ⟨t.val, t.val_lt⟩) =
      fun t : ZMod M ↦ oddHalf M Y ⟨t.val, t.val_lt⟩ := by
  ext t
  rw [ZMod.oddSubsignal_apply, oddHalf_apply]
  have hlt : 2 * t.val + 1 < 2 * M := by have := t.val_lt; omega
  have hcast : (2 * (t.val : ZMod (2 * M)) + 1) = ((2 * t.val + 1 : ℕ) : ZMod (2 * M)) := by
    push_cast; rfl
  refine congrArg Y (Fin.ext ?_)
  change (2 * (t.val : ZMod (2 * M)) + 1).val = 2 * t.val + 1
  rw [hcast, ZMod.val_natCast_of_lt hlt]

private lemma stdAddChar_neg_natCast_two_mul (M : ℕ) [NeZero M] (k : ℕ) :
    ZMod.stdAddChar (-(k : ZMod (2 * M))) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ((k : ℂ) / ((2 * M : ℕ) : ℂ))) := by
  rw [show -(k : ZMod (2 * M)) = (((-(k : ℤ)) : ℤ) : ZMod (2 * M)) by push_cast; ring,
    ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

/-- Lower-half Danielson--Lanczos butterfly identity on `dftFin`: for $0 \le k < M$,
$X_k = E_k + e^{-2\pi i k / (2M)} O_k$, where $E = \mathrm{dftFin}\,M\,(\mathrm{evenHalf}\,M\,Y)$
and $O = \mathrm{dftFin}\,M\,(\mathrm{oddHalf}\,M\,Y)$. -/
theorem dftFin_two_mul_lt (M : ℕ) [NeZero M] (Y : Fin (2 * M) → ℂ) {k : ℕ} (hk : k < M) :
    dftFin (2 * M) Y ⟨k, by omega⟩ =
      dftFin M (evenHalf M Y) ⟨k, hk⟩ +
        Complex.exp (-2 * ↑Real.pi * Complex.I * ((k : ℂ) / ((2 * M : ℕ) : ℂ))) *
          dftFin M (oddHalf M Y) ⟨k, hk⟩ := by
  rw [dftFin_apply, dftFin_apply, dftFin_apply]
  let f : ZMod (2 * M) → ℂ := fun t ↦ Y ⟨t.val, t.val_lt⟩
  have hkval : ((k : ZMod M).val) = k := ZMod.val_natCast_of_lt hk
  have hdl := ZMod.dft_two_mul_cast f (k : ZMod M)
  rw [hkval, evenSubsignal_eq_evenHalf M Y, oddSubsignal_eq_oddHalf M Y,
    stdAddChar_neg_natCast_two_mul M k, smul_eq_mul] at hdl
  exact hdl

/-- Upper-half Danielson--Lanczos butterfly identity on `dftFin`: for $0 \le k < M$,
$X_{k+M} = E_k - e^{-2\pi i k / (2M)} O_k$, where
$E = \mathrm{dftFin}\,M\,(\mathrm{evenHalf}\,M\,Y)$ and
$O = \mathrm{dftFin}\,M\,(\mathrm{oddHalf}\,M\,Y)$. -/
theorem dftFin_two_mul_add (M : ℕ) [NeZero M] (Y : Fin (2 * M) → ℂ) {k : ℕ} (hk : k < M) :
    dftFin (2 * M) Y ⟨k + M, by omega⟩ =
      dftFin M (evenHalf M Y) ⟨k, hk⟩ -
        Complex.exp (-2 * ↑Real.pi * Complex.I * ((k : ℂ) / ((2 * M : ℕ) : ℂ))) *
          dftFin M (oddHalf M Y) ⟨k, hk⟩ := by
  rw [dftFin_apply, dftFin_apply, dftFin_apply]
  let f : ZMod (2 * M) → ℂ := fun t ↦ Y ⟨t.val, t.val_lt⟩
  have hkval : ((k : ZMod M).val) = k := ZMod.val_natCast_of_lt hk
  have hdl := ZMod.dft_two_mul_cast_add f (k : ZMod M)
  rw [hkval, evenSubsignal_eq_evenHalf M Y, oddSubsignal_eq_oddHalf M Y,
    stdAddChar_neg_natCast_two_mul M k, smul_eq_mul] at hdl
  exact hdl

/-- Concrete $N = 2 \cdot 2 = 4$, $k = 1$ verification showing that multiplying the odd-half DFT
by $e^{-2\pi i k / N}$ twice (once inside the definition of $O_k$ and once in the butterfly sum)
differs from `dftFin (2 * 2) Y 1` on $Y = (0, 1, 0, 0)$. -/
theorem danielsonLanczos_double_twiddle_counterexample :
    let Y : Fin (2 * 2) → ℂ := ![0, 1, 0, 0]
    let ω : ℂ := Complex.exp (-2 * ↑Real.pi * Complex.I * ((1 : ℂ) / (4 : ℂ)))
    dftFin 2 (evenHalf 2 Y) ⟨1, by omega⟩ + ω * (ω * dftFin 2 (oddHalf 2 Y) ⟨1, by omega⟩) ≠
      dftFin (2 * 2) Y ⟨1, by omega⟩ := by
  intro Y ω
  have hdl := dftFin_two_mul_lt 2 Y (k := 1) (by omega)
  have hω_cast : Complex.exp (-2 * ↑Real.pi * Complex.I * (((1 : ℕ) : ℂ) / ((2 * 2 : ℕ) : ℂ))) =
      ω := by
    dsimp [ω]; congr 1; norm_num
  rw [hω_cast] at hdl
  have hodd : dftFin 2 (oddHalf 2 Y) ⟨1, by omega⟩ = 1 := by
    rw [dftFin_apply_eq_sum_range 2 (oddHalf 2 Y) (by omega), Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [Y, oddHalf]
  have hω : ω = -Complex.I := by
    dsimp [ω]
    have hexp : (-2 * ↑Real.pi * Complex.I * ((1 : ℂ) / (4 : ℂ))) =
        -(↑Real.pi / 2 * Complex.I) := by ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hdl, hodd, hω]
  intro heq
  have hsub := add_left_cancel heq
  have hi : (-Complex.I) * ((-Complex.I) * 1) = (-1 : ℂ) := by simp
  rw [hi, mul_one] at hsub
  have him := congrArg Complex.im hsub
  norm_num at him

/-- Canonical FFT complexity function $T_{FFT}(N) = N \log_2 N$. -/
noncomputable def fftModelComplexity (N : ℕ) : ℝ :=
  (N : ℝ) * (Real.log N / Real.log 2)

/-- Definitional equality for `fftModelComplexity`. -/
theorem fftModelComplexity_def :
    fftModelComplexity = fun N : ℕ ↦ (N : ℝ) * (Real.log N / Real.log 2) := by rfl

/-- Pointwise evaluation of `fftModelComplexity`. -/
@[simp, grind =]
theorem fftModelComplexity_apply (N : ℕ) :
    fftModelComplexity N = (N : ℝ) * (Real.log N / Real.log 2) := by rfl

/-- On powers of two $N = 2^i$, `fftModelComplexity (2 ^ i) = 2^i \cdot i`. -/
theorem fftModelComplexity_two_pow (i : ℕ) :
    fftModelComplexity (2 ^ i) = (2 ^ i : ℝ) * (i : ℝ) := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [fftModelComplexity_apply, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ hlog2]

/-- Exact radix-2 recurrence satisfied by `fftModelComplexity` on powers of two. -/
theorem fftModelComplexity_recurrence (i : ℕ) :
    fftModelComplexity (2 ^ (i + 1)) = (2 ^ (i + 1) : ℝ) + 2 * fftModelComplexity (2 ^ i) := by
  rw [fftModelComplexity_two_pow, fftModelComplexity_two_pow]; push_cast; ring

/-- Closed-form inductive upper bound $T(2^i) \le 2^i (a i + T(1))$ for any radix-2 Cooley--Tukey
recurrence $T(2^{i+1}) \le a \cdot 2^{i+1} + 2 T(2^i)$. -/
theorem cooleyTukey_recurrence_le {T : ℕ → ℝ} {a : ℝ}
    (hrec : ∀ i : ℕ, T (2 ^ (i + 1)) ≤ a * (2 ^ (i + 1) : ℝ) + 2 * T (2 ^ i)) (i : ℕ) :
    T (2 ^ i) ≤ (2 ^ i : ℝ) * (a * (i : ℝ) + T 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc T (2 ^ (i + 1))
        ≤ a * (2 ^ (i + 1) : ℝ) + 2 * T (2 ^ i) := hrec i
      _ ≤ a * (2 ^ (i + 1) : ℝ) + 2 * ((2 ^ i : ℝ) * (a * (i : ℝ) + T 1)) := by linarith
      _ = (2 ^ (i + 1) : ℝ) * (a * ((i + 1 : ℕ) : ℝ) + T 1) := by push_cast; ring

/-- Any nonnegative radix-2 Cooley--Tukey recurrence grows as $O(2^i \cdot i)$ in the exponent
$i$. -/
theorem cooleyTukey_recurrence_isBigO_two_pow_mul {T : ℕ → ℝ} {a : ℝ}
    (hnonneg : ∀ i : ℕ, 0 ≤ T (2 ^ i))
    (hrec : ∀ i : ℕ, T (2 ^ (i + 1)) ≤ a * (2 ^ (i + 1) : ℝ) + 2 * T (2 ^ i)) :
    (fun i : ℕ ↦ T (2 ^ i)) =O[Filter.atTop] (fun i : ℕ ↦ (2 ^ i : ℝ) * (i : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (|a| + |T 1|) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with i hi
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi_nonneg : 0 ≤ (i : ℝ) := by positivity
  have h2_nonneg : 0 ≤ (2 ^ i : ℝ) := by positivity
  rw [Real.norm_of_nonneg (hnonneg i), Real.norm_of_nonneg (mul_nonneg h2_nonneg hi_nonneg)]
  have hlin : a * (i : ℝ) + T 1 ≤ (|a| + |T 1|) * (i : ℝ) := by
    calc a * (i : ℝ) + T 1
        ≤ |a| * (i : ℝ) + |T 1| * 1 := add_le_add (mul_le_mul_of_nonneg_right (le_abs_self a)
          hi_nonneg) (by rw [mul_one]; exact le_abs_self (T 1))
      _ ≤ |a| * (i : ℝ) + |T 1| * (i : ℝ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hi_ge1 (abs_nonneg _))
      _ = (|a| + |T 1|) * (i : ℝ) := by ring
  calc T (2 ^ i)
      ≤ (2 ^ i : ℝ) * (a * (i : ℝ) + T 1) := cooleyTukey_recurrence_le hrec i
    _ ≤ (2 ^ i : ℝ) * ((|a| + |T 1|) * (i : ℝ)) := mul_le_mul_of_nonneg_left hlin h2_nonneg
    _ = (|a| + |T 1|) * ((2 ^ i : ℝ) * (i : ℝ)) := by ring

/-- Fundamental asymptotic nullification $\lim_{N\to\infty} \frac{N}{N \log_2 N} = 0$. -/
theorem tendsto_div_fftModelComplexity_zero :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) * (Real.log N / Real.log 2)))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun N : ℕ ↦ Real.log 2 * (Real.log (N : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hlog).const_mul (Real.log 2)
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  field_simp [hN0]

/-- For any complexity $T_{FFT} \ge 0$ of order $\Omega(N \log_2 N)$ (`fftModelComplexity =O
T_FFT`), the ratio $N / T_{FFT}(N)$ tends to $0$ as $N \to \infty$. -/
theorem tendsto_ratio_zero_of_fft_lower {T_FFT : ℕ → ℝ}
    (hnonneg : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ T_FFT N)
    (hΩ : fftModelComplexity =O[Filter.atTop] T_FFT) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / T_FFT N) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hev⟩ := Asymptotics.isBigO_iff'.mp hΩ
  have hupper : Filter.Tendsto
      (fun N : ℕ ↦ C * ((N : ℝ) / ((N : ℝ) * (Real.log N / Real.log 2))))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_div_fftModelComplexity_zero.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hnonneg] with N hN
    exact div_nonneg (Nat.cast_nonneg N) hN
  · filter_upwards [hnonneg, hev, Filter.eventually_ge_atTop 2] with N hN hCN hN2
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hfft_pos : 0 < fftModelComplexity N :=
      mul_pos (by positivity) (div_pos (Real.log_pos hN_gt1) (Real.log_pos (by norm_num)))
    rw [Real.norm_of_nonneg hfft_pos.le, Real.norm_of_nonneg hN] at hCN
    calc (N : ℝ) / T_FFT N
        = (C * (N : ℝ)) / (C * T_FFT N) := by field_simp [hC.ne']
      _ ≤ (C * (N : ℝ)) / fftModelComplexity N :=
          div_le_div_of_nonneg_left (by positivity) hfft_pos hCN
      _ = C * ((N : ℝ) / ((N : ℝ) * (Real.log N / Real.log 2))) := by
          rw [fftModelComplexity_apply, mul_div_assoc]

/-- Constant-constellation spectro-computational throughput nullifies as $N \to \infty$ for any
nonnegative $\Omega(N \log_2 N)$ FFT algorithm. -/
theorem tendsto_scThroughputConst_zero_of_fft_lower {T_FFT : ℕ → ℝ}
    (hnonneg : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ T_FFT N)
    (hΩ : fftModelComplexity =O[Filter.atTop] T_FFT) (d c : ℝ) :
    Filter.Tendsto (scThroughputConst T_FFT d c) Filter.atTop (nhds 0) := by
  have hmul := (tendsto_ratio_zero_of_fft_lower hnonneg hΩ).const_mul (d / c)
  rw [mul_zero] at hmul
  exact hmul.congr fun N ↦ (scThroughputConst_eq_mul_div T_FFT d c N).symm

/-- No nonnegative $\Omega(N \log_2 N)$ FFT algorithm satisfies `IsSCScalable` or
`NonNullifyingSC`. -/
theorem not_isSCScalable_and_not_nonNullifyingSC_of_fft_lower {T_FFT : ℕ → ℝ}
    (hnonneg : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ T_FFT N)
    (hΩ : fftModelComplexity =O[Filter.atTop] T_FFT) (d c : ℝ) :
    ¬ IsSCScalable T_FFT ∧ ¬ NonNullifyingSC T_FFT d c := by
  rw [isSCScalable_iff, nonNullifyingSC_iff]
  constructor
  · rintro ⟨L, hL, htend⟩
    linarith [tendsto_nhds_unique htend (tendsto_ratio_zero_of_fft_lower hnonneg hΩ)]
  · rintro ⟨k, hk, hev⟩
    linarith [ge_of_tendsto (tendsto_scThroughputConst_zero_of_fft_lower hnonneg hΩ d c) hev]

/-- Along radix-2 sizes $N = 2^i$, any nonnegative complexity of order $\Omega(2^i \cdot i)$ has
spectro-computational throughput converging to $0$ as $i \to \infty$. -/
theorem tendsto_scThroughputConst_two_pow_zero_of_fft_lower {T_FFT : ℕ → ℝ}
    (hnonneg : ∀ᶠ i : ℕ in Filter.atTop, 0 ≤ T_FFT (2 ^ i))
    (hΩ : (fun i : ℕ ↦ (2 ^ i : ℝ) * (i : ℝ)) =O[Filter.atTop] (fun i : ℕ ↦ T_FFT (2 ^ i)))
    (d c : ℝ) :
    Filter.Tendsto (fun i : ℕ ↦ scThroughputConst T_FFT d c (2 ^ i)) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hev⟩ := Asymptotics.isBigO_iff'.mp hΩ
  have hratio : Filter.Tendsto (fun i : ℕ ↦ ((2 ^ i : ℕ) : ℝ) / T_FFT (2 ^ i))
      Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun i : ℕ ↦ C * (i : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [hnonneg] with i hi
      exact div_nonneg (Nat.cast_nonneg _) hi
    · filter_upwards [hnonneg, hev, Filter.eventually_ge_atTop 1] with i hi hCi hi1
      have hpos : 0 < (2 ^ i : ℝ) * (i : ℝ) := mul_pos (by positivity) (Nat.cast_pos.mpr hi1)
      rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg hi] at hCi
      have h2_ne : (2 ^ i : ℝ) ≠ 0 := by positivity
      calc ((2 ^ i : ℕ) : ℝ) / T_FFT (2 ^ i)
          = (C * (2 ^ i : ℝ)) / (C * T_FFT (2 ^ i)) := by push_cast; field_simp [hC.ne']
        _ ≤ (C * (2 ^ i : ℝ)) / ((2 ^ i : ℝ) * (i : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hpos hCi
        _ = C * (i : ℝ)⁻¹ := by field_simp [h2_ne]
  have hmul := hratio.const_mul (d / c)
  rw [mul_zero] at hmul
  exact hmul.congr fun i ↦ (scThroughputConst_eq_mul_div T_FFT d c (2 ^ i)).symm

/-- Unbounded-SNR FFT nullification: even when constellation size $M(N) \ge 1$ grows arbitrarily
with $N$, if $d$-bit complex multiplication requires at least linear work ($T_{MULT}(d) \ge
\beta d$ for $d > 0$ with $\beta > 0$), the spectro-computational throughput of any nonnegative
$\Omega(N \log_2 N)$ FFT algorithm still converges to $0$ as $N \to \infty$. -/
theorem tendsto_scThroughput_zero_of_fft_unbounded_snr {T_FFT : ℕ → ℝ} {T_MULT : ℝ → ℝ}
    {M : ℕ → ℝ} {β : ℝ}
    (hnonneg : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ T_FFT N)
    (hΩ : fftModelComplexity =O[Filter.atTop] T_FFT)
    (hβ : 0 < β) (hmult : ∀ d : ℝ, 0 < d → β * d ≤ T_MULT d)
    (hM : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ M N) :
    Filter.Tendsto (fun N : ℕ ↦ scThroughput T_FFT T_MULT (M N) N) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hev⟩ := Asymptotics.isBigO_iff'.mp hΩ
  have hupper : Filter.Tendsto
      (fun N : ℕ ↦ (C / β) * ((N : ℝ) / ((N : ℝ) * (Real.log N / Real.log 2))))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_div_fftModelComplexity_zero.const_mul (C / β)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hnonneg, hM] with N hTN hMN
    rw [scThroughput_apply, ofdmSymbolBits_def]
    rcases lt_or_eq_of_le hMN with hgt | heq
    · have hd : 0 < Real.log (M N) / Real.log 2 :=
        div_pos (Real.log_pos hgt) (Real.log_pos (by norm_num))
      have hm_pos : 0 < T_MULT (Real.log (M N) / Real.log 2) :=
        (mul_pos hβ hd).trans_le (hmult _ hd)
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg N) hd.le) (mul_nonneg hm_pos.le hTN)
    · simp [← heq]
  · filter_upwards [hnonneg, hev, hM, Filter.eventually_ge_atTop 2] with N hTN hCN hMN hN2
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hfft_pos : 0 < fftModelComplexity N :=
      mul_pos (by positivity) (div_pos (Real.log_pos hN_gt1) (Real.log_pos (by norm_num)))
    rw [scThroughput_apply, ofdmSymbolBits_def]
    rcases lt_or_eq_of_le hMN with hgt | heq
    · set d : ℝ := Real.log (M N) / Real.log 2
      have hd : 0 < d := div_pos (Real.log_pos hgt) (Real.log_pos (by norm_num))
      rw [Real.norm_of_nonneg hfft_pos.le, Real.norm_of_nonneg hTN] at hCN
      have hm_ge : β * d ≤ T_MULT d := hmult d hd
      have hden_ge : (β * d) * fftModelComplexity N ≤ C * (T_MULT d * T_FFT N) := by
        calc (β * d) * fftModelComplexity N
            ≤ (β * d) * (C * T_FFT N) := mul_le_mul_of_nonneg_left hCN (mul_pos hβ hd).le
          _ = C * ((β * d) * T_FFT N) := by ring
          _ ≤ C * (T_MULT d * T_FFT N) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_ge hTN) hC.le
      calc (N : ℝ) * d / (T_MULT d * T_FFT N)
          = (C * ((N : ℝ) * d)) / (C * (T_MULT d * T_FFT N)) := by field_simp [hC.ne']
        _ ≤ (C * ((N : ℝ) * d)) / ((β * d) * fftModelComplexity N) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos hβ hd) hfft_pos) hden_ge
        _ = (C / β) * ((N : ℝ) / ((N : ℝ) * (Real.log N / Real.log 2))) := by
            rw [fftModelComplexity_apply]
            field_simp [hd.ne', hβ.ne']
    · rw [← heq, Real.log_one, zero_div, mul_zero, zero_div]
      exact mul_nonneg (div_pos hC hβ).le
        (div_nonneg (Nat.cast_nonneg N) hfft_pos.le)

/-- Pure asymptotic unbounded-SNR FFT nullification: if $M(N) \to \infty$ and multiplication
complexity satisfies $(d \mapsto d) = O(T_{MULT}(d))$ with $T_{MULT}(d) \ge 0$ eventually, then
`scThroughput T_FFT T_MULT (M N) N` tends to $0$ for any nonnegative $\Omega(N \log_2 N)$ FFT. -/
theorem tendsto_scThroughput_zero_of_tendsto_constellation_atTop {T_FFT : ℕ → ℝ} {T_MULT : ℝ → ℝ}
    {M : ℕ → ℝ}
    (hnonneg : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ T_FFT N)
    (hΩ : fftModelComplexity =O[Filter.atTop] T_FFT)
    (hmult_nonneg : ∀ᶠ d : ℝ in Filter.atTop, 0 ≤ T_MULT d)
    (hmult_Ω : (fun d : ℝ ↦ d) =O[Filter.atTop] T_MULT)
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun N : ℕ ↦ scThroughput T_FFT T_MULT (M N) N) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hevT⟩ := Asymptotics.isBigO_iff'.mp hΩ
  obtain ⟨K, hK, hevM⟩ := Asymptotics.isBigO_iff'.mp hmult_Ω
  have hd_atTop : Filter.Tendsto (fun N : ℕ ↦ Real.log (M N) / Real.log 2)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const (inv_pos.mpr (Real.log_pos (by norm_num)))
      (Real.tendsto_log_atTop.comp hM)
  have hev_d_pos : ∀ᶠ N : ℕ in Filter.atTop, 0 < Real.log (M N) / Real.log 2 :=
    hd_atTop.eventually_gt_atTop 0
  have hev_mult_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ T_MULT (Real.log (M N) / Real.log 2) :=
    hd_atTop.eventually hmult_nonneg
  have hev_mult_lb : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (M N) / Real.log 2‖ ≤ K * ‖T_MULT (Real.log (M N) / Real.log 2)‖ :=
    hd_atTop.eventually hevM
  have hupper : Filter.Tendsto
      (fun N : ℕ ↦ (C * K) * ((N : ℝ) / ((N : ℝ) * (Real.log N / Real.log 2))))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_div_fftModelComplexity_zero.const_mul (C * K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hnonneg, hev_d_pos, hev_mult_nn] with N hTN hd hm
    rw [scThroughput_apply, ofdmSymbolBits_def]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg N) hd.le) (mul_nonneg hm hTN)
  · filter_upwards [hnonneg, hevT, hev_d_pos, hev_mult_nn, hev_mult_lb,
      Filter.eventually_ge_atTop 2] with N hTN hCN hd hm hKm hN2
    set d : ℝ := Real.log (M N) / Real.log 2
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hfft_pos : 0 < fftModelComplexity N :=
      mul_pos (by positivity) (div_pos (Real.log_pos hN_gt1) (Real.log_pos (by norm_num)))
    rw [Real.norm_of_nonneg hfft_pos.le, Real.norm_of_nonneg hTN] at hCN
    rw [Real.norm_of_nonneg hd.le, Real.norm_of_nonneg hm] at hKm
    have hden_ge : d * fftModelComplexity N ≤ (C * K) * (T_MULT d * T_FFT N) := by
      calc d * fftModelComplexity N
          ≤ (K * T_MULT d) * (C * T_FFT N) := mul_le_mul hKm hCN hfft_pos.le (by positivity)
        _ = (C * K) * (T_MULT d * T_FFT N) := by ring
    rw [scThroughput_apply, ofdmSymbolBits_def]
    change (N : ℝ) * d / (T_MULT d * T_FFT N) ≤ _
    have hCK : 0 < C * K := mul_pos hC hK
    calc (N : ℝ) * d / (T_MULT d * T_FFT N)
        = ((C * K) * ((N : ℝ) * d)) / ((C * K) * (T_MULT d * T_FFT N)) := by
          field_simp [hCK.ne']
      _ ≤ ((C * K) * ((N : ℝ) * d)) / (d * fftModelComplexity N) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hd hfft_pos) hden_ge
      _ = (C * K) * ((N : ℝ) / ((N : ℝ) * (Real.log N / Real.log 2))) := by
          rw [fftModelComplexity_apply]
          field_simp [hd.ne']

/-- For every fixed modulation ($d > 0$, $c > 0$), increasing the number of subcarriers $N \ge 2$
strictly decreases the model FFT throughput `scThroughputConst fftModelComplexity d c N`. -/
theorem strictAntiOn_scThroughputConst_fftModelComplexity {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    StrictAntiOn (scThroughputConst fftModelComplexity d c) (Set.Ici 2) := by
  intro N₁ hN₁ N₂ hN₂ hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN₁_gt1 : (1 : ℝ) < (N₁ : ℝ) := by
    have : 2 ≤ N₁ := hN₁
    exact_mod_cast (show 1 < N₁ by omega)
  have hN₁_ne : (N₁ : ℝ) ≠ 0 := by positivity
  have hN₂_ne : (N₂ : ℝ) ≠ 0 := by
    have : 2 ≤ N₂ := hN₂
    positivity
  have hsimp₁ : scThroughputConst fftModelComplexity d c N₁ =
      (d * Real.log 2) / (c * Real.log N₁) := by
    rw [scThroughputConst_apply, fftModelComplexity_apply]
    field_simp [hN₁_ne, hlog2.ne']
  have hsimp₂ : scThroughputConst fftModelComplexity d c N₂ =
      (d * Real.log 2) / (c * Real.log N₂) := by
    rw [scThroughputConst_apply, fftModelComplexity_apply]
    field_simp [hN₂_ne, hlog2.ne']
  rw [hsimp₁, hsimp₂]
  have hlog_lt : Real.log N₁ < Real.log N₂ :=
    Real.log_lt_log (by positivity) (Nat.cast_lt.mpr hlt)
  exact div_lt_div_of_pos_left (mul_pos hd hlog2)
    (mul_pos hc (Real.log_pos hN₁_gt1)) (mul_lt_mul_of_pos_left hlog_lt hc)

end FFTAnalysis

/-! ### Subsection II-C: The Sampling-Complexity Nyquist--Fourier Trade-Off -/

section NyquistFourier

/-- The Nyquist sampling interval equals the reciprocal of the OFDM signal bandwidth $W_{OFDM} =
N \Delta f$. -/
theorem nyquistInterval_eq_inv_ofdmBandwidth (N : ℕ) (Δf : ℝ) :
    nyquistInterval N Δf = 1 / ofdmBandwidth N Δf := by
  rw [nyquistInterval_apply, ofdmBandwidth_apply]

/-- For fixed subcarrier spacing $\Delta f > 0$, `nyquistInterval N Δf` strictly decreases on
$N \ge 1$. -/
theorem strictAntiOn_nyquistInterval {Δf : ℝ} (hΔf : 0 < Δf) :
    StrictAntiOn (fun N : ℕ ↦ nyquistInterval N Δf) (Set.Ici 1) := by
  intro N₁ hN₁ N₂ _ hlt
  dsimp only
  rw [nyquistInterval_apply, nyquistInterval_apply]
  exact one_div_lt_one_div_of_lt (mul_pos (Nat.cast_pos.mpr hN₁) hΔf)
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hΔf)

/-- For fixed subcarrier spacing $\Delta f > 0$, `nyquistInterval N Δf` converges to $0$ as
$N \to \infty$. -/
theorem tendsto_nyquistInterval_zero {Δf : ℝ} (hΔf : 0 < Δf) :
    Filter.Tendsto (fun N : ℕ ↦ nyquistInterval N Δf) Filter.atTop (nhds 0) := by
  have hbw : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * Δf) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hΔf tendsto_natCast_atTop_atTop
  exact (tendsto_inv_atTop_zero.comp hbw).congr fun N ↦ by simp [nyquistInterval_apply, one_div]

/-- Every $\Omega(N)$ DFT complexity function satisfies `NyquistFourierTradeoff Δf T_DFT` whenever
$\Delta f > 0$. -/
theorem nyquistFourierTradeoff_of_omega_id {Δf : ℝ} (hΔf : 0 < Δf) {T_DFT : ℕ → ℝ}
    (hΩ : (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] T_DFT) :
    NyquistFourierTradeoff Δf T_DFT :=
  (nyquistFourierTradeoff_iff Δf T_DFT).mpr
    ⟨hΔf, hΩ, strictAntiOn_nyquistInterval hΔf, tendsto_nyquistInterval_zero hΔf⟩

/-- Unconditional circuit trade-off: for $\Delta f > 0$, any family of straight-line circuits
computing `dftFin` exhibits `NyquistFourierTradeoff` in both input reads and gate count. -/
theorem nyquistFourierTradeoff_circuit {Δf : ℝ} (hΔf : 0 < Δf)
    (C : (N : ℕ) → [NeZero N] → ArithCircuit N)
    (hC : ∀ (N : ℕ) [NeZero N] (Y : Fin N → ℂ), (C N).eval Y = dftFin N Y) :
    NyquistFourierTradeoff Δf (circuitInputReadComplexity C) ∧
      NyquistFourierTradeoff Δf (circuitGateComplexity C) :=
  ⟨nyquistFourierTradeoff_of_omega_id hΔf (isBigO_id_circuitInputReadComplexity C hC),
    nyquistFourierTradeoff_of_omega_id hΔf (isBigO_id_circuitGateComplexity C hC)⟩

/-- Meeting the real-time Nyquist deadline $T_{DFT}(N) \le N \cdot T_{NYQ}$ eventually is
equivalent to $T_{DFT}(N) \le T_{SYM}$ eventually. -/
theorem eventually_le_ofdmSymbolDuration_iff_nyquist_deadline (T_DFT : ℕ → ℝ) (Δf : ℝ) :
    (∀ᶠ N : ℕ in Filter.atTop, T_DFT N ≤ ofdmSymbolDuration Δf) ↔
      (∀ᶠ N : ℕ in Filter.atTop, T_DFT N ≤ (N : ℝ) * nyquistInterval N Δf) := by
  constructor <;> intro h
  · filter_upwards [h, Filter.eventually_gt_atTop 0] with N hN hpos
    rwa [mul_nyquistInterval_eq_ofdmSymbolDuration hpos Δf]
  · filter_upwards [h, Filter.eventually_gt_atTop 0] with N hN hpos
    rwa [← mul_nyquistInterval_eq_ofdmSymbolDuration hpos Δf]

/-- Alias projecting the eventual symbol-duration bound from the Nyquist deadline. -/
theorem eventually_le_ofdmSymbolDuration_of_nyquist_deadline {T_DFT : ℕ → ℝ} {Δf : ℝ}
    (h : ∀ᶠ N : ℕ in Filter.atTop, T_DFT N ≤ (N : ℝ) * nyquistInterval N Δf) :
    ∀ᶠ N : ℕ in Filter.atTop, T_DFT N ≤ ofdmSymbolDuration Δf :=
  (eventually_le_ofdmSymbolDuration_iff_nyquist_deadline T_DFT Δf).mpr h

/-- If a nonnegative DFT complexity $T_{DFT}(N)$ eventually meets the Nyquist interval deadline
$T_{DFT}(N) \le N \cdot T_{NYQ}$, then $T_{DFT}(N) = O(1)$. -/
theorem isBigO_one_of_nyquist_deadline {T_DFT : ℕ → ℝ} {Δf : ℝ}
    (hnonneg : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ T_DFT N)
    (hdead : ∀ᶠ N : ℕ in Filter.atTop, T_DFT N ≤ (N : ℝ) * nyquistInterval N Δf) :
    T_DFT =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound |ofdmSymbolDuration Δf| ?_
  filter_upwards [hnonneg, eventually_le_ofdmSymbolDuration_of_nyquist_deadline hdead]
    with N hnn hle
  rw [Real.norm_of_nonneg hnn, norm_one, mul_one]
  exact hle.trans (le_abs_self _)

/-- No function can simultaneously satisfy $\Omega(N)$ and $O(1)$ as $N \to \infty$. -/
theorem not_isBigO_id_and_isBigO_one {T : ℕ → ℝ}
    (hΩ : (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] T)
    (hO : T =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    False := by
  obtain ⟨C, hev⟩ := (hΩ.trans hO).bound
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨N, hgt⟩ := exists_nat_gt (max C N₀)
  have hNN₀ : N₀ ≤ N := by
    have : (N₀ : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right C _) hgt
    exact_mod_cast this.le
  have hle := hN₀ N hNN₀
  rw [Real.norm_of_nonneg (Nat.cast_nonneg N), norm_one, mul_one] at hle
  linarith [le_max_left C (N₀ : ℝ)]

/-- Asymptotic infeasibility of Nyquist-constrained DFT: no nonnegative $\Omega(N)$ DFT complexity
can eventually satisfy $T_{DFT}(N) \le N \cdot T_{NYQ}$. -/
theorem not_nyquist_deadline_of_omega_id {T_DFT : ℕ → ℝ} (Δf : ℝ)
    (hnonneg : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ T_DFT N)
    (hΩ : (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] T_DFT) :
    ¬ (∀ᶠ N : ℕ in Filter.atTop, T_DFT N ≤ (N : ℝ) * nyquistInterval N Δf) :=
  fun hdead ↦ not_isBigO_id_and_isBigO_one hΩ (isBigO_one_of_nyquist_deadline hnonneg hdead)

/-- Unconditional circuit input-read infeasibility: for any fixed per-read execution time
$c_{\mathrm{op}} > 0$ and any $\Delta f$, no family of exact `dftFin` straight-line circuits can
eventually meet the Nyquist deadline $c_{\mathrm{op}} \cdot \mathrm{inputReads}(C_N) \le N \cdot
T_{NYQ}$. -/
theorem not_nyquist_deadline_circuitInputReads {c_op : ℝ} (hc : 0 < c_op) (Δf : ℝ)
    (C : (N : ℕ) → [NeZero N] → ArithCircuit N)
    (hC : ∀ (N : ℕ) [NeZero N] (Y : Fin N → ℂ), (C N).eval Y = dftFin N Y) :
    ¬ (∀ᶠ N : ℕ in Filter.atTop,
      c_op * circuitInputReadComplexity C N ≤ (N : ℝ) * nyquistInterval N Δf) := by
  have hΩ : (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ c_op * circuitInputReadComplexity C N) :=
    (isBigO_id_circuitInputReadComplexity C hC).const_mul_right hc.ne'
  have hnn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ c_op * circuitInputReadComplexity C N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have : NeZero N := ⟨by omega⟩
    rw [circuitInputReadComplexity_of_neZero]; positivity
  exact not_nyquist_deadline_of_omega_id Δf hnn hΩ

/-- Unconditional transmitter IDFT circuit input-read infeasibility: for any fixed per-read time
$c_{\mathrm{op}} > 0$, no family of exact `unnormalizedIDFTFin` straight-line circuits can
eventually meet the Nyquist deadline. -/
theorem not_nyquist_deadline_circuitInputReads_idft {c_op : ℝ} (hc : 0 < c_op) (Δf : ℝ)
    (C : (N : ℕ) → [NeZero N] → ArithCircuit N)
    (hC : ∀ (N : ℕ) [NeZero N] (X : Fin N → ℂ), (C N).eval X = unnormalizedIDFTFin N X) :
    ¬ (∀ᶠ N : ℕ in Filter.atTop,
      c_op * circuitInputReadComplexity C N ≤ (N : ℝ) * nyquistInterval N Δf) := by
  have hΩ : (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ c_op * circuitInputReadComplexity C N) :=
    (isBigO_id_circuitInputReadComplexity_idft C hC).const_mul_right hc.ne'
  have hnn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ c_op * circuitInputReadComplexity C N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have : NeZero N := ⟨by omega⟩
    rw [circuitInputReadComplexity_of_neZero]; positivity
  exact not_nyquist_deadline_of_omega_id Δf hnn hΩ

/-- Unconditional circuit gate-count infeasibility: for any fixed per-gate execution time
$c_{\mathrm{op}} > 0$ and any $\Delta f$, no family of exact `dftFin` straight-line circuits can
eventually meet the Nyquist deadline $c_{\mathrm{op}} \cdot \mathrm{size}(C_N) \le N \cdot
T_{NYQ}$. -/
theorem not_nyquist_deadline_circuitGates {c_op : ℝ} (hc : 0 < c_op) (Δf : ℝ)
    (C : (N : ℕ) → [NeZero N] → ArithCircuit N)
    (hC : ∀ (N : ℕ) [NeZero N] (Y : Fin N → ℂ), (C N).eval Y = dftFin N Y) :
    ¬ (∀ᶠ N : ℕ in Filter.atTop,
      c_op * circuitGateComplexity C N ≤ (N : ℝ) * nyquistInterval N Δf) := by
  have hΩ : (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ c_op * circuitGateComplexity C N) :=
    (isBigO_id_circuitGateComplexity C hC).const_mul_right hc.ne'
  have hnn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ c_op * circuitGateComplexity C N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have : NeZero N := ⟨by omega⟩
    rw [circuitGateComplexity_of_neZero]; positivity
  exact not_nyquist_deadline_of_omega_id Δf hnn hΩ

end NyquistFourier

/-! ### Non-Vacuity Witnesses on Realistic OFDM Parameters -/

section NonVacuityWitnesses

/-- Joint satisfiability witness on concrete 5G NR / IEEE 802.11 OFDM parameters ($\Delta f =
15\,\mathrm{kHz}$, 64-QAM $d = 6$, $c = 10^{-12}\,\mathrm{s}$) confirming non-vacuity of the
linear scalability regime, FFT nullification, symbol-duration bound, and circuit-level Nyquist
infeasibility. -/
theorem spectroComputational_ofdm_witness :
    let Δf : ℝ := 15000
    let d : ℝ := 6
    let c : ℝ := 1e-12
    let T_lin : ℕ → ℝ := fun N ↦ 2 * (N : ℝ)
    let T_const : ℕ → ℝ := fun _ ↦ 1 / 30000
    IsSCScalable T_lin ∧
      NonNullifyingSC T_lin d c ∧
      (T_lin =Θ[Filter.atTop] fun N : ℕ ↦ (N : ℝ)) ∧
      Filter.Tendsto (scThroughputConst fftModelComplexity d c) Filter.atTop (nhds 0) ∧
      StrictAntiOn (scThroughputConst fftModelComplexity d c) (Set.Ici 2) ∧
      NyquistFourierTradeoff Δf fftModelComplexity ∧
      (T_const =O[Filter.atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      ¬ (∀ᶠ N : ℕ in Filter.atTop,
        c * circuitGateComplexity (fun N _ ↦ naiveDFTCircuit N) N ≤
          (N : ℝ) * nyquistInterval N Δf) := by
  intro Δf d c T_lin T_const
  have hd : 0 < d := by norm_num
  have hc : 0 < c := by norm_num
  have hΔf : 0 < Δf := by norm_num
  have hscal : IsSCScalable T_lin := by
    rw [isSCScalable_iff]
    refine ⟨1 / 2, by norm_num, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    dsimp [T_lin]; field_simp [hN0]
  have hfft_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ fftModelComplexity N := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact mul_nonneg (Nat.cast_nonneg N)
      (div_nonneg (Real.log_nonneg hN1) (Real.log_nonneg (by norm_num)))
  have hfft_ω : (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] fftModelComplexity := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hge1 : 1 ≤ Real.log N / Real.log 2 :=
      (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
    have hfft_pos : 0 ≤ fftModelComplexity N := mul_nonneg (Nat.cast_nonneg N) (by linarith)
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg N), Real.norm_of_nonneg hfft_pos,
      fftModelComplexity_apply]
    exact le_mul_of_one_le_right (Nat.cast_nonneg N) hge1
  have hconst_O1 : T_const =O[Filter.atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine isBigO_one_of_nyquist_deadline (Δf := Δf)
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [T_const]; norm_num) ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    rw [mul_nyquistInterval_eq_ofdmSymbolDuration hN Δf, ofdmSymbolDuration_apply]
    dsimp [T_const, Δf]; norm_num
  exact ⟨hscal, hscal.nonNullifyingSC hd hc, hscal.isTheta_id,
    tendsto_scThroughputConst_zero_of_fft_lower hfft_nn (Asymptotics.isBigO_refl _ _) d c,
    strictAntiOn_scThroughputConst_fftModelComplexity hd hc,
    nyquistFourierTradeoff_of_omega_id hΔf hfft_ω,
    hconst_O1,
    not_nyquist_deadline_circuitGates hc Δf (fun N _ ↦ naiveDFTCircuit N)
      (fun N _ Y ↦ eval_naiveDFTCircuit N Y)⟩

end NonVacuityWitnesses

end Papers.arxiv_2012_07497
