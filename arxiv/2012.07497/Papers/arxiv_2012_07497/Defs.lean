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

public import PaperLib.Analysis.Fourier.BlockDFT
public import PaperLib.Analysis.Fourier.RadixTwoDecimation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.Data.ZMod.Count

/-!
# Core Definitions for Finite Fourier Transforms and Spectro-Computational Analysis

Foundational definitions and structural APIs under standard Lean axioms for the formalization of
Queiroz, Vilela, and Monteiro, *Is FFT Fast Enough for Beyond 5G Communications? A
Throughput-Complexity Analysis for OFDM Signals* (`arXiv:2012.07497v1`):

1. **Finite-signal DFT and unnormalized IDFT (`dftFin`, `unnormalizedIDFTFin`)**: `Fin N → ℂ`
   forms of the forward and unnormalized inverse discrete Fourier transforms backed by `ZMod.dft`
   and `ZMod.dft.symm`, together with explicit `Finset.range N` complex-exponential sums and
   exact inversion (`inv_smul_dftFin_unnormalizedIDFTFin`, `inv_smul_unnormalizedIDFTFin_dftFin`).
2. **Spectro-computational throughput and Nyquist--Fourier metrics**: OFDM symbol payload
   `ofdmSymbolBits`, spectro-computational throughput `scThroughput` and `scThroughputConst`,
   scalability predicates `IsSCScalable` and `NonNullifyingSC`, Nyquist sampling interval
   `nyquistInterval`, symbol duration `ofdmSymbolDuration`, and trade-off predicate
   `NyquistFourierTradeoff`.

## Main declarations

* `Papers.arxiv_2012_07497.dftFin`, `Papers.arxiv_2012_07497.unnormalizedIDFTFin`,
  `Papers.arxiv_2012_07497.dftFin_apply_eq_sum_range`,
  `Papers.arxiv_2012_07497.unnormalizedIDFTFin_apply_eq_sum_range`,
  `Papers.arxiv_2012_07497.inv_smul_dftFin_unnormalizedIDFTFin`,
  `Papers.arxiv_2012_07497.inv_smul_unnormalizedIDFTFin_dftFin`
* `Papers.arxiv_2012_07497.ofdmSymbolBits`, `Papers.arxiv_2012_07497.scThroughput`,
  `Papers.arxiv_2012_07497.scThroughputConst`, `Papers.arxiv_2012_07497.IsSCScalable`,
  `Papers.arxiv_2012_07497.NonNullifyingSC`, `Papers.arxiv_2012_07497.ofdmBandwidth`,
  `Papers.arxiv_2012_07497.nyquistInterval`, `Papers.arxiv_2012_07497.ofdmSymbolDuration`,
  `Papers.arxiv_2012_07497.NyquistFourierTradeoff`

## Source correspondence

* `pdft.tex` (`arXiv:2012.07497v1`, Section II):
  - Lines 284--294: `dftFin`, `unnormalizedIDFTFin`, `dftFin_apply_eq_sum_range`,
    `unnormalizedIDFTFin_apply_eq_sum_range`, `inv_smul_dftFin_unnormalizedIDFTFin`,
    `inv_smul_unnormalizedIDFTFin_dftFin`.
  - Eq. , : `ofdmSymbolBits`, `scThroughput`,
    `scThroughputConst`, `scThroughput_eq_scThroughputConst`.
  - Def. 1: `IsSCScalable`, `NonNullifyingSC`.
  - Eq.  & Def. 2: `ofdmBandwidth`,
    `nyquistInterval`, `ofdmSymbolDuration`, `mul_nyquistInterval_eq_ofdmSymbolDuration`,
    `NyquistFourierTradeoff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_07497

open scoped BigOperators ZMod

section FiniteFourier

private lemma stdAddChar_natCast_mul_neg_exp (N : ℕ) [NeZero N] (a b : ℕ) :
    ZMod.stdAddChar (-((a : ZMod N) * (b : ZMod N))) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (N : ℂ))) := by
  rw [show -((a : ZMod N) * (b : ZMod N)) = (((-((a * b : ℕ) : ℤ)) : ℤ) : ZMod N) by
    push_cast; ring, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

private lemma stdAddChar_natCast_mul_pos_exp (N : ℕ) [NeZero N] (a b : ℕ) :
    ZMod.stdAddChar ((a : ZMod N) * (b : ZMod N)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (N : ℂ))) := by
  rw [show ((a : ZMod N) * (b : ZMod N)) = (((a * b : ℕ) : ℤ) : ZMod N) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

/-- $N$-point discrete Fourier transform on `Fin N → ℂ`, mapping time samples $Y_0, \dots, Y_{N-1}$
to $X_k = \sum_{t=0}^{N-1} Y_t e^{-2\pi i k t / N}$ via `ZMod.dft`. -/
noncomputable def dftFin (N : ℕ) [NeZero N] (Y : Fin N → ℂ) (k : Fin N) : ℂ :=
  𝓕 (fun t : ZMod N ↦ Y ⟨t.val, t.val_lt⟩) (k.val : ZMod N)

/-- Definitional equality for `dftFin`. -/
theorem dftFin_def (N : ℕ) [NeZero N] (Y : Fin N → ℂ) :
    dftFin N Y = fun k : Fin N ↦ 𝓕 (fun t : ZMod N ↦ Y ⟨t.val, t.val_lt⟩) (k.val : ZMod N) := by
  rfl

@[simp, grind =]
theorem dftFin_apply (N : ℕ) [NeZero N] (Y : Fin N → ℂ) (k : Fin N) :
    dftFin N Y k = 𝓕 (fun t : ZMod N ↦ Y ⟨t.val, t.val_lt⟩) (k.val : ZMod N) := by
  rfl

@[simp]
theorem dftFin_zero (N : ℕ) [NeZero N] : dftFin N 0 = 0 := by
  ext k
  have h0 : (fun t : ZMod N ↦ (0 : Fin N → ℂ) ⟨t.val, t.val_lt⟩) = 0 := rfl
  rw [dftFin, h0, map_zero]
  rfl

@[simp]
theorem dftFin_add (N : ℕ) [NeZero N] (Y₁ Y₂ : Fin N → ℂ) :
    dftFin N (Y₁ + Y₂) = dftFin N Y₁ + dftFin N Y₂ := by
  ext k
  have hadd : (fun t : ZMod N ↦ (Y₁ + Y₂) ⟨t.val, t.val_lt⟩) =
      (fun t : ZMod N ↦ Y₁ ⟨t.val, t.val_lt⟩) + (fun t : ZMod N ↦ Y₂ ⟨t.val, t.val_lt⟩) := rfl
  rw [dftFin, hadd, map_add]
  rfl

@[simp]
theorem dftFin_smul (N : ℕ) [NeZero N] (c : ℂ) (Y : Fin N → ℂ) :
    dftFin N (c • Y) = c • dftFin N Y := by
  ext k
  have hsmul : (fun t : ZMod N ↦ (c • Y) ⟨t.val, t.val_lt⟩) =
      c • (fun t : ZMod N ↦ Y ⟨t.val, t.val_lt⟩) := rfl
  rw [dftFin, hsmul, map_smul]
  rfl

/-- Explicit `Finset.range N` complex-exponential sum formula for `dftFin`. -/
theorem dftFin_apply_eq_sum_range (N : ℕ) [NeZero N] (Y : Fin N → ℂ)
    {k : ℕ} (hk : k < N) :
    dftFin N Y ⟨k, hk⟩ =
      ∑ t ∈ Finset.range N,
        if ht : t < N then
          Y ⟨t, ht⟩ *
            Complex.exp (-2 * ↑Real.pi * Complex.I * ((k : ℂ) * (t : ℂ) / (N : ℂ)))
        else 0 := by
  rw [dftFin, ZMod.dft_apply]
  have h1 : (∑ t : ZMod N,
      ZMod.stdAddChar (-(t * ((⟨k, hk⟩ : Fin N).val : ZMod N))) • Y ⟨t.val, t.val_lt⟩) =
      ∑ t : ZMod N,
        ZMod.stdAddChar (-((t.val : ZMod N) * (k : ZMod N))) *
          Y ⟨(t.val : ZMod N).val, (t.val : ZMod N).val_lt⟩ := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfin : (⟨(t.val : ZMod N).val, (t.val : ZMod N).val_lt⟩ : Fin N) = ⟨t.val, t.val_lt⟩ :=
      Fin.ext (ZMod.val_natCast_of_lt t.val_lt)
    rw [smul_eq_mul, hfin]
    congr 2
    rw [ZMod.natCast_zmod_val]
  rw [h1, ZMod.sum_val_eq_sum_range (fun t : ℕ ↦
    ZMod.stdAddChar (-((t : ZMod N) * (k : ZMod N))) *
      Y ⟨(t : ZMod N).val, (t : ZMod N).val_lt⟩)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hlt : t < N := Finset.mem_range.mp ht
  have hfin : (⟨(t : ZMod N).val, (t : ZMod N).val_lt⟩ : Fin N) = ⟨t, hlt⟩ :=
    Fin.ext (ZMod.val_natCast_of_lt hlt)
  rw [dite_eq_left hlt, hfin, mul_comm (t : ZMod N) (k : ZMod N),
    stdAddChar_natCast_mul_neg_exp N k t, mul_comm]

/-- Unnormalized $N$-point inverse discrete Fourier transform on `Fin N → ℂ`, mapping frequency
samples $X_0, \dots, X_{N-1}$ to $Y_t = \sum_{k=0}^{N-1} X_k e^{2\pi i k t / N}$. -/
noncomputable def unnormalizedIDFTFin (N : ℕ) [NeZero N] (X : Fin N → ℂ) (t : Fin N) : ℂ :=
  ((N : ℂ) • 𝓕⁻ (fun k : ZMod N ↦ X ⟨k.val, k.val_lt⟩)) (t.val : ZMod N)

/-- Definitional equality for `unnormalizedIDFTFin`. -/
theorem unnormalizedIDFTFin_def (N : ℕ) [NeZero N] (X : Fin N → ℂ) :
    unnormalizedIDFTFin N X =
      fun t : Fin N ↦ ((N : ℂ) • 𝓕⁻ (fun k : ZMod N ↦ X ⟨k.val, k.val_lt⟩)) (t.val : ZMod N) := by
  rfl

@[simp, grind =]
theorem unnormalizedIDFTFin_apply (N : ℕ) [NeZero N] (X : Fin N → ℂ) (t : Fin N) :
    unnormalizedIDFTFin N X t =
      ((N : ℂ) • 𝓕⁻ (fun k : ZMod N ↦ X ⟨k.val, k.val_lt⟩)) (t.val : ZMod N) := by
  rfl

@[simp]
theorem unnormalizedIDFTFin_zero (N : ℕ) [NeZero N] : unnormalizedIDFTFin N 0 = 0 := by
  ext t
  have h0 : (fun k : ZMod N ↦ (0 : Fin N → ℂ) ⟨k.val, k.val_lt⟩) = 0 := rfl
  rw [unnormalizedIDFTFin, h0, map_zero, smul_zero]
  rfl

@[simp]
theorem unnormalizedIDFTFin_add (N : ℕ) [NeZero N] (X₁ X₂ : Fin N → ℂ) :
    unnormalizedIDFTFin N (X₁ + X₂) = unnormalizedIDFTFin N X₁ + unnormalizedIDFTFin N X₂ := by
  ext t
  have hadd : (fun k : ZMod N ↦ (X₁ + X₂) ⟨k.val, k.val_lt⟩) =
      (fun k : ZMod N ↦ X₁ ⟨k.val, k.val_lt⟩) + (fun k : ZMod N ↦ X₂ ⟨k.val, k.val_lt⟩) := rfl
  rw [unnormalizedIDFTFin, hadd, map_add, smul_add]
  rfl

@[simp]
theorem unnormalizedIDFTFin_smul (N : ℕ) [NeZero N] (c : ℂ) (X : Fin N → ℂ) :
    unnormalizedIDFTFin N (c • X) = c • unnormalizedIDFTFin N X := by
  ext t
  have hsmul : (fun k : ZMod N ↦ (c • X) ⟨k.val, k.val_lt⟩) =
      c • (fun k : ZMod N ↦ X ⟨k.val, k.val_lt⟩) := rfl
  rw [unnormalizedIDFTFin, hsmul, map_smul, Pi.smul_apply, Pi.smul_apply,
    smul_comm (N : ℂ) c]
  rfl

/-- Explicit `Finset.range N` complex-exponential sum formula for `unnormalizedIDFTFin`. -/
theorem unnormalizedIDFTFin_apply_eq_sum_range (N : ℕ) [NeZero N] (X : Fin N → ℂ)
    {t : ℕ} (ht : t < N) :
    unnormalizedIDFTFin N X ⟨t, ht⟩ =
      ∑ k ∈ Finset.range N,
        if hk : k < N then
          X ⟨k, hk⟩ *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℂ) * (t : ℂ) / (N : ℂ)))
        else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [unnormalizedIDFTFin, Pi.smul_apply, ZMod.invDFT_apply, smul_smul, mul_inv_cancel₀ hN,
    one_smul]
  have h1 : (∑ k : ZMod N,
      ZMod.stdAddChar (k * ((⟨t, ht⟩ : Fin N).val : ZMod N)) • X ⟨k.val, k.val_lt⟩) =
      ∑ k : ZMod N,
        ZMod.stdAddChar ((k.val : ZMod N) * (t : ZMod N)) *
          X ⟨(k.val : ZMod N).val, (k.val : ZMod N).val_lt⟩ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfin : (⟨(k.val : ZMod N).val, (k.val : ZMod N).val_lt⟩ : Fin N) = ⟨k.val, k.val_lt⟩ :=
      Fin.ext (ZMod.val_natCast_of_lt k.val_lt)
    rw [smul_eq_mul, hfin]
    congr 2
    rw [ZMod.natCast_zmod_val]
  rw [h1, ZMod.sum_val_eq_sum_range (fun k : ℕ ↦
    ZMod.stdAddChar ((k : ZMod N) * (t : ZMod N)) *
      X ⟨(k : ZMod N).val, (k : ZMod N).val_lt⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt : k < N := Finset.mem_range.mp hk
  have hfin : (⟨(k : ZMod N).val, (k : ZMod N).val_lt⟩ : Fin N) = ⟨k, hlt⟩ :=
    Fin.ext (ZMod.val_natCast_of_lt hlt)
  rw [dite_eq_left hlt, hfin, stdAddChar_natCast_mul_pos_exp N k t,
    mul_comm]

/-- Exact inversion of `unnormalizedIDFTFin` via $N^{-1} \cdot \mathrm{dftFin}$. -/
theorem inv_smul_dftFin_unnormalizedIDFTFin (N : ℕ) [NeZero N] (X : Fin N → ℂ) :
    (N : ℂ)⁻¹ • dftFin N (unnormalizedIDFTFin N X) = X := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext k
  have hfn : (fun t : ZMod N ↦ unnormalizedIDFTFin N X ⟨t.val, t.val_lt⟩) =
      (N : ℂ) • 𝓕⁻ (fun j : ZMod N ↦ X ⟨j.val, j.val_lt⟩) := by
    ext t
    rw [unnormalizedIDFTFin, ZMod.natCast_zmod_val]
  rw [Pi.smul_apply, dftFin, hfn, map_smul, ZMod.dft.apply_symm_apply, Pi.smul_apply, smul_smul,
    inv_mul_cancel₀ hN, one_smul]
  congr 1
  exact Fin.ext (ZMod.val_natCast_of_lt k.isLt)

/-- Exact inversion of `dftFin` via $N^{-1} \cdot \mathrm{unnormalizedIDFTFin}$. -/
theorem inv_smul_unnormalizedIDFTFin_dftFin (N : ℕ) [NeZero N] (Y : Fin N → ℂ) :
    (N : ℂ)⁻¹ • unnormalizedIDFTFin N (dftFin N Y) = Y := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext t
  have hfn : (fun k : ZMod N ↦ dftFin N Y ⟨k.val, k.val_lt⟩) =
      𝓕 (fun j : ZMod N ↦ Y ⟨j.val, j.val_lt⟩) := by
    ext k
    rw [dftFin, ZMod.natCast_zmod_val]
  rw [Pi.smul_apply, unnormalizedIDFTFin, hfn, ZMod.dft.symm_apply_apply, Pi.smul_apply, smul_smul,
    inv_mul_cancel₀ hN, one_smul]
  congr 1
  exact Fin.ext (ZMod.val_natCast_of_lt t.isLt)

end FiniteFourier

section SpectroComputationalMetrics

/-- Number of useful bits $B(N, M) = N \log_2 M$ carried by an $N$-subcarrier OFDM symbol with
constellation size $M$. -/
noncomputable def ofdmSymbolBits (N : ℕ) (M : ℝ) : ℝ :=
  (N : ℝ) * (Real.log M / Real.log 2)

/-- Definitional equality for `ofdmSymbolBits`. -/
theorem ofdmSymbolBits_def (N : ℕ) (M : ℝ) :
    ofdmSymbolBits N M = (N : ℝ) * (Real.log M / Real.log 2) := by rfl

@[simp]
theorem ofdmSymbolBits_zero_subcarriers (M : ℝ) : ofdmSymbolBits 0 M = 0 := by
  simp [ofdmSymbolBits]

@[simp]
theorem ofdmSymbolBits_bpsk (N : ℕ) : ofdmSymbolBits N 2 = (N : ℝ) := by
  have hlog : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  simp [ofdmSymbolBits, hlog]

/-- Spectro-computational throughput $SC_{DFT}(N) = \frac{N \log_2 M}{T_{MULT}(\log_2 M)
T_{DFT}(N)}$ of an $N$-point DFT algorithm with complex multiplication complexity $T_{MULT}$ and
constellation size $M$. -/
noncomputable def scThroughput (T_DFT : ℕ → ℝ) (T_MULT : ℝ → ℝ) (M : ℝ) (N : ℕ) : ℝ :=
  ofdmSymbolBits N M / (T_MULT (Real.log M / Real.log 2) * T_DFT N)

/-- Definitional equality for `scThroughput`. -/
@[simp, grind =]
theorem scThroughput_apply (T_DFT : ℕ → ℝ) (T_MULT : ℝ → ℝ) (M : ℝ) (N : ℕ) :
    scThroughput T_DFT T_MULT M N =
      ofdmSymbolBits N M / (T_MULT (Real.log M / Real.log 2) * T_DFT N) := by rfl

/-- Unapplied definitional equality for `scThroughput`. -/
theorem scThroughput_def (T_DFT : ℕ → ℝ) (T_MULT : ℝ → ℝ) (M : ℝ) (N : ℕ) :
    scThroughput T_DFT T_MULT M N =
      ofdmSymbolBits N M / (T_MULT (Real.log M / Real.log 2) * T_DFT N) := by rfl

/-- Constant-constellation spectro-computational throughput $SC_{DFT}(N) = \frac{N d}{c \,
T_{DFT}(N)}$, where $d = \log_2 M > 0$ is the bit count per subcarrier and $c = T_{MULT}(d) > 0$
is the single complex multiplication cost. -/
noncomputable def scThroughputConst (T_DFT : ℕ → ℝ) (d c : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) * d) / (c * T_DFT N)

/-- Definitional equality for `scThroughputConst`. -/
@[simp, grind =]
theorem scThroughputConst_apply (T_DFT : ℕ → ℝ) (d c : ℝ) (N : ℕ) :
    scThroughputConst T_DFT d c N = ((N : ℝ) * d) / (c * T_DFT N) := by rfl

/-- Unapplied definitional equality for `scThroughputConst`. -/
theorem scThroughputConst_def (T_DFT : ℕ → ℝ) (d c : ℝ) (N : ℕ) :
    scThroughputConst T_DFT d c N = ((N : ℝ) * d) / (c * T_DFT N) := by rfl

/-- Under a constant constellation $M$ with $d = \log_2 M$ and $c = T_{MULT}(d)$, `scThroughput`
rewrites as `scThroughputConst`. -/
theorem scThroughput_eq_scThroughputConst (T_DFT : ℕ → ℝ) (T_MULT : ℝ → ℝ) (M : ℝ) (N : ℕ) :
    scThroughput T_DFT T_MULT M N =
      scThroughputConst T_DFT (Real.log M / Real.log 2)
        (T_MULT (Real.log M / Real.log 2)) N := by
  rfl

/-- Capacity-complexity scalability condition: $\lim_{N\to\infty} \frac{N}{T_{DFT}(N)} > 0$. -/
def IsSCScalable (T_DFT : ℕ → ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / T_DFT N) Filter.atTop (nhds L)

/-- Definitional unfolding of `IsSCScalable`. -/
@[simp, grind =]
theorem isSCScalable_iff (T_DFT : ℕ → ℝ) :
    IsSCScalable T_DFT ↔
      ∃ L : ℝ, 0 < L ∧ Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / T_DFT N) Filter.atTop (nhds L) := by
  rfl

/-- Unapplied definitional unfolding of `IsSCScalable`. -/
theorem isSCScalable_def (T_DFT : ℕ → ℝ) :
    IsSCScalable T_DFT ↔
      ∃ L : ℝ, 0 < L ∧ Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / T_DFT N) Filter.atTop (nhds L) := by
  rfl

/-- Non-nullifying spectro-computational throughput condition: $SC_{DFT}(N) \ge k > 0$ for all
sufficiently large $N$. -/
def NonNullifyingSC (T_DFT : ℕ → ℝ) (d c : ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ᶠ N : ℕ in Filter.atTop, k ≤ scThroughputConst T_DFT d c N

/-- Definitional unfolding of `NonNullifyingSC`. -/
@[simp, grind =]
theorem nonNullifyingSC_iff (T_DFT : ℕ → ℝ) (d c : ℝ) :
    NonNullifyingSC T_DFT d c ↔
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ N : ℕ in Filter.atTop, k ≤ scThroughputConst T_DFT d c N := by
  rfl

/-- Unapplied definitional unfolding of `NonNullifyingSC`. -/
theorem nonNullifyingSC_def (T_DFT : ℕ → ℝ) (d c : ℝ) :
    NonNullifyingSC T_DFT d c ↔
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ N : ℕ in Filter.atTop, k ≤ scThroughputConst T_DFT d c N := by
  rfl

/-- Bandwidth $W_{OFDM}(N, \Delta f) = N \Delta f$ (Hz) of an $N$-subcarrier OFDM symbol with
inter-subcarrier spacing $\Delta f$. -/
noncomputable def ofdmBandwidth (N : ℕ) (Δf : ℝ) : ℝ :=
  (N : ℝ) * Δf

/-- Definitional equality for `ofdmBandwidth`. -/
@[simp, grind =]
theorem ofdmBandwidth_apply (N : ℕ) (Δf : ℝ) :
    ofdmBandwidth N Δf = (N : ℝ) * Δf := by rfl

/-- Nyquist sampling interval $T_{NYQ}(N, \Delta f) = \frac{1}{N \Delta f}$ (seconds) for complex
IQ OFDM systems. -/
noncomputable def nyquistInterval (N : ℕ) (Δf : ℝ) : ℝ :=
  1 / ((N : ℝ) * Δf)

/-- OFDM symbol duration $T_{SYM}(\Delta f) = \frac{1}{\Delta f}$ (seconds). -/
noncomputable def ofdmSymbolDuration (Δf : ℝ) : ℝ :=
  1 / Δf

/-- Definitional equality for `nyquistInterval`. -/
@[simp, grind =]
theorem nyquistInterval_apply (N : ℕ) (Δf : ℝ) :
    nyquistInterval N Δf = 1 / ((N : ℝ) * Δf) := by rfl

/-- Unapplied definitional equality for `nyquistInterval`. -/
theorem nyquistInterval_def (N : ℕ) (Δf : ℝ) :
    nyquistInterval N Δf = 1 / ((N : ℝ) * Δf) := by rfl

/-- Definitional equality for `ofdmSymbolDuration`. -/
@[simp, grind =]
theorem ofdmSymbolDuration_apply (Δf : ℝ) :
    ofdmSymbolDuration Δf = 1 / Δf := by rfl

/-- Unapplied definitional equality for `ofdmSymbolDuration`. -/
theorem ofdmSymbolDuration_def (Δf : ℝ) :
    ofdmSymbolDuration Δf = 1 / Δf := by rfl

/-- Relation $N \cdot T_{NYQ} = T_{SYM}$ between Nyquist sampling interval and OFDM symbol
duration for $N \ge 1$. -/
theorem mul_nyquistInterval_eq_ofdmSymbolDuration {N : ℕ} (hN : 0 < N) (Δf : ℝ) :
    (N : ℝ) * nyquistInterval N Δf = ofdmSymbolDuration Δf := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [nyquistInterval, ofdmSymbolDuration]
  field_simp [hNr]

/-- Sampling-complexity Nyquist--Fourier trade-off: in OFDM radios with fixed inter-subcarrier
spacing $\Delta f > 0$, the $N$-point DFT computational complexity $T_{DFT}(N)$ grows at least
linearly ($\Omega(N)$) while the Nyquist period $T_{NYQ} = 1/(N \Delta f)$ shrinks toward zero as
$N$ grows. -/
def NyquistFourierTradeoff (Δf : ℝ) (T_DFT : ℕ → ℝ) : Prop :=
  0 < Δf ∧ (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] T_DFT ∧
    StrictAntiOn (fun N : ℕ ↦ nyquistInterval N Δf) (Set.Ici 1) ∧
    Filter.Tendsto (fun N : ℕ ↦ nyquistInterval N Δf) Filter.atTop (nhds 0)

/-- Definitional unfolding of `NyquistFourierTradeoff`. -/
@[simp, grind =]
theorem nyquistFourierTradeoff_iff (Δf : ℝ) (T_DFT : ℕ → ℝ) :
    NyquistFourierTradeoff Δf T_DFT ↔
      0 < Δf ∧ (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] T_DFT ∧
        StrictAntiOn (fun N : ℕ ↦ nyquistInterval N Δf) (Set.Ici 1) ∧
        Filter.Tendsto (fun N : ℕ ↦ nyquistInterval N Δf) Filter.atTop (nhds 0) := by
  rfl

/-- Unapplied definitional unfolding of `NyquistFourierTradeoff`. -/
theorem nyquistFourierTradeoff_def (Δf : ℝ) (T_DFT : ℕ → ℝ) :
    NyquistFourierTradeoff Δf T_DFT ↔
      0 < Δf ∧ (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] T_DFT ∧
        StrictAntiOn (fun N : ℕ ↦ nyquistInterval N Δf) (Set.Ici 1) ∧
        Filter.Tendsto (fun N : ℕ ↦ nyquistInterval N Δf) Filter.atTop (nhds 0) := by
  rfl

end SpectroComputationalMetrics

end Papers.arxiv_2012_07497
