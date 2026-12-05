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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2012_07497.ParameterizedDFT

import Mathlib.Tactic.IntervalCases

/-!
# Multiplierless $L = 2$ PDFT and Flexible Numerology Setup Counts

Complete formalization under standard Lean axioms of Subsection III-D and the analytical
evaluation and numerology setup counts in
Sections III and IV of Queiroz, Vilela, and Monteiro, *Is FFT Fast Enough for Beyond 5G
Communications? A Throughput-Complexity Analysis for OFDM Signals* (`arXiv:2012.07497v1`):

1. **Multiplierless $L = 2$ PDFT and Nyquist--Fourier trade-off dichotomy**:
   - Single-block $L = 1$ transmitter identity (`pdft_one_eq_self`) and transmitter-receiver
     symmetry at $L = 2$ (`blockDFT_two_eq_blockUnnormalizedIDFT`, `blockDFT_two_zero`,
     `blockDFT_two_one`, `blockSlice_two_butterflies`).
   - Explicit multiplierless straight-line circuit `multiplierlessPDFTCircuit` (`mulCount = 0`,
     `addCount = M`, `subCount = M`, `size = 2 * M`, `inputReads = 4 * M`, 2-input fan-in per
     output).
   - Dichotomy between meeting `ofdmSymbolDuration Δf` when complex multiplications are counted as
     dominant (`multiplierlessPDFT_mul_meets_symbolDuration`) and violating `ofdmSymbolDuration Δf`
     asymptotically when all sequential arithmetic gates are counted
     (`multiplierlessPDFT_size_violates_symbolDuration`).
2. **Flexible non-power-of-two numerology and Section IV setup counts**:
   - Concrete $L = 3, N = 156$ non-power-of-two V-OFDM witness (`vofdm_flexible_numerology_156`).
   - Cooley--Tukey $5 N \lfloor \log_2 N \rfloor$ minimum instruction counts
     (`cooleyTukeyMinOps_standards`: `1920`, `23040`, `245760`).
   - Symbolic divisibility cardinality formula `card_Icc_filter_dvd` and exact setup counts in
     `[100000, 600000]` (`pdft_setup_counts_100k_600k`: `250001`, `166667`, `125001`, `100001` vs.
     `fft_power_of_two_setups_100k_600k`: `3` powers of two).

## Main declarations

* `Papers.arxiv_2012_07497.pdft_one_eq_self`,
  `Papers.arxiv_2012_07497.blockDFT_two_eq_blockUnnormalizedIDFT`,
  `Papers.arxiv_2012_07497.blockDFT_two_zero`,
  `Papers.arxiv_2012_07497.blockDFT_two_one`,
  `Papers.arxiv_2012_07497.blockSlice_two_butterflies`
* `Papers.arxiv_2012_07497.multiplierlessPDFTCircuit`,
  `Papers.arxiv_2012_07497.multiplierlessPDFTCircuit_eval_eq_blockUnnormalizedIDFT`,
  `Papers.arxiv_2012_07497.multiplierlessPDFTCircuit_eval_eq_blockDFT`,
  `Papers.arxiv_2012_07497.multiplierlessPDFTCircuit_mulCount`,
  `Papers.arxiv_2012_07497.multiplierlessPDFT_mul_meets_symbolDuration`,
  `Papers.arxiv_2012_07497.multiplierlessPDFT_size_violates_symbolDuration`
* `Papers.arxiv_2012_07497.vofdm_flexible_numerology_156`,
  `Papers.arxiv_2012_07497.cooleyTukeyMinOps`,
  `Papers.arxiv_2012_07497.cooleyTukeyMinOps_standards`,
  `Papers.arxiv_2012_07497.card_Icc_filter_dvd`,
  `Papers.arxiv_2012_07497.pdft_setup_counts_100k_600k`,
  `Papers.arxiv_2012_07497.vofdm_mod_three_adjustments`,
  `Papers.arxiv_2012_07497.fft_power_of_two_setups_100k_600k`

## Source correspondence

* `pdft.tex` (`arXiv:2012.07497v1`, Subsection III-D & Section IV):
  - Subsection III-D (, ,
    , lines 849--947, 1254--1260):
    `pdft_one_eq_self`, `blockDFT_two_eq_blockUnnormalizedIDFT`,
    `blockDFT_two_zero`, `blockDFT_two_one`, `blockSlice_two_butterflies`,
    `multiplierlessPDFTCircuit`, `multiplierlessPDFTCircuit_eval_eq_blockUnnormalizedIDFT`,
    `multiplierlessPDFTCircuit_eval_eq_blockDFT`, `multiplierlessPDFTCircuit_mulCount`,
    `multiplierlessPDFTCircuit_addCount`, `multiplierlessPDFTCircuit_subCount`,
    `multiplierlessPDFTCircuit_inputReads`, `multiplierlessPDFTCircuit_gate_inputs_card`,
    `multiplierlessPDFT_mul_meets_symbolDuration`,
    `multiplierlessPDFT_size_violates_symbolDuration`.
  - Flexible numerology & Section IV counts (lines 90, 670, 1092--1096, 1149--1157, 1207--1214):
    `vofdm_flexible_numerology_156`, `cooleyTukeyMinOps`, `cooleyTukeyMinOps_standards`,
    `card_Icc_filter_dvd`, `pdft_setup_counts_100k_600k`, `vofdm_mod_three_adjustments`,
    `isPowerOfTwo_iff_eq_two_pow_log`, `fft_power_of_two_setups_100k_600k`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_07497

open scoped BigOperators ZMod

section MultiplierlessPDFT

/-- Single-block ($L = 1$) transmitter identity: at $L = 1$, `pdftRun 1 M` and
`(pdftCircuit 1 M).eval` both reduce to the identity map on `Fin (1 * M) → ℂ`, dispensing with
transmitter-side DFT arithmetic. -/
theorem pdft_one_eq_self {M : ℕ} (X : Fin (1 * M) → ℂ) :
    pdftRun 1 M X = X ∧ (pdftCircuit 1 M).eval X = X := by
  rw [pdftRun_eq_blockUnnormalizedIDFT, pdftCircuit_eval, ZMod.blockUnnormalizedIDFT_one_eq_self]
  exact ⟨rfl, rfl⟩

/-- Transmitter-receiver symmetry at $L = 2$: because $-z = z$ in $\mathbb{Z}/2\mathbb{Z}$, the
receiver blockwise forward transform `ZMod.blockDFT` coincides identically with the transmitter
unnormalized inverse transform `ZMod.blockUnnormalizedIDFT`. -/
theorem blockDFT_two_eq_blockUnnormalizedIDFT {M : ℕ} (Y : Fin (2 * M) → ℂ) :
    ZMod.blockDFT Y = ZMod.blockUnnormalizedIDFT Y := by
  rw [← ZMod.blockSlice_eq_iff]
  ext q m
  rw [ZMod.blockSlice_blockDFT, ZMod.blockSlice_blockUnnormalizedIDFT, ZMod.dft_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hneg : -(l * q) = q * l := by
    rw [mul_comm]
    fin_cases q <;> fin_cases l <;> decide
  rw [hneg]

/-- Receiver lower-half multiplierless butterfly at $L = 2$:
$(\mathcal{F}_{2,M} Y)_m = Y_m + Y_{M + m}$ for $0 \le m < M$. -/
theorem blockDFT_two_zero {M : ℕ} (Y : Fin (2 * M) → ℂ)
    {m : ℕ} (hm : m < M) (hm0 : 0 * M + m < 2 * M) (hm1 : 1 * M + m < 2 * M) :
    ZMod.blockDFT Y ⟨0 * M + m, hm0⟩ = Y ⟨0 * M + m, hm0⟩ + Y ⟨1 * M + m, hm1⟩ := by
  rw [blockDFT_two_eq_blockUnnormalizedIDFT]
  exact ZMod.blockUnnormalizedIDFT_two_zero Y hm hm0 hm1

/-- Receiver upper-half multiplierless butterfly at $L = 2$:
$(\mathcal{F}_{2,M} Y)_{M + m} = Y_m - Y_{M + m}$ for $0 \le m < M$. -/
theorem blockDFT_two_one {M : ℕ} (Y : Fin (2 * M) → ℂ)
    {m : ℕ} (hm : m < M) (hm0 : 0 * M + m < 2 * M) (hm1 : 1 * M + m < 2 * M) :
    ZMod.blockDFT Y ⟨1 * M + m, hm1⟩ = Y ⟨0 * M + m, hm0⟩ - Y ⟨1 * M + m, hm1⟩ := by
  rw [blockDFT_two_eq_blockUnnormalizedIDFT]
  exact ZMod.blockUnnormalizedIDFT_two_one Y hm hm0 hm1

/-- Vector-block form of the $L = 2$ multiplierless butterfly: $\mathbf{y}_0 = \mathbf{x}_0 +
\mathbf{x}_1$ and $\mathbf{y}_1 = \mathbf{x}_0 - \mathbf{x}_1$ at both transmitter and receiver. -/
theorem blockSlice_two_butterflies {M : ℕ} (X : Fin (2 * M) → ℂ) :
    ZMod.blockSlice (ZMod.blockUnnormalizedIDFT X) 0 =
        ZMod.blockSlice X 0 + ZMod.blockSlice X 1 ∧
      ZMod.blockSlice (ZMod.blockUnnormalizedIDFT X) 1 =
        ZMod.blockSlice X 0 - ZMod.blockSlice X 1 ∧
      ZMod.blockSlice (ZMod.blockDFT X) 0 =
        ZMod.blockSlice X 0 + ZMod.blockSlice X 1 ∧
      ZMod.blockSlice (ZMod.blockDFT X) 1 =
        ZMod.blockSlice X 0 - ZMod.blockSlice X 1 := by
  have hval0 : (0 : ZMod 2).val = 0 := rfl
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have h0 : ZMod.blockSlice (ZMod.blockUnnormalizedIDFT X) 0 =
      ZMod.blockSlice X 0 + ZMod.blockSlice X 1 := by
    ext m
    rw [ZMod.blockSlice_apply, Pi.add_apply, ZMod.blockSlice_apply, ZMod.blockSlice_apply]
    have hi0 : finProdFinEquiv (⟨(0 : ZMod 2).val, (0 : ZMod 2).val_lt⟩, m) =
        ⟨0 * M + m.val, by omega⟩ := Fin.ext (by simp [hval0])
    have hi1 : finProdFinEquiv (⟨(1 : ZMod 2).val, (1 : ZMod 2).val_lt⟩, m) =
        ⟨1 * M + m.val, by omega⟩ := Fin.ext (by simp [hval1, Nat.add_comm])
    rw [hi0, hi1]
    exact ZMod.blockUnnormalizedIDFT_two_zero X m.isLt (by omega) (by omega)
  have h1 : ZMod.blockSlice (ZMod.blockUnnormalizedIDFT X) 1 =
      ZMod.blockSlice X 0 - ZMod.blockSlice X 1 := by
    ext m
    rw [ZMod.blockSlice_apply, Pi.sub_apply, ZMod.blockSlice_apply, ZMod.blockSlice_apply]
    have hi0 : finProdFinEquiv (⟨(0 : ZMod 2).val, (0 : ZMod 2).val_lt⟩, m) =
        ⟨0 * M + m.val, by omega⟩ := Fin.ext (by simp [hval0])
    have hi1 : finProdFinEquiv (⟨(1 : ZMod 2).val, (1 : ZMod 2).val_lt⟩, m) =
        ⟨1 * M + m.val, by omega⟩ := Fin.ext (by simp [hval1, Nat.add_comm])
    rw [hi0, hi1]
    exact ZMod.blockUnnormalizedIDFT_two_one X m.isLt (by omega) (by omega)
  rw [blockDFT_two_eq_blockUnnormalizedIDFT]
  exact ⟨h0, h1, h0, h1⟩

private def multiplierlessPDFTGate (M : ℕ) (k : Fin (2 * M)) : ArithGate (2 * M) k.val :=
  if hk : k.val < M then
    .add (.input ⟨k.val, by omega⟩) (.input ⟨M + k.val, by omega⟩)
  else
    .sub (.input ⟨k.val - M, by omega⟩) (.input ⟨k.val, k.isLt⟩)

/-- Explicit multiplierless straight-line arithmetic circuit on `Fin (2 * M) → ℂ` implementing
$M$ independent 2-point butterflies via $M$ complex additions and $M$ complex subtractions, with
zero complex multiplications. -/
def multiplierlessPDFTCircuit (M : ℕ) : ArithCircuit (2 * M) where
  size := 2 * M
  gates := multiplierlessPDFTGate M
  output k := .gate k

/-- Total binary gate count of `multiplierlessPDFTCircuit M` equals $2 M = N$. -/
@[simp]
theorem multiplierlessPDFTCircuit_size (M : ℕ) :
    (multiplierlessPDFTCircuit M).size = 2 * M := by rfl

private lemma multiplierlessPDFTCircuit_gates (M : ℕ)
    (k : Fin (multiplierlessPDFTCircuit M).size) :
    (multiplierlessPDFTCircuit M).gates k =
      multiplierlessPDFTGate M ⟨k.val, lt_of_lt_of_eq k.isLt (multiplierlessPDFTCircuit_size M)⟩ :=
  rfl

private lemma multiplierlessPDFTCircuit_output (M : ℕ) (k : Fin (2 * M)) :
    (multiplierlessPDFTCircuit M).output k =
      .gate ⟨k.val, lt_of_lt_of_eq k.isLt (multiplierlessPDFTCircuit_size M).symm⟩ :=
  rfl

/-- `multiplierlessPDFTCircuit M` computes `ZMod.blockUnnormalizedIDFT` on every length-$(2 M)$
frequency-domain input `X`. -/
theorem multiplierlessPDFTCircuit_eval_eq_blockUnnormalizedIDFT (M : ℕ)
    (X : Fin (2 * M) → ℂ) :
    (multiplierlessPDFTCircuit M).eval X = ZMod.blockUnnormalizedIDFT X := by
  ext k
  have hk_sz : k.val < (multiplierlessPDFTCircuit M).size :=
    lt_of_lt_of_eq k.isLt (multiplierlessPDFTCircuit_size M).symm
  rw [ArithCircuit.eval_apply, multiplierlessPDFTCircuit_output, ArithCircuit.wireVal_gate,
    (multiplierlessPDFTCircuit M).gateValAux_of_lt X hk_sz, multiplierlessPDFTCircuit_gates]
  dsimp only [multiplierlessPDFTGate]
  by_cases hk : k.val < M
  · rw [dite_eq_left hk]
    simp only [ArithGate.evalWith_add, ArithWire.evalWith_input]
    have hm0 : 0 * M + k.val < 2 * M := by omega
    have hm1 : 1 * M + k.val < 2 * M := by omega
    have hfk : k = ⟨0 * M + k.val, hm0⟩ := Fin.ext (by dsimp only; omega)
    calc X _ + X _
        = X ⟨0 * M + k.val, hm0⟩ + X ⟨1 * M + k.val, hm1⟩ := by
          congr 2; apply Fin.ext; dsimp only; omega
      _ = ZMod.blockUnnormalizedIDFT X ⟨0 * M + k.val, hm0⟩ :=
          (ZMod.blockUnnormalizedIDFT_two_zero X hk hm0 hm1).symm
      _ = ZMod.blockUnnormalizedIDFT X k := by rw [← hfk]
  · rw [dite_eq_right hk]
    simp only [ArithGate.evalWith_sub, ArithWire.evalWith_input]
    have hm : k.val - M < M := by omega
    have hm0 : 0 * M + (k.val - M) < 2 * M := by omega
    have hm1 : 1 * M + (k.val - M) < 2 * M := by omega
    have hfk : k = ⟨1 * M + (k.val - M), hm1⟩ := Fin.ext (by dsimp only; omega)
    calc X _ - X _
        = X ⟨0 * M + (k.val - M), hm0⟩ - X ⟨1 * M + (k.val - M), hm1⟩ := by
          congr 2; apply Fin.ext; dsimp only; omega
      _ = ZMod.blockUnnormalizedIDFT X ⟨1 * M + (k.val - M), hm1⟩ :=
          (ZMod.blockUnnormalizedIDFT_two_one X hm hm0 hm1).symm
      _ = ZMod.blockUnnormalizedIDFT X k := by rw [← hfk]

/-- `multiplierlessPDFTCircuit M` simultaneously computes the receiver transform `ZMod.blockDFT`
on every length-$(2 M)$ time-domain input `Y`. -/
theorem multiplierlessPDFTCircuit_eval_eq_blockDFT (M : ℕ)
    (Y : Fin (2 * M) → ℂ) :
    (multiplierlessPDFTCircuit M).eval Y = ZMod.blockDFT Y := by
  rw [blockDFT_two_eq_blockUnnormalizedIDFT,
    multiplierlessPDFTCircuit_eval_eq_blockUnnormalizedIDFT]

/-- `multiplierlessPDFTCircuit M` is strictly multiplierless (`mulCount = 0`). -/
@[simp]
theorem multiplierlessPDFTCircuit_mulCount (M : ℕ) :
    (multiplierlessPDFTCircuit M).mulCount = 0 := by
  rw [ArithCircuit.mulCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _
  rw [multiplierlessPDFTCircuit_gates]
  dsimp only [multiplierlessPDFTGate]
  split_ifs <;> simp

/-- `multiplierlessPDFTCircuit M` uses exactly $M = N / 2$ complex addition gates. -/
@[simp]
theorem multiplierlessPDFTCircuit_addCount (M : ℕ) :
    (multiplierlessPDFTCircuit M).addCount = M := by
  let emb : Fin M ↪ Fin (multiplierlessPDFTCircuit M).size :=
    ⟨fun j ↦ ⟨j.val, lt_of_lt_of_eq (by omega : j.val < 2 * M)
      (multiplierlessPDFTCircuit_size M).symm⟩,
     fun j₁ j₂ h ↦
      Fin.ext (congrArg (Fin.val (n := (multiplierlessPDFTCircuit M).size)) h)⟩
  rw [ArithCircuit.addCount_def]
  have hfilter : (Finset.univ.filter fun k : Fin (multiplierlessPDFTCircuit M).size ↦
      ((multiplierlessPDFTCircuit M).gates k).isAdd) =
      (Finset.univ : Finset (Fin M)).map emb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    rw [multiplierlessPDFTCircuit_gates]
    dsimp only [multiplierlessPDFTGate]
    by_cases hk : k.val < M
    · rw [dite_eq_left hk]
      simp only [ArithGate.isAdd_add, true_iff]
      exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    · rw [dite_eq_right hk]
      simp only [ArithGate.isAdd_sub, Bool.false_eq_true, false_iff]
      rintro ⟨j, hj⟩
      have hv : j.val = k.val := congrArg Fin.val hj
      exact hk (hv ▸ j.isLt)
  rw [hfilter, Finset.card_map, Finset.card_fin]

/-- `multiplierlessPDFTCircuit M` uses exactly $M = N / 2$ complex subtraction gates. -/
@[simp]
theorem multiplierlessPDFTCircuit_subCount (M : ℕ) :
    (multiplierlessPDFTCircuit M).subCount = M := by
  have htot := (multiplierlessPDFTCircuit M).addCount_add_subCount_add_mulCount
  rw [multiplierlessPDFTCircuit_addCount, multiplierlessPDFTCircuit_mulCount,
    multiplierlessPDFTCircuit_size] at htot
  omega

/-- `multiplierlessPDFTCircuit M` performs $4 M = 2 N$ primary input reads across its $2 M$
gates. -/
@[simp]
theorem multiplierlessPDFTCircuit_inputReads (M : ℕ) :
    (multiplierlessPDFTCircuit M).inputReads = 4 * M := by
  rw [ArithCircuit.inputReads_def]
  have hout : ∑ k : Fin (2 * M), ((multiplierlessPDFTCircuit M).output k).inputReads = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [multiplierlessPDFTCircuit_output, ArithWire.inputReads_gate]
  have hgate : ∑ k : Fin (multiplierlessPDFTCircuit M).size,
      ((multiplierlessPDFTCircuit M).gates k).inputReads = 4 * M := by
    have htwo (k : Fin (multiplierlessPDFTCircuit M).size) :
        ((multiplierlessPDFTCircuit M).gates k).inputReads = 2 := by
      rw [multiplierlessPDFTCircuit_gates]
      dsimp only [multiplierlessPDFTGate]
      split_ifs <;> simp
    simp_rw [htwo]
    rw [Finset.sum_const, Finset.card_fin, multiplierlessPDFTCircuit_size, smul_eq_mul]
    ring
  rw [hout, add_zero, hgate]

/-- Every gate of `multiplierlessPDFTCircuit M` ($M \ge 1$) references exactly two distinct input
samples rather than all $2 M$ samples. -/
theorem multiplierlessPDFTCircuit_gate_inputs_card (M : ℕ) [NeZero M]
    (k : Fin (multiplierlessPDFTCircuit M).size) :
    ((multiplierlessPDFTCircuit M).gates k).inputs.card = 2 := by
  have hM : 0 < M := NeZero.pos M
  have hk_lt : k.val < 2 * M := lt_of_lt_of_eq k.isLt (multiplierlessPDFTCircuit_size M)
  rw [multiplierlessPDFTCircuit_gates]
  dsimp only [multiplierlessPDFTGate]
  by_cases hk : k.val < M
  · rw [dite_eq_left hk, ArithGate.inputs_add, ArithWire.inputs_input, ArithWire.inputs_input]
    have hne : (⟨k.val, by omega⟩ : Fin (2 * M)) ≠ ⟨M + k.val, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    exact Finset.card_pair hne
  · rw [dite_eq_right hk, ArithGate.inputs_sub, ArithWire.inputs_input, ArithWire.inputs_input]
    have hne : (⟨k.val - M, by omega⟩ : Fin (2 * M)) ≠ ⟨k.val, hk_lt⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    exact Finset.card_pair hne

/-- Counting complex multiplications as the dominant instruction, `multiplierlessPDFTCircuit M`
has zero multiplication cost (`O(1)`) and meets the OFDM symbol-duration deadline
`ofdmSymbolDuration Δf` for all $\Delta f > 0$ and all $M \in \mathbb{N}$. -/
theorem multiplierlessPDFT_mul_meets_symbolDuration {Δf : ℝ} (hΔf : 0 < Δf) (c_mul : ℝ) (M : ℕ) :
    c_mul * ((multiplierlessPDFTCircuit M).mulCount : ℝ) ≤ ofdmSymbolDuration Δf := by
  rw [multiplierlessPDFTCircuit_mulCount, Nat.cast_zero, mul_zero, ofdmSymbolDuration_apply]
  exact (div_pos one_pos hΔf).le

/-- Counting all arithmetic instructions sequentially (`size = 2 M = N`), for any $\Delta f > 0$
and positive per-gate execution time `c_gate > 0`, `multiplierlessPDFTCircuit M` cannot eventually
stay within the constant OFDM symbol duration `ofdmSymbolDuration Δf` as $M \to \infty$. -/
theorem multiplierlessPDFT_size_violates_symbolDuration {Δf c_gate : ℝ} (hΔf : 0 < Δf)
    (hc : 0 < c_gate) :
    ¬ (∀ᶠ M : ℕ in Filter.atTop,
        c_gate * ((multiplierlessPDFTCircuit M).size : ℝ) ≤ ofdmSymbolDuration Δf) := by
  intro hev
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨K, hK⟩ := exists_nat_gt (ofdmSymbolDuration Δf / c_gate)
  let M : ℕ := max M₀ K
  have hle := hM₀ M (le_max_left M₀ K)
  rw [multiplierlessPDFTCircuit_size, Nat.cast_mul, Nat.cast_ofNat] at hle
  have hMK : (K : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right M₀ K)
  have hgt : ofdmSymbolDuration Δf < c_gate * (2 * (M : ℝ)) := by
    have h1 : ofdmSymbolDuration Δf < c_gate * (K : ℝ) := by
      have h1' := (div_lt_iff₀ hc).mp hK
      linarith
    have h0 : 0 ≤ ofdmSymbolDuration Δf := by
      rw [ofdmSymbolDuration_apply]
      exact (div_pos one_pos hΔf).le
    have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_le_of_lt (div_nonneg h0 hc.le) hK
    nlinarith
  linarith

end MultiplierlessPDFT

section NumerologyAndSetupCounts

/-- Concrete flexible non-power-of-two V-OFDM numerology at $L = 3$ and $N = 156$ ($M = 52$):
$3 \mid 156$, $156$ is not a power of two, `pdftCircuit 3 52` performs $468$ complex
multiplications, and $3^{-1} \cdot \mathrm{blockDFT}$ inverts `pdftRun 3 52` exactly. -/
theorem vofdm_flexible_numerology_156 :
    (3 ∣ 156) ∧
      (¬ ∃ i : ℕ, 156 = 2 ^ i) ∧
      (pdftCircuit 3 52).mulCount = 468 ∧
      ∀ X : Fin (3 * 52) → ℂ,
        (pdftCircuit 3 52).eval X = ZMod.blockUnnormalizedIDFT X ∧
          (3 : ℂ)⁻¹ • ZMod.blockDFT (pdftRun 3 52 X) = X := by
  refine ⟨⟨52, by norm_num⟩, ?_, ?_, fun X ↦ ⟨pdftCircuit_eval 3 52 X,
    inv_smul_blockDFT_pdftRun 3 52 X⟩⟩
  · rintro ⟨i, hi⟩
    by_cases h8 : 8 ≤ i
    · have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h8
      omega
    · push Not at h8
      interval_cases i <;> omega
  · rw [pdftCircuit_mulCount]
    norm_num

/-- Minimum arithmetic instruction count $5 N \lfloor \log_2 N \rfloor$ attributed to the
Cooley--Tukey FFT algorithm on power-of-two sizes $N = 2^i$. -/
def cooleyTukeyMinOps (N : ℕ) : ℕ :=
  5 * N * Nat.log 2 N

/-- Definitional equality for `cooleyTukeyMinOps`. -/
theorem cooleyTukeyMinOps_def (N : ℕ) :
    cooleyTukeyMinOps N = 5 * N * Nat.log 2 N := by rfl

@[simp, grind =]
theorem cooleyTukeyMinOps_apply (N : ℕ) :
    cooleyTukeyMinOps N = 5 * N * Nat.log 2 N := by rfl

/-- Exact Cooley--Tukey arithmetic instruction lower bounds for maximum FFT sizes in IEEE 802.11a
($N = 64 \mapsto 1920$), IEEE 802.11ac ($N = 512 \mapsto 23040$), and 5G NR
($N = 4096 \mapsto 245760$). -/
theorem cooleyTukeyMinOps_standards :
    cooleyTukeyMinOps 64 = 1920 ∧
      cooleyTukeyMinOps 512 = 23040 ∧
      cooleyTukeyMinOps 4096 = 245760 := by
  have h64 : Nat.log 2 (2 ^ 6) = 6 := Nat.log_pow (by norm_num) 6
  have h512 : Nat.log 2 (2 ^ 9) = 9 := Nat.log_pow (by norm_num) 9
  have h4096 : Nat.log 2 (2 ^ 12) = 12 := Nat.log_pow (by norm_num) 12
  rw [cooleyTukeyMinOps_apply, cooleyTukeyMinOps_apply, cooleyTukeyMinOps_apply,
    show (64 : ℕ) = 2 ^ 6 by norm_num, show (512 : ℕ) = 2 ^ 9 by norm_num,
    show (4096 : ℕ) = 2 ^ 12 by norm_num, h64, h512, h4096]
  norm_num

/-- Closed-form symbolic cardinality formula for the number of multiples of $L > 0$ in a closed
integer interval `Finset.Icc a b` with $a \ge 1$. -/
theorem card_Icc_filter_dvd {L a : ℕ} (hL : 0 < L) (ha : 1 ≤ a) (b : ℕ) :
    ((Finset.Icc a b).filter (fun N ↦ L ∣ N)).card = b / L - (a - 1) / L := by
  have heq : (Finset.Icc a b).filter (fun N ↦ L ∣ N) =
      (Finset.Icc ((a - 1) / L + 1) (b / L)).map
        ⟨fun k ↦ L * k, mul_right_injective₀ hL.ne'⟩ := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨haN, hNb⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · have hlt : a - 1 < k * L := by
          rw [Nat.mul_comm]
          omega
        exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hL).mpr hlt)
      · exact (Nat.le_div_iff_mul_le hL).mpr (Nat.mul_comm L k ▸ hNb)
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have hlt : a - 1 < k * L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_of_succ_le hk1)
      have hle : k * L ≤ b := (Nat.le_div_iff_mul_le hL).mp hk2
      refine ⟨⟨?_, Nat.mul_comm k L ▸ hle⟩, ⟨k, rfl⟩⟩
      rw [Nat.mul_comm] at hlt
      omega
  rw [heq, Finset.card_map, Nat.card_Icc]
  omega

/-- Exact counts of valid V-OFDM subcarrier setups ($L \mid N$) in `[100000, 600000]` for
$L = 2, 3, 4, 5$: `250001`, `166667`, `125001`, and `100001`. -/
theorem pdft_setup_counts_100k_600k :
    ((Finset.Icc 100000 600000).filter (fun N ↦ 2 ∣ N)).card = 250001 ∧
      ((Finset.Icc 100000 600000).filter (fun N ↦ 3 ∣ N)).card = 166667 ∧
      ((Finset.Icc 100000 600000).filter (fun N ↦ 4 ∣ N)).card = 125001 ∧
      ((Finset.Icc 100000 600000).filter (fun N ↦ 5 ∣ N)).card = 100001 := by
  rw [card_Icc_filter_dvd (by norm_num) (by norm_num),
    card_Icc_filter_dvd (by norm_num) (by norm_num),
    card_Icc_filter_dvd (by norm_num) (by norm_num),
    card_Icc_filter_dvd (by norm_num) (by norm_num)]
  norm_num

/-- Remainder adjustments $N - (N \bmod 3)$ yielding valid $L = 3$ V-OFDM sizes at the evaluation
grid points $10^5, 2 \cdot 10^5, 3 \cdot 10^5, 4 \cdot 10^5, 5 \cdot 10^5, 6 \cdot 10^5$. -/
theorem vofdm_mod_three_adjustments :
    (∀ N L : ℕ, L ∣ N - N % L) ∧
      100000 % 3 = 1 ∧ 200000 % 3 = 2 ∧ 300000 % 3 = 0 ∧
      400000 % 3 = 1 ∧ 500000 % 3 = 2 ∧ 600000 % 3 = 0 := by
  refine ⟨fun N L ↦ Nat.dvd_sub_mod N, ?_⟩
  norm_num

/-- Decidable characterization of exact powers of two via `Nat.log 2`. -/
theorem isPowerOfTwo_iff_eq_two_pow_log (N : ℕ) :
    (∃ i : ℕ, N = 2 ^ i) ↔ N = 2 ^ Nat.log 2 N := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [Nat.log_pow (by norm_num) i]
  · intro h
    exact ⟨Nat.log 2 N, h⟩

/-- In the range `[100000, 600000]`, the power-of-two FFT sizes form the three-element set
`{131072, 262144, 524288}` ($2^{17}, 2^{18}, 2^{19}$), giving exactly `3` setup choices. -/
theorem fft_power_of_two_setups_100k_600k :
    (Finset.Icc 100000 600000).filter (fun N ↦ N = 2 ^ Nat.log 2 N) =
        {131072, 262144, 524288} ∧
      ((Finset.Icc 100000 600000).filter (fun N ↦ N = 2 ^ Nat.log 2 N)).card = 3 := by
  have hset : (Finset.Icc 100000 600000).filter (fun N ↦ N = 2 ^ Nat.log 2 N) =
      {131072, 262144, 524288} := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_Icc, ← isPowerOfTwo_iff_eq_two_pow_log,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ha, hb⟩, ⟨i, rfl⟩⟩
      have hi17 : 17 ≤ i := by
        by_contra hlt
        push Not at hlt
        have hpow : 2 ^ i ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hi19 : i ≤ 19 := by
        by_contra hgt
        push Not at hgt
        have hpow : 2 ^ 20 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases i <;> norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨by norm_num, by norm_num⟩, ⟨17, by norm_num⟩⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, ⟨18, by norm_num⟩⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, ⟨19, by norm_num⟩⟩
  refine ⟨hset, ?_⟩
  rw [hset]
  norm_num

end NumerologyAndSetupCounts

end Papers.arxiv_2012_07497
