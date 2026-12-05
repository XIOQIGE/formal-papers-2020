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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2012_07497.Circuits

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Capacity-Complexity Limits of the Discrete Fourier Transform

Complete formalization under standard Lean axioms of Subsection II-A
of Queiroz, Vilela, and Monteiro, *Is FFT Fast Enough for Beyond 5G Communications? A
Throughput-Complexity Analysis for OFDM Signals* (`arXiv:2012.07497v1`):

1. **Direct $O(N^2)$ DFT circuit and complexity projections**:
   - Exact straight-line circuit realization `naiveDFTCircuit` of the direct $N$-point DFT with
     $N^2$ complex multiplications (`mulCount = N * N`, `size = 2 * (N * N)`), witnessing $O(N^2)$
     direct DFT complexity and inhabiting exact `dftFin` circuit families for all $N \ge 1$.
   - Totalized real-valued circuit complexity projections `circuitInputReadComplexity` and
     `circuitGateComplexity`, together with unconditional $\Omega(N)$ lower bounds
     `isBigO_id_circuitInputReadComplexity`, `isBigO_id_circuitInputReadComplexity_idft`, and
     `isBigO_id_circuitGateComplexity`.
2. **Capacity-complexity limits of the DFT**:
   - Equivalence and implications between `IsSCScalable`, `NonNullifyingSC`, and positive
     asymptotic limits of `scThroughputConst`.
   - Required $\Theta(N)$ asymptotic complexity for non-nullifying DFT throughput (`O(N)` upper
     bound `isBigO_id_of_nonNullifyingSC`, $\Theta(N)$ characterizations
     `isTheta_id_of_nonNullifyingSC` and `IsSCScalable.isTheta_id`, contrapositive throughput
     nullification `not_nonNullifyingSC_of_not_isTheta` and
     `tendsto_scThroughputConst_zero_of_not_isTheta`, and unconditional straight-line circuit
     versions `isTheta_circuitInputReadComplexity_of_nonNullifyingSC` and
     `isTheta_circuitGateComplexity_of_nonNullifyingSC`).
3. **Unbounded-SNR Karatsuba multiplication analysis**:
   - Karatsuba exponent `karatsubaExponent` ($\log_2 3$), tight enclosure
     `karatsubaExponent_sub_one_bounds` verifying $0.584 < \log_2 3 - 1 < 0.585$, and the
     $O(N / (\log_2 N)^{\log_2 3 - 1})$ upper bound `isBigO_karatsuba_dft_bound`.

## Main declarations

* `Papers.arxiv_2012_07497.naiveDFTCircuit`,
  `Papers.arxiv_2012_07497.circuitInputReadComplexity`,
  `Papers.arxiv_2012_07497.circuitGateComplexity`
* `Papers.arxiv_2012_07497.IsSCScalable.isTheta_id`,
  `Papers.arxiv_2012_07497.isBigO_id_of_nonNullifyingSC`,
  `Papers.arxiv_2012_07497.isTheta_id_of_nonNullifyingSC`,
  `Papers.arxiv_2012_07497.isTheta_circuitInputReadComplexity_of_nonNullifyingSC`,
  `Papers.arxiv_2012_07497.isTheta_circuitGateComplexity_of_nonNullifyingSC`
* `Papers.arxiv_2012_07497.karatsubaExponent`,
  `Papers.arxiv_2012_07497.karatsubaMultComplexity`,
  `Papers.arxiv_2012_07497.karatsubaExponent_sub_one_bounds`,
  `Papers.arxiv_2012_07497.le_karatsuba_dft_bound_of_scThroughput_ge`,
  `Papers.arxiv_2012_07497.isBigO_karatsuba_dft_bound`

## Source correspondence

* `pdft.tex` (`arXiv:2012.07497v1`, Subsection II-A, lines 283--397):
  - Lines 293--294: `naiveDFTCircuit`, `eval_naiveDFTCircuit`, `mulCount_naiveDFTCircuit`.
  - Eqs. -- & Def. 1:
    `scThroughputConst_eq_mul_div`, `IsSCScalable.tendsto_scThroughputConst`,
    `IsSCScalable.nonNullifyingSC`, `isSCScalable_iff_nonNullifyingSC_of_tendsto`.
  - Lemma 1:
    `eventually_le_linear_of_nonNullifyingSC`, `isBigO_id_of_nonNullifyingSC`,
    `isTheta_id_of_nonNullifyingSC`, `not_nonNullifyingSC_of_not_isTheta`,
    `tendsto_scThroughputConst_zero_of_not_isTheta`,
    `tendsto_scThroughputConst_zero_of_tendsto_div_atTop`,
    `isTheta_circuitInputReadComplexity_of_nonNullifyingSC`,
    `isTheta_circuitGateComplexity_of_nonNullifyingSC`.
  - Lines 388--397 (Karatsuba unbounded-SNR bound): `karatsubaExponent`,
    `karatsubaMultComplexity`, `karatsubaExponent_sub_one_bounds`,
    `le_karatsuba_dft_bound_of_scThroughput_ge`, `isBigO_karatsuba_dft_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_07497

open scoped BigOperators ZMod

/-! ### Direct $O(N^2)$ DFT Circuit and Circuit Complexity Projections -/

section DirectDFTCircuit

private noncomputable def dftTwiddle (N k t : ℕ) : ℂ :=
  Complex.exp (-2 * ↑Real.pi * Complex.I * ((k : ℂ) * (t : ℂ) / (N : ℂ)))

/-- Direct straight-line arithmetic circuit computing the $N$-point DFT `dftFin N` using $N^2$
complex multiplication gates followed by $N^2$ accumulation gates (`size = 2 * N ^ 2`). -/
noncomputable def naiveDFTCircuit (N : ℕ) [NeZero N] : ArithCircuit N where
  size := 2 * (N * N)
  gates g :=
    if hg : g.val < N * N then
      have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      .mul (.input ⟨g.val % N, Nat.mod_lt _ hN⟩) (.const (dftTwiddle N (g.val / N) (g.val % N)))
    else
      let m := g.val - N * N
      let k := m / N
      let t := m % N
      have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      have hm_lt : m < N * N := by omega
      have hk_lt : k < N := (Nat.div_lt_iff_lt_mul hN).mpr hm_lt
      have ht_lt : t < N := Nat.mod_lt m hN
      have hmul_lt : k * N + t < g.val := by
        have h1 : k * N + t < N * N := by
          calc k * N + t < k * N + N := Nat.add_lt_add_left ht_lt _
            _ = (k + 1) * N := by ring
            _ ≤ N * N := Nat.mul_le_mul_right N hk_lt
        omega
      if ht0 : t = 0 then
        .add (.const 0) (.gate ⟨k * N + t, hmul_lt⟩)
      else
        have hprev_eq : N * N + (k * N + (t - 1)) = g.val - 1 := by
          have hdiv : N * (m / N) + m % N = m := Nat.div_add_mod m N
          have hkN : k * N + t = m := by dsimp [k, t]; linarith
          omega
        .add (.gate ⟨N * N + (k * N + (t - 1)), by omega⟩) (.gate ⟨k * N + t, hmul_lt⟩)
  output k :=
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hout_lt : N * N + (k.val * N + (N - 1)) < 2 * (N * N) := by
      have h1 : k.val * N + (N - 1) < N * N := by
        calc k.val * N + (N - 1) < k.val * N + N := Nat.add_lt_add_left (by omega) _
          _ = (k.val + 1) * N := by ring
          _ ≤ N * N := Nat.mul_le_mul_right N k.isLt
      omega
    .gate ⟨N * N + (k.val * N + (N - 1)), hout_lt⟩

/-- Number of binary gates in `naiveDFTCircuit N` is $2 N^2$. -/
@[simp]
theorem size_naiveDFTCircuit (N : ℕ) [NeZero N] :
    (naiveDFTCircuit N).size = 2 * (N * N) := by rfl

/-- Number of complex multiplication gates in `naiveDFTCircuit N` is exactly $N^2$. -/
theorem mulCount_naiveDFTCircuit (N : ℕ) [NeZero N] :
    (naiveDFTCircuit N).mulCount = N * N := by
  rw [ArithCircuit.mulCount_def]
  have hfilter : (Finset.univ.filter fun g : Fin (naiveDFTCircuit N).size ↦
      ((naiveDFTCircuit N).gates g).isMul) =
      Finset.univ.filter (fun g : Fin (naiveDFTCircuit N).size ↦ g.val < N * N) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp [naiveDFTCircuit]
    split_ifs with hg ht0
    · simp [hg]
    · simp [hg]
    · simp [hg]
  rw [hfilter]
  let e : Fin (N * N) ↪ Fin (naiveDFTCircuit N).size :=
    ⟨fun i ↦ ⟨i.val, by rw [size_naiveDFTCircuit]; omega⟩,
      fun i j h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  have himg : (Finset.univ.filter fun g : Fin (naiveDFTCircuit N).size ↦ g.val < N * N) =
      Finset.univ.map e := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hg
      exact ⟨⟨g.val, hg⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [himg, Finset.card_map, Finset.card_fin]

private lemma gates_naiveDFTCircuit_mul (N : ℕ) [NeZero N] {k t : ℕ} (hk : k < N) (ht : t < N)
    (hlt : k * N + t < (naiveDFTCircuit N).size) :
    (naiveDFTCircuit N).gates ⟨k * N + t, hlt⟩ =
      .mul (.input ⟨t, ht⟩) (.const (dftTwiddle N k t)) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlt_NN : k * N + t < N * N := by
    calc k * N + t < k * N + N := Nat.add_lt_add_left ht _
      _ = (k + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N hk
  have hmod : (k * N + t) % N = t := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]
  have hdiv : (k * N + t) / N = k := by
    rw [Nat.mul_comm k N, Nat.mul_add_div hN, Nat.div_eq_of_lt ht, add_zero]
  change (if hg : k * N + t < N * N then _ else _) = _
  rw [dite_eq_left hlt_NN]
  change ArithGate.mul (ArithWire.input ⟨(k * N + t) % N, Nat.mod_lt _ hN⟩)
    (ArithWire.const (dftTwiddle N ((k * N + t) / N) ((k * N + t) % N))) = _
  have hfin : (⟨(k * N + t) % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨t, ht⟩ := Fin.ext hmod
  rw [hfin, hdiv, hmod]

private lemma gates_naiveDFTCircuit_acc_zero (N : ℕ) [NeZero N] (k : ℕ)
    (hlt : N * N + (k * N + 0) < (naiveDFTCircuit N).size) :
    (naiveDFTCircuit N).gates ⟨N * N + (k * N + 0), hlt⟩ =
      .add (.const 0) (.gate ⟨k * N + 0, show k * N + 0 < N * N + (k * N + 0) by
        have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        have : 0 < N * N := Nat.mul_pos hN hN
        omega⟩) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hnot : ¬ (N * N + (k * N + 0) < N * N) := by omega
  have hsub : N * N + (k * N + 0) - N * N = k * N := by omega
  have hmod : (k * N) % N = 0 := Nat.mul_mod_left k N
  have hdiv : (k * N) / N = k := Nat.mul_div_cancel k hN
  change (if hg : N * N + (k * N + 0) < N * N then _ else _) = _
  rw [dite_eq_right hnot]
  dsimp only
  have hcond : (N * N + (k * N + 0) - N * N) % N = 0 := by rw [hsub, hmod]
  rw [dite_eq_left hcond]
  congr 2
  exact Fin.ext (by rw [Fin.val_mk, Fin.val_mk, hsub, hmod, hdiv])

private lemma gates_naiveDFTCircuit_acc_succ (N : ℕ) [NeZero N] {k s : ℕ} (hk : k < N)
    (ht : s + 1 < N) (hlt : N * N + (k * N + (s + 1)) < (naiveDFTCircuit N).size) :
    (naiveDFTCircuit N).gates ⟨N * N + (k * N + (s + 1)), hlt⟩ =
      .add (.gate ⟨N * N + (k * N + s),
          show N * N + (k * N + s) < N * N + (k * N + (s + 1)) by omega⟩)
        (.gate ⟨k * N + (s + 1), show k * N + (s + 1) < N * N + (k * N + (s + 1)) by
          have : k * N + (s + 1) < N * N := by
            calc k * N + (s + 1) < k * N + N := Nat.add_lt_add_left ht _
              _ = (k + 1) * N := by ring
              _ ≤ N * N := Nat.mul_le_mul_right N hk
          omega⟩) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hnot : ¬ (N * N + (k * N + (s + 1)) < N * N) := by omega
  have hsub : N * N + (k * N + (s + 1)) - N * N = k * N + (s + 1) := by omega
  have hmod : (k * N + (s + 1)) % N = s + 1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]
  have hdiv : (k * N + (s + 1)) / N = k := by
    rw [Nat.mul_comm k N, Nat.mul_add_div hN, Nat.div_eq_of_lt ht, add_zero]
  change (if hg : N * N + (k * N + (s + 1)) < N * N then _ else _) = _
  rw [dite_eq_right hnot]
  dsimp only
  have hcond : (N * N + (k * N + (s + 1)) - N * N) % N ≠ 0 := by rw [hsub, hmod]; omega
  rw [dite_eq_right hcond]
  congr 1
  · exact congrArg ArithWire.gate
      (Fin.ext (by rw [Fin.val_mk, Fin.val_mk, hsub, hmod, hdiv]; omega))
  · exact congrArg ArithWire.gate
      (Fin.ext (by rw [Fin.val_mk, Fin.val_mk, hsub, hmod, hdiv]))

private lemma naiveDFTCircuit_mul_val (N : ℕ) [NeZero N] (Y : Fin N → ℂ)
    {k t : ℕ} (hk : k < N) (ht : t < N) :
    (naiveDFTCircuit N).gateValAux Y (k * N + t) = Y ⟨t, ht⟩ * dftTwiddle N k t := by
  have hlt : k * N + t < (naiveDFTCircuit N).size := by
    rw [size_naiveDFTCircuit]
    have : k * N + t < N * N := by
      calc k * N + t < k * N + N := Nat.add_lt_add_left ht _
        _ = (k + 1) * N := by ring
        _ ≤ N * N := Nat.mul_le_mul_right N hk
    omega
  rw [ArithCircuit.gateValAux_of_lt _ _ hlt, gates_naiveDFTCircuit_mul N hk ht hlt,
    ArithGate.evalWith_mul, ArithWire.evalWith_input, ArithWire.evalWith_const]

private lemma naiveDFTCircuit_acc_val (N : ℕ) [NeZero N] (Y : Fin N → ℂ)
    {k t : ℕ} (hk : k < N) (ht : t < N) :
    (naiveDFTCircuit N).gateValAux Y (N * N + (k * N + t)) =
      ∑ s ∈ Finset.range (t + 1),
        if hs : s < N then Y ⟨s, hs⟩ * dftTwiddle N k s else 0 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  induction t with
  | zero =>
    have hlt : N * N + (k * N + 0) < (naiveDFTCircuit N).size := by
      rw [size_naiveDFTCircuit]
      have : k * N < N * N := Nat.mul_lt_mul_of_pos_right hk hN
      omega
    rw [ArithCircuit.gateValAux_of_lt _ _ hlt, gates_naiveDFTCircuit_acc_zero N k hlt,
      ArithGate.evalWith_add, ArithWire.evalWith_const, ArithWire.evalWith_gate, zero_add,
      naiveDFTCircuit_mul_val N Y hk hN, Finset.sum_range_one, dite_eq_left hN]
  | succ s ih =>
    have hs_lt : s < N := by omega
    have hlt : N * N + (k * N + (s + 1)) < (naiveDFTCircuit N).size := by
      rw [size_naiveDFTCircuit]
      have : k * N + (s + 1) < N * N := by
        calc k * N + (s + 1) < k * N + N := Nat.add_lt_add_left ht _
          _ = (k + 1) * N := by ring
          _ ≤ N * N := Nat.mul_le_mul_right N hk
      omega
    rw [ArithCircuit.gateValAux_of_lt _ _ hlt, gates_naiveDFTCircuit_acc_succ N hk ht hlt,
      ArithGate.evalWith_add, ArithWire.evalWith_gate, ArithWire.evalWith_gate, ih hs_lt,
      naiveDFTCircuit_mul_val N Y hk ht, Finset.sum_range_succ _ (s + 1), dite_eq_left ht]

/-- `naiveDFTCircuit N` computes the exact $N$-point discrete Fourier transform `dftFin N`. -/
theorem eval_naiveDFTCircuit (N : ℕ) [NeZero N] (Y : Fin N → ℂ) :
    (naiveDFTCircuit N).eval Y = dftFin N Y := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  ext k
  have hout : (naiveDFTCircuit N).output k =
      .gate ⟨N * N + (k.val * N + (N - 1)), by
        rw [size_naiveDFTCircuit]
        have : k.val * N + (N - 1) < N * N := by
          calc k.val * N + (N - 1) < k.val * N + N := Nat.add_lt_add_left (by omega) _
            _ = (k.val + 1) * N := by ring
            _ ≤ N * N := Nat.mul_le_mul_right N k.isLt
        omega⟩ := rfl
  rw [ArithCircuit.eval_apply, hout, ArithCircuit.wireVal_gate,
    naiveDFTCircuit_acc_val N Y k.isLt (by omega), Nat.sub_add_cancel hN,
    dftFin_apply_eq_sum_range N Y k.isLt]
  rfl

/-- Totalized real-valued primary input-read complexity $N \mapsto \mathrm{inputReads}(C_N)$ of a
family of straight-line arithmetic circuits indexed by $N \ge 1$ (`0` at $N = 0$). -/
def circuitInputReadComplexity (C : (N : ℕ) → [NeZero N] → ArithCircuit N) (N : ℕ) : ℝ :=
  if h : N ≠ 0 then ((@C N ⟨h⟩).inputReads : ℝ) else 0

/-- Definitional equality for `circuitInputReadComplexity`. -/
theorem circuitInputReadComplexity_def (C : (N : ℕ) → [NeZero N] → ArithCircuit N) :
    circuitInputReadComplexity C =
      fun N : ℕ ↦ if h : N ≠ 0 then ((@C N ⟨h⟩).inputReads : ℝ) else 0 := by rfl

/-- Evaluation of `circuitInputReadComplexity` for $N \ne 0$. -/
@[simp, grind =]
theorem circuitInputReadComplexity_of_neZero (C : (N : ℕ) → [NeZero N] → ArithCircuit N)
    (N : ℕ) [h : NeZero N] :
    circuitInputReadComplexity C N = ((C N).inputReads : ℝ) := by
  rw [circuitInputReadComplexity, dite_eq_left h.ne]

/-- Value of `circuitInputReadComplexity` at $N = 0$. -/
@[simp]
theorem circuitInputReadComplexity_zero (C : (N : ℕ) → [NeZero N] → ArithCircuit N) :
    circuitInputReadComplexity C 0 = 0 := by
  simp [circuitInputReadComplexity]

/-- Totalized real-valued binary gate complexity $N \mapsto \mathrm{size}(C_N)$ of a family of
straight-line arithmetic circuits indexed by $N \ge 1$ (`0` at $N = 0$). -/
def circuitGateComplexity (C : (N : ℕ) → [NeZero N] → ArithCircuit N) (N : ℕ) : ℝ :=
  if h : N ≠ 0 then ((@C N ⟨h⟩).size : ℝ) else 0

/-- Definitional equality for `circuitGateComplexity`. -/
theorem circuitGateComplexity_def (C : (N : ℕ) → [NeZero N] → ArithCircuit N) :
    circuitGateComplexity C =
      fun N : ℕ ↦ if h : N ≠ 0 then ((@C N ⟨h⟩).size : ℝ) else 0 := by rfl

/-- Evaluation of `circuitGateComplexity` for $N \ne 0$. -/
@[simp, grind =]
theorem circuitGateComplexity_of_neZero (C : (N : ℕ) → [NeZero N] → ArithCircuit N)
    (N : ℕ) [h : NeZero N] :
    circuitGateComplexity C N = ((C N).size : ℝ) := by
  rw [circuitGateComplexity, dite_eq_left h.ne]

/-- Value of `circuitGateComplexity` at $N = 0$. -/
@[simp]
theorem circuitGateComplexity_zero (C : (N : ℕ) → [NeZero N] → ArithCircuit N) :
    circuitGateComplexity C 0 = 0 := by
  simp [circuitGateComplexity]

/-- Any family of straight-line circuits computing `dftFin` has $\Omega(N)$ primary input-read
complexity. -/
theorem isBigO_id_circuitInputReadComplexity
    (C : (N : ℕ) → [NeZero N] → ArithCircuit N)
    (hC : ∀ (N : ℕ) [NeZero N] (Y : Fin N → ℂ), (C N).eval Y = dftFin N Y) :
    (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] circuitInputReadComplexity C := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  rw [circuitInputReadComplexity_of_neZero, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg N),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (C N).inputReads_ge_of_eval_eq_dftFin N (hC N)

/-- Any family of straight-line circuits computing `unnormalizedIDFTFin` has $\Omega(N)$ primary
input-read complexity. -/
theorem isBigO_id_circuitInputReadComplexity_idft
    (C : (N : ℕ) → [NeZero N] → ArithCircuit N)
    (hC : ∀ (N : ℕ) [NeZero N] (X : Fin N → ℂ), (C N).eval X = unnormalizedIDFTFin N X) :
    (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] circuitInputReadComplexity C := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  rw [circuitInputReadComplexity_of_neZero, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg N),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (C N).inputReads_ge_of_eval_eq_unnormalizedIDFTFin N (hC N)

/-- Any family of straight-line circuits computing `dftFin` has $\Omega(N)$ binary gate
complexity. -/
theorem isBigO_id_circuitGateComplexity
    (C : (N : ℕ) → [NeZero N] → ArithCircuit N)
    (hC : ∀ (N : ℕ) [NeZero N] (Y : Fin N → ℂ), (C N).eval Y = dftFin N Y) :
    (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] circuitGateComplexity C := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have : NeZero N := ⟨by omega⟩
  rw [circuitGateComplexity_of_neZero, Real.norm_of_nonneg (Nat.cast_nonneg N),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (C N).two_mul_size_ge_of_eval_eq_dftFin hN (hC N)

end DirectDFTCircuit

/-! ### Subsection II-A: Capacity-Complexity Limits of the DFT Computation -/

section CapacityComplexityLimits

/-- Algebraic factorization $SC_{DFT}(N) = \frac{d}{c} \cdot \frac{N}{T_{DFT}(N)}$ separating
constellation constants from the subcarrier-to-complexity ratio. -/
theorem scThroughputConst_eq_mul_div (T_DFT : ℕ → ℝ) (d c : ℝ) (N : ℕ) :
    scThroughputConst T_DFT d c N = (d / c) * ((N : ℝ) / T_DFT N) := by
  rw [scThroughputConst_apply]
  ring

/-- Positive capacity-complexity scalability `IsSCScalable T_DFT` implies that the
constant-constellation spectro-computational throughput converges to a strictly positive limit. -/
theorem IsSCScalable.tendsto_scThroughputConst {T_DFT : ℕ → ℝ} (h : IsSCScalable T_DFT)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    ∃ S : ℝ, 0 < S ∧ Filter.Tendsto (scThroughputConst T_DFT d c) Filter.atTop (nhds S) := by
  rcases isSCScalable_iff _ |>.mp h with ⟨L, hL, htend⟩
  refine ⟨(d / c) * L, mul_pos (div_pos hd hc) hL, ?_⟩
  exact (htend.const_mul (d / c)).congr fun N ↦ (scThroughputConst_eq_mul_div T_DFT d c N).symm

/-- Positive capacity-complexity scalability `IsSCScalable T_DFT` implies `NonNullifyingSC`. -/
theorem IsSCScalable.nonNullifyingSC {T_DFT : ℕ → ℝ} (h : IsSCScalable T_DFT)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    NonNullifyingSC T_DFT d c := by
  rcases h.tendsto_scThroughputConst hd hc with ⟨S, hS, htend⟩
  rw [nonNullifyingSC_iff]
  exact ⟨S / 2, half_pos hS,
    (tendsto_order.mp htend).1 (S / 2) (half_lt_self hS) |>.mono fun _ hlt ↦ hlt.le⟩

/-- When the asymptotic ratio $\lim_{N\to\infty} N / T_{DFT}(N) = L$ exists, scalability
`IsSCScalable T_DFT` is equivalent to `NonNullifyingSC T_DFT d c` for any $d, c > 0$. -/
theorem isSCScalable_iff_nonNullifyingSC_of_tendsto {T_DFT : ℕ → ℝ} {L d c : ℝ}
    (htend : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / T_DFT N) Filter.atTop (nhds L))
    (hd : 0 < d) (hc : 0 < c) :
    IsSCScalable T_DFT ↔ NonNullifyingSC T_DFT d c := by
  constructor
  · exact fun h ↦ h.nonNullifyingSC hd hc
  · rw [nonNullifyingSC_iff, isSCScalable_iff]
    rintro ⟨k, hk, hev⟩
    have htend_sc : Filter.Tendsto (scThroughputConst T_DFT d c) Filter.atTop
        (nhds ((d / c) * L)) :=
      (htend.const_mul (d / c)).congr fun N ↦ (scThroughputConst_eq_mul_div T_DFT d c N).symm
    exact ⟨L, pos_of_mul_pos_right (hk.trans_le (ge_of_tendsto htend_sc hev))
      (div_pos hd hc).le, htend⟩

/-- Positive capacity-complexity scalability `IsSCScalable T_DFT` directly implies $T_{DFT}(N) =
\Theta(N)$. -/
theorem IsSCScalable.isTheta_id {T_DFT : ℕ → ℝ} (h : IsSCScalable T_DFT) :
    T_DFT =Θ[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  rcases isSCScalable_iff _ |>.mp h with ⟨L, hL, htend⟩
  exact Asymptotics.isTheta_of_div_tendsto_nhds_ne_zero htend hL.ne'

/-- If `scThroughputConst T_DFT d c` remains at least $k > 0$ eventually (with $d, c > 0$), then
$T_{DFT}(N)$ is eventually strictly positive and bounded above by $\frac{d}{c k} N$. -/
theorem eventually_le_linear_of_nonNullifyingSC {T_DFT : ℕ → ℝ} {d c k : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hk : 0 < k)
    (hev : ∀ᶠ N : ℕ in Filter.atTop, k ≤ scThroughputConst T_DFT d c N) :
    ∀ᶠ N : ℕ in Filter.atTop, 0 < T_DFT N ∧ T_DFT N ≤ (d / (c * k)) * (N : ℝ) := by
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
  have hNd_pos : 0 < (N : ℝ) * d := mul_pos (Nat.cast_pos.mpr hN1) hd
  rw [scThroughputConst_apply] at hN
  have hcT_pos : 0 < c * T_DFT N := by
    by_contra hle; push Not at hle
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hNd_pos.le hle)) (hk.trans_le hN)
  refine ⟨pos_of_mul_pos_right hcT_pos hc.le, ?_⟩
  have hmul : k * (c * T_DFT N) ≤ (N : ℝ) * d := (le_div_iff₀ hcT_pos).mp hN
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc hk)]
  linarith

/-- Non-nullifying spectro-computational throughput under constant constellation parameters
($d > 0$, $c > 0$) forces $T_{DFT}(N) = O(N)$. -/
theorem isBigO_id_of_nonNullifyingSC {T_DFT : ℕ → ℝ} {d c : ℝ}
    (hd : 0 < d) (hc : 0 < c) (h : NonNullifyingSC T_DFT d c) :
    T_DFT =O[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  rcases nonNullifyingSC_iff _ _ _ |>.mp h with ⟨k, hk, hev⟩
  refine Asymptotics.IsBigO.of_bound (d / (c * k)) ?_
  filter_upwards [eventually_le_linear_of_nonNullifyingSC hd hc hk hev] with N ⟨hpos, hle⟩
  rwa [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (Nat.cast_nonneg N)]

/-- Any $\Omega(N)$ DFT complexity whose constant-constellation spectro-computational throughput
does not nullify must run in $\Theta(N)$ time complexity. -/
theorem isTheta_id_of_nonNullifyingSC {T_DFT : ℕ → ℝ} {d c : ℝ}
    (hd : 0 < d) (hc : 0 < c)
    (hΩ : (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] T_DFT)
    (hSC : NonNullifyingSC T_DFT d c) :
    T_DFT =Θ[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) :=
  (isBigO_id_of_nonNullifyingSC hd hc hSC).antisymm hΩ

/-- Contrapositive form: for any $\Omega(N)$ DFT algorithm that does not run in $\Theta(N)$ time,
its constant-constellation spectro-computational throughput cannot remain bounded away from
zero. -/
theorem not_nonNullifyingSC_of_not_isTheta {T_DFT : ℕ → ℝ} {d c : ℝ}
    (hd : 0 < d) (hc : 0 < c)
    (hΩ : (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] T_DFT)
    (hnot : ¬ (T_DFT =Θ[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)))) :
    ¬ NonNullifyingSC T_DFT d c :=
  fun hSC ↦ hnot (isTheta_id_of_nonNullifyingSC hd hc hΩ hSC)

/-- Limit-nullification form: if $T_{DFT}(N) \ge 0$ eventually, $T_{DFT} = \Omega(N)$, $T_{DFT}$
is not $\Theta(N)$, and $\lim_{N\to\infty} SC_{DFT}(N) = S$ exists, then $S = 0$. -/
theorem tendsto_scThroughputConst_zero_of_not_isTheta {T_DFT : ℕ → ℝ} {d c S : ℝ}
    (hd : 0 < d) (hc : 0 < c)
    (hnonneg : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ T_DFT N)
    (hΩ : (fun N : ℕ ↦ (N : ℝ)) =O[Filter.atTop] T_DFT)
    (hnot : ¬ (T_DFT =Θ[Filter.atTop] (fun N : ℕ ↦ (N : ℝ))))
    (htend : Filter.Tendsto (scThroughputConst T_DFT d c) Filter.atTop (nhds S)) :
    Filter.Tendsto (scThroughputConst T_DFT d c) Filter.atTop (nhds 0) := by
  have hS_nonneg : 0 ≤ S := ge_of_tendsto htend <| hnonneg.mono fun N hN ↦ by
    rw [scThroughputConst_apply]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg N) hd.le) (mul_nonneg hc.le hN)
  have hS_le : S ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hSC : NonNullifyingSC T_DFT d c := (nonNullifyingSC_iff _ _ _).mpr
      ⟨S / 2, half_pos hpos,
        (tendsto_order.mp htend).1 (S / 2) (half_lt_self hpos) |>.mono fun _ hlt ↦ hlt.le⟩
    exact not_nonNullifyingSC_of_not_isTheta hd hc hΩ hnot hSC
  rwa [le_antisymm hS_le hS_nonneg] at htend

/-- Superlinear complexity $T_{DFT}(N) / N \to \infty$ forces `scThroughputConst T_DFT d c` to
converge to $0$ without assuming existence of the throughput limit a priori. -/
theorem tendsto_scThroughputConst_zero_of_tendsto_div_atTop {T_DFT : ℕ → ℝ} (d c : ℝ)
    (hsuper : Filter.Tendsto (fun N : ℕ ↦ T_DFT N / (N : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (scThroughputConst T_DFT d c) Filter.atTop (nhds 0) := by
  have hratio : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / T_DFT N) Filter.atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp hsuper).congr fun N ↦ inv_div (T_DFT N) (N : ℝ)
  have hmul := hratio.const_mul (d / c)
  rw [mul_zero] at hmul
  exact hmul.congr fun N ↦ (scThroughputConst_eq_mul_div T_DFT d c N).symm

/-- Unconditional straight-line circuit theorem (input reads): for any family of circuits
computing `dftFin`, non-nullifying spectro-computational throughput forces $\Theta(N)$ input-read
complexity without assuming an external $\Omega(N)$ hypothesis. -/
theorem isTheta_circuitInputReadComplexity_of_nonNullifyingSC
    (C : (N : ℕ) → [NeZero N] → ArithCircuit N)
    (hC : ∀ (N : ℕ) [NeZero N] (Y : Fin N → ℂ), (C N).eval Y = dftFin N Y)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hSC : NonNullifyingSC (circuitInputReadComplexity C) d c) :
    circuitInputReadComplexity C =Θ[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) :=
  isTheta_id_of_nonNullifyingSC hd hc (isBigO_id_circuitInputReadComplexity C hC) hSC

/-- Unconditional straight-line circuit theorem (binary gates): for any family of circuits
computing `dftFin`, non-nullifying spectro-computational throughput forces $\Theta(N)$ gate-count
complexity without assuming an external $\Omega(N)$ hypothesis. -/
theorem isTheta_circuitGateComplexity_of_nonNullifyingSC
    (C : (N : ℕ) → [NeZero N] → ArithCircuit N)
    (hC : ∀ (N : ℕ) [NeZero N] (Y : Fin N → ℂ), (C N).eval Y = dftFin N Y)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hSC : NonNullifyingSC (circuitGateComplexity C) d c) :
    circuitGateComplexity C =Θ[Filter.atTop] (fun N : ℕ ↦ (N : ℝ)) :=
  isTheta_id_of_nonNullifyingSC hd hc (isBigO_id_circuitGateComplexity C hC) hSC

/-! #### Unbounded-SNR Karatsuba Multiplication Remark -/

/-- Karatsuba multiplication exponent $\log_2 3 = \frac{\ln 3}{\ln 2}$. -/
noncomputable def karatsubaExponent : ℝ :=
  Real.log 3 / Real.log 2

/-- Definitional equality for `karatsubaExponent`. -/
theorem karatsubaExponent_def : karatsubaExponent = Real.log 3 / Real.log 2 := by rfl

/-- Tight rational enclosure $0.584 < \log_2 3 - 1 < 0.585$ matching the $0.585$ exponent reported
for Karatsuba multiplication. -/
theorem karatsubaExponent_sub_one_bounds :
    (0.584 : ℝ) < karatsubaExponent - 1 ∧ karatsubaExponent - 1 < (0.585 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [karatsubaExponent_def]
  constructor
  · have hpow : ((2 : ℝ) ^ (198 : ℕ)) < (3 : ℝ) ^ (125 : ℕ) := by
      exact_mod_cast (by decide : (2 : ℕ) ^ 198 < 3 ^ 125)
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hdiv : (198 : ℝ) / 125 < Real.log 3 / Real.log 2 := by
      rw [div_lt_div_iff₀ (by norm_num) hlog2_pos]; linarith
    linarith
  · have hpow : ((3 : ℝ) ^ (200 : ℕ)) < (2 : ℝ) ^ (317 : ℕ) := by
      calc ((3 : ℝ) ^ (200 : ℕ)) < (2 : ℝ) ^ (200 : ℕ) * (2 : ℝ) ^ (117 : ℕ) := by norm_num
        _ = (2 : ℝ) ^ (317 : ℕ) := by rw [← pow_add]
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hdiv : Real.log 3 / Real.log 2 < (317 : ℝ) / 200 := by
      rw [div_lt_div_iff₀ hlog2_pos (by norm_num)]; linarith
    linarith

/-- Model $d$-bit Karatsuba multiplication complexity $T_{MULT}(d) = c_K \cdot d^{\log_2 3}$. -/
noncomputable def karatsubaMultComplexity (c_K : ℝ) (d : ℝ) : ℝ :=
  c_K * d ^ karatsubaExponent

/-- Definitional equality for `karatsubaMultComplexity`. -/
theorem karatsubaMultComplexity_def (c_K : ℝ) :
    karatsubaMultComplexity c_K = fun d : ℝ ↦ c_K * d ^ karatsubaExponent := by rfl

/-- Pointwise evaluation of `karatsubaMultComplexity`. -/
@[simp, grind =]
theorem karatsubaMultComplexity_apply (c_K d : ℝ) :
    karatsubaMultComplexity c_K d = c_K * d ^ karatsubaExponent := by rfl

private lemma karatsuba_step_bound {Tval c_K k Nval d : ℝ}
    (hcK : 0 < c_K) (hk : 0 < k) (hN_pos : 0 < Nval) (hd_pos : 0 < d)
    (hsc : k ≤ Nval * d / (c_K * d ^ karatsubaExponent * Tval)) :
    0 < Tval ∧ k * (c_K * d ^ (karatsubaExponent - 1) * Tval) ≤ Nval := by
  have hnum_pos : 0 < Nval * d := mul_pos hN_pos hd_pos
  have hcKd_pos : 0 < c_K * d ^ karatsubaExponent :=
    mul_pos hcK (Real.rpow_pos_of_pos hd_pos _)
  have hden_pos : 0 < c_K * d ^ karatsubaExponent * Tval := by
    by_contra hle; push Not at hle
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hnum_pos.le hle)) (hk.trans_le hsc)
  have hmul : k * (c_K * d ^ karatsubaExponent * Tval) ≤ Nval * d :=
    (le_div_iff₀ hden_pos).mp hsc
  have hrpow : d ^ karatsubaExponent = d ^ (karatsubaExponent - 1) * d := by
    calc d ^ karatsubaExponent
        = d ^ ((karatsubaExponent - 1) + 1) := by ring_nf
      _ = d ^ (karatsubaExponent - 1) * d ^ (1 : ℝ) := Real.rpow_add hd_pos _ _
      _ = d ^ (karatsubaExponent - 1) * d := by rw [Real.rpow_one]
  rw [hrpow] at hmul
  refine ⟨pos_of_mul_pos_right hden_pos hcKd_pos.le, le_of_mul_le_mul_right ?_ hd_pos⟩
  calc k * (c_K * d ^ (karatsubaExponent - 1) * Tval) * d
      = k * (c_K * (d ^ (karatsubaExponent - 1) * d) * Tval) := by ring
    _ ≤ Nval * d := hmul

/-- When constellation size scales with $N$ ($M(N) = N$) and multiplication uses
`karatsubaMultComplexity c_K` ($c_K > 0$), maintaining spectro-computational throughput at least
$k > 0$ forces $T_{DFT}(N) \le \frac{1}{c_K k} \frac{N}{(\log_2 N)^{\log_2 3 - 1}}$ for $N \ge 2$.
-/
theorem le_karatsuba_dft_bound_of_scThroughput_ge {T_DFT : ℕ → ℝ} {c_K k : ℝ}
    (hcK : 0 < c_K) (hk : 0 < k) {N : ℕ} (hN : 2 ≤ N)
    (hsc : k ≤ scThroughput T_DFT (karatsubaMultComplexity c_K) (N : ℝ) N) :
    0 < T_DFT N ∧
      T_DFT N ≤
        (1 / (c_K * k)) * (N : ℝ) / (Real.log N / Real.log 2) ^ (karatsubaExponent - 1) := by
  set d : ℝ := Real.log N / Real.log 2
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hd_pos : 0 < d := div_pos (Real.log_pos hN_gt1) (Real.log_pos (by norm_num))
  rw [scThroughput_apply, ofdmSymbolBits_def, karatsubaMultComplexity_apply] at hsc
  obtain ⟨hT_pos, hd_canc⟩ := karatsuba_step_bound hcK hk (by positivity) hd_pos hsc
  refine ⟨hT_pos, ?_⟩
  have hpos_all : 0 < (c_K * k) * d ^ (karatsubaExponent - 1) :=
    mul_pos (mul_pos hcK hk) (Real.rpow_pos_of_pos hd_pos _)
  rw [one_div_mul_eq_div, div_div, le_div_iff₀ hpos_all]
  calc T_DFT N * (c_K * k * d ^ (karatsubaExponent - 1))
      = k * (c_K * d ^ (karatsubaExponent - 1) * T_DFT N) := by ring
    _ ≤ (N : ℝ) := hd_canc

/-- Unbounded-SNR asymptotic upper bound: if constellation size grows at least linearly with $N$
($M(N) \ge \alpha N$ eventually for $\alpha > 0$) and Karatsuba multiplication is used, any
non-nullifying DFT algorithm must run in $O(N / (\log_2 N)^{\log_2 3 - 1})$ time. -/
theorem isBigO_karatsuba_dft_bound {T_DFT : ℕ → ℝ} {M : ℕ → ℝ} {c_K α k : ℝ}
    (hcK : 0 < c_K) (hα : 0 < α) (hk : 0 < k)
    (hM : ∀ᶠ N : ℕ in Filter.atTop, α * (N : ℝ) ≤ M N)
    (hsc : ∀ᶠ N : ℕ in Filter.atTop,
      k ≤ scThroughput T_DFT (karatsubaMultComplexity c_K) (M N) N) :
    T_DFT =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) / (Real.log N / Real.log 2) ^ (karatsubaExponent - 1) := by
  have hexp_pos : 0 < karatsubaExponent - 1 := by
    linarith [karatsubaExponent_sub_one_bounds.1]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (α * α))
  set C : ℝ := (2 : ℝ) ^ (karatsubaExponent - 1) / (c_K * k)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hM, hsc, Filter.eventually_ge_atTop (max 2 N₀)] with N hMN hscN hNmax
  have hN2 : 2 ≤ N := le_trans (le_max_left 2 N₀) hNmax
  have hNN₀ : N₀ ≤ N := le_trans (le_max_right 2 N₀) hNmax
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα2N : 1 < (N : ℝ) * (α * α) :=
    (div_lt_iff₀ (mul_pos hα hα)).mp (lt_of_lt_of_le hN₀ (by exact_mod_cast hNN₀))
  have hsq : (N : ℝ) < (α * (N : ℝ)) * (α * (N : ℝ)) := by
    calc (N : ℝ) = 1 * (N : ℝ) := (one_mul _).symm
      _ < ((N : ℝ) * (α * α)) * (N : ℝ) := mul_lt_mul_of_pos_right hα2N hN_pos
      _ = (α * (N : ℝ)) * (α * (N : ℝ)) := by ring
  have hM_sq : (N : ℝ) ≤ M N * M N :=
    hsq.le.trans (mul_self_le_mul_self (by positivity) hMN)
  have hM_pos : 0 < M N := lt_of_lt_of_le (mul_pos hα hN_pos) hMN
  set dM : ℝ := Real.log (M N) / Real.log 2
  set dN : ℝ := Real.log N / Real.log 2
  have hdN_pos : 0 < dN := div_pos (Real.log_pos hN_gt1) hlog2_pos
  have hdM_ge_half : dN / 2 ≤ dM := by
    have hlog_le : Real.log N ≤ Real.log (M N * M N) := Real.log_le_log hN_pos hM_sq
    rw [Real.log_mul hM_pos.ne' hM_pos.ne'] at hlog_le
    calc dN / 2 = (Real.log N / 2) / Real.log 2 := by dsimp [dN]; ring
      _ ≤ Real.log (M N) / Real.log 2 :=
          div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
  have hdM_pos : 0 < dM := lt_of_lt_of_le (half_pos hdN_pos) hdM_ge_half
  rw [scThroughput_apply, ofdmSymbolBits_def, karatsubaMultComplexity_apply] at hscN
  obtain ⟨hT_pos, hd_canc⟩ := karatsuba_step_bound hcK hk hN_pos hdM_pos hscN
  have hrpow_mono : dN ^ (karatsubaExponent - 1) / (2 : ℝ) ^ (karatsubaExponent - 1) ≤
      dM ^ (karatsubaExponent - 1) := by
    rw [← Real.div_rpow hdN_pos.le zero_le_two]
    exact Real.rpow_le_rpow (half_pos hdN_pos).le hdM_ge_half hexp_pos.le
  have hpos_dN : 0 < dN ^ (karatsubaExponent - 1) := Real.rpow_pos_of_pos hdN_pos _
  have hpos_2 : 0 < (2 : ℝ) ^ (karatsubaExponent - 1) := Real.rpow_pos_of_pos zero_lt_two _
  rw [Real.norm_of_nonneg hT_pos.le, Real.norm_of_nonneg (div_pos hN_pos hpos_dN).le]
  dsimp [C]
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos (mul_pos hcK hk) hpos_dN)]
  calc T_DFT N * (c_K * k * dN ^ (karatsubaExponent - 1))
      = ((c_K * k) * (dN ^ (karatsubaExponent - 1) / (2 : ℝ) ^ (karatsubaExponent - 1)) *
          T_DFT N) * (2 : ℝ) ^ (karatsubaExponent - 1) := by field_simp [hpos_2.ne']
    _ ≤ (k * (c_K * dM ^ (karatsubaExponent - 1) * T_DFT N)) *
          (2 : ℝ) ^ (karatsubaExponent - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ hpos_2.le
        calc (c_K * k) * (dN ^ (karatsubaExponent - 1) / (2 : ℝ) ^ (karatsubaExponent - 1)) *
              T_DFT N
            ≤ (c_K * k) * dM ^ (karatsubaExponent - 1) * T_DFT N :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrpow_mono (mul_pos hcK hk).le) hT_pos.le
          _ = k * (c_K * dM ^ (karatsubaExponent - 1) * T_DFT N) := by ring
    _ ≤ (N : ℝ) * (2 : ℝ) ^ (karatsubaExponent - 1) :=
        mul_le_mul_of_nonneg_right hd_canc hpos_2.le
    _ = (2 : ℝ) ^ (karatsubaExponent - 1) * (N : ℝ) := mul_comm _ _

end CapacityComplexityLimits

end Papers.arxiv_2012_07497
