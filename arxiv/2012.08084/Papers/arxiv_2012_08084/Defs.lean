module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Liu, Shuangyang Li, Yixuan Xie,
   Jinhong Yuan, "A Novel Sum-Product Detection Algorithm for Faster-than-Nyquist Signaling: A
   Deep Learning Approach", arXiv:2012.08084 (v1), https://arxiv.org/abs/2012.08084. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.UniformOn

/-!
# Definitions for Faster-than-Nyquist Sum-Product Detection and Performance Analysis

This module defines the Faster-than-Nyquist (FTN) BPSK channel model, Ungerboeck detection
metrics, sum-product detection algorithm (SPDA) and deep-learning-assisted sum-product detection
algorithm (DL-SPDA) factor-graph message-passing operators, and Euclidean/operative distance
metrics together with residual intersymbol-interference (ISI) variance functionals under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2012_08084.bpskSymbol`, `Papers.arxiv_2012_08084.IsBPSKSeq`,
  `Papers.arxiv_2012_08084.IsBPSKErrorSeq`, `Papers.arxiv_2012_08084.IsCompatibleBPSKTx`:
  BPSK constellation `{-1, +1}`, error alphabet `{-2, 0, +2}`, and compatible transmitted words.
* `Papers.arxiv_2012_08084.ftnToeplitzMatrix`, `Papers.arxiv_2012_08084.ftnTruncMatrix`:
  FTN Toeplitz channel matrix `G` (`Matrix.toeplitz`) and finite-tap truncation `F` of width `L_E`.
* `Papers.arxiv_2012_08084.spdaNodeLikelihood`,
  `Papers.arxiv_2012_08084.spdaInterferenceFactor`, `Papers.arxiv_2012_08084.spdaQ`,
  `Papers.arxiv_2012_08084.spdaExtrinsic`, `Papers.arxiv_2012_08084.spdaVarToFactor`,
  `Papers.arxiv_2012_08084.spdaFactorToVar`: SPDA factor-graph potentials and updates.
* `Papers.arxiv_2012_08084.dlspdaWeightedFactorToVar`,
  `Papers.arxiv_2012_08084.dlspdaVarToNN`, `Papers.arxiv_2012_08084.dlspdaQ`,
  `Papers.arxiv_2012_08084.dlspdaIterStep`: DL-SPDA modified factor-graph updates.
* `Papers.arxiv_2012_08084.normEuclidDistSq`, `Papers.arxiv_2012_08084.operativeEuclidDistSq`,
  `Papers.arxiv_2012_08084.hammingErrorWeight`, `Papers.arxiv_2012_08084.errorSupport`:
  normalized and operative Euclidean distances and Hamming error weight.
* `Papers.arxiv_2012_08084.ungerboeckMetric`, `Papers.arxiv_2012_08084.mlPairwiseErrorProb`,
  `Papers.arxiv_2012_08084.residualISIVar`, `Papers.arxiv_2012_08084.residualISIVarLowerBound`:
  Ungerboeck ML metric, pairwise error probability on `multivariateGaussian`, conditional residual
  ISI variance over `uniformOn`, and its support-determined lower bound.

## Source correspondence

* `arXiv:2012.08084v1`, Section II-A (`DLSPA_SingleColumn.tex:259-286`): BPSK modulation and
  Toeplitz ISI channel `y = G x + η` (Eq. 1).
* `arXiv:2012.08084v1`, Section II-B (`DLSPA_SingleColumn.tex:287-348`): SPDA factor nodes
  `O_i`, `T_i`, `I_{i,j}` and updates.
* `arXiv:2012.08084v1`, Section III-A (`DLSPA_SingleColumn.tex:399-502`): DL-SPDA updates and
  Steps 1–6.
* `arXiv:2012.08084v1`, Section IV (`DLSPA_SingleColumn.tex:738-764, 1121-1175`): Definitions 1–3,
  pairwise ML error event, and residual ISI variance quantities `σ²_{R,e}` and `σ²_{R_L,e}`.

## Formalization Notes

See `README.md#formalization-notes` for sign-convention notes on `e = x - x'` vs `x' = x + e`,
the `N = 1` equality boundary in Eq. 13, and Definition 2's banded vs circular-shift phrasing.
-/

public section

namespace Papers.arxiv_2012_08084

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### BPSK Modulation, Error Sequences, and Compatible Transmitted Words -/

/-- BPSK symbol map `c ↦ (-1)^c` sending `0 ↦ 1` and `1 ↦ -1` (`x_i = (-1)^{c_i}`). -/
def bpskSymbol (b : Fin 2) : ℝ :=
  if b = 0 then 1 else -1

theorem bpskSymbol_def (b : Fin 2) : bpskSymbol b = if b = 0 then 1 else -1 := by
  rfl

@[simp]
theorem bpskSymbol_zero : bpskSymbol 0 = 1 := by
  rfl

@[simp]
theorem bpskSymbol_one : bpskSymbol 1 = -1 := by
  rfl

/-- BPSK sequence map sending a binary codeword `c : Fin N → Fin 2` to `Fin N → ℝ`. -/
def bpskModulate {N : ℕ} (c : Fin N → Fin 2) : Fin N → ℝ :=
  fun i ↦ bpskSymbol (c i)

theorem bpskModulate_def {N : ℕ} (c : Fin N → Fin 2) :
    bpskModulate c = fun i ↦ bpskSymbol (c i) := by
  rfl

@[simp]
theorem bpskModulate_apply {N : ℕ} (c : Fin N → Fin 2) (i : Fin N) :
    bpskModulate c i = bpskSymbol (c i) := by
  rfl

/-- Predicate that `x : Fin N → ℝ` is a BPSK symbol vector with entries in `{1, -1}`. -/
def IsBPSKSeq {N : ℕ} (x : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, x i = 1 ∨ x i = -1

theorem isBPSKSeq_def {N : ℕ} (x : Fin N → ℝ) :
    IsBPSKSeq x = ∀ i : Fin N, x i = 1 ∨ x i = -1 := by
  rfl

@[simp]
theorem isBPSKSeq_iff {N : ℕ} {x : Fin N → ℝ} :
    IsBPSKSeq x ↔ ∀ i : Fin N, x i = 1 ∨ x i = -1 := by
  rfl

theorem isBPSKSeq_bpskModulate {N : ℕ} (c : Fin N → Fin 2) :
    IsBPSKSeq (bpskModulate c) := by
  intro i
  by_cases h : c i = 0
  · left
    simp [bpskModulate_apply, bpskSymbol_def, h]
  · right
    simp [bpskModulate_apply, bpskSymbol_def, h]

theorem sq_eq_one_of_isBPSKSeq {N : ℕ} {x : Fin N → ℝ} (hx : IsBPSKSeq x) (i : Fin N) :
    x i ^ 2 = 1 := by
  rcases hx i with h | h <;> simp [h]

/-- Predicate that `e : Fin N → ℝ` lies in the BPSK error alphabet `S^N = {0, 2, -2}^N`. -/
def IsBPSKErrorSeq {N : ℕ} (e : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, e i = 0 ∨ e i = 2 ∨ e i = -2

theorem isBPSKErrorSeq_def {N : ℕ} (e : Fin N → ℝ) :
    IsBPSKErrorSeq e = ∀ i : Fin N, e i = 0 ∨ e i = 2 ∨ e i = -2 := by
  rfl

@[simp]
theorem isBPSKErrorSeq_iff {N : ℕ} {e : Fin N → ℝ} :
    IsBPSKErrorSeq e ↔ ∀ i : Fin N, e i = 0 ∨ e i = 2 ∨ e i = -2 := by
  rfl

/-- Compatibility of a BPSK transmitted sequence `x` with an error sequence `e = x - x'`, meaning
both `x` and `x' = x - e` are valid BPSK sequences in `{1, -1}^N`. -/
def IsCompatibleBPSKTx {N : ℕ} (e x : Fin N → ℝ) : Prop :=
  IsBPSKSeq x ∧ IsBPSKSeq (x - e)

theorem isCompatibleBPSKTx_def {N : ℕ} (e x : Fin N → ℝ) :
    IsCompatibleBPSKTx e x = (IsBPSKSeq x ∧ IsBPSKSeq (x - e)) := by
  rfl

@[simp]
theorem isCompatibleBPSKTx_iff {N : ℕ} {e x : Fin N → ℝ} :
    IsCompatibleBPSKTx e x ↔ IsBPSKSeq x ∧ IsBPSKSeq (x - e) := by
  rfl

theorem isBPSKErrorSeq_sub {N : ℕ} {x x' : Fin N → ℝ}
    (hx : IsBPSKSeq x) (hx' : IsBPSKSeq x') :
    IsBPSKErrorSeq (x - x') := by
  intro i
  rcases hx i with h1 | h1 <;> rcases hx' i with h2 | h2 <;>
    simp [Pi.sub_apply, h1, h2] <;> norm_num

theorem compatibleBPSKTx_coord_eq_half {N : ℕ} {e x : Fin N → ℝ}
    (hx : IsCompatibleBPSKTx e x) {i : Fin N} (hei : e i ≠ 0) :
    x i = e i / 2 := by
  rcases hx with ⟨hx1, hx2⟩
  have hsub := hx2 i
  simp only [Pi.sub_apply] at hsub
  rcases hx1 i with h1 | h1 <;> rcases hsub with h2 | h2
  · exfalso; apply hei; linarith
  · linarith
  · linarith
  · exfalso; apply hei; linarith

theorem bpskModulate_injective {N : ℕ} : Function.Injective (bpskModulate (N := N)) := by
  intro c₁ c₂ h
  funext i
  have hi := congr_fun h i
  simp only [bpskModulate_apply, bpskSymbol_def] at hi
  by_cases h1 : c₁ i = 0 <;> by_cases h2 : c₂ i = 0
  · rw [h1, h2]
  · simp [h1, h2] at hi; norm_num at hi
  · simp [h1, h2] at hi; norm_num at hi
  · apply Fin.ext
    have h1' : (c₁ i).val ≠ 0 := fun hv ↦ h1 (Fin.ext hv)
    have h2' : (c₂ i).val ≠ 0 := fun hv ↦ h2 (Fin.ext hv)
    omega

/-- Finite set of all BPSK sequences `{1, -1}^N` as the injective map of `bpskModulate`. -/
def bpskSeqFinset (N : ℕ) : Finset (Fin N → ℝ) :=
  Finset.univ.map ⟨bpskModulate, bpskModulate_injective⟩

theorem bpskSeqFinset_def (N : ℕ) :
    bpskSeqFinset N = Finset.univ.map ⟨bpskModulate, bpskModulate_injective⟩ := by
  rfl

@[simp]
theorem card_bpskSeqFinset (N : ℕ) : (bpskSeqFinset N).card = 2 ^ N := by
  simp [bpskSeqFinset]

@[simp]
theorem mem_bpskSeqFinset_iff {N : ℕ} {x : Fin N → ℝ} :
    x ∈ bpskSeqFinset N ↔ IsBPSKSeq x := by
  simp only [bpskSeqFinset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and]
  constructor
  · rintro ⟨c, rfl⟩
    exact isBPSKSeq_bpskModulate c
  · intro hx
    refine ⟨fun i ↦ if x i = 1 then 0 else 1, ?_⟩
    funext i
    rcases hx i with h | h
    · simp [bpskModulate_apply, h]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [bpskModulate_apply, h, hne]

/-- Finite set of BPSK transmitted sequences `x` compatible with error sequence `e = x - x'`. -/
noncomputable def compatibleBPSKTxFinset {N : ℕ} (e : Fin N → ℝ) : Finset (Fin N → ℝ) :=
  @Finset.filter _ (IsCompatibleBPSKTx e) (Classical.decPred _) (bpskSeqFinset N)

theorem compatibleBPSKTxFinset_def {N : ℕ} (e : Fin N → ℝ) :
    compatibleBPSKTxFinset e =
      @Finset.filter _ (IsCompatibleBPSKTx e) (Classical.decPred _) (bpskSeqFinset N) := by
  rfl

@[simp]
theorem mem_compatibleBPSKTxFinset_iff {N : ℕ} {e x : Fin N → ℝ} :
    x ∈ compatibleBPSKTxFinset e ↔ IsCompatibleBPSKTx e x := by
  rw [compatibleBPSKTxFinset_def, @Finset.mem_filter _ _ (Classical.decPred _),
    mem_bpskSeqFinset_iff, isCompatibleBPSKTx_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

theorem compatibleBPSKTxFinset_nonempty {N : ℕ} {e : Fin N → ℝ} (he : IsBPSKErrorSeq e) :
    (compatibleBPSKTxFinset e).Nonempty := by
  refine ⟨fun i ↦ if e i = -2 then -1 else 1, ?_⟩
  rw [mem_compatibleBPSKTxFinset_iff, isCompatibleBPSKTx_iff]
  constructor
  · intro i
    by_cases h : e i = -2 <;> simp [h]
  · intro i
    simp only [Pi.sub_apply]
    rcases he i with h | h | h <;> simp [h] <;> norm_num

/-! ### FTN Toeplitz Channel Matrix and Finite-Tap Truncation -/

/-- FTN Toeplitz generator matrix `G_{i,j} = g(i - j)` of block length `N` built on the canonical
`Matrix.toeplitz` carrier (`arXiv:2012.08084v1`, Eq. 1). -/
def ftnToeplitzMatrix (N : ℕ) (g : ℤ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.toeplitz N g

theorem ftnToeplitzMatrix_def (N : ℕ) (g : ℤ → ℝ) :
    ftnToeplitzMatrix N g = Matrix.toeplitz N g := by
  rfl

@[simp]
theorem ftnToeplitzMatrix_apply (N : ℕ) (g : ℤ → ℝ) (i j : Fin N) :
    ftnToeplitzMatrix N g i j = g ((i : ℤ) - j) := by
  exact Matrix.toeplitz_apply N g i j

theorem isToeplitz_ftnToeplitzMatrix (N : ℕ) (g : ℤ → ℝ) :
    (ftnToeplitzMatrix N g).IsToeplitz :=
  Matrix.isToeplitz_toeplitz N g

theorem isSymm_ftnToeplitzMatrix {N : ℕ} {g : ℤ → ℝ} (hg : ∀ k : ℤ, g (-k) = g k) :
    (ftnToeplitzMatrix N g).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ftnToeplitzMatrix_apply]
  have hneg : ((j : ℤ) - i) = -((i : ℤ) - j) := by ring
  rw [hneg, hg]

/-- Truncated tap profile retaining only ISI lags `|k| ≤ L_E` and setting residual taps to `0`. -/
def truncTapProfile (L_E : ℕ) (g : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k.natAbs ≤ L_E then g k else 0

theorem truncTapProfile_def (L_E : ℕ) (g : ℤ → ℝ) (k : ℤ) :
    truncTapProfile L_E g k = if k.natAbs ≤ L_E then g k else 0 := by
  rfl

@[simp]
theorem truncTapProfile_apply (L_E : ℕ) (g : ℤ → ℝ) (k : ℤ) :
    truncTapProfile L_E g k = if k.natAbs ≤ L_E then g k else 0 := by
  rfl

/-- Finite-tap truncated Toeplitz matrix `F` retaining `|i - j| ≤ L_E` (`arXiv:2012.08084v1`,
Definition 2 and Appendix B). -/
def ftnTruncMatrix (N L_E : ℕ) (g : ℤ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.toeplitz N (truncTapProfile L_E g)

theorem ftnTruncMatrix_def (N L_E : ℕ) (g : ℤ → ℝ) :
    ftnTruncMatrix N L_E g = Matrix.toeplitz N (truncTapProfile L_E g) := by
  rfl

@[simp]
theorem ftnTruncMatrix_apply (N L_E : ℕ) (g : ℤ → ℝ) (i j : Fin N) :
    ftnTruncMatrix N L_E g i j = if ((i : ℤ) - j).natAbs ≤ L_E then g ((i : ℤ) - j) else 0 := by
  simp [ftnTruncMatrix, Matrix.toeplitz_apply]

theorem isToeplitz_ftnTruncMatrix (N L_E : ℕ) (g : ℤ → ℝ) :
    (ftnTruncMatrix N L_E g).IsToeplitz :=
  Matrix.isToeplitz_toeplitz N (truncTapProfile L_E g)

theorem isSymm_ftnTruncMatrix {N L_E : ℕ} {g : ℤ → ℝ} (hg : ∀ k : ℤ, g (-k) = g k) :
    (ftnTruncMatrix N L_E g).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ftnTruncMatrix_apply]
  have hneg : ((j : ℤ) - i) = -((i : ℤ) - j) := by ring
  rw [hneg, Int.natAbs_neg, hg]

theorem isBanded_ftnTruncMatrix (N L_E : ℕ) (g : ℤ → ℝ) :
    (ftnTruncMatrix N L_E g).IsBanded L_E := by
  rw [Matrix.isBanded_iff]
  intro i j hij
  rw [ftnTruncMatrix_apply, ite_eq_right_iff]
  intro hle
  omega

theorem ftnTruncMatrix_eq_ftnToeplitzMatrix_of_ge {N L L_E : ℕ} {g : ℤ → ℝ}
    (hsupp : ∀ k : ℤ, L < k.natAbs → g k = 0) (hL : L ≤ L_E) :
    ftnTruncMatrix N L_E g = ftnToeplitzMatrix N g := by
  ext i j
  simp only [ftnTruncMatrix_apply, ftnToeplitzMatrix_apply]
  split_ifs with h
  · rfl
  · symm
    apply hsupp
    omega

/-! ### SPDA and DL-SPDA Factor-Graph Potentials and Message-Passing Rules -/

/-- SPDA symbol likelihood function node `T_i(x_i) = exp((1 / σ²)(y_i x_i - (G_{i,i} / 2) x_i²))`
for real BPSK symbols (`arXiv:2012.08084v1`, Eq. 2). -/
noncomputable def spdaNodeLikelihood {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (y : Fin N → ℝ) (i : Fin N) (xi : ℝ) : ℝ :=
  Real.exp ((y i * xi - G i i / 2 * xi ^ 2) / σSq)

theorem spdaNodeLikelihood_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (y : Fin N → ℝ) (i : Fin N) (xi : ℝ) :
    spdaNodeLikelihood G σSq y i xi = Real.exp ((y i * xi - G i i / 2 * xi ^ 2) / σSq) := by
  rfl

@[simp]
theorem spdaNodeLikelihood_apply {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (y : Fin N → ℝ) (i : Fin N) (xi : ℝ) :
    spdaNodeLikelihood G σSq y i xi = Real.exp ((y i * xi - G i i / 2 * xi ^ 2) / σSq) := by
  rfl

/-- SPDA interference function node `I_{i,j}(x_i, x_j) = exp(-(1 / σ²) G_{i,j} x_i x_j)`
(`arXiv:2012.08084v1`, Eq. 3). -/
noncomputable def spdaInterferenceFactor {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (i j : Fin N) (xi xj : ℝ) : ℝ :=
  Real.exp (-(G i j * xi * xj) / σSq)

theorem spdaInterferenceFactor_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (i j : Fin N) (xi xj : ℝ) :
    spdaInterferenceFactor G σSq i j xi xj = Real.exp (-(G i j * xi * xj) / σSq) := by
  rfl

@[simp]
theorem spdaInterferenceFactor_apply {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (i j : Fin N) (xi xj : ℝ) :
    spdaInterferenceFactor G σSq i j xi xj = Real.exp (-(G i j * xi * xj) / σSq) := by
  rfl

/-- Truncated SPDA neighbor finset `{j ≠ i | |i - j| ≤ L_E}` of interferers considered by a
variable node of degree parameter `L_E` (`arXiv:2012.08084v1`, Section II-B). -/
def spdaNeighbors (N L_E : ℕ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ j ≠ i ∧ ((i : ℤ) - j).natAbs ≤ L_E

@[simp]
theorem mem_spdaNeighbors_iff {N L_E : ℕ} {i j : Fin N} :
    j ∈ spdaNeighbors N L_E i ↔ j ≠ i ∧ ((i : ℤ) - j).natAbs ≤ L_E := by
  simp [spdaNeighbors]

/-- SPDA accumulated APP message `Q_i(x_i) = O_i(x_i) T_i(x_i) ∏_{j ∈ N(i)} q_{i,j}(x_i)`
(`arXiv:2012.08084v1`, Eq. 4). -/
def spdaQ {N α : Type*} (nbrs : N → Finset N)
    (O T : N → α → ℝ) (q : N → N → α → ℝ) (i : N) (xi : α) : ℝ :=
  O i xi * T i xi * ∏ j ∈ nbrs i, q i j xi

theorem spdaQ_def {N α : Type*} (nbrs : N → Finset N)
    (O T : N → α → ℝ) (q : N → N → α → ℝ) :
    spdaQ nbrs O T q = fun i xi ↦ O i xi * T i xi * ∏ j ∈ nbrs i, q i j xi := by
  rfl

@[simp]
theorem spdaQ_apply {N α : Type*} (nbrs : N → Finset N)
    (O T : N → α → ℝ) (q : N → N → α → ℝ) (i : N) (xi : α) :
    spdaQ nbrs O T q i xi = O i xi * T i xi * ∏ j ∈ nbrs i, q i j xi := by
  rfl

/-- SPDA extrinsic output `o_i(x_i) = Q_i(x_i) / O_i(x_i)` (`arXiv:2012.08084v1`, Eq. 5). -/
noncomputable def spdaExtrinsic {N α : Type*} (Q O : N → α → ℝ) (i : N) (xi : α) : ℝ :=
  Q i xi / O i xi

theorem spdaExtrinsic_def {N α : Type*} (Q O : N → α → ℝ) :
    spdaExtrinsic Q O = fun i xi ↦ Q i xi / O i xi := by
  rfl

@[simp]
theorem spdaExtrinsic_apply {N α : Type*} (Q O : N → α → ℝ) (i : N) (xi : α) :
    spdaExtrinsic Q O i xi = Q i xi / O i xi := by
  rfl

/-- SPDA variable-to-factor message `p_{i,j}(x_i) = Q_i(x_i) / q_{i,j}(x_i)`
(`arXiv:2012.08084v1`, Eq. 6). -/
noncomputable def spdaVarToFactor {N α : Type*} (Q : N → α → ℝ) (q : N → N → α → ℝ)
    (i j : N) (xi : α) : ℝ :=
  Q i xi / q i j xi

theorem spdaVarToFactor_def {N α : Type*} (Q : N → α → ℝ) (q : N → N → α → ℝ) :
    spdaVarToFactor Q q = fun i j xi ↦ Q i xi / q i j xi := by
  rfl

@[simp]
theorem spdaVarToFactor_apply {N α : Type*} (Q : N → α → ℝ) (q : N → N → α → ℝ)
    (i j : N) (xi : α) :
    spdaVarToFactor Q q i j xi = Q i xi / q i j xi := by
  rfl

/-- SPDA factor-to-variable message `q_{i,j}(x_i) = ∑_{x_j} I_{i,j}(x_i, x_j) p_{j,i}(x_j)`
(`arXiv:2012.08084v1`, Eq. 7). -/
def spdaFactorToVar {N α : Type*} [Fintype α] (I : N → N → α → α → ℝ)
    (p : N → N → α → ℝ) (i j : N) (xi : α) : ℝ :=
  ∑ xj : α, I i j xi xj * p j i xj

theorem spdaFactorToVar_def {N α : Type*} [Fintype α] (I : N → N → α → α → ℝ)
    (p : N → N → α → ℝ) :
    spdaFactorToVar I p = fun i j xi ↦ ∑ xj : α, I i j xi xj * p j i xj := by
  rfl

@[simp]
theorem spdaFactorToVar_apply {N α : Type*} [Fintype α] (I : N → N → α → α → ℝ)
    (p : N → N → α → ℝ) (i j : N) (xi : α) :
    spdaFactorToVar I p i j xi = ∑ xj : α, I i j xi xj * p j i xj := by
  rfl

/-- Weighted factor-to-variable message
`q_{i,j}(x_i) = ∑_{x_j} I_{i,j}(x_i, x_j) ς_{j,i} p_{j,i}(x_j)` (`arXiv:2012.08084v1`, Eq. 8). -/
def dlspdaWeightedFactorToVar {N α : Type*} [Fintype α] (I : N → N → α → α → ℝ)
    (ς : N → N → ℝ) (p : N → N → α → ℝ) (i j : N) (xi : α) : ℝ :=
  ∑ xj : α, I i j xi xj * ς j i * p j i xj

theorem dlspdaWeightedFactorToVar_def {N α : Type*} [Fintype α] (I : N → N → α → α → ℝ)
    (ς : N → N → ℝ) (p : N → N → α → ℝ) :
    dlspdaWeightedFactorToVar I ς p =
      fun i j xi ↦ ∑ xj : α, I i j xi xj * ς j i * p j i xj := by
  rfl

@[simp]
theorem dlspdaWeightedFactorToVar_apply {N α : Type*} [Fintype α] (I : N → N → α → α → ℝ)
    (ς : N → N → ℝ) (p : N → N → α → ℝ) (i j : N) (xi : α) :
    dlspdaWeightedFactorToVar I ς p i j xi = ∑ xj : α, I i j xi xj * ς j i * p j i xj := by
  rfl

/-- DL-SPDA variable-to-NN message `u_i(x_i) = ∏_{j ∈ N(i)} q_{i,j}(x_i)` excluding both `O_i`
and `T_i` (`arXiv:2012.08084v1`, Eq. 9). -/
def dlspdaVarToNN {N α : Type*} (nbrs : N → Finset N)
    (q : N → N → α → ℝ) (i : N) (xi : α) : ℝ :=
  ∏ j ∈ nbrs i, q i j xi

theorem dlspdaVarToNN_def {N α : Type*} (nbrs : N → Finset N) (q : N → N → α → ℝ) :
    dlspdaVarToNN nbrs q = fun i xi ↦ ∏ j ∈ nbrs i, q i j xi := by
  rfl

@[simp]
theorem dlspdaVarToNN_apply {N α : Type*} (nbrs : N → Finset N)
    (q : N → N → α → ℝ) (i : N) (xi : α) :
    dlspdaVarToNN nbrs q i xi = ∏ j ∈ nbrs i, q i j xi := by
  rfl

/-- DL-SPDA accumulated APP `Q_i(x_i) = O_i(x_i) T_i(x_i) v_i(x_i) ∏_{j ∈ N(i)} q_{i,j}(x_i)`
(`arXiv:2012.08084v1`, Eq. 10). -/
def dlspdaQ {N α : Type*} (nbrs : N → Finset N)
    (O T v : N → α → ℝ) (q : N → N → α → ℝ) (i : N) (xi : α) : ℝ :=
  O i xi * T i xi * v i xi * ∏ j ∈ nbrs i, q i j xi

theorem dlspdaQ_def {N α : Type*} (nbrs : N → Finset N)
    (O T v : N → α → ℝ) (q : N → N → α → ℝ) :
    dlspdaQ nbrs O T v q = fun i xi ↦ O i xi * T i xi * v i xi * ∏ j ∈ nbrs i, q i j xi := by
  rfl

@[simp]
theorem dlspdaQ_apply {N α : Type*} (nbrs : N → Finset N)
    (O T v : N → α → ℝ) (q : N → N → α → ℝ) (i : N) (xi : α) :
    dlspdaQ nbrs O T v q i xi = O i xi * T i xi * v i xi * ∏ j ∈ nbrs i, q i j xi := by
  rfl

/-- State `(q, v)` of one DL-SPDA iteration carrying factor-to-variable messages `q_{i,j}` and
neural-network messages `v_i`. -/
@[ext]
structure DLSPDAState (N α : Type*) where
  /-- Factor-to-variable messages `q_{i,j}(x_i)`. -/
  q : N → N → α → ℝ
  /-- Neural function-node output messages `v_i(x_i)`. -/
  v : N → α → ℝ

/-- One complete 6-step DL-SPDA iteration (`arXiv:2012.08084v1`, Section III-A, Steps 1–6)
updating `Q` (Step 1), `p` (Step 2), weighted `q` (Step 3), `u` (Step 4), and `v = Φ(u)`. -/
noncomputable def dlspdaIterStep {N α : Type*} [Fintype α]
    (nbrs : N → Finset N) (O T : N → α → ℝ)
    (I : N → N → α → α → ℝ) (ς : N → N → ℝ)
    (Φ : (N → α → ℝ) → (N → α → ℝ)) (st : DLSPDAState N α) : DLSPDAState N α :=
  let Q := dlspdaQ nbrs O T st.v st.q
  let p := spdaVarToFactor Q st.q
  let q' := dlspdaWeightedFactorToVar I ς p
  let u' := dlspdaVarToNN nbrs q'
  ⟨q', Φ u'⟩

theorem dlspdaIterStep_def {N α : Type*} [Fintype α]
    (nbrs : N → Finset N) (O T : N → α → ℝ)
    (I : N → N → α → α → ℝ) (ς : N → N → ℝ)
    (Φ : (N → α → ℝ) → (N → α → ℝ)) (st : DLSPDAState N α) :
    dlspdaIterStep nbrs O T I ς Φ st =
      let Q := dlspdaQ nbrs O T st.v st.q
      let p := spdaVarToFactor Q st.q
      let q' := dlspdaWeightedFactorToVar I ς p
      let u' := dlspdaVarToNN nbrs q'
      ⟨q', Φ u'⟩ := by
  rfl

@[simp]
theorem dlspdaIterStep_q {N α : Type*} [Fintype α]
    (nbrs : N → Finset N) (O T : N → α → ℝ)
    (I : N → N → α → α → ℝ) (ς : N → N → ℝ)
    (Φ : (N → α → ℝ) → (N → α → ℝ)) (st : DLSPDAState N α) :
    (dlspdaIterStep nbrs O T I ς Φ st).q =
      dlspdaWeightedFactorToVar I ς (spdaVarToFactor (dlspdaQ nbrs O T st.v st.q) st.q) := by
  rfl

@[simp]
theorem dlspdaIterStep_v {N α : Type*} [Fintype α]
    (nbrs : N → Finset N) (O T : N → α → ℝ)
    (I : N → N → α → α → ℝ) (ς : N → N → ℝ)
    (Φ : (N → α → ℝ) → (N → α → ℝ)) (st : DLSPDAState N α) :
    (dlspdaIterStep nbrs O T I ς Φ st).v =
      Φ (dlspdaVarToNN nbrs
        (dlspdaWeightedFactorToVar I ς (spdaVarToFactor (dlspdaQ nbrs O T st.v st.q) st.q))) := by
  rfl

/-! ### Euclidean Distances, Hamming Error Weight, Ungerboeck ML Metric, and Residual ISI -/

/-- Normalized squared Euclidean distance `d²(e) = (1 / (2 E_b)) eᵀ G e` of an error sequence `e`
(`arXiv:2012.08084v1`, Definition 1). -/
noncomputable def normEuclidDistSq {N : ℕ} (Eb : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) : ℝ :=
  (e ⬝ᵥ G.mulVec e) / (2 * Eb)

theorem normEuclidDistSq_def {N : ℕ} (Eb : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    normEuclidDistSq Eb G e = (e ⬝ᵥ G.mulVec e) / (2 * Eb) := by
  rfl

@[simp]
theorem normEuclidDistSq_apply {N : ℕ} (Eb : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    normEuclidDistSq Eb G e = (e ⬝ᵥ G.mulVec e) / (2 * Eb) := by
  rfl

/-- Operative squared Euclidean distance `d²_{ope}(e) = (1 / (2 E_b)) eᵀ F e` with respect to a
truncated matrix `F` (`arXiv:2012.08084v1`, Definition 2). -/
noncomputable def operativeEuclidDistSq {N : ℕ} (Eb : ℝ) (F : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) : ℝ :=
  (e ⬝ᵥ F.mulVec e) / (2 * Eb)

theorem operativeEuclidDistSq_def {N : ℕ} (Eb : ℝ) (F : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    operativeEuclidDistSq Eb F e = (e ⬝ᵥ F.mulVec e) / (2 * Eb) := by
  rfl

@[simp]
theorem operativeEuclidDistSq_apply {N : ℕ} (Eb : ℝ) (F : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    operativeEuclidDistSq Eb F e = (e ⬝ᵥ F.mulVec e) / (2 * Eb) := by
  rfl

/-- Hamming error weight `w(e)` defined as the number of non-zero entries of `e` via Mathlib's
canonical `hammingNorm` (`arXiv:2012.08084v1`, Definition 3). -/
noncomputable def hammingErrorWeight {N : ℕ} (e : Fin N → ℝ) : ℕ :=
  @hammingNorm (Fin N) (fun _ ↦ ℝ) _ (fun _ ↦ Classical.decEq ℝ) _ e

theorem hammingErrorWeight_def {N : ℕ} (e : Fin N → ℝ) :
    hammingErrorWeight e =
      @hammingNorm (Fin N) (fun _ ↦ ℝ) _ (fun _ ↦ Classical.decEq ℝ) _ e := by
  rfl

/-- Support `P(e) = {j | e_j ≠ 0}` of non-zero positions of an error sequence `e`
(`arXiv:2012.08084v1`, Theorem 1 and Corollary 1). -/
noncomputable def errorSupport {N : ℕ} (e : Fin N → ℝ) : Finset (Fin N) :=
  @Finset.filter _ (fun j : Fin N ↦ e j ≠ 0) (Classical.decPred _) Finset.univ

theorem errorSupport_def {N : ℕ} (e : Fin N → ℝ) :
    errorSupport e =
      @Finset.filter _ (fun j : Fin N ↦ e j ≠ 0) (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_errorSupport_iff {N : ℕ} {e : Fin N → ℝ} {j : Fin N} :
    j ∈ errorSupport e ↔ e j ≠ 0 := by
  rw [errorSupport_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

theorem card_errorSupport_eq_hammingErrorWeight {N : ℕ} (e : Fin N → ℝ) :
    (errorSupport e).card = hammingErrorWeight e := by
  rw [hammingErrorWeight_def]
  unfold hammingNorm
  apply congrArg Finset.card
  ext j
  rw [mem_errorSupport_iff, @Finset.mem_filter _ _ _]
  simp

/-- Ungerboeck ML sequence detection metric `B_M(x) = xᵀ y - (1/2) xᵀ M x` associated with channel
or truncated detector matrix `M` (`G` for full-tap ML, `F` for finite-tap ML). -/
noncomputable def ungerboeckMetric {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (y x : Fin N → ℝ) : ℝ :=
  x ⬝ᵥ y - (x ⬝ᵥ M.mulVec x) / 2

theorem ungerboeckMetric_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (y x : Fin N → ℝ) :
    ungerboeckMetric M y x = x ⬝ᵥ y - (x ⬝ᵥ M.mulVec x) / 2 := by
  rfl

@[simp]
theorem ungerboeckMetric_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (y x : Fin N → ℝ) :
    ungerboeckMetric M y x = x ⬝ᵥ y - (x ⬝ᵥ M.mulVec x) / 2 := by
  rfl

/-- Pairwise ML error probability `P_e` under colored AWGN `η ~ N(0, σ² G)` (`N_0 = 2 σ²`) that
given transmitted sequence `x`, the received vector `y = G x + η` causes the Ungerboeck ML metric
at `x + e` to exceed the metric at `x` (`arXiv:2012.08084v1`, Lemma 1). -/
noncomputable def mlPairwiseErrorProb {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (x e : Fin N → ℝ) : ℝ :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (σSq • G)).real
    {η : EuclideanSpace ℝ (Fin N) |
      ungerboeckMetric G (G.mulVec x + η.ofLp) (x + e) >
        ungerboeckMetric G (G.mulVec x + η.ofLp) x}

theorem mlPairwiseErrorProb_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (x e : Fin N → ℝ) :
    mlPairwiseErrorProb G σSq x e =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (σSq • G)).real
        {η : EuclideanSpace ℝ (Fin N) |
          ungerboeckMetric G (G.mulVec x + η.ofLp) (x + e) >
            ungerboeckMetric G (G.mulVec x + η.ofLp) x} := by
  rfl

/-- Residual ISI quadratic term `(xᵀ (G - F) e)²` for transmitted sequence `x` and error sequence
`e` (`arXiv:2012.08084v1`, Section IV-B and Eq. 17). -/
def residualISITermSq {N : ℕ} (G F : Matrix (Fin N) (Fin N) ℝ) (e x : Fin N → ℝ) : ℝ :=
  (x ⬝ᵥ (G - F).mulVec e) ^ 2

theorem residualISITermSq_def {N : ℕ} (G F : Matrix (Fin N) (Fin N) ℝ) (e x : Fin N → ℝ) :
    residualISITermSq G F e x = (x ⬝ᵥ (G - F).mulVec e) ^ 2 := by
  rfl

@[simp]
theorem residualISITermSq_apply {N : ℕ} (G F : Matrix (Fin N) (Fin N) ℝ) (e x : Fin N → ℝ) :
    residualISITermSq G F e x = (x ⬝ᵥ (G - F).mulVec e) ^ 2 := by
  rfl

/-- Conditional uniform probability measure `P_{x | e}` on `Fin N → ℝ` supported on the finite set
of BPSK sequences `x ∈ {1, -1}^N` compatible with error sequence `e = x - x'`
(`arXiv:2012.08084v1`, Appendix A, `E_{x | e}`). -/
noncomputable def condBPSKMeasure {N : ℕ} (e : Fin N → ℝ) : Measure (Fin N → ℝ) :=
  ProbabilityTheory.uniformOn (compatibleBPSKTxFinset e : Set (Fin N → ℝ))

theorem condBPSKMeasure_def {N : ℕ} (e : Fin N → ℝ) :
    condBPSKMeasure e =
      ProbabilityTheory.uniformOn (compatibleBPSKTxFinset e : Set (Fin N → ℝ)) := by
  rfl

/-- Normalized second moment `σ²_{R,e} = (1 / (2 E_b)) E_{x | e}[(xᵀ (G - F) e)²]` of the residual
ISI term over the conditional uniform BPSK distribution given `e` (`arXiv:2012.08084v1`,
Section IV-B and Appendix A). -/
noncomputable def residualISIVar {N : ℕ} (Eb : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) : ℝ :=
  (∫ x, residualISITermSq G F e x ∂condBPSKMeasure e) / (2 * Eb)

theorem residualISIVar_def {N : ℕ} (Eb : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e : Fin N → ℝ) :
    residualISIVar Eb G F e =
      (∫ x, residualISITermSq G F e x ∂condBPSKMeasure e) / (2 * Eb) := by
  rfl

/-- Support-determined lower bound `σ²_{R_L,e}(x) = (1 / (2 E_b)) (∑_{j ∈ P(e)} x_j ((G - F) e)_j)²`
from Theorem 1 and Corollary 1 (`arXiv:2012.08084v1`, Section IV-B and Appendices A–B). -/
noncomputable def residualISIVarLowerBound {N : ℕ} (Eb : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e x : Fin N → ℝ) : ℝ :=
  (∑ j ∈ errorSupport e, x j * (G - F).mulVec e j) ^ 2 / (2 * Eb)

theorem residualISIVarLowerBound_def {N : ℕ} (Eb : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e x : Fin N → ℝ) :
    residualISIVarLowerBound Eb G F e x =
      (∑ j ∈ errorSupport e, x j * (G - F).mulVec e j) ^ 2 / (2 * Eb) := by
  rfl

@[simp]
theorem residualISIVarLowerBound_apply {N : ℕ} (Eb : ℝ) (G F : Matrix (Fin N) (Fin N) ℝ)
    (e x : Fin N → ℝ) :
    residualISIVarLowerBound Eb G F e x =
      (∑ j ∈ errorSupport e, x j * (G - F).mulVec e j) ^ 2 / (2 * Eb) := by
  rfl

end Papers.arxiv_2012_08084
