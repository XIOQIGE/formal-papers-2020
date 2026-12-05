module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Mei, Zhen Gao, Yongpeng Wu, Wei Chen,
   Jun Zhang, Derrick Wing Kwan Ng, Marco Di Renzo, "Compressive Sensing Based Joint Activity
   and Data Detection for Grant-Free Massive IoT Access", arXiv:2011.07928 (v1),
   https://arxiv.org/abs/2011.07928v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.FinCases

/-!
# System Model, Pre-Equalized MMV Formulation, and Partial DFT Spreading

Formalization under standard Lean axioms of the uplink grant-free massive machine-type
communications (mMTC) system model, channel pre-equalization, slotted multiple measurement vector
(MMV) block-sparsity structure, and partial discrete Fourier transform (DFT) spreading matrices
from Mei, Gao, Wu, Chen, Zhang, Ng, and Di Renzo (`arXiv:2011.07928v1`).

## Main declarations

- **Modulation constellations & SMV uplink model**:
  `Constellation`, `Constellation.HasUnitAvgPower`, `qpskConstellation`,
  `hasUnitAvgPower_qpskConstellation`, `IsConstellationOrZero`, `receivedSymbolVec`,
  `effectiveSensingMatrix`, `sparseSymbolVec`, `receivedSymbolVec_eq_mulVec`,
  `sparseSymbolVec_isConstellationOrZero`, `l0Norm`, `IsJaddFeasible`, `IsJaddOptimal`, and
  `exists_isJaddOptimal_of_nonempty`.
- **Pre-equalization & slotted MMV common support**:
  `preEqualizedSensingMatrix`, `preEqualizedSensingMatrix_eq_of_accurateCSI`, `mmvReceivedMatrix`,
  `mmvReceivedMatrix_col`, `symbolSupport`, `HasCommonSupport`, and
  `hasCommonSupport_iff_exists_rowActivity`.
- **Partial DFT spreading & matrix-inversion avoidance**:
  `IsPartialUnitary`, `rowSelectionMatrix`, `rowSelectionMatrix_mul_conjTranspose_self`,
  `partialDftMatrix`, `isPartialUnitary_partialDftMatrix`, `normSq_partialDftMatrix_apply`,
  `partialUnitary_mul_conjTranspose_add_smul_one_inv`, `lmmseMatrix_eq_of_isPartialUnitary`, and
  `traceNormalizedLmmse_eq_of_isPartialUnitary`.

## Source correspondence

- `massive_access_v4.tex` (`arXiv:2011.07928v1`):
  - Section II: discrete constellation, single-measurement-vector (SMV) signal
    model, and constrained $\ell_0$-minimization.
  - Section III-A (, Fig. 1): channel pre-equalization, MMV
    matrix model, and common slot support.
  - Section III-B: partial unitary and partial DFT spreading matrices.

## Formalization Notes

None in the sections formalized in this module.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2011_07928

/-! ### Private Algebraic Helpers -/

section PrivateHelpers

private lemma diagonal_inv_of_ne_zero {M : ℕ} (d : Fin M → ℂ) (hd : ∀ m, d m ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun m ↦ (d m)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

end PrivateHelpers

/-! ### Discrete Constellation and SMV Signal Model -/

section SignalModel

/-- A discrete complex modulation constellation of cardinality `L` excluding zero. -/
@[ext]
structure Constellation (L : ℕ) where
  /-- The `L` active complex constellation symbols. -/
  symbols : Fin L → ℂ
  /-- Zero does not belong to the active constellation set. -/
  zero_not_mem : ∀ l, symbols l ≠ 0

/-- A constellation has unit average symbol power if the mean of `‖a_l‖ ^ 2` over its `L`
symbols equals `1`. -/
def Constellation.HasUnitAvgPower {L : ℕ} (c : Constellation L) : Prop :=
  (1 / (L : ℝ)) * ∑ l, ‖c.symbols l‖ ^ 2 = 1

/-- Definitional equality for `Constellation.HasUnitAvgPower`. -/
theorem Constellation.hasUnitAvgPower_def {L : ℕ} (c : Constellation L) :
    c.HasUnitAvgPower = ((1 / (L : ℝ)) * ∑ l, ‖c.symbols l‖ ^ 2 = 1) := rfl

/-- Characterization of `Constellation.HasUnitAvgPower`. -/
@[simp, grind =] theorem Constellation.hasUnitAvgPower_iff {L : ℕ} (c : Constellation L) :
    c.HasUnitAvgPower ↔ (1 / (L : ℝ)) * ∑ l, ‖c.symbols l‖ ^ 2 = 1 := Iff.rfl

/-- Any constellation with unit average power has positive cardinality `0 < L`. -/
theorem Constellation.HasUnitAvgPower.pos {L : ℕ} {c : Constellation L}
    (hc : c.HasUnitAvgPower) : 0 < L := by
  by_contra hle
  have hL : L = 0 := Nat.eq_zero_of_not_pos hle
  subst hL
  simp [Constellation.hasUnitAvgPower_iff] at hc

/-- Quadrature phase-shift keying (QPSK) constellation `{1, i, -1, -i}` of size `4`. -/
def qpskConstellation : Constellation 4 where
  symbols := ![1, Complex.I, -1, -Complex.I]
  zero_not_mem l := by fin_cases l <;> simp

/-- The QPSK constellation satisfies the unit average power condition. -/
theorem hasUnitAvgPower_qpskConstellation : qpskConstellation.HasUnitAvgPower := by
  rw [Constellation.hasUnitAvgPower_iff, Fin.sum_univ_four]
  simp [qpskConstellation]
  norm_num

/-- Membership of `x` in the augmented constellation `Ω ∪ {0}` of `c : Constellation L`. -/
def IsConstellationOrZero {L : ℕ} (c : Constellation L) (x : ℂ) : Prop :=
  x = 0 ∨ x ∈ Set.range c.symbols

/-- Definitional equality for `IsConstellationOrZero`. -/
theorem isConstellationOrZero_def {L : ℕ} (c : Constellation L) (x : ℂ) :
    IsConstellationOrZero c x = (x = 0 ∨ x ∈ Set.range c.symbols) := rfl

/-- Characterization of `IsConstellationOrZero`. -/
@[simp, grind =] theorem isConstellationOrZero_iff {L : ℕ} (c : Constellation L) (x : ℂ) :
    IsConstellationOrZero c x ↔ x = 0 ∨ x ∈ Set.range c.symbols := Iff.rfl

/-- Zero always belongs to the augmented constellation `Ω ∪ {0}`. -/
theorem isConstellationOrZero_zero {L : ℕ} (c : Constellation L) :
    IsConstellationOrZero c 0 := Or.inl rfl

/-- Every active symbol of `c` belongs to `Ω ∪ {0}`. -/
theorem isConstellationOrZero_symbols {L : ℕ} (c : Constellation L) (l : Fin L) :
    IsConstellationOrZero c (c.symbols l) := Or.inr ⟨l, rfl⟩

/-- Uplink received signal vector across `M` subcarriers from `K` devices with subchannel
responses `h`, spreading sequences `s`, activity `alpha`, symbols `x`, and noise `w`. -/
def receivedSymbolVec {M K : ℕ} (h s : Fin K → Fin M → ℂ)
    (alpha : Fin K → Bool) (x : Fin K → ℂ) (w : Fin M → ℂ) : Fin M → ℂ :=
  (∑ k, (if alpha k then x k else 0) • (Matrix.diagonal (h k) *ᵥ s k)) + w

/-- Definitional equality for `receivedSymbolVec`. -/
theorem receivedSymbolVec_def {M K : ℕ} (h s : Fin K → Fin M → ℂ) (alpha : Fin K → Bool)
    (x : Fin K → ℂ) (w : Fin M → ℂ) : receivedSymbolVec h s alpha x w =
      (∑ k, (if alpha k then x k else 0) • (Matrix.diagonal (h k) *ᵥ s k)) + w := rfl

/-- Entrywise evaluation of `receivedSymbolVec`. -/
@[simp, grind =] theorem receivedSymbolVec_apply {M K : ℕ} (h s : Fin K → Fin M → ℂ)
    (alpha : Fin K → Bool) (x : Fin K → ℂ) (w : Fin M → ℂ) (m : Fin M) :
    receivedSymbolVec h s alpha x w m =
      (∑ k, (if alpha k then x k else 0) * (h k m * s k m)) + w m := by
  simp only [receivedSymbolVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec_diagonal]

/-- Effective `M × K` uplink sensing matrix whose `k`-th column is `H_k s_k`, where
`H_k = \mathrm{diag}(h_k)`. -/
def effectiveSensingMatrix {M K : ℕ} (h s : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ (Matrix.diagonal (h k) *ᵥ s k) m

/-- Definitional equality for `effectiveSensingMatrix`. -/
theorem effectiveSensingMatrix_def {M K : ℕ} (h s : Fin K → Fin M → ℂ) :
    effectiveSensingMatrix h s = Matrix.of fun m k ↦ (Matrix.diagonal (h k) *ᵥ s k) m := rfl

/-- Entrywise evaluation of `effectiveSensingMatrix`. -/
@[simp, grind =] theorem effectiveSensingMatrix_apply {M K : ℕ} (h s : Fin K → Fin M → ℂ)
    (m : Fin M) (k : Fin K) : effectiveSensingMatrix h s m k = h k m * s k m := by
  simp [effectiveSensingMatrix, Matrix.mulVec_diagonal]

/-- Activity-modulated sparse symbol vector in `ℂ^K` equal to `x k` if `alpha k` else `0`. -/
def sparseSymbolVec {K : ℕ} (alpha : Fin K → Bool) (x : Fin K → ℂ) : Fin K → ℂ :=
  fun k ↦ if alpha k then x k else 0

/-- Definitional equality for `sparseSymbolVec`. -/
theorem sparseSymbolVec_def {K : ℕ} (alpha : Fin K → Bool) (x : Fin K → ℂ) :
    sparseSymbolVec alpha x = fun k ↦ if alpha k then x k else 0 := rfl

/-- Entrywise evaluation of `sparseSymbolVec`. -/
@[simp, grind =] theorem sparseSymbolVec_apply {K : ℕ} (alpha : Fin K → Bool) (x : Fin K → ℂ)
    (k : Fin K) : sparseSymbolVec alpha x k = if alpha k then x k else 0 := rfl

/-- Matrix-vector equivalence `y = S x_sparse + w` for the SMV uplink signal model. -/
theorem receivedSymbolVec_eq_mulVec {M K : ℕ} (h s : Fin K → Fin M → ℂ)
    (alpha : Fin K → Bool) (x : Fin K → ℂ) (w : Fin M → ℂ) :
    receivedSymbolVec h s alpha x w =
      effectiveSensingMatrix h s *ᵥ sparseSymbolVec alpha x + w := by
  ext m
  simp only [receivedSymbolVec_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    effectiveSensingMatrix_apply, sparseSymbolVec_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- When active devices transmit symbols from `c.symbols`, every entry of `sparseSymbolVec` lies
in `Ω ∪ {0}`. -/
theorem sparseSymbolVec_isConstellationOrZero {L K : ℕ} {c : Constellation L}
    (alpha : Fin K → Bool) {x : Fin K → ℂ}
    (hx : ∀ k, alpha k = true → x k ∈ Set.range c.symbols) (k : Fin K) :
    IsConstellationOrZero c (sparseSymbolVec alpha x k) := by
  rw [sparseSymbolVec_apply]
  split_ifs with hk
  · exact Or.inr (hx k hk)
  · exact isConstellationOrZero_zero c

/-- The `ℓ₀` pseudo-norm of a vector `x : Fin K → ℂ`, counting its non-zero coordinates. -/
noncomputable def l0Norm {K : ℕ} (x : Fin K → ℂ) : ℕ := by
  classical
  exact (Finset.univ.filter fun k ↦ x k ≠ 0).card

/-- Definitional equality for `l0Norm` with respect to any decidable predicate instance. -/
theorem l0Norm_def {K : ℕ} (x : Fin K → ℂ) [DecidablePred fun k ↦ x k ≠ 0] :
    l0Norm x = (Finset.univ.filter fun k ↦ x k ≠ 0).card := by
  classical
  unfold l0Norm; congr 1; exact Finset.filter_congr_decidable _ _ _

/-- The `ℓ₀` pseudo-norm of the zero vector is `0`. -/
@[simp] theorem l0Norm_zero (K : ℕ) : l0Norm (0 : Fin K → ℂ) = 0 := by
  classical
  simp [l0Norm_def]

/-- The `ℓ₀` pseudo-norm of `x : Fin K → ℂ` is at most `K`. -/
theorem l0Norm_le {K : ℕ} (x : Fin K → ℂ) : l0Norm x ≤ K := by
  classical
  rw [l0Norm_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin K)

/-- Feasibility predicate for the constrained `ℓ₀`-minimization JADD problem:
`‖y - S x‖₂^2 ≤ ε` and `x_k ∈ Ω ∪ {0}` for all `k`. -/
def IsJaddFeasible {L M K : ℕ} (c : Constellation L)
    (S : Matrix (Fin M) (Fin K) ℂ) (y : Fin M → ℂ) (ε : ℝ) (x : Fin K → ℂ) : Prop :=
  (∑ m, ‖y m - (S *ᵥ x) m‖ ^ 2 ≤ ε) ∧ ∀ k, IsConstellationOrZero c (x k)

/-- Definitional equality for `IsJaddFeasible`. -/
theorem isJaddFeasible_def {L M K : ℕ} (c : Constellation L) (S : Matrix (Fin M) (Fin K) ℂ)
    (y : Fin M → ℂ) (ε : ℝ) (x : Fin K → ℂ) : IsJaddFeasible c S y ε x =
      ((∑ m, ‖y m - (S *ᵥ x) m‖ ^ 2 ≤ ε) ∧ ∀ k, IsConstellationOrZero c (x k)) := rfl

/-- Characterization of `IsJaddFeasible`. -/
@[simp, grind =] theorem isJaddFeasible_iff {L M K : ℕ} (c : Constellation L)
    (S : Matrix (Fin M) (Fin K) ℂ) (y : Fin M → ℂ) (ε : ℝ) (x : Fin K → ℂ) :
    IsJaddFeasible c S y ε x ↔
      (∑ m, ‖y m - (S *ᵥ x) m‖ ^ 2 ≤ ε) ∧ ∀ k, IsConstellationOrZero c (x k) := Iff.rfl

/-- Equivalent formulation of `IsJaddFeasible` using the `EuclideanSpace ℂ (Fin M)` norm. -/
theorem isJaddFeasible_iff_euclideanSpace {L M K : ℕ} (c : Constellation L)
    (S : Matrix (Fin M) (Fin K) ℂ) (y : Fin M → ℂ) (ε : ℝ) (x : Fin K → ℂ) :
    IsJaddFeasible c S y ε x ↔
      ‖WithLp.toLp 2 (y - S *ᵥ x)‖ ^ 2 ≤ ε ∧ ∀ k, IsConstellationOrZero c (x k) := by
  rw [isJaddFeasible_iff, EuclideanSpace.norm_sq_eq]; rfl

/-- Optimality predicate for the constrained `ℓ₀`-minimization JADD problem: `x` is feasible and
attains the minimum `l0Norm` among all feasible vectors. -/
def IsJaddOptimal {L M K : ℕ} (c : Constellation L)
    (S : Matrix (Fin M) (Fin K) ℂ) (y : Fin M → ℂ) (ε : ℝ) (x : Fin K → ℂ) : Prop :=
  IsJaddFeasible c S y ε x ∧ ∀ x', IsJaddFeasible c S y ε x' → l0Norm x ≤ l0Norm x'

/-- Definitional equality for `IsJaddOptimal`. -/
theorem isJaddOptimal_def {L M K : ℕ} (c : Constellation L) (S : Matrix (Fin M) (Fin K) ℂ)
    (y : Fin M → ℂ) (ε : ℝ) (x : Fin K → ℂ) : IsJaddOptimal c S y ε x =
      (IsJaddFeasible c S y ε x ∧ ∀ x', IsJaddFeasible c S y ε x' → l0Norm x ≤ l0Norm x') := rfl

/-- Characterization of `IsJaddOptimal`. -/
@[simp, grind =] theorem isJaddOptimal_iff {L M K : ℕ} (c : Constellation L)
    (S : Matrix (Fin M) (Fin K) ℂ) (y : Fin M → ℂ) (ε : ℝ) (x : Fin K → ℂ) :
    IsJaddOptimal c S y ε x ↔
      IsJaddFeasible c S y ε x ∧ ∀ x', IsJaddFeasible c S y ε x' → l0Norm x ≤ l0Norm x' := Iff.rfl

/-- Whenever the JADD feasible set is nonempty, an `ℓ₀`-optimal solution exists. -/
theorem exists_isJaddOptimal_of_nonempty {L M K : ℕ} (c : Constellation L)
    (S : Matrix (Fin M) (Fin K) ℂ) (y : Fin M → ℂ) (ε : ℝ)
    (hfeas : ∃ x, IsJaddFeasible c S y ε x) : ∃ x, IsJaddOptimal c S y ε x := by
  classical
  have hex : ∃ n : ℕ, ∃ x, IsJaddFeasible c S y ε x ∧ l0Norm x = n :=
    let ⟨x₀, hx₀⟩ := hfeas; ⟨l0Norm x₀, x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hcard⟩ := Nat.find_spec hex
  exact ⟨x, hx, fun x' hx' ↦ hcard ▸ Nat.find_min' hex ⟨x', hx', rfl⟩⟩

end SignalModel

/-! ### Pre-Equalization and Slotted MMV Block-Sparsity -/

section PreEqualizationAndMmv

/-- Pre-equalized effective sensing matrix `S̃` whose `k`-th column is `H_k \hat{H}_k^{-1} s_k`,
where `H_k = \mathrm{diag}(h_k)` and `\hat{H}_k = \mathrm{diag}(\hat{h}_k)`. -/
noncomputable def preEqualizedSensingMatrix {M K : ℕ}
    (h hHat s : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ ((Matrix.diagonal (h k) * (Matrix.diagonal (hHat k))⁻¹) *ᵥ s k) m

/-- Definitional equality for `preEqualizedSensingMatrix`. -/
theorem preEqualizedSensingMatrix_def {M K : ℕ} (h hHat s : Fin K → Fin M → ℂ) :
    preEqualizedSensingMatrix h hHat s = Matrix.of fun m k ↦
      ((Matrix.diagonal (h k) * (Matrix.diagonal (hHat k))⁻¹) *ᵥ s k) m := rfl

/-- Entrywise evaluation of `preEqualizedSensingMatrix`. -/
@[simp, grind =] theorem preEqualizedSensingMatrix_apply {M K : ℕ}
    (h hHat s : Fin K → Fin M → ℂ) (m : Fin M) (k : Fin K) :
    preEqualizedSensingMatrix h hHat s m k =
      ((Matrix.diagonal (h k) * (Matrix.diagonal (hHat k))⁻¹) *ᵥ s k) m := rfl

/-- Entrywise scalar formula for `preEqualizedSensingMatrix` when estimated channel
coefficients of device `k` are non-zero. -/
theorem preEqualizedSensingMatrix_apply_of_ne_zero {M K : ℕ}
    (h hHat s : Fin K → Fin M → ℂ) {k : Fin K} (hk : ∀ m, hHat k m ≠ 0) (m : Fin M) :
    preEqualizedSensingMatrix h hHat s m k = h k m * (hHat k m)⁻¹ * s k m := by
  rw [preEqualizedSensingMatrix_apply, diagonal_inv_of_ne_zero (hHat k) hk,
    Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]

/-- Under accurate non-zero device-side CSI (`hHat k m ≠ 0` and `h k m = hHat k m`), the
pre-equalized sensing matrix reduces to `[s₁, …, s_K]`. -/
theorem preEqualizedSensingMatrix_eq_of_accurateCSI {M K : ℕ}
    (h hHat s : Fin K → Fin M → ℂ) (hcsi : ∀ k m, hHat k m ≠ 0 ∧ h k m = hHat k m) :
    preEqualizedSensingMatrix h hHat s = Matrix.of fun m k ↦ s k m := by
  ext m k
  rw [preEqualizedSensingMatrix_apply_of_ne_zero h hHat s (fun m' ↦ (hcsi k m').1),
    (hcsi k m).2, mul_inv_cancel₀ (hcsi k m).1, one_mul]; rfl

/-- Multiple measurement vector (MMV) received signal matrix `Y = S̃ X + W` across `T` symbols. -/
def mmvReceivedMatrix {M K T : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin T) ℂ) (W : Matrix (Fin M) (Fin T) ℂ) : Matrix (Fin M) (Fin T) ℂ :=
  STilde * X + W

/-- Definitional equality for `mmvReceivedMatrix`. -/
theorem mmvReceivedMatrix_def {M K T : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin T) ℂ) (W : Matrix (Fin M) (Fin T) ℂ) :
    mmvReceivedMatrix STilde X W = STilde * X + W := rfl

/-- Entrywise evaluation of `mmvReceivedMatrix`. -/
@[simp, grind =] theorem mmvReceivedMatrix_apply {M K T : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin T) ℂ) (W : Matrix (Fin M) (Fin T) ℂ) (m : Fin M) (t : Fin T) :
    mmvReceivedMatrix STilde X W m t = (STilde * X) m t + W m t := rfl

/-- Column-wise decomposition `Y_{:,t} = S̃ x_t + w_t` of the MMV received matrix. -/
theorem mmvReceivedMatrix_col {M K T : ℕ} (STilde : Matrix (Fin M) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin T) ℂ) (W : Matrix (Fin M) (Fin T) ℂ) (t : Fin T) :
    (fun m ↦ mmvReceivedMatrix STilde X W m t) =
      STilde *ᵥ (fun k ↦ X k t) + (fun m ↦ W m t) := by
  ext m; rfl

/-- Support `supp(x)` of `x : Fin K → ℂ`, the finite set of indices with non-zero entries. -/
noncomputable def symbolSupport {K : ℕ} (x : Fin K → ℂ) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter fun k ↦ x k ≠ 0

/-- Definitional equality for `symbolSupport`. -/
theorem symbolSupport_def {K : ℕ} (x : Fin K → ℂ) [DecidablePred fun k ↦ x k ≠ 0] :
    symbolSupport x = Finset.univ.filter fun k ↦ x k ≠ 0 := by
  classical
  unfold symbolSupport
  exact Finset.filter_congr_decidable _ _ _

/-- Membership characterization for `symbolSupport`. -/
@[simp, grind =] theorem mem_symbolSupport {K : ℕ} (x : Fin K → ℂ) (k : Fin K) :
    k ∈ symbolSupport x ↔ x k ≠ 0 := by
  classical
  simp [symbolSupport_def]

/-- The `ℓ₀` pseudo-norm equals the cardinality of `symbolSupport`. -/
theorem l0Norm_eq_card_symbolSupport {K : ℕ} (x : Fin K → ℂ) :
    l0Norm x = (symbolSupport x).card := by
  classical
  rw [l0Norm_def, symbolSupport_def]

/-- Common-support predicate for `X : Matrix (Fin K) (Fin T) ℂ`: all `T` columns share the
exact same support `supp(x₁) = ⋯ = supp(x_T)`. -/
def HasCommonSupport {K T : ℕ} (X : Matrix (Fin K) (Fin T) ℂ) : Prop :=
  ∀ t₁ t₂ : Fin T, symbolSupport (fun k ↦ X k t₁) = symbolSupport (fun k ↦ X k t₂)

/-- Definitional equality for `HasCommonSupport`. -/
theorem hasCommonSupport_def {K T : ℕ} (X : Matrix (Fin K) (Fin T) ℂ) : HasCommonSupport X =
    ∀ t₁ t₂ : Fin T, symbolSupport (fun k ↦ X k t₁) = symbolSupport (fun k ↦ X k t₂) := rfl

/-- Characterization of `HasCommonSupport`. -/
@[simp, grind =] theorem hasCommonSupport_iff {K T : ℕ} (X : Matrix (Fin K) (Fin T) ℂ) :
    HasCommonSupport X ↔
      ∀ t₁ t₂ : Fin T, symbolSupport (fun k ↦ X k t₁) = symbolSupport (fun k ↦ X k t₂) := Iff.rfl

/-- For `T > 0`, `X` has common support across all `T` columns if and only if there exists a
slot-invariant Boolean row activity indicator `alpha : Fin K → Bool`. -/
theorem hasCommonSupport_iff_exists_rowActivity {K T : ℕ} (hT : 0 < T)
    (X : Matrix (Fin K) (Fin T) ℂ) :
    HasCommonSupport X ↔ ∃ alpha : Fin K → Bool, ∀ k t, X k t ≠ 0 ↔ alpha k = true := by
  classical
  constructor
  · intro hsupp
    let t₀ : Fin T := ⟨0, hT⟩
    refine ⟨fun k ↦ decide (X k t₀ ≠ 0), fun k t ↦ ?_⟩
    simpa only [mem_symbolSupport, decide_eq_true_eq] using
      show k ∈ symbolSupport (fun k' ↦ X k' t) ↔ k ∈ symbolSupport (fun k' ↦ X k' t₀) by
        rw [hsupp t t₀]
  · rintro ⟨alpha, halpha⟩ t₁ t₂
    ext k
    simp only [mem_symbolSupport, halpha k t₁, halpha k t₂]

end PreEqualizationAndMmv

/-! ### Partial DFT Spreading Matrix and Matrix-Inversion Avoidance -/

section PartialDft

/-- A complex `M × K` matrix `A` is partial unitary if `A Aᴴ = I_M`. -/
def IsPartialUnitary {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ) : Prop := A * Aᴴ = 1

/-- Definitional equality for `IsPartialUnitary`. -/
theorem isPartialUnitary_def {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ) :
    IsPartialUnitary A = (A * Aᴴ = 1) := rfl

/-- Characterization of `IsPartialUnitary`. -/
@[simp, grind =] theorem isPartialUnitary_iff {M K : ℕ} (A : Matrix (Fin M) (Fin K) ℂ) :
    IsPartialUnitary A ↔ A * Aᴴ = 1 := Iff.rfl

/-- Row-selection matrix `P ∈ ℂ^{M × K}` associated with an injective map `ι : Fin M ↪ Fin K`,
extracting rows `ι 0, …, ι (M - 1)` of `I_K`. -/
def rowSelectionMatrix {M K : ℕ} (ι : Fin M ↪ Fin K) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ if ι m = k then 1 else 0

/-- Definitional equality for `rowSelectionMatrix`. -/
theorem rowSelectionMatrix_def {M K : ℕ} (ι : Fin M ↪ Fin K) :
    rowSelectionMatrix ι = Matrix.of fun m k ↦ if ι m = k then 1 else 0 := rfl

/-- Entrywise evaluation of `rowSelectionMatrix`. -/
@[simp, grind =] theorem rowSelectionMatrix_apply {M K : ℕ} (ι : Fin M ↪ Fin K)
    (m : Fin M) (k : Fin K) : rowSelectionMatrix ι m k = if ι m = k then 1 else 0 := rfl

/-- Left multiplication by `rowSelectionMatrix ι` selects row `ι m` of `B`. -/
@[simp] theorem rowSelectionMatrix_mul {M K N : ℕ} (ι : Fin M ↪ Fin K)
    (B : Matrix (Fin K) (Fin N) ℂ) (m : Fin M) (j : Fin N) :
    (rowSelectionMatrix ι * B) m j = B (ι m) j := by
  simp [Matrix.mul_apply, rowSelectionMatrix_apply]

/-- Every row-selection matrix satisfies `P Pᴴ = I_M`. -/
theorem rowSelectionMatrix_mul_conjTranspose_self {M K : ℕ} (ι : Fin M ↪ Fin K) :
    rowSelectionMatrix ι * (rowSelectionMatrix ι)ᴴ = 1 := by
  ext m₁ m₂
  simp [Matrix.mul_apply, rowSelectionMatrix_apply, ι.injective.eq_iff, Matrix.one_apply, eq_comm]

/-- Partial DFT spreading matrix `S̃ = P F ∈ ℂ^{M × K}` via `ι : Fin M ↪ Fin K` and the canonical
unitary discrete Fourier transform `Matrix.dftMatrix K`. -/
noncomputable def partialDftMatrix {M K : ℕ} (ι : Fin M ↪ Fin K) : Matrix (Fin M) (Fin K) ℂ :=
  rowSelectionMatrix ι * Matrix.dftMatrix K

/-- Definitional equality for `partialDftMatrix`. -/
theorem partialDftMatrix_def {M K : ℕ} (ι : Fin M ↪ Fin K) :
    partialDftMatrix ι = rowSelectionMatrix ι * Matrix.dftMatrix K := rfl

/-- Entrywise evaluation of `partialDftMatrix`. -/
@[simp, grind =] theorem partialDftMatrix_apply {M K : ℕ} (ι : Fin M ↪ Fin K)
    (m : Fin M) (k : Fin K) : partialDftMatrix ι m k = Matrix.dftMatrix K (ι m) k :=
  rowSelectionMatrix_mul ι (Matrix.dftMatrix K) m k

/-- Every partial DFT matrix `S̃ = P F` is partial unitary (`S̃ S̃ᴴ = I_M`). -/
theorem isPartialUnitary_partialDftMatrix {M K : ℕ} (ι : Fin M ↪ Fin K) :
    IsPartialUnitary (partialDftMatrix ι) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [isPartialUnitary_iff]
    ext m; exact Fin.elim0 (ι m)
  · have hF : Matrix.dftMatrix K * (Matrix.dftMatrix K)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (@Matrix.dftMatrix_mem_unitaryGroup K ⟨hK.ne'⟩)
    rw [isPartialUnitary_iff, partialDftMatrix_def, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.dftMatrix K), hF,
      Matrix.one_mul, rowSelectionMatrix_mul_conjTranspose_self]

/-- Every entry of `partialDftMatrix ι` has constant squared modulus `‖S̃_{m,k}‖^2 = K⁻¹`. -/
theorem normSq_partialDftMatrix_apply {M K : ℕ} (ι : Fin M ↪ Fin K) (m : Fin M) (k : Fin K) :
    ‖partialDftMatrix ι m k‖ ^ 2 = (K : ℝ)⁻¹ := by
  rw [partialDftMatrix_apply, Matrix.dftMatrix_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg K)]
  have hexp :
      ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (ι m : ℂ) * (k : ℂ) / (K : ℂ))‖ = 1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (ι m : ℂ) * (k : ℂ) / (K : ℂ) =
        ((-2 * Real.pi * (ι m : ℝ) * (k : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg K)]

/-- Concrete partial DFT witness on `Fin 2 ↪ Fin 4` confirming partial unitarity and constant
entry magnitude `1 / 4`. -/
theorem partialDftMatrix_witness_four :
    IsPartialUnitary (partialDftMatrix (Fin.castLEEmb (by decide : 2 ≤ 4))) ∧
      ‖partialDftMatrix (Fin.castLEEmb (by decide : 2 ≤ 4)) ⟨0, by decide⟩ ⟨1, by decide⟩‖ ^ 2 =
        (4 : ℝ)⁻¹ :=
  ⟨isPartialUnitary_partialDftMatrix _,
    normSq_partialDftMatrix_apply _ ⟨0, by decide⟩ ⟨1, by decide⟩⟩

/-- Matrix-inversion avoidance for partial unitary matrices: when `A Aᴴ = I_M` and `1 + ρ ≠ 0`,
`(A Aᴴ + ρ I_M)⁻¹ = (1 + ρ)⁻¹ I_M`. -/
theorem partialUnitary_mul_conjTranspose_add_smul_one_inv {M K : ℕ} {A : Matrix (Fin M) (Fin K) ℂ}
    (hA : IsPartialUnitary A) {ρ : ℂ} (hρ : 1 + ρ ≠ 0) :
    (A * Aᴴ + ρ • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ =
      (1 + ρ)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  have hA' : A * Aᴴ = 1 := hA
  rw [hA']
  apply Matrix.inv_eq_right_inv
  ext i j
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ hρ]
  · simp [hij]

/-- LMMSE filter simplification `Aᴴ (A Aᴴ + ρ I_M)⁻¹ = (1 + ρ)⁻¹ Aᴴ` for partial unitary `A`
when `1 + ρ ≠ 0`. -/
theorem lmmseMatrix_eq_of_isPartialUnitary {M K : ℕ} {A : Matrix (Fin M) (Fin K) ℂ}
    (hA : IsPartialUnitary A) {ρ : ℂ} (hρ : 1 + ρ ≠ 0) :
    Aᴴ * (A * Aᴴ + ρ • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ = (1 + ρ)⁻¹ • Aᴴ := by
  rw [partialUnitary_mul_conjTranspose_add_smul_one_inv hA hρ, Matrix.mul_smul, Matrix.mul_one]

/-- Trace-normalized LMMSE matrix equals `(K / M) Aᴴ` (independent of `ρ`) when `A` is partial
unitary and `1 + ρ ≠ 0`. -/
theorem traceNormalizedLmmse_eq_of_isPartialUnitary {M K : ℕ} {A : Matrix (Fin M) (Fin K) ℂ}
    (hA : IsPartialUnitary A) {ρ : ℂ} (hρ : 1 + ρ ≠ 0) :
    ((K : ℂ) / Matrix.trace ((Aᴴ * (A * Aᴴ + ρ • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹) * A)) •
      (Aᴴ * (A * Aᴴ + ρ • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹) = ((K : ℂ) / (M : ℂ)) • Aᴴ := by
  have hA' : A * Aᴴ = 1 := hA
  rw [lmmseMatrix_eq_of_isPartialUnitary hA hρ, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_mul_comm Aᴴ A, hA', Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_smul]
  congr 1
  by_cases hM : (M : ℂ) = 0
  · simp [hM]
  · field_simp

end PartialDft

end Papers.arxiv_2011_07928
