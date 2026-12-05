module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gunlycke, Mark C. Palenik, Alex R.
   Emmert, Sean A. Fischer, "Efficient algorithm for generating Pauli coordinates for an
   arbitrary linear operator", arXiv:2011.08942, https://arxiv.org/abs/2011.08942. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.WalshHadamard
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Pauli Coordinate Algorithm

This module defines the mathematical objects of Sections 2 and 3.1 of Gunlycke, Palenik, Emmert,
and Fischer, *Efficient algorithm for generating Pauli coordinates for an arbitrary linear
operator* (`arXiv:2011.08942`):

* Padding / block-diagonal injection `padMatrix` of an `n × n` matrix into a `2^Q × 2^Q` matrix
  with free diagonal parameter `Δ` (Eq. 1b) and recommended qubit count
  `minQubitCount n = ⌈log₂ n⌉`.
* Binary digit extraction `qubitBit` and the interlaced crumb bijection `indexToCrumbEquiv`
  between `Fin (2^Q) × Fin (2^Q)` and `Fin Q → Fin 4` (Eq. 7), reusing `Matrix.bitsEquiv` from
  `PaperLib.LinearAlgebra.Matrix.WalshHadamard`.
* Single-qubit matrix units `tauMat` (Eq. 3), Pauli operators `pauliMat` built on `TauCeti.pauli`
  (with bridges to `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`), real sign-unit matrices
  `sigmaMat` (Eq. 8) and `sigmaMatTilde`, and their `Q`-qubit tensor products `tauTensor` (Eq. 4)
  and `pauliTensor` (Eq. 9) via `Matrix.qubitTensor`.
* The single-qubit transformation matrix `mMat` (Eq. 14), multi-qubit transformation `bigM`
  (Eq. 13), crumb-flip involution `flipCrumb` (Eq. 18b), Table 1 signs `thetaSign`, iterative step
  `iterStep` / `iterCoord` (Eqs. 17–18), repaired Pauli coordinate map `pauliCoord`, and literal
  Eq. (16) coordinate map `pauliCoordLiteral`.

## Main definitions

* `Papers.arxiv_2011_08942.padMatrix`, `Papers.arxiv_2011_08942.minQubitCount`
* `Papers.arxiv_2011_08942.qubitBit`, `Papers.arxiv_2011_08942.indexToCrumbEquiv`,
  `Papers.arxiv_2011_08942.crumbToNat`, `Papers.arxiv_2011_08942.interlaceNat`
* `Papers.arxiv_2011_08942.tauMat`, `Papers.arxiv_2011_08942.pauliMat`,
  `Papers.arxiv_2011_08942.sigmaMat`, `Papers.arxiv_2011_08942.sigmaMatTilde`
* `Papers.arxiv_2011_08942.tauTensor`, `Papers.arxiv_2011_08942.pauliTensor`,
  `Papers.arxiv_2011_08942.phaseFactor`, `Papers.arxiv_2011_08942.phaseFactorInv`
* `Papers.arxiv_2011_08942.mMat`, `Papers.arxiv_2011_08942.bigM`,
  `Papers.arxiv_2011_08942.flipCrumb`, `Papers.arxiv_2011_08942.thetaSign`,
  `Papers.arxiv_2011_08942.iterStep`, `Papers.arxiv_2011_08942.iterCoord`,
  `Papers.arxiv_2011_08942.initCoord`, `Papers.arxiv_2011_08942.pauliCoord`,
  `Papers.arxiv_2011_08942.pauliCoordLiteral`
-/

public section

namespace Papers.arxiv_2011_08942

open Matrix Complex

/-! ### Section 2, Eq. (1b): Padding / Injection into a `2^Q`-Dimensional Space -/

/-- Recommended minimum qubit count `Q = ⌈log₂ n⌉` so that `n ≤ 2^Q` (Sec. 2, L54). -/
def minQubitCount (n : ℕ) : ℕ :=
  Nat.clog 2 n

/-- For every `n : ℕ`, `n ≤ 2 ^ minQubitCount n`. -/
theorem le_two_pow_minQubitCount (n : ℕ) : n ≤ 2 ^ minQubitCount n :=
  Nat.le_pow_clog (by decide : 1 < 2) n

/-- Minimality of `minQubitCount n`: `minQubitCount n ≤ Q` whenever `n ≤ 2 ^ Q`. -/
theorem minQubitCount_le_of_le_pow {n Q : ℕ} (h : n ≤ 2 ^ Q) : minQubitCount n ≤ Q :=
  Nat.clog_le_of_le_pow h

/-- Block-diagonal injection of an `n × n` matrix `A` into a `2^Q × 2^Q` matrix with diagonal
padding parameter `Δ` on the complementary `2^Q - n` basis states (Sec. 2, Eq. 1b). -/
def padMatrix {n Q : ℕ} (_hn : n ≤ 2 ^ Q) (Δ : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if j.val < n then 0 else if i = j then Δ else 0

theorem padMatrix_apply_lt_lt {n Q : ℕ} (hn : n ≤ 2 ^ Q) (Δ : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) {i j : Fin (2 ^ Q)} (hi : i.val < n) (hj : j.val < n) :
    padMatrix hn Δ A i j = A ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  simp [padMatrix, hi, hj]

theorem padMatrix_apply_ge_ge {n Q : ℕ} (hn : n ≤ 2 ^ Q) (Δ : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) {i j : Fin (2 ^ Q)} (hi : n ≤ i.val) (hj : n ≤ j.val) :
    padMatrix hn Δ A i j = if i = j then Δ else 0 := by
  have hi' : ¬ i.val < n := not_lt.mpr hi
  have hj' : ¬ j.val < n := not_lt.mpr hj
  simp [padMatrix, hi', hj']

theorem padMatrix_apply_lt_ge {n Q : ℕ} (hn : n ≤ 2 ^ Q) (Δ : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) {i j : Fin (2 ^ Q)} (hi : i.val < n) (hj : n ≤ j.val) :
    padMatrix hn Δ A i j = 0 := by
  have hj' : ¬ j.val < n := not_lt.mpr hj
  simp [padMatrix, hi, hj']

theorem padMatrix_apply_ge_lt {n Q : ℕ} (hn : n ≤ 2 ^ Q) (Δ : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) {i j : Fin (2 ^ Q)} (hi : n ≤ i.val) (hj : j.val < n) :
    padMatrix hn Δ A i j = 0 := by
  have hi' : ¬ i.val < n := not_lt.mpr hi
  simp [padMatrix, hi', hj]

/-- The padding map `A ↦ padMatrix hn Δ A` is injective for every `Δ : ℂ`. -/
theorem padMatrix_injective {n Q : ℕ} (hn : n ≤ 2 ^ Q) (Δ : ℂ) :
    Function.Injective (padMatrix hn Δ) := by
  intro A B hAB
  ext i j
  have hi : i.val < 2 ^ Q := lt_of_lt_of_le i.isLt hn
  have hj : j.val < 2 ^ Q := lt_of_lt_of_le j.isLt hn
  have h := congr_fun (congr_fun hAB ⟨i.val, hi⟩) ⟨j.val, hj⟩
  simpa [padMatrix, i.isLt, j.isLt] using h

/-- Padding a Hermitian matrix with a real parameter `Δ` produces a Hermitian matrix. -/
theorem padMatrix_isHermitian {n Q : ℕ} (hn : n ≤ 2 ^ Q) {Δ : ℂ} (hΔ : Δ.im = 0)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (padMatrix hn Δ A).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, padMatrix, of_apply]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [hi, hj, ↓reduceDIte]
    have h := congr_fun (congr_fun hA ⟨i.val, hi⟩) ⟨j.val, hj⟩
    simpa [conjTranspose_apply] using h
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
    by_cases hij : j = i
    · subst hij
      simp only [↓reduceIte, RCLike.star_def]
      exact Complex.ext rfl (by simp [hΔ])
    · have hij' : i ≠ j := fun h ↦ hij h.symm
      simp [hij, hij']

/-- Padding a real-symmetric matrix (with `Aᵀ = A`) preserves transpose symmetry for every `Δ`. -/
theorem padMatrix_transpose {n Q : ℕ} (hn : n ≤ 2 ^ Q) (Δ : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (padMatrix hn Δ A)ᵀ = padMatrix hn Δ Aᵀ := by
  ext i j
  simp only [transpose_apply, padMatrix, of_apply]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
    exact if_congr eq_comm rfl rfl

/-- Zero-padded vector extension from `Fin n → ℂ` to `Fin (2 ^ Q) → ℂ`. -/
def padVec {n Q : ℕ} (_hn : n ≤ 2 ^ Q) (v : Fin n → ℂ) : Fin (2 ^ Q) → ℂ :=
  fun i ↦ if hi : i.val < n then v ⟨i.val, hi⟩ else 0

/-- The padded operator acts as `A` on the embedded `n`-dimensional subspace. -/
theorem padMatrix_mulVec_padVec {n Q : ℕ} (hn : n ≤ 2 ^ Q) (Δ : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    padMatrix hn Δ A *ᵥ padVec hn v = padVec hn (A *ᵥ v) := by
  ext i
  simp only [mulVec, dotProduct, padVec]
  by_cases hi : i.val < n
  · simp only [hi, ↓reduceDIte]
    have hsum :
        (∑ j : Fin (2 ^ Q),
          padMatrix hn Δ A i j * (if hj : j.val < n then v ⟨j.val, hj⟩ else 0)) =
        ∑ j : Fin n, A ⟨i.val, hi⟩ j * v j := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin (2 ^ Q) ↦ j.val < n)
        (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro k _
          refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hn⟩, ?_, rfl⟩
          simp [k.isLt]
        · intro j hj
          have hjlt : j.val < n := (Finset.mem_filter.mp hj).2
          simp [padMatrix_apply_lt_lt hn Δ A hi hjlt, hjlt]
      · intro j _ hj
        have hnot : ¬ j.val < n := by simpa using hj
        simp [hnot]
    exact hsum
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.val < n
    · simp [padMatrix_apply_ge_lt hn Δ A (not_lt.mp hi) hj]
    · simp [hj]

/-- On any vector supported on the complementary `2^Q - n` indices, `padMatrix hn Δ A` acts by
multiplication by `Δ`. -/
theorem padMatrix_mulVec_compl {n Q : ℕ} (hn : n ≤ 2 ^ Q) (Δ : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) {w : Fin (2 ^ Q) → ℂ}
    (hw : ∀ i : Fin (2 ^ Q), i.val < n → w i = 0) :
    padMatrix hn Δ A *ᵥ w = Δ • w := by
  ext i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.val < n
  · rw [hw i hi, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.val < n
    · rw [hw j hj, mul_zero]
    · rw [padMatrix_apply_lt_ge hn Δ A hi (not_lt.mp hj), zero_mul]
  · rw [Finset.sum_eq_single i]
    · simp [padMatrix_apply_ge_ge hn Δ A (not_lt.mp hi) (not_lt.mp hi)]
    · intro j _ hji
      by_cases hj : j.val < n
      · rw [hw j hj, mul_zero]
      · simp [padMatrix_apply_ge_ge hn Δ A (not_lt.mp hi) (not_lt.mp hj), hji.symm]
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim

/-- Quadratic-form decomposition of `padMatrix hn Δ A`: splitting any state `x : Fin (2^Q) → ℂ`
into its physical block `v : Fin n → ℂ` and fictitious block gives
`star x ⬝ᵥ (padMatrix hn Δ A *ᵥ x) = star v ⬝ᵥ (A *ᵥ v) + Δ * ∑_{i ≥ n} ‖x i‖²`.
Thus choosing real `Δ ≥ E₀` preserves the ground-state lower bound `E₀` (Sec. 2, L65; Sec. 4,
L405). -/
theorem padMatrix_quadForm {n Q : ℕ} (hn : n ≤ 2 ^ Q) (Δ : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin (2 ^ Q) → ℂ) :
    star x ⬝ᵥ (padMatrix hn Δ A *ᵥ x) =
      star (fun k : Fin n ↦ x ⟨k.val, lt_of_lt_of_le k.isLt hn⟩) ⬝ᵥ
        (A *ᵥ fun k : Fin n ↦ x ⟨k.val, lt_of_lt_of_le k.isLt hn⟩) +
      Δ * ∑ i ∈ Finset.univ.filter fun i : Fin (2 ^ Q) ↦ n ≤ i.val, star (x i) * x i := by
  let v : Fin n → ℂ := fun k ↦ x ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
  let w : Fin (2 ^ Q) → ℂ := fun i ↦ if i.val < n then 0 else x i
  have hx : x = padVec hn v + w := by
    ext i
    by_cases hi : i.val < n
    · simp [padVec, v, w, hi]
    · simp [padVec, w, hi]
  have hw_supp : ∀ i : Fin (2 ^ Q), i.val < n → w i = 0 := fun i hi ↦ by simp [w, hi]
  have hmul : padMatrix hn Δ A *ᵥ x = padVec hn (A *ᵥ v) + Δ • w := by
    rw [hx, mulVec_add, padMatrix_mulVec_padVec, padMatrix_mulVec_compl hn Δ A hw_supp]
  have hcross1 : star (padVec hn v) ⬝ᵥ (Δ • w) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i.val < n
    · simp [w, hi]
    · simp [padVec, hi]
  have hcross2 : star w ⬝ᵥ padVec hn (A *ᵥ v) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i.val < n
    · simp [w, hi]
    · simp [padVec, hi]
  have hphys : star (padVec hn v) ⬝ᵥ padVec hn (A *ᵥ v) = star v ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, padVec]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin (2 ^ Q) ↦ i.val < n)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro k _
        refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hn⟩, ?_, rfl⟩
        simp [k.isLt]
      · intro i hi
        have hilt : i.val < n := (Finset.mem_filter.mp hi).2
        simp [hilt]
    · intro i _ hi
      have hnot : ¬ i.val < n := by simpa using hi
      simp [hnot]
  have hfict : star w ⬝ᵥ (Δ • w) =
      Δ * ∑ i ∈ Finset.univ.filter fun i : Fin (2 ^ Q) ↦ n ≤ i.val, star (x i) * x i := by
    rw [dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Pi.star_apply, w]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin (2 ^ Q) ↦ n ≤ i.val)
      (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hge : ¬ i.val < n := not_lt.mpr (Finset.mem_filter.mp hi).2
      simp [hge]
    · intro i _ hi
      have hilt : i.val < n := lt_of_not_ge (by simpa using hi)
      simp [hilt]
  calc star x ⬝ᵥ (padMatrix hn Δ A *ᵥ x)
      = star (padVec hn v + w) ⬝ᵥ (padVec hn (A *ᵥ v) + Δ • w) := by rw [hmul, ← hx]
    _ = star (padVec hn v) ⬝ᵥ padVec hn (A *ᵥ v) + star (padVec hn v) ⬝ᵥ (Δ • w) +
        (star w ⬝ᵥ padVec hn (A *ᵥ v) + star w ⬝ᵥ (Δ • w)) := by
          rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add]
    _ = star v ⬝ᵥ (A *ᵥ v) +
        Δ * ∑ i ∈ Finset.univ.filter fun i : Fin (2 ^ Q) ↦ n ≤ i.val, star (x i) * x i := by
          rw [hcross1, hcross2, hphys, hfict, add_zero, zero_add]

/-! ### Section 2, Eq. (7): Binary Digits and Interlaced Crumb Indexing -/

/-- The `q`-th binary digit (`q = 0` is the least significant bit, `q = Q - 1` is the most
significant bit) of a matrix index `i : Fin (2 ^ Q)`, reusing `Matrix.bitsEquiv` from
`PaperLib.LinearAlgebra.Matrix.WalshHadamard`. -/
def qubitBit (Q : ℕ) (i : Fin (2 ^ Q)) (q : Fin Q) : Fin 2 :=
  (Matrix.bitsEquiv Q).symm i q.rev

theorem qubitBit_eq (Q : ℕ) (i : Fin (2 ^ Q)) (q : Fin Q) :
    qubitBit Q i q = (Matrix.bitsEquiv Q).symm i q.rev := by
  rfl

/-- Binary expansion identity: `(i : ℕ) = ∑ q : Fin Q, (qubitBit Q i q : ℕ) * 2 ^ q.val`. -/
theorem fin_val_eq_sum_qubitBit (Q : ℕ) (i : Fin (2 ^ Q)) :
    (i : ℕ) = ∑ q : Fin Q, (qubitBit Q i q : ℕ) * 2 ^ q.val := by
  have h1 : (i : ℕ) = Matrix.bitIndex Q ((Matrix.bitsEquiv Q).symm i) := by
    rw [← Matrix.bitsEquiv_val_eq_bitIndex, Equiv.apply_symm_apply]
  rw [h1, Matrix.bitIndex_def]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  have hrev : Q - 1 - k.val = k.rev.val := by
    rw [Fin.val_rev]
    omega
  simp [qubitBit, hrev]

/-- Single-qubit bijection `(i_q, j_q) ↦ r_q = 2 * i_q + j_q` from `Fin 2 × Fin 2` to `Fin 4`
(Sec. 2, Eq. 7, Table 1). -/
def pairToCrumb : Fin 2 × Fin 2 ≃ Fin 4 :=
  finProdFinEquiv

theorem pairToCrumb_val (a b : Fin 2) : (pairToCrumb (a, b) : ℕ) = 2 * a.val + b.val := by
  change (finProdFinEquiv (a, b) : ℕ) = 2 * a.val + b.val
  dsimp [finProdFinEquiv]
  omega

theorem pairToCrumb_symm_fst_val (r : Fin 4) : (pairToCrumb.symm r).1.val = r.val / 2 := by
  fin_cases r <;> rfl

theorem pairToCrumb_symm_snd_val (r : Fin 4) : (pairToCrumb.symm r).2.val = r.val % 2 := by
  fin_cases r <;> rfl

/-- The bijection `{(i, j)} ≃ {r_Q}` mapping matrix indices `(i, j) : Fin (2^Q) × Fin (2^Q)` to
qubit-indexed crumb tuples `r : Fin Q → Fin 4` via `r_q = 2 * i_q + j_q` (Sec. 2, Eq. 7). -/
def indexToCrumbEquiv (Q : ℕ) : Fin (2 ^ Q) × Fin (2 ^ Q) ≃ (Fin Q → Fin 4) where
  toFun p q := pairToCrumb (qubitBit Q p.1 q, qubitBit Q p.2 q)
  invFun r :=
    (Matrix.bitsEquiv Q fun k ↦ (pairToCrumb.symm (r k.rev)).1,
     Matrix.bitsEquiv Q fun k ↦ (pairToCrumb.symm (r k.rev)).2)
  left_inv p := by
    ext
    · change (Matrix.bitsEquiv Q fun k ↦
        (pairToCrumb.symm (pairToCrumb (qubitBit Q p.1 k.rev, qubitBit Q p.2 k.rev))).1).val =
        p.1.val
      simp only [Equiv.symm_apply_apply, qubitBit, Fin.rev_rev, Equiv.apply_symm_apply]
    · change (Matrix.bitsEquiv Q fun k ↦
        (pairToCrumb.symm (pairToCrumb (qubitBit Q p.1 k.rev, qubitBit Q p.2 k.rev))).2).val =
        p.2.val
      simp only [Equiv.symm_apply_apply, qubitBit, Fin.rev_rev, Equiv.apply_symm_apply]
  right_inv r := by
    ext q
    simp only [qubitBit, Equiv.symm_apply_apply, Fin.rev_rev, Prod.mk.eta, Equiv.apply_symm_apply]

theorem indexToCrumbEquiv_apply (Q : ℕ) (i j : Fin (2 ^ Q)) (q : Fin Q) :
    indexToCrumbEquiv Q (i, j) q = pairToCrumb (qubitBit Q i q, qubitBit Q j q) := by
  rfl

theorem indexToCrumbEquiv_apply_val (Q : ℕ) (i j : Fin (2 ^ Q)) (q : Fin Q) :
    (indexToCrumbEquiv Q (i, j) q : ℕ) = 2 * (qubitBit Q i q : ℕ) + (qubitBit Q j q : ℕ) :=
  pairToCrumb_val _ _

theorem indexToCrumbEquiv_symm_fst (Q : ℕ) (r : Fin Q → Fin 4) :
    ((indexToCrumbEquiv Q).symm r).1 =
      Matrix.bitsEquiv Q fun k ↦ (pairToCrumb.symm (r k.rev)).1 := by
  rfl

theorem indexToCrumbEquiv_symm_snd (Q : ℕ) (r : Fin Q → Fin 4) :
    ((indexToCrumbEquiv Q).symm r).2 =
      Matrix.bitsEquiv Q fun k ↦ (pairToCrumb.symm (r k.rev)).2 := by
  rfl

/-- Base-4 integer encoding of a crumb tuple `r : Fin Q → Fin 4`: `∑ q, r_q * 4^q` (Sec. 3.1,
L263). -/
def crumbToNat (Q : ℕ) (r : Fin Q → Fin 4) : ℕ :=
  ∑ q : Fin Q, (r q : ℕ) * 4 ^ q.val

theorem crumbToNat_eq (Q : ℕ) (r : Fin Q → Fin 4) :
    crumbToNat Q r = ∑ q : Fin Q, (r q : ℕ) * 4 ^ q.val := by
  rfl

/-- Interlaced `2Q`-bit integer encoding of a matrix index pair `(i, j)` (Sec. 3.1, L263). -/
def interlaceNat (Q : ℕ) (i j : Fin (2 ^ Q)) : ℕ :=
  crumbToNat Q (indexToCrumbEquiv Q (i, j))

theorem interlaceNat_eq (Q : ℕ) (i j : Fin (2 ^ Q)) :
    interlaceNat Q i j = crumbToNat Q (indexToCrumbEquiv Q (i, j)) := by
  rfl

/-! ### Section 2, Eqs. (3), (8), (4), (9), (10): Matrix-Unit and Pauli Tensor Bases -/

/-- The four single-qubit matrix units `τ₀, τ₁, τ₂, τ₃` (Sec. 2, Eq. 3):
`τ₀ = E₀₀, τ₁ = E₀₁, τ₂ = E₁₀, τ₃ = E₁₁`. -/
def tauMat (r : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ if (a, b) = pairToCrumb.symm r then 1 else 0

theorem tauMat_apply (r : Fin 4) (a b : Fin 2) :
    tauMat r a b = if (a, b) = pairToCrumb.symm r then 1 else 0 := by
  rfl

theorem tauMat_zero : tauMat 0 = !![1, 0; 0, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem tauMat_one : tauMat 1 = !![0, 1; 0, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem tauMat_two : tauMat 2 = !![0, 0; 1, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem tauMat_three : tauMat 3 = !![0, 0; 0, 1] := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

/-- Single-qubit Pauli basis `{I, σ_x, σ_y, σ_z}` constructed directly from `1` and
`TauCeti.pauli`. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => TauCeti.pauli ![1, 0, 0]
  | ⟨2, _⟩ => TauCeti.pauli ![0, 1, 0]
  | ⟨3, _⟩ => TauCeti.pauli ![0, 0, 1]

theorem pauliMat_zero : pauliMat 0 = !![1, 0; 0, 1] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliMat]

theorem pauliMat_one : pauliMat 1 = !![0, 1; 1, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliMat, TauCeti.pauli_apply]

theorem pauliMat_two : pauliMat 2 = !![0, -I; I, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliMat, TauCeti.pauli_apply]

theorem pauliMat_three : pauliMat 3 = !![1, 0; 0, -1] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [pauliMat, TauCeti.pauli_apply]

theorem pauliMat_isHermitian (r : Fin 4) : (pauliMat r).IsHermitian := by
  fin_cases r
  · exact isHermitian_one
  · exact TauCeti.isHermitian_pauli _
  · exact TauCeti.isHermitian_pauli _
  · exact TauCeti.isHermitian_pauli _

theorem pauliMat_mul_self (r : Fin 4) : pauliMat r * pauliMat r = 1 := by
  fin_cases r
  · simp [pauliMat]
  · simp [pauliMat, TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]
  · simp [pauliMat, TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]
  · simp [pauliMat, TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]

/-- Equivalence `Fin 2 ≃ Bool` (`0 ↦ false`, `1 ↦ true`) bridging `Fin 2` matrices with
`Cslib.Quantum` Pauli operators. -/
def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun x := x.val = 1
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl

/-- Bridge to `Cslib.Quantum.pauliX`: reindexing `pauliMat 1` to `Bool` yields `pauliX`. -/
theorem pauliMat_one_reindex_bool :
    (pauliMat 1).reindex finTwoEquivBool finTwoEquivBool = Cslib.Quantum.pauliX := by
  ext a b
  cases a <;> cases b <;> simp [pauliMat_one, finTwoEquivBool]

/-- Bridge to `Cslib.Quantum.pauliZ`: reindexing `pauliMat 3` to `Bool` yields `pauliZ`. -/
theorem pauliMat_three_reindex_bool :
    (pauliMat 3).reindex finTwoEquivBool finTwoEquivBool = Cslib.Quantum.pauliZ := by
  ext a b
  cases a <;> cases b <;> simp [pauliMat_three, finTwoEquivBool]

/-- The real sign-unit basis `{σ₀, σ₁, σ₂, σ₃}` defined in Eq. (8) of the paper:
`σ₀ = I`, `σ₁ = σ_x`, `σ₂ = -i σ_y = !![0, -1; 1, 0]`, `σ₃ = σ_z`. -/
def sigmaMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, -1; 1, 0]
  | ⟨3, _⟩ => !![1, 0; 0, -1]

/-- The repaired sign-unit basis `{σ̃₀, σ̃₁, σ̃₂, σ̃₃}` matching row 2 of `m` in Eq. (14):
`σ̃₀ = I`, `σ̃₁ = σ_x`, `σ̃₂ = +i σ_y = !![0, 1; -1, 0] = -σ₂`, `σ̃₃ = σ_z`. -/
def sigmaMatTilde : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, 1; -1, 0]
  | ⟨3, _⟩ => !![1, 0; 0, -1]

theorem sigmaMat_eq_pauliMat_mul :
    sigmaMat 0 = pauliMat 0 ∧
    sigmaMat 1 = pauliMat 1 ∧
    sigmaMat 2 = (-I) • pauliMat 2 ∧
    sigmaMat 3 = pauliMat 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact pauliMat_zero.symm
  · exact pauliMat_one.symm
  · ext a b; fin_cases a <;> fin_cases b <;> simp [sigmaMat, pauliMat_two]
  · exact pauliMat_three.symm

theorem sigmaMatTilde_eq_pauliMat_mul :
    sigmaMatTilde 0 = pauliMat 0 ∧
    sigmaMatTilde 1 = pauliMat 1 ∧
    sigmaMatTilde 2 = I • pauliMat 2 ∧
    sigmaMatTilde 3 = pauliMat 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact pauliMat_zero.symm
  · exact pauliMat_one.symm
  · ext a b; fin_cases a <;> fin_cases b <;> simp [sigmaMatTilde, pauliMat_two]
  · exact pauliMat_three.symm

/-- Number of qubits in `r : Fin Q → Fin 4` with `r_q = 2` (exponent in Eq. 10). -/
def yCount (Q : ℕ) (r : Fin Q → Fin 4) : ℕ :=
  (Finset.univ.filter fun q : Fin Q ↦ r q = 2).card

theorem yCount_eq (Q : ℕ) (r : Fin Q → Fin 4) :
    yCount Q r = (Finset.univ.filter fun q : Fin Q ↦ r q = 2).card := by
  rfl

/-- Phase factor `Θ_{r_Q} = i ^ (∑_q δ_{r_q, 2})` (Sec. 2, Eq. 10). -/
def phaseFactor (Q : ℕ) (r : Fin Q → Fin 4) : ℂ :=
  I ^ yCount Q r

theorem phaseFactor_eq (Q : ℕ) (r : Fin Q → Fin 4) :
    phaseFactor Q r = I ^ yCount Q r := by
  rfl

/-- Inverse phase factor `Θ_{r_Q}⁻¹ = (-i) ^ (∑_q δ_{r_q, 2})`. -/
def phaseFactorInv (Q : ℕ) (r : Fin Q → Fin 4) : ℂ :=
  (-I) ^ yCount Q r

theorem phaseFactorInv_eq (Q : ℕ) (r : Fin Q → Fin 4) :
    phaseFactorInv Q r = (-I) ^ yCount Q r := by
  rfl

theorem phaseFactor_mul_phaseFactorInv (Q : ℕ) (r : Fin Q → Fin 4) :
    phaseFactor Q r * phaseFactorInv Q r = 1 := by
  simp only [phaseFactor, phaseFactorInv, ← mul_pow]
  have h : I * (-I) = 1 := by simp
  rw [h, one_pow]

theorem phaseFactor_inv (Q : ℕ) (r : Fin Q → Fin 4) :
    (phaseFactor Q r)⁻¹ = phaseFactorInv Q r := by
  refine inv_eq_of_mul_eq_one_right (phaseFactor_mul_phaseFactorInv Q r)

theorem phaseFactorInv_eq_neg_one_pow_mul (Q : ℕ) (r : Fin Q → Fin 4) :
    phaseFactorInv Q r = (-1 : ℂ) ^ yCount Q r * phaseFactor Q r := by
  simp only [phaseFactor, phaseFactorInv, ← mul_pow, neg_one_mul]

/-- The `Q`-qubit matrix-unit tensor product basis element
`T_{r_Q} = τ_{r_{Q-1}} ⊗ τ_{r_{Q-2}} ⊗ ⋯ ⊗ τ_{r_0}` (Sec. 2, Eq. 4), built directly via
`Matrix.qubitTensor` from `PaperLib.LinearAlgebra.Matrix.WalshHadamard`. -/
def tauTensor (Q : ℕ) (r : Fin Q → Fin 4) : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ :=
  Matrix.qubitTensor Q fun k ↦ tauMat (r k.rev)

theorem tauTensor_eq_qubitTensor (Q : ℕ) (r : Fin Q → Fin 4) :
    tauTensor Q r = Matrix.qubitTensor Q fun k ↦ tauMat (r k.rev) := by
  rfl

/-- The `Q`-qubit Pauli tensor product basis element
`S_{r_Q} = P_{r_{Q-1}} ⊗ P_{r_{Q-2}} ⊗ ⋯ ⊗ P_{r_0}` (Sec. 2, Eq. 9), built directly via
`Matrix.qubitTensor` from `PaperLib.LinearAlgebra.Matrix.WalshHadamard`. -/
def pauliTensor (Q : ℕ) (r : Fin Q → Fin 4) : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ :=
  Matrix.qubitTensor Q fun k ↦ pauliMat (r k.rev)

theorem pauliTensor_eq_qubitTensor (Q : ℕ) (r : Fin Q → Fin 4) :
    pauliTensor Q r = Matrix.qubitTensor Q fun k ↦ pauliMat (r k.rev) := by
  rfl

/-- Eq. (9): `S_{r_Q} = Θ_{r_Q} • (σ_{r_{Q-1}} ⊗ ⋯ ⊗ σ_{r_0})`. -/
theorem pauliTensor_eq_phaseFactor_smul_sigma (Q : ℕ) (r : Fin Q → Fin 4) :
    pauliTensor Q r = phaseFactor Q r • Matrix.qubitTensor Q (fun k ↦ sigmaMat (r k.rev)) := by
  ext i j
  set ρ := (Matrix.bitsEquiv Q).symm i
  set σ := (Matrix.bitsEquiv Q).symm j
  have hi : i = Matrix.bitsEquiv Q ρ := (Equiv.apply_symm_apply _ _).symm
  have hj : j = Matrix.bitsEquiv Q σ := (Equiv.apply_symm_apply _ _).symm
  rw [hi, hj, pauliTensor, Matrix.smul_apply, smul_eq_mul,
    Matrix.qubitTensor_bitsEquiv_apply, Matrix.qubitTensor_bitsEquiv_apply]
  have hfac : ∀ k : Fin Q,
      pauliMat (r k.rev) (ρ k) (σ k) =
        (if r k.rev = 2 then I else 1) * sigmaMat (r k.rev) (ρ k) (σ k) := by
    intro k
    have h := sigmaMat_eq_pauliMat_mul
    rcases r k.rev with ⟨val, hval⟩
    interval_cases val
    · simp [h.1]
    · simp [h.2.1]
    · have h2 : sigmaMat 2 = (-I) • pauliMat 2 := h.2.2.1
      change pauliMat 2 (ρ k) (σ k) = I * sigmaMat 2 (ρ k) (σ k)
      rw [h2, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
      simp
    · simp [h.2.2.2]
  simp_rw [hfac, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp only [phaseFactor, yCount]
  congr 1
  refine Finset.card_bij (fun k _ ↦ k.rev) ?_ ?_ ?_
  · intro k hk; simpa using hk
  · intro k₁ _ k₂ _ h; exact Fin.rev_injective h
  · intro q hq
    refine ⟨q.rev, ?_, Fin.rev_rev q⟩
    simpa using hq

/-- Repaired Eq. (9): `S_{r_Q} = Θ_{r_Q}⁻¹ • (σ̃_{r_{Q-1}} ⊗ ⋯ ⊗ σ̃_{r_0})`. -/
theorem pauliTensor_eq_phaseFactorInv_smul_sigmaTilde (Q : ℕ) (r : Fin Q → Fin 4) :
    pauliTensor Q r =
      phaseFactorInv Q r • Matrix.qubitTensor Q (fun k ↦ sigmaMatTilde (r k.rev)) := by
  ext i j
  set ρ := (Matrix.bitsEquiv Q).symm i
  set σ := (Matrix.bitsEquiv Q).symm j
  have hi : i = Matrix.bitsEquiv Q ρ := (Equiv.apply_symm_apply _ _).symm
  have hj : j = Matrix.bitsEquiv Q σ := (Equiv.apply_symm_apply _ _).symm
  rw [hi, hj, pauliTensor, Matrix.smul_apply, smul_eq_mul,
    Matrix.qubitTensor_bitsEquiv_apply, Matrix.qubitTensor_bitsEquiv_apply]
  have hfac : ∀ k : Fin Q,
      pauliMat (r k.rev) (ρ k) (σ k) =
        (if r k.rev = 2 then -I else 1) * sigmaMatTilde (r k.rev) (ρ k) (σ k) := by
    intro k
    have h := sigmaMatTilde_eq_pauliMat_mul
    rcases r k.rev with ⟨val, hval⟩
    interval_cases val
    · simp [h.1]
    · simp [h.2.1]
    · have h2 : sigmaMatTilde 2 = I • pauliMat 2 := h.2.2.1
      change pauliMat 2 (ρ k) (σ k) = -I * sigmaMatTilde 2 (ρ k) (σ k)
      rw [h2, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
      simp
    · simp [h.2.2.2]
  simp_rw [hfac, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp only [phaseFactorInv, yCount]
  congr 1
  refine Finset.card_bij (fun k _ ↦ k.rev) ?_ ?_ ?_
  · intro k hk; simpa using hk
  · intro k₁ _ k₂ _ h; exact Fin.rev_injective h
  · intro q hq
    refine ⟨q.rev, ?_, Fin.rev_rev q⟩
    simpa using hq

/-- Bit-string equivalence `(Fin Q → Bool) ≃ Fin (2 ^ Q)` bridging `pauliTensor` with
`Cslib.Quantum.pauliString`. -/
def bitStringEquiv (Q : ℕ) : (Fin Q → Bool) ≃ Fin (2 ^ Q) :=
  (Equiv.piCongrRight fun _ ↦ finTwoEquivBool.symm).trans (Matrix.bitsEquiv Q)

/-- Exact bridge to `Cslib.Quantum.pauliString`: reindexing `pauliTensor Q r` to `Fin Q → Bool`
matches `Θ_{r_Q} • Cslib.Quantum.pauliString a b` where `a` selects qubits with `r_q ∈ {1, 2}`
(`X` or `Y`) and `b` selects qubits with `r_q ∈ {2, 3}` (`Y` or `Z`). -/
theorem pauliTensor_reindex_eq_cslib_pauliString (Q : ℕ) (r : Fin Q → Fin 4) :
    (pauliTensor Q r).reindex (bitStringEquiv Q).symm (bitStringEquiv Q).symm =
      phaseFactor Q r •
        Cslib.Quantum.pauliString
          (fun k : Fin Q ↦ decide (r k.rev = 1 ∨ r k.rev = 2))
          (fun k : Fin Q ↦ decide (r k.rev = 2 ∨ r k.rev = 3)) := by
  let a : Fin Q → Bool := fun k ↦ decide (r k.rev = 1 ∨ r k.rev = 2)
  let b : Fin Q → Bool := fun k ↦ decide (r k.rev = 2 ∨ r k.rev = 3)
  ext y z
  rw [reindex_apply, submatrix_apply, Equiv.symm_symm, Matrix.smul_apply, smul_eq_mul,
    Cslib.Quantum.pauliString_apply]
  change pauliTensor Q r (Matrix.bitsEquiv Q (fun k ↦ finTwoEquivBool.symm (y k)))
      (Matrix.bitsEquiv Q (fun k ↦ finTwoEquivBool.symm (z k))) = _
  rw [pauliTensor_eq_phaseFactor_smul_sigma, Matrix.smul_apply, smul_eq_mul,
    Matrix.qubitTensor_bitsEquiv_apply]
  congr 1
  have hsingle0 : ∀ (x : Fin 4) (u v : Bool),
      sigmaMat x (finTwoEquivBool.symm u) (finTwoEquivBool.symm v) =
        if v = u + decide (x = 1 ∨ x = 2) then
          (Cslib.BitString.signVal (decide (x = 2 ∨ x = 3) && v) : ℂ)
        else 0 := by
    intro x u v
    fin_cases x <;> cases u <;> cases v <;>
      simp [sigmaMat, finTwoEquivBool, Cslib.BitString.signVal] <;> rfl
  have hsingle : ∀ k : Fin Q,
      sigmaMat (r k.rev) (finTwoEquivBool.symm (y k)) (finTwoEquivBool.symm (z k)) =
        if z k = y k + a k then
          (Cslib.BitString.signVal (b k && z k) : ℂ)
        else 0 := fun k ↦ hsingle0 (r k.rev) (y k) (z k)
  simp_rw [hsingle]
  change (∏ k : Fin Q, if z k = y k + a k then (Cslib.BitString.signVal (b k && z k) : ℂ) else 0) =
    if z = y + a then (Cslib.BitString.signVal (b ⬝ᵥ z) : ℂ) else 0
  by_cases hzy : z = y + a
  · simp only [hzy, ↓reduceIte]
    have hk : ∀ k : Fin Q, (y + a) k = y k + a k := fun _ ↦ rfl
    simp_rw [hk, ite_true]
    have hdot : (Cslib.BitString.signVal (b ⬝ᵥ (y + a)) : ℂ) =
        ∏ k : Fin Q, (Cslib.BitString.signVal (b k && (y k + a k)) : ℂ) := by
      have hreal : Cslib.BitString.signVal (b ⬝ᵥ (y + a)) =
          ∏ k : Fin Q, Cslib.BitString.signVal (b k && (y k + a k)) := by
        simp only [dotProduct]
        have hmul : ∀ k : Fin Q, b k * (y + a) k = (b k && (y k + a k)) := fun _ ↦ rfl
        simp_rw [hmul]
        clear hmul
        induction (Finset.univ : Finset (Fin Q)) using Finset.cons_induction with
        | empty => simp [Cslib.BitString.signVal]
        | cons k s hk ih =>
          rw [Finset.sum_cons, Finset.prod_cons, ← ih]
          exact Cslib.BitString.signVal_xor _ _
      exact_mod_cast hreal
    rw [hdot]
  · simp only [hzy, ↓reduceIte]
    have hne : ∃ k : Fin Q, z k ≠ y k + a k := by
      by_contra hall
      push Not at hall
      exact hzy (funext hall)
    rcases hne with ⟨k₀, hk₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

/-! ### Section 2, Eqs. (13)–(18b) and Table 1: Transformation Matrix and Iterative Steps -/

/-- The `4 × 4` single-qubit transformation matrix `m` from Eq. (14). -/
def mMat : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 1;
     0, 1, 1, 0;
     0, 1, -1, 0;
     1, 0, 0, -1]

theorem mMat_eq :
    mMat = !![1, 0, 0, 1; 0, 1, 1, 0; 0, 1, -1, 0; 1, 0, 0, -1] := by
  rfl

/-- The exact single-qubit matrix `m_true` expressing Eq. (8)'s `{σ₀, σ₁, σ₂, σ₃}` (with
`σ₂ = -i σ_y = -τ₁ + τ₂`) in terms of `{τ₀, τ₁, τ₂, τ₃}`. Unlike `mMat`, `mMatTrue` satisfies
`mMatTrueᵀ * mMatTrue = 2 • 1` rather than `mMatTrue * mMatTrue = 2 • 1`. -/
def mMatTrue : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 1;
     0, 1, 1, 0;
     0, -1, 1, 0;
     1, 0, 0, -1]

theorem mMatTrue_eq :
    mMatTrue = !![1, 0, 0, 1; 0, 1, 1, 0; 0, -1, 1, 0; 1, 0, 0, -1] := by
  rfl

/-- Single-qubit basis expansion using `mMat` (Eq. 14): `σ̃_r = ∑_{r'} m_{r, r'} τ_{r'}`. -/
theorem sigmaMatTilde_eq_sum_mMat (r : Fin 4) :
    sigmaMatTilde r = ∑ r' : Fin 4, mMat r r' • tauMat r' := by
  ext a b
  rw [Matrix.sum_apply, Fin.sum_univ_four]
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases r <;> fin_cases a <;> fin_cases b <;>
    simp [sigmaMatTilde, mMat, tauMat_zero, tauMat_one, tauMat_two, tauMat_three]

/-- Single-qubit basis expansion using `mMatTrue`: `σ_r = ∑_{r'} (m_true)_{r, r'} τ_{r'}`. -/
theorem sigmaMat_eq_sum_mMatTrue (r : Fin 4) :
    sigmaMat r = ∑ r' : Fin 4, mMatTrue r r' • tauMat r' := by
  ext a b
  rw [Matrix.sum_apply, Fin.sum_univ_four]
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases r <;> fin_cases a <;> fin_cases b <;>
    simp [sigmaMat, mMatTrue, tauMat_zero, tauMat_one, tauMat_two, tauMat_three]

/-- The `4^Q × 4^Q` multi-qubit separable transformation matrix `M = ⨂_q m` (Sec. 2, Eq. 13). -/
def bigM (Q : ℕ) : Matrix (Fin Q → Fin 4) (Fin Q → Fin 4) ℂ :=
  Matrix.of fun r r' ↦ ∏ q : Fin Q, mMat (r q) (r' q)

theorem bigM_apply (Q : ℕ) (r r' : Fin Q → Fin 4) :
    bigM Q r r' = ∏ q : Fin Q, mMat (r q) (r' q) := by
  rfl

/-- Crumb-flip involution `r_Q ↦ r_Q*` at qubit `q` replacing `r_q` by `3 - r_q` and fixing all
other crumbs `q' ≠ q` (Sec. 2, Eq. 18b). -/
def flipCrumb {Q : ℕ} (q : Fin Q) (r : Fin Q → Fin 4) : Fin Q → Fin 4 :=
  Function.update r q (Fin.rev (r q))

theorem flipCrumb_apply_self {Q : ℕ} (q : Fin Q) (r : Fin Q → Fin 4) :
    flipCrumb q r q = Fin.rev (r q) := by
  simp [flipCrumb]

theorem flipCrumb_apply_ne {Q : ℕ} {q q' : Fin Q} (h : q' ≠ q) (r : Fin Q → Fin 4) :
    flipCrumb q r q' = r q' := by
  simp [flipCrumb, h]

theorem flipCrumb_val_self {Q : ℕ} (q : Fin Q) (r : Fin Q → Fin 4) :
    (flipCrumb q r q : ℕ) = 3 - (r q : ℕ) := by
  simp [flipCrumb]

theorem flipCrumb_involutive {Q : ℕ} (q : Fin Q) :
    Function.Involutive (flipCrumb q) := by
  intro r
  ext q'
  by_cases h : q' = q
  · subst h; simp [flipCrumb]
  · simp [flipCrumb, h]

theorem flipCrumb_ne_self {Q : ℕ} (q : Fin Q) (r : Fin Q → Fin 4) :
    flipCrumb q r ≠ r := by
  intro h
  have hq : (flipCrumb q r q : ℕ) = (r q : ℕ) := congrArg Fin.val (congr_fun h q)
  rw [flipCrumb_val_self] at hq
  omega

/-- Table 1 sign coefficient `θ_{r_q} ∈ {+1, -1}` (`+1` for `r_q ∈ {0, 1}`, `-1` for
`r_q ∈ {2, 3}`, i.e. `(-1)^{i_q}`). -/
def thetaSign (r : Fin 4) : ℂ :=
  if r.val < 2 then 1 else -1

theorem thetaSign_zero : thetaSign 0 = 1 := by rfl
theorem thetaSign_one : thetaSign 1 = 1 := by rfl
theorem thetaSign_two : thetaSign 2 = -1 := by rfl
theorem thetaSign_three : thetaSign 3 = -1 := by rfl

theorem thetaSign_eq_pow_fst (r : Fin 4) :
    thetaSign r = (-1 : ℂ) ^ (pairToCrumb.symm r).1.val := by
  fin_cases r <;> simp [thetaSign, pairToCrumb_symm_fst_val]

theorem thetaSign_flip (r : Fin 4) :
    thetaSign (Fin.rev r) = -thetaSign r := by
  fin_cases r <;> simp [thetaSign]

theorem flipCrumb_eq_update {Q : ℕ} (q : Fin Q) (r : Fin Q → Fin 4) :
    flipCrumb q r = Function.update r q (Fin.rev (r q)) := by
  rfl

/-- Single-qubit iterative coordinate update `c^{(q+1)}_{r} = θ_{r_q} c^{(q)}_{r} + c^{(q)}_{r*}`
(Sec. 2, Eq. 18 and Table 1, where `θ_{r_q*} = +1`). -/
def iterStep {Q : ℕ} (q : Fin Q) (c : (Fin Q → Fin 4) → ℂ) : (Fin Q → Fin 4) → ℂ :=
  fun r ↦ thetaSign (r q) * c r + c (flipCrumb q r)

theorem iterStep_apply {Q : ℕ} (q : Fin Q) (c : (Fin Q → Fin 4) → ℂ) (r : Fin Q → Fin 4) :
    iterStep q c r = thetaSign (r q) * c r + c (flipCrumb q r) := by
  rfl

/-- Iterated coordinate vector `c^{(k)}` obtained by applying `iterStep` sequentially for qubits
`0, 1, ..., k - 1` (Sec. 2, Eq. 17–18; Sec. 3.1, Step 5). -/
def iterCoord (Q : ℕ) : (k : ℕ) → k ≤ Q → ((Fin Q → Fin 4) → ℂ) → (Fin Q → Fin 4) → ℂ
  | 0, _, c0 => c0
  | k + 1, hk, c0 => iterStep ⟨k, hk⟩ (iterCoord Q k (Nat.le_of_succ_le hk) c0)

theorem iterCoord_zero (Q : ℕ) (c0 : (Fin Q → Fin 4) → ℂ) :
    iterCoord Q 0 (Nat.zero_le Q) c0 = c0 := by
  rfl

theorem iterCoord_succ (Q : ℕ) (k : ℕ) (hk : k + 1 ≤ Q) (c0 : (Fin Q → Fin 4) → ℂ) :
    iterCoord Q (k + 1) hk c0 =
      iterStep ⟨k, hk⟩ (iterCoord Q k (Nat.le_of_succ_le hk) c0) := by
  rfl

/-- Initial coordinate vector `c^{(0)}_{r_Q} = a_{i, j}` in the `{T_{r_Q}}` basis (Sec. 2,
Eq. 6). -/
def initCoord (Q : ℕ) (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ) : (Fin Q → Fin 4) → ℂ :=
  fun r ↦ A ((indexToCrumbEquiv Q).symm r).1 ((indexToCrumbEquiv Q).symm r).2

theorem initCoord_apply (Q : ℕ) (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ) (r : Fin Q → Fin 4) :
    initCoord Q A r = A ((indexToCrumbEquiv Q).symm r).1 ((indexToCrumbEquiv Q).symm r).2 := by
  rfl

/-- Repaired Pauli coordinates `c_{r_Q} = 2^{-Q} Θ_{r_Q} c^{(Q)}_{r_Q}` produced by the algorithm
(repaired Eq. 16 using `mMat` from Eq. 14; see `README.md` `## Formalization Notes`). -/
noncomputable def pauliCoord (Q : ℕ) (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ)
    (r : Fin Q → Fin 4) : ℂ :=
  ((2 : ℂ) ^ Q)⁻¹ * phaseFactor Q r * iterCoord Q Q le_rfl (initCoord Q A) r

theorem pauliCoord_apply (Q : ℕ) (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ) (r : Fin Q → Fin 4) :
    pauliCoord Q A r =
      ((2 : ℂ) ^ Q)⁻¹ * phaseFactor Q r * iterCoord Q Q le_rfl (initCoord Q A) r := by
  rfl

/-- Literal Eq. (16) Pauli coordinates `2^{-Q} Θ_{r_Q}⁻¹ c^{(Q)}_{r_Q}` using `mMat` from
Eq. (14) and `Θ⁻¹` from Eq. (10)/(16). Proved in `PauliTransform.lean` to recover `Aᵀ` rather than
`A` in general. -/
noncomputable def pauliCoordLiteral (Q : ℕ) (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ)
    (r : Fin Q → Fin 4) : ℂ :=
  ((2 : ℂ) ^ Q)⁻¹ * phaseFactorInv Q r * iterCoord Q Q le_rfl (initCoord Q A) r

theorem pauliCoordLiteral_apply (Q : ℕ) (A : Matrix (Fin (2 ^ Q)) (Fin (2 ^ Q)) ℂ)
    (r : Fin Q → Fin 4) :
    pauliCoordLiteral Q A r =
      ((2 : ℂ) ^ Q)⁻¹ * phaseFactorInv Q r * iterCoord Q Q le_rfl (initCoord Q A) r := by
  rfl

end Papers.arxiv_2011_08942
