module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hibbard, Kirsten Tuggle, Takashi
   Tanaka, "Point-Based Value Iteration and Approximately Optimal Dynamic Sensor Selection for
   Linear-Gaussian Processes", arXiv:2012.12842 (v1), https://arxiv.org/abs/2012.12842. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12842.Defs
public import Papers.arxiv_2012_12842.MeshQuantizer

import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Eight-Dimensional Block System for the Policy Suboptimality Counterexample

Structural matrices, block-diagonal Kalman covariance update formulas, and mesh quantizer
identities for the $8$-dimensional nilpotent linear-Gaussian counterexample on
`Fin 2 ⊕ (Fin 2 ⊕ Fin 4)` showing that non-monotonicity of $\Theta$ can cause the greedy
suboptimal policy $\pi'$ to violate $J^{\pi'}(P) \le \bar{J}^*(P)$ (`arXiv:2012.12842v1`,
Section V.D, Theorem 2).

## Main declarations

- `Papers.«arxiv-2012.12842».PolicyExIdx`, `Papers.«arxiv-2012.12842».policyExBlockMatrix`,
  `Papers.«arxiv-2012.12842».policyExFree0`, `Papers.«arxiv-2012.12842».policyExA`,
  `Papers.«arxiv-2012.12842».policyExW`, `Papers.«arxiv-2012.12842».policyExR0`,
  `Papers.«arxiv-2012.12842».policyExC`, `Papers.«arxiv-2012.12842».policyExV`.
- `Papers.«arxiv-2012.12842».policyExA_isSchurStable_and_contraction`,
  `Papers.«arxiv-2012.12842».policyExW_posDef`, `Papers.«arxiv-2012.12842».policyExV_posDef`,
  `Papers.«arxiv-2012.12842».policyEx_sensorInfo_univ`,
  `Papers.«arxiv-2012.12842».covUpdate_policyEx_free_block`,
  `Papers.«arxiv-2012.12842».quantizerTheta_policyExBlockMatrix`.

## Source correspondence

- `ACC_extended_version.tex` (`arXiv:2012.12842v1`), Section V.D, Theorem 2 (`\label{theo:policy}`,
  L794–838, specifically L831): algebraic kernel for `counterexample_theorem2_upper_bound`.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2012_12842

/-! ### Private block-matrix and small-dimension helpers -/

private lemma inv_diagonal_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, hd, Matrix.one_apply]

private lemma sensorInfoMatrix_univ {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : Matrix κ ι ℝ) {V Vinv : Matrix κ κ ℝ} (hV : V * Vinv = 1) :
    sensorInfoMatrix C V Finset.univ = Cᵀ * Vinv * C := by
  let e : (Finset.univ : Finset κ) ≃ κ := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hVinv : (noiseSubmatrix V (Finset.univ : Finset κ))⁻¹ = Vinv.submatrix e e := by
    refine Matrix.inv_eq_right_inv ?_; ext i j
    have hsum : (noiseSubmatrix V Finset.univ * Vinv.submatrix e e) i j =
        ∑ k : (Finset.univ : Finset κ), V (e i) (e k) * Vinv (e k) (e j) := by
      simp [noiseSubmatrix_def, Matrix.mul_apply, e]
    rw [hsum, Fintype.sum_equiv e _ (fun k ↦ V (e i) k * Vinv k (e j)) (fun _ ↦ rfl)]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.apply_eq_iff_eq] using
      congrFun (congrFun hV (e i)) (e j)
  rw [sensorInfoMatrix_def, hVinv]; ext i j
  simp only [sensorSubmatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, e]
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Equiv.sum_comp e]; rfl

private lemma sensorInfoMatrix_singleton {ι κ : Type*} [DecidableEq κ]
    (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ} (s₀ : κ) (hs₀ : V s₀ s₀ ≠ 0) :
    ∀ i j : ι, sensorInfoMatrix C V {s₀} i j = C s₀ i * (V s₀ s₀)⁻¹ * C s₀ j := by
  have : Unique ({s₀} : Finset κ) :=
    ⟨⟨⟨s₀, Finset.mem_singleton_self s₀⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx)⟩
  have hdef : ((default : ({s₀} : Finset κ)) : κ) = s₀ :=
    Finset.mem_singleton.mp (default : ({s₀} : Finset κ)).2
  have hVinv : (noiseSubmatrix V {s₀})⁻¹ = Matrix.of (fun _ _ ↦ (V s₀ s₀)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; ext x y
    simp only [noiseSubmatrix_def, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_unique,
      Matrix.of_apply, Matrix.one_apply, Subsingleton.elim x default, Subsingleton.elim y default,
      ↓reduceIte, hdef]
    exact mul_inv_cancel₀ hs₀
  intro i j; simp only [sensorInfoMatrix_def, hVinv, Matrix.mul_apply, Matrix.transpose_apply,
    sensorSubmatrix_apply, Fintype.sum_unique, Matrix.of_apply, hdef]

private lemma posSemidef_fin2_of_symm {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hdet : b ^ 2 ≤ a * d) :
    (Matrix.of ![![a, b], ![b, d]] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  (Matrix.posSemidef_fin_two_ofReal_iff a b d).mpr ⟨ha, hd, hdet⟩

private lemma posDef_fin2_of_symm {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (Matrix.of ![![a, b], ![b, d]] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  let δ : ℝ := min (a / 2) ((a * d - b ^ 2) / (2 * (a + d + 1)))
  have hd : 0 < d := by nlinarith [sq_nonneg b]
  have hδ : 0 < δ := lt_min (by positivity) (div_pos hdet (by positivity))
  have hsub : (Matrix.of ![![a, b], ![b, d]] -
      δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    have heq : Matrix.of ![![a, b], ![b, d]] - δ • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![a - δ, b], ![b, d - δ]] := by ext i j; fin_cases i <;> fin_cases j <;> simp
    have hδ1 : δ ≤ a / 2 := min_le_left _ _
    have hδ2 : δ * (2 * (a + d + 1)) ≤ a * d - b ^ 2 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    exact heq ▸ posSemidef_fin2_of_symm (by linarith) (by nlinarith) (by nlinarith [sq_nonneg δ])
  exact Matrix.posDef_of_posDef_of_posSemidef_sub (Matrix.PosDef.one.smul hδ) hsub

private lemma posSemidef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {P : Matrix m m ℝ} {Q : Matrix n n ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (Matrix.fromBlocks P 0 0 Q).PosSemidef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_, fun x ↦ ?_⟩
  · ext (i | i) (j | j)
    · simp only [Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁]
      exact (Matrix.isHermitian_iff_isSymm.mp hP.isHermitian).apply i j
    · simp
    · simp
    · simp only [Matrix.transpose_apply, Matrix.fromBlocks_apply₂₂]
      exact (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian).apply i j
  · have hq : star x ⬝ᵥ Matrix.fromBlocks P 0 0 Q *ᵥ x =
        (x ∘ Sum.inl) ⬝ᵥ P *ᵥ (x ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ Q *ᵥ (x ∘ Sum.inr) := by
      simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hq]; exact add_nonneg (by simpa using hP.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (by simpa using hQ.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {P : Matrix m m ℝ} {Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (Matrix.fromBlocks P 0 0 Q).PosDef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_fromBlocks_diag hP.posSemidef hQ.posSemidef).isHermitian, fun x hx ↦ ?_⟩
  have hq : star x ⬝ᵥ Matrix.fromBlocks P 0 0 Q *ᵥ x =
      (x ∘ Sum.inl) ⬝ᵥ P *ᵥ (x ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ Q *ᵥ (x ∘ Sum.inr) := by
    simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hq]
  rcases (by by_contra h; push Not at h; exact hx (funext fun i ↦ by
      cases i with | inl a => exact congrFun h.1 a | inr b => exact congrFun h.2 b) :
      x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0) with h1 | h2
  · exact add_pos_of_pos_of_nonneg (by simpa using hP.dotProduct_mulVec_pos h1)
      (by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
  · exact add_pos_of_nonneg_of_pos
      (by simpa using hP.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (by simpa using hQ.dotProduct_mulVec_pos h2)

private lemma inv_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (P : Matrix m m ℝ) (Q : Matrix n n ℝ)
    (hP : P * P⁻¹ = 1) (hQ : Q * Q⁻¹ = 1) :
    (Matrix.fromBlocks P 0 0 Q)⁻¹ = Matrix.fromBlocks P⁻¹ 0 0 Q⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [Matrix.fromBlocks_multiply]; simp [hP, hQ])

private def rowBlock {m n p : Type*} (X : Matrix m n ℝ) (Y : Matrix m p ℝ) :
    Matrix m (n ⊕ p) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (X i) (Y i) j

/-! ### Eight-dimensional block-diagonal system -/

/-- Index type `Fin 2 ⊕ (Fin 2 ⊕ Fin 4)` for the $8$-dimensional policy suboptimality
counterexample. -/
abbrev PolicyExIdx : Type := Fin 2 ⊕ (Fin 2 ⊕ Fin 4)

/-- Block-diagonal $8 \times 8$ real matrix on `PolicyExIdx` with $2 \times 2$ blocks `B0`, `B1`
and diagonal $4 \times 4$ block `Matrix.diagonal d`. -/
def policyExBlockMatrix (B0 B1 : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 4 → ℝ) :
    Matrix PolicyExIdx PolicyExIdx ℝ :=
  Matrix.fromBlocks B0 0 0 (Matrix.fromBlocks B1 0 0 (Matrix.diagonal d))

/-- Definitional presentation of `policyExBlockMatrix B0 B1 d`. -/
theorem policyExBlockMatrix_eq_fromBlocks (B0 B1 : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 4 → ℝ) :
    Matrix.fromBlocks B0 0 0 (Matrix.fromBlocks B1 0 0 (Matrix.diagonal d)) =
      policyExBlockMatrix B0 B1 d := by rfl

/-- Trace formula for `policyExBlockMatrix B0 B1 d`. -/
theorem trace_policyExBlockMatrix (B0 B1 : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 4 → ℝ) :
    (policyExBlockMatrix B0 B1 d).trace = B0.trace + B1.trace + ∑ k, d k := by
  simp only [policyExBlockMatrix, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq, add_assoc]

/-- Expanded trace formula for `policyExBlockMatrix` with explicit $2 \times 2$ entries. -/
theorem trace_policyExBlockMatrix_of (a b c u v w : ℝ) (d : Fin 4 → ℝ) :
    (policyExBlockMatrix (Matrix.of ![![a, b], ![b, c]])
        (Matrix.of ![![u, v], ![v, w]]) d).trace =
      (a + c) + (u + w) + (d 0 + d 1 + d 2 + d 3) := by
  rw [trace_policyExBlockMatrix, Matrix.trace_fin_two, Matrix.trace_fin_two, Fin.sum_univ_four]
  simp

private lemma policyExBlockMatrix_posSemidef {a b c u v w : ℝ} {d : Fin 4 → ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : b ^ 2 ≤ a * c) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (huw : v ^ 2 ≤ u * w) (hd : ∀ k, 0 ≤ d k) :
    (policyExBlockMatrix (Matrix.of ![![a, b], ![b, c]])
      (Matrix.of ![![u, v], ![v, w]]) d).PosSemidef :=
  posSemidef_fromBlocks_diag (posSemidef_fin2_of_symm ha hc hac)
    (posSemidef_fromBlocks_diag (posSemidef_fin2_of_symm hu hw huw) (Matrix.PosSemidef.diagonal hd))

/-- Membership of `policyExBlockMatrix` in `traceBoundedPSD PolicyExIdx (10 ^ 10)`. -/
theorem policyExBlockMatrix_mem_traceBoundedPSD {a b c u v w : ℝ} {d : Fin 4 → ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : b ^ 2 ≤ a * c) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (huw : v ^ 2 ≤ u * w) (hd : ∀ k, 0 ≤ d k)
    (htr : (a + c) + (u + w) + (d 0 + d 1 + d 2 + d 3) ≤ 10 ^ 10) :
    policyExBlockMatrix (Matrix.of ![![a, b], ![b, c]]) (Matrix.of ![![u, v], ![v, w]]) d ∈
      traceBoundedPSD PolicyExIdx (10 ^ 10) :=
  mem_traceBoundedPSD_iff.mpr ⟨policyExBlockMatrix_posSemidef ha hc hac hu hw huw hd,
    by rw [trace_policyExBlockMatrix_of]; exact htr⟩

private lemma policyExBlockMatrix_add (B0 B1 B0' B1' : Matrix (Fin 2) (Fin 2) ℝ)
    (d d' : Fin 4 → ℝ) :
    policyExBlockMatrix B0 B1 d + policyExBlockMatrix B0' B1' d' =
      policyExBlockMatrix (B0 + B0') (B1 + B1') (d + d') := by
  simp only [policyExBlockMatrix, Matrix.fromBlocks_add, add_zero, Matrix.diagonal_add]; rfl

private lemma inv_policyExBlockMatrix {B0 B1 : Matrix (Fin 2) (Fin 2) ℝ} {d : Fin 4 → ℝ}
    (hB0 : B0.PosDef) (hB1 : B1.PosDef) (hd : ∀ k, d k ≠ 0) :
    (policyExBlockMatrix B0 B1 d)⁻¹ = policyExBlockMatrix B0⁻¹ B1⁻¹ (fun k ↦ (d k)⁻¹) := by
  have h0 : B0 * B0⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B0 (Matrix.isUnit_iff_isUnit_det _ |>.mp hB0.isUnit)
  have h1 : B1 * B1⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B1 (Matrix.isUnit_iff_isUnit_det _ |>.mp hB1.isUnit)
  have hdiag : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) :=
    inv_diagonal_of_ne_zero hd
  have hdmul : Matrix.diagonal d * (Matrix.diagonal d)⁻¹ = 1 := by
    rw [hdiag, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, hd, Matrix.one_apply]
  have h23inv : (Matrix.fromBlocks B1 0 0 (Matrix.diagonal d))⁻¹ =
      Matrix.fromBlocks B1⁻¹ 0 0 (Matrix.diagonal (fun k ↦ (d k)⁻¹)) := by
    rw [inv_fromBlocks_diag B1 (Matrix.diagonal d) h1 hdmul, hdiag]
  have h23mul : Matrix.fromBlocks B1 0 0 (Matrix.diagonal d) *
      (Matrix.fromBlocks B1 0 0 (Matrix.diagonal d))⁻¹ = 1 := by
    rw [h23inv, Matrix.fromBlocks_multiply, ← hdiag]; simp [h1, hdmul]
  rw [policyExBlockMatrix, inv_fromBlocks_diag B0 _ h0 h23mul, h23inv]; rfl

/-- Quantizer identity on `policyExBlockMatrix`: `quantizerTheta 1` decouples across blocks with
an additive shift `6 • 1` on each $2 \times 2$ block and `8` on each diagonal coordinate. -/
theorem quantizerTheta_policyExBlockMatrix (B0 B1 : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 4 → ℝ) :
    quantizerTheta 1 (policyExBlockMatrix B0 B1 d) =
      policyExBlockMatrix (quantizerTheta 1 B0 + (6 : ℝ) • 1) (quantizerTheta 1 B1 + (6 : ℝ) • 1)
        (fun k ↦ (roundNearest (d k) : ℝ) + 8) := by
  ext (i | i | i) (j | j | j)
  · fin_cases i <;> fin_cases j <;> simp [policyExBlockMatrix, quantizerTheta_apply] <;> ring
  · simp [policyExBlockMatrix, quantizerTheta_apply]
  · simp [policyExBlockMatrix, quantizerTheta_apply]
  · simp [policyExBlockMatrix, quantizerTheta_apply]
  · fin_cases i <;> fin_cases j <;> simp [policyExBlockMatrix, quantizerTheta_apply] <;> ring
  · simp [policyExBlockMatrix, quantizerTheta_apply]
  · simp [policyExBlockMatrix, quantizerTheta_apply]
  · simp [policyExBlockMatrix, quantizerTheta_apply]
  · by_cases hij : i = j <;> simp [policyExBlockMatrix, quantizerTheta_apply, hij]

/-- Closed-form $2 \times 2$ Kalman update on the top-left block under the rank-$1$ free sensor
with diagonal prior `Matrix.diagonal ![m0, m1]`. -/
noncomputable def policyExFree0 (m0 m1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let den := 1 + 1000000000 * m1 + 1000 * m0
  Matrix.of ![![m0 * (1 + 1000000000 * m1) / den, 1000000 * m0 * m1 / den],
    ![1000000 * m0 * m1 / den, m1 * (1 + 1000 * m0) / den]]

/-- Entrywise formulas for `policyExFree0 m0 m1`. -/
theorem policyExFree0_apply_zero_zero (m0 m1 : ℝ) :
    policyExFree0 m0 m1 0 0 = m0 * (1 + 1000000000 * m1) / (1 + 1000000000 * m1 + 1000 * m0) := by
  simp [policyExFree0]

/-- Off-diagonal `(0, 1)` entry formula for `policyExFree0 m0 m1`. -/
theorem policyExFree0_apply_zero_one (m0 m1 : ℝ) :
    policyExFree0 m0 m1 0 1 = 1000000 * m0 * m1 / (1 + 1000000000 * m1 + 1000 * m0) := by
  simp [policyExFree0]

/-- Off-diagonal `(1, 0)` entry formula for `policyExFree0 m0 m1`. -/
theorem policyExFree0_apply_one_zero (m0 m1 : ℝ) :
    policyExFree0 m0 m1 1 0 = 1000000 * m0 * m1 / (1 + 1000000000 * m1 + 1000 * m0) := by
  simp [policyExFree0]

/-- Bottom-right entry formula for `policyExFree0 m0 m1`. -/
theorem policyExFree0_apply_one_one (m0 m1 : ℝ) :
    policyExFree0 m0 m1 1 1 = m1 * (1 + 1000 * m0) / (1 + 1000000000 * m1 + 1000 * m0) := by
  simp [policyExFree0]

/-- Nonnegativity of diagonal entries of `policyExFree0 m0 m1` when $m_0, m_1 \ge 0$. -/
theorem policyExFree0_diag_nonneg {m0 m1 : ℝ} (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) :
    0 ≤ policyExFree0 m0 m1 0 0 ∧ 0 ≤ policyExFree0 m0 m1 1 1 := by
  rw [policyExFree0_apply_zero_zero, policyExFree0_apply_one_one]
  constructor <;> positivity

private lemma inv_diag_add_Nfree0 {m0 m1 : ℝ} (hm0 : 0 < m0) (hm1 : 0 < m1) :
    ((Matrix.diagonal ![m0, m1])⁻¹ +
        Matrix.of ![![(1000 : ℝ), -1000000], ![-1000000, 1000000000]])⁻¹ =
      policyExFree0 m0 m1 := by
  have hden : 0 < 1 + 1000000000 * m1 + 1000 * m0 := by positivity
  rw [inv_diagonal_of_ne_zero (fun i ↦ by fin_cases i <;> simp [hm0.ne', hm1.ne'])]
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [policyExFree0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte] <;>
    (field_simp [hm0.ne', hm1.ne', hden.ne']; ring)

private noncomputable def exU0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![1 / 4, -1 / 4]]
private noncomputable def exV0 : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![0, 1 / 2, 0, 0], ![0, 0, 0, 0]]
private noncomputable def exA12 : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1 / 10, 0, 0, 0], ![1 / 10, 0, 0, 0]]
private noncomputable def exA22 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 0], ![0, 0, 1 / 2, 0], ![0, 0, 0, 1 / 2], ![0, 0, 0, 0]]
private noncomputable def exA11 : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks 0 exA12 0 exA22
private noncomputable def exW23 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 / 5, 23 / 50], ![23 / 50, 3 / 5]]

/-- Nilpotent $8 \times 8$ dynamics matrix `policyExA` ($A^4 = 0$,
$A^\top A \preceq \frac{1}{4} I_8$). -/
noncomputable def policyExA : Matrix PolicyExIdx PolicyExIdx ℝ :=
  Matrix.fromBlocks 0 (rowBlock exU0 exV0) 0 exA11

/-- Process noise covariance `policyExW` on `PolicyExIdx`. -/
noncomputable def policyExW : Matrix PolicyExIdx PolicyExIdx ℝ :=
  policyExBlockMatrix ((1 / 100 : ℝ) • 1) exW23 (fun _ ↦ 1 / 100)

/-- Free-sensor measurement row vector `[1, -1000, 0, ...]` on `PolicyExIdx`. -/
noncomputable def policyExR0 : PolicyExIdx → ℝ := Sum.elim ![1, -1000] 0

/-- Measurement matrix `policyExC` with one cheap rank-$1$ sensor and $8$ full-state sensors. -/
noncomputable def policyExC : Matrix (Fin 1 ⊕ PolicyExIdx) PolicyExIdx ℝ :=
  Matrix.of (Sum.elim (fun _ : Fin 1 ↦ policyExR0) (1 : Matrix PolicyExIdx PolicyExIdx ℝ))

/-- Diagonal measurement noise covariance `policyExV` on `Fin 1 ⊕ PolicyExIdx`. -/
noncomputable def policyExV : Matrix (Fin 1 ⊕ PolicyExIdx) (Fin 1 ⊕ PolicyExIdx) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (1 / 1000 : ℝ))
    (fun _ : PolicyExIdx ↦ (1 / 100 : ℝ)))

/-- Explicit block presentation equal to `policyExA`. -/
theorem policyExA_eq :
    Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (Matrix.of fun i ↦ Sum.elim ((Matrix.of ![![0, 0], ![1 / 4, -1 / 4]] :
        Matrix (Fin 2) (Fin 2) ℝ) i) ((Matrix.of ![![0, 1 / 2, 0, 0], ![0, 0, 0, 0]] :
        Matrix (Fin 2) (Fin 4) ℝ) i))
      0 (Matrix.fromBlocks 0 (Matrix.of ![![1 / 10, 0, 0, 0], ![1 / 10, 0, 0, 0]]) 0
        (Matrix.of ![![0, 0, 0, 0], ![0, 0, 1 / 2, 0], ![0, 0, 0, 1 / 2], ![0, 0, 0, 0]])) =
      policyExA := by
  ext (i | i) (j | j) <;> rfl

/-- Explicit block presentation equal to `policyExW`. -/
theorem policyExW_eq :
    (Matrix.fromBlocks ((1 / 100 : ℝ) • 1) 0 0
      (Matrix.fromBlocks (Matrix.of ![![2 / 5, 23 / 50], ![23 / 50, 3 / 5]]) 0 0
        ((1 / 100 : ℝ) • 1)) : Matrix PolicyExIdx PolicyExIdx ℝ) = policyExW := by
  ext (i | i | i) (j | j | j) <;> simp [policyExW, exW23, policyExBlockMatrix, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Explicit matrix presentation equal to `policyExC`. -/
theorem policyExC_eq :
    (Matrix.of (Sum.elim (fun _ : Fin 1 ↦ (Sum.elim ![1, -1000] 0 : PolicyExIdx → ℝ))
      (1 : Matrix PolicyExIdx PolicyExIdx ℝ))) = policyExC := by
  ext i j; rfl

/-- Explicit diagonal matrix equal to `policyExV`. -/
theorem policyExV_eq :
    (Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (1 / 1000 : ℝ))
      (fun _ : PolicyExIdx ↦ (1 / 100 : ℝ)))) = policyExV := by
  ext i j; rfl

/-- Exact trace of `policyExW` (`53 / 50`). -/
theorem policyExW_trace : policyExW.trace = 53 / 50 := by
  rw [policyExW, trace_policyExBlockMatrix, Matrix.trace_fin_two]; simp [exW23]; norm_num

/-- Positive definiteness of `policyExW`. -/
theorem policyExW_posDef : policyExW.PosDef :=
  posDef_fromBlocks_diag (Matrix.PosDef.one.smul (by norm_num))
    (posDef_fromBlocks_diag (posDef_fin2_of_symm (by norm_num) (by norm_num))
      (Matrix.PosDef.diagonal fun _ ↦ by norm_num))

/-- Positive definiteness of `policyExV`. -/
theorem policyExV_posDef : policyExV.PosDef :=
  Matrix.PosDef.diagonal fun s ↦ by rcases s with _ | _ <;> norm_num

/-- Nilpotency ($A^4 = 0$, hence Schur stability) and strict $2$-norm contraction
$A^\top A \preceq \frac{1}{4} I_8$ for `policyExA`. -/
theorem policyExA_isSchurStable_and_contraction :
    policyExA.IsSchurStable ∧
      ((1 / 4 : ℝ) • (1 : Matrix PolicyExIdx PolicyExIdx ℝ) -
        policyExAᵀ * policyExA).PosSemidef := by
  have h12_22 : exA12 * exA22 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [exA12, exA22, Matrix.mul_apply, Fin.sum_univ_four]
  have h22_3 : exA22 * (exA22 * exA22) = 0 := by
    have h2 : exA22 * exA22 =
        Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 1 / 4], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [exA22, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num
    rw [h2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [exA22, Matrix.mul_apply, Fin.sum_univ_four]
  have h11_3 : exA11 * (exA11 * exA11) = 0 := by
    have h11_2 : exA11 * exA11 = Matrix.fromBlocks 0 0 0 (exA22 * exA22) := by
      rw [exA11, Matrix.fromBlocks_multiply]; simp [h12_22]
    rw [h11_2, exA11, Matrix.fromBlocks_multiply]; simp [← Matrix.mul_assoc, h12_22, h22_3]
  have hschur : policyExA.IsSchurStable := by
    refine IsNilpotent.isSchurStable ⟨4, ?_⟩
    have h2 : policyExA * policyExA =
        Matrix.fromBlocks 0 (rowBlock exU0 exV0 * exA11) 0 (exA11 * exA11) := by
      rw [policyExA, Matrix.fromBlocks_multiply]; simp
    calc policyExA ^ 4 = (policyExA * policyExA) * (policyExA * policyExA) := by
          simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
      _ = Matrix.fromBlocks 0 (rowBlock exU0 exV0 * (exA11 * (exA11 * exA11))) 0
            (exA11 * (exA11 * (exA11 * exA11))) := by
          rw [h2, Matrix.fromBlocks_multiply]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [h11_3, Matrix.mul_zero, Matrix.mul_zero]; ext (i | i) (j | j) <;> simp
  have hAtA : ((1 / 4 : ℝ) • (1 : Matrix PolicyExIdx PolicyExIdx ℝ) -
      policyExAᵀ * policyExA).PosSemidef := by
    have hAtr : policyExAᵀ = Matrix.fromBlocks 0 0 (rowBlock exU0 exV0)ᵀ exA11ᵀ := by
      ext (i | i) (j | j) <;> rfl
    have h11tr : exA11ᵀ = Matrix.fromBlocks 0 0 exA12ᵀ exA22ᵀ := by ext (i | i) (j | j) <;> rfl
    have hU0V0 : exU0ᵀ * exV0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [exU0, exV0, Matrix.mul_apply]
    have hV0U0 : exV0ᵀ * exU0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [exU0, exV0, Matrix.mul_apply]
    have hVAA : exV0ᵀ * exV0 + (exA12ᵀ * exA12 + exA22ᵀ * exA22) =
        Matrix.diagonal ![1 / 50, 1 / 4, 1 / 4, 1 / 4] := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;> simp [exV0, exA12, exA22] <;> norm_num
    have h11t11 : exA11ᵀ * exA11 = Matrix.fromBlocks 0 0 0 (exA12ᵀ * exA12 + exA22ᵀ * exA22) := by
      rw [h11tr, exA11, Matrix.fromBlocks_multiply]; simp
    have hU02 : exU0ᵀ * exU0 = Matrix.of ![![1 / 16, -1 / 16], ![-1 / 16, 1 / 16]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [exU0, Matrix.mul_apply] <;> norm_num
    have hAtA_eq : policyExAᵀ * policyExA =
        policyExBlockMatrix 0 (exU0ᵀ * exU0) ![1 / 50, 1 / 4, 1 / 4, 1 / 4] := by
      have hrb : (rowBlock exU0 exV0)ᵀ * rowBlock exU0 exV0 =
          Matrix.fromBlocks (exU0ᵀ * exU0) (exU0ᵀ * exV0) (exV0ᵀ * exU0) (exV0ᵀ * exV0) := by
        ext (i | i) (j | j) <;> simp [rowBlock, Matrix.mul_apply, Function.swap]
      rw [hAtr, policyExA, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, hrb, hU0V0, hV0U0, h11t11,
        Matrix.fromBlocks_add, hVAA, policyExBlockMatrix]
    have hsub : (1 / 4 : ℝ) • (1 : Matrix PolicyExIdx PolicyExIdx ℝ) - policyExAᵀ * policyExA =
        policyExBlockMatrix ((1 / 4 : ℝ) • 1) (Matrix.of ![![3 / 16, 1 / 16], ![1 / 16, 3 / 16]])
          ![23 / 100, 0, 0, 0] := by
      rw [hAtA_eq, hU02]
      ext (i | i | i) (j | j | j)
      · fin_cases i <;> fin_cases j <;> simp [policyExBlockMatrix]
      · simp [policyExBlockMatrix]
      · simp [policyExBlockMatrix]
      · simp [policyExBlockMatrix]
      · fin_cases i <;> fin_cases j <;> simp [policyExBlockMatrix] <;> norm_num
      · simp [policyExBlockMatrix]
      · simp [policyExBlockMatrix]
      · simp [policyExBlockMatrix]
      · by_cases hij : i = j
        · subst hij; fin_cases i <;> simp [policyExBlockMatrix]; norm_num
        · simp [policyExBlockMatrix, hij]
    rw [hsub, policyExBlockMatrix]
    exact posSemidef_fromBlocks_diag (Matrix.PosSemidef.one.smul (by norm_num))
      (posSemidef_fromBlocks_diag
        (posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num))
        (Matrix.PosSemidef.diagonal fun k ↦ by fin_cases k <;> norm_num))
  exact ⟨hschur, hAtA⟩

private lemma policyExA_prior_blk (B0 B1 : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 4 → ℝ) :
    policyExA * policyExBlockMatrix B0 B1 d * policyExAᵀ + policyExW =
      policyExBlockMatrix
        (Matrix.diagonal ![(1 / 4 : ℝ) * d 1 + 1 / 100,
          (1 / 16 : ℝ) * (B1 0 0 - B1 0 1 - B1 1 0 + B1 1 1) + 1 / 100])
        (Matrix.of ![![(1 / 100 : ℝ) * d 0 + 2 / 5, (1 / 100 : ℝ) * d 0 + 23 / 50],
          ![(1 / 100 : ℝ) * d 0 + 23 / 50, (1 / 100 : ℝ) * d 0 + 3 / 5]])
        ![1 / 100, (1 / 4 : ℝ) * d 2 + 1 / 100, (1 / 4 : ℝ) * d 3 + 1 / 100, 1 / 100] := by
  let B23 := Matrix.fromBlocks B1 0 0 (Matrix.diagonal d)
  have hAtr : policyExAᵀ = Matrix.fromBlocks 0 0 (rowBlock exU0 exV0)ᵀ exA11ᵀ := by
    ext (i | i) (j | j) <;> rfl
  have h11tr : exA11ᵀ = Matrix.fromBlocks 0 0 exA12ᵀ exA22ᵀ := by ext (i | i) (j | j) <;> rfl
  have hrb_diag : ∀ (X : Matrix (Fin 2) (Fin 2) ℝ) (Y : Matrix (Fin 2) (Fin 4) ℝ),
      rowBlock X Y * B23 = rowBlock (X * B1) (Y * Matrix.diagonal d) := fun X Y ↦ by
    ext i (j | j) <;> simp [B23, rowBlock, Matrix.mul_apply, Fintype.sum_sum_type]
  have hAPA : policyExA * policyExBlockMatrix B0 B1 d * policyExAᵀ =
      Matrix.fromBlocks (rowBlock exU0 exV0 * B23 * (rowBlock exU0 exV0)ᵀ)
        (rowBlock exU0 exV0 * B23 * exA11ᵀ) (exA11 * B23 * (rowBlock exU0 exV0)ᵀ)
        (exA11 * B23 * exA11ᵀ) := by
    rw [show policyExA * policyExBlockMatrix B0 B1 d =
        Matrix.fromBlocks 0 (rowBlock exU0 exV0 * B23) 0 (exA11 * B23)
      from by rw [policyExA, policyExBlockMatrix, Matrix.fromBlocks_multiply]; simp [B23], hAtr,
      Matrix.fromBlocks_multiply]; simp [B23]
  have h00 : rowBlock exU0 exV0 * B23 * (rowBlock exU0 exV0)ᵀ =
      Matrix.diagonal ![(1 / 4 : ℝ) * d 1,
        (1 / 16 : ℝ) * (B1 0 0 - B1 0 1 - B1 1 0 + B1 1 1)] := by
    rw [hrb_diag, show ∀ (X U : Matrix (Fin 2) (Fin 2) ℝ) (Y V : Matrix (Fin 2) (Fin 4) ℝ),
      rowBlock X Y * (rowBlock U V)ᵀ = X * Uᵀ + Y * Vᵀ from fun X U Y V ↦ by
        ext i j; simp [rowBlock, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]]
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [exU0, exV0] <;> ring
  have hzV12 : exV0 * Matrix.diagonal d * exA12ᵀ = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [exV0, exA12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  have hzV22 : exV0 * Matrix.diagonal d * exA22ᵀ = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [exV0, exA22, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  have h01 : rowBlock exU0 exV0 * B23 * exA11ᵀ = 0 := by
    rw [hrb_diag, h11tr, show ∀ (X : Matrix (Fin 2) (Fin 2) ℝ) (Y : Matrix (Fin 2) (Fin 4) ℝ)
      (R : Matrix (Fin 4) (Fin 2) ℝ) (S : Matrix (Fin 4) (Fin 4) ℝ),
      rowBlock X Y * Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (0 : Matrix (Fin 2) (Fin 4) ℝ) R S = rowBlock (Y * R) (Y * S) from fun X Y R S ↦ by
      ext i (j | j) <;> simp [rowBlock, Matrix.mul_apply, Fintype.sum_sum_type]]
    ext i (j | j) <;> simp [rowBlock, hzV12, hzV22]
  have h10 : exA11 * B23 * (rowBlock exU0 exV0)ᵀ = 0 := by
    have hz12V : exA12 * Matrix.diagonal d * exV0ᵀ = 0 := by
      rw [← Matrix.transpose_eq_zero, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, ← Matrix.mul_assoc, hzV12]
    have hz22V : exA22 * Matrix.diagonal d * exV0ᵀ = 0 := by
      rw [← Matrix.transpose_eq_zero, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, ← Matrix.mul_assoc, hzV22]
    rw [exA11, Matrix.fromBlocks_multiply]; simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add]
    ext (i | i) j <;> simp only [rowBlock, Matrix.mul_apply, Matrix.of_apply,
      Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Fintype.sum_sum_type, Matrix.zero_apply]
    · have := congrFun (congrFun hz12V i) j
      simpa [Matrix.mul_apply, Matrix.mul_assoc] using this
    · have := congrFun (congrFun hz22V i) j
      simpa [Matrix.mul_apply, Matrix.mul_assoc] using this
  have h11 : exA11 * B23 * exA11ᵀ =
      Matrix.fromBlocks (Matrix.of ![![(1 / 100 : ℝ) * d 0, (1 / 100 : ℝ) * d 0],
        ![(1 / 100 : ℝ) * d 0, (1 / 100 : ℝ) * d 0]]) 0 0
        (Matrix.diagonal ![0, (1 / 4 : ℝ) * d 2, (1 / 4 : ℝ) * d 3, 0]) := by
    have h1 : exA11 * B23 = Matrix.fromBlocks 0 (exA12 * Matrix.diagonal d)
        0 (exA22 * Matrix.diagonal d) := by rw [exA11, Matrix.fromBlocks_multiply]; simp
    have hz1 : exA12 * Matrix.diagonal d * exA22ᵀ = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [exA12, exA22, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    have hz2 : exA22 * Matrix.diagonal d * exA12ᵀ = 0 := by
      rw [← Matrix.transpose_eq_zero, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, ← Matrix.mul_assoc, hz1]
    have h12d : exA12 * Matrix.diagonal d * exA12ᵀ =
        Matrix.of ![![(1 / 100 : ℝ) * d 0, (1 / 100 : ℝ) * d 0],
          ![(1 / 100 : ℝ) * d 0, (1 / 100 : ℝ) * d 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [exA12, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]; ring)
    have h22d : exA22 * Matrix.diagonal d * exA22ᵀ =
        Matrix.diagonal ![0, (1 / 4 : ℝ) * d 2, (1 / 4 : ℝ) * d 3, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [exA22, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      all_goals ring
    rw [h1, h11tr, Matrix.fromBlocks_multiply]; simp [hz1, hz2, h12d, h22d]
  rw [hAPA, h00, h01, h10, h11]; simp only [policyExBlockMatrix, policyExW, Matrix.fromBlocks_add,
    add_zero]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · congr 1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [exW23]
    · ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma policyEx_sensorInfo_free :
    sensorInfoMatrix policyExC policyExV {Sum.inl 0} =
      policyExBlockMatrix (Matrix.of ![![1000, -1000000], ![-1000000, 1000000000]]) 0 0 := by
  have h0 : policyExC (Sum.inl 0) = policyExR0 := rfl
  have hv : policyExV (Sum.inl 0) (Sum.inl 0) = (1 / 1000 : ℝ) := by
    change Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (1 / 1000 : ℝ)) _)
      (Sum.inl 0) (Sum.inl 0) = 1 / 1000
    simp
  ext i j; rw [sensorInfoMatrix_singleton policyExC (Sum.inl 0) (by rw [hv]; norm_num), h0, hv]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [policyExR0,
    policyExBlockMatrix]
  · fin_cases i <;> fin_cases j <;> simp <;> norm_num
  all_goals simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

/-- Exact information matrix of the expensive all-sensor subset `Finset.univ`:
$1000 r_0 r_0^\top + 100 I_8$. -/
theorem policyEx_sensorInfo_univ :
    sensorInfoMatrix policyExC policyExV Finset.univ =
      (1000 : ℝ) • Matrix.vecMulVec policyExR0 policyExR0 + (100 : ℝ) • 1 := by
  let Vinv : Matrix (Fin 1 ⊕ PolicyExIdx) (Fin 1 ⊕ PolicyExIdx) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (1000 : ℝ))
      (fun _ : PolicyExIdx ↦ (100 : ℝ)))
  have hVmul : policyExV * Vinv = 1 := by
    rw [policyExV, Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; rcases i with _ | _ <;> simp
    · simp [hij]
  rw [sensorInfoMatrix_univ policyExC hVmul]; ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have h1 : ∀ y : Fin 1 ⊕ PolicyExIdx,
      (policyExCᵀ * Vinv) i y = Sum.elim (fun _ : Fin 1 ↦ 1000 * policyExR0 i)
        (fun x : PolicyExIdx ↦ if x = i then (100 : ℝ) else 0) y := by
    rintro (y | y)
    · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
      have hsum : ∑ x : PolicyExIdx, policyExCᵀ i (Sum.inr x) * Vinv (Sum.inr x) (Sum.inl y) =
          0 := Finset.sum_eq_zero fun x _ ↦ by
        have : Vinv (Sum.inr x) (Sum.inl y) = 0 := by
          change Matrix.diagonal _ (Sum.inr x) (Sum.inl y) = 0; simp
        rw [this, mul_zero]
      have h00 : Vinv (Sum.inl 0) (Sum.inl y) = 1000 := by rw [Subsingleton.elim y 0]; rfl
      rw [hsum, add_zero, h00, Matrix.transpose_apply,
        show policyExC (Sum.inl 0) i = policyExR0 i from rfl]
      simp [mul_comm]
    · rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
      have hz0 : policyExCᵀ i (Sum.inl 0) * Vinv (Sum.inl 0) (Sum.inr y) = 0 := by
        have : Vinv (Sum.inl 0) (Sum.inr y) = 0 := by
          change Matrix.diagonal _ (Sum.inl 0) (Sum.inr y) = 0; simp
        rw [this, mul_zero]
      have hdiag : ∀ x : PolicyExIdx,
          Vinv (Sum.inr x) (Sum.inr y) = if x = y then 100 else 0 := fun x ↦ by
        change Matrix.diagonal (Sum.elim _ (fun _ : PolicyExIdx ↦ (100 : ℝ)))
          (Sum.inr x) (Sum.inr y) = _
        by_cases hxy : x = y <;> simp [hxy]
      rw [hz0, zero_add]
      have hsum : ∑ x : PolicyExIdx, policyExCᵀ i (Sum.inr x) * Vinv (Sum.inr x) (Sum.inr y) =
          if y = i then (100 : ℝ) else 0 := by
        rw [Finset.sum_eq_single y (fun b _ hby ↦ by simp [hdiag b, hby])
          (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
        rw [hdiag y, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Matrix.transpose_apply,
          show policyExC (Sum.inr y) i = (1 : Matrix PolicyExIdx PolicyExIdx ℝ) y i from rfl]
        by_cases hyi : y = i <;> simp [Matrix.one_apply, hyi]
      rw [hsum]; rfl
  simp_rw [h1, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr]
  have h2 : ∑ x : PolicyExIdx, (if x = i then (100 : ℝ) else 0) * policyExC (Sum.inr x) j =
      if i = j then 100 else 0 := by
    rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      show policyExC (Sum.inr i) j = (1 : Matrix PolicyExIdx PolicyExIdx ℝ) i j from rfl]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h2, show policyExC (Sum.inl 0) j = policyExR0 j from rfl]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- Exact block-diagonal covariance update formula for the cheap free sensor `{Sum.inl 0}`
evaluated at any `policyExBlockMatrix B0 B1 d` with $B_1 \succeq 0$ and $d \ge 0$. -/
theorem covUpdate_policyEx_free_block (B0 B1 : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 4 → ℝ)
    (hB1 : B1.PosSemidef) (hd : ∀ k, 0 ≤ d k) :
    covUpdate policyExA policyExW policyExC policyExV (policyExBlockMatrix B0 B1 d) {Sum.inl 0} =
      policyExBlockMatrix
        (policyExFree0 ((1 / 4 : ℝ) * d 1 + 1 / 100)
          ((1 / 16 : ℝ) * (B1 0 0 - B1 0 1 - B1 1 0 + B1 1 1) + 1 / 100))
        (Matrix.of ![![(1 / 100 : ℝ) * d 0 + 2 / 5, (1 / 100 : ℝ) * d 0 + 23 / 50],
          ![(1 / 100 : ℝ) * d 0 + 23 / 50, (1 / 100 : ℝ) * d 0 + 3 / 5]])
        ![1 / 100, (1 / 4 : ℝ) * d 2 + 1 / 100, (1 / 4 : ℝ) * d 3 + 1 / 100, 1 / 100] := by
  set m0 : ℝ := (1 / 4 : ℝ) * d 1 + 1 / 100
  set m1 : ℝ := (1 / 16 : ℝ) * (B1 0 0 - B1 0 1 - B1 1 0 + B1 1 1) + 1 / 100
  set M1 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(1 / 100 : ℝ) * d 0 + 2 / 5, (1 / 100 : ℝ) * d 0 + 23 / 50],
      ![(1 / 100 : ℝ) * d 0 + 23 / 50, (1 / 100 : ℝ) * d 0 + 3 / 5]]
  set Md : Fin 4 → ℝ :=
    ![1 / 100, (1 / 4 : ℝ) * d 2 + 1 / 100, (1 / 4 : ℝ) * d 3 + 1 / 100, 1 / 100]
  have hquad : 0 ≤ B1 0 0 - B1 0 1 - B1 1 0 + B1 1 1 := by
    have h := hB1.dotProduct_mulVec_nonneg ![1, -1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h; linarith
  have hm0 : 0 < m0 := by have := hd 1; positivity
  have hm1 : 0 < m1 := by positivity
  have hM0_pd : (Matrix.diagonal ![m0, m1]).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> assumption
  have hM1_pd : M1.PosDef := posDef_fin2_of_symm (by have := hd 0; positivity)
    (by have := hd 0; nlinarith)
  have hMd_pos : ∀ k, 0 < Md k := fun k ↦ by fin_cases k <;> simp [Md] <;> linarith [hd 2, hd 3]
  have hF0_pd : ((Matrix.diagonal ![m0, m1])⁻¹ +
      Matrix.of ![![(1000 : ℝ), -1000000], ![-1000000, 1000000000]]).PosDef :=
    hM0_pd.inv.add_posSemidef (posSemidef_fin2_of_symm (by norm_num) (by norm_num) (by norm_num))
  rw [covUpdate_def, policyExA_prior_blk B0 B1 d,
    inv_policyExBlockMatrix hM0_pd hM1_pd (fun k ↦ (hMd_pos k).ne'), policyEx_sensorInfo_free,
    policyExBlockMatrix_add, add_zero, add_zero,
    inv_policyExBlockMatrix hF0_pd hM1_pd.inv (fun k ↦ inv_ne_zero (hMd_pos k).ne'),
    inv_diag_add_Nfree0 hm0 hm1,
    Matrix.nonsing_inv_nonsing_inv M1 (Matrix.isUnit_iff_isUnit_det _ |>.mp hM1_pd.isUnit)]
  ext (i | i | i) (j | j | j) <;> simp [policyExBlockMatrix]

end Papers.arxiv_2012_12842
