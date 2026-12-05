module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: April Sagan, John E. Mitchell, "Low-Rank
   Factorization for Rank Minimization with Nonconvex Regularizers", arXiv:2006.07702,
   https://arxiv.org/abs/2006.07702. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.NuclearNorm
public import Papers.arxiv_2006_07702.BiconvexEquivalence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Low-Rank Burer--Monteiro Factorization and Nonsymmetric Block Dilation

Low-rank Burer--Monteiro reformulations of the biconvex SDP (`\label{eqn:BM_Wn}` and
`\label{eqn:BM_Wr}`), spectral equivalence of $P P^\top$ and $P^\top P$, Proposition 2
(SVD-aligned dual matrices, Assumption 3 uniqueness, global minimization equivalence, and
first-order descent-direction correspondence), and Section 2.2 nonsymmetric block dilation and
nuclear-norm specialization (`\label{eqn:genAltMin}`) for `arXiv:2006.07702`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2006_07702.mul_transpose_eq_svd_conj`,
  `Papers.arxiv_2006_07702.transpose_mul_eq_svd_conj`,
  `Papers.arxiv_2006_07702.spectralSum_mul_transpose_eq_transpose_mul`: SVD spectral bridge
  identifying the nonzero eigenvalues and zero-preserving spectral sums of $P P^\top$ and
  $P^\top P$.
* `Papers.arxiv_2006_07702.svdDualFull`, `Papers.arxiv_2006_07702.svdDualReduced`,
  `Papers.arxiv_2006_07702.svdDual_structure_and_optimality`,
  `Papers.arxiv_2006_07702.eq_conj_diagonal_of_spectralSuperdiff_of_diff`,
  `Papers.arxiv_2006_07702.eq_svdDual_of_isMinOn_of_isDiffConcaveRegularizer`,
  `Papers.arxiv_2006_07702.isMinOn_bmFullObj_iff_isMinOn_bmReducedObj`,
  `Papers.arxiv_2006_07702.svdSubspaceMap_identities`,
  `Papers.arxiv_2006_07702.descent_direction_bmFullObj_iff_bmReducedObj`: Proposition 2 in full
  generality.
* `Papers.arxiv_2006_07702.stackedFactor_mul_transpose`,
  `Papers.arxiv_2006_07702.transpose_mul_stackedFactor`,
  `Papers.arxiv_2006_07702.exists_blockPSDMatrix_rank_eq`,
  `Papers.arxiv_2006_07702.bmReducedObj_stackedFactor_eq_rectFactorObj`,
  `Papers.arxiv_2006_07702.nuclearNorm_rectFactor_eq`: Section 2.2 nonsymmetric block dilation,
  stacked Burer--Monteiro factorization, and nuclear-norm equivalence.

## Source correspondence

* Section 2.1, Proposition 2 (`manuscript.tex:752-820`, `\label{eqn:BM_Wn}`,
  `\label{eqn:BM_Wr}`): `svdDualFull` through `descent_direction_bmFullObj_iff_bmReducedObj`.
* Section 2.2 (`manuscript.tex:822-863`, `136-143`, `\label{eqn:genAltMin}`):
  `stackedFactor_mul_transpose` through `nuclearNorm_rectFactor_eq`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for Proposition 2's differentiability guard
(`IsDiffConcaveRegularizer ρ`, Assumption 3) for dual-matrix uniqueness.
-/

public section

namespace Papers.arxiv_2006_07702

open Matrix Optimization Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Helpers -/

private lemma orth_transpose_mul_self {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ

private lemma orth_mul_transpose_self {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hQ

private lemma posSemidef_mul_transpose_self {m n : Type*} [Finite m] [Fintype n]
    (P : Matrix m n ℝ) : (P * Pᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose P

private lemma posSemidef_transpose_mul_self {m n : Type*} [Fintype m] [Finite n]
    (P : Matrix m n ℝ) : (Pᵀ * P).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self P

private lemma sum_fin_ite_lt {m k : ℕ} (hk : k ≤ m) (φ : Fin k → ℝ) :
    (∑ i : Fin m, if h : i.1 < k then φ ⟨i.1, h⟩ else 0) = ∑ j : Fin k, φ j := by
  classical
  have hsub := Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))
    (f := fun i : Fin m ↦ if h : i.1 < k then φ ⟨i.1, h⟩ else 0) fun i _ hi ↦ by
      have hnot : ¬ i.1 < k := fun hlt ↦
        hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
  rw [← hsub, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (Fin.castLE hk j).1 < k := j.isLt
  simp

private lemma frobenius_inner_conj_eq_adjoint {n r : ℕ} (T : Matrix (Fin n) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ⟪T * A * Tᵀ, B⟫_ℝ = ⟪A, Tᵀ * B * T⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]
  calc ((T * A * Tᵀ)ᵀ * B).trace
      = (T * (Aᵀ * Tᵀ * B)).trace := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = ((Aᵀ * Tᵀ * B) * T).trace := Matrix.trace_mul_comm _ _
    _ = (Aᵀ * (Tᵀ * B * T)).trace := by simp only [Matrix.mul_assoc]

/-! ### 1. Singular Value Decomposition Spectral Bridge for $P P^\top$ and $P^\top P$ -/

private lemma isFullSVD_mul_transpose_eq {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {D : FullSVD n r} (hD : D.IsFullSVD P) :
    P * Pᵀ =
      D.U * diagonal (fun i : Fin n ↦ if h : i.1 < min n r then D.s ⟨i.1, h⟩ ^ 2 else 0) *
        D.Uᵀ := by
  rcases (FullSVD.isFullSVD_iff D P).mp hD with ⟨_, hV, _, _, hP⟩
  have hVtV : D.Vᵀ * D.V = 1 := orth_transpose_mul_self hV
  have hsig : D.sigmaMatrix * D.sigmaMatrixᵀ =
      diagonal (fun i : Fin n ↦ if h : i.1 < min n r then D.s ⟨i.1, h⟩ ^ 2 else 0) := by
    ext i i'
    rw [Matrix.mul_apply, diagonal_apply]
    by_cases hii : i = i'
    · subst hii
      simp only [↓reduceIte, transpose_apply]
      by_cases hlt : i.1 < min n r
      · have hir : i.1 < r := lt_of_lt_of_le hlt (min_le_right n r)
        rw [dite_eq_left hlt, Finset.sum_eq_single ⟨i.1, hir⟩]
        · simp only [FullSVD.sigmaMatrix_apply, ↓reduceDIte]
          rw [show (⟨i.1, Nat.lt_min.2 ⟨i.2, hir⟩⟩ : Fin (min n r)) = ⟨i.1, hlt⟩ from rfl, sq]
        · intro j _ hj
          have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [FullSVD.sigmaMatrix_apply, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [dite_eq_right hlt]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : i.1 ≠ j.1 := fun h ↦ hlt (Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩)
        simp [FullSVD.sigmaMatrix_apply, hne]
    · rw [ite_eq_right hii]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h1 : i.1 = j.1
      · have h2 : i'.1 ≠ j.1 := fun h ↦ hii (Fin.ext (h1.trans h.symm))
        simp [FullSVD.sigmaMatrix_apply, transpose_apply, h2]
      · simp [FullSVD.sigmaMatrix_apply, h1]
  rw [hP, FullSVD.eval_def]
  calc (D.U * D.sigmaMatrix * D.Vᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ)ᵀ
      = D.U * (D.sigmaMatrix * (D.Vᵀ * D.V) * D.sigmaMatrixᵀ) * D.Uᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ := by rw [hVtV, Matrix.mul_one]
    _ = D.U * diagonal (fun i : Fin n ↦ if h : i.1 < min n r then D.s ⟨i.1, h⟩ ^ 2 else 0) *
          D.Uᵀ := by rw [hsig]

/-- Orthogonal spectral decomposition of $P P^\top$ induced by `Matrix.canonicalFullSVD P`. -/
theorem mul_transpose_eq_svd_conj {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) :
    let D := Matrix.canonicalFullSVD P
    P * Pᵀ =
      D.U * diagonal (fun i : Fin n ↦ if h : i.1 < min n r then D.s ⟨i.1, h⟩ ^ 2 else 0) *
        D.Uᵀ :=
  isFullSVD_mul_transpose_eq (Matrix.isFullSVD_canonicalFullSVD P)

/-- Orthogonal spectral decomposition of $P^\top P$ induced by `Matrix.canonicalFullSVD P`. -/
theorem transpose_mul_eq_svd_conj {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ) :
    let D := Matrix.canonicalFullSVD P
    Pᵀ * P =
      D.V * diagonal (fun j : Fin r ↦ if h : j.1 < min n r then D.s ⟨j.1, h⟩ ^ 2 else 0) *
        D.Vᵀ := by
  have ht := isFullSVD_mul_transpose_eq (Matrix.isFullSVD_canonicalFullSVD P).transpose
  simp only [Matrix.transpose_transpose, FullSVD.transpose_U, FullSVD.transpose_s,
    Function.comp_apply] at ht
  rw [ht]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq]
    by_cases h1 : i.1 < min r n
    · have h2 : i.1 < min n r := min_comm r n ▸ h1
      simp only [h1, h2, ↓reduceDIte]; rfl
    · have h2 : ¬ i.1 < min n r := min_comm r n ▸ h1
      simp only [h1, h2, ↓reduceDIte]
  · simp [diagonal_apply_ne _ hij]

/-- Spectral-sum invariance between $P P^\top$ and $P^\top P$ for any scalar function vanishing
at zero. -/
theorem spectralSum_mul_transpose_eq_transpose_mul {n r : ℕ} {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (P : Matrix (Fin n) (Fin r) ℝ) :
    spectralSum f (P * Pᵀ) = spectralSum f (Pᵀ * P) := by
  let D := Matrix.canonicalFullSVD P
  have hD := Matrix.isFullSVD_canonicalFullSVD P
  rcases (FullSVD.isFullSVD_iff D P).mp hD with ⟨hU, hV, _, _, _⟩
  have hL : spectralSum f (P * Pᵀ) = ∑ k : Fin (min n r), f (D.s k ^ 2) := by
    rw [mul_transpose_eq_svd_conj P,
      spectralSum_conj_of_transpose_mul_self f (orth_transpose_mul_self hU),
      spectralSum_diagonal]
    have hfun : (fun i : Fin n ↦ f (if h : i.1 < min n r then D.s ⟨i.1, h⟩ ^ 2 else 0)) =
        fun i : Fin n ↦ if h : i.1 < min n r then f (D.s ⟨i.1, h⟩ ^ 2) else 0 := by
      ext i; split_ifs <;> simp [hf0]
    rw [hfun]
    exact sum_fin_ite_lt (min_le_left n r) fun k ↦ f (D.s k ^ 2)
  have hR : spectralSum f (Pᵀ * P) = ∑ k : Fin (min n r), f (D.s k ^ 2) := by
    rw [transpose_mul_eq_svd_conj P,
      spectralSum_conj_of_transpose_mul_self f (orth_transpose_mul_self hV),
      spectralSum_diagonal]
    have hfun : (fun j : Fin r ↦ f (if h : j.1 < min n r then D.s ⟨j.1, h⟩ ^ 2 else 0)) =
        fun j : Fin r ↦ if h : j.1 < min n r then f (D.s ⟨j.1, h⟩ ^ 2) else 0 := by
      ext j; split_ifs <;> simp [hf0]
    rw [hfun]
    exact sum_fin_ite_lt (min_le_right n r) fun k ↦ f (D.s k ^ 2)
  exact hL.trans hR.symm

/-! ### 2. SVD-Aligned Dual Matrices and Proposition 2 -/

private lemma mul_transpose_eq_svd_conj_of_le {n r : ℕ} (hr : r ≤ n)
    (P : Matrix (Fin n) (Fin r) ℝ) :
    let D := Matrix.canonicalFullSVD P
    let σ_sq : Fin r → ℝ := fun i ↦ D.s (Fin.cast (Nat.min_eq_right hr).symm i) ^ 2
    P * Pᵀ =
      D.U * diagonal (fun i : Fin n ↦ if h : i.1 < r then σ_sq ⟨i.1, h⟩ else 0) * D.Uᵀ := by
  dsimp only
  rw [mul_transpose_eq_svd_conj P]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq]
    by_cases hi : i.1 < r
    · have hmin : i.1 < min n r := hi.trans_le (Nat.min_eq_right hr).ge
      simp only [hmin, hi, ↓reduceDIte]; rfl
    · have hmin : ¬ i.1 < min n r := fun h ↦ hi (lt_of_lt_of_le h (min_le_right n r))
      simp only [hmin, hi, ↓reduceDIte]
  · simp [diagonal_apply_ne _ hij]

private lemma transpose_mul_eq_svd_conj_of_le {n r : ℕ} (hr : r ≤ n)
    (P : Matrix (Fin n) (Fin r) ℝ) :
    let D := Matrix.canonicalFullSVD P
    let σ_sq : Fin r → ℝ := fun i ↦ D.s (Fin.cast (Nat.min_eq_right hr).symm i) ^ 2
    Pᵀ * P = D.V * diagonal σ_sq * D.Vᵀ := by
  dsimp only
  rw [transpose_mul_eq_svd_conj P]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij
    have hmin : i.1 < min n r := i.isLt.trans_le (Nat.min_eq_right hr).ge
    simp only [diagonal_apply_eq, hmin, ↓reduceDIte]; rfl
  · simp [diagonal_apply_ne _ hij]

/-- Explicit $n \times n$ SVD-aligned dual matrix $W_n^*$ extending `lamW : Fin r → ℝ` by
$\kappa$ on the orthogonal complement of the leading $r$ left singular vectors of `PStar`. -/
noncomputable def svdDualFull {n r : ℕ} (ρ : ℝ → ℝ) (PStar : Matrix (Fin n) (Fin r) ℝ)
    (lamW : Fin r → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let D := Matrix.canonicalFullSVD PStar
  D.U * diagonal (fun i : Fin n ↦ if h : i.1 < r then lamW ⟨i.1, h⟩ else regKappa ρ) * D.Uᵀ

/-- Definitional expansion of `svdDualFull`. -/
theorem svdDualFull_def {n r : ℕ} (ρ : ℝ → ℝ) (PStar : Matrix (Fin n) (Fin r) ℝ)
    (lamW : Fin r → ℝ) :
    svdDualFull ρ PStar lamW =
      let D := Matrix.canonicalFullSVD PStar
      D.U * diagonal (fun i : Fin n ↦ if h : i.1 < r then lamW ⟨i.1, h⟩ else regKappa ρ) *
        D.Uᵀ := by
  rfl

/-- Outer-product expansion of `svdDualFull` into the leading $r$ and trailing $n - r$ left
singular vector rank-one projections. -/
theorem svdDualFull_eq_sum_vecMulVec {n r : ℕ} (hr : r ≤ n) (ρ : ℝ → ℝ)
    (PStar : Matrix (Fin n) (Fin r) ℝ) (lamW : Fin r → ℝ) :
    let D := Matrix.canonicalFullSVD PStar
    svdDualFull ρ PStar lamW =
      (∑ i : Fin r,
        lamW i • vecMulVec (D.U.col (Fin.castLE hr i)) (D.U.col (Fin.castLE hr i))) +
      regKappa ρ • ∑ i : Fin n with r ≤ i.1, vecMulVec (D.U.col i) (D.U.col i) := by
  classical
  dsimp only
  let D := Matrix.canonicalFullSVD PStar
  rw [svdDualFull_def, mul_diagonal_mul_transpose_eq_sum_vecMulVec,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < r)]
  congr 1
  · refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
      (fun j _ ↦ ⟨Fin.castLE hr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
        Fin.ext rfl⟩)
      fun i hi ↦ ?_
    have hi_lt : i.1 < r := (Finset.mem_filter.mp hi).2
    rw [dite_eq_left hi_lt]
    congr 2
  · rw [Finset.smul_sum]
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < r) =
        Finset.univ.filter (fun i : Fin n ↦ r ≤ i.1) := by
      ext i; simp [not_lt]
    rw [hfilt]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hge : ¬ i.1 < r := not_lt.mpr (Finset.mem_filter.mp hi).2
    rw [dite_eq_right hge]

/-- Explicit $r \times r$ SVD-aligned reduced dual matrix $W_r^*$ in the right singular vector
basis of `PStar`. -/
noncomputable def svdDualReduced {n r : ℕ} (PStar : Matrix (Fin n) (Fin r) ℝ)
    (lamW : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  let D := Matrix.canonicalFullSVD PStar
  D.V * diagonal lamW * D.Vᵀ

/-- Definitional expansion of `svdDualReduced`. -/
theorem svdDualReduced_def {n r : ℕ} (PStar : Matrix (Fin n) (Fin r) ℝ) (lamW : Fin r → ℝ) :
    svdDualReduced PStar lamW =
      let D := Matrix.canonicalFullSVD PStar
      D.V * diagonal lamW * D.Vᵀ := by
  rfl

/-- Outer-product expansion of `svdDualReduced` over the right singular vectors of `PStar`. -/
theorem svdDualReduced_eq_sum_vecMulVec {n r : ℕ} (PStar : Matrix (Fin n) (Fin r) ℝ)
    (lamW : Fin r → ℝ) :
    let D := Matrix.canonicalFullSVD PStar
    svdDualReduced PStar lamW = ∑ i : Fin r, lamW i • vecMulVec (D.V.col i) (D.V.col i) := by
  rw [svdDualReduced_def]
  exact mul_diagonal_mul_transpose_eq_sum_vecMulVec _ _

/-- Intertwining identity $P^* W_r^* = W_n^* P^*$ between `svdDualReduced` and `svdDualFull`. -/
theorem mul_svdDualReduced_eq_svdDualFull_mul {n r : ℕ} (ρ : ℝ → ℝ)
    (PStar : Matrix (Fin n) (Fin r) ℝ) (lamW : Fin r → ℝ) :
    PStar * svdDualReduced PStar lamW = svdDualFull ρ PStar lamW * PStar := by
  let D := Matrix.canonicalFullSVD PStar
  have hD := Matrix.isFullSVD_canonicalFullSVD PStar
  rcases (FullSVD.isFullSVD_iff D PStar).mp hD with ⟨hU, hV, _, _, hP⟩
  have hUtU : D.Uᵀ * D.U = 1 := orth_transpose_mul_self hU
  have hVtV : D.Vᵀ * D.V = 1 := orth_transpose_mul_self hV
  let μ : Fin n → ℝ := fun i ↦ if h : i.1 < r then lamW ⟨i.1, h⟩ else regKappa ρ
  have hsig : D.sigmaMatrix * diagonal lamW = diagonal μ * D.sigmaMatrix := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : i.1 = j.1
    · have hir : i.1 < r := hij ▸ j.isLt
      have hμ : μ i = lamW j := by
        dsimp [μ]; rw [dite_eq_left hir]; exact congrArg lamW (Fin.ext hij)
      rw [hμ, mul_comm]
    · simp [FullSVD.sigmaMatrix_apply, hij]
  rw [svdDualReduced_def, svdDualFull_def]
  calc PStar * (D.V * diagonal lamW * D.Vᵀ)
      = (D.U * D.sigmaMatrix * D.Vᵀ) * (D.V * diagonal lamW * D.Vᵀ) := by
          rw [hP, FullSVD.eval_def]
    _ = D.U * (D.sigmaMatrix * (D.Vᵀ * D.V) * diagonal lamW) * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (diagonal μ * D.sigmaMatrix) * D.Vᵀ := by rw [hVtV, Matrix.mul_one, hsig]
    _ = (D.U * diagonal μ * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ) := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D.Uᵀ D.U, hUtU, Matrix.one_mul]
    _ = (D.U * diagonal μ * D.Uᵀ) * PStar := by rw [← FullSVD.eval_def, ← hP]

private lemma svdDualFull_mem_spectralSuperdiff {n r : ℕ} (hr : r ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (PStar : Matrix (Fin n) (Fin r) ℝ) (lamW : Fin r → ℝ)
    (hlam : ∀ i : Fin r,
      lamW i ∈ regSubdiff ρ ((Matrix.canonicalFullSVD PStar).s
        (Fin.cast (Nat.min_eq_right hr).symm i) ^ 2)) :
    svdDualFull ρ PStar lamW ∈ spectralSuperdiff ρ (PStar * PStarᵀ) := by
  let D := Matrix.canonicalFullSVD PStar
  have hD := Matrix.isFullSVD_canonicalFullSVD PStar
  rcases (FullSVD.isFullSVD_iff D PStar).mp hD with ⟨hU, _, _, _, _⟩
  let lam : Fin n → ℝ := fun i ↦
    if h : i.1 < r then D.s (Fin.cast (Nat.min_eq_right hr).symm ⟨i.1, h⟩) ^ 2 else 0
  let y : Fin n → ℝ := fun i ↦ if h : i.1 < r then lamW ⟨i.1, h⟩ else regKappa ρ
  refine mem_spectralSuperdiff_iff.mpr ⟨D.U, lam, y, orth_transpose_mul_self hU,
    fun i ↦ by dsimp [lam]; split_ifs <;> positivity,
    mul_transpose_eq_svd_conj_of_le hr PStar, fun i ↦ ?_, by rw [svdDualFull_def]⟩
  dsimp [lam, y]; by_cases hi : i.1 < r
  · simp only [hi, ↓reduceDIte]; exact hlam ⟨i.1, hi⟩
  · simp only [hi, ↓reduceDIte, regSubdiff_zero hρ]; rfl

private lemma svdDualReduced_mem_spectralSuperdiff {n r : ℕ} (hr : r ≤ n) (ρ : ℝ → ℝ)
    (PStar : Matrix (Fin n) (Fin r) ℝ) (lamW : Fin r → ℝ)
    (hlam : ∀ i : Fin r,
      lamW i ∈ regSubdiff ρ ((Matrix.canonicalFullSVD PStar).s
        (Fin.cast (Nat.min_eq_right hr).symm i) ^ 2)) :
    svdDualReduced PStar lamW ∈ spectralSuperdiff ρ (PStarᵀ * PStar) := by
  let D := Matrix.canonicalFullSVD PStar
  have hD := Matrix.isFullSVD_canonicalFullSVD PStar
  rcases (FullSVD.isFullSVD_iff D PStar).mp hD with ⟨_, hV, _, _, _⟩
  exact mem_spectralSuperdiff_iff.mpr ⟨D.V, _, lamW, orth_transpose_mul_self hV,
    fun i ↦ sq_nonneg _, transpose_mul_eq_svd_conj_of_le hr PStar, hlam,
    by rw [svdDualReduced_def]⟩

private lemma bmReducedObj_ge_genRelaxObj {n r : ℕ} {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ)
    (φ : Matrix (Fin n) (Fin n) ℝ → ℝ) (P : Matrix (Fin n) (Fin r) ℝ)
    {W_r : Matrix (Fin r) (Fin r) ℝ} (hW_r : HasEigenvaluesIn (regInvSlopeDom ρ) W_r) :
    genRelaxObj ρ φ (P * Pᵀ) ≤ bmReducedObj (dualPenaltyScalar ρ) φ P W_r := by
  rw [genRelaxObj_def, bmReducedObj_def,
    spectralSum_mul_transpose_eq_transpose_mul (isConcaveRegularizer_iff.mp hρ).2.2.2.1 P]
  linarith [spectralSum_le_inner_add_spectralSum hρ (posSemidef_transpose_mul_self P) hW_r]

private lemma bmReducedObj_eq_genRelaxObj_of_mem_spectralSuperdiff {n r : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (P : Matrix (Fin n) (Fin r) ℝ) {W_r : Matrix (Fin r) (Fin r) ℝ}
    (hW_r : W_r ∈ spectralSuperdiff ρ (Pᵀ * P)) :
    bmReducedObj (dualPenaltyScalar ρ) φ P W_r = genRelaxObj ρ φ (P * Pᵀ) := by
  rw [bmReducedObj_def, genRelaxObj_def,
    ← eq_inner_add_spectralSum_of_mem_spectralSuperdiff hρ hW_r,
    spectralSum_mul_transpose_eq_transpose_mul (isConcaveRegularizer_iff.mp hρ).2.2.2.1 P]

/-- Structure and inner optimality of the explicit SVD-aligned dual matrices `svdDualFull` and
`svdDualReduced` (`manuscript.tex` Proposition 2). -/
theorem svdDual_structure_and_optimality {n r : ℕ} (hr : r ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (PStar : Matrix (Fin n) (Fin r) ℝ) (lamW : Fin r → ℝ)
    (hlam : ∀ i : Fin r,
      lamW i ∈ regSubdiff ρ ((Matrix.canonicalFullSVD PStar).s
        (Fin.cast (Nat.min_eq_right hr).symm i) ^ 2)) :
    let W_n := svdDualFull ρ PStar lamW
    let W_r := svdDualReduced PStar lamW
    let S_Wn : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W}
    let S_Wr : Set (Matrix (Fin r) (Fin r) ℝ) :=
      {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W}
    W_n ∈ spectralSuperdiff ρ (PStar * PStarᵀ) ∧
      W_r ∈ spectralSuperdiff ρ (PStarᵀ * PStar) ∧
      PStar * W_r = W_n * PStar ∧
      W_n ∈ S_Wn ∧
      IsMinOn (bmFullObj (dualPenaltyScalar ρ) φ PStar) S_Wn W_n ∧
      bmFullObj (dualPenaltyScalar ρ) φ PStar W_n = genRelaxObj ρ φ (PStar * PStarᵀ) ∧
      W_r ∈ S_Wr ∧
      IsMinOn (bmReducedObj (dualPenaltyScalar ρ) φ PStar) S_Wr W_r ∧
      bmReducedObj (dualPenaltyScalar ρ) φ PStar W_r = genRelaxObj ρ φ (PStar * PStarᵀ) := by
  intro W_n W_r S_Wn S_Wr
  have hWn_sup := svdDualFull_mem_spectralSuperdiff hr hρ PStar lamW hlam
  have hWr_sup := svdDualReduced_mem_spectralSuperdiff hr ρ PStar lamW hlam
  have hWn_feas := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hWn_sup
  have hWr_feas := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hWr_sup
  have hWn_eq :
      bmFullObj (dualPenaltyScalar ρ) φ PStar W_n = genRelaxObj ρ φ (PStar * PStarᵀ) := by
    rw [bmFullObj_def, genRelaxObj_def,
      eq_inner_add_spectralSum_of_mem_spectralSuperdiff hρ hWn_sup]
  have hWr_eq := bmReducedObj_eq_genRelaxObj_of_mem_spectralSuperdiff hρ φ PStar hWr_sup
  refine ⟨hWn_sup, hWr_sup, mul_svdDualReduced_eq_svdDualFull_mul ρ PStar lamW,
    ⟨hWn_feas.1, hWn_feas.2.2⟩, fun W hW ↦ ?_, hWn_eq, ⟨hWr_feas.1, hWr_feas.2.2⟩,
    fun W hW ↦ ?_, hWr_eq⟩
  · change bmFullObj (dualPenaltyScalar ρ) φ PStar W_n ≤
      bmFullObj (dualPenaltyScalar ρ) φ PStar W
    rw [hWn_eq, genRelaxObj_def, bmFullObj_def]
    linarith [spectralSum_le_inner_add_spectralSum hρ (posSemidef_mul_transpose_self PStar) hW.2]
  · change bmReducedObj (dualPenaltyScalar ρ) φ PStar W_r ≤
      bmReducedObj (dualPenaltyScalar ρ) φ PStar W
    rw [hWr_eq]
    exact bmReducedObj_ge_genRelaxObj hρ φ PStar hW.2

/-- Spectral functional invariance under orthogonal change of eigenbasis: whenever
`Q * diagonal a * Qᵀ = U * diagonal b * Uᵀ`, one has
`Q * diagonal (f ∘ a) * Qᵀ = U * diagonal (f ∘ b) * Uᵀ`. -/
theorem eq_conj_diagonal_of_spectralSuperdiff_of_diff {m : ℕ} {Q U : Matrix (Fin m) (Fin m) ℝ}
    {a b : Fin m → ℝ} (f : ℝ → ℝ) (hQ : Qᵀ * Q = 1) (hU : Uᵀ * U = 1)
    (heq : Q * diagonal a * Qᵀ = U * diagonal b * Uᵀ) :
    Q * diagonal (f ∘ a) * Qᵀ = U * diagonal (f ∘ b) * Uᵀ := by
  have hQQt : Q * Qᵀ = 1 := mul_transpose_self_of_transpose_mul_self hQ
  have hUUt : U * Uᵀ = 1 := mul_transpose_self_of_transpose_mul_self hU
  let M : Matrix (Fin m) (Fin m) ℝ := Uᵀ * Q
  have hMa : M * diagonal a = diagonal b * M := by
    calc M * diagonal a = Uᵀ * (Q * diagonal a * (Qᵀ * Q)) := by
          rw [hQ, Matrix.mul_one]; simp only [M, Matrix.mul_assoc]
      _ = Uᵀ * ((U * diagonal b * Uᵀ) * Q) := by rw [← heq]; simp only [Matrix.mul_assoc]
      _ = (Uᵀ * U) * diagonal b * (Uᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = diagonal b * M := by rw [hU, Matrix.one_mul]
  have hMf : M * diagonal (f ∘ a) = diagonal (f ∘ b) * M := Matrix.ext fun j i ↦ by
    rw [mul_diagonal, diagonal_mul]
    by_cases hM : M j i = 0
    · simp [hM]
    · have hji := congrFun (congrFun hMa j) i
      rw [mul_diagonal, diagonal_mul] at hji
      have hab : a i = b j := mul_left_cancel₀ hM (by linarith)
      simp [Function.comp_apply, hab, mul_comm]
  calc Q * diagonal (f ∘ a) * Qᵀ
      = (U * Uᵀ) * Q * diagonal (f ∘ a) * Qᵀ := by rw [hUUt, Matrix.one_mul]
    _ = U * (M * diagonal (f ∘ a)) * Qᵀ := by simp only [M, Matrix.mul_assoc]
    _ = U * (diagonal (f ∘ b) * (Uᵀ * Q)) * Qᵀ := by rw [hMf]
    _ = U * diagonal (f ∘ b) * Uᵀ * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (f ∘ b) * Uᵀ := by rw [hQQt, Matrix.mul_one]

/-- Under Assumption 3 (differentiability on $[0, \infty)$), any joint minimizer `(PStar, W_n)`
of the full Burer--Monteiro problem or `(PStar, W_r)` of the reduced Burer--Monteiro problem
forces `W_n` and `W_r` to equal the explicit SVD-aligned dual matrices with derivative
eigenvalues (`manuscript.tex` Proposition 2). -/
theorem eq_svdDual_of_isMinOn_of_isDiffConcaveRegularizer {n r : ℕ} (hr : r ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (hdiff : IsDiffConcaveRegularizer ρ)
    (S_P : Set (Matrix (Fin n) (Fin r) ℝ)) (φ : Matrix (Fin n) (Fin n) ℝ → ℝ)
    {PStar : Matrix (Fin n) (Fin r) ℝ} (hPStar : PStar ∈ S_P) :
    let D := Matrix.canonicalFullSVD PStar
    let σ_sq : Fin r → ℝ := fun i ↦ D.s (Fin.cast (Nat.min_eq_right hr).symm i) ^ 2
    let S_Wn : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W}
    let S_Wr : Set (Matrix (Fin r) (Fin r) ℝ) :=
      {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W}
    (∀ W_n ∈ S_Wn,
      IsMinOn (fun p ↦ bmFullObj (dualPenaltyScalar ρ) φ p.1 p.2) (S_P ×ˢ S_Wn) (PStar, W_n) →
      W_n = svdDualFull ρ PStar (fun i ↦ derivWithin ρ (Ici 0) (σ_sq i))) ∧
    (∀ W_r ∈ S_Wr,
      IsMinOn (fun p ↦ bmReducedObj (dualPenaltyScalar ρ) φ p.1 p.2) (S_P ×ˢ S_Wr) (PStar, W_r) →
      W_r = svdDualReduced PStar (fun i ↦ derivWithin ρ (Ici 0) (σ_sq i))) := by
  intro D σ_sq S_Wn S_Wr
  rcases (FullSVD.isFullSVD_iff D PStar).mp (Matrix.isFullSVD_canonicalFullSVD PStar) with
    ⟨hU, hV, _, _, _⟩
  have hd0 : derivWithin ρ (Ici 0) 0 = regKappa ρ := by
    have hmem : derivWithin ρ (Ici 0) 0 ∈ regSubdiff ρ 0 := by
      rw [regSubdiff_eq_singleton_derivWithin hρ hdiff le_rfl]; rfl
    rwa [regSubdiff_zero hρ, mem_singleton_iff] at hmem
  constructor
  · intro W_n hWn_mem hmin
    have hWn_sup : W_n ∈ spectralSuperdiff ρ (PStar * PStarᵀ) := by
      obtain ⟨W₀, hW₀_sup, _⟩ :=
        exists_mem_spectralSuperdiff hρ (posSemidef_mul_transpose_self PStar)
      have hW₀_feas := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hW₀_sup
      have hle := hmin (Set.mk_mem_prod hPStar ⟨hW₀_feas.1, hW₀_feas.2.2⟩)
      change bmFullObj (dualPenaltyScalar ρ) φ PStar W_n ≤
        bmFullObj (dualPenaltyScalar ρ) φ PStar W₀ at hle
      have hW₀_eq : bmFullObj (dualPenaltyScalar ρ) φ PStar W₀ =
          genRelaxObj ρ φ (PStar * PStarᵀ) := by
        rw [bmFullObj_def, genRelaxObj_def,
          eq_inner_add_spectralSum_of_mem_spectralSuperdiff hρ hW₀_sup]
      have hge := spectralSum_le_inner_add_spectralSum hρ
        (posSemidef_mul_transpose_self PStar) hWn_mem.2
      rw [bmFullObj_def, hW₀_eq, genRelaxObj_def] at hle
      exact mem_spectralSuperdiff_of_eq_inner_add_spectralSum hρ
        (posSemidef_mul_transpose_self PStar) hWn_mem.1 hWn_mem.2 (by linarith)
    rcases mem_spectralSuperdiff_iff.mp hWn_sup with ⟨Q, lam, y, hQ, hlam, hPPt_Q, hy, rfl⟩
    have hy_eq : y = derivWithin ρ (Ici 0) ∘ lam := funext fun i ↦ by
      have hi := hy i
      rwa [regSubdiff_eq_singleton_derivWithin hρ hdiff (hlam i), mem_singleton_iff] at hi
    rw [hy_eq, eq_conj_diagonal_of_spectralSuperdiff_of_diff (derivWithin ρ (Ici 0)) hQ
      (orth_transpose_mul_self hU) (hPPt_Q.symm.trans (mul_transpose_eq_svd_conj_of_le hr PStar)),
      svdDualFull_def]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, Function.comp_apply]
      by_cases hi : i.1 < r
      · simp only [hi, ↓reduceDIte]; rfl
      · simp only [hi, ↓reduceDIte, hd0]
    · simp [diagonal_apply_ne _ hij]
  · intro W_r hWr_mem hmin
    have hWr_sup : W_r ∈ spectralSuperdiff ρ (PStarᵀ * PStar) := by
      obtain ⟨W₀, hW₀_sup, _⟩ :=
        exists_mem_spectralSuperdiff hρ (posSemidef_transpose_mul_self PStar)
      have hW₀_feas := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hW₀_sup
      have hle := hmin (Set.mk_mem_prod hPStar ⟨hW₀_feas.1, hW₀_feas.2.2⟩)
      change bmReducedObj (dualPenaltyScalar ρ) φ PStar W_r ≤
        bmReducedObj (dualPenaltyScalar ρ) φ PStar W₀ at hle
      have hW₀_eq := bmReducedObj_eq_genRelaxObj_of_mem_spectralSuperdiff hρ φ PStar hW₀_sup
      have hge := bmReducedObj_ge_genRelaxObj hρ φ PStar hWr_mem.2
      have hspec : spectralSum ρ (PStar * PStarᵀ) = spectralSum ρ (PStarᵀ * PStar) :=
        spectralSum_mul_transpose_eq_transpose_mul (isConcaveRegularizer_iff.mp hρ).2.2.2.1 PStar
      rw [hW₀_eq, bmReducedObj_def, genRelaxObj_def, hspec] at hle
      rw [bmReducedObj_def, genRelaxObj_def, hspec] at hge
      exact mem_spectralSuperdiff_of_eq_inner_add_spectralSum hρ
        (posSemidef_transpose_mul_self PStar) hWr_mem.1 hWr_mem.2 (by linarith)
    rcases mem_spectralSuperdiff_iff.mp hWr_sup with ⟨Q, lam, y, hQ, hlam, hPtP_Q, hy, rfl⟩
    have hy_eq : y = derivWithin ρ (Ici 0) ∘ lam := funext fun i ↦ by
      have hi := hy i
      rwa [regSubdiff_eq_singleton_derivWithin hρ hdiff (hlam i), mem_singleton_iff] at hi
    rw [hy_eq, eq_conj_diagonal_of_spectralSuperdiff_of_diff (derivWithin ρ (Ici 0)) hQ
      (orth_transpose_mul_self hV) (hPtP_Q.symm.trans (transpose_mul_eq_svd_conj_of_le hr PStar)),
      svdDualReduced_def]
    rfl

private lemma isMinOn_bmReducedObj_iff_genRelax {n r : ℕ} {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (S_P : Set (Matrix (Fin n) (Fin r) ℝ))
    (φ : Matrix (Fin n) (Fin n) ℝ → ℝ) {PStar : Matrix (Fin n) (Fin r) ℝ}
    (W_r : Matrix (Fin r) (Fin r) ℝ) (hW_r : W_r ∈ spectralSuperdiff ρ (PStarᵀ * PStar)) :
    IsMinOn (fun p ↦ bmReducedObj (dualPenaltyScalar ρ) φ p.1 p.2)
        (S_P ×ˢ {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W})
        (PStar, W_r) ↔
      IsMinOn (fun P ↦ genRelaxObj ρ φ (P * Pᵀ)) S_P PStar := by
  have heq_star := bmReducedObj_eq_genRelaxObj_of_mem_spectralSuperdiff hρ φ PStar hW_r
  constructor
  · intro hmin P hP
    obtain ⟨W₀, hW₀_sup, _⟩ := exists_mem_spectralSuperdiff hρ (posSemidef_transpose_mul_self P)
    have hW₀_feas := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hW₀_sup
    have hle := hmin (Set.mk_mem_prod hP ⟨hW₀_feas.1, hW₀_feas.2.2⟩)
    change bmReducedObj (dualPenaltyScalar ρ) φ PStar W_r ≤
      bmReducedObj (dualPenaltyScalar ρ) φ P W₀ at hle
    rwa [heq_star, bmReducedObj_eq_genRelaxObj_of_mem_spectralSuperdiff hρ φ P hW₀_sup] at hle
  · intro hmin ⟨P, W⟩ ⟨hP, hW⟩
    change bmReducedObj (dualPenaltyScalar ρ) φ PStar W_r ≤
      bmReducedObj (dualPenaltyScalar ρ) φ P W
    rw [heq_star]
    exact (hmin hP).trans (bmReducedObj_ge_genRelaxObj hρ φ P hW.2)

/-- Global minimization equivalence between the reduced-$W_r$ and full-$W_n$ Burer--Monteiro
formulations (`manuscript.tex` Proposition 2). -/
theorem isMinOn_bmFullObj_iff_isMinOn_bmReducedObj {n r : ℕ} (hr : r ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (S_P : Set (Matrix (Fin n) (Fin r) ℝ))
    (φ : Matrix (Fin n) (Fin n) ℝ → ℝ) {PStar : Matrix (Fin n) (Fin r) ℝ}
    (hPStar : PStar ∈ S_P) :
    let g := dualPenaltyScalar ρ
    let D := Matrix.canonicalFullSVD PStar
    let σ_sq : Fin r → ℝ := fun i ↦ D.s (Fin.cast (Nat.min_eq_right hr).symm i) ^ 2
    let S_Wn : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W}
    let S_Wr : Set (Matrix (Fin r) (Fin r) ℝ) :=
      {W | IsBoxPSD (regKappa ρ) W ∧ HasEigenvaluesIn (regInvSlopeDom ρ) W}
    ((∃ W_r ∈ S_Wr,
        IsMinOn (fun p ↦ bmReducedObj g φ p.1 p.2) (S_P ×ˢ S_Wr) (PStar, W_r)) ↔
      (∃ W_n ∈ S_Wn,
        IsMinOn (fun p ↦ bmFullObj g φ p.1 p.2) (S_P ×ˢ S_Wn) (PStar, W_n))) ∧
    (∀ lamW : Fin r → ℝ, (∀ i, lamW i ∈ regSubdiff ρ (σ_sq i)) →
      (IsMinOn (fun p ↦ bmReducedObj g φ p.1 p.2) (S_P ×ˢ S_Wr)
          (PStar, svdDualReduced PStar lamW) ↔
        IsMinOn (fun p ↦ bmFullObj g φ p.1 p.2) (S_P ×ˢ S_Wn)
          (PStar, svdDualFull ρ PStar lamW))) := by
  intro g D σ_sq S_Wn S_Wr
  let S_X : Set (Matrix (Fin n) (Fin n) ℝ) := (fun P : Matrix (Fin n) (Fin r) ℝ ↦ P * Pᵀ) '' S_P
  have hSX : S_X ⊆ {X : Matrix (Fin n) (Fin n) ℝ | X.PosSemidef} := by
    rintro X ⟨P, _, rfl⟩; exact posSemidef_mul_transpose_self P
  have hXstar : PStar * PStarᵀ ∈ S_X := ⟨PStar, hPStar, rfl⟩
  have hbic := isMinOn_biconvexSDPObj_iff hρ hSX φ hXstar
  have hfull_iff_sdp (W_n : Matrix (Fin n) (Fin n) ℝ) :
      IsMinOn (fun p ↦ bmFullObj g φ p.1 p.2) (S_P ×ˢ S_Wn) (PStar, W_n) ↔
        IsMinOn (fun p ↦ biconvexSDPObj g φ p.1 p.2) (S_X ×ˢ S_Wn) (PStar * PStarᵀ, W_n) := by
    constructor
    · rintro hmin ⟨X, W⟩ ⟨⟨P, hP, rfl⟩, hW⟩
      have hle := hmin (Set.mk_mem_prod hP hW)
      change bmFullObj g φ PStar W_n ≤ bmFullObj g φ P W at hle
      change biconvexSDPObj g φ (PStar * PStarᵀ) W_n ≤ biconvexSDPObj g φ (P * Pᵀ) W
      simpa only [bmFullObj_def, biconvexSDPObj_def] using hle
    · rintro hmin ⟨P, W⟩ ⟨hP, hW⟩
      have hle := hmin (Set.mk_mem_prod ⟨P, hP, rfl⟩ hW)
      change biconvexSDPObj g φ (PStar * PStarᵀ) W_n ≤ biconvexSDPObj g φ (P * Pᵀ) W at hle
      change bmFullObj g φ PStar W_n ≤ bmFullObj g φ P W
      simpa only [bmFullObj_def, biconvexSDPObj_def] using hle
  have hgen_iff : IsMinOn (genRelaxObj ρ φ) S_X (PStar * PStarᵀ) ↔
      IsMinOn (fun P ↦ genRelaxObj ρ φ (P * Pᵀ)) S_P PStar :=
    ⟨fun hmin P hP ↦ hmin ⟨P, hP, rfl⟩, fun hmin _ ⟨P, hP, hX⟩ ↦ hX ▸ hmin hP⟩
  constructor
  · have hred_iff :
        (∃ W_r ∈ S_Wr, IsMinOn (fun p ↦ bmReducedObj g φ p.1 p.2) (S_P ×ˢ S_Wr) (PStar, W_r)) ↔
          IsMinOn (fun P ↦ genRelaxObj ρ φ (P * Pᵀ)) S_P PStar := by
      constructor
      · rintro ⟨W_r, hW_r, hmin⟩ P hP
        obtain ⟨W₀, hW₀_sup, _⟩ :=
          exists_mem_spectralSuperdiff hρ (posSemidef_transpose_mul_self P)
        have hW₀_feas := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hW₀_sup
        have hle := hmin (Set.mk_mem_prod hP ⟨hW₀_feas.1, hW₀_feas.2.2⟩)
        change bmReducedObj g φ PStar W_r ≤ bmReducedObj g φ P W₀ at hle
        rw [bmReducedObj_eq_genRelaxObj_of_mem_spectralSuperdiff hρ φ P hW₀_sup] at hle
        exact (bmReducedObj_ge_genRelaxObj hρ φ PStar hW_r.2).trans hle
      · intro hmin
        obtain ⟨W_r, hW_r_sup, _⟩ :=
          exists_mem_spectralSuperdiff hρ (posSemidef_transpose_mul_self PStar)
        have hW_r_feas := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hW_r_sup
        exact ⟨W_r, ⟨hW_r_feas.1, hW_r_feas.2.2⟩,
          (isMinOn_bmReducedObj_iff_genRelax hρ S_P φ W_r hW_r_sup).mpr hmin⟩
    have hfull_ex_iff :
        (∃ W_n ∈ S_Wn, IsMinOn (fun p ↦ bmFullObj g φ p.1 p.2) (S_P ×ˢ S_Wn) (PStar, W_n)) ↔
          IsMinOn (fun P ↦ genRelaxObj ρ φ (P * Pᵀ)) S_P PStar := by
      rw [← hgen_iff, hbic.1]
      exact exists_congr fun W_n ↦ and_congr_right fun _ ↦ hfull_iff_sdp W_n
    exact hred_iff.trans hfull_ex_iff.symm
  · intro lamW hlam
    have hWr_sup := svdDualReduced_mem_spectralSuperdiff hr ρ PStar lamW hlam
    have hWn_sup := svdDualFull_mem_spectralSuperdiff hr hρ PStar lamW hlam
    have hWn_feas := mem_spectralSuperdiff_imp_isBoxPSD_hasEigenvaluesIn hρ hWn_sup
    have hWn_mem : svdDualFull ρ PStar lamW ∈ S_Wn := ⟨hWn_feas.1, hWn_feas.2.2⟩
    rw [isMinOn_bmReducedObj_iff_genRelax hρ S_P φ _ hWr_sup, ← hgen_iff, hfull_iff_sdp]
    exact ⟨fun hmin ↦ (hbic.2.1 hmin _ hWn_sup).2.1,
      fun hmin ↦ (hbic.2.2 _ ⟨hXstar, hWn_mem⟩ hmin).1⟩

private lemma svd_subspace_conj_eq {n r : ℕ} (hr : r ≤ n) (PStar : Matrix (Fin n) (Fin r) ℝ)
    (d : Fin r → ℝ) :
    let D := Matrix.canonicalFullSVD PStar
    let V_r : Matrix (Fin n) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hr)
    let T : Matrix (Fin n) (Fin r) ℝ := V_r * D.Vᵀ
    T * (D.V * diagonal d * D.Vᵀ) * Tᵀ =
      D.U * diagonal (fun i : Fin n ↦ if h : i.1 < r then d ⟨i.1, h⟩ else 0) * D.Uᵀ := by
  dsimp only
  let D := Matrix.canonicalFullSVD PStar
  rcases (FullSVD.isFullSVD_iff D PStar).mp (Matrix.isFullSVD_canonicalFullSVD PStar) with
    ⟨_, hV, _, _, _⟩
  have hVtV : D.Vᵀ * D.V = 1 := orth_transpose_mul_self hV
  let V_r : Matrix (Fin n) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hr)
  have hconj : V_r * diagonal d * V_rᵀ =
      D.U * diagonal (fun i : Fin n ↦ if h : i.1 < r then d ⟨i.1, h⟩ else 0) * D.Uᵀ := by
    ext p q
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, V_r, submatrix_apply, id_eq]
    have hfun : (fun i : Fin n ↦
          D.U p i * (if h : i.1 < r then d ⟨i.1, h⟩ else 0) * D.U q i) =
        fun i : Fin n ↦
          if h : i.1 < r then D.U p i * d ⟨i.1, h⟩ * D.U q i else 0 := by
      ext i; split_ifs <;> simp
    rw [hfun]
    exact (sum_fin_ite_lt hr
      (fun k ↦ D.U p (Fin.castLE hr k) * d k * D.U q (Fin.castLE hr k))).symm
  calc (V_r * D.Vᵀ) * (D.V * diagonal d * D.Vᵀ) * (V_r * D.Vᵀ)ᵀ
      = V_r * (D.Vᵀ * D.V) * diagonal d * (D.Vᵀ * D.V) * V_rᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = V_r * diagonal d * V_rᵀ := by rw [hVtV, Matrix.mul_one, Matrix.mul_one]
    _ = D.U * diagonal (fun i : Fin n ↦ if h : i.1 < r then d ⟨i.1, h⟩ else 0) * D.Uᵀ := hconj

/-- Algebraic identities for the SVD subspace map $T = V_r U^\top \in \mathbb{R}^{n \times r}$
relating $P^* P^{*\top}$ and $P^{*\top} P^*$ (`manuscript.tex` proof of Proposition 2). -/
theorem svdSubspaceMap_identities {n r : ℕ} (hr : r ≤ n) (PStar : Matrix (Fin n) (Fin r) ℝ) :
    let D := Matrix.canonicalFullSVD PStar
    let V_r : Matrix (Fin n) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hr)
    let T : Matrix (Fin n) (Fin r) ℝ := V_r * D.Vᵀ
    Tᵀ * T = 1 ∧
      PStar * Tᵀ =
        D.U * diagonal (fun i : Fin n ↦
          if h : i.1 < r then D.s (Fin.cast (Nat.min_eq_right hr).symm ⟨i.1, h⟩) else 0) *
          D.Uᵀ ∧
      T * (PStarᵀ * PStar) * Tᵀ = PStar * PStarᵀ ∧
      Tᵀ * (PStar * PStarᵀ) * T = PStarᵀ * PStar := by
  dsimp only
  let D := Matrix.canonicalFullSVD PStar
  rcases (FullSVD.isFullSVD_iff D PStar).mp (Matrix.isFullSVD_canonicalFullSVD PStar) with
    ⟨hU, hV, _, _, hP⟩
  have hUtU : D.Uᵀ * D.U = 1 := orth_transpose_mul_self hU
  have hVtV : D.Vᵀ * D.V = 1 := orth_transpose_mul_self hV
  have hVVt : D.V * D.Vᵀ = 1 := orth_mul_transpose_self hV
  let V_r : Matrix (Fin n) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hr)
  let T : Matrix (Fin n) (Fin r) ℝ := V_r * D.Vᵀ
  have hVr_gram : V_rᵀ * V_r = 1 := by
    ext a b
    have hab := congrFun (congrFun hUtU (Fin.castLE hr a)) (Fin.castLE hr b)
    simp only [Matrix.mul_apply, transpose_apply, V_r, submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    simpa only [(Fin.castLE_injective hr).eq_iff] using hab
  have hTtT : Tᵀ * T = 1 := by
    calc (V_r * D.Vᵀ)ᵀ * (V_r * D.Vᵀ)
        = D.V * (V_rᵀ * V_r) * D.Vᵀ := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hVr_gram, Matrix.mul_one, hVVt]
  let σ : Fin r → ℝ := fun j ↦ D.s (Fin.cast (Nat.min_eq_right hr).symm j)
  have hUsig : D.U * D.sigmaMatrix = V_r * diagonal σ := by
    ext p j
    rw [Matrix.mul_apply, mul_diagonal, Finset.sum_eq_single (Fin.castLE hr j)]
    · simp only [FullSVD.sigmaMatrix_apply, Fin.val_castLE, ↓reduceDIte, V_r, submatrix_apply,
        id_eq, σ]; rfl
    · intro i _ hi
      have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
      simp [FullSVD.sigmaMatrix_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hPTt : PStar * Tᵀ =
      D.U * diagonal (fun i : Fin n ↦
        if h : i.1 < r then D.s (Fin.cast (Nat.min_eq_right hr).symm ⟨i.1, h⟩) else 0) *
        D.Uᵀ := by
    have h1 : PStar * Tᵀ = T * (D.V * diagonal σ * D.Vᵀ) * Tᵀ := by
      calc PStar * Tᵀ
          = (D.U * D.sigmaMatrix * D.Vᵀ) * (D.V * V_rᵀ) := by
              rw [hP, FullSVD.eval_def]; simp only [T, transpose_mul, transpose_transpose]
        _ = (D.U * D.sigmaMatrix) * (D.Vᵀ * D.V) * V_rᵀ := by simp only [Matrix.mul_assoc]
        _ = V_r * diagonal σ * V_rᵀ := by rw [hVtV, Matrix.mul_one, hUsig]
        _ = (V_r * D.Vᵀ) * (D.V * diagonal σ * D.Vᵀ) * (D.V * V_rᵀ) := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D.Vᵀ D.V, hVtV, Matrix.one_mul]
        _ = T * (D.V * diagonal σ * D.Vᵀ) * Tᵀ := by
              simp only [T, transpose_mul, transpose_transpose]
    exact h1.trans (svd_subspace_conj_eq hr PStar σ)
  have hT_PtP : T * (PStarᵀ * PStar) * Tᵀ = PStar * PStarᵀ := by
    rw [transpose_mul_eq_svd_conj_of_le hr PStar, mul_transpose_eq_svd_conj_of_le hr PStar]
    exact svd_subspace_conj_eq hr PStar _
  have hTt_PPt : Tᵀ * (PStar * PStarᵀ) * T = PStarᵀ * PStar := by
    calc Tᵀ * (PStar * PStarᵀ) * T
        = (Tᵀ * T) * (PStarᵀ * PStar) * (Tᵀ * T) := by
            rw [← hT_PtP]; simp only [Matrix.mul_assoc]
      _ = PStarᵀ * PStar := by rw [hTtT, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hTtT, hPTt, hT_PtP, hTt_PPt⟩

private lemma zero_mem_convexSubdiffOn_regKappa {ρ : ℝ → ℝ} (hρ : IsConcaveRegularizer ρ) :
    (0 : ℝ) ∈ convexSubdiffOn (regInvSlopeDom ρ) (dualPenaltyScalar ρ) (regKappa ρ) := by
  rw [convexSubdiffOn_dualPenaltyScalar_eq hρ (Ici_regKappa_subset_regInvSlopeDom hρ le_rfl)]
  exact ⟨0, le_rfl, (concaveSubdiffIci_zero hρ).symm ▸ le_rfl, neg_zero.symm⟩

/-- First-order descent-direction correspondence between `\eqref{eqn:BM_Wr}` and
`\eqref{eqn:BM_Wn}` (`manuscript.tex:799-819`, proof of Proposition 2). -/
theorem descent_direction_bmFullObj_iff_bmReducedObj {n r : ℕ} (hr : r ≤ n) {ρ : ℝ → ℝ}
    (hρ : IsConcaveRegularizer ρ) (PStar : Matrix (Fin n) (Fin r) ℝ) (lamW z : Fin r → ℝ)
    (hz : ∀ i : Fin r, z i ∈ convexSubdiffOn (regInvSlopeDom ρ) (dualPenaltyScalar ρ) (lamW i)) :
    let D := Matrix.canonicalFullSVD PStar
    let V_r : Matrix (Fin n) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hr)
    let T : Matrix (Fin n) (Fin r) ℝ := V_r * D.Vᵀ
    let Z_r : Matrix (Fin r) (Fin r) ℝ := D.V * diagonal z * D.Vᵀ
    let Z_n : Matrix (Fin n) (Fin n) ℝ := T * Z_r * Tᵀ
    Tᵀ * T = 1 ∧
      T * (PStarᵀ * PStar) * Tᵀ = PStar * PStarᵀ ∧
      Tᵀ * (PStar * PStarᵀ) * T = PStarᵀ * PStar ∧
      Z_r ∈ spectralConvexSubdiff (regInvSlopeDom ρ) (dualPenaltyScalar ρ)
        (svdDualReduced PStar lamW) ∧
      Z_n ∈ spectralConvexSubdiff (regInvSlopeDom ρ) (dualPenaltyScalar ρ)
        (svdDualFull ρ PStar lamW) ∧
      PStar * PStarᵀ + Z_n = T * (PStarᵀ * PStar + Z_r) * Tᵀ ∧
      (∀ (gradPhi : Matrix (Fin n) (Fin n) ℝ) (ΔP : Matrix (Fin n) (Fin r) ℝ)
          (ΔW_r : Matrix (Fin r) (Fin r) ℝ),
        let ΔW_n := T * ΔW_r * Tᵀ
        2 * ⟪(svdDualFull ρ PStar lamW) * PStar + gradPhi * PStar, ΔP⟫_ℝ +
            ⟪PStar * PStarᵀ + Z_n, ΔW_n⟫_ℝ =
          2 * ⟪PStar * (svdDualReduced PStar lamW) + gradPhi * PStar, ΔP⟫_ℝ +
            ⟪PStarᵀ * PStar + Z_r, ΔW_r⟫_ℝ) ∧
      (∀ (gradPhi : Matrix (Fin n) (Fin n) ℝ) (ΔP : Matrix (Fin n) (Fin r) ℝ)
          (ΔW_n : Matrix (Fin n) (Fin n) ℝ),
        let ΔW_r := Tᵀ * ΔW_n * T
        2 * ⟪(svdDualFull ρ PStar lamW) * PStar + gradPhi * PStar, ΔP⟫_ℝ +
            ⟪PStar * PStarᵀ + Z_n, ΔW_n⟫_ℝ =
          2 * ⟪PStar * (svdDualReduced PStar lamW) + gradPhi * PStar, ΔP⟫_ℝ +
            ⟪PStarᵀ * PStar + Z_r, ΔW_r⟫_ℝ) := by
  intro D V_r T Z_r Z_n
  obtain ⟨hTtT, _, hT_PtP, hTt_PPt⟩ := svdSubspaceMap_identities hr PStar
  rcases (FullSVD.isFullSVD_iff D PStar).mp (Matrix.isFullSVD_canonicalFullSVD PStar) with
    ⟨hU, hV, _, _, _⟩
  have hlam_dom : ∀ i : Fin r, lamW i ∈ regInvSlopeDom ρ :=
    fun i ↦ (mem_convexSubdiffOn_iff.mp (hz i)).1
  have hZr_mem : Z_r ∈ spectralConvexSubdiff (regInvSlopeDom ρ) (dualPenaltyScalar ρ)
      (svdDualReduced PStar lamW) :=
    mem_spectralConvexSubdiff_iff.mpr ⟨D.V, lamW, z, orth_transpose_mul_self hV,
      hlam_dom, by rw [svdDualReduced_def], hz, rfl⟩
  have hZn_eq : Z_n =
      D.U * diagonal (fun i : Fin n ↦ if h : i.1 < r then z ⟨i.1, h⟩ else 0) * D.Uᵀ :=
    svd_subspace_conj_eq hr PStar z
  have hZn_mem : Z_n ∈ spectralConvexSubdiff (regInvSlopeDom ρ) (dualPenaltyScalar ρ)
      (svdDualFull ρ PStar lamW) := by
    refine mem_spectralConvexSubdiff_iff.mpr
      ⟨D.U, (fun i : Fin n ↦ if h : i.1 < r then lamW ⟨i.1, h⟩ else regKappa ρ),
        (fun i : Fin n ↦ if h : i.1 < r then z ⟨i.1, h⟩ else 0),
        orth_transpose_mul_self hU, ?_, by rw [svdDualFull_def], ?_, hZn_eq⟩
    · intro i; by_cases hi : i.1 < r
      · simp only [hi, ↓reduceDIte]; exact hlam_dom ⟨i.1, hi⟩
      · simp only [hi, ↓reduceDIte]; exact Ici_regKappa_subset_regInvSlopeDom hρ le_rfl
    · intro i; by_cases hi : i.1 < r
      · simp only [hi, ↓reduceDIte]; exact hz ⟨i.1, hi⟩
      · simp only [hi, ↓reduceDIte]; exact zero_mem_convexSubdiffOn_regKappa hρ
  have hsum_eq : PStar * PStarᵀ + Z_n = T * (PStarᵀ * PStar + Z_r) * Tᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, hT_PtP]
  have hgrad_eq : (svdDualFull ρ PStar lamW) * PStar = PStar * (svdDualReduced PStar lamW) :=
    (mul_svdDualReduced_eq_svdDualFull_mul ρ PStar lamW).symm
  refine ⟨hTtT, hT_PtP, hTt_PPt, hZr_mem, hZn_mem, hsum_eq, ?_, ?_⟩
  · intro gradPhi ΔP ΔW_r
    dsimp only
    have hred : Tᵀ * (T * ΔW_r * Tᵀ) * T = ΔW_r :=
      calc Tᵀ * (T * ΔW_r * Tᵀ) * T = (Tᵀ * T) * ΔW_r * (Tᵀ * T) := by
            simp only [Matrix.mul_assoc]
        _ = ΔW_r := by rw [hTtT, Matrix.one_mul, Matrix.mul_one]
    rw [hgrad_eq, hsum_eq, frobenius_inner_conj_eq_adjoint, hred]
  · intro gradPhi ΔP ΔW_n
    dsimp only
    rw [hgrad_eq, hsum_eq, frobenius_inner_conj_eq_adjoint]

/-! ### 3. Section 2.2: Nonsymmetric Block Dilation and Nuclear Norm Specialization -/

/-- Block-matrix outer product of `stackedFactor P_n P_m` (`manuscript.tex:844-846`):
$P P^\top = \begin{bmatrix} P_n P_n^\top & (P_m P_n^\top)^\top \\
P_m P_n^\top & P_m P_m^\top \end{bmatrix}$. -/
theorem stackedFactor_mul_transpose {m n r : Type*} [Fintype r] (P_n : Matrix n r ℝ)
    (P_m : Matrix m r ℝ) :
    stackedFactor P_n P_m * (stackedFactor P_n P_m)ᵀ =
      blockPSDMatrix (P_n * P_nᵀ) (P_m * P_mᵀ) (P_m * P_nᵀ) := by
  rw [blockPSDMatrix_def]
  ext (i | j) (i' | j') <;>
    simp only [Matrix.mul_apply, transpose_apply, stackedFactor_inl, stackedFactor_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Reduced Gram matrix of `stackedFactor P_n P_m` (`manuscript.tex:846`):
$P^\top P = P_m^\top P_m + P_n^\top P_n$. -/
theorem transpose_mul_stackedFactor {m n r : Type*} [Fintype m] [Fintype n]
    (P_n : Matrix n r ℝ) (P_m : Matrix m r ℝ) :
    (stackedFactor P_n P_m)ᵀ * stackedFactor P_n P_m = P_mᵀ * P_m + P_nᵀ * P_n := by
  ext k₁ k₂
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, stackedFactor_inl,
    stackedFactor_inr, Matrix.add_apply]
  ring

/-- Rank-preserving positive semidefinite block dilation (Liu et al., `manuscript.tex:830`):
every $X \in \mathbb{R}^{m \times n}$ embeds into a PSD block matrix
$\begin{bmatrix} G & X^\top \\ X & B \end{bmatrix}$ of rank $\mathrm{rank}(X)$ and trace
$2 \|X\|_*$. -/
theorem exists_blockPSDMatrix_rank_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (G_mat : Matrix (Fin n) (Fin n) ℝ) (B_mat : Matrix (Fin m) (Fin m) ℝ),
      (blockPSDMatrix G_mat B_mat X).PosSemidef ∧
      (blockPSDMatrix G_mat B_mat X).rank = X.rank ∧
      (blockPSDMatrix G_mat B_mat X).trace = 2 * Matrix.nuclearNorm X := by
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := Matrix.exists_compactSVD_pos X
  let P_m : Matrix (Fin m) (Fin X.rank) ℝ := Matrix.of fun i k ↦ U i k * √(σ k)
  let P_n : Matrix (Fin n) (Fin X.rank) ℝ := Matrix.of fun j k ↦ V j k * √(σ k)
  let P : Matrix (Fin n ⊕ Fin m) (Fin X.rank) ℝ := stackedFactor P_n P_m
  have hPmPn : P_m * P_nᵀ = X := by
    ext i j
    rw [Matrix.mul_apply]
    conv_rhs => rw [hX, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_diagonal, transpose_apply, P_m, P_n, of_apply]
    calc U i k * √(σ k) * (V j k * √(σ k)) = U i k * (√(σ k) * √(σ k)) * V j k := by ring
      _ = U i k * σ k * V j k := by rw [Real.mul_self_sqrt (hσ k).le]
  have hblock : blockPSDMatrix (P_n * P_nᵀ) (P_m * P_mᵀ) X = P * Pᵀ := by
    rw [stackedFactor_mul_transpose P_n P_m, hPmPn]
  have hgram_eq {p : ℕ} (Q : Matrix (Fin p) (Fin X.rank) ℝ) (hQ : Qᵀ * Q = 1) :
      (Matrix.of fun i k ↦ Q i k * √(σ k))ᵀ * (Matrix.of fun i k ↦ Q i k * √(σ k)) =
        diagonal σ := by
    ext a b
    have hab := congrFun (congrFun hQ a) b
    simp only [Matrix.mul_apply, transpose_apply, of_apply, diagonal_apply] at hab ⊢
    have hsum : (∑ i : Fin p, Q i a * √(σ a) * (Q i b * √(σ b))) =
        √(σ a) * √(σ b) * ∑ i : Fin p, Q i a * Q i b := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hab, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp [Real.mul_self_sqrt (hσ a).le]
    · simp [h]
  have hPtP : Pᵀ * P = diagonal (fun k ↦ 2 * σ k) := by
    rw [transpose_mul_stackedFactor P_n P_m, hgram_eq U hU, hgram_eq V hV]
    ext a b; by_cases h : a = b <;> simp [h, two_mul]
  have hrank_PtP : (Pᵀ * P).rank = X.rank := by
    rw [hPtP, Matrix.rank_diagonal]
    simp [fun k : Fin X.rank ↦ mul_ne_zero two_ne_zero (hσ k).ne']
  have hrank : (P * Pᵀ).rank = X.rank := by
    rw [Matrix.rank_self_mul_transpose P]
    have hle := Matrix.rank_mul_le_right Pᵀ P
    rw [hrank_PtP] at hle
    exact le_antisymm (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width P) hle
  have hnn : Matrix.nuclearNorm X = ∑ k : Fin X.rank, σ k := by
    conv_lhs => rw [hX]
    exact Matrix.nuclearNorm_of_svd hU hV (fun k ↦ (hσ k).le)
  have htr : (P * Pᵀ).trace = 2 * Matrix.nuclearNorm X := by
    rw [Matrix.trace_mul_comm, hPtP, Matrix.trace_diagonal, hnn, Finset.mul_sum]
  refine ⟨P_n * P_nᵀ, P_m * P_mᵀ, hblock ▸ posSemidef_mul_transpose_self P,
    hblock ▸ hrank, hblock ▸ htr⟩

/-- Exact objective equivalence between the reduced Burer--Monteiro objective applied to the
stacked factor `stackedFactor P_n P_m` (reindexed by `finSumFinEquiv`) and the rectangular
Burer--Monteiro objective `rectFactorObj` (`\label{eqn:genAltMin}`, `manuscript.tex:850`). -/
theorem bmReducedObj_stackedFactor_eq_rectFactorObj {m n r : ℕ} (g : ℝ → ℝ)
    (ψ : Matrix (Fin m) (Fin n) ℝ → ℝ) (P_m : Matrix (Fin m) (Fin r) ℝ)
    (P_n : Matrix (Fin n) (Fin r) ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    let P : Matrix (Fin (n + m)) (Fin r) ℝ :=
      (stackedFactor P_n P_m).submatrix finSumFinEquiv.symm id
    let φ : Matrix (Fin (n + m)) (Fin (n + m)) ℝ → ℝ :=
      fun Z ↦ ψ (Z.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inl))
    bmReducedObj g φ P W = rectFactorObj g ψ P_m P_n W := by
  intro P φ
  have hPtP : Pᵀ * P = P_mᵀ * P_m + P_nᵀ * P_n := by
    rw [← transpose_mul_stackedFactor P_n P_m]
    ext k₁ k₂
    simp only [Matrix.mul_apply, transpose_apply, P, submatrix_apply, id_eq]
    exact (Equiv.sum_comp finSumFinEquiv
      fun a : Fin (n + m) ↦
        stackedFactor P_n P_m (finSumFinEquiv.symm a) k₁ *
          stackedFactor P_n P_m (finSumFinEquiv.symm a) k₂).symm.trans
      (by simp)
  have hPPt : (P * Pᵀ).submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inl) =
      P_m * P_nᵀ := by
    ext i j
    simp only [submatrix_apply, Function.comp_apply, Matrix.mul_apply, transpose_apply, P, id_eq,
      Equiv.symm_apply_apply, stackedFactor_inr, stackedFactor_inl]
  rw [bmReducedObj_def, rectFactorObj_def, hPtP]
  dsimp only [φ]
  rw [hPPt]

/-- Nuclear-norm specialization of the rectangular and block-PSD formulations (`W = I`, `g = 0`,
`manuscript.tex:136-143, 856-862`):
1. `rectFactorObj (fun _ ↦ 0) (quadLoss A b β) P_m P_n 1` equals
   `‖P_m‖ ^ 2 + ‖P_n‖ ^ 2 + (β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2`.
2. `2 * Matrix.nuclearNorm (P_m * P_nᵀ) ≤ ‖P_m‖ ^ 2 + ‖P_n‖ ^ 2`, with equality attained for
   every matrix `X` of `X.rank ≤ r`.
3. For every `G_mat`, `B_mat`, `X` with `(blockPSDMatrix G_mat B_mat X).PosSemidef`,
   `2 * Matrix.nuclearNorm X ≤ (blockPSDMatrix G_mat B_mat X).trace`, with equality attained for
   every `X`. -/
theorem nuclearNorm_rectFactor_eq {m n r : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (A : Matrix (Fin m) (Fin n) ℝ → E) (b : E) (β : ℝ) :
    (∀ (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ),
      rectFactorObj (fun _ ↦ 0) (quadLoss A b β) P_m P_n 1 =
        ‖P_m‖ ^ 2 + ‖P_n‖ ^ 2 + (β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2 ∧
      2 * Matrix.nuclearNorm (P_m * P_nᵀ) ≤ ‖P_m‖ ^ 2 + ‖P_n‖ ^ 2) ∧
    (∀ X : Matrix (Fin m) (Fin n) ℝ, X.rank ≤ r →
      ∃ (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ),
        P_m * P_nᵀ = X ∧
        ‖P_m‖ ^ 2 + ‖P_n‖ ^ 2 = 2 * Matrix.nuclearNorm X ∧
        rectFactorObj (fun _ ↦ 0) (quadLoss A b β) P_m P_n 1 =
          2 * Matrix.nuclearNorm X + (β / 2) * ‖A X - b‖ ^ 2) ∧
    (∀ (X : Matrix (Fin m) (Fin n) ℝ) (G_mat : Matrix (Fin n) (Fin n) ℝ)
        (B_mat : Matrix (Fin m) (Fin m) ℝ),
      (blockPSDMatrix G_mat B_mat X).PosSemidef →
      2 * Matrix.nuclearNorm X ≤ (blockPSDMatrix G_mat B_mat X).trace) ∧
    (∀ X : Matrix (Fin m) (Fin n) ℝ,
      ∃ (G_mat : Matrix (Fin n) (Fin n) ℝ) (B_mat : Matrix (Fin m) (Fin m) ℝ),
        (blockPSDMatrix G_mat B_mat X).PosSemidef ∧
        (blockPSDMatrix G_mat B_mat X).trace = 2 * Matrix.nuclearNorm X) := by
  have hobj (P_m : Matrix (Fin m) (Fin r) ℝ) (P_n : Matrix (Fin n) (Fin r) ℝ) :
      rectFactorObj (fun _ ↦ 0) (quadLoss A b β) P_m P_n 1 =
        ‖P_m‖ ^ 2 + ‖P_n‖ ^ 2 + (β / 2) * ‖A (P_m * P_nᵀ) - b‖ ^ 2 := by
    have hspec : spectralSum (fun _ ↦ (0 : ℝ)) (1 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
      rw [spectralSum_of_isHermitian _ Matrix.isHermitian_one]; simp
    have hnorm_sq {p : ℕ} (P : Matrix (Fin p) (Fin r) ℝ) :
        ⟪Pᵀ * P, (1 : Matrix (Fin r) (Fin r) ℝ)⟫_ℝ = ‖P‖ ^ 2 := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        transpose_mul, transpose_transpose, Matrix.mul_one, ← real_inner_self_eq_norm_sq,
        frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        Matrix.trace_mul_comm]
    rw [rectFactorObj_def, quadLoss_def, hspec, add_zero, inner_add_left, hnorm_sq P_m,
      hnorm_sq P_n]
  refine ⟨fun P_m P_n ↦ ⟨hobj P_m P_n, ?_⟩, fun X hr ↦ ?_,
    fun X G_mat B_mat hpsd ↦ ?_, fun X ↦ ?_⟩
  · linarith [Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose
      (X := P_m * P_nᵀ) (L := P_m) (R := P_n) rfl]
  · obtain ⟨P_m, P_n, hmul, hnorm⟩ :=
      Matrix.exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm X hr
    refine ⟨P_m, P_n, hmul, by linarith, ?_⟩
    rw [hobj P_m P_n, hmul]; linarith
  · rw [blockPSDMatrix_def] at hpsd ⊢
    have hpsd' : (Matrix.fromBlocks G_mat Xᵀ Xᵀᵀ B_mat).PosSemidef := by
      simpa only [Matrix.transpose_transpose] using hpsd
    have hle := Matrix.nuclearNorm_le_half_trace_add_of_posSemidef_fromBlocks hpsd'
    rw [Matrix.nuclearNorm_transpose] at hle
    have htr : (Matrix.fromBlocks G_mat Xᵀ X B_mat).trace = G_mat.trace + B_mat.trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₂]
    linarith
  · obtain ⟨G_mat, B_mat, hpsd, htr⟩ :=
      Matrix.exists_posSemidef_fromBlocks_half_trace_eq_nuclearNorm Xᵀ
    rw [Matrix.nuclearNorm_transpose] at htr
    refine ⟨G_mat, B_mat, ?_, ?_⟩
    · simpa only [blockPSDMatrix_def, Matrix.transpose_transpose] using hpsd
    · rw [blockPSDMatrix_def]
      have htr_blocks :
          (Matrix.fromBlocks G_mat Xᵀ X B_mat).trace = G_mat.trace + B_mat.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
      linarith

end Papers.arxiv_2006_07702
