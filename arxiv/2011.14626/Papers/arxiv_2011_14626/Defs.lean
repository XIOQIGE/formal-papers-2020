module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Frank de Hoog, "Low rank
   approximation of positive semi-definite symmetric matrices using Gaussian elimination and
   volume sampling", arXiv:2011.14626, https://arxiv.org/abs/2011.14626. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Spectral Truncation, Nuclear Norm, and Volume-Sampling CUR Definitions

Core definitions and foundational Section 1 and Section 2 properties for volume-sampling CUR
low-rank approximation of real symmetric positive semidefinite matrices (`arXiv:2011.14626v1`,
`arXiv:2011.14626`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2011.14626».sortedEigenvalues`: Eigenvalues of a real symmetric `n × n` matrix
  ordered nonincreasingly (`λ₁ ≥ ⋯ ≥ λₙ`).
* `Papers.«arxiv-2011.14626».sortedEigenvectorOrthogonal`: Orthogonal matrix of eigenvectors
  associated with `sortedEigenvalues`.
* `Papers.«arxiv-2011.14626».exists_compact_evd`: Compact rank-`r` eigenvalue decomposition
  `M = Q * diagonal λ * Qᵀ` with `Qᵀ * Q = 1` and strictly positive nonincreasing `λ`.
* `Papers.«arxiv-2011.14626».optimalApprox`: Truncated rank-`k` spectral approximation `Mₖ`.
* `Papers.«arxiv-2011.14626».nuclearNorm_posSemidef_eq_sum_sortedEigenvalues`: Nuclear norm of a
  positive semidefinite matrix equals the sum of its eigenvalues (and its trace).
* `Papers.«arxiv-2011.14626».nuclearNorm_optimalApprox_sub_eq`: Nuclear-norm error of `Mₖ` equals
  the tail eigenvalue sum `∑_{i ≥ k} λᵢ`, and achieves the Eckart–Young–Mirsky minimum over all
  matrices of rank at most `k` (`nuclearNorm_optimalApprox_sub_le`).
* `Papers.«arxiv-2011.14626».permConj`, `blockA`, `blockB`, `blockC`, `curApprox`,
  `volSampleProb`, `expectedCurError`: Permutation-conjugated matrix `M(ω) = P_ω M P_ωᵀ`, its
  `k × k` / `(n - k) × k` / `(n - k) × (n - k)` blocks, CUR / Nyström approximation `M̂ₖ(ω)`,
  volume-sampling probability `pₖ(ω)`, and expected nuclear-norm error.
* `Papers.«arxiv-2011.14626».esymmVec`: Elementary symmetric polynomial `eₖ(λ₁, …, λₙ)` on
  finite real vectors via `Multiset.esymm`.

## Source correspondence

* `main.tex` (`arXiv:2011.14626v1`), Section 1 (Eqs. (1)–(5)) and Section 2 (Eqs. (6)–(7)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14626

open Matrix BigOperators

/-! ### Nonincreasing eigenvalues and spectral approximation (Section 1) -/

/-- Nonincreasingly ordered eigenvalues `λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{n-1}` of a real symmetric `n × n`
matrix `M`. -/
noncomputable def sortedEigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : Fin n → ℝ :=
  fun i ↦ hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

theorem sortedEigenvalues_def {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    sortedEigenvalues hM = fun i ↦ hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  rfl

@[simp]
theorem sortedEigenvalues_apply {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (i : Fin n) :
    sortedEigenvalues hM i = hM.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  rfl

/-- The sequence `sortedEigenvalues hM` is nonincreasing (`Antitone`). -/
theorem sortedEigenvalues_antitone {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : Antitone (sortedEigenvalues hM) := by
  intro i j hij
  exact hM.eigenvalues₀_antitone (by simpa using hij)

/-- Orthonormal basis of `EuclideanSpace ℝ (Fin n)` consisting of eigenvectors of `M` ordered to
match `sortedEigenvalues hM`. -/
noncomputable def sortedEigenvectorBasis {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  ((isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace).reindex
    (Fin.castOrderIso (Fintype.card_fin n)).toEquiv

theorem sortedEigenvectorBasis_def {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    sortedEigenvectorBasis hM =
      ((isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace).reindex
        (Fin.castOrderIso (Fintype.card_fin n)).toEquiv := by
  rfl

/-- Orthogonal matrix `U` whose columns form `sortedEigenvectorBasis hM`. -/
noncomputable def sortedEigenvectorOrthogonal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ sortedEigenvectorBasis hM j i

theorem sortedEigenvectorOrthogonal_def {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    sortedEigenvectorOrthogonal hM =
      Matrix.of fun i j ↦ sortedEigenvectorBasis hM j i := by
  rfl

@[simp]
theorem sortedEigenvectorOrthogonal_apply {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (i j : Fin n) :
    sortedEigenvectorOrthogonal hM i j = sortedEigenvectorBasis hM j i := by
  rfl

private theorem sortedEigenvectorBasis_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (j : Fin n) :
    M *ᵥ (sortedEigenvectorBasis hM j) =
      sortedEigenvalues hM j • (sortedEigenvectorBasis hM j : Fin n → ℝ) := by
  have h := congr_arg WithLp.ofLp ((isSymmetric_toEuclideanLin_iff.mpr hM).apply_eigenvectorBasis
    finrank_euclideanSpace (Fin.cast (Fintype.card_fin n).symm j))
  have hre : sortedEigenvectorBasis hM j =
      (isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace
        (Fin.cast (Fintype.card_fin n).symm j) := by
    rw [sortedEigenvectorBasis, OrthonormalBasis.reindex_apply]
    rfl
  rw [hre]
  ext i
  simpa only [sortedEigenvalues, Matrix.IsHermitian.eigenvalues₀, Matrix.toLpLin_apply,
    WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id_eq] using congr_fun h i

/-- The columns of `sortedEigenvectorOrthogonal hM` are orthonormal: `Uᵀ * U = 1`. -/
theorem sortedEigenvectorOrthogonal_transpose_mul_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    (sortedEigenvectorOrthogonal hM)ᵀ * sortedEigenvectorOrthogonal hM = 1 := by
  ext i j
  have horth := (sortedEigenvectorBasis hM).orthonormal
  rw [orthonormal_iff_ite] at horth
  have h1 := horth i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  simpa [Matrix.mul_apply, dotProduct, mul_comm, Matrix.one_apply] using h1

/-- The rows of `sortedEigenvectorOrthogonal hM` are orthonormal: `U * Uᵀ = 1`. -/
theorem sortedEigenvectorOrthogonal_mul_transpose_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    sortedEigenvectorOrthogonal hM * (sortedEigenvectorOrthogonal hM)ᵀ = 1 :=
  mul_eq_one_comm.mp (sortedEigenvectorOrthogonal_transpose_mul_self hM)

/-- Full spectral decomposition `M = U * diagonal (sortedEigenvalues hM) * Uᵀ` of a real symmetric
matrix `M`. -/
theorem spectral_decomp_sorted {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    M = sortedEigenvectorOrthogonal hM * diagonal (sortedEigenvalues hM) *
      (sortedEigenvectorOrthogonal hM)ᵀ := by
  suffices h : M * sortedEigenvectorOrthogonal hM =
      sortedEigenvectorOrthogonal hM * diagonal (sortedEigenvalues hM) by
    calc M
        = M * (sortedEigenvectorOrthogonal hM * (sortedEigenvectorOrthogonal hM)ᵀ) := by
          rw [sortedEigenvectorOrthogonal_mul_transpose_self, Matrix.mul_one]
      _ = (M * sortedEigenvectorOrthogonal hM) * (sortedEigenvectorOrthogonal hM)ᵀ := by
          rw [Matrix.mul_assoc]
      _ = sortedEigenvectorOrthogonal hM * diagonal (sortedEigenvalues hM) *
            (sortedEigenvectorOrthogonal hM)ᵀ := by
          rw [h]
  ext i j
  have hj := congr_fun (sortedEigenvectorBasis_mulVec hM j) i
  rw [Matrix.mul_diagonal]
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hj

/-- The multiset of `sortedEigenvalues hM` agrees with the multiset of `hM.eigenvalues`. -/
theorem multiset_sortedEigenvalues_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    Finset.univ.val.map (sortedEigenvalues hM) = Finset.univ.val.map hM.eigenvalues := by
  let e : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans
      (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
  have he : ∀ i : Fin n, hM.eigenvalues i = sortedEigenvalues hM (e i) := by
    intro i
    simp [e, Matrix.IsHermitian.eigenvalues, sortedEigenvalues, Fin.castOrderIso]
  calc Finset.univ.val.map (sortedEigenvalues hM)
      = ((Finset.univ : Finset (Fin n)).map e.toEmbedding).val.map (sortedEigenvalues hM) := by
        rw [Finset.map_univ_equiv]
    _ = Finset.univ.val.map (fun i ↦ sortedEigenvalues hM (e i)) := by
        rw [Finset.map_val, Multiset.map_map]; rfl
    _ = Finset.univ.val.map hM.eigenvalues :=
        congr_arg (fun f ↦ Finset.univ.val.map f) (funext fun i ↦ (he i).symm)

/-- For a positive semidefinite matrix `M`, every `sortedEigenvalues hM.1 i` is nonnegative. -/
theorem sortedEigenvalues_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (i : Fin n) : 0 ≤ sortedEigenvalues hM.1 i := by
  have hmem : sortedEigenvalues hM.1 i ∈ Finset.univ.val.map hM.1.eigenvalues := by
    rw [← multiset_sortedEigenvalues_eq hM.1]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
  rw [← hj]
  exact hM.eigenvalues_nonneg j

/-- The rank of a real symmetric matrix equals the number of nonzero `sortedEigenvalues`. -/
theorem rank_eq_card_sortedEigenvalues_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    M.rank = (Finset.univ.filter fun i : Fin n ↦ sortedEigenvalues hM i ≠ 0).card := by
  have h1 : M.rank = Fintype.card {i : Fin n // hM.eigenvalues i ≠ 0} :=
    hM.rank_eq_card_non_zero_eigs
  rw [h1, Fintype.card_subtype]
  have hm := congr_arg (fun s : Multiset ℝ ↦ (s.filter (· ≠ 0)).card)
    (multiset_sortedEigenvalues_eq hM)
  rw [Multiset.filter_map, Multiset.filter_map] at hm
  simp only [Function.comp_def, ← Finset.filter_val, Multiset.card_map, Finset.card_def] at hm ⊢
  exact hm.symm

/-- For a positive semidefinite matrix `M`, `sortedEigenvalues hM.1 i > 0` holds if and only if
`(i : ℕ) < M.rank`. -/
theorem sortedEigenvalues_pos_iff_lt_rank {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (i : Fin n) :
    0 < sortedEigenvalues hM.1 i ↔ (i : ℕ) < M.rank := by
  rw [rank_eq_card_sortedEigenvalues_ne_zero hM.1]
  have hnn : ∀ j : Fin n, 0 ≤ sortedEigenvalues hM.1 j := sortedEigenvalues_nonneg hM
  have hant : Antitone (sortedEigenvalues hM.1) := sortedEigenvalues_antitone hM.1
  constructor
  · intro hpos
    have hsub : Finset.Iic i ⊆
        Finset.univ.filter (fun j : Fin n ↦ sortedEigenvalues hM.1 j ≠ 0) := by
      intro j hj
      simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hij : sortedEigenvalues hM.1 i ≤ sortedEigenvalues hM.1 j := hant hj
      linarith
    have hcard := Finset.card_le_card hsub
    simp only [Fin.card_Iic] at hcard
    omega
  · intro hlt
    by_contra hle
    push Not at hle
    have hzero : ∀ j : Fin n, i ≤ j → sortedEigenvalues hM.1 j = 0 := by
      intro j hij
      have hle' : sortedEigenvalues hM.1 j ≤ sortedEigenvalues hM.1 i := hant hij
      linarith [hnn j]
    have hsub : Finset.univ.filter (fun j : Fin n ↦ sortedEigenvalues hM.1 j ≠ 0) ⊆
        Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hj ⊢
      by_contra hge
      push Not at hge
      exact hj (hzero j hge)
    have hcard := Finset.card_le_card hsub
    simp only [Fin.card_Iio] at hcard
    omega

/-- Compact rank-`r` eigenvalue decomposition of a real positive semidefinite `n × n` matrix `M`
of rank `r`: `M = Q * diagonal λ * Qᵀ` where `Q` is `n × r` with orthonormal columns (`Qᵀ * Q = 1`)
and `λ` is nonincreasing and strictly positive. -/
theorem exists_compact_evd {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    ∃ (Q : Matrix (Fin n) (Fin M.rank) ℝ) (lam : Fin M.rank → ℝ),
      Qᵀ * Q = 1 ∧ Antitone lam ∧ (∀ i, 0 < lam i) ∧
      M = Q * diagonal lam * Qᵀ := by
  have hrn : M.rank ≤ n := by
    rw [rank_eq_card_sortedEigenvalues_ne_zero hM.1]
    exact (Finset.card_le_univ _).trans (by simp)
  let emb : Fin M.rank → Fin n := Fin.castLE hrn
  let Q : Matrix (Fin n) (Fin M.rank) ℝ :=
    (sortedEigenvectorOrthogonal hM.1).submatrix id emb
  let lam : Fin M.rank → ℝ := fun i ↦ sortedEigenvalues hM.1 (emb i)
  refine ⟨Q, lam, ?_, ?_, ?_, ?_⟩
  · ext i j
    have horth := congr_fun (congr_fun (sortedEigenvectorOrthogonal_transpose_mul_self hM.1)
      (emb i)) (emb j)
    have hinj : emb i = emb j ↔ i = j := (Fin.castLE_injective hrn).eq_iff
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, hinj] using horth
  · intro i j hij
    exact sortedEigenvalues_antitone hM.1 (by simpa [emb] using hij)
  · intro i
    exact (sortedEigenvalues_pos_iff_lt_rank hM (emb i)).mpr i.isLt
  · refine (spectral_decomp_sorted hM.1).trans ?_
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, Q, lam,
      Matrix.submatrix_apply, id_eq]
    have hsplit : ∀ j : Fin n, ¬ (j : ℕ) < M.rank → sortedEigenvalues hM.1 j = 0 := by
      intro j hj
      have hnn := sortedEigenvalues_nonneg hM j
      have hnp : ¬ 0 < sortedEigenvalues hM.1 j :=
        mt (sortedEigenvalues_pos_iff_lt_rank hM j).mp hj
      linarith
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image]
      intro i _ j _ hij; exact Fin.castLE_injective hrn hij
    · intro j _ hj
      have hj' : ¬ (j : ℕ) < M.rank := by
        intro hlt
        exact hj (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
      have hz := hsplit j hj'
      simp [sortedEigenvalues_apply] at hz
      simp [hz]

/-- Truncated rank-`k` spectral approximation `Mₖ` obtained by retaining the top `k` eigenvalues
in `sortedEigenvalues hM` and setting the remaining eigenvalues to zero. -/
noncomputable def optimalApprox {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  sortedEigenvectorOrthogonal hM *
    diagonal (fun i : Fin n ↦ if (i : ℕ) < k then sortedEigenvalues hM i else 0) *
    (sortedEigenvectorOrthogonal hM)ᵀ

theorem optimalApprox_def {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (k : ℕ) :
    optimalApprox hM k =
      sortedEigenvectorOrthogonal hM *
        diagonal (fun i : Fin n ↦ if (i : ℕ) < k then sortedEigenvalues hM i else 0) *
        (sortedEigenvectorOrthogonal hM)ᵀ := by
  rfl

/-- The truncated spectral approximation `optimalApprox hM k` is symmetric (`IsHermitian`). -/
theorem optimalApprox_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (k : ℕ) : (optimalApprox hM k).IsHermitian := by
  change (optimalApprox hM k)ᵀ = optimalApprox hM k
  simp [optimalApprox, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.diagonal_transpose]

/-- The truncated spectral approximation `optimalApprox hM k` has rank at most `k`. -/
theorem optimalApprox_rank_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (k : ℕ) : (optimalApprox hM k).rank ≤ k := by
  let d : Fin n → ℝ := fun i ↦ if (i : ℕ) < k then sortedEigenvalues hM i else 0
  calc (optimalApprox hM k).rank
      ≤ (sortedEigenvectorOrthogonal hM * diagonal d).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (diagonal d).rank := Matrix.rank_mul_le_right _ _
    _ ≤ k := by
      let r := min k n
      let L : Matrix (Fin n) (Fin r) ℝ :=
        Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then d i else 0
      let R : Matrix (Fin r) (Fin n) ℝ :=
        Matrix.of fun j i ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
      have hLR : diagonal d = L * R := by
        ext i j
        simp only [diagonal_apply, Matrix.mul_apply, L, R, Matrix.of_apply]
        by_cases hij : i = j
        · subst hij
          by_cases hik : (i : ℕ) < k
          · have hir : (i : ℕ) < r := lt_min hik i.isLt
            rw [Finset.sum_eq_single ⟨i, hir⟩]
            · simp
            · intro b _ hb
              have hne : (i : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
              simp [hne]
            · simp
          · simp [d, hik]
        · simp only [hij, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro b _
          by_cases hib : (i : ℕ) = (b : ℕ)
          · have hjb : (j : ℕ) ≠ (b : ℕ) := fun h ↦ hij (Fin.ext (hib.trans h.symm))
            simp [hjb]
          · simp [hib]
      rw [hLR]
      exact (Matrix.rank_mul_le_left L R).trans
        ((Matrix.rank_le_width L).trans (by simp [r]))

/-- For a positive semidefinite matrix `M`, the nuclear norm equals the sum of its eigenvalues. -/
theorem nuclearNorm_posSemidef_eq_sum_sortedEigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    M.nuclearNorm = ∑ i : Fin n, sortedEigenvalues hM.1 i := by
  have hspec := spectral_decomp_sorted hM.1
  have h1 : M.nuclearNorm =
      (sortedEigenvectorOrthogonal hM.1 * diagonal (sortedEigenvalues hM.1) *
        (sortedEigenvectorOrthogonal hM.1)ᵀ).nuclearNorm :=
    congr_arg Matrix.nuclearNorm hspec
  rw [h1]
  exact Matrix.nuclearNorm_of_svd
    (sortedEigenvectorOrthogonal_transpose_mul_self hM.1)
    (sortedEigenvectorOrthogonal_transpose_mul_self hM.1)
    (sortedEigenvalues_nonneg hM)

/-- For a positive semidefinite matrix `M`, the nuclear norm equals its trace. -/
theorem nuclearNorm_posSemidef_eq_trace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    M.nuclearNorm = M.trace := by
  rw [nuclearNorm_posSemidef_eq_sum_sortedEigenvalues hM, hM.1.trace_eq_sum_eigenvalues]
  have hm := congr_arg Multiset.sum (multiset_sortedEigenvalues_eq hM.1)
  simpa [Finset.sum] using hm

/-- For a positive semidefinite matrix `M`, the nuclear-norm error of the rank-`k` spectral
truncation `optimalApprox hM.1 k` equals the sum of the trailing eigenvalues `∑_{i ≥ k} λᵢ`. -/
theorem nuclearNorm_optimalApprox_sub_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (k : ℕ) :
    (optimalApprox hM.1 k - M).nuclearNorm =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)), sortedEigenvalues hM.1 i := by
  have hdiff : M - optimalApprox hM.1 k =
      sortedEigenvectorOrthogonal hM.1 *
        diagonal (fun i : Fin n ↦ if (i : ℕ) < k then 0 else sortedEigenvalues hM.1 i) *
        (sortedEigenvectorOrthogonal hM.1)ᵀ := by
    have hspec := spectral_decomp_sorted hM.1
    calc M - optimalApprox hM.1 k
        = sortedEigenvectorOrthogonal hM.1 * diagonal (sortedEigenvalues hM.1) *
            (sortedEigenvectorOrthogonal hM.1)ᵀ -
          sortedEigenvectorOrthogonal hM.1 *
            diagonal (fun i : Fin n ↦ if (i : ℕ) < k then sortedEigenvalues hM.1 i else 0) *
            (sortedEigenvectorOrthogonal hM.1)ᵀ :=
          congr_arg (· - optimalApprox hM.1 k) hspec
      _ = sortedEigenvectorOrthogonal hM.1 *
            diagonal (fun i : Fin n ↦ if (i : ℕ) < k then 0 else sortedEigenvalues hM.1 i) *
            (sortedEigenvectorOrthogonal hM.1)ᵀ := by
          rw [← sub_mul, ← mul_sub]
          congr 2
          ext a b
          by_cases hab : a = b
          · subst hab; simp only [Matrix.sub_apply, diagonal_apply_eq]; split_ifs <;> ring
          · simp [diagonal_apply_ne _ hab]
  rw [← Matrix.nuclearNorm_neg, neg_sub, hdiff,
    Matrix.nuclearNorm_of_svd (sortedEigenvectorOrthogonal_transpose_mul_self hM.1)
      (sortedEigenvectorOrthogonal_transpose_mul_self hM.1)
      (fun i ↦ ite_nonneg le_rfl (sortedEigenvalues_nonneg hM i))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : (i : ℕ) < k
  · have hnk : ¬ k ≤ (i : ℕ) := by omega
    simp [hik, hnk]
  · have hk : k ≤ (i : ℕ) := by omega
    simp [hik, hk]

/-- Singular values of a positive semidefinite matrix `M` agree with `sortedEigenvalues hM.1`. -/
theorem singularValues_posSemidef_eq_sortedEigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (i : Fin n) :
    M.toEuclideanLin.singularValues i = sortedEigenvalues hM.1 i := by
  have hadj : LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin =
      (M * M).toEuclideanLin := by
    have hsym : LinearMap.adjoint M.toEuclideanLin = M.toEuclideanLin :=
      (isSymmetric_toEuclideanLin_iff.mpr hM.1).adjoint_eq
    ext x j
    simp [hsym, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have heig : ∀ j : Fin n,
      (LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin) (sortedEigenvectorBasis hM.1 j) =
        ((sortedEigenvalues hM.1 j ^ 2 : ℝ)) • sortedEigenvectorBasis hM.1 j := by
    intro j
    rw [hadj]
    ext a
    have hj := sortedEigenvectorBasis_mulVec hM.1 j
    have hj2 : (M * M) *ᵥ sortedEigenvectorBasis hM.1 j =
        (sortedEigenvalues hM.1 j ^ 2) • (sortedEigenvectorBasis hM.1 j : Fin n → ℝ) := by
      rw [← Matrix.mulVec_mulVec, hj, Matrix.mulVec_smul, hj, smul_smul, sq]
    simpa [Matrix.toLpLin_apply] using congr_fun hj2 a
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    M.toEuclideanLin (sortedEigenvectorBasis hM.1)
    (fun a b hab ↦ pow_le_pow_left₀ (sortedEigenvalues_nonneg hM b)
      (sortedEigenvalues_antitone hM.1 hab) 2)
    heig i
  have hnn1 : 0 ≤ M.toEuclideanLin.singularValues i := M.toEuclideanLin.singularValues_nonneg i
  have hnn2 : 0 ≤ sortedEigenvalues hM.1 i := sortedEigenvalues_nonneg hM i
  nlinarith [sq_nonneg (M.toEuclideanLin.singularValues i - sortedEigenvalues hM.1 i)]

/-- Eckart–Young–Mirsky optimality in nuclear norm: among all `n × n` real matrices `B` of rank at
most `k`, `optimalApprox hM.1 k` minimizes `(B - M).nuclearNorm`. -/
theorem nuclearNorm_optimalApprox_sub_le {n : ℕ} {M B : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {k : ℕ} (hB : B.rank ≤ k) :
    (optimalApprox hM.1 k - M).nuclearNorm ≤ (B - M).nuclearNorm := by
  rw [nuclearNorm_optimalApprox_sub_eq hM k, ← Matrix.nuclearNorm_neg (B - M), neg_sub,
    Matrix.nuclearNorm_eq_sum_singularValues]
  by_cases hkn : n ≤ k
  · have hemp : Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)) = ∅ := by
      ext i; simp; omega
    rw [hemp, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ ↦ (M - B).toEuclideanLin.singularValues_nonneg i
  · push Not at hkn
    let TB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      B.toEuclideanLin.toContinuousLinearMap
    let TE : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (M - B).toEuclideanLin.toContinuousLinearMap
    let TM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      M.toEuclideanLin.toContinuousLinearMap
    have hsum : TM = TB + TE := by
      ext x i
      simp [TM, TB, TE, Matrix.toLpLin_apply]
    have hBrank : (TB : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).rank ≤ k := by
      have hfr : Module.finrank ℝ (LinearMap.range B.toEuclideanLin) = B.rank := by
        let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
        have hcomp : B.toEuclideanLin = e.symm.toLinearMap ∘ₗ (B.mulVecLin ∘ₗ e.toLinearMap) :=
          rfl
        rw [hcomp, LinearMap.range_comp, LinearEquiv.finrank_map_eq,
          LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
        rfl
      rw [LinearMap.rank, ← Module.finrank_eq_rank]
      exact Nat.cast_le.mpr (hfr.le.trans hB)
    have hBzero : (TB.singularValue k : ℝ) = 0 := by
      exact_mod_cast ContinuousLinearMap.singularValue_eq_zero_of_rank_le hBrank
    have hstep : ∀ j : Fin (n - k),
        sortedEigenvalues hM.1 ⟨k + j, by omega⟩ ≤
          (M - B).toEuclideanLin.singularValues j := by
      intro j
      rw [← singularValues_posSemidef_eq_sortedEigenvalues hM ⟨k + j, by omega⟩]
      have h1 := ContinuousLinearMap.singularValue_add_index_le TB TE k j
      rw [← hsum] at h1
      have h2 : (TM.singularValue (k + j) : ℝ) ≤ (TB.singularValue k : ℝ) +
          (TE.singularValue j : ℝ) := by exact_mod_cast h1
      rw [hBzero, zero_add, ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
        ContinuousLinearMap.singularValue_eq_linearMap_singularValues] at h2
      exact h2
    have hreindex : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ)),
        sortedEigenvalues hM.1 i =
        ∑ j : Fin (n - k), sortedEigenvalues hM.1 ⟨k + j, by omega⟩ := by
      refine Finset.sum_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter _) ↦
          (⟨(i : ℕ) - k, by simp at hi; omega⟩ : Fin (n - k)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
        (fun j _ ↦ ⟨⟨k + j, by omega⟩, by simp, by ext; simp⟩)
        (fun i hi ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hv := congr_arg Fin.val h
        dsimp at hv
        ext; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        congr 1; ext; dsimp; omega
    rw [hreindex]
    let emb : Fin (n - k) ↪ Fin (Fintype.card (Fin n)) :=
      ⟨fun j ↦ ⟨j, by rw [Fintype.card_fin]; omega⟩, fun a b h ↦ by
        simpa [Fin.ext_iff] using h⟩
    calc ∑ j : Fin (n - k), sortedEigenvalues hM.1 ⟨k + j, by omega⟩
        ≤ ∑ j : Fin (n - k), (M - B).toEuclideanLin.singularValues j :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = ∑ i ∈ Finset.univ.map emb, (M - B).toEuclideanLin.singularValues i := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ i : Fin (Fintype.card (Fin n)), (M - B).toEuclideanLin.singularValues i :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦
            (M - B).toEuclideanLin.singularValues_nonneg i

/-! ### Permutation blocks, CUR approximation, and volume sampling (Section 2) -/

/-- Canonical index splitting `Fin k ⊕ Fin (n - k) ≃ Fin n` for `k ≤ n`. -/
def finSumSplit {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hk)).toEquiv

theorem finSumSplit_def {n k : ℕ} (hk : k ≤ n) :
    finSumSplit hk = finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hk)).toEquiv := by
  rfl

@[simp]
theorem finSumSplit_inl {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    finSumSplit hk (Sum.inl i) = Fin.castLE hk i := by
  ext; simp [finSumSplit]

@[simp]
theorem finSumSplit_inr {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) :
    finSumSplit hk (Sum.inr i) = ⟨k + i, by omega⟩ := by
  ext; simp [finSumSplit]

/-- Permuted matrix `M(ω) = P_ω * M * P_ωᵀ` for `ω ∈ Sₙ`. -/
def permConj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ω : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ω.permMatrix ℝ * M * (ω.permMatrix ℝ)ᵀ

theorem permConj_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ω : Equiv.Perm (Fin n)) :
    permConj M ω = ω.permMatrix ℝ * M * (ω.permMatrix ℝ)ᵀ := by
  rfl

@[simp]
theorem permConj_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ω : Equiv.Perm (Fin n))
    (i j : Fin n) :
    permConj M ω i j = M (ω i) (ω j) := by
  have h1 : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n),
      (ω.permMatrix ℝ * A) a b = A (ω a) b := by
    intro A a b
    have hmv := congr_fun (Matrix.permMatrix_mulVec (R := ℝ) (σ := ω) (v := fun r ↦ A r b)) a
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Function.comp_apply] using hmv
  rw [permConj_def, Matrix.mul_assoc, h1]
  have h2 := congr_fun (Matrix.permMatrix_mulVec (R := ℝ) (σ := ω) (v := fun c ↦ M (ω i) c)) j
  have htr : ∀ a b : Fin n, ((ω.permMatrix ℝ)ᵀ) a b = (ω.permMatrix ℝ) b a := fun _ _ ↦ rfl
  simp only [Matrix.mul_apply, htr]
  simpa only [Matrix.mulVec, dotProduct, mul_comm, Function.comp_apply] using h2

/-- Conjugating `M` by `ω.permMatrix ℝ` agrees with `M.submatrix ω ω`. -/
theorem permConj_eq_submatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) :
    permConj M ω = M.submatrix ω ω := by
  ext i j; simp

/-- Top-left `k × k` block `A(ω)` of `M(ω) = P_ω M P_ωᵀ`. -/
def blockA {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) : Matrix (Fin k) (Fin k) ℝ :=
  (permConj M ω).submatrix (fun i ↦ finSumSplit hk (Sum.inl i))
    (fun j ↦ finSumSplit hk (Sum.inl j))

theorem blockA_def {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) :
    blockA hk M ω = (permConj M ω).submatrix (fun i ↦ finSumSplit hk (Sum.inl i))
      (fun j ↦ finSumSplit hk (Sum.inl j)) := by
  rfl

@[simp]
theorem blockA_apply {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) (i j : Fin k) :
    blockA hk M ω i j = M (ω (Fin.castLE hk i)) (ω (Fin.castLE hk j)) := by
  simp [blockA]

/-- Bottom-left `(n - k) × k` block `B(ω)` of `M(ω) = P_ω M P_ωᵀ`. -/
def blockB {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) : Matrix (Fin (n - k)) (Fin k) ℝ :=
  (permConj M ω).submatrix (fun i ↦ finSumSplit hk (Sum.inr i))
    (fun j ↦ finSumSplit hk (Sum.inl j))

theorem blockB_def {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) :
    blockB hk M ω = (permConj M ω).submatrix (fun i ↦ finSumSplit hk (Sum.inr i))
      (fun j ↦ finSumSplit hk (Sum.inl j)) := by
  rfl

@[simp]
theorem blockB_apply {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) (i : Fin (n - k)) (j : Fin k) :
    blockB hk M ω i j = M (ω ⟨k + i, by omega⟩) (ω (Fin.castLE hk j)) := by
  simp [blockB]

/-- Bottom-right `(n - k) × (n - k)` block `C(ω)` of `M(ω) = P_ω M P_ωᵀ`. -/
def blockC {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) : Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
  (permConj M ω).submatrix (fun i ↦ finSumSplit hk (Sum.inr i))
    (fun j ↦ finSumSplit hk (Sum.inr j))

theorem blockC_def {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) :
    blockC hk M ω = (permConj M ω).submatrix (fun i ↦ finSumSplit hk (Sum.inr i))
      (fun j ↦ finSumSplit hk (Sum.inr j)) := by
  rfl

@[simp]
theorem blockC_apply {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) (i j : Fin (n - k)) :
    blockC hk M ω i j = M (ω ⟨k + i, by omega⟩) (ω ⟨k + j, by omega⟩) := by
  simp [blockC]

/-- CUR / Nyström rank-`k` approximation
`M̂ₖ(ω) = P_ωᵀ * [A(ω), B(ω)ᵀ; B(ω), B(ω) A(ω)⁻¹ B(ω)ᵀ] * P_ω` for `k ≤ n`
(and `M` when `k > n`). -/
noncomputable def curApprox {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  if hk : k ≤ n then
    (ω.permMatrix ℝ)ᵀ *
      Matrix.reindex (finSumSplit hk) (finSumSplit hk)
        (Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ (blockB hk M ω)
          (blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ)) *
      ω.permMatrix ℝ
  else M

theorem curApprox_def {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) :
    curApprox k M ω =
      if hk : k ≤ n then
        (ω.permMatrix ℝ)ᵀ *
          Matrix.reindex (finSumSplit hk) (finSumSplit hk)
            (Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ (blockB hk M ω)
              (blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ)) *
          ω.permMatrix ℝ
      else M := by
  rfl

/-- Explicit block formula for `curApprox k M ω` when `k ≤ n`. -/
theorem curApprox_of_le {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) :
    curApprox k M ω =
      (ω.permMatrix ℝ)ᵀ *
        Matrix.reindex (finSumSplit hk) (finSumSplit hk)
          (Matrix.fromBlocks (blockA hk M ω) (blockB hk M ω)ᵀ (blockB hk M ω)
            (blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ)) *
        ω.permMatrix ℝ := by
  simp [curApprox, hk]

/-- Volume-sampling probability `pₖ(ω) = det A(ω) / ∑_{ξ ∈ Sₙ} det A(ξ)` on `Sₙ`
(zero when `k > n`). -/
noncomputable def volSampleProb {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) : ℝ :=
  if hk : k ≤ n then
    (blockA hk M ω).det / ∑ ξ : Equiv.Perm (Fin n), (blockA hk M ξ).det
  else 0

theorem volSampleProb_def {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) :
    volSampleProb k M ω =
      if hk : k ≤ n then
        (blockA hk M ω).det / ∑ ξ : Equiv.Perm (Fin n), (blockA hk M ξ).det
      else 0 := by
  rfl

/-- Explicit ratio formula for `volSampleProb k M ω` when `k ≤ n`. -/
theorem volSampleProb_of_le {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ)
    (ω : Equiv.Perm (Fin n)) :
    volSampleProb k M ω =
      (blockA hk M ω).det / ∑ ξ : Equiv.Perm (Fin n), (blockA hk M ξ).det := by
  simp [volSampleProb, hk]

/-- Expected nuclear-norm error `∑_{pₖ(ω) ≠ 0} pₖ(ω) ‖C(ω) - B(ω) A(ω)⁻¹ B(ω)ᵀ‖_*` of
volume-sampling CUR approximation. -/
noncomputable def expectedCurError {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hk : k ≤ n then
    ∑ ω ∈ Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ volSampleProb k M ω ≠ 0),
      volSampleProb k M ω *
        (blockC hk M ω - blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ).nuclearNorm
  else 0

theorem expectedCurError_def {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    expectedCurError k M =
      if hk : k ≤ n then
        ∑ ω ∈ Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ volSampleProb k M ω ≠ 0),
          volSampleProb k M ω *
            (blockC hk M ω - blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ).nuclearNorm
      else 0 := by
  rfl

/-- Explicit sum over nonzero-probability permutations for `expectedCurError k M` when `k ≤ n`. -/
theorem expectedCurError_of_le {n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    expectedCurError k M =
      ∑ ω ∈ Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ volSampleProb k M ω ≠ 0),
        volSampleProb k M ω *
          (blockC hk M ω - blockB hk M ω * (blockA hk M ω)⁻¹ * (blockB hk M ω)ᵀ).nuclearNorm := by
  simp [expectedCurError, hk]

/-! ### Elementary symmetric polynomial on finite real vectors -/

/-- Degree-`k` elementary symmetric polynomial `eₖ(λ₁, …, λₙ)` of a vector `lam : Fin n → ℝ`,
defined directly via `Multiset.esymm`. -/
def esymmVec {n : ℕ} (k : ℕ) (lam : Fin n → ℝ) : ℝ :=
  (Finset.univ.val.map lam).esymm k

theorem esymmVec_def {n : ℕ} (k : ℕ) (lam : Fin n → ℝ) :
    esymmVec k lam = (Finset.univ.val.map lam).esymm k := by
  rfl

@[simp]
theorem esymmVec_zero {n : ℕ} (lam : Fin n → ℝ) : esymmVec 0 lam = 1 := by
  simp [esymmVec]

@[simp]
theorem esymmVec_one {n : ℕ} (lam : Fin n → ℝ) : esymmVec 1 lam = ∑ i : Fin n, lam i := by
  simp [esymmVec, Multiset.esymm_one, List.sum_ofFn]

/-- Elementary symmetric polynomial `esymmVec k lam` vanishes when `n < k`. -/
theorem esymmVec_of_gt {n k : ℕ} (hk : n < k) (lam : Fin n → ℝ) : esymmVec k lam = 0 := by
  apply Multiset.esymm_of_card_lt
  simpa using hk

/-- Expansion of `esymmVec k lam` as the sum of products over `k`-element subsets of `Fin n`. -/
theorem esymmVec_eq_sum_powersetCard {n : ℕ} (k : ℕ) (lam : Fin n → ℝ) :
    esymmVec k lam = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, lam i := by
  exact Finset.esymm_map_val lam Finset.univ k

@[simp]
theorem esymmVec_smul {n : ℕ} (k : ℕ) (c : ℝ) (lam : Fin n → ℝ) :
    esymmVec k (c • lam) = c ^ k * esymmVec k lam := by
  rw [esymmVec_eq_sum_powersetCard, esymmVec_eq_sum_powersetCard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  simp [Pi.smul_apply, Finset.prod_mul_distrib, hcard]

end Papers.arxiv_2011_14626
