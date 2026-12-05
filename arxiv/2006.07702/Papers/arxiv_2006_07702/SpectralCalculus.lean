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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2006_07702.Defs
import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Spectral Calculus, Simultaneous Diagonalization, and Matrix Subdifferentials

Spectral identities, simultaneous diagonalization (`\label{lem:simDiag}`), eigenvalue cluster
derivatives (`\label{lemma:derivatives}`), smooth spectral trace calculus, and spectral
subdifferentials for `arXiv:2006.07702v1`, proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2006_07702.mul_transpose_self_of_transpose_mul_self`,
  `Papers.arxiv_2006_07702.isHermitian_mul_mul_transpose`,
  `Papers.arxiv_2006_07702.trace_eq_sum_eigenvalues₀`,
  `Papers.arxiv_2006_07702.frobenius_norm_sq_eq_sum_eigenvalues₀_sq`,
  `Papers.arxiv_2006_07702.isBoxPSD_iff_eigenvalues₀`,
  `Papers.arxiv_2006_07702.hasEigenvaluesIn_iff_spectrum_subset`,
  `Papers.arxiv_2006_07702.isPSDComplement_iff_mul_eq_zero`: Loewner box and PSD complementarity.
* `Papers.arxiv_2006_07702.mul_diagonal_mul_transpose_eq_sum_vecMulVec`,
  `Papers.arxiv_2006_07702.orderedEigval`, `Papers.arxiv_2006_07702.orderedEigvecs`,
  `Papers.arxiv_2006_07702.alignedDualMatrix`,
  `Papers.arxiv_2006_07702.simDiag_minimizer_of_isMinOn`,
  `Papers.arxiv_2006_07702.commute_of_orbital_inner_min`,
  `Papers.arxiv_2006_07702.exists_simultaneous_diag_of_commute`: simultaneous diagonalization.
* `Papers.arxiv_2006_07702.innerSelfAdjointCLM`, `Papers.arxiv_2006_07702.clusterProjCLM`,
  `Papers.arxiv_2006_07702.hasFDerivAt_sum_eigenvalues₀_cluster`,
  `Papers.arxiv_2006_07702.hasFDerivAt_eigenvalues₀_of_simple`,
  `Papers.arxiv_2006_07702.hasFDerivAt_sum_eigenvalues₀_Icc`,
  `Papers.arxiv_2006_07702.isOpen_hasEigenvaluesIn_selfAdjoint`,
  `Papers.arxiv_2006_07702.hasFDerivAt_spectralSum_of_contDiffOn`,
  `Papers.arxiv_2006_07702.contDiffAt_spectralSum_of_contDiffOn`,
  `Papers.arxiv_2006_07702.not_differentiableAt_partial_cluster_fin3`: spectral derivatives.
* `Papers.arxiv_2006_07702.mem_spectralConvexSubdiff_imp_subgrad`,
  `Papers.arxiv_2006_07702.mem_spectralSuperdiff_imp_supergrad`,
  `Papers.arxiv_2006_07702.convexOn_spectralSum`,
  `Papers.arxiv_2006_07702.strongConvexOn_spectralSum`: subgradients and convexity lifting.

## Source correspondence
* Lemma 3 (`manuscript.tex:632-658`, `\label{lem:simDiag}`): `eigenvalues₀_neg`,
  `frobenius_inner_ge_sum_eigenvalues₀_mul_rev`, `simDiag_minimizer_of_isMinOn`,
  `commute_of_orbital_inner_min`, `exists_simultaneous_diag_of_commute`.
* Lemma 4 (`manuscript.tex:662-673`, `\label{lemma:derivatives}`):
  `hasFDerivAt_sum_eigenvalues₀_cluster`, `hasFDerivAt_eigenvalues₀_of_simple`,
  `hasFDerivAt_sum_eigenvalues₀_Icc`, `hasFDerivAt_spectralSum_of_contDiffOn`,
  `contDiffAt_spectralSum_of_contDiffOn`.
* Section 2 & 3.3 (`manuscript.tex:676, 683-690, 1164`): `isPSDComplement_iff_mul_eq_zero`,
  `mem_spectralConvexSubdiff_imp_subgrad`, `convexOn_spectralSum`, `strongConvexOn_spectralSum`.

## Formalization notes
See `README.md` (`## Formalization Notes`): `\label{lemma:derivatives}` (`manuscript.tex:668-671`)
requires $\{i, \dots, i+k\}$ to be an isolated multiplicity cluster
(`not_differentiableAt_partial_cluster_fin3`).
-/
public section
namespace Papers.arxiv_2006_07702
open Filter Matrix Optimization Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 1: Spectral Multiset Helpers, Loewner Box API, and PSD Complementarity -/

private lemma eq_of_antitone_of_multiset_map_eq {m : ℕ} {u v : Fin m → ℝ} (hu : Antitone u)
    (hv : Antitone v) (hm : Multiset.map u Finset.univ.val = Multiset.map v Finset.univ.val) :
    u = v := by
  have hval : (Finset.univ : Finset (Fin m)).val = ↑(List.finRange m) := Multiset.ext.mpr fun x ↦ by
    have := List.nodup_iff_count_le_one.mp (List.nodup_finRange m) x
    have := List.count_pos_iff.mpr (List.mem_finRange x)
    have := Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin m)).nodup (Finset.mem_univ x)
    simp only [Multiset.coe_count]; omega
  have hperm : List.Perm (List.ofFn u) (List.ofFn v) := by
    rw [← Multiset.coe_eq_coe]; simpa [List.ofFn_eq_map, hval] using hm
  exact List.ofFn_inj.mp (hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (List.pairwise_ofFn.mpr fun _ _ h ↦ hu h.le) (List.pairwise_ofFn.mpr fun _ _ h ↦ hv h.le))

/-- Loewner box characterization for diagonal matrices. -/
theorem isBoxPSD_diagonal_iff {ι : Type*} [DecidableEq ι] {κ : ℝ} {d : ι → ℝ} :
    IsBoxPSD κ (diagonal d) ↔ ∀ i : ι, 0 ≤ d i ∧ d i ≤ κ := by
  have hsub : κ • (1 : Matrix ι ι ℝ) - diagonal d = diagonal fun i ↦ κ - d i := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [isBoxPSD_iff, hsub, posSemidef_diagonal_iff, posSemidef_diagonal_iff]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, sub_nonneg.mp (h2 i)⟩,
    fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ sub_nonneg.mpr (h i).2⟩⟩

/-- Real congruence preserves `IsHermitian`. -/
theorem isHermitian_mul_mul_transpose {ι : Type*} [Fintype ι] {Q W : Matrix ι ι ℝ}
    (hW : W.IsHermitian) : (Q * W * Qᵀ).IsHermitian := by
  rw [isHermitian_iff_isSymm] at hW ⊢; simp [IsSymm, Matrix.mul_assoc, hW.eq]

section SpectralAPI
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B Q W : Matrix ι ι ℝ} {S : Set ℝ} {κ : ℝ}

private lemma map_eig₀_roots (hA : A.IsHermitian) :
    Multiset.map hA.eigenvalues₀ Finset.univ.val = A.charpoly.roots := by
  simpa using hA.roots_charpoly_eq_eigenvalues₀.symm
private lemma multiset_eigenvalues_eq_eigenvalues₀ (hA : A.IsHermitian) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map hA.eigenvalues₀ Finset.univ.val :=
  by rw [map_eig₀_roots hA]; simpa using hA.roots_charpoly_eq_eigenvalues.symm
private lemma sum_eigenvalues_comp (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ i : ι, f (hA.eigenvalues i) = ∑ k : Fin (Fintype.card ι), f (hA.eigenvalues₀ k) := by
  have hm := congrArg (fun s ↦ (Multiset.map f s).sum) (multiset_eigenvalues_eq_eigenvalues₀ hA)
  simpa only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] using hm
private lemma eigenvalues₀_eq_of_charpoly_eq (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hchar : A.charpoly = B.charpoly) : hA.eigenvalues₀ = hB.eigenvalues₀ :=
  eq_of_antitone_of_multiset_map_eq hA.eigenvalues₀_antitone hB.eigenvalues₀_antitone <| by
    rw [map_eig₀_roots hA, map_eig₀_roots hB, hchar]
private lemma multiset_eigenvalues₀_diagonal (d : ι → ℝ) :
    Multiset.map (isHermitian_diagonal d).eigenvalues₀ Finset.univ.val =
      Multiset.map d Finset.univ.val := by
  rw [map_eig₀_roots (isHermitian_diagonal d), charpoly_diagonal]
  simp [Polynomial.roots_prod, Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
private lemma eigUnitary_transpose_mul (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    using Unitary.coe_star_mul_self hA.eigenvectorUnitary
private lemma eigUnitary_spectral_eq (hA : A.IsHermitian) : A =
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hA.spectral_theorem
private lemma frobenius_inner_conj_diagonal_eq (V U : Matrix ι ι ℝ) (d b : ι → ℝ) :
    ⟪V * diagonal d * Vᵀ, U * diagonal b * Uᵀ⟫_ℝ =
      ∑ i : ι, ∑ j : ι, d i * b j * ((Vᵀ * U) i j) ^ 2 := by
  let M := Vᵀ * U
  have htr : ((V * diagonal d * Vᵀ)ᵀ * (U * diagonal b * Uᵀ)).trace =
      (diagonal d * (M * diagonal b * Mᵀ)).trace := by
    rw [show (V * diagonal d * Vᵀ)ᵀ * (U * diagonal b * Uᵀ) =
        V * (diagonal d * M * diagonal b * Uᵀ) by
      simp [M, transpose_mul, diagonal_transpose, Matrix.mul_assoc], trace_mul_comm]
    simp [M, transpose_mul, Matrix.mul_assoc]
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial, htr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_diagonal, transpose_apply]; ring
private lemma frobenius_inner_conj_diagonal_same {V : Matrix ι ι ℝ} (hV : Vᵀ * V = 1)
    (d b : ι → ℝ) : ⟪V * diagonal d * Vᵀ, V * diagonal b * Vᵀ⟫_ℝ = ∑ i : ι, d i * b i := by
  rw [frobenius_inner_conj_diagonal_eq, hV]; simp [Matrix.one_apply, mul_ite, Finset.sum_ite_eq]
private lemma isHermitian_of_conj (hQ : Qᵀ * Q = 1) (h : (Q * W * Qᵀ).IsHermitian) :
    W.IsHermitian := by
  simpa [Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q, hQ] using
    isHermitian_mul_mul_transpose (Q := Qᵀ) h

/-- Orthonormal columns (`Qᵀ * Q = 1`) imply orthonormal rows (`Q * Qᵀ = 1`). -/
theorem mul_transpose_self_of_transpose_mul_self (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 :=
  mul_eq_one_comm.mp hQ
/-- Trace of a real symmetric matrix equals the sum of its descending eigenvalues. -/
theorem trace_eq_sum_eigenvalues₀ (hA : A.IsHermitian) :
    A.trace = ∑ i : Fin (Fintype.card ι), hA.eigenvalues₀ i :=
  (by simpa using hA.trace_eq_sum_eigenvalues : A.trace = _).trans (sum_eigenvalues_comp hA id)
/-- Squared Frobenius norm equals the sum of squared eigenvalues (`manuscript.tex:655`). -/
theorem frobenius_norm_sq_eq_sum_eigenvalues₀_sq (hA : A.IsHermitian) :
    ‖A‖ ^ 2 = ∑ i : Fin (Fintype.card ι), (hA.eigenvalues₀ i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, congrArg₂ (⟪·, ·⟫_ℝ) (eigUnitary_spectral_eq hA)
    (eigUnitary_spectral_eq hA), frobenius_inner_conj_diagonal_same (eigUnitary_transpose_mul hA)]
  simpa only [← sq] using sum_eigenvalues_comp hA (· ^ 2)
/-- Orthogonal conjugation preserves descending eigenvalues. -/
theorem eigenvalues₀_conj_of_transpose_mul_self (hQ : Qᵀ * Q = 1) (hW : W.IsHermitian) :
    (isHermitian_mul_mul_transpose (Q := Q) hW).eigenvalues₀ = hW.eigenvalues₀ :=
  eigenvalues₀_eq_of_charpoly_eq _ hW <| by
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
/-- Orthogonal invariance of `spectralSum`. -/
theorem spectralSum_conj_of_transpose_mul_self (f : ℝ → ℝ) (hQ : Qᵀ * Q = 1) :
    spectralSum f (Q * W * Qᵀ) = spectralSum f W := by
  by_cases hW : W.IsHermitian
  · rw [spectralSum_of_isHermitian f (isHermitian_mul_mul_transpose hW),
      spectralSum_of_isHermitian f hW, eigenvalues₀_conj_of_transpose_mul_self hQ hW]
  · rw [spectralSum_of_not_isHermitian f fun h ↦ hW (isHermitian_of_conj hQ h),
      spectralSum_of_not_isHermitian f hW]
/-- Orthogonal invariance of `HasEigenvaluesIn`. -/
theorem hasEigenvaluesIn_conj_iff (hQ : Qᵀ * Q = 1) :
    HasEigenvaluesIn S (Q * W * Qᵀ) ↔ HasEigenvaluesIn S W := by
  rw [hasEigenvaluesIn_iff, hasEigenvaluesIn_iff]
  exact ⟨fun ⟨hQW, hm⟩ ↦ ⟨isHermitian_of_conj hQ hQW,
      fun i ↦ eigenvalues₀_conj_of_transpose_mul_self hQ (isHermitian_of_conj hQ hQW) ▸ hm i⟩,
    fun ⟨hW, hm⟩ ↦ ⟨isHermitian_mul_mul_transpose hW,
      fun i ↦ (eigenvalues₀_conj_of_transpose_mul_self hQ hW).symm ▸ hm i⟩⟩
/-- Evaluation of `spectralSum` on diagonal matrices. -/
theorem spectralSum_diagonal (f : ℝ → ℝ) (d : ι → ℝ) :
    spectralSum f (diagonal d) = ∑ i : ι, f (d i) := by
  rw [spectralSum_of_isHermitian f (isHermitian_diagonal d)]
  have hm := congrArg (fun s ↦ (Multiset.map f s).sum) (multiset_eigenvalues₀_diagonal d)
  simpa only [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum] using hm
/-- Eigenvalue-inclusion characterization for diagonal matrices. -/
theorem hasEigenvaluesIn_diagonal_iff {d : ι → ℝ} :
    HasEigenvaluesIn S (diagonal d) ↔ ∀ i : ι, d i ∈ S := by
  rw [hasEigenvaluesIn_iff]; have hm := multiset_eigenvalues₀_diagonal d
  refine ⟨fun ⟨_, hmem⟩ i ↦ ?_, fun hd ↦ ⟨isHermitian_diagonal d, fun k ↦ ?_⟩⟩
  · obtain ⟨k, _, h⟩ := Multiset.mem_map.mp (hm ▸ Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    exact h ▸ hmem k
  · obtain ⟨i, _, h⟩ := Multiset.mem_map.mp (hm ▸ Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    exact h ▸ hd i
/-- Orthogonal invariance of `IsBoxPSD`. -/
theorem isBoxPSD_conj_iff (hQ : Qᵀ * Q = 1) : IsBoxPSD κ (Q * W * Qᵀ) ↔ IsBoxPSD κ W := by
  have hsub : κ • (1 : Matrix ι ι ℝ) - Q * W * Qᵀ = Q * (κ • (1 : Matrix ι ι ℝ) - W) * Qᵀ := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      mul_transpose_self_of_transpose_mul_self hQ]
  have hpsd (M : Matrix ι ι ℝ) : (Q * M * Qᵀ).PosSemidef ↔ M.PosSemidef :=
    ⟨fun hQM ↦ by simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
        ← Matrix.mul_assoc Qᵀ Q, hQ] using hQM.conjTranspose_mul_mul_same Q,
      fun hM ↦ by
        simpa [conjTranspose_eq_transpose_of_trivial] using hM.mul_mul_conjTranspose_same Q⟩
  rw [isBoxPSD_iff, isBoxPSD_iff, hsub, hpsd, hpsd]
/-- Eigenvalue characterization of the Loewner box constraint $0 \preceq W \preceq \kappa I$. -/
theorem isBoxPSD_iff_eigenvalues₀ : IsBoxPSD κ W ↔ ∃ hW : W.IsHermitian,
      ∀ i : Fin (Fintype.card ι), 0 ≤ hW.eigenvalues₀ i ∧ hW.eigenvalues₀ i ≤ κ := by
  refine ⟨fun hbox ↦ ?_, fun ⟨hW, hmem⟩ ↦ ?_⟩
  · have hW : W.IsHermitian := (isBoxPSD_iff.mp hbox).1.isHermitian
    have hd := isBoxPSD_diagonal_iff.mp
      ((isBoxPSD_conj_iff (eigUnitary_transpose_mul hW)).mp (eigUnitary_spectral_eq hW ▸ hbox))
    exact ⟨hW, fun k ↦ hW.eigenvalues_apply_equivOfCardEq k ▸ hd _⟩
  · rw [eigUnitary_spectral_eq hW, isBoxPSD_conj_iff (eigUnitary_transpose_mul hW),
      isBoxPSD_diagonal_iff]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    exact fun i ↦ (by simpa [e] using hW.eigenvalues_apply_equivOfCardEq (e.symm i) :
      hW.eigenvalues i = hW.eigenvalues₀ (e.symm i)) ▸ hmem (e.symm i)
theorem isBoxPSD_iff_hasEigenvaluesIn_Icc : IsBoxPSD κ W ↔ HasEigenvaluesIn (Icc 0 κ) W := by
  rw [isBoxPSD_iff_eigenvalues₀, hasEigenvaluesIn_iff]; rfl
/-- For a real symmetric matrix `W`, `HasEigenvaluesIn S W` holds iff `spectrum ℝ W ⊆ S`. -/
theorem hasEigenvaluesIn_iff_spectrum_subset (hW : W.IsHermitian) :
    HasEigenvaluesIn S W ↔ spectrum ℝ W ⊆ S := by
  rw [hasEigenvaluesIn_iff, hW.spectrum_real_eq_range_eigenvalues, Set.range_subset_iff]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine ⟨fun ⟨hW', hm⟩ i ↦ ?_, fun hm ↦ ⟨hW, fun k ↦ ?_⟩⟩
  · obtain rfl : hW = hW' := Subsingleton.elim _ _
    exact (by simpa [e] using hW.eigenvalues_apply_equivOfCardEq (e.symm i) :
      hW.eigenvalues i = hW.eigenvalues₀ (e.symm i)) ▸ hm (e.symm i)
  · exact hW.eigenvalues_apply_equivOfCardEq k ▸ hm (e k)
private lemma spectralSum_eq_traceSpectralFun (f : ℝ → ℝ) (A : selfAdjoint (Matrix ι ι ℝ)) :
    spectralSum f A.1 = Matrix.traceSpectralFun f A := by
  rw [spectralSum_of_isHermitian f A.2.star_eq, Matrix.traceSpectralFun_eq_sum_eigenvalues]
  have h : (isHermitian_iff_isSelfAdjoint.mpr A.2) = A.2.star_eq := Subsingleton.elim _ _
  simpa [h] using (sum_eigenvalues_comp A.2.star_eq f).symm
end SpectralAPI

section PSDComplement
variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
/-- Matrix-product characterization of PSD complementarity $0 \preceq A \perp B \succeq 0$. -/
theorem isPSDComplement_iff_mul_eq_zero :
    IsPSDComplement A B ↔ A.PosSemidef ∧ B.PosSemidef ∧ A * B = 0 := by
  classical
  rw [isPSDComplement_iff]
  refine ⟨fun ⟨hA, hB, h0⟩ ↦ ⟨hA, hB, ?_⟩, fun ⟨hA, hB, h0⟩ ↦ ⟨hA, hB, ?_⟩⟩
  · let V : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
    let U : Matrix ι ι ℝ := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues; let b := hB.isHermitian.eigenvalues
    have hd := hA.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hA
    have hb := hB.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hB
    have htr : ∑ i : ι, ∑ j : ι, d i * b j * ((Vᵀ * U) i j) ^ 2 = 0 := by
      rw [← frobenius_inner_conj_diagonal_eq V U d b, ← eigUnitary_spectral_eq hA.isHermitian,
        ← eigUnitary_spectral_eq hB.isHermitian, h0]
    have hmid : diagonal d * (Vᵀ * U) * diagonal b = 0 := Matrix.ext fun i j ↦ by
      simp only [diagonal_mul, mul_diagonal]; change d i * (Vᵀ * U) i j * b j = 0
      have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
        mul_nonneg (mul_nonneg (hd i') (hb j')) (sq_nonneg _)).mp htr i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        mul_nonneg (mul_nonneg (hd i) (hb j')) (sq_nonneg _)).mp hsum0 j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp (by linear_combination (d i * b j) * hij)
    calc A * B = V * (diagonal d * (Vᵀ * U) * diagonal b) * Uᵀ := by
            simpa [Matrix.mul_assoc] using congrArg₂ (· * ·)
              (eigUnitary_spectral_eq hA.isHermitian) (eigUnitary_spectral_eq hB.isHermitian)
      _ = 0 := by simp [hmid]
  · rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      (isHermitian_iff_isSymm.mp hA.isHermitian).eq, h0, trace_zero]
/-- Complementarity $0 \preceq A \perp B \succeq 0$ implies $A B = 0$. -/
theorem IsPSDComplement.mul_eq_zero (h : IsPSDComplement A B) : A * B = 0 :=
  (isPSDComplement_iff_mul_eq_zero.mp h).2.2
/-- Complementarity $0 \preceq A \perp B \succeq 0$ implies that $A$ and $B$ commute. -/
theorem IsPSDComplement.mul_comm (h : IsPSDComplement A B) : A * B = B * A := by
  rcases isPSDComplement_iff.mp h with ⟨hA, hB, _⟩; have hab := h.mul_eq_zero
  rw [hab, eq_comm, ← transpose_eq_zero, transpose_mul,
    (isHermitian_iff_isSymm.mp hB.isHermitian).eq,
    (isHermitian_iff_isSymm.mp hA.isHermitian).eq, hab]
end PSDComplement

/-! ### Section 2: Ordered Eigenbasis, Simultaneous Diagonalization, and Orbital Commutativity -/

/-- Outer-product expansion $V \mathrm{diag}(d) V^\top = \sum_i d_i v_i v_i^\top$. -/
theorem mul_diagonal_mul_transpose_eq_sum_vecMulVec {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι κ ℝ) (d : κ → ℝ) :
    V * diagonal d * Vᵀ = ∑ i : κ, d i • vecMulVec (V.col i) (V.col i) :=
  Matrix.ext fun p q ↦ by
    rw [Matrix.mul_apply, Matrix.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_diagonal, transpose_apply, Matrix.smul_apply, vecMulVec_apply, col_apply,
      smul_eq_mul]; ring

private lemma multiset_map_univ_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    Multiset.map e Finset.univ.val = Finset.univ.val := by
  have h := congrArg Finset.val (Finset.map_univ_equiv e); rwa [Finset.map_val] at h

/-- Descending eigenvalues of $-W$ (`manuscript.tex:652`). -/
theorem eigenvalues₀_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsHermitian) (i : Fin (Fintype.card ι)) :
    hW.neg.eigenvalues₀ i = -hW.eigenvalues₀ (Fin.rev i) := by
  refine congrFun (eq_of_antitone_of_multiset_map_eq hW.neg.eigenvalues₀_antitone
    (fun a b hab ↦ neg_le_neg (hW.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab))) ?_) i
  have hneg : -W = (hW.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (-hW.eigenvalues) *
      (hW.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    ext p q
    rw [Matrix.neg_apply, congrFun (congrFun (eigUnitary_spectral_eq hW) p) q,
      Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_diagonal]
  rw [eigenvalues₀_eq_of_charpoly_eq hW.neg (isHermitian_diagonal _)
    (by rw [hneg, charpoly_mul_comm, ← Matrix.mul_assoc, eigUnitary_transpose_mul hW,
          Matrix.one_mul]), multiset_eigenvalues₀_diagonal]
  conv_rhs => rw [← multiset_map_univ_equiv (Fin.revPerm : Fin (Fintype.card ι) ≃ _)]
  simpa [Multiset.map_map, Function.comp_def] using
    congrArg (Multiset.map Neg.neg) (multiset_eigenvalues_eq_eigenvalues₀ hW)

/-- Hoffman--Wielandt / Fan lower bound on the Frobenius inner product
(`manuscript.tex:649-656`). -/
theorem frobenius_inner_ge_sum_eigenvalues₀_mul_rev {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X W : Matrix ι ι ℝ} (hX : X.IsHermitian) (hW : W.IsHermitian) :
    ∑ i : Fin (Fintype.card ι), hX.eigenvalues₀ i * hW.eigenvalues₀ (Fin.rev i) ≤ ⟪X, W⟫_ℝ := by
  have hhw := hX.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hW.neg
  rw [sub_neg_eq_add, norm_add_sq_real, frobenius_norm_sq_eq_sum_eigenvalues₀_sq hX,
    frobenius_norm_sq_eq_sum_eigenvalues₀_sq hW] at hhw
  have hlhs : ∑ i : Fin (Fintype.card ι), (hX.eigenvalues₀ i - hW.neg.eigenvalues₀ i) ^ 2 =
      ∑ i, (hX.eigenvalues₀ i) ^ 2 + ∑ i, (hW.eigenvalues₀ i) ^ 2 +
        2 * ∑ i, hX.eigenvalues₀ i * hW.eigenvalues₀ (Fin.rev i) := by
    have hexp (i : Fin (Fintype.card ι)) : (hX.eigenvalues₀ i - hW.neg.eigenvalues₀ i) ^ 2 =
        (hX.eigenvalues₀ i) ^ 2 + (hW.eigenvalues₀ (Fin.rev i)) ^ 2 +
          2 * (hX.eigenvalues₀ i * hW.eigenvalues₀ (Fin.rev i)) := by
      rw [eigenvalues₀_neg hW i]; ring
    have hrev : ∑ i : Fin (Fintype.card ι), (hW.eigenvalues₀ (Fin.rev i)) ^ 2 =
        ∑ i, (hW.eigenvalues₀ i) ^ 2 := Equiv.sum_comp Fin.revPerm fun k ↦ (hW.eigenvalues₀ k) ^ 2
    simp_rw [hexp]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hrev]
  linarith

section OrderedBasis
variable {n : ℕ} {X W : Matrix (Fin n) (Fin n) ℝ}

/-- Descending eigenvalue $\lambda_i(X)$ indexed directly by `Fin n`. -/
noncomputable def orderedEigval (hX : X.IsHermitian) (i : Fin n) : ℝ :=
  hX.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)
theorem orderedEigval_def (hX : X.IsHermitian) (i : Fin n) :
    orderedEigval hX i = hX.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by rfl
/-- `orderedEigval hX` is antitone (nonincreasing). -/
theorem antitone_orderedEigval (hX : X.IsHermitian) : Antitone (orderedEigval hX) :=
  fun _ _ hij ↦ hX.eigenvalues₀_antitone (Fin.le_def.mpr hij)
/-- Evaluation of `spectralSum` on `Matrix (Fin n) (Fin n) ℝ` via `orderedEigval`. -/
theorem spectralSum_eq_sum_orderedEigval (f : ℝ → ℝ) (hX : X.IsHermitian) :
    spectralSum f X = ∑ i : Fin n, f (orderedEigval hX i) := by
  rw [spectralSum_of_isHermitian f hX]
  exact ((finCongr (Fintype.card_fin n)).symm.sum_comp fun k ↦ f (hX.eigenvalues₀ k)).symm

private noncomputable def orderedEigPerm (n : ℕ) : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n)).symm.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))

/-- Canonical orthogonal eigenvector matrix for `orderedEigval hX` (`manuscript.tex:643, 664`). -/
noncomputable def orderedEigvecs (hX : X.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).submatrix id (orderedEigPerm n)
theorem orderedEigvecs_def (hX : X.IsHermitian) :
    orderedEigvecs hX = (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).submatrix id
      ((finCongr (Fintype.card_fin n)).symm.trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))) := by rfl
/-- Orthonormality `(orderedEigvecs hX)ᵀ * orderedEigvecs hX = 1`. -/
theorem orderedEigvecs_transpose_mul_self (hX : X.IsHermitian) :
    (orderedEigvecs hX)ᵀ * orderedEigvecs hX = 1 := Matrix.ext fun i j ↦ by
  have hU := congrFun (congrFun (eigUnitary_transpose_mul hX)
    (orderedEigPerm n i)) (orderedEigPerm n j)
  rw [orderedEigvecs_def, Matrix.mul_apply, Matrix.one_apply]
  rw [Matrix.mul_apply, Matrix.one_apply] at hU
  simp only [(orderedEigPerm n).injective.eq_iff] at hU; dsimp only [orderedEigPerm] at hU
  simpa only [transpose_apply, submatrix_apply, id_eq] using hU
/-- Row orthonormality `orderedEigvecs hX * (orderedEigvecs hX)ᵀ = 1`. -/
theorem orderedEigvecs_mul_transpose_self (hX : X.IsHermitian) :
    orderedEigvecs hX * (orderedEigvecs hX)ᵀ = 1 :=
  mul_transpose_self_of_transpose_mul_self (orderedEigvecs_transpose_mul_self hX)

private lemma eigUnitary_conj_diagonal_comp (hX : X.IsHermitian) (φ : ℝ → ℝ) :
    (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * diagonal (φ ∘ hX.eigenvalues) *
      (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ =
      orderedEigvecs hX * diagonal (fun j ↦ φ (orderedEigval hX j)) * (orderedEigvecs hX)ᵀ :=
  Matrix.ext fun p q ↦ by
    let U : Matrix (Fin n) (Fin n) ℝ := hX.eigenvectorUnitary
    have heig (i : Fin n) : hX.eigenvalues (orderedEigPerm n i) = orderedEigval hX i :=
      hX.eigenvalues_apply_equivOfCardEq (Fin.cast (Fintype.card_fin n).symm i)
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hfun : (fun i : Fin n ↦
        (orderedEigvecs hX * diagonal fun j ↦ φ (orderedEigval hX j)) p i *
          (orderedEigvecs hX)ᵀ i q) = fun i : Fin n ↦
          (U * diagonal (φ ∘ hX.eigenvalues)) p (orderedEigPerm n i) *
            Uᵀ (orderedEigPerm n i) q := by
      ext i; rw [orderedEigvecs_def, mul_diagonal, mul_diagonal, transpose_apply, transpose_apply,
        submatrix_apply, submatrix_apply, id_eq, Function.comp_apply, heig]; rfl
    rw [hfun]; exact ((orderedEigPerm n).sum_comp _).symm

/-- Ordered spectral decomposition $X = V \mathrm{diag}(\lambda(X)) V^\top$. -/
theorem spectral_decomp_orderedEigvecs (hX : X.IsHermitian) :
    X = orderedEigvecs hX * diagonal (orderedEigval hX) * (orderedEigvecs hX)ᵀ :=
  (eigUnitary_spectral_eq hX).trans (eigUnitary_conj_diagonal_comp hX id)
/-- Each column of `orderedEigvecs hX` is an eigenvector of $X$ for `orderedEigval hX i`. -/
theorem mulVec_col_orderedEigvecs (hX : X.IsHermitian) (i : Fin n) :
    X *ᵥ (orderedEigvecs hX).col i = orderedEigval hX i • (orderedEigvecs hX).col i := by
  have hXV : X * orderedEigvecs hX = orderedEigvecs hX * diagonal (orderedEigval hX) := by
    simpa [Matrix.mul_assoc, orderedEigvecs_transpose_mul_self hX] using
      congrArg (· * orderedEigvecs hX) (spectral_decomp_orderedEigvecs hX)
  ext p; have hp := congrFun (congrFun hXV p) i; rw [Matrix.mul_apply, mul_diagonal] at hp
  simpa [mulVec, dotProduct, col_apply, mul_comm] using hp

/-- Simultaneously diagonalized dual matrix $\hat{W}$ (`manuscript.tex:643`). -/
noncomputable def alignedDualMatrix (hX : X.IsHermitian) (hW : W.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  orderedEigvecs hX * diagonal (fun i ↦ orderedEigval hW (Fin.rev i)) * (orderedEigvecs hX)ᵀ
theorem alignedDualMatrix_def (hX : X.IsHermitian) (hW : W.IsHermitian) :
    alignedDualMatrix hX hW =
      orderedEigvecs hX * diagonal (fun i ↦ orderedEigval hW (Fin.rev i)) *
        (orderedEigvecs hX)ᵀ := by rfl
/-- Outer-product sum formula $\hat{W} = \sum_{i=1}^n \lambda_{n-i+1}(W) v_i v_i^\top$. -/
theorem alignedDualMatrix_eq_sum_vecMulVec (hX : X.IsHermitian) (hW : W.IsHermitian) :
    alignedDualMatrix hX hW = ∑ i : Fin n, orderedEigval hW (Fin.rev i) •
      vecMulVec ((orderedEigvecs hX).col i) ((orderedEigvecs hX).col i) :=
  mul_diagonal_mul_transpose_eq_sum_vecMulVec (orderedEigvecs hX) _
/-- `alignedDualMatrix hX hW` preserves Loewner box feasibility (`manuscript.tex:647`). -/
theorem isBoxPSD_alignedDualMatrix {κ : ℝ} (hX : X.IsHermitian) (hW : W.IsHermitian)
    (hbox : IsBoxPSD κ W) : IsBoxPSD κ (alignedDualMatrix hX hW) := by
  rw [isBoxPSD_iff_hasEigenvaluesIn_Icc] at hbox ⊢
  rw [alignedDualMatrix_def, hasEigenvaluesIn_conj_iff (orderedEigvecs_transpose_mul_self hX),
    hasEigenvaluesIn_diagonal_iff]
  rcases hasEigenvaluesIn_iff.mp hbox with ⟨hW', hmem⟩
  obtain rfl : hW = hW' := Subsingleton.elim _ _; exact fun _ ↦ hmem _
/-- `alignedDualMatrix hX hW` preserves every spectral trace functional (`manuscript.tex:647`). -/
theorem spectralSum_alignedDualMatrix (g : ℝ → ℝ) (hX : X.IsHermitian) (hW : W.IsHermitian) :
    spectralSum g (alignedDualMatrix hX hW) = spectralSum g W := by
  rw [alignedDualMatrix_def,
    spectralSum_conj_of_transpose_mul_self g (orderedEigvecs_transpose_mul_self hX),
    spectralSum_diagonal, spectralSum_eq_sum_orderedEigval g hW]
  exact Equiv.sum_comp Fin.revPerm fun i ↦ g (orderedEigval hW i)
/-- Exact Frobenius inner product $\langle X, \hat{W} \rangle$ (`manuscript.tex:656`). -/
theorem frobenius_inner_alignedDualMatrix (hX : X.IsHermitian) (hW : W.IsHermitian) :
    ⟪X, alignedDualMatrix hX hW⟫_ℝ =
      ∑ i : Fin (Fintype.card (Fin n)), hX.eigenvalues₀ i * hW.eigenvalues₀ (Fin.rev i) := by
  rw [congrArg₂ (⟪·, ·⟫_ℝ) (spectral_decomp_orderedEigvecs hX) (alignedDualMatrix_def hX hW),
    frobenius_inner_conj_diagonal_same (orderedEigvecs_transpose_mul_self hX)]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans ((finCongr (Fintype.card_fin n)).symm.sum_comp
    fun k ↦ hX.eigenvalues₀ k * hW.eigenvalues₀ (Fin.rev k))
  rw [orderedEigval_def, orderedEigval_def]; congr 2; ext; simp
/-- `X` and `alignedDualMatrix hX hW` commute because they share `orderedEigvecs hX`. -/
theorem mul_alignedDualMatrix_comm (hX : X.IsHermitian) (hW : W.IsHermitian) :
    X * alignedDualMatrix hX hW = alignedDualMatrix hX hW * X := by
  let V := orderedEigvecs hX; let d₁ := orderedEigval hX
  let d₂ := fun i : Fin n ↦ orderedEigval hW (Fin.rev i)
  have hc : diagonal d₁ * diagonal d₂ = diagonal d₂ * diagonal d₁ := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j; by_cases h : i = j <;> simp [h, mul_comm]
  calc X * alignedDualMatrix hX hW = V * (diagonal d₁ * (Vᵀ * V) * diagonal d₂) * Vᵀ := by
          simpa [V, d₁, d₂, Matrix.mul_assoc] using
            congrArg₂ (· * ·) (spectral_decomp_orderedEigvecs hX) (alignedDualMatrix_def hX hW)
    _ = V * (diagonal d₂ * (Vᵀ * V) * diagonal d₁) * Vᵀ := by
          rw [orderedEigvecs_transpose_mul_self hX, Matrix.mul_one, Matrix.mul_one, hc]
    _ = alignedDualMatrix hX hW * X := by
          simpa [V, d₁, d₂, Matrix.mul_assoc] using (congrArg₂ (· * ·)
            (alignedDualMatrix_def hX hW) (spectral_decomp_orderedEigvecs hX)).symm
/-- Simultaneous diagonalization of Loewner-box minimizers of $W \mapsto \langle X, W \rangle +
G(W)$ (`manuscript.tex:632-658`). -/
theorem simDiag_minimizer_of_isMinOn (g : ℝ → ℝ) {κ : ℝ} {W_tilde : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (hW : IsBoxPSD κ W_tilde)
    (hmin : IsMinOn (fun W ↦ ⟪X, W⟫_ℝ + spectralSum g W) {W | IsBoxPSD κ W} W_tilde) :
    let W_hat := alignedDualMatrix hX (isBoxPSD_iff.mp hW).1.isHermitian
    IsBoxPSD κ W_hat ∧ IsMinOn (fun W ↦ ⟪X, W⟫_ℝ + spectralSum g W) {W | IsBoxPSD κ W} W_hat ∧
      ⟪X, W_hat⟫_ℝ + spectralSum g W_hat = ⟪X, W_tilde⟫_ℝ + spectralSum g W_tilde ∧
      X * W_hat = W_hat * X := by
  set hWh := (isBoxPSD_iff.mp hW).1.isHermitian; set W_hat := alignedDualMatrix hX hWh
  have hfeas : IsBoxPSD κ W_hat := isBoxPSD_alignedDualMatrix hX hWh hW
  have hle : ⟪X, W_hat⟫_ℝ ≤ ⟪X, W_tilde⟫_ℝ :=
    frobenius_inner_alignedDualMatrix hX hWh ▸ frobenius_inner_ge_sum_eigenvalues₀_mul_rev hX hWh
  have heq : ⟪X, W_hat⟫_ℝ + spectralSum g W_hat = ⟪X, W_tilde⟫_ℝ + spectralSum g W_tilde :=
    le_antisymm (by linarith [spectralSum_alignedDualMatrix g hX hWh]) (hmin hfeas)
  exact ⟨hfeas, fun W' hW' ↦ heq.trans_le (hmin hW'), heq, mul_alignedDualMatrix_comm hX hWh⟩

private lemma single_mul_diagonal_eq (i j : Fin n) (a : ℝ) (d : Fin n → ℝ) :
    single i j a * diagonal d = single i j (a * d j) := by
  ext p q; simp only [mul_diagonal, single_apply]; split_ifs with h <;> simp [h]
private lemma diagonal_mul_single_eq (d : Fin n → ℝ) (i j : Fin n) (a : ℝ) :
    diagonal d * single i j a = single i j (d i * a) := by
  ext p q; simp only [diagonal_mul, single_apply]; split_ifs with h <;> simp [h]

/-- Orbital commutativity (`manuscript.tex:690`): if $W$ minimizes $Q \mapsto \langle X,
Q W Q^\top \rangle$ over orthogonal matrices, then $X W = W X$. -/
theorem commute_of_orbital_inner_min (hX : X.IsHermitian) (hW : W.IsHermitian)
    (hmin : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 → ⟪X, W⟫_ℝ ≤ ⟪X, Q * W * Qᵀ⟫_ℝ) :
    X * W = W * X := by
  let V := orderedEigvecs hX; let d := orderedEigval hX
  have hVtV := orderedEigvecs_transpose_mul_self hX
  have hVVt := orderedEigvecs_mul_transpose_self hX
  let M : Matrix (Fin n) (Fin n) ℝ := Vᵀ * W * V
  have hMs : Mᵀ = M := by
    simp [M, transpose_mul, (isHermitian_iff_isSymm.mp hW).eq, Matrix.mul_assoc]
  have hW_eq : W = V * M * Vᵀ := by
    rw [show V * M * Vᵀ = (V * Vᵀ) * W * (V * Vᵀ) by simp only [M, Matrix.mul_assoc],
      hVVt, Matrix.one_mul, Matrix.mul_one]
  have hX_tr (N : Matrix (Fin n) (Fin n) ℝ) : ⟪X, V * N * Vᵀ⟫_ℝ = (diagonal d * N).trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      (isHermitian_iff_isSymm.mp hX).eq.trans (spectral_decomp_orderedEigvecs hX)]
    rw [show V * diagonal d * Vᵀ * (V * N * Vᵀ) = V * (diagonal d * N) * Vᵀ by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul],
      trace_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul]
  have hM_min (G : Matrix (Fin n) (Fin n) ℝ) (hG : G * Gᵀ = 1) :
      (diagonal d * M).trace ≤ (diagonal d * (Gᵀ * M * G)).trace := by
    have hQ : (V * Gᵀ * Vᵀ)ᵀ * (V * Gᵀ * Vᵀ) = 1 := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, ← Matrix.mul_assoc G, hG,
        Matrix.one_mul, hVVt]
    have hQWQ : (V * Gᵀ * Vᵀ) * W * (V * Gᵀ * Vᵀ)ᵀ = V * (Gᵀ * M * G) * Vᵀ := by
      simp only [hW_eq, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, ← Matrix.mul_assoc Vᵀ V, hVtV,
        Matrix.one_mul]
    have h1 := hmin _ hQ; rwa [hQWQ, hW_eq, hX_tr M, hX_tr (Gᵀ * M * G)] at h1
  have hdM : diagonal d * M = M * diagonal d := Matrix.ext fun i j ↦ by
    rw [diagonal_mul, mul_diagonal]; by_cases hij : i = j; · subst hij; ring
    have hji : j ≠ i := Ne.symm hij; have hMji : M j i = M i j := congrFun (congrFun hMs i) j
    let P : Matrix (Fin n) (Fin n) ℝ := single i i 1 + single j j 1
    let J : Matrix (Fin n) (Fin n) ℝ := single j i 1 - single i j 1
    have hPP : P * P = P := by ext a b; simp [P, add_mul, mul_add, hij, hji]
    have hJJ : J * J = -P := by ext a b; simp [P, J, sub_mul, mul_sub, hij, hji]; ring
    have hPJ : P * J = J := by ext a b; simp [P, J, add_mul, mul_sub, hij, hji]
    have hJP : J * P = J := by ext a b; simp [P, J, sub_mul, mul_add, hij, hji]; ring
    let u : ℝ → ℝ := fun t ↦ Real.cos t - 1; let s : ℝ → ℝ := Real.sin
    let G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ 1 + u t • P + s t • J
    have hGt (t : ℝ) : (G t)ᵀ = 1 + u t • P - s t • J := by
      have hJt : Jᵀ = -J := by simp only [J, transpose_sub, transpose_single]; abel
      simp [G, P, transpose_add, transpose_smul, hJt, sub_eq_add_neg]
    have hG_orth (t : ℝ) : G t * (G t)ᵀ = 1 := by
      have hcs : 2 * u t + u t ^ 2 + s t ^ 2 = 0 := by
        dsimp [u, s]; linear_combination Real.cos_sq_add_sin_sq t
      rw [hGt]; ext a b
      simp only [G, add_mul, mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
        mul_smul_comm, hPP, hJJ, hPJ, hJP, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul]; linear_combination P a b * hcs
    let C₁ := (diagonal d * (P * M + M * P)).trace; let C₂ := (diagonal d * (M * J - J * M)).trace
    let C₃ := (diagonal d * (P * M * P)).trace; let C₅ := (diagonal d * (J * M * J)).trace
    let C₄ := (diagonal d * (P * M * J - J * M * P)).trace
    let φ (t : ℝ) := u t * C₁ + s t * C₂ + (u t * u t) * C₃ + (u t * s t) * C₄ - (s t * s t) * C₅
    have hineq : IsLocalMin φ 0 := Eventually.of_forall fun t ↦ by
      have h1 := hM_min (G t) (hG_orth t); rw [hGt] at h1
      have hexp : (1 + u t • P - s t • J) * M * (1 + u t • P + s t • J) =
          M + u t • (P * M + M * P) + s t • (M * J - J * M) + (u t * u t) • (P * M * P) +
            (u t * s t) • (P * M * J - J * M * P) - (s t * s t) • (J * M * J) := by
        ext a b; simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
          smul_mul_assoc, mul_smul_comm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_assoc]; ring
      rw [hexp, mul_sub, mul_add, mul_add, mul_add, mul_add] at h1
      simp only [mul_smul_comm, trace_add, trace_sub, trace_smul, smul_eq_mul] at h1
      have hφ0 : φ 0 = 0 := by simp [φ, u, s]
      rw [hφ0]; dsimp only [φ, C₁, C₂, C₃, C₄, C₅]; linarith
    have hu : HasDerivAt u (-Real.sin 0 - 0) 0 :=
      (Real.hasDerivAt_cos 0).sub (hasDerivAt_const 0 1)
    have h0 := hineq.hasDerivAt_eq_zero ((((((hu.mul_const C₁).add
      ((Real.hasDerivAt_sin 0).mul_const C₂)).add ((hu.mul hu).mul_const C₃)).add
      ((hu.mul (Real.hasDerivAt_sin 0)).mul_const C₄)).sub
      (((Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_sin 0)).mul_const C₅)))
    simp only [u, Real.cos_zero, Real.sin_zero, sub_self] at h0
    have htr_eval : C₂ = 2 * (d i - d j) * M i j := by
      have ht1 : (diagonal d * (M * J)).trace = ((J * diagonal d) * M).trace := by
        rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
      dsimp only [C₂]; rw [mul_sub, trace_sub, ht1, ← Matrix.mul_assoc (diagonal d) J M]
      simp only [J, sub_mul, mul_sub, single_mul_diagonal_eq, diagonal_mul_single_eq,
        trace_sub, trace_single_mul, one_mul, mul_one, hMji]; ring
    rw [htr_eval] at h0; linarith
  have hX_eq : X = V * diagonal d * Vᵀ := spectral_decomp_orderedEigvecs hX
  calc X * W = V * (diagonal d * (Vᵀ * V) * M) * Vᵀ := by
        rw [hX_eq, hW_eq]; simp only [Matrix.mul_assoc]
    _ = V * (M * (Vᵀ * V) * diagonal d) * Vᵀ := by rw [hVtV, Matrix.mul_one, hdM, Matrix.mul_one]
    _ = W * X := by rw [hX_eq, hW_eq]; simp only [Matrix.mul_assoc]

/-- Commuting real symmetric matrices admit a simultaneous orthogonal eigenbasis. -/
theorem exists_simultaneous_diag_of_commute {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcomm : A * B = B * A) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
      Qᵀ * Q = 1 ∧ A = Q * diagonal a * Qᵀ ∧ B = Q * diagonal b * Qᵀ := by
  let V := orderedEigvecs hA; let d := orderedEigval hA
  have hVtV := orderedEigvecs_transpose_mul_self hA
  have hVVt := orderedEigvecs_mul_transpose_self hA
  let M : Matrix (Fin n) (Fin n) ℝ := Vᵀ * B * V
  have hB_eq : B = V * M * Vᵀ := by
    rw [show V * M * Vᵀ = (V * Vᵀ) * B * (V * Vᵀ) by simp only [M, Matrix.mul_assoc],
      hVVt, Matrix.one_mul, Matrix.mul_one]
  have hd_eq : Vᵀ * A * V = diagonal d := by
    rw [show Vᵀ * A * V = (Vᵀ * V) * diagonal d * (Vᵀ * V) by
      conv_lhs => rw [spectral_decomp_orderedEigvecs hA]
      dsimp only [V, d]; simp only [Matrix.mul_assoc], hVtV, Matrix.one_mul, Matrix.mul_one]
  have hdM : diagonal d * M = M * diagonal d := by
    rw [← hd_eq, show Vᵀ * A * V * M = Vᵀ * (A * (V * Vᵀ) * B) * V by
        simp only [M, Matrix.mul_assoc], hVVt, Matrix.mul_one, hcomm,
      show Vᵀ * (B * A) * V = Vᵀ * (B * (V * Vᵀ) * A) * V by rw [hVVt, Matrix.mul_one]]
    simp only [M, Matrix.mul_assoc]
  have hM_zero {i j : Fin n} (hne : d i ≠ d j) : M i j = 0 := by
    have hij := congrFun (congrFun hdM i) j; rw [diagonal_mul, mul_diagonal] at hij
    exact (mul_eq_zero.mp (show (d i - d j) * M i j = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr hne)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin n, d i ≠ d j → δ ≤ |d i - d j| := by
    let S := Finset.univ.filter fun p : Fin n × Fin n ↦ d p.1 ≠ d p.2
    by_cases hne : S.Nonempty
    · exact ⟨S.inf' hne fun p ↦ |d p.1 - d p.2|, (Finset.lt_inf'_iff hne).mpr fun p hp ↦
        abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2), fun i j h ↦
          Finset.inf'_le (fun p : Fin n × Fin n ↦ |d p.1 - d p.2|)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), h⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun i j h ↦ (Finset.notMem_empty (i, j)
        (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim⟩
  rcases hδ_ex with ⟨δ, hδ, hgap⟩
  let t : ℝ := δ / (3 * (‖M‖ + 1)); have ht : 0 < t := by positivity
  have htM : t * ‖M‖ < δ / 2 := by
    rw [show t * ‖M‖ = δ * ‖M‖ / (3 * (‖M‖ + 1)) by dsimp [t]; ring,
      div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [norm_nonneg M]
  have hKh : (diagonal d + t • M).IsHermitian := isHermitian_iff_isSymm.mpr
    ((isHermitian_iff_isSymm.mp (isHermitian_diagonal d)).add
      ((isHermitian_iff_isSymm.mp (isHermitian_mul_mul_transpose hB)).smul t))
  let U := orderedEigvecs hKh; let μ := orderedEigval hKh
  have hUtU := orderedEigvecs_transpose_mul_self hKh
  have hUUt := orderedEigvecs_mul_transpose_self hKh
  have hclose {i₀ k : Fin n} (hu : U i₀ k ≠ 0) : |μ k - d i₀| < δ / 2 := by
    let w : Fin n → ℝ := fun i ↦ if d i = d i₀ then U i k else 0
    have hw_eq (i : Fin n) : (μ k - d i₀) * w i = t * (M *ᵥ w) i := by
      have hev := congrFun (mulVec_col_orderedEigvecs hKh k) i
      simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, col_apply, smul_eq_mul,
        mulVec_diagonal] at hev
      have hMw : (M *ᵥ w) i = if d i = d i₀ then (M *ᵥ U.col k) i else 0 := by
        simp only [mulVec, dotProduct, col_apply]; by_cases hdi : d i = d i₀
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdi h]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hdj : d j = d i₀
          · simp [w, hdj]
          · simp [w, hdj, hM_zero (hdi.symm ▸ Ne.symm hdj)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdi]
          refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hdj : d j = d i₀
          · simp [w, hdj, hM_zero (hdj.symm ▸ hdi)]
          · simp [w, hdj]
      rw [hMw]; dsimp only [w]; by_cases hdi : d i = d i₀
      · rw [ite_eq_left_iff.mpr (absurd hdi), ite_eq_left_iff.mpr (absurd hdi)]
        change (μ k - d i₀) * U i k = t * (M *ᵥ U.col k) i; rw [← hdi]; linarith
      · simp [hdi]
    have hM_norm : ∑ i, (M *ᵥ w) i ^ 2 ≤ ‖M‖ ^ 2 * ∑ i, w i ^ 2 := by
      rw [show ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 by
        rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]; simp [sq],
        Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) w
    have hw_pos : 0 < ∑ i, w i ^ 2 := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
      simpa only [w, ↓reduceIte] using sq_pos_of_ne_zero hu
    have hsq_le : (μ k - d i₀) ^ 2 * ∑ i, w i ^ 2 ≤ (t * ‖M‖) ^ 2 * ∑ i, w i ^ 2 := by
      rw [Finset.mul_sum, show ∑ x, (μ k - d i₀) ^ 2 * w x ^ 2 = ∑ x, ((μ k - d i₀) * w x) ^ 2
        from Finset.sum_congr rfl fun _ _ ↦ by ring]
      simp_rw [hw_eq, mul_pow, ← Finset.mul_sum, mul_assoc]; gcongr
    exact abs_lt_of_sq_lt_sq ((le_of_mul_le_mul_right hsq_le hw_pos).trans_lt
      (pow_lt_pow_left₀ htM (by positivity) two_ne_zero)) (by positivity)
  let a : Fin n → ℝ := fun k ↦ ∑ j, U j k ^ 2 * d j
  let b : Fin n → ℝ := fun k ↦ (μ k - a k) / t
  have hdU : diagonal d * U = U * diagonal a := Matrix.ext fun i k ↦ by
    rw [diagonal_mul, mul_diagonal]; by_cases hu : U i k = 0; · simp [hu]
    have hcol : ∑ j, U j k ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using congrFun (congrFun hUtU k) k
    have hak : a k = d i := by
      rw [show a k = ∑ j, U j k ^ 2 * d i from Finset.sum_congr rfl fun j _ ↦ by
        by_cases huj : U j k = 0; · simp [huj]
        have hdj : d j = d i := by_contra fun hne ↦ by
          linarith [hgap j i hne, abs_sub_le (d j) (μ k) (d i),
            abs_sub_comm (μ k) (d j) ▸ hclose huj, hclose hu]
        rw [hdj], ← Finset.sum_mul, hcol, one_mul]
    rw [hak, mul_comm]
  have hMU : M * U = U * diagonal b := Matrix.ext fun i k ↦ by
    have hKU : (diagonal d + t • M) * U = U * diagonal μ := by
      simpa [U, μ, Matrix.mul_assoc, hUtU] using
        congrArg (· * U) (spectral_decomp_orderedEigvecs hKh)
    have hik := congrFun (congrFun hKU i) k; have hdik := congrFun (congrFun hdU i) k
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      diagonal_mul, mul_diagonal] at hik
    rw [diagonal_mul, mul_diagonal] at hdik; rw [mul_diagonal]
    exact (mul_right_inj' ht.ne').mp <| (show t * (M * U) i k = U i k * (μ k - a k) by
      linarith).trans <| by dsimp [b]; field_simp
  refine ⟨V * U, a, b, ?_, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul, hUtU]
  · rw [show (V * U) * diagonal a * (V * U)ᵀ = V * (U * diagonal a * Uᵀ) * Vᵀ by
      simp only [transpose_mul, Matrix.mul_assoc], ← hdU,
      show V * (diagonal d * U * Uᵀ) * Vᵀ = V * (diagonal d * (U * Uᵀ)) * Vᵀ by
      simp only [Matrix.mul_assoc], hUUt, Matrix.mul_one]
    exact spectral_decomp_orderedEigvecs hA
  · rw [show (V * U) * diagonal b * (V * U)ᵀ = V * (U * diagonal b * Uᵀ) * Vᵀ by
      simp only [transpose_mul, Matrix.mul_assoc], ← hMU,
      show V * (M * U * Uᵀ) * Vᵀ = V * (M * (U * Uᵀ)) * Vᵀ by
      simp only [Matrix.mul_assoc], hUUt, Matrix.mul_one, hB_eq]

/-! ### Section 3: Spectral Cluster Derivatives and Smooth Trace Calculus -/

private lemma abs_orderedEigval_sub_le (X Y : selfAdjoint (Matrix (Fin n) (Fin n) ℝ))
    (i : Fin n) : |orderedEigval X.2.star_eq i - orderedEigval Y.2.star_eq i| ≤ ‖X - Y‖ := by
  let hX : X.1.IsHermitian := X.2.star_eq; let hY : Y.1.IsHermitian := Y.2.star_eq
  exact abs_le.mpr (abs_le_of_sq_le_sq'
    ((Finset.single_le_sum (f := fun k ↦ (hX.eigenvalues₀ k - hY.eigenvalues₀ k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)).trans
      (hX.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hY)) (norm_nonneg (X - Y)))

private lemma cfc_eq_orderedEigvecs_conj (φ : ℝ → ℝ) (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    cfc φ A.1 = orderedEigvecs A.2.star_eq *
      diagonal (fun j ↦ φ (orderedEigval A.2.star_eq j)) * (orderedEigvecs A.2.star_eq)ᵀ := by
  have hA : A.1.IsHermitian := A.2.star_eq
  rw [hA.cfc_eq, IsHermitian.cfc]; exact eigUnitary_conj_diagonal_comp hA φ

/-- Continuous `ℝ`-linear functional $H \mapsto \langle A, H \rangle_F$ on `selfAdjoint`. -/
noncomputable def innerSelfAdjointCLM (A : Matrix (Fin n) (Fin n) ℝ) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ where
  toFun H := ⟪A, (H : Matrix (Fin n) (Fin n) ℝ)⟫_ℝ
  map_add' _ _ := by simp [AddSubgroup.coe_add, inner_add_right]
  map_smul' r H := by
    change ⟪A, r • H.1⟫_ℝ = r • ⟪A, H.1⟫_ℝ
    simp only [frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  cont := continuous_const.inner continuous_subtype_val
@[simp] lemma innerSelfAdjointCLM_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (H : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) : innerSelfAdjointCLM A H = ⟪A, H.1⟫_ℝ := by rfl
/-- Continuous `ℝ`-linear map $H \mapsto \langle \sum_{j \in C} v_j v_j^\top, H \rangle_F$
(`manuscript.tex:666, 670`). -/
noncomputable def clusterProjCLM (V : Matrix (Fin n) (Fin n) ℝ) (C : Finset (Fin n)) :
    selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] ℝ :=
  innerSelfAdjointCLM (∑ j ∈ C, vecMulVec (V.col j) (V.col j))
theorem clusterProjCLM_def (V : Matrix (Fin n) (Fin n) ℝ) (C : Finset (Fin n)) :
    clusterProjCLM V C = innerSelfAdjointCLM (∑ j ∈ C, vecMulVec (V.col j) (V.col j)) := by rfl
@[simp] lemma clusterProjCLM_apply (V : Matrix (Fin n) (Fin n) ℝ) (C : Finset (Fin n))
    (H : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    clusterProjCLM V C H = ⟪∑ j ∈ C, vecMulVec (V.col j) (V.col j), H.1⟫_ℝ := by rfl

/-- Fréchet derivative of a complete multiplicity-cluster eigenvalue sum $Y \mapsto \sum_{j \in C}
\lambda_j(Y)$ at $X \in \mathcal{S}^n$ (`manuscript.tex:662`). -/
theorem hasFDerivAt_sum_eigenvalues₀_cluster (X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ))
    (C : Finset (Fin n)) (lam0 : ℝ) (hC : ∀ j : Fin n, j ∈ C ↔ orderedEigval X.2.star_eq j = lam0) :
    HasFDerivAt (fun Y ↦ ∑ j ∈ C, orderedEigval Y.2.star_eq j)
      (clusterProjCLM (orderedEigvecs X.2.star_eq) C) X := by
  let hX : X.1.IsHermitian := X.2.star_eq; let V := orderedEigvecs hX
  have hgap_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ j ∉ C, 4 * δ ≤ |orderedEigval hX j - lam0| := by
    by_cases hne : Cᶜ.Nonempty
    · let m := Cᶜ.inf' hne fun j ↦ |orderedEigval hX j - lam0|
      have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun j hj ↦
        abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ (Finset.mem_compl.mp hj) ((hC j).mpr heq))
      exact ⟨m / 4, by positivity, fun j hj ↦ by
        linarith [Finset.inf'_le (fun k ↦ |orderedEigval hX k - lam0|) (Finset.mem_compl.mpr hj)]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun j hj ↦ (Finset.notMem_empty j (hne ▸ Finset.mem_compl.mpr hj)).elim⟩
  rcases hgap_ex with ⟨δ, hδ, hgap⟩
  let b : ContDiffBump lam0 := ⟨2 * δ, 3 * δ, by positivity, by linarith⟩
  let f : ℝ → ℝ := fun t ↦ b t * t
  have hf_near (t : ℝ) (ht : |t - lam0| ≤ 2 * δ) : f t = t := by
    simp [f, b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, b] using ht)]
  have hf_far (t : ℝ) (ht : 3 * δ ≤ |t - lam0|) : f t = 0 := by
    simp [f, b.zero_of_le_dist (by simpa [Real.dist_eq, b] using ht)]
  have hderiv_in : deriv f lam0 = 1 := (Filter.EventuallyEq.deriv_eq <| Filter.Eventually.mono
    (Metric.ball_mem_nhds lam0 (by positivity : 0 < 2 * δ)) fun t ht ↦
      hf_near t (by rw [Real.dist_eq] at ht; exact ht.le)).trans (deriv_id lam0)
  have hderiv_out (μ : ℝ) (hμ : 4 * δ ≤ |μ - lam0|) : deriv f μ = 0 :=
    (Filter.EventuallyEq.deriv_eq <| Filter.Eventually.mono (Metric.ball_mem_nhds μ hδ) fun t ht ↦
      hf_far t <| by
        rw [Real.dist_eq, abs_sub_comm] at ht; linarith [abs_sub_le μ t lam0]).trans
      (deriv_const μ 0)
  have hev_trace : (fun Y : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
        ∑ j ∈ C, orderedEigval Y.2.star_eq j) =ᶠ[𝓝 X] Matrix.traceSpectralFun f := by
    filter_upwards [Metric.ball_mem_nhds X hδ] with Y hY_ball
    rw [Metric.mem_ball, dist_eq_norm] at hY_ball
    have hpert (j : Fin n) := (abs_orderedEigval_sub_le Y X j).trans_lt hY_ball
    rw [← spectralSum_eq_traceSpectralFun f Y, spectralSum_eq_sum_orderedEigval f Y.2.star_eq,
      ← Finset.sum_add_sum_compl C, Finset.sum_congr rfl fun j hj ↦ hf_near _ <| by
        have hp := hpert j; rw [(hC j).mp hj] at hp; linarith, Finset.sum_eq_zero fun j hj ↦
      hf_far _ <| by
        have hp' := abs_sub_comm (orderedEigval Y.2.star_eq j) (orderedEigval hX j) ▸ hpert j
        linarith [abs_sub_le (orderedEigval hX j) (orderedEigval Y.2.star_eq j) lam0,
          hgap j (Finset.mem_compl.mp hj)], add_zero]
  have hclm_eq : Matrix.traceSpectralGradCLM f X = clusterProjCLM V C := by
    ext H; rw [Matrix.traceSpectralGradCLM_eq_inner, clusterProjCLM_apply]; congr 1
    rw [cfc_eq_orderedEigvecs_conj (deriv f) X, mul_diagonal_mul_transpose_eq_sum_vecMulVec,
      ← Finset.sum_add_sum_compl C]
    have hCsum : ∑ j ∈ C, deriv f (orderedEigval hX j) • vecMulVec (V.col j) (V.col j) =
        ∑ j ∈ C, vecMulVec (V.col j) (V.col j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(hC j).mp hj, hderiv_in, one_smul]
    have hCcomp : ∑ j ∈ Cᶜ, deriv f (orderedEigval hX j) • vecMulVec (V.col j) (V.col j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hderiv_out _ (hgap j (Finset.mem_compl.mp hj)), zero_smul]
    exact (congrArg₂ (· + ·) hCsum hCcomp).trans (add_zero _)
  rw [← hclm_eq]
  exact (Matrix.hasFDerivAt_traceSpectralFun (b.contDiff.mul contDiff_id) X).congr_of_eventuallyEq
    hev_trace
/-- Fréchet derivative of a simple eigenvalue $Y \mapsto \lambda_i(Y)$ at $X \in \mathcal{S}^n$
(`manuscript.tex:666`). -/
theorem hasFDerivAt_eigenvalues₀_of_simple (X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) (i : Fin n)
    (hsimple : ∀ j : Fin n, j ≠ i → orderedEigval X.2.star_eq j ≠ orderedEigval X.2.star_eq i) :
    HasFDerivAt (fun Y ↦ orderedEigval Y.2.star_eq i)
      (innerSelfAdjointCLM (vecMulVec
        ((orderedEigvecs X.2.star_eq).col i) ((orderedEigvecs X.2.star_eq).col i))) X := by
  convert hasFDerivAt_sum_eigenvalues₀_cluster X {i} _ (fun j ↦ ⟨fun h ↦ Finset.mem_singleton.mp h
    ▸ rfl, fun h ↦ Finset.mem_singleton.mpr (by_contra fun hne ↦ hsimple j hne h)⟩) using 1
  · funext Y; exact (Finset.sum_singleton _ i).symm
  · ext H; simp
/-- Fréchet derivative of an isolated contiguous cluster sum $\sum_{j=i}^{i+k} \lambda_j(Y)$
(`manuscript.tex:668-671`). -/
theorem hasFDerivAt_sum_eigenvalues₀_Icc (X : selfAdjoint (Matrix (Fin n) (Fin n) ℝ))
    (i ik : Fin n) (heq : ∀ j ∈ Finset.Icc i ik, orderedEigval X.2.star_eq j =
        orderedEigval X.2.star_eq i)
    (hiso : ∀ j ∉ Finset.Icc i ik, orderedEigval X.2.star_eq j ≠ orderedEigval X.2.star_eq i) :
    HasFDerivAt (fun Y ↦ ∑ j ∈ Finset.Icc i ik, orderedEigval Y.2.star_eq j)
      (clusterProjCLM (orderedEigvecs X.2.star_eq) (Finset.Icc i ik)) X :=
  hasFDerivAt_sum_eigenvalues₀_cluster X (Finset.Icc i ik) _ fun j ↦
    ⟨fun hj ↦ heq j hj, fun h ↦ by_contra fun hnj ↦ hiso j hnj h⟩

/-- Openness of `{W : selfAdjoint | HasEigenvaluesIn s W.1}` for open `s ⊆ ℝ`. -/
theorem isOpen_hasEigenvaluesIn_selfAdjoint {s : Set ℝ} (hs : IsOpen s) :
    IsOpen {W : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | HasEigenvaluesIn s W.1} := by
  rw [isOpen_iff_mem_nhds]; intro W hW
  rcases isEmpty_or_nonempty (Fin n) with h0 | hne
  · refine Metric.mem_nhds_iff.mpr ⟨1, one_pos, fun A _ ↦ hasEigenvaluesIn_iff.mpr
      ⟨A.2.star_eq, fun k ↦ h0.elim (Fin.cast (Fintype.card_fin n) k)⟩⟩
  let lam := orderedEigval W.2.star_eq
  have hmem (i : Fin n) : lam i ∈ s := by
    rcases hasEigenvaluesIn_iff.mp hW with ⟨hWh, hm⟩
    obtain rfl : hWh = W.2.star_eq := Subsingleton.elim _ _; exact hm _
  choose r hr_pos hr_ball using fun i : Fin n ↦ Metric.isOpen_iff.mp hs _ (hmem i)
  refine Metric.mem_nhds_iff.mpr ⟨Finset.univ.inf' Finset.univ_nonempty r,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr_pos i, fun A hA ↦ ?_⟩
  let hA' : A.1.IsHermitian := A.2.star_eq
  refine hasEigenvaluesIn_iff.mpr ⟨hA', fun k ↦ ?_⟩
  let i := Fin.cast (Fintype.card_fin n) k
  have heig : hA'.eigenvalues₀ k = orderedEigval hA' i := by simp [orderedEigval, i]
  rw [heig]; refine hr_ball i ?_; rw [Metric.mem_ball, Real.dist_eq]
  rw [Metric.mem_ball, dist_eq_norm] at hA
  exact (abs_orderedEigval_sub_le A W i).trans_lt
    (hA.trans_le (Finset.inf'_le r (Finset.mem_univ i)))

/-- Fréchet derivative of `A ↦ spectralSum f A.1` on `selfAdjoint` for $C^1$ `f` on open convex `s`
containing all eigenvalues of `W`. -/
theorem hasFDerivAt_spectralSum_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s)
    {W : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)} (hW : HasEigenvaluesIn s W.1) :
    HasFDerivAt (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ spectralSum f A.1)
      (innerSelfAdjointCLM (orderedEigvecs W.2.star_eq *
        diagonal (fun i ↦ deriv f (orderedEigval W.2.star_eq i)) *
        (orderedEigvecs W.2.star_eq)ᵀ)) W := by
  have hfn : (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ spectralSum f A.1) =
      Matrix.traceSpectralFun f := funext (spectralSum_eq_traceSpectralFun f)
  have hclm : Matrix.traceSpectralGradCLM f W = innerSelfAdjointCLM (orderedEigvecs W.2.star_eq *
      diagonal (fun i ↦ deriv f (orderedEigval W.2.star_eq i)) *
      (orderedEigvecs W.2.star_eq)ᵀ) := by
    ext H; rw [Matrix.traceSpectralGradCLM_eq_inner, innerSelfAdjointCLM_apply,
      cfc_eq_orderedEigvecs_conj (deriv f) W]
  rw [hfn, ← hclm]
  exact Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn hs_open hs_conv hf
    ((hasEigenvaluesIn_iff_spectrum_subset W.2.star_eq).mp hW)

/-- Local $C^1$ smoothness of `A ↦ spectralSum f A.1` on `selfAdjoint` for $C^1$ `f` on open
convex `s` containing all eigenvalues of `W`. -/
theorem contDiffAt_spectralSum_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s)
    {W : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)} (hW : HasEigenvaluesIn s W.1) :
    ContDiffAt ℝ 1 (fun A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦ spectralSum f A.1) W := by
  rcases isEmpty_or_nonempty (Fin n) with h0 | _
  · convert contDiffAt_const (c := (0 : ℝ)) with A
    rw [spectralSum_eq_sum_orderedEigval f A.2.star_eq]; simp
  let lam := orderedEigval W.2.star_eq
  obtain ⟨ia, -, hia⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty lam
  obtain ⟨ib, -, hib⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
  have hmem (i : Fin n) : lam i ∈ s := by
    rcases hasEigenvaluesIn_iff.mp hW with ⟨hWh, hm⟩
    obtain rfl : hWh = W.2.star_eq := Subsingleton.elim _ _; exact hm _
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hs_open _ (hmem ia)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hs_open _ (hmem ib)
  let δ : ℝ := min δ₁ δ₂ / 3; have hδ : 0 < δ := by positivity
  let a := lam ia; let b := lam ib
  have hab : a ≤ b := by
    linarith [hia.symm.trans_le ((Finset.inf'_le lam (Finset.mem_univ ia)).trans
      ((Finset.le_sup' lam (Finset.mem_univ ia)).trans_eq hib))]
  let c := (a + b) / 2; let r := (b - a) / 2 + δ; let R := (b - a) / 2 + 2 * δ
  have hball_sub : Metric.closedBall c R ⊆ s := fun x hx ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    have ha_in : c - R ∈ s := hb₁ <| by
      rw [Metric.mem_ball, Real.dist_eq, show c - R - a = -(2 * δ) by dsimp [c, R]; ring, abs_neg,
        abs_of_pos (by positivity)]; dsimp [δ]; linarith [min_le_left δ₁ δ₂]
    have hb_in : c + R ∈ s := hb₂ <| by
      rw [Metric.mem_ball, Real.dist_eq, show c + R - b = 2 * δ by dsimp [c, R]; ring,
        abs_of_pos (by positivity)]; dsimp [δ]; linarith [min_le_right δ₁ δ₂]
    exact hs_conv.ordConnected.out ha_in hb_in
      ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  let bump : ContDiffBump c := ⟨r, R, by dsimp [r]; linarith, by dsimp [r, R]; linarith⟩
  let F : ℝ → ℝ := fun t ↦ bump t * f t
  have hfF : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ s
    · exact bump.contDiffAt.mul (hf.contDiffAt (hs_open.mem_nhds hx))
    · have hxR : x ∈ (Metric.closedBall c R)ᶜ := fun h ↦ hx (hball_sub h)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <|
        Filter.Eventually.mono (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hxR) fun y hy ↦ by
          simp [F, bump.zero_of_le_dist (not_le.mp (by simpa [Metric.mem_closedBall] using hy)).le]
  have hCF : ContDiffAt ℝ 1 (Matrix.traceSpectralFun F :
      selfAdjoint (Matrix (Fin n) (Fin n) ℝ) → ℝ) W := by
    rw [contDiffAt_one_iff]
    refine ⟨fun (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) ↦ LinearMap.mkContinuous
        { toFun := fun (H : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) ↦
            ∑ i : Fin n, ∑ j : Fin n, cfc (deriv F) A.1 i j * H.1 i j
          map_add' := fun _ _ ↦ by
            simp only [AddSubgroup.coe_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r H ↦ by
            have hcoe : (r • H).1 = r • H.1 := rfl
            simp only [hcoe, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
        ‖cfc (deriv F) A.1‖ fun H ↦ by
          calc ‖∑ i, ∑ j, cfc (deriv F) A.1 i j * H.1 i j‖
              = |⟪cfc (deriv F) A.1, H.1⟫_ℝ| := by
                  rw [← frobenius_real_inner_eq_sum_mul, Real.norm_eq_abs]
            _ ≤ ‖cfc (deriv F) A.1‖ * ‖H.1‖ := abs_real_inner_le_norm _ _
            _ = ‖cfc (deriv F) A.1‖ * ‖H‖ := rfl,
      Set.univ, Filter.univ_mem, continuousOn_univ.mpr (Metric.continuous_iff.mpr ?_),
      fun A _ ↦ (Matrix.hasFDerivAt_traceSpectralFun hfF A).congr_fderiv
        (ContinuousLinearMap.ext fun H ↦ by
          rw [Matrix.traceSpectralGradCLM_eq_inner, frobenius_real_inner_eq_sum_mul]; rfl)⟩
    intro A ε hε
    have hcfc : ContinuousAt (fun B : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
        cfc (deriv F) B.1) A :=
      ((TauCeti.continuousOn_matrix_cfc (n := Fin n) (𝕜 := ℝ)
        (hfF.continuous_deriv le_rfl)).comp continuous_subtype_val.continuousOn
        fun B _ ↦ B.2.star_eq).continuousAt Filter.univ_mem
    have hcfc' : Tendsto (fun B : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
        ‖cfc (deriv F) B.1 - cfc (deriv F) A.1‖) (𝓝 A) (𝓝 0) := by
      have ht : Tendsto (fun B : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) ↦
          cfc (deriv F) B.1 - cfc (deriv F) A.1) (𝓝 A) (𝓝 0) :=
        sub_self (cfc (deriv F) A.1) ▸ hcfc.sub_const _
      simpa [norm_zero] using ht.norm
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hcfc' ε hε
    refine ⟨δ, hδ_pos, fun B hB ↦ ?_⟩
    rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun H ↦ by
      calc ‖(∑ i, ∑ j, cfc (deriv F) B.1 i j * H.1 i j) -
              (∑ i, ∑ j, cfc (deriv F) A.1 i j * H.1 i j)‖
          = |⟪cfc (deriv F) B.1 - cfc (deriv F) A.1, H.1⟫_ℝ| := by
              simp only [← frobenius_real_inner_eq_sum_mul, ← inner_sub_left, Real.norm_eq_abs]
        _ ≤ ‖cfc (deriv F) B.1 - cfc (deriv F) A.1‖ * ‖H.1‖ := abs_real_inner_le_norm _ _
        _ = ‖cfc (deriv F) B.1 - cfc (deriv F) A.1‖ * ‖H‖ := rfl).trans_lt
      (by simpa [Real.dist_eq] using hδ_lt hB)
  refine hCF.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds W hδ] with A hA_ball
  rw [Metric.mem_ball, dist_eq_norm] at hA_ball
  rw [← spectralSum_eq_traceSpectralFun F A, spectralSum_eq_sum_orderedEigval f A.2.star_eq,
    spectralSum_eq_sum_orderedEigval F A.2.star_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpert := abs_le.mp ((abs_orderedEigval_sub_le A W i).trans hA_ball.le)
  have hai : a ≤ lam i := le_of_eq_of_le hia.symm (Finset.inf'_le lam (Finset.mem_univ i))
  have hbi : lam i ≤ b := le_of_le_of_eq (Finset.le_sup' lam (Finset.mem_univ i)) hib
  have hball_in : orderedEigval A.2.star_eq i ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact abs_le.mpr ⟨by dsimp [c, r]; linarith, by dsimp [c, r]; linarith⟩
  dsimp only [F]; rw [bump.one_of_mem_closedBall hball_in, one_mul]

private lemma orderedEigval_diagonal_of_antitone {d : Fin n → ℝ} (hd : Antitone d) :
    orderedEigval (isHermitian_diagonal d) = d := by
  let e := finCongr (Fintype.card_fin n)
  have h1 : (isHermitian_diagonal d).eigenvalues₀ = d ∘ e :=
    eq_of_antitone_of_multiset_map_eq (isHermitian_diagonal d).eigenvalues₀_antitone
      (fun a b hab ↦ hd (Fin.le_def.mpr hab)) <| by
      rw [multiset_eigenvalues₀_diagonal, ← multiset_map_univ_equiv e, Multiset.map_map]
  ext i; rw [orderedEigval_def, h1]; simp [e]
end OrderedBasis

/-- Counterexample to un-isolated partial-cluster differentiability on $3 \times 3$ symmetric
matrices (`manuscript.tex:668-671`; see `README.md` `## Formalization Notes`). -/
theorem not_differentiableAt_partial_cluster_fin3 :
    let X₀ : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) := ⟨1, IsSelfAdjoint.one _⟩
    orderedEigval X₀.2.star_eq 0 = orderedEigval X₀.2.star_eq 1 ∧
      ¬ DifferentiableAt ℝ (fun Y : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) ↦
          orderedEigval Y.2.star_eq 0 + orderedEigval Y.2.star_eq 1) X₀ := by
  dsimp only; let X₀ : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) := ⟨1, IsSelfAdjoint.one _⟩
  have heig3 (Y : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ)) (v : Fin 3 → ℝ) (hv : Antitone v)
      (hc : Y.1.charpoly = (diagonal v).charpoly) :
      orderedEigval (IsSelfAdjoint.star_eq Y.2) = v := by
    let hY : Y.1.IsHermitian := IsSelfAdjoint.star_eq Y.2
    ext i; exact (orderedEigval_def hY i).trans ((congrFun
      (eigenvalues₀_eq_of_charpoly_eq hY (isHermitian_diagonal v) hc) _).trans
      (congrFun (orderedEigval_diagonal_of_antitone hv) i))
  have hX₀ : orderedEigval X₀.2.star_eq = fun _ ↦ (1 : ℝ) := heig3 X₀ _ (fun _ _ _ ↦ le_rfl)
    (congrArg Matrix.charpoly (diagonal_one (n := Fin 3) (α := ℝ)).symm)
  refine ⟨by rw [hX₀], fun hdiff ↦ not_differentiableAt_abs_zero ?_⟩
  let H : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) :=
    ⟨diagonal ![1, 0, -1], (isHermitian_diagonal _).isSelfAdjoint⟩
  let γ (t : ℝ) : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) := X₀ + t • H
  have hγ0 : γ 0 = X₀ := by ext i j; simp [γ]
  let Φ (Y : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ)) :=
    orderedEigval Y.2.star_eq 0 + orderedEigval Y.2.star_eq 1
  have hcomp_diff : DifferentiableAt ℝ (fun t : ℝ ↦ Φ (γ t) - 2) 0 :=
    (DifferentiableAt.comp (0 : ℝ) (hγ0.symm ▸ hdiff : DifferentiableAt ℝ Φ (γ 0))
      ((differentiableAt_id.smul_const H).const_add X₀)).sub (differentiableAt_const 2)
  have hcomp_eq : (fun t : ℝ ↦ Φ (γ t) - 2) = abs := funext fun t ↦ by
    have hγ_mat : (γ t).1 = diagonal ![1 + t, 1, 1 - t] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [γ, X₀, H]; ring
    have hchar : (γ t).1.charpoly = (diagonal (![1 + |t|, 1, 1 - |t|] : Fin 3 → ℝ)).charpoly := by
      rw [hγ_mat]; rcases le_total 0 t with ht | ht
      · simp [abs_of_nonneg ht]
      · simp only [abs_of_nonpos ht, sub_neg_eq_add, charpoly_diagonal, Fin.prod_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_sub, map_neg,
          map_one]; ring
    have heig := heig3 (γ t) ![1 + |t|, 1, 1 - |t|]
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all; linarith [abs_nonneg t]) hchar
    simp [Φ, heig]; ring
  rwa [hcomp_eq] at hcomp_diff

/-! ### Section 4: Spectral Subdifferentials and Chandler Davis Strong Convexity Lifting -/

section SubdiffAndConvexity
variable {n : ℕ}

private lemma doublyStochastic_col_sum {V U : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1)
    (hU : Uᵀ * U = 1) (j : Fin n) : ∑ i : Fin n, ((Vᵀ * U) i j) ^ 2 = 1 := by
  have hM : (Vᵀ * U)ᵀ * (Vᵀ * U) = 1 := by
    rw [show (Vᵀ * U)ᵀ * (Vᵀ * U) = Uᵀ * (V * Vᵀ) * U by simp [Matrix.mul_assoc],
      mul_transpose_self_of_transpose_mul_self hV, Matrix.mul_one, hU]
  have hjj := congrFun (congrFun hM j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  simpa only [transpose_apply, sq] using hjj
private lemma doublyStochastic_row_sum {V U : Matrix (Fin n) (Fin n) ℝ} (hV : Vᵀ * V = 1)
    (hU : Uᵀ * U = 1) (i : Fin n) : ∑ j : Fin n, ((Vᵀ * U) i j) ^ 2 = 1 := by
  simp_rw [show ∀ j : Fin n, (Vᵀ * U) i j = (Uᵀ * V) j i from fun j ↦ by
    rw [← transpose_apply (Vᵀ * U), transpose_mul, transpose_transpose]]
  exact doublyStochastic_col_sum hU hV i

/-- Spectral convex subgradient inequality (`manuscript.tex:689`). -/
theorem mem_spectralConvexSubdiff_imp_subgrad {S : Set ℝ} {g : ℝ → ℝ}
    {W Z W' : Matrix (Fin n) (Fin n) ℝ} (hZ : Z ∈ spectralConvexSubdiff S g W)
    (hW' : HasEigenvaluesIn S W') : spectralSum g W + ⟪Z, W' - W⟫_ℝ ≤ spectralSum g W' := by
  rcases mem_spectralConvexSubdiff_iff.mp hZ with ⟨V, w, z, hV, _, rfl, hz, rfl⟩
  rcases hasEigenvaluesIn_iff.mp hW' with ⟨hW'h, hw'S⟩
  let U := orderedEigvecs hW'h; let w' := orderedEigval hW'h
  have hU : Uᵀ * U = 1 := orderedEigvecs_transpose_mul_self hW'h
  have hrow (f : Fin n → ℝ) : ∑ i, f i = ∑ i, ∑ j, ((Vᵀ * U) i j) ^ 2 * f i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_mul, doublyStochastic_row_sum hV hU i, one_mul]
  rw [spectralSum_conj_of_transpose_mul_self g hV, spectralSum_diagonal,
    spectralSum_eq_sum_orderedEigval g hW'h, inner_sub_right]
  have hZW' : ⟪V * diagonal z * Vᵀ, W'⟫_ℝ = ∑ i, ∑ j, ((Vᵀ * U) i j) ^ 2 * (z i * w' j) := by
    rw [congrArg (⟪V * diagonal z * Vᵀ, ·⟫_ℝ) (spectral_decomp_orderedEigvecs hW'h),
      frobenius_inner_conj_diagonal_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hZW : ⟪V * diagonal z * Vᵀ, V * diagonal w * Vᵀ⟫_ℝ =
      ∑ i, ∑ j, ((Vᵀ * U) i j) ^ 2 * (z i * w i) :=
    (frobenius_inner_conj_diagonal_same hV z w).trans (hrow _)
  have hgW' : ∑ j, g (w' j) = ∑ i, ∑ j, ((Vᵀ * U) i j) ^ 2 * g (w' j) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_mul, doublyStochastic_col_sum hV hU j, one_mul]
  rw [hZW', hZW, hrow fun i ↦ g (w i), hgW', ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ by
    nlinarith [(mem_convexSubdiffOn_iff.mp (hz i)).2 (w' j) (hw'S _), sq_nonneg ((Vᵀ * U) i j)]
/-- Spectral concave supergradient inequality (`manuscript.tex:676`). -/
theorem mem_spectralSuperdiff_imp_supergrad {ρ : ℝ → ℝ} {X U X' : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ spectralSuperdiff ρ X) (hX' : X'.PosSemidef) :
    spectralSum ρ X' ≤ spectralSum ρ X + ⟪U, X' - X⟫_ℝ := by
  have hneg_mem : -U ∈ spectralConvexSubdiff (Ici 0) (fun t ↦ -ρ t) X := by
    rcases mem_spectralSuperdiff_iff.mp hU with ⟨V, lam, y, hV, hlam, rfl, hy, rfl⟩
    refine mem_spectralConvexSubdiff_iff.mpr ⟨V, lam, -y, hV, hlam, rfl, fun i ↦ ?_, ?_⟩
    · rcases mem_concaveSubdiffIci_iff.mp (mem_regSubdiff_iff.mp (hy i)).1 with ⟨hi0, hsup⟩
      exact mem_convexSubdiffOn_iff.mpr ⟨hi0, fun t ht ↦ by
        simp only [Pi.neg_apply]; linarith [hsup t ht]⟩
    · have hd : diagonal (-y) = -diagonal y := by ext a b; by_cases h : a = b <;> simp [h]
      rw [hd, Matrix.mul_neg, Matrix.neg_mul]
  have hsub := mem_spectralConvexSubdiff_imp_subgrad hneg_mem
    (hasEigenvaluesIn_iff.mpr ⟨hX'.isHermitian, fun i ↦ hX'.eigenvalues₀_nonneg i⟩)
  have hsum_neg (M : Matrix (Fin n) (Fin n) ℝ) :
      spectralSum (fun t ↦ -ρ t) M = -spectralSum ρ M := by
    by_cases hM : M.IsHermitian
    · simp [spectralSum_of_isHermitian _ hM]
    · simp [spectralSum_of_not_isHermitian _ hM]
  rw [hsum_neg, hsum_neg, inner_neg_left] at hsub; linarith

private lemma rayleigh_diag_eq_sum_sq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (U : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (Uᵀ * A * U) j j = ∑ i : Fin n, (((orderedEigvecs hA)ᵀ * U) i j) ^ 2 * orderedEigval hA i := by
  have hUAU : Uᵀ * A * U = ((orderedEigvecs hA)ᵀ * U)ᵀ * diagonal (orderedEigval hA) *
      ((orderedEigvecs hA)ᵀ * U) := by
    simpa [Matrix.mul_assoc] using congrArg (fun M ↦ Uᵀ * M * U) (spectral_decomp_orderedEigvecs hA)
  rw [hUAU, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_diagonal, transpose_apply]; ring
private lemma rayleigh_diag_mem {S : Set ℝ} (hS : Convex ℝ S) {A U : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hU : Uᵀ * U = 1) (hm : ∀ i : Fin n, orderedEigval hA i ∈ S)
    (j : Fin n) : (Uᵀ * A * U) j j ∈ S := by
  rw [rayleigh_diag_eq_sum_sq hA U j]
  exact hS.sum_mem (fun _ _ ↦ sq_nonneg _)
    (doublyStochastic_col_sum (orderedEigvecs_transpose_mul_self hA) hU j) fun i _ ↦ hm i
private lemma orderedEigvecs_conj_combo_diag {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hWh : (a • W₁ + b • W₂).IsHermitian) (j : Fin n) : orderedEigval hWh j =
      a * ((orderedEigvecs hWh)ᵀ * W₁ * orderedEigvecs hWh) j j +
      b * ((orderedEigvecs hWh)ᵀ * W₂ * orderedEigvecs hWh) j j := by
  let U := orderedEigvecs hWh
  have hdiag : Uᵀ * (a • W₁ + b • W₂) * U = diagonal (orderedEigval hWh) := by
    simpa [U, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, orderedEigvecs_transpose_mul_self hWh]
      using congrArg (fun M ↦ Uᵀ * M * U) (spectral_decomp_orderedEigvecs hWh)
  have hjj := congrFun (congrFun hdiag j) j; rw [diagonal_apply_eq] at hjj
  rw [← hjj]; simp [U, mul_add, add_mul]

/-- Convexity of $\{W : \mathrm{HasEigenvaluesIn}\; S\; W\}$ for convex $S \subseteq \mathbb{R}$. -/
theorem convex_hasEigenvaluesIn {S : Set ℝ} (hS : Convex ℝ S) :
    Convex ℝ {W : Matrix (Fin n) (Fin n) ℝ | HasEigenvaluesIn S W} := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb hab
  rcases hasEigenvaluesIn_iff.mp hW₁ with ⟨hW₁h, hm₁⟩
  rcases hasEigenvaluesIn_iff.mp hW₂ with ⟨hW₂h, hm₂⟩
  have hWh : (a • W₁ + b • W₂).IsHermitian := isHermitian_iff_isSymm.mpr
    (((isHermitian_iff_isSymm.mp hW₁h).smul a).add ((isHermitian_iff_isSymm.mp hW₂h).smul b))
  refine hasEigenvaluesIn_iff.mpr ⟨hWh, fun k ↦ ?_⟩
  let j := Fin.cast (Fintype.card_fin n) k
  rw [show hWh.eigenvalues₀ k = orderedEigval hWh j by simp [orderedEigval, j],
    orderedEigvecs_conj_combo_diag hWh]
  exact hS (rayleigh_diag_mem hS hW₁h (orderedEigvecs_transpose_mul_self hWh) (fun _ ↦ hm₁ _) j)
    (rayleigh_diag_mem hS hW₂h (orderedEigvecs_transpose_mul_self hWh) (fun _ ↦ hm₂ _) j) ha hb hab
/-- Chandler Davis convexity lifting for `spectralSum` (`manuscript.tex:307, 634`). -/
theorem convexOn_spectralSum {S : Set ℝ} {g : ℝ → ℝ} (hS : Convex ℝ S) (hg : ConvexOn ℝ S g) :
    ConvexOn ℝ {W : Matrix (Fin n) (Fin n) ℝ | W.IsHermitian ∧ HasEigenvaluesIn S W}
      (spectralSum g) := by
  rw [show {W : Matrix (Fin n) (Fin n) ℝ | W.IsHermitian ∧ HasEigenvaluesIn S W} =
      {W | HasEigenvaluesIn S W} from Set.ext fun W ↦ ⟨And.right, fun h ↦
        ⟨(hasEigenvaluesIn_iff.mp h).1, h⟩⟩]
  refine ⟨convex_hasEigenvaluesIn hS, fun W₁ hW₁ W₂ hW₂ a b ha hb hab ↦ ?_⟩
  rcases hasEigenvaluesIn_iff.mp hW₁ with ⟨hW₁h, hm₁⟩
  rcases hasEigenvaluesIn_iff.mp hW₂ with ⟨hW₂h, hm₂⟩
  rcases hasEigenvaluesIn_iff.mp (convex_hasEigenvaluesIn hS hW₁ hW₂ ha hb hab) with ⟨hWh, _⟩
  let U := orderedEigvecs hWh; have hU : Uᵀ * U = 1 := orderedEigvecs_transpose_mul_self hWh
  rw [spectralSum_eq_sum_orderedEigval g hWh, spectralSum_eq_sum_orderedEigval g hW₁h,
    spectralSum_eq_sum_orderedEigval g hW₂h]
  have hstep {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
      (hm : ∀ i : Fin n, orderedEigval hA i ∈ S) :
      ∑ j : Fin n, g ((Uᵀ * A * U) j j) ≤ ∑ i : Fin n, g (orderedEigval hA i) := by
    have hAo := orderedEigvecs_transpose_mul_self hA
    calc ∑ j : Fin n, g ((Uᵀ * A * U) j j)
        ≤ ∑ j, ∑ i, (((orderedEigvecs hA)ᵀ * U) i j) ^ 2 * g (orderedEigval hA i) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [rayleigh_diag_eq_sum_sq hA U j]
            simpa [smul_eq_mul] using hg.map_sum_le (fun _ _ ↦ sq_nonneg _)
              (doublyStochastic_col_sum hAo hU j) fun i _ ↦ hm i
      _ = ∑ i : Fin n, g (orderedEigval hA i) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_mul, doublyStochastic_row_sum hAo hU i, one_mul]
  calc ∑ j : Fin n, g (orderedEigval hWh j)
      ≤ ∑ j : Fin n, (a * g ((Uᵀ * W₁ * U) j j) + b * g ((Uᵀ * W₂ * U) j j)) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [orderedEigvecs_conj_combo_diag hWh j]
            simpa [smul_eq_mul] using hg.2 (rayleigh_diag_mem hS hW₁h hU (fun _ ↦ hm₁ _) j)
              (rayleigh_diag_mem hS hW₂h hU (fun _ ↦ hm₂ _) j) ha hb hab
    _ = a * ∑ j, g ((Uᵀ * W₁ * U) j j) + b * ∑ j, g ((Uᵀ * W₂ * U) j j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * ∑ i, g (orderedEigval hW₁h i) + b * ∑ i, g (orderedEigval hW₂h i) :=
          add_le_add (mul_le_mul_of_nonneg_left (hstep hW₁h fun _ ↦ hm₁ _) ha)
            (mul_le_mul_of_nonneg_left (hstep hW₂h fun _ ↦ hm₂ _) hb)
/-- Strong convexity lifting for `spectralSum` on `selfAdjoint` (`manuscript.tex:1164`). -/
theorem strongConvexOn_spectralSum {S : Set ℝ} {μ : ℝ} {g : ℝ → ℝ} (hg : StrongConvexOn S μ g) :
    StrongConvexOn {W : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | HasEigenvaluesIn S W.1}
      μ (fun W ↦ spectralSum g W.1) := by
  rw [strongConvexOn_iff_convex] at hg
  have hmat := convexOn_spectralSum (n := n) hg.1 (by simpa [Real.norm_eq_abs, sq_abs] using hg)
  refine ⟨fun W₁ hW₁ W₂ hW₂ a b ha hb hab ↦ convex_hasEigenvaluesIn hg.1 hW₁ hW₂ ha hb hab,
    fun W₁ hW₁ W₂ hW₂ a b ha hb hab ↦ ?_⟩
  have hineq := hmat.2 ⟨W₁.2.star_eq, hW₁⟩ ⟨W₂.2.star_eq, hW₂⟩ ha hb hab
  have hshift (W : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
      spectralSum (fun t : ℝ ↦ g t - μ / 2 * t ^ 2) W.1 = spectralSum g W.1 - μ / 2 * ‖W‖ ^ 2 := by
    rw [spectralSum_of_isHermitian _ W.2.star_eq, spectralSum_of_isHermitian _ W.2.star_eq,
      Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← frobenius_norm_sq_eq_sum_eigenvalues₀_sq W.2.star_eq]; rfl
  have hcoe : (a • W₁ + b • W₂).1 = a • W₁.1 + b • W₂.1 := rfl
  simp only [smul_eq_mul, ← hcoe, hshift] at hineq ⊢
  have hnorm_id : a * ‖W₁‖ ^ 2 + b * ‖W₂‖ ^ 2 - ‖a • W₁ + b • W₂‖ ^ 2 = a * b * ‖W₁ - W₂‖ ^ 2 := by
    have hsq (M : Matrix (Fin n) (Fin n) ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, M i j * M i j := by
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    change a * ‖W₁.1‖ ^ 2 + b * ‖W₂.1‖ ^ 2 - ‖a • W₁.1 + b • W₂.1‖ ^ 2 = a * b * ‖W₁.1 - W₂.1‖ ^ 2
    obtain rfl := eq_sub_of_add_eq hab
    simp only [hsq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [congrArg (μ / 2 * ·) hnorm_id]
end SubdiffAndConvexity

end Papers.arxiv_2006_07702
