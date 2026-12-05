module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Moucouf, "P-canonical forms and
   Drazin inverses", arXiv:2007.10199 (v5), https://arxiv.org/abs/2007.10199. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2007_10199.MatrixSpectral
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# $\mathcal{P}$-Canonical Forms of Matrices

This module formalizes Section 3 ($\mathcal{P}$-canonical forms of matrices, Proposition
3.1, Remarks 3.2–3.4, and Corollaries 3.5–3.8) of Mohammed Mouçouf,
*$\mathcal{P}$-canonical forms and Drazin inverses* (`arXiv:2007.10199v5`), under standard Lean
axioms.

## Main results

* **Proposition 3.1**:
  `matrixPowerSeq_eq_nonGeomPart_add_geomPart`, `isMatrixNonGeomSeq_matrixNonGeomPart`,
  `isMatrixGeomSeq_matrixPCfCoeff`, `isPurelyGeometricMatrixSeq_matrixGeomPart`,
  `matrixPCfCoeff_eq_of_decomp`, `matrixNonGeomPart_eq_of_decomp`,
  `matrixNonGeomPart_eq_zero_iff`, `isNilpotent_iff_forall_matrixPCfCoeff_eq_zero`,
  `isNilpotent_iff_matrixPowerSeq_eq_nonGeomPart`, `matrixPCfCoeff_eq_zero_iff_forall`,
  `matrixPCfCoeff_eq_zero_iff`, `matrixPCfCoeff_ne_zero_of_le`, `isNilpotent_matrixPCfCoeff`,
  `matrixNonGeomNilpotentPart`, `matrixNonGeomPart_eq_deltaZero_add_nilpotent`,
  `isNilpotent_matrixNonGeomNilpotentPart`, `isNilpotent_matrixNonGeomNilpotentPart_seqAlgEquiv`,
  `matrixPowerSeqNilpotentPart`, `matrixPowerSeqDiagPart`,
  `matrixPowerSeq_eq_nilpotentPart_add_diagPart`, `commute_matrixPowerSeqNilpotentPart_diagPart`,
  `isNilpotent_matrixPowerSeqNilpotentPart`, `isDiagonalizable_matrixPowerSeqDiagPart`,
  `matrixPowerSeq_jordan_unique`.
* **Section 3 intro, Remarks 3.2–3.4, and Corollaries 3.5–3.8**:
  `isMatrixRecSeq_iff_exists_monic_splits`, `isMatrixNonGeomSeq_iff_eventually_zero`,
  `exists_matrixPCf_of_isMatrixRecSeq`, `geomSeq_isRoot_charpoly_matrixPowerSeq_iff`,
  `exists_const_eigenvector_matrixPowerSeq_iff`, `isUnit_iff_matrixNonGeomPart_eq_zero`,
  `matrixGeomPart_zero_eq`, `isUnit_iff_matrixGeomPart_zero_eq_one`,
  `splits_minpoly_of_eventually_eq_purelyGeometric`,
  `drazinIndex_le_of_eventually_eq_purelyGeometric`, `pow_eq_purelyGeometric_of_drazinIndex_le`,
  `pow_ne_purelyGeometric_of_lt_drazinIndex`, `drazinIndex_isLeast_pow_eq_purelyGeometric`,
  `minpoly_eq_X_pow_mul_prod_nonzeroSpectrum`, `drazinIndex_eq_of_matrixNonGeomPart`,
  `drazinIndex_eq_greatest_nonGeomCoeff_ne_zero`, `rootMult_eq_of_matrixPCf`,
  `rootMult_eq_greatest_geomCoeff_ne_zero`, `isDiagonalizable_iff_matrixPCf`.
-/

public section

namespace Papers.arxiv_2007_10199

open Polynomial Matrix

/-! ### Proposition 3.1: Properties of the $\mathcal{P}$-canonical form of $A$ -/

section Proposition31

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- Every split matrix power sequence $\pmb{A}$ decomposes as the sum of its non-geometric part
$N(A)$ and its geometric part $\sum_{i=0}^m \mathcal{A}_i \Lambda_i$. -/
theorem matrixPowerSeq_eq_nonGeomPart_add_geomPart {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    matrixPowerSeq A = matrixNonGeomPart A + matrixGeomPart A := by
  funext k
  rw [matrixPowerSeq_apply, Pi.add_apply]
  have h1 : A ^ k = A ^ k * matrixSpectralProj A 0 +
      ∑ μ ∈ nonzeroSpectrum A, A ^ k * matrixSpectralProj A μ := by
    rw [← Finset.mul_sum, sum_nonzeroSpectrum_matrixSpectralProj hsplit, mul_sub, mul_one,
      add_sub_cancel]
  rw [h1, matrixNonGeomPart_eq_pow_mul_spectralProj_zero hsplit k, matrixGeomPart_apply]
  congr 1
  have hsum : ∀ μ ∈ nonzeroSpectrum A, A ^ k * matrixSpectralProj A μ =
      ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1), binomSeq F i k •
        ((geomSeq μ k * (μ ^ i)⁻¹) • ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ)) := by
    intro μ hμ
    rw [pow_mul_matrixSpectralProj_eq hsplit hμ k]
    have hle : rootMult A μ ≤ maxNonzeroMultPred A + 1 := by
      have := Finset.le_sup (f := fun ν ↦ rootMult A ν - 1) hμ
      rw [← maxNonzeroMultPred_def] at this; omega
    refine (Finset.sum_subset (Finset.range_mono hle) fun i _ hni ↦ ?_).trans
      (Finset.sum_congr rfl fun i _ ↦ by
        simp [binomSeq_apply, geomSeq_apply, smul_smul, mul_assoc])
    rw [Finset.mem_range] at hni
    rw [pow_sub_scalar_mul_proj_eq_zero_of_le hsplit (by omega), smul_zero]
  rw [Finset.sum_congr rfl hsum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [matrixPCfCoeff_apply, Finset.smul_sum]

/-- The non-geometric part $N(A)$ belongs to $\mathbf{M}_q(F_{\mathcal{S}^\circ})$. -/
theorem isMatrixNonGeomSeq_matrixNonGeomPart (A : Matrix n n F) :
    IsMatrixNonGeomSeq (matrixNonGeomPart A) := by
  rw [matrixNonGeomPart_def]; exact isMatrixNonGeomSeq_sum_deltaSeq _ _

/-- Every $\mathcal{P}$-cf coefficient sequence $\mathcal{A}_i$ belongs to
$\mathbf{M}_q(F_{\mathcal{S}^*})$. -/
theorem isMatrixGeomSeq_matrixPCfCoeff (A : Matrix n n F) (i : ℕ) :
    IsMatrixGeomSeq (matrixPCfCoeff A i) := by
  rw [isMatrixGeomSeq_iff]; intro r c
  have hfun : (fun k ↦ matrixPCfCoeff A i k r c) =
      ∑ μ ∈ nonzeroSpectrum A,
        ((μ ^ i)⁻¹ * ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ) r c) •
          geomSeq μ := by
    ext k
    simp only [matrixPCfCoeff_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_apply, Pi.smul_apply, geomSeq_apply]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hfun, geomSubspace_def]
  exact Submodule.sum_mem _ fun μ hμ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (mem_nonzeroGeomSet_iff.mpr ⟨μ, (mem_nonzeroSpectrum_iff.mp hμ).1, rfl⟩))

/-- The geometric part $\sum_{i=0}^m \mathcal{A}_i \Lambda_i$ of $A$ is purely geometric. -/
theorem isPurelyGeometricMatrixSeq_matrixGeomPart (A : Matrix n n F) :
    IsPurelyGeometricMatrixSeq (matrixGeomPart A) := by
  rw [isPurelyGeometricMatrixSeq_iff]; intro r c; rw [isPurelyGeometric_iff]
  have hfun : (fun k ↦ matrixGeomPart A k r c) =
      ∑ i ∈ Finset.range (maxNonzeroMultPred A + 1),
        binomSeq F i * (fun k ↦ matrixPCfCoeff A i k r c) := by
    ext k; simp [matrixGeomPart_apply, Matrix.sum_apply]
  rw [hfun]
  exact Submodule.sum_mem _ fun i _ ↦
    binomSeq_mul_mem_geomBinomSubspace i
      (isMatrixGeomSeq_iff.mp (isMatrixGeomSeq_matrixPCfCoeff A i) r c)

/-- $N(A) = 0$ if and only if the Drazin index of $A$ is $0$. -/
theorem matrixNonGeomPart_eq_zero_iff {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    matrixNonGeomPart A = 0 ↔ drazinIndex A = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by ext k r c; simp [matrixNonGeomPart_apply, h0]⟩
  by_contra hne
  have hmem := mem_minpolyRoots_of_rootMult_pos (A := A) (μ := 0)
    (by rw [rootMult_zero_eq_drazinIndex]; omega)
  have hval := congrFun h0 0
  rw [matrixNonGeomPart_eq_pow_mul_spectralProj_zero hsplit 0, pow_zero, one_mul,
    Pi.zero_apply] at hval
  exact matrixSpectralProj_ne_zero_of_mem hsplit hmem hval

/-- $\mathcal{A}_i = 0$ if and only if every nonzero eigenvalue of $A$ has multiplicity at most
$i$ in $m_A$. -/
theorem matrixPCfCoeff_eq_zero_iff_forall {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    (i : ℕ) :
    matrixPCfCoeff A i = 0 ↔ ∀ μ ∈ nonzeroSpectrum A, rootMult A μ ≤ i := by
  constructor
  · intro h0 μ hμ
    obtain ⟨hμ0, hμr⟩ := mem_nonzeroSpectrum_iff.mp hμ
    have hmul : matrixPCfCoeff A i 0 * matrixSpectralProj A μ = 0 := by
      rw [h0, Pi.zero_apply, zero_mul]
    rw [matrixPCfCoeff_apply, Finset.sum_mul, Finset.sum_eq_single μ
      (fun ν _ hνμ ↦ by
        rw [smul_mul_assoc, mul_assoc, matrixSpectralProj_mul_of_ne hsplit hνμ, mul_zero,
          smul_zero])
      (fun hn ↦ (hn hμ).elim), smul_mul_assoc, mul_assoc,
      (isIdempotentElem_matrixSpectralProj hsplit μ).eq] at hmul
    simp only [geomSeq_apply, pow_zero, one_mul] at hmul
    have hmat := (smul_eq_zero.mp hmul).resolve_left (inv_ne_zero (pow_ne_zero i hμ0))
    by_contra hlt
    exact pow_sub_scalar_mul_matrixSpectralProj_ne_zero hsplit hμr (Nat.lt_of_not_ge hlt) hmat
  · intro hall; funext k
    rw [matrixPCfCoeff_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun μ hμ ↦ by
      rw [pow_sub_scalar_mul_proj_eq_zero_of_le hsplit (hall μ hμ), smul_zero]

/-- $A$ is nilpotent if and only if every $\mathcal{P}$-cf coefficient sequence $\mathcal{A}_i$
vanishes. -/
theorem isNilpotent_iff_forall_matrixPCfCoeff_eq_zero {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    IsNilpotent A ↔ ∀ i : ℕ, matrixPCfCoeff A i = 0 := by
  rw [isNilpotent_iff_nonzeroSpectrum_eq_empty hsplit]
  refine ⟨fun hemp i ↦ (matrixPCfCoeff_eq_zero_iff_forall hsplit i).mpr fun μ hμ ↦
      (Finset.notMem_empty μ (hemp ▸ hμ)).elim, fun hall ↦ ?_⟩
  have h0 := (matrixPCfCoeff_eq_zero_iff_forall hsplit 0).mp (hall 0)
  exact Finset.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ by
    have := rootMult_pos_of_mem (mem_nonzeroSpectrum_iff.mp hμ).2; have := h0 μ hμ; omega

/-- $A$ is nilpotent if and only if $\pmb{A} = N(A)$. -/
theorem isNilpotent_iff_matrixPowerSeq_eq_nonGeomPart {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    IsNilpotent A ↔ matrixPowerSeq A = matrixNonGeomPart A := by
  constructor
  · intro hnil
    have hall := (isNilpotent_iff_forall_matrixPCfCoeff_eq_zero hsplit).mp hnil
    have hg0 : matrixGeomPart A = 0 := by
      funext k
      simp only [matrixGeomPart_apply, hall, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
    rw [matrixPowerSeq_eq_nonGeomPart_add_geomPart hsplit, hg0, add_zero]
  · intro heq
    have hg0 : matrixGeomPart A = 0 :=
      add_left_cancel (a := matrixNonGeomPart A)
        (by rw [add_zero, ← matrixPowerSeq_eq_nonGeomPart_add_geomPart hsplit, heq])
    rw [isNilpotent_iff_nonzeroSpectrum_eq_empty hsplit, Finset.eq_empty_iff_forall_notMem]
    intro μ hμ
    have hg00 : matrixGeomPart A 0 = 0 := congrFun hg0 0
    rw [matrixGeomPart_apply, Finset.sum_eq_single 0
      (fun i _ hi0 ↦ by simp [binomSeq_apply, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi0)])
      (fun h0 ↦ (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim)] at hg00
    simp only [binomSeq_apply, Nat.choose_zero_right, Nat.cast_one, one_smul,
      matrixPCfCoeff_zero_apply, geomSeq_apply, pow_zero] at hg00
    have hmul :
        (∑ ν ∈ nonzeroSpectrum A, matrixSpectralProj A ν) * matrixSpectralProj A μ = 0 := by
      rw [hg00, zero_mul]
    rw [Finset.sum_mul, Finset.sum_eq_single μ
      (fun ν _ hνμ ↦ matrixSpectralProj_mul_of_ne hsplit hνμ) (fun hn ↦ (hn hμ).elim),
      (isIdempotentElem_matrixSpectralProj hsplit μ).eq] at hmul
    exact matrixSpectralProj_ne_zero_of_mem hsplit (mem_nonzeroSpectrum_iff.mp hμ).2 hmul

/-- For a non-nilpotent split matrix $A$, $\mathcal{A}_i = 0$ if and only if
$i > m = \max_{\mu \in \mathrm{spec}^*(A)} (t_\mu - 1)$. -/
theorem matrixPCfCoeff_eq_zero_iff {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    (hA : ¬ IsNilpotent A) (i : ℕ) :
    matrixPCfCoeff A i = 0 ↔ maxNonzeroMultPred A < i := by
  rw [matrixPCfCoeff_eq_zero_iff_forall hsplit i]
  have hne : (nonzeroSpectrum A).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    hA ((isNilpotent_iff_nonzeroSpectrum_eq_empty hsplit).mpr hemp)
  constructor
  · intro hall
    rcases i with _ | i
    · obtain ⟨μ, hμ⟩ := hne
      have := rootMult_pos_of_mem (mem_nonzeroSpectrum_iff.mp hμ).2; have := hall μ hμ; omega
    · rw [Nat.lt_succ_iff, maxNonzeroMultPred_def, Finset.sup_le_iff]
      intro μ hμ; have := hall μ hμ; omega
  · intro hlt μ hμ
    have hle : rootMult A μ - 1 ≤ maxNonzeroMultPred A := by
      rw [maxNonzeroMultPred_def]; exact Finset.le_sup (f := fun ν ↦ rootMult A ν - 1) hμ
    have := rootMult_pos_of_mem (mem_nonzeroSpectrum_iff.mp hμ).2; omega

/-- For a non-nilpotent split matrix $A$, every coefficient $\mathcal{A}_i$ with $i \le m$ is
nonzero. -/
theorem matrixPCfCoeff_ne_zero_of_le {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    (hA : ¬ IsNilpotent A) {i : ℕ} (hi : i ≤ maxNonzeroMultPred A) :
    matrixPCfCoeff A i ≠ 0 := by
  rw [ne_eq, matrixPCfCoeff_eq_zero_iff hsplit hA i]; omega

/-- Every coefficient sequence $\mathcal{A}_i$ for $i \ge 1$ is nilpotent in
$\mathbb{N} \to \mathrm{Matrix}\;n\;n\;F$. -/
theorem isNilpotent_matrixPCfCoeff_seq {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {i : ℕ} (hi : 1 ≤ i) :
    IsNilpotent (matrixPCfCoeff A i) := by
  let T : F → (ℕ → Matrix n n F) := fun μ k ↦
    (geomSeq μ k * (μ ^ i)⁻¹) • ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ)
  have hTmem : ∀ μ k, T μ k ∈ Algebra.adjoin F ({A} : Set (Matrix n n F)) := fun μ k ↦
    Subalgebra.smul_mem _ (mul_mem (pow_mem (sub_scalar_mem_adjoin A μ) i)
      (matrixSpectralProj_mem_adjoin A μ)) _
  have heq : matrixPCfCoeff A i = ∑ μ ∈ nonzeroSpectrum A, T μ := by
    ext k r c; simp [matrixPCfCoeff_apply, T, Finset.sum_apply]
  rw [heq]
  refine isNilpotent_finset_sum_of_commute (nonzeroSpectrum A) T (fun μ hμ ↦ ?_)
    (fun μ _ ν _ ↦ funext fun k ↦ (commute_of_mem_adjoin (hTmem μ k) (hTmem ν k)).eq)
  refine ⟨rootMult A μ, funext fun k ↦ ?_⟩
  have hm := rootMult_pos_of_mem (mem_nonzeroSpectrum_iff.mp hμ).2
  have hcommA : Commute ((A - Matrix.scalar n μ) ^ i) (matrixSpectralProj A μ) :=
    commute_of_mem_adjoin (pow_mem (sub_scalar_mem_adjoin A μ) i)
      (matrixSpectralProj_mem_adjoin A μ)
  have hmat : ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ) ^ rootMult A μ = 0 := by
    rw [hcommA.mul_pow, ← pow_mul, show rootMult A μ = (rootMult A μ - 1) + 1 by omega,
      (isIdempotentElem_matrixSpectralProj hsplit μ).pow_succ_eq,
      show rootMult A μ - 1 + 1 = rootMult A μ by omega]
    exact pow_sub_scalar_mul_proj_eq_zero_of_le hsplit (Nat.le_mul_of_pos_left _ hi)
  change (T μ k) ^ rootMult A μ = 0
  simp only [T, _root_.smul_pow, hmat, smul_zero]

/-- Every coefficient matrix $\mathcal{A}_i \in \mathrm{Matrix}\;n\;n\;(\mathbb{N} \to F)$ is
nilpotent for $i \ge 1$. -/
theorem isNilpotent_matrixPCfCoeff {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {i : ℕ} (hi : 1 ≤ i) :
    IsNilpotent (matrixSeqAlgEquiv F n (matrixPCfCoeff A i)) :=
  (isNilpotent_matrixPCfCoeff_seq hsplit hi).map (matrixSeqAlgEquiv F n).toRingHom

/-- The strictly nilpotent part
$N = \sum_{i=1}^{t_0 - 1} \pmb{0}_i A^i \pi_0$ of the non-geometric part $N(A)$. -/
noncomputable def matrixNonGeomNilpotentPart (A : Matrix n n F) : ℕ → Matrix n n F :=
  fun k ↦ ∑ i ∈ Finset.Ico 1 (drazinIndex A),
    deltaSeq F i k • (A ^ i * matrixSpectralProj A 0)

theorem matrixNonGeomNilpotentPart_def (A : Matrix n n F) :
    matrixNonGeomNilpotentPart A =
      fun k ↦ ∑ i ∈ Finset.Ico 1 (drazinIndex A),
        deltaSeq F i k • (A ^ i * matrixSpectralProj A 0) := by rfl

@[simp]
theorem matrixNonGeomNilpotentPart_apply (A : Matrix n n F) (k : ℕ) :
    matrixNonGeomNilpotentPart A k =
      ∑ i ∈ Finset.Ico 1 (drazinIndex A),
        deltaSeq F i k • (A ^ i * matrixSpectralProj A 0) := by rfl

/-- Decomposition $N(A) = \pmb{0}_0 \pi_0 + N$ of the non-geometric part. -/
theorem matrixNonGeomPart_eq_deltaZero_add_nilpotent (A : Matrix n n F) :
    matrixNonGeomPart A =
      (fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0) + matrixNonGeomNilpotentPart A := by
  funext k
  rw [Pi.add_apply, matrixNonGeomPart_apply, matrixNonGeomNilpotentPart_apply]
  rcases Nat.eq_zero_or_pos (drazinIndex A) with h0 | hpos
  · have h0not : (0 : F) ∉ minpolyRoots A := fun hm ↦ by
      have := rootMult_pos_of_mem hm; rw [rootMult_zero_eq_drazinIndex, h0] at this; omega
    simp [h0, matrixSpectralProj_of_notMem h0not]
  · have hrange : Finset.range (drazinIndex A) = insert 0 (Finset.Ico 1 (drazinIndex A)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), pow_zero, one_mul]

/-- The tail $N = \sum_{i=1}^{t_0 - 1} \pmb{0}_i A^i \pi_0$ of the non-geometric part is
nilpotent. -/
theorem isNilpotent_matrixNonGeomNilpotentPart {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    IsNilpotent (matrixNonGeomNilpotentPart A) := by
  refine ⟨max 1 (drazinIndex A), funext fun k ↦ ?_⟩
  change (matrixNonGeomNilpotentPart A k) ^ max 1 (drazinIndex A) = 0
  by_cases hk : k ∈ Finset.Ico 1 (drazinIndex A)
  · have hkval : matrixNonGeomNilpotentPart A k = A ^ k * matrixSpectralProj A 0 := by
      rw [matrixNonGeomNilpotentPart_apply,
        Finset.sum_eq_single k (fun i _ hik ↦ by rw [deltaSeq_of_ne hik.symm, zero_smul])
          (fun hnk ↦ (hnk hk).elim), deltaSeq_same, one_smul]
    rw [hkval, ((commute_matrixSpectralProj A 0).pow_left k).mul_pow, ← pow_mul,
      show max 1 (drazinIndex A) = (max 1 (drazinIndex A) - 1) + 1 by omega,
      (isIdempotentElem_matrixSpectralProj hsplit 0).pow_succ_eq,
      show max 1 (drazinIndex A) - 1 + 1 = max 1 (drazinIndex A) by omega]
    exact pow_mul_proj_zero_eq_zero_of_le hsplit <|
      le_trans (le_max_right 1 _) (Nat.le_mul_of_pos_left _ (Finset.mem_Ico.mp hk).1)
  · have h0 : matrixNonGeomNilpotentPart A k = 0 := by
      rw [matrixNonGeomNilpotentPart_apply]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [deltaSeq_of_ne (by rintro rfl; exact hk hi), zero_smul]
    rw [h0, zero_pow (by omega)]

/-- The nilpotent component $N + \sum_{i=1}^m \mathcal{A}_i \Lambda_i$ of $\pmb{A}$ in its
Jordan–Chevalley decomposition. -/
noncomputable def matrixPowerSeqNilpotentPart (A : Matrix n n F) : ℕ → Matrix n n F :=
  matrixNonGeomNilpotentPart A +
    fun k ↦ ∑ i ∈ Finset.Ico 1 (maxNonzeroMultPred A + 1),
      binomSeq F i k • matrixPCfCoeff A i k

theorem matrixPowerSeqNilpotentPart_def (A : Matrix n n F) :
    matrixPowerSeqNilpotentPart A =
      matrixNonGeomNilpotentPart A +
        fun k ↦ ∑ i ∈ Finset.Ico 1 (maxNonzeroMultPred A + 1),
          binomSeq F i k • matrixPCfCoeff A i k := by rfl

@[simp]
theorem matrixPowerSeqNilpotentPart_apply (A : Matrix n n F) (k : ℕ) :
    matrixPowerSeqNilpotentPart A k =
      matrixNonGeomNilpotentPart A k +
        ∑ i ∈ Finset.Ico 1 (maxNonzeroMultPred A + 1),
          binomSeq F i k • matrixPCfCoeff A i k := by rfl

/-- The diagonalizable component $\pmb{0}_0 \pi_0 + \mathcal{A}_0 \Lambda_0$ of $\pmb{A}$ in its
Jordan–Chevalley decomposition. -/
noncomputable def matrixPowerSeqDiagPart (A : Matrix n n F) : ℕ → Matrix n n F :=
  (fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0) +
    fun k ↦ binomSeq F 0 k • matrixPCfCoeff A 0 k

theorem matrixPowerSeqDiagPart_def (A : Matrix n n F) :
    matrixPowerSeqDiagPart A =
      (fun k ↦ deltaSeq F 0 k • matrixSpectralProj A 0) +
        fun k ↦ binomSeq F 0 k • matrixPCfCoeff A 0 k := by rfl

@[simp]
theorem matrixPowerSeqDiagPart_apply (A : Matrix n n F) (k : ℕ) :
    matrixPowerSeqDiagPart A k =
      deltaSeq F 0 k • matrixSpectralProj A 0 +
        binomSeq F 0 k • matrixPCfCoeff A 0 k := by rfl

/-- The diagonalizable part $S_{\pmb{A}}$ evaluated at $k$ equals $A_s^k$. -/
theorem matrixPowerSeqDiagPart_eq_semisimpleMat_pow {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) (k : ℕ) :
    matrixPowerSeqDiagPart A k = semisimpleMat A ^ k := by
  classical
  rw [semisimpleMat_pow hsplit k, matrixPowerSeqDiagPart_apply, binomSeq_apply,
    Nat.choose_zero_right, Nat.cast_one, one_smul, matrixPCfCoeff_zero_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [deltaSeq_same, one_smul, geomSeq_apply, pow_zero,
      sum_nonzeroSpectrum_matrixSpectralProj hsplit, add_sub_cancel,
      sum_matrixSpectralProj hsplit]
  · simp only [deltaSeq_of_ne (Nat.ne_of_gt hk), zero_smul, zero_add, geomSeq_apply]
    by_cases h0 : (0 : F) ∈ minpolyRoots A
    · have herase : nonzeroSpectrum A = (minpolyRoots A).erase 0 := by
        ext μ; simp [mem_nonzeroSpectrum_iff]
      rw [herase, ← Finset.add_sum_erase _ _ h0, zero_pow (Nat.ne_of_gt hk), zero_smul, zero_add]
    · have heq : nonzeroSpectrum A = minpolyRoots A := by
        ext μ; simp only [mem_nonzeroSpectrum_iff, and_iff_right_iff_imp]
        rintro hμ rfl; exact h0 hμ
      rw [heq]

/-- Additive decomposition $\pmb{A} = N_{\pmb{A}} + S_{\pmb{A}}$ into nilpotent and diagonalizable
parts. -/
theorem matrixPowerSeq_eq_nilpotentPart_add_diagPart {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    matrixPowerSeq A = matrixPowerSeqNilpotentPart A + matrixPowerSeqDiagPart A := by
  rw [matrixPowerSeq_eq_nonGeomPart_add_geomPart hsplit,
    matrixNonGeomPart_eq_deltaZero_add_nilpotent A]
  ext k r c
  simp only [Pi.add_apply, matrixPowerSeqNilpotentPart_apply, matrixPowerSeqDiagPart_apply,
    matrixGeomPart_apply]
  have hrange : Finset.range (maxNonzeroMultPred A + 1) =
      insert 0 (Finset.Ico 1 (maxNonzeroMultPred A + 1)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [Matrix.add_apply]; ring

/-- The nilpotent and diagonalizable components of $\pmb{A}$ commute. -/
theorem commute_matrixPowerSeqNilpotentPart_diagPart {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    Commute (matrixPowerSeqNilpotentPart A) (matrixPowerSeqDiagPart A) := by
  have hcommA : Commute A (semisimpleMat A) :=
    commute_of_mem_adjoin (Algebra.subset_adjoin (Set.mem_singleton A)) (semisimpleMat_mem_adjoin A)
  funext k
  have hsub : matrixPowerSeqNilpotentPart A k = A ^ k - semisimpleMat A ^ k := by
    have h := congrFun (matrixPowerSeq_eq_nilpotentPart_add_diagPart hsplit) k
    rw [matrixPowerSeq_apply, Pi.add_apply,
      matrixPowerSeqDiagPart_eq_semisimpleMat_pow hsplit k] at h
    exact eq_sub_of_add_eq h.symm
  change matrixPowerSeqNilpotentPart A k * matrixPowerSeqDiagPart A k =
    matrixPowerSeqDiagPart A k * matrixPowerSeqNilpotentPart A k
  rw [hsub, matrixPowerSeqDiagPart_eq_semisimpleMat_pow hsplit k]
  exact (((hcommA.pow_left k).pow_right k).sub_left (Commute.refl _)).eq

/-- The nilpotent component $N + \sum_{i=1}^m \mathcal{A}_i \Lambda_i$ of $\pmb{A}$ is
nilpotent. -/
theorem isNilpotent_matrixPowerSeqNilpotentPart {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    IsNilpotent (matrixPowerSeqNilpotentPart A) := by
  let S : ℕ → (ℕ → Matrix n n F) := fun i k ↦ binomSeq F i k • matrixPCfCoeff A i k
  have hNmem : ∀ k, matrixNonGeomNilpotentPart A k ∈ Algebra.adjoin F ({A} : Set (Matrix n n F)) :=
    fun k ↦ sum_mem fun j _ ↦ Subalgebra.smul_mem _
      (mul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_singleton A)) j)
        (matrixSpectralProj_mem_adjoin A 0)) _
  have hSmem : ∀ i k, S i k ∈ Algebra.adjoin F ({A} : Set (Matrix n n F)) := fun i k ↦ by
    dsimp only [S]; rw [matrixPCfCoeff_apply]
    exact Subalgebra.smul_mem _ (sum_mem fun μ _ ↦ Subalgebra.smul_mem _
      (mul_mem (pow_mem (sub_scalar_mem_adjoin A μ) i) (matrixSpectralProj_mem_adjoin A μ)) _) _
  have hnilS : ∀ i ∈ Finset.Ico 1 (maxNonzeroMultPred A + 1), IsNilpotent (S i) := fun i hi ↦ by
    obtain ⟨m, hm⟩ := isNilpotent_matrixPCfCoeff_seq hsplit (Finset.mem_Ico.mp hi).1
    refine ⟨m, funext fun k ↦ ?_⟩
    have h1 : (S i ^ m) k = (binomSeq F i k) ^ m • ((matrixPCfCoeff A i ^ m) k) := by
      change (S i k) ^ m = _; simp only [S, _root_.smul_pow]; rfl
    rw [h1, hm]; simp
  have hsum_eq : (fun k ↦ ∑ i ∈ Finset.Ico 1 (maxNonzeroMultPred A + 1),
        binomSeq F i k • matrixPCfCoeff A i k) =
      ∑ i ∈ Finset.Ico 1 (maxNonzeroMultPred A + 1), S i := by
    ext k r c; simp [S, Finset.sum_apply]
  rw [matrixPowerSeqNilpotentPart_def, hsum_eq]
  have hcomm_NS : Commute (matrixNonGeomNilpotentPart A)
      (∑ i ∈ Finset.Ico 1 (maxNonzeroMultPred A + 1), S i) :=
    Commute.sum_right _ _ _ fun i _ ↦
      funext fun k ↦ (commute_of_mem_adjoin (hNmem k) (hSmem i k)).eq
  exact hcomm_NS.isNilpotent_add (isNilpotent_matrixNonGeomNilpotentPart hsplit)
    (isNilpotent_finset_sum_of_commute _ S hnilS fun i _ j _ ↦
      funext fun k ↦ (commute_of_mem_adjoin (hSmem i k) (hSmem j k)).eq)

/-- The diagonalizable component $\pmb{0}_0 \pi_0 + \mathcal{A}_0 \Lambda_0$ of $\pmb{A}$ is
diagonalizable over the sequence ring $\mathcal{C}_F$. -/
theorem isDiagonalizable_matrixPowerSeqDiagPart {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    (matrixSeqAlgEquiv F n (matrixPowerSeqDiagPart A)).IsDiagonalizable := by
  obtain ⟨u, d, hud⟩ := Matrix.isDiagonalizable_iff.mp (isDiagonalizable_semisimpleMat hsplit)
  let c : F →+* (ℕ → F) := Pi.constRingHom ℕ F
  let uSeq : GL n (ℕ → F) := Units.map (RingHom.mapMatrix c).toMonoidHom u
  have hconj : ∀ k : ℕ,
      ((u⁻¹ : GL n F) : Matrix n n F) * semisimpleMat A ^ k * (u : Matrix n n F) =
        (((u⁻¹ : GL n F) : Matrix n n F) * semisimpleMat A * (u : Matrix n n F)) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc ((u⁻¹ : GL n F) : Matrix n n F) * (semisimpleMat A ^ k * semisimpleMat A) *
              (u : Matrix n n F)
          = ((u⁻¹ : GL n F) : Matrix n n F) * semisimpleMat A ^ k *
              ((u : Matrix n n F) * ((u⁻¹ : GL n F) : Matrix n n F)) *
              semisimpleMat A * (u : Matrix n n F) := by simp [mul_assoc]
        _ = _ := by simp [mul_assoc]
  refine Matrix.isDiagonalizable_iff.mpr ⟨uSeq, fun i k ↦ d i ^ k, ?_⟩
  ext i j k
  have hval : (((uSeq⁻¹ : GL n (ℕ → F)) : Matrix n n (ℕ → F)) *
        matrixSeqAlgEquiv F n (matrixPowerSeqDiagPart A) *
        (uSeq : Matrix n n (ℕ → F))).map (Pi.evalRingHom (fun _ : ℕ ↦ F) k) =
      ((u⁻¹ : GL n F) : Matrix n n F) * matrixPowerSeqDiagPart A k * (u : Matrix n n F) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_evalRingHom_matrixSeqAlgEquiv]; rfl
  have hLHS : ((((uSeq⁻¹ : GL n (ℕ → F)) : Matrix n n (ℕ → F)) *
        matrixSeqAlgEquiv F n (matrixPowerSeqDiagPart A) *
        (uSeq : Matrix n n (ℕ → F))) i j k) =
      ((((u⁻¹ : GL n F) : Matrix n n F) * matrixPowerSeqDiagPart A k *
        (u : Matrix n n F)) i j) := by
    simpa [Matrix.map_apply] using congrFun (congrFun hval i) j
  rw [hLHS, matrixPowerSeqDiagPart_eq_semisimpleMat_pow hsplit k, hconj k, hud,
    Matrix.diagonal_pow]
  by_cases hij : i = j <;> simp [Matrix.diagonal, hij]

/-- Uniqueness of the additive Jordan–Chevalley decomposition of $\pmb{A}$ in
$\mathrm{Matrix}\;n\;n\;(\mathbb{N} \to F)$. -/
theorem matrixPowerSeq_jordan_unique {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {N' S' : Matrix n n (ℕ → F)}
    (hsum : matrixSeqAlgEquiv F n (matrixPowerSeq A) = N' + S')
    (hcomm : Commute N' S') (hN' : IsNilpotent N') (hS' : S'.IsDiagonalizable) :
    N' = matrixSeqAlgEquiv F n (matrixPowerSeqNilpotentPart A) ∧
      S' = matrixSeqAlgEquiv F n (matrixPowerSeqDiagPart A) := by
  have hk : ∀ k : ℕ,
      N'.map (Pi.evalRingHom (fun _ : ℕ ↦ F) k) = matrixPowerSeqNilpotentPart A k ∧
      S'.map (Pi.evalRingHom (fun _ : ℕ ↦ F) k) = matrixPowerSeqDiagPart A k := fun k ↦ by
    let ev : Matrix n n (ℕ → F) →+* Matrix n n F :=
      RingHom.mapMatrix (Pi.evalRingHom (fun _ : ℕ ↦ F) k)
    let N₀ := matrixPowerSeqNilpotentPart A k
    let S₀ := matrixPowerSeqDiagPart A k
    let N₁ := ev N'
    let S₁ := ev S'
    have htop : ⨆ ν : F, (endOf (A ^ k)).maxGenEigenspace ν = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hv : v = ∑ μ ∈ minpolyRoots A, (endOf (matrixSpectralProj A μ)) v := by
        simpa [endOf_def, map_sum] using congrArg (fun M : Matrix n n F ↦ endOf M v)
          (sum_matrixSpectralProj hsplit).symm
      rw [hv]
      refine Submodule.sum_mem _ fun μ _ ↦ Submodule.mem_iSup_of_mem (μ ^ k) ?_
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨rootMult A μ, ?_⟩
      have hcomm_sc : Commute A (Matrix.scalar n μ) :=
        commute_of_mem_adjoin (Algebra.subset_adjoin (Set.mem_singleton A))
          ((scalar_eq_algebraMap (n := n) μ).symm ▸ algebraMap_mem _ μ)
      let B : Matrix n n F := ∑ j ∈ Finset.range k, A ^ j * (Matrix.scalar n μ) ^ (k - 1 - j)
      have hfac : A ^ k - Matrix.scalar n (μ ^ k) = (A - Matrix.scalar n μ) * B := by
        have h := hcomm_sc.mul_geom_sum₂ k; rw [← map_pow] at h; exact h.symm
      have hBmem : B ∈ Algebra.adjoin F ({A} : Set (Matrix n n F)) :=
        sum_mem fun j _ ↦ mul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_singleton A)) j)
          (pow_mem ((scalar_eq_algebraMap (n := n) μ).symm ▸ algebraMap_mem _ μ) _)
      have hpow0 :
          (A ^ k - Matrix.scalar n (μ ^ k)) ^ rootMult A μ * matrixSpectralProj A μ = 0 := by
        rw [hfac, (commute_of_mem_adjoin (sub_scalar_mem_adjoin A μ) hBmem).mul_pow,
          (commute_of_mem_adjoin (pow_mem (sub_scalar_mem_adjoin A μ) _) (pow_mem hBmem _)).eq,
          mul_assoc, pow_sub_scalar_mul_matrixSpectralProj_eq_zero hsplit μ, mul_zero]
      have hlin : (((endOf (A ^ k) - (μ ^ k) • (1 : Module.End F (n → F))) ^ rootMult A μ)
          (endOf (matrixSpectralProj A μ) v)) =
          endOf ((A ^ k - Matrix.scalar n (μ ^ k)) ^ rootMult A μ *
            matrixSpectralProj A μ) v := by
        rw [← endOf_scalar (μ ^ k)]
        simp only [endOf_def, map_mul, map_pow, map_sub, mul_apply_eq_comp]
      rw [hlin, hpow0, endOf_def, map_zero, LinearMap.zero_apply]
    have hJD₀ : PaperLib.Module.End.IsAdditiveJordanDecomposition
        (endOf (A ^ k)) (endOf N₀) (endOf S₀) := by
      rw [PaperLib.Module.End.isAdditiveJordanDecomposition_def, endOf_def, endOf_def, endOf_def]
      refine ⟨((isNilpotent_matrixPowerSeqNilpotentPart hsplit).map
          (Pi.evalRingHom (fun _ : ℕ ↦ Matrix n n F) k)).map Matrix.toLinAlgEquiv'.toRingHom,
        ?_, ((commute_matrixPowerSeqNilpotentPart_diagPart hsplit).map
          (Pi.evalRingHom (fun _ : ℕ ↦ Matrix n n F) k)).map Matrix.toLinAlgEquiv'.toRingHom, ?_⟩
      · rw [show S₀ = semisimpleMat A ^ k from
          matrixPowerSeqDiagPart_eq_semisimpleMat_pow hsplit k]
        exact ((isDiagonalizable_semisimpleMat hsplit).pow k).isDiagonalizable_toLin'.isSemisimple
      · rw [← map_add]; congr 1
        simpa [N₀, S₀] using congrFun (matrixPowerSeq_eq_nilpotentPart_add_diagPart hsplit) k
    have hJD₁ : PaperLib.Module.End.IsAdditiveJordanDecomposition
        (endOf (A ^ k)) (endOf N₁) (endOf S₁) := by
      rw [PaperLib.Module.End.isAdditiveJordanDecomposition_def, endOf_def, endOf_def, endOf_def]
      refine ⟨(hN'.map ev).map Matrix.toLinAlgEquiv'.toRingHom,
        (hS'.map (Pi.evalRingHom (fun _ : ℕ ↦ F) k)).isDiagonalizable_toLin'.isSemisimple,
        (hcomm.map ev).map Matrix.toLinAlgEquiv'.toRingHom, ?_⟩
      rw [← map_add]; congr 1
      have := congrArg ev hsum; rw [map_add] at this
      simpa [ev, N₁, S₁, map_evalRingHom_matrixSeqAlgEquiv] using this
    have huniq :=
      PaperLib.Module.End.isAdditiveJordanDecomposition_unique_of_iSup_maxGenEigenspace_eq_top
        htop hJD₁ hJD₀
    have h1 := huniq.1; have h2 := huniq.2
    rw [endOf_def, endOf_def] at h1 h2
    exact ⟨Matrix.toLinAlgEquiv'.injective h1, Matrix.toLinAlgEquiv'.injective h2⟩
  exact ⟨by ext i j k; simpa [Matrix.map_apply] using congrFun (congrFun (hk k).1 i) j,
    by ext i j k; simpa [Matrix.map_apply] using congrFun (congrFun (hk k).2 i) j⟩

end Proposition31

/-! ### Remarks 3.2, 3.3, and 3.4 -/

section Remarks

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- A geometric sequence $\pmb{\mu} = (\mu^k)_{k \ge 0}$ is a root of the characteristic polynomial
of $\pmb{A}$ over $\mathcal{C}_F$ if and only if $\mu$ is a root of the minimal polynomial
$m_A(X)$. -/
theorem geomSeq_isRoot_charpoly_matrixPowerSeq_iff (A : Matrix n n F) (μ : F) :
    (Matrix.charpoly (matrixSeqAlgEquiv F n (matrixPowerSeq A))).IsRoot (geomSeq μ) ↔
      μ ∈ minpolyRoots A := by
  have heval : ∀ k : ℕ,
      ((Matrix.charpoly (matrixSeqAlgEquiv F n (matrixPowerSeq A))).eval (geomSeq μ)) k =
        (Matrix.charpoly (A ^ k)).eval (μ ^ k) := fun k ↦ by
    let ev : (ℕ → F) →+* F := Pi.evalRingHom (fun _ : ℕ ↦ F) k
    have hmap : (Matrix.charpoly (matrixSeqAlgEquiv F n (matrixPowerSeq A))).map ev =
        Matrix.charpoly (A ^ k) := by
      rw [← Matrix.charpoly_map, map_evalRingHom_matrixSeqAlgEquiv, matrixPowerSeq_apply]
    rw [← hmap, Polynomial.eval_map]
    have h := Polynomial.hom_eval₂ (Matrix.charpoly (matrixSeqAlgEquiv F n (matrixPowerSeq A)))
      (RingHom.id _) ev (geomSeq μ)
    rw [RingHom.comp_id, Polynomial.eval₂_id] at h
    simpa only [ev, Pi.evalRingHom_apply, geomSeq_apply] using h
  have hchar_min : ∀ B : Matrix n n F, ∀ ν : F,
      (Matrix.charpoly B).IsRoot ν ↔ (endOf B).HasEigenvalue ν := fun B ν ↦ by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, endOf_def]
    change (Matrix.charpoly B).IsRoot ν ↔ (LinearMap.charpoly B.toLin').IsRoot ν
    rw [Matrix.charpoly_toLin']
  have hmin_eq : minpoly F (endOf A) = minpoly F A := by
    rw [endOf_def]
    exact minpoly.algHom_eq Matrix.toLinAlgEquiv'.toAlgHom Matrix.toLinAlgEquiv'.injective A
  constructor
  · intro hroot
    have h1 : (Matrix.charpoly A).IsRoot μ := by
      have := heval 1; rw [hroot, Pi.zero_apply, pow_one, pow_one] at this; exact this.symm
    have hrm : (minpoly F A).IsRoot μ := by
      rw [← hmin_eq, ← Module.End.hasEigenvalue_iff_isRoot, ← hchar_min]; exact h1
    exact mem_minpolyRoots_iff.mpr ((Polynomial.mem_roots (minpoly_ne_zero A)).mpr hrm)
  · intro hμ
    have heig : (endOf A).HasEigenvalue μ :=
      Module.End.hasEigenvalue_iff_isRoot.mpr
        (hmin_eq.symm ▸ Polynomial.isRoot_of_mem_roots (mem_minpolyRoots_iff.mp hμ))
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    change (Matrix.charpoly (matrixSeqAlgEquiv F n (matrixPowerSeq A))).eval (geomSeq μ) = 0
    ext k; rw [Pi.zero_apply, heval k]
    have hpowv : (endOf (A ^ k)) v = (μ ^ k) • v := by
      induction k with
      | zero => simp [endOf_def]
      | succ k ih =>
        rw [pow_succ', endOf_def, map_mul, mul_apply_eq_comp, ← endOf_def, ← endOf_def, ih,
          map_smul, hv.apply_eq_smul, smul_smul, pow_succ, mul_comm]
    exact (hchar_min (A ^ k) (μ ^ k)).mpr (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hpowv, hv.2⟩)

/-- A split matrix $A$ is invertible if and only if its non-geometric part $N(A)$ vanishes. -/
theorem isUnit_iff_matrixNonGeomPart_eq_zero {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    IsUnit A ↔ matrixNonGeomPart A = 0 := by
  rw [matrixNonGeomPart_eq_zero_iff hsplit,
    (Matrix.isDrazinInvertible A).drazinIndex_eq_zero_iff_isUnit]

/-- Evaluating the geometric part of a split matrix $A$ at $k = 0$ yields $I_q - \pi_0$. -/
theorem matrixGeomPart_zero_eq {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    matrixGeomPart A 0 = 1 - matrixSpectralProj A 0 := by
  rw [matrixGeomPart_apply, Finset.sum_eq_single 0
    (fun i _ hi0 ↦ by simp [binomSeq_apply, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi0)])
    (fun h0 ↦ (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim)]
  simp only [binomSeq_apply, Nat.choose_zero_right, Nat.cast_one, one_smul,
    matrixPCfCoeff_zero_apply, geomSeq_apply, pow_zero]
  exact sum_nonzeroSpectrum_matrixSpectralProj hsplit

/-- A split matrix $A$ is invertible if and only if its geometric part equals $I_q$ at
$k = 0$. -/
theorem isUnit_iff_matrixGeomPart_zero_eq_one {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    IsUnit A ↔ matrixGeomPart A 0 = 1 := by
  rw [matrixGeomPart_zero_eq hsplit, sub_eq_self,
    matrixSpectralProj_zero_eq_drazinSpectralIdempotent hsplit,
    drazinSpectralIdempotent_eq_zero_iff_isUnit]

end Remarks

/-! ### Corollaries 3.5, 3.6, and 3.7 -/

section Corollaries

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- If the powers of $A$ eventually agree with a purely geometric matrix sequence, then the minimal
polynomial of $A$ splits over $F$. -/
theorem splits_minpoly_of_eventually_eq_purelyGeometric {A : Matrix n n F} {U : ℕ → Matrix n n F}
    (hU : IsPurelyGeometricMatrixSeq U) {τ : ℕ} (heq : ∀ k ≥ τ, A ^ k = U k) :
    (minpoly F A).Splits := by
  have hentry : ∀ p : n × n,
      ∃ P : F[X], P.Monic ∧ P.Splits ∧
        Polynomial.aeval (shiftOp F) P (fun k ↦ (A ^ k) p.1 p.2) = 0 := fun p ↦
    exists_monic_splits_aeval_shiftOp_eq_zero
      (mem_recSubspace_of_eventually_eq_purelyGeometric
        (isPurelyGeometricMatrixSeq_iff.mp hU p.1 p.2)
        fun k hk ↦ congrFun (congrFun (heq k hk) p.1) p.2)
  choose P hPm hPs hP0 using hentry
  let Q : F[X] := ∏ p : n × n, P p
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun p _ ↦ hPm p
  have hQs : Q.Splits := Polynomial.Splits.prod fun p _ ↦ hPs p
  have hQ0 : Polynomial.aeval A Q = 0 := by
    ext i j
    obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem P (Finset.mem_univ (i, j))
    have h0 : Polynomial.aeval (shiftOp F) Q (fun k ↦ (A ^ k) i j) = 0 := by
      dsimp only [Q]
      rw [hR, mul_comm, map_mul, mul_apply_eq_comp, hP0 (i, j), map_zero]
    have hval := congrFun h0 0
    rw [aeval_shiftOp_matrixPowerSeq_apply, pow_zero, one_mul] at hval; exact hval
  exact hQs.of_dvd hQm.ne_zero (minpoly.dvd F A hQ0)

private lemma matrixPowerSeq_sub_eq_pow_mul_spectralProj_zero {A : Matrix n n F}
    {U : ℕ → Matrix n n F} (hU : IsPurelyGeometricMatrixSeq U) {τ : ℕ}
    (heq : ∀ k ≥ τ, A ^ k = U k) (k : ℕ) :
    A ^ k - U k = A ^ k * matrixSpectralProj A 0 := by
  have hsplit := splits_minpoly_of_eventually_eq_purelyGeometric hU heq
  let V : ℕ → Matrix n n F := fun m ↦ ∑ i ∈ Finset.range τ, deltaSeq F i m • (A ^ i - U i)
  have hVU : matrixPowerSeq A = V + U := by
    ext m
    rw [matrixPowerSeq_apply, Pi.add_apply]
    by_cases hm : m < τ
    · have hVm : V m = A ^ m - U m := by
        dsimp [V]
        rw [Finset.sum_eq_single m (fun i _ him ↦ by rw [deltaSeq_of_ne him.symm, zero_smul])
          (fun hnm ↦ (hnm (Finset.mem_range.mpr hm)).elim), deltaSeq_same, one_smul]
      rw [hVm, sub_add_cancel]
    · have hVm : V m = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_range] at hi; rw [deltaSeq_of_ne (by omega), zero_smul]
      rw [hVm, zero_add, heq m (Nat.le_of_not_lt hm)]
  obtain ⟨_, hG⟩ := matrixPCf_decomp_unique (isMatrixNonGeomSeq_matrixNonGeomPart A)
    (isMatrixNonGeomSeq_sum_deltaSeq τ _) (isPurelyGeometricMatrixSeq_matrixGeomPart A) hU
    ((matrixPowerSeq_eq_nonGeomPart_add_geomPart hsplit).symm.trans hVU)
  have hk := congrFun (matrixPowerSeq_eq_nonGeomPart_add_geomPart hsplit) k
  rw [matrixPowerSeq_apply, Pi.add_apply, hG,
    matrixNonGeomPart_eq_pow_mul_spectralProj_zero hsplit k] at hk
  exact (eq_sub_of_add_eq hk.symm).symm

/-- If $A^k = U_k$ for all $k \ge \tau$ with $U$ purely geometric, then $A^k = U_k$ for all
$k \ge \mathrm{ind}(A)$. -/
theorem pow_eq_purelyGeometric_of_drazinIndex_le {A : Matrix n n F} {U : ℕ → Matrix n n F}
    (hU : IsPurelyGeometricMatrixSeq U) {τ : ℕ} (heq : ∀ k ≥ τ, A ^ k = U k) :
    ∀ k ≥ drazinIndex A, A ^ k = U k := fun k hk ↦ by
  rw [← sub_eq_zero, matrixPowerSeq_sub_eq_pow_mul_spectralProj_zero hU heq k]
  exact pow_mul_proj_zero_eq_zero_of_le (splits_minpoly_of_eventually_eq_purelyGeometric hU heq) hk

/-- If $A^k = U_k$ for all $k \ge \tau$ with $U$ purely geometric, then $A^k \ne U_k$ for all
$k < \mathrm{ind}(A)$. -/
theorem pow_ne_purelyGeometric_of_lt_drazinIndex {A : Matrix n n F} {U : ℕ → Matrix n n F}
    (hU : IsPurelyGeometricMatrixSeq U) {τ : ℕ} (heq : ∀ k ≥ τ, A ^ k = U k) :
    ∀ k < drazinIndex A, A ^ k ≠ U k := fun k hk hEq ↦ by
  have hsplit := splits_minpoly_of_eventually_eq_purelyGeometric hU heq
  have h0 : A ^ k * matrixSpectralProj A 0 = 0 := by
    rw [← matrixPowerSeq_sub_eq_pow_mul_spectralProj_zero hU heq k, hEq, sub_self]
  have hk' : k < rootMult A 0 := by rw [rootMult_zero_eq_drazinIndex]; exact hk
  have hne : A ^ k * matrixSpectralProj A 0 ≠ 0 := by
    simpa using pow_sub_scalar_mul_matrixSpectralProj_ne_zero hsplit
      (mem_minpolyRoots_of_rootMult_pos (by omega)) hk'
  exact hne h0

/-- If $A^k = U_k$ for all $k \ge \tau$ with $U$ purely geometric, then
$\mathrm{ind}(A) \le \tau$. -/
theorem drazinIndex_le_of_eventually_eq_purelyGeometric {A : Matrix n n F} {U : ℕ → Matrix n n F}
    (hU : IsPurelyGeometricMatrixSeq U) {τ : ℕ} (heq : ∀ k ≥ τ, A ^ k = U k) :
    drazinIndex A ≤ τ :=
  by_contra fun hlt ↦
    pow_ne_purelyGeometric_of_lt_drazinIndex hU heq τ (Nat.lt_of_not_ge hlt) (heq τ le_rfl)

/-- The Drazin index of $A$ is the least nonnegative integer $k$ for which $A^k = U_k$, where $U$
is any purely geometric matrix sequence eventually equal to $\pmb{A}$. -/
theorem drazinIndex_isLeast_pow_eq_purelyGeometric {A : Matrix n n F} {U : ℕ → Matrix n n F}
    (hU : IsPurelyGeometricMatrixSeq U) {τ : ℕ} (heq : ∀ k ≥ τ, A ^ k = U k) :
    IsLeast {k : ℕ | A ^ k = U k} (drazinIndex A) :=
  ⟨pow_eq_purelyGeometric_of_drazinIndex_le hU heq (drazinIndex A) le_rfl, fun k hk ↦
    by_contra fun hlt ↦
      pow_ne_purelyGeometric_of_lt_drazinIndex hU heq k (Nat.lt_of_not_ge hlt) hk⟩

/-- Factorization of a split minimal polynomial separating the $0$-root from the nonzero spectrum:
$m_A(X) = X^{\mathrm{ind}(A)} \prod_{\mu \in \mathrm{spec}^*(A)} (X - \mu)^{t_\mu}$. -/
theorem minpoly_eq_X_pow_mul_prod_nonzeroSpectrum {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    minpoly F A =
      X ^ drazinIndex A * ∏ μ ∈ nonzeroSpectrum A, (X - C μ) ^ rootMult A μ := by
  classical
  rw [minpoly_eq_prod_X_sub_C_pow hsplit, ← rootMult_zero_eq_drazinIndex]
  by_cases h0 : (0 : F) ∈ minpolyRoots A
  · have herase : nonzeroSpectrum A = (minpolyRoots A).erase 0 := by
      ext μ; simp [mem_nonzeroSpectrum_iff]
    rw [herase, ← Finset.mul_prod_erase _ _ h0, map_zero, sub_zero]
  · have heq : nonzeroSpectrum A = minpolyRoots A := by
      ext μ; simp only [mem_nonzeroSpectrum_iff, and_iff_right_iff_imp]
      rintro hμ rfl; exact h0 hμ
    rw [heq, rootMult_eq_zero_of_notMem h0, pow_zero, one_mul]

/-- The Drazin index of a split matrix vanishes if and only if $N(A) = 0$. -/
theorem drazinIndex_eq_zero_iff_matrixNonGeomPart_eq_zero {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    drazinIndex A = 0 ↔ matrixNonGeomPart A = 0 :=
  (matrixNonGeomPart_eq_zero_iff hsplit).symm

/-- When $\mathrm{ind}(A) \ne 0$, $\mathrm{ind}(A) - 1$ is the greatest index $i$ with
$A^i \pi_0 \ne 0$. -/
theorem drazinIndex_eq_of_matrixNonGeomPart {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    (h : drazinIndex A ≠ 0) :
    IsGreatest {i : ℕ | A ^ i * matrixSpectralProj A 0 ≠ 0} (drazinIndex A - 1) := by
  have hd := rootMult_zero_eq_drazinIndex A
  have hlt : drazinIndex A - 1 < rootMult A 0 := by rw [hd]; omega
  refine ⟨?_, fun i hi ↦ by_contra fun hgt ↦
    hi (pow_mul_proj_zero_eq_zero_of_le hsplit (by omega))⟩
  change A ^ (drazinIndex A - 1) * matrixSpectralProj A 0 ≠ 0
  simpa using pow_sub_scalar_mul_matrixSpectralProj_ne_zero hsplit
    (mem_minpolyRoots_of_rootMult_pos (by omega)) hlt

/-- For every nonzero eigenvalue $\mu$ of a split matrix $A$, $t_\mu - 1$ is the greatest index
$i$ with $(A - \mu I_q)^i \pi_\mu \ne 0$. -/
theorem rootMult_eq_of_matrixPCf {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {μ : F} (hμ : μ ∈ nonzeroSpectrum A) :
    IsGreatest {i : ℕ | (A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ ≠ 0}
      (rootMult A μ - 1) := by
  have hμr := (mem_nonzeroSpectrum_iff.mp hμ).2
  have hpos := rootMult_pos_of_mem hμr
  exact ⟨pow_sub_scalar_mul_matrixSpectralProj_ne_zero hsplit hμr (by omega), fun i hi ↦
    by_contra fun hgt ↦ hi (pow_sub_scalar_mul_proj_eq_zero_of_le hsplit (by omega))⟩

/-- A matrix $A$ whose characteristic polynomial splits over $F$ is diagonalizable if and only if
its geometric part belongs to $\mathbf{M}_q(F_{\mathcal{S}^*})$ and its non-geometric part is a
scalar multiple of $\pmb{0}_0$. -/
theorem isDiagonalizable_iff_matrixPCf {A : Matrix n n F}
    (hchar : (Matrix.charpoly A).Splits) :
    A.IsDiagonalizable ↔
      IsMatrixGeomSeq (matrixGeomPart A) ∧
        ∃ M : Matrix n n F, matrixNonGeomPart A = fun k ↦ deltaSeq F 0 k • M := by
  have hsplit := splits_minpoly_of_splits_charpoly hchar
  have hdiag_iff : A.IsDiagonalizable ↔ ∀ μ ∈ minpolyRoots A, rootMult A μ ≤ 1 := by
    refine ⟨fun hdiag μ _ ↦ by_contra fun hgt ↦ ?_, fun hle ↦ ?_⟩
    · have h2 : 2 ≤ (minpoly F A).rootMultiplicity μ := by rw [← rootMult_def]; omega
      have hdvd : (X - C μ) * (X - C μ) ∣ minpoly F A := by
        rw [← sq]
        exact dvd_trans (pow_dvd_pow _ h2) (Polynomial.pow_rootMultiplicity_dvd (minpoly F A) μ)
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (hdiag.minpoly_squarefree _ hdvd)
      rw [Polynomial.natDegree_X_sub_C] at hdeg; omega
    · refine Matrix.isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero (s := minpolyRoots A) ?_
      have hprod : ∏ μ ∈ minpolyRoots A, (X - C μ) = minpoly F A := by
        rw [minpoly_eq_prod_X_sub_C_pow hsplit]
        exact Finset.prod_congr rfl fun μ hμ ↦ by
          have := rootMult_pos_of_mem hμ; have := hle μ hμ
          rw [show rootMult A μ = 1 by omega, pow_one]
      rw [hprod, minpoly.aeval]
  rw [hdiag_iff]
  constructor
  · intro hle
    have hm0 : maxNonzeroMultPred A = 0 := by
      rw [maxNonzeroMultPred_def]
      exact Nat.eq_zero_of_le_zero <|
        Finset.sup_le fun μ hμ ↦ by have := hle μ (mem_nonzeroSpectrum_iff.mp hμ).2; omega
    have hgeom : IsMatrixGeomSeq (matrixGeomPart A) := by
      have hg : matrixGeomPart A = matrixPCfCoeff A 0 := by
        ext k r c; simp [matrixGeomPart_apply, hm0, binomSeq_apply]
      rw [hg]; exact isMatrixGeomSeq_matrixPCfCoeff A 0
    refine ⟨hgeom, matrixSpectralProj A 0, ?_⟩
    rw [matrixNonGeomPart_eq_deltaZero_add_nilpotent A]
    have hd1 : drazinIndex A ≤ 1 := by
      rw [← rootMult_zero_eq_drazinIndex]
      by_cases h0 : (0 : F) ∈ minpolyRoots A
      · exact hle 0 h0
      · rw [rootMult_eq_zero_of_notMem h0]; omega
    have hnil0 : matrixNonGeomNilpotentPart A = 0 := by
      ext k r c
      simp [matrixNonGeomNilpotentPart_apply,
        Finset.Ico_eq_empty (by omega : ¬ 1 < drazinIndex A)]
    rw [hnil0, add_zero]
  · rintro ⟨hgeom, M, hM⟩ μ hμ
    by_cases hμ0 : μ = 0
    · subst hμ0; by_contra hgt
      have hne : A ^ 1 * matrixSpectralProj A 0 ≠ 0 := by
        simpa using pow_sub_scalar_mul_matrixSpectralProj_ne_zero hsplit hμ
          (by omega : 1 < rootMult A 0)
      have hval := congrFun hM 1
      rw [matrixNonGeomPart_eq_pow_mul_spectralProj_zero hsplit 1,
        deltaSeq_of_ne (by omega), zero_smul] at hval
      exact hne hval
    · have hμnz := mem_nonzeroSpectrum_iff.mpr ⟨hμ0, hμ⟩
      by_cases hm : maxNonzeroMultPred A = 0
      · have := Finset.le_sup (f := fun ν ↦ rootMult A ν - 1) hμnz
        rw [← maxNonzeroMultPred_def] at this; omega
      · let W₂ : ℕ → ℕ → Matrix n n F := fun j ↦ if j = 0 then matrixGeomPart A else 0
        have hW₂ : ∀ j ∈ Finset.range (maxNonzeroMultPred A + 1), IsMatrixGeomSeq (W₂ j) :=
          fun j _ ↦ by
            by_cases hj : j = 0
            · simpa [W₂, hj] using hgeom
            · rw [isMatrixGeomSeq_iff]; intro r c
              simp only [W₂, hj, ↓reduceIte, Pi.zero_apply]
              exact Submodule.zero_mem _
        have heq_sum : (fun k ↦ ∑ i ∈ Finset.range 1, deltaSeq F i k • (0 : Matrix n n F) +
              ∑ j ∈ Finset.range (maxNonzeroMultPred A + 1),
                binomSeq F j k • matrixPCfCoeff A j k) =
            (fun k ↦ ∑ i ∈ Finset.range 1, deltaSeq F i k • (0 : Matrix n n F) +
              ∑ j ∈ Finset.range (maxNonzeroMultPred A + 1), binomSeq F j k • W₂ j k) := by
          ext k r c
          simp only [smul_zero, Finset.sum_const_zero, zero_add]
          rw [← matrixGeomPart_apply, Finset.sum_eq_single 0 (fun j _ hj0 ↦ by simp [W₂, hj0])
            (fun h0 ↦ (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim)]
          simp [W₂, binomSeq_apply]
        have hA1 : matrixPCfCoeff A 1 = 0 := by
          simpa [W₂] using (matrixPCf_coeff_unique (fun j _ ↦ isMatrixGeomSeq_matrixPCfCoeff A j)
            hW₂ heq_sum).2 1 (Finset.mem_range.mpr (by omega))
        exact (matrixPCfCoeff_eq_zero_iff_forall hsplit 1).mp hA1 μ hμnz

end Corollaries

/-! ### Additional Section 3 characterizations: $\mathbf{M}_q(F_{\mathcal{S}})_{\mathcal{T}}$,
non-circular Proposition 3.1(1)–(2), eigenvector characterization, and Corollary 3.6 -/

section AdditionalSection3

/-- View a matrix over $F_{\mathcal{S}^*}$ as a matrix sequence $\mathbb{N} \to
\mathrm{Matrix}\;n\;n\;F$. -/
def geomMatrixSeq {F n : Type*} [CommSemiring F]
    (M : Matrix n n (geomSubalgebra F)) : ℕ → Matrix n n F :=
  fun k ↦ Matrix.of fun r c ↦ (M r c : ℕ → F) k

private lemma zero_mem_geomSubspace (F : Type*) [CommSemiring F] :
    (0 : ℕ → F) ∈ geomSubspace F := Submodule.zero_mem _

variable {F n : Type*} [Field F]

/-- Characterization of $\mathbf{M}_q(F_{\mathcal{S}})_{\mathcal{T}}$ (Section 3 intro): a matrix
sequence belongs to $\mathbf{M}_q(F_{\mathcal{S}})_{\mathcal{T}}$ if and only if each entry
sequence is annihilated by a monic split polynomial in the shift operator. -/
theorem isMatrixRecSeq_iff_exists_monic_splits (U : ℕ → Matrix n n F) :
    IsMatrixRecSeq U ↔
      ∀ r c : n, ∃ P : F[X], P.Monic ∧ P.Splits ∧
        Polynomial.aeval (shiftOp F) P (fun k ↦ U k r c) = 0 := by
  rw [isMatrixRecSeq_iff]
  exact forall₂_congr fun r c ↦ mem_recSubspace_iff_exists_monic_splits (fun k ↦ U k r c)

/-- Characterization of $\mathbf{M}_q(F_{\mathcal{S}^\circ})$ (Section 3 intro): a matrix
sequence belongs to $\mathbf{M}_q(F_{\mathcal{S}^\circ})$ if and only if every entry vanishes from
some point onwards. -/
theorem isMatrixNonGeomSeq_iff_eventually_zero (V : ℕ → Matrix n n F) :
    IsMatrixNonGeomSeq V ↔ ∀ r c : n, ∃ τ : ℕ, ∀ k ≥ τ, V k r c = 0 := by
  rw [isMatrixNonGeomSeq_iff]
  exact forall₂_congr fun r c ↦ mem_nonGeomSubspace_iff_eventually_zero

/-- Existence of the $\mathcal{P}$-canonical form representation for every matrix sequence in
$\mathbf{M}_q(F_{\mathcal{S}})_{\mathcal{T}}$ (Section 3 intro). -/
theorem exists_matrixPCf_of_isMatrixRecSeq [Finite n] {U : ℕ → Matrix n n F}
    (hU : IsMatrixRecSeq U) :
    ∃ (n' m : ℕ) (V : ℕ → Matrix n n F) (W : ℕ → Matrix n n (geomSubalgebra F)),
      U = fun k ↦ ∑ i ∈ Finset.range (n' + 1), deltaSeq F i k • V i +
        ∑ j ∈ Finset.range (m + 1), binomSeq F j k • geomMatrixSeq (W j) k := by
  classical
  let : Fintype n := Fintype.ofFinite n
  let gb : Module.Basis (ℕ × Fˣ) F (geomBinomSubalgebra F) :=
    (Module.Basis.span (linearIndependent_geomBinomBasisFun F)).map <|
      LinearEquiv.ofEq _ (geomBinomSubalgebra F).toSubmodule <| by
        rw [geomBinomSubalgebra_toSubmodule_eq, geomBinomSubspace_def]
  have hgb_apply : ∀ p : ℕ × Fˣ, (gb p : ℕ → F) = binomSeq F p.1 * geomSeq (p.2 : F) := by
    intro p; simp [gb, LinearEquiv.ofEq, Set.equivOfEq, geomBinomBasisFun_def]; rfl
  have hentry : ∀ r c : n,
      (fun k ↦ U k r c) =
        ((seqNonGeomPart F ⟨fun k ↦ U k r c, isMatrixRecSeq_iff.mp hU r c⟩ : nonGeomSubspace F) :
          ℕ → F) +
        ((seqGeomPart F ⟨fun k ↦ U k r c, isMatrixRecSeq_iff.mp hU r c⟩ : geomBinomSubspace F) :
          ℕ → F) := fun r c ↦
    (seqNonGeomPart_add_seqGeomPart F ⟨fun k ↦ U k r c, isMatrixRecSeq_iff.mp hU r c⟩).symm
  let vSub (r c : n) : nonGeomSubspace F :=
    seqNonGeomPart F ⟨fun k ↦ U k r c, isMatrixRecSeq_iff.mp hU r c⟩
  let wSub (r c : n) : geomBinomSubalgebra F :=
    ⟨(seqGeomPart F ⟨fun k ↦ U k r c, isMatrixRecSeq_iff.mp hU r c⟩ : ℕ → F), by
      rw [← Subalgebra.mem_toSubmodule, geomBinomSubalgebra_toSubmodule_eq]
      exact (seqGeomPart F ⟨fun k ↦ U k r c, isMatrixRecSeq_iff.mp hU r c⟩).2⟩
  let n' : ℕ :=
    (Finset.univ.biUnion fun p : n × n ↦
      ((nonGeomSubspace_basis F).repr (vSub p.1 p.2)).support).sup id
  let m : ℕ :=
    (Finset.univ.biUnion fun p : n × n ↦ (gb.repr (wSub p.1 p.2)).support).sup Prod.fst
  let V : ℕ → Matrix n n F := fun i ↦
    Matrix.of fun r c ↦ (nonGeomSubspace_basis F).repr (vSub r c) i
  let W : ℕ → Matrix n n (geomSubalgebra F) := fun j ↦ Matrix.of fun r c ↦
    ∑ a ∈ ((gb.repr (wSub r c)).support.filter (fun p : ℕ × Fˣ ↦ p.1 = j)),
      (gb.repr (wSub r c) a) • geomSubalgebra_basis F a.2
  refine ⟨n', m, V, W, ?_⟩
  ext k r c
  have hv_eq : (vSub r c : ℕ → F) k = ∑ i ∈ Finset.range (n' + 1), deltaSeq F i k * V i r c := by
    have hrepr := ((nonGeomSubspace_basis F).linearCombination_repr (vSub r c)).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
    have hval := congrFun (congrArg (fun x : nonGeomSubspace F ↦ (x : ℕ → F)) hrepr) k
    rw [show ((∑ x ∈ ((nonGeomSubspace_basis F).repr (vSub r c)).support,
          ((nonGeomSubspace_basis F).repr (vSub r c) x) • nonGeomSubspace_basis F x :
          nonGeomSubspace F) : ℕ → F) =
        ((nonGeomSubspace F).subtype (∑ x ∈ ((nonGeomSubspace_basis F).repr (vSub r c)).support,
          ((nonGeomSubspace_basis F).repr (vSub r c) x) • nonGeomSubspace_basis F x))
      from rfl, map_sum] at hval
    have hsub : ((nonGeomSubspace_basis F).repr (vSub r c)).support ⊆ Finset.range (n' + 1) :=
      fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le <|
        Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_univ _, hi⟩))
    rw [hval, Finset.sum_apply, Finset.sum_subset hsub (fun i _ hni ↦ by
      have h0 : (nonGeomSubspace_basis F).repr (vSub r c) i = 0 :=
        Finsupp.notMem_support_iff.mp hni
      simp [h0])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [V, mul_comm]
  have hw_eq : (wSub r c : ℕ → F) k =
      ∑ j ∈ Finset.range (m + 1), binomSeq F j k * (W j r c : ℕ → F) k := by
    have hrepr := (gb.linearCombination_repr (wSub r c)).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
    have hval := congrFun (congrArg (fun x : geomBinomSubalgebra F ↦ (x : ℕ → F)) hrepr) k
    rw [show ((∑ x ∈ (gb.repr (wSub r c)).support, (gb.repr (wSub r c) x) • gb x :
          geomBinomSubalgebra F) : ℕ → F) =
        ((geomBinomSubalgebra F).val (∑ x ∈ (gb.repr (wSub r c)).support,
          (gb.repr (wSub r c) x) • gb x)) from rfl, map_sum] at hval
    have hsub : (gb.repr (wSub r c)).support ⊆
        (Finset.range (m + 1)).biUnion (fun j ↦
          (gb.repr (wSub r c)).support.filter (fun p : ℕ × Fˣ ↦ p.1 = j)) := by
      intro p hp
      refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_range.mpr (Nat.lt_succ_of_le <|
        Finset.le_sup (f := Prod.fst) (Finset.mem_biUnion.mpr ⟨(r, c), Finset.mem_univ _, hp⟩)),
        Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    rw [hval, Finset.sum_apply, Finset.sum_subset hsub (fun p _ hnp ↦ by
      have h0 : gb.repr (wSub r c) p = 0 := Finsupp.notMem_support_iff.mp hnp
      simp [h0])]
    rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hj ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hj ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hW_val : (W j r c : ℕ → F) k =
        ∑ p ∈ (gb.repr (wSub r c)).support.filter (fun p : ℕ × Fˣ ↦ p.1 = j),
          (gb.repr (wSub r c) p) * geomSeq (p.2 : F) k := by
      rw [show (W j r c : ℕ → F) = (geomSubalgebra F).val (W j r c) from rfl]
      simp only [W, Matrix.of_apply, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [show ((geomSubalgebra F).val (geomSubalgebra_basis F p.2) : ℕ → F) =
        (geomSubalgebra_basis F p.2 : ℕ → F) from rfl, geomSubalgebra_basis_apply]
    rw [hW_val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [map_smul, Pi.smul_apply,
      show ((geomBinomSubalgebra F).val (gb p) : ℕ → F) = (gb p : ℕ → F) from rfl,
      hgb_apply, Pi.mul_apply, smul_eq_mul, (Finset.mem_filter.mp hp).2]
    ring
  have hk := congrFun (hentry r c) k
  simp only [Pi.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    at hk ⊢
  rw [hk]; exact congrArg₂ (· + ·) hv_eq hw_eq

variable [Fintype n] [DecidableEq n]

/-- Non-circular **Proposition 3.1(1)**: for any $\mathcal{P}$-canonical form decomposition
$\pmb{A} = V + \sum_{j=0}^m \Lambda_j W_j$ of a split matrix $A$, the coefficient matrices
$W_j$ coincide with $\mathcal{A}_j$. -/
theorem matrixPCfCoeff_eq_of_decomp {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {m : ℕ} {V : ℕ → Matrix n n F} {W : ℕ → ℕ → Matrix n n F}
    (hV : IsMatrixNonGeomSeq V) (hW : ∀ j ∈ Finset.range (m + 1), IsMatrixGeomSeq (W j))
    (hdecomp : matrixPowerSeq A =
      fun k ↦ V k + ∑ j ∈ Finset.range (m + 1), binomSeq F j k • W j k) :
    ∀ j : ℕ, W j = if j ≤ m then matrixPCfCoeff A j else W j := by
  intro j
  split_ifs with hj
  · let M := max m (maxNonzeroMultPred A)
    let V' : ℕ → Matrix n n F := fun _ ↦ 0
    let W₁ : ℕ → ℕ → Matrix n n F := fun l ↦ if l ≤ m then W l else 0
    let W₂ : ℕ → ℕ → Matrix n n F := fun l ↦
      if l ≤ maxNonzeroMultPred A then matrixPCfCoeff A l else 0
    have hW₁ : ∀ l ∈ Finset.range (M + 1), IsMatrixGeomSeq (W₁ l) := fun l _ ↦ by
      by_cases hl : l ≤ m
      · simp only [W₁, hl, ↓reduceIte]; exact hW l (Finset.mem_range.mpr (by omega))
      · rw [isMatrixGeomSeq_iff]; intro r c; simp only [W₁, hl, ↓reduceIte, Pi.zero_apply]
        exact zero_mem_geomSubspace F
    have hW₂ : ∀ l ∈ Finset.range (M + 1), IsMatrixGeomSeq (W₂ l) := fun l _ ↦ by
      by_cases hl : l ≤ maxNonzeroMultPred A
      · simp only [W₂, hl, ↓reduceIte]; exact isMatrixGeomSeq_matrixPCfCoeff A l
      · rw [isMatrixGeomSeq_iff]; intro r c; simp only [W₂, hl, ↓reduceIte, Pi.zero_apply]
        exact zero_mem_geomSubspace F
    have hsum₁ : (fun k ↦ ∑ i ∈ Finset.range 1, deltaSeq F i k • V' i +
        ∑ l ∈ Finset.range (M + 1), binomSeq F l k • W₁ l k) =
        fun k ↦ ∑ l ∈ Finset.range (m + 1), binomSeq F l k • W l k := by
      ext k r c
      simp only [V', smul_zero, Finset.sum_const_zero, zero_add, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ M + 1)) (fun l hl hnl ↦ by
        rw [Finset.mem_range] at hl hnl
        have hlm : ¬ l ≤ m := by omega
        dsimp only [W₁]; simp only [hlm, ↓reduceIte, Pi.zero_apply, Matrix.zero_apply, mul_zero])]
      exact Finset.sum_congr rfl fun l hl ↦ by
        rw [Finset.mem_range] at hl
        have hlm : l ≤ m := by omega
        dsimp only [W₁]; simp only [hlm, ↓reduceIte]
    have hsum₂ : (fun k ↦ ∑ i ∈ Finset.range 1, deltaSeq F i k • V' i +
        ∑ l ∈ Finset.range (M + 1), binomSeq F l k • W₂ l k) = matrixGeomPart A := by
      ext k r c
      simp only [V', smul_zero, Finset.sum_const_zero, zero_add, matrixGeomPart_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : maxNonzeroMultPred A + 1 ≤ M + 1))
        (fun l hl hnl ↦ by
          rw [Finset.mem_range] at hl hnl
          have hlm : ¬ l ≤ maxNonzeroMultPred A := by omega
          dsimp only [W₂]; simp only [hlm, ↓reduceIte, Pi.zero_apply, Matrix.zero_apply, mul_zero])]
      exact Finset.sum_congr rfl fun l hl ↦ by
        rw [Finset.mem_range] at hl
        have hlm : l ≤ maxNonzeroMultPred A := by omega
        dsimp only [W₂]; simp only [hlm, ↓reduceIte]
    have hW_pg : IsPurelyGeometricMatrixSeq
        (fun k ↦ ∑ l ∈ Finset.range (m + 1), binomSeq F l k • W l k) := by
      rw [isPurelyGeometricMatrixSeq_iff]; intro r c; rw [isPurelyGeometric_iff]
      have hfun : (fun k ↦ (∑ l ∈ Finset.range (m + 1), binomSeq F l k • W l k) r c) =
          ∑ l ∈ Finset.range (m + 1), binomSeq F l * (fun k ↦ W l k r c) := by
        ext k; simp [Matrix.sum_apply]
      rw [hfun]
      exact Submodule.sum_mem _ fun l hl ↦
        binomSeq_mul_mem_geomBinomSubspace l (isMatrixGeomSeq_iff.mp (hW l hl) r c)
    obtain ⟨_, hGeq⟩ := matrixPCf_decomp_unique hV (isMatrixNonGeomSeq_matrixNonGeomPart A)
      hW_pg (isPurelyGeometricMatrixSeq_matrixGeomPart A)
      (hdecomp.symm.trans (matrixPowerSeq_eq_nonGeomPart_add_geomPart hsplit))
    have hcoeff := (matrixPCf_coeff_unique hW₁ hW₂ (hsum₁.trans (hGeq.trans hsum₂.symm))).2
      j (Finset.mem_range.mpr (by omega))
    simp only [W₁, hj, ↓reduceIte] at hcoeff
    by_cases hjmax : j ≤ maxNonzeroMultPred A
    · simpa [W₂, hjmax] using hcoeff
    · have hA0 : matrixPCfCoeff A j = 0 :=
        (matrixPCfCoeff_eq_zero_iff_forall hsplit j).mpr fun μ hμ ↦ by
          have := Finset.le_sup (f := fun ν ↦ rootMult A ν - 1) hμ
          rw [← maxNonzeroMultPred_def] at this; omega
      simpa [W₂, hjmax, hA0] using hcoeff
  · rfl

/-- Non-circular **Proposition 3.1(2)**: for any $\mathcal{P}$-canonical form decomposition
$\pmb{A} = V + W$ with $V \in \mathbf{M}_q(F_{\mathcal{S}^\circ})$ and $W$ purely geometric,
$V$ coincides with $N(A) = \sum_{i=0}^{t_0 - 1} \pmb{0}_i A^i \pi_0$. -/
theorem matrixNonGeomPart_eq_of_decomp {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {V W : ℕ → Matrix n n F} (hV : IsMatrixNonGeomSeq V) (hW : IsPurelyGeometricMatrixSeq W)
    (hdecomp : matrixPowerSeq A = V + W) :
    V = matrixNonGeomPart A :=
  (matrixPCf_decomp_unique hV (isMatrixNonGeomSeq_matrixNonGeomPart A) hW
    (isPurelyGeometricMatrixSeq_matrixGeomPart A)
    (hdecomp.symm.trans (matrixPowerSeq_eq_nonGeomPart_add_geomPart hsplit))).1

/-- **Proposition 3.1(7)**: the non-geometric tail $N = \sum_{i=1}^{t_0 - 1} \pmb{0}_i A^i \pi_0$
is nilpotent as an element of $\mathrm{Matrix}\;n\;n\;(\mathbb{N} \to F)$. -/
theorem isNilpotent_matrixNonGeomNilpotentPart_seqAlgEquiv {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    IsNilpotent (matrixSeqAlgEquiv F n (matrixNonGeomNilpotentPart A)) :=
  (isNilpotent_matrixNonGeomNilpotentPart hsplit).map (matrixSeqAlgEquiv F n).toRingHom

/-- **Eigenvector characterization** (Section 3, Remark 3.4 context): a geometric sequence
$\pmb{\mu}$ ($\mu \in F$, including $\pmb{0}_0 = \pmb{0}$) is an eigenvalue of $\pmb{A}$ over
$\mathcal{C}_F$ with a constant eigenvector if and only if $\mu$ is an eigenvalue of $A$ over
$F$. -/
theorem exists_const_eigenvector_matrixPowerSeq_iff (A : Matrix n n F) (μ : F) :
    (∃ v : n → F, v ≠ 0 ∧ ∀ k : ℕ, (A ^ k).mulVec v = geomSeq μ k • v) ↔
      (endOf A).HasEigenvalue μ := by
  constructor
  · rintro ⟨v, hv, hkv⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
    simpa [endOf_def, Matrix.toLinAlgEquiv'_apply] using hkv 1
  · intro heig
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    refine ⟨v, hv.2, fun k ↦ ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have hv1 : A.mulVec v = μ • v := by
        simpa [endOf_def, Matrix.toLinAlgEquiv'_apply] using hv.apply_eq_smul
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv1, smul_smul, geomSeq_apply,
        geomSeq_apply, pow_succ]

/-- **Corollary 3.6(1)** in $\mathcal{P}$-canonical form notation: when $\mathrm{ind}(A) \ne 0$,
$\mathrm{ind}(A) - 1$ is the greatest index $i$ whose $\pmb{0}_i$ coefficient in $N(A)$ is
nonzero. -/
theorem drazinIndex_eq_greatest_nonGeomCoeff_ne_zero {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) (h : drazinIndex A ≠ 0) :
    IsGreatest {i : ℕ | (if i < drazinIndex A then A ^ i * matrixSpectralProj A 0 else 0) ≠ 0}
      (drazinIndex A - 1) := by
  obtain ⟨hmem, hmax⟩ := drazinIndex_eq_of_matrixNonGeomPart hsplit h
  refine ⟨?_, fun i hi ↦ ?_⟩
  · change (if drazinIndex A - 1 < drazinIndex A then
        A ^ (drazinIndex A - 1) * matrixSpectralProj A 0 else 0) ≠ 0
    simp only [show drazinIndex A - 1 < drazinIndex A by omega, ↓reduceIte]
    exact hmem
  · by_cases hilt : i < drazinIndex A
    · have hi' : A ^ i * matrixSpectralProj A 0 ≠ 0 := by simpa [hilt] using hi
      exact hmax hi'
    · simp [hilt] at hi

/-- **Corollary 3.6(2)** in $\mathcal{P}$-canonical form notation: for every nonzero eigenvalue
$\mu \in \mathrm{spec}^*(A)$, $t_\mu - 1$ is the greatest index $i$ such that $\pmb{\mu}\Lambda_i$
appears with a nonzero matrix coefficient in $\mathcal{A}_i$. -/
theorem rootMult_eq_greatest_geomCoeff_ne_zero {A : Matrix n n F} (hsplit : (minpoly F A).Splits)
    {μ : F} (hμ : μ ∈ nonzeroSpectrum A) :
    IsGreatest
      {i : ℕ | ((μ ^ i)⁻¹ • ((A - Matrix.scalar n μ) ^ i * matrixSpectralProj A μ)) ≠ 0}
      (rootMult A μ - 1) := by
  have hμ0 : μ ≠ 0 := (mem_nonzeroSpectrum_iff.mp hμ).1
  obtain ⟨hmem, hmax⟩ := rootMult_eq_of_matrixPCf hsplit hμ
  refine ⟨fun h0 ↦ hmem ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero (pow_ne_zero _ hμ0))),
    fun i hi ↦ hmax fun h0 ↦ hi (by change _ = 0; rw [h0, smul_zero])⟩

end AdditionalSection3

/-! ### Corollary 3.8: Jordan–Chevalley Decomposition from the $\mathcal{P}$-Canonical Form -/

section Corollary38

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- The nilpotent part $A_n = A - A_s$ of a matrix $A$ in its additive Jordan–Chevalley
decomposition. -/
noncomputable def nilpotentPartMat (A : Matrix n n F) : Matrix n n F :=
  A - semisimpleMat A

theorem nilpotentPartMat_def (A : Matrix n n F) :
    nilpotentPartMat A = A - semisimpleMat A := by rfl

/-- **Corollary 3.8 (diagonalizable part, `main.tex:278-282`)**: the diagonalizable part of $A$
equals $\mathcal{A}_0(1)$. -/
theorem semisimpleMat_eq_matrixPCfCoeff_zero_one {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    semisimpleMat A = matrixPCfCoeff A 0 1 := by
  have h := matrixPowerSeqDiagPart_eq_semisimpleMat_pow hsplit 1
  simpa [matrixPowerSeqDiagPart_apply, deltaSeq_of_ne] using h.symm

/-- The nilpotent part $A_n = A - A_s$ equals $N_{\pmb{A}}(1)$. -/
theorem nilpotentPartMat_eq_matrixPowerSeqNilpotentPart_one {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    nilpotentPartMat A = matrixPowerSeqNilpotentPart A 1 := by
  have h := congrFun (matrixPowerSeq_eq_nilpotentPart_add_diagPart hsplit) 1
  rw [matrixPowerSeq_apply, pow_one, Pi.add_apply,
    matrixPowerSeqDiagPart_eq_semisimpleMat_pow hsplit 1, pow_one] at h
  rw [nilpotentPartMat_def]
  nth_rw 1 [h]
  exact add_sub_cancel_right _ _

/-- **Corollary 3.8 (nilpotent part, `main.tex:278-282`)**: the nilpotent part of $A$ equals
$A - A_s = N(A)(1) + \mathcal{A}_1(1)$. -/
theorem nilpotentPartMat_eq_nonGeomPart_add_coeff_one {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    nilpotentPartMat A = matrixNonGeomPart A 1 + matrixPCfCoeff A 1 1 := by
  rw [nilpotentPartMat_eq_matrixPowerSeqNilpotentPart_one hsplit,
    matrixPowerSeqNilpotentPart_apply]
  have hNG : matrixNonGeomNilpotentPart A 1 = matrixNonGeomPart A 1 := by
    have h := congrFun (matrixNonGeomPart_eq_deltaZero_add_nilpotent A) 1
    rw [Pi.add_apply, deltaSeq_of_ne one_ne_zero, zero_smul, zero_add] at h
    exact h.symm
  rw [hNG]
  congr 1
  by_cases hm : maxNonzeroMultPred A = 0
  · have hA1 : matrixPCfCoeff A 1 = 0 := by
      rw [matrixPCfCoeff_eq_zero_iff_forall hsplit 1]
      intro μ hμ
      have hsup : rootMult A μ - 1 ≤ maxNonzeroMultPred A := by
        rw [maxNonzeroMultPred_def]
        exact Finset.le_sup (f := fun ν ↦ rootMult A ν - 1) hμ
      have := rootMult_pos_of_mem (mem_nonzeroSpectrum_iff.mp hμ).2
      omega
    simp only [hm, zero_add, Finset.Ico_self, Finset.sum_empty, hA1, Pi.zero_apply]
  · have h1mem : (1 : ℕ) ∈ Finset.Ico 1 (maxNonzeroMultPred A + 1) := by
      rw [Finset.mem_Ico]; omega
    rw [Finset.sum_eq_single 1]
    · simp [binomSeq_apply]
    · intro i hi hi1
      have hge : 1 < i := by rw [Finset.mem_Ico] at hi; omega
      simp [binomSeq_apply, Nat.choose_eq_zero_of_lt hge]
    · intro hnot; exact (hnot h1mem).elim

/-- The nilpotent part $A_n = A - A_s$ is nilpotent. -/
theorem isNilpotent_nilpotentPartMat {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    IsNilpotent (nilpotentPartMat A) := by
  rw [nilpotentPartMat_eq_matrixPowerSeqNilpotentPart_one hsplit]
  exact (isNilpotent_matrixPowerSeqNilpotentPart hsplit).map
    (Pi.evalRingHom (fun _ : ℕ ↦ Matrix n n F) 1)

/-- The diagonalizable part $A_s$ and nilpotent part $A_n$ commute. -/
theorem commute_semisimpleMat_nilpotentPartMat {A : Matrix n n F}
    (hsplit : (minpoly F A).Splits) :
    Commute (semisimpleMat A) (nilpotentPartMat A) := by
  rw [nilpotentPartMat_eq_matrixPowerSeqNilpotentPart_one hsplit,
    show semisimpleMat A = matrixPowerSeqDiagPart A 1 by
      simpa using (matrixPowerSeqDiagPart_eq_semisimpleMat_pow hsplit 1).symm]
  exact ((commute_matrixPowerSeqNilpotentPart_diagPart hsplit).symm).map
    (Pi.evalRingHom (fun _ : ℕ ↦ Matrix n n F) 1)

/-- Additive splitting $A_s + A_n = A$. -/
theorem semisimpleMat_add_nilpotentPartMat (A : Matrix n n F) :
    semisimpleMat A + nilpotentPartMat A = A :=
  add_sub_cancel _ _

/-- **Corollary 3.8 (`main.tex:278-282`)**: for any matrix $A$ whose minimal polynomial splits over
$F$, the additive Jordan–Chevalley decomposition of $A$ is given directly by the $\mathcal{P}$-cf
coordinates via $A_s = \mathcal{A}_0(1)$ and $A_n = A - A_s = N(A)(1) + \mathcal{A}_1(1)$. -/
theorem matrix_jordan_chevalley_of_pCf {A : Matrix n n F} (hsplit : (minpoly F A).Splits) :
    (matrixPCfCoeff A 0 1).IsDiagonalizable ∧
      IsNilpotent (matrixNonGeomPart A 1 + matrixPCfCoeff A 1 1) ∧
      Commute (matrixPCfCoeff A 0 1) (matrixNonGeomPart A 1 + matrixPCfCoeff A 1 1) ∧
      A = matrixPCfCoeff A 0 1 + (matrixNonGeomPart A 1 + matrixPCfCoeff A 1 1) := by
  rw [← semisimpleMat_eq_matrixPCfCoeff_zero_one hsplit,
    ← nilpotentPartMat_eq_nonGeomPart_add_coeff_one hsplit]
  exact ⟨isDiagonalizable_semisimpleMat hsplit, isNilpotent_nilpotentPartMat hsplit,
    commute_semisimpleMat_nilpotentPartMat hsplit, (semisimpleMat_add_nilpotentPartMat A).symm⟩

/-- **Corollary 3.8 (uniqueness, `main.tex:278-282`)**: any additive Jordan–Chevalley decomposition
$A = N' + S'$ with $N'$ nilpotent, $S'$ diagonalizable, and $N' S' = S' N'$ satisfies
$S' = \mathcal{A}_0(1)$ and $N' = N(A)(1) + \mathcal{A}_1(1)$. -/
theorem matrix_jordan_chevalley_unique {A N' S' : Matrix n n F} (hsplit : (minpoly F A).Splits)
    (hN' : IsNilpotent N') (hS' : S'.IsDiagonalizable) (hcomm : Commute N' S')
    (hsum : N' + S' = A) :
    N' = matrixNonGeomPart A 1 + matrixPCfCoeff A 1 1 ∧ S' = matrixPCfCoeff A 0 1 := by
  have htop : ⨆ ν : F, (endOf A).maxGenEigenspace ν = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = ∑ μ ∈ minpolyRoots A, (endOf (matrixSpectralProj A μ)) v := by
      simpa [endOf_def, map_sum] using congrArg (fun M : Matrix n n F ↦ endOf M v)
        (sum_matrixSpectralProj hsplit).symm
    rw [hv]
    refine Submodule.sum_mem _ fun μ _ ↦ Submodule.mem_iSup_of_mem μ ?_
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨rootMult A μ, ?_⟩
    have hlin : (((endOf A - μ • (1 : Module.End F (n → F))) ^ rootMult A μ)
        (endOf (matrixSpectralProj A μ) v)) =
        endOf ((A - Matrix.scalar n μ) ^ rootMult A μ * matrixSpectralProj A μ) v := by
      rw [← endOf_scalar μ]
      simp only [endOf_def, map_mul, map_pow, map_sub, mul_apply_eq_comp]
    rw [hlin, pow_sub_scalar_mul_matrixSpectralProj_eq_zero hsplit μ, endOf_def, map_zero,
      LinearMap.zero_apply]
  have hJD₀ : PaperLib.Module.End.IsAdditiveJordanDecomposition (endOf A)
      (endOf (nilpotentPartMat A)) (endOf (semisimpleMat A)) := by
    rw [PaperLib.Module.End.isAdditiveJordanDecomposition_def, endOf_def, endOf_def, endOf_def]
    refine ⟨(isNilpotent_nilpotentPartMat hsplit).map Matrix.toLinAlgEquiv'.toRingHom,
      (isDiagonalizable_semisimpleMat hsplit).isDiagonalizable_toLin'.isSemisimple,
      (commute_semisimpleMat_nilpotentPartMat hsplit).symm.map Matrix.toLinAlgEquiv'.toRingHom,
      ?_⟩
    rw [← map_add, add_comm, semisimpleMat_add_nilpotentPartMat]
  have hJD₁ : PaperLib.Module.End.IsAdditiveJordanDecomposition
      (endOf A) (endOf N') (endOf S') := by
    rw [PaperLib.Module.End.isAdditiveJordanDecomposition_def, endOf_def, endOf_def, endOf_def]
    exact ⟨hN'.map Matrix.toLinAlgEquiv'.toRingHom, hS'.isDiagonalizable_toLin'.isSemisimple,
      hcomm.map Matrix.toLinAlgEquiv'.toRingHom, by rw [← map_add, hsum]⟩
  have huniq :=
    PaperLib.Module.End.isAdditiveJordanDecomposition_unique_of_iSup_maxGenEigenspace_eq_top
      htop hJD₁ hJD₀
  rw [← nilpotentPartMat_eq_nonGeomPart_add_coeff_one hsplit,
    ← semisimpleMat_eq_matrixPCfCoeff_zero_one hsplit]
  exact ⟨Matrix.toLinAlgEquiv'.injective (by simpa [endOf_def] using huniq.1),
    Matrix.toLinAlgEquiv'.injective (by simpa [endOf_def] using huniq.2)⟩

end Corollary38

end Papers.arxiv_2007_10199

end
