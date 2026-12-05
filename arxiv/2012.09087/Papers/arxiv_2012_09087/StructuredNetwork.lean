module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jia, B. M. Shali, H. J. van Waarde, M.
   K. Camlibel, H. L. Trentelman, "Scalable controllability analysis of structured networks",
   arXiv:2012.09087 (v1), https://arxiv.org/abs/2012.09087v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2012_09087.ColorChange
public import Papers.arxiv_2012_09087.NodeClassification

import PaperLib.Optimization.Control.Controllability.Hautus

/-!
# Structured Networks and Algebraic Controllability Criteria

This module formalizes strong structural controllability of structured linear systems and
interconnected structured networks, together with their algebraic full-row-rank and color-change
characterizations, for "Scalable controllability analysis of structured networks" (J. Jia, B. M.
Shali, H. J. van Waarde, M. K. Camlibel, and H. L. Trentelman, `arXiv:2012.09087v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_09087.IsStronglyStructurallyControllable`,
  `isStronglyStructurallyControllable_iff_hasFullRowRank`,
  `isStronglyStructurallyControllable_iff_derivedSet`: strong structural controllability of
  $(\mathcal{A}, \mathcal{B})$ and full-row-rank / color-change characterizations.
* `Papers.arxiv_2012_09087.StructuredNode`, `StructuredNetwork`,
  `blockDiagonal'_interconnection_mulVec`, `StructuredNetwork.IsControllable`: general MIMO
  structured networks and state-space interconnection dynamics.
* `Papers.arxiv_2012_09087.SisoNode.toStructuredNode`, `sisoStructuredNetwork`,
  `IsSisoNetworkControllable`, `sisoStructuredNetwork_isControllable_iff`: SISO structured networks.
* `Papers.arxiv_2012_09087.StructuredNetwork.isControllable_iff_associated`,
  `isSisoNetworkControllable_iff_associated`, `StructuredNetwork.isControllable_iff_hasFullRowRank`,
  `isSisoNetworkControllable_iff_hasFullRowRank`, `isSisoNetworkControllable_singleIntegrator_iff`,
  `hasFullRowRank_fromCols_of_interconnection`,
  `isStronglyStructurallyControllable_node_of_isSisoNetworkControllable`,
  `StructuredNetwork.isStronglyStructurallyControllable_node_of_isControllable`: associated-system
  equivalence, full-row-rank criteria, single-integrator reduction, and node-level necessity.

## Source correspondence

* Section III (, Problem 1, lines 311–376): `IsStronglyStructurallyControllable`,
  `StructuredNode`, `StructuredNetwork`, `WBlock`, `HBlock`, `blockA`, `blockB`, `blockC`,
  `blockDiagonal'_interconnection_mulVec`, `interconnection_mulVec_of_mem_patternClass`,
  `StructuredNetwork.IsControllable`.
* Section IV (Assumptions 7–8 , , Theorem 9 ,
  Propositions 10–11 , , line 696, Remark 12,
  Corollary 13 , lines 645–712):
  `SisoNode.toStructuredNode`, `sisoStructuredNetwork`, `IsSisoNetworkControllable`,
  `sisoStructuredNetwork_isControllable_iff`, `isControllable_of_associated`,
  `isControllable_iff_associated`, `isSisoNetworkControllable_iff_associated`,
  `isStronglyStructurallyControllable_iff_hasFullRowRank`, `isControllable_iff_hasFullRowRank`,
  `isSisoNetworkControllable_iff_hasFullRowRank`, `isSisoNetworkControllable_singleIntegrator_iff`,
  `isStronglyStructurallyControllable_iff_derivedSet`, `hasFullRowRank_fromCols_of_interconnection`,
  `isStronglyStructurallyControllable_node_of_isSisoNetworkControllable`,
  `StructuredNetwork.isStronglyStructurallyControllable_node_of_isControllable`.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2012_09087

/-! ### 1. Strong structural controllability of structured systems $(\mathcal{A}, \mathcal{B})$ -/

/-- Strong structural controllability of $(\mathcal{A}, \mathcal{B})$: every real realization pair
$(A, B) \in \mathcal{P}(\mathcal{A}) \times \mathcal{P}(\mathcal{B})$ is controllable. -/
def IsStronglyStructurallyControllable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (𝓐 : PatternMatrix n n) (𝓑 : PatternMatrix n m) : Prop :=
  ∀ A ∈ patternClass 𝓐, ∀ B ∈ patternClass 𝓑, Matrix.IsControllable A B

/-- Definitional equality for `IsStronglyStructurallyControllable`. -/
theorem isStronglyStructurallyControllable_def {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] (𝓐 : PatternMatrix n n) (𝓑 : PatternMatrix n m) :
    IsStronglyStructurallyControllable 𝓐 𝓑 =
      ∀ A ∈ patternClass 𝓐, ∀ B ∈ patternClass 𝓑, Matrix.IsControllable A B := rfl

/-- Logical equivalence unfolding `IsStronglyStructurallyControllable`. -/
lemma isStronglyStructurallyControllable_iff {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] {𝓐 : PatternMatrix n n} {𝓑 : PatternMatrix n m} :
    IsStronglyStructurallyControllable 𝓐 𝓑 ↔
      ∀ A ∈ patternClass 𝓐, ∀ B ∈ patternClass 𝓑, Matrix.IsControllable A B := Iff.rfl

section SubmatrixInvariance
variable {n m n' m' : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [Fintype n'] [DecidableEq n'] [Fintype m']

private lemma isControllable_of_submatrix (e₁ : n' ≃ n) (e₂ : m' ≃ m)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (h : Matrix.IsControllable (A.submatrix e₁ e₁) (B.submatrix e₁ e₂)) :
    Matrix.IsControllable A B := by
  rw [Matrix.isControllable_real_iff_pbh] at h ⊢
  refine fun lam v hv hAv hBv ↦ h lam (v ∘ e₁)
    (fun h0 ↦ hv (funext fun i ↦ by simpa using congr_fun h0 (e₁.symm i))) ?_ ?_
  · ext i'; have hi := congr_fun hAv (e₁ i')
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, Function.comp_apply, Pi.smul_apply] at hi ⊢
    rwa [e₁.sum_comp fun j ↦ (algebraMap ℝ ℂ) (A j (e₁ i')) * v j]
  · ext j'; have hj := congr_fun hBv (e₂ j')
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, Function.comp_apply, Pi.zero_apply] at hj ⊢
    rwa [e₁.sum_comp fun i ↦ (algebraMap ℝ ℂ) (B i (e₂ j')) * v i]

private lemma isStronglyStructurallyControllable_of_submatrix (e₁ : n' ≃ n) (e₂ : m' ≃ m)
    {𝓐 : PatternMatrix n n} {𝓑 : PatternMatrix n m}
    (h : IsStronglyStructurallyControllable (𝓐.submatrix e₁ e₁) (𝓑.submatrix e₁ e₂)) :
    IsStronglyStructurallyControllable 𝓐 𝓑 :=
  fun _ hA _ hB ↦ isControllable_of_submatrix e₁ e₂
    (h _ ((mem_patternClass_submatrix_iff e₁ e₁).mpr hA)
       _ ((mem_patternClass_submatrix_iff e₁ e₂).mpr hB))

/-- Simultaneous state/input reindexing via `Matrix.submatrix` preserves controllability. -/
@[simp, grind =] theorem isStronglyStructurallyControllable_submatrix_iff
    (e₁ : n' ≃ n) (e₂ : m' ≃ m) (𝓐 : PatternMatrix n n) (𝓑 : PatternMatrix n m) :
    IsStronglyStructurallyControllable (𝓐.submatrix e₁ e₁) (𝓑.submatrix e₁ e₂) ↔
      IsStronglyStructurallyControllable 𝓐 𝓑 :=
  ⟨isStronglyStructurallyControllable_of_submatrix e₁ e₂, fun h ↦
    isStronglyStructurallyControllable_of_submatrix e₁.symm e₂.symm (by simpa using h)⟩

/-- Simultaneous state/input reindexing via `Matrix.reindex` preserves controllability. -/
theorem isStronglyStructurallyControllable_reindex_iff
    (e₁ : n ≃ n') (e₂ : m ≃ m') (𝓐 : PatternMatrix n n) (𝓑 : PatternMatrix n m) :
    IsStronglyStructurallyControllable (𝓐.reindex e₁ e₁) (𝓑.reindex e₁ e₂) ↔
      IsStronglyStructurallyControllable 𝓐 𝓑 :=
  isStronglyStructurallyControllable_submatrix_iff e₁.symm e₂.symm 𝓐 𝓑

end SubmatrixInvariance

/-! ### 2. Full row rank and color-change characterizations of $(\mathcal{A}, \mathcal{B})$ -/

private lemma not_isControllable_of_vecMul_eq_smul {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {z : n → ℝ} {lam : ℝ} (hz : z ≠ 0) (hzA : z ᵥ* A = lam • z) (hzB : z ᵥ* B = 0) :
    ¬ Matrix.IsControllable A B := by
  rw [Matrix.isControllable_iff_isObservable_transpose_field,
    Matrix.isObservable_iff_forall_eq_zero]
  intro hobs
  have hAz : Aᵀ *ᵥ z = lam • z := by rwa [Matrix.mulVec_transpose]
  have hBz : Bᵀ *ᵥ z = 0 := by rwa [Matrix.mulVec_transpose]
  have hpow : ∀ k : ℕ, (Aᵀ ^ k) *ᵥ z = (lam ^ k) • z := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAz, smul_smul,
        mul_comm, pow_succ']
  exact hz (hobs z fun k ↦ by
    rw [← Matrix.mulVec_mulVec, hpow k, Matrix.mulVec_smul, hBz, smul_zero])

private lemma matches_one_of_ne_zero {e : PatternEntry} (he : e ≠ 0) : e.Matches (1 : ℝ) := by
  cases e <;> [exact absurd rfl he; exact one_ne_zero; exact PatternEntry.matches_qmark 1]

private lemma fromCols_mem_patternClassOver_iff {K p q₁ q₂ : Type*} [Zero K]
    {𝓜₁ : PatternMatrix p q₁} {𝓜₂ : PatternMatrix p q₂}
    {M₁ : Matrix p q₁ K} {M₂ : Matrix p q₂ K} :
    Matrix.fromCols M₁ M₂ ∈ patternClassOver K (Matrix.fromCols 𝓜₁ 𝓜₂) ↔
      M₁ ∈ patternClassOver K 𝓜₁ ∧ M₂ ∈ patternClassOver K 𝓜₂ := by
  simp only [mem_patternClassOver_iff, Sum.forall, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, forall_and]

private lemma exists_vecMul_eq_zero_of_not_hasFullRowRank {n m : Type*} [Fintype n]
    {𝓐 : PatternMatrix n n} {𝓑 : PatternMatrix n m}
    (hnot : ¬ HasFullRowRank (Matrix.fromCols 𝓐 𝓑)) :
    ∃ A ∈ patternClass 𝓐, ∃ B ∈ patternClass 𝓑, ∃ z : n → ℝ,
      z ≠ 0 ∧ z ᵥ* A = (0 : ℝ) • z ∧ z ᵥ* B = 0 := by
  rw [hasFullRowRank_iff_forall_vecMul_eq_zero] at hnot; push Not at hnot
  rcases hnot with ⟨M, hM, z, hz, hz0⟩
  have hblocks := mem_patternClass_fromCols_iff.mp hM
  rw [← Matrix.fromCols_toCols M, Matrix.vecMul_fromCols] at hz
  refine ⟨M.toCols₁, hblocks.1, M.toCols₂, hblocks.2, z, hz0, ?_,
    funext fun j ↦ by simpa using congr_fun hz (Sum.inr j)⟩
  rw [zero_smul]; exact funext fun j ↦ by simpa using congr_fun hz (Sum.inl j)

private lemma exists_vecMul_eq_one_smul_of_not_hasFullRowRank_diagModify
    {n m : Type*} [Fintype n] [DecidableEq n] [Finite m]
    {𝓐 : PatternMatrix n n} {𝓑 : PatternMatrix n m}
    (hnot : ¬ HasFullRowRank (Matrix.fromCols (diagModify 𝓐) 𝓑)) :
    ∃ A ∈ patternClass 𝓐, ∃ B ∈ patternClass 𝓑, ∃ z : n → ℝ,
      z ≠ 0 ∧ z ᵥ* A = (1 : ℝ) • z ∧ z ᵥ* B = 0 := by
  have : Fintype m := Fintype.ofFinite m
  let 𝓜 := Matrix.fromCols (diagModify 𝓐) 𝓑
  have hT_ne := mt (hasFullRowRank_iff_rowDerivedSet_eq_univ 𝓜).mpr hnot
  rw [Finset.eq_univ_iff_forall, not_forall] at hT_ne; obtain ⟨j₀, hj₀⟩ := hT_ne
  let T : Finset n := rowDerivedSet 𝓜
  let S : Finset n := Finset.univ.filter (· ∉ T)
  let z : n → ℝ := fun j ↦ if j ∈ T then 0 else 1
  have hz0 : z ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa [z, T, hj₀] using congr_fun h0 j₀)
  have hT_fix : rowColorStep 𝓜 T = T := by
    rw [show T = _ from rowDerivedSet_def 𝓜]; exact rowColorStep_rowDerivedSetFrom 𝓜 ∅
  obtain ⟨M, hM, hzM⟩ := exists_mem_patternClass_vecMul_indicator_eq_zero hT_fix
  have hB : M.toCols₂ ∈ patternClass 𝓑 := (mem_patternClass_fromCols_iff.mp hM).2
  have hzB : z ᵥ* M.toCols₂ = 0 := by
    rw [← Matrix.fromCols_toCols M, Matrix.vecMul_fromCols] at hzM
    exact funext fun k ↦ by simpa using congr_fun hzM (Sum.inr k)
  have hA_sum : ∀ i : n, (∑ j ∈ S, 𝓐 j i).Matches (z i) := fun i ↦ by
    have hdiag_sum : (∑ j ∈ S, diagModify 𝓐 j i).Matches (0 : ℝ) := by
      simpa [𝓜] using matches_zero_sum_of_rowColorStep_eq hT_fix (Sum.inl i)
    by_cases hiT : i ∈ T
    · have hEq : ∑ j ∈ S, 𝓐 j i = ∑ j ∈ S, diagModify 𝓐 j i :=
        Finset.sum_congr rfl fun j hj ↦
          (diagModify_apply_offDiag 𝓐 fun (hji : j = i) ↦
            (Finset.mem_filter.mp hj).2 (hji ▸ hiT)).symm
      simpa [z, hiT, hEq] using hdiag_sum
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩
      have hoff : ∑ j ∈ S.erase i, diagModify 𝓐 j i = ∑ j ∈ S.erase i, 𝓐 j i :=
        Finset.sum_congr rfl fun j hj ↦ diagModify_apply_offDiag 𝓐 (Finset.ne_of_mem_erase hj)
      let σ : PatternEntry := ∑ j ∈ S.erase i, 𝓐 j i
      have hne_star : diagModify 𝓐 i i + σ ≠ .star := by
        rw [← Finset.add_sum_erase S _ hiS, hoff] at hdiag_sum
        exact (PatternEntry.matches_zero_right _).mp hdiag_sum
      have hne_zero : 𝓐 i i + σ ≠ 0 := fun h0 ↦ by
        obtain ⟨hAii, hσ⟩ := PatternEntry.add_eq_zero_iff.mp h0
        exact hne_star (by rw [diagModify_apply_diag, ite_eq_left hAii, hσ, add_zero])
      have hm1 : (∑ j ∈ S, 𝓐 j i).Matches (1 : ℝ) := by
        rw [← Finset.add_sum_erase S _ hiS]; exact matches_one_of_ne_zero hne_zero
      simpa [z, hiT] using hm1
  choose gA hgA_match hgA_sum using fun i ↦
    (PatternEntry.matches_sum_iff S (fun j ↦ 𝓐 j i) (z i)).mpr (hA_sum i)
  let A : Matrix n n ℝ := Matrix.of fun j i ↦ if j ∈ T then canonicalMatrix ℝ 𝓐 j i else gA i j
  have hA : A ∈ patternClass 𝓐 := mem_patternClass_iff.mpr fun j i ↦ by
    dsimp only [A, Matrix.of_apply]; split_ifs with hjT
    · exact (mem_patternClass_iff.mp (canonicalMatrix_mem_patternClass 𝓐)) j i
    · exact hgA_match i j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjT⟩)
  have hzA : z ᵥ* A = (1 : ℝ) • z := funext fun i ↦ by
    simp only [Matrix.vecMul, dotProduct, one_smul, A, Matrix.of_apply]
    rw [← hgA_sum i, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hjT : j ∈ T <;> simp [z, hjT]
  exact ⟨A, hA, M.toCols₂, hB, z, hz0, hzA, hzB⟩

/-- Full-row-rank characterization of strong structural controllability: $(\mathcal{A},
\mathcal{B})$ is strongly structurally controllable if and only if both
$[\mathcal{A}\;\mathcal{B}]$ and $[\bar{\mathcal{A}}\;\mathcal{B}]$ have full row rank. -/
theorem isStronglyStructurallyControllable_iff_hasFullRowRank {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (𝓐 : PatternMatrix n n) (𝓑 : PatternMatrix n m) :
    IsStronglyStructurallyControllable 𝓐 𝓑 ↔
      HasFullRowRank (Matrix.fromCols 𝓐 𝓑) ∧
        HasFullRowRank (Matrix.fromCols (diagModify 𝓐) 𝓑) := by
  constructor
  · refine fun hctrl ↦ ⟨by_contra fun hnot ↦ ?_, by_contra fun hnot ↦ ?_⟩
    · obtain ⟨A, hA, B, hB, z, hz0, hzA, hzB⟩ := exists_vecMul_eq_zero_of_not_hasFullRowRank hnot
      exact not_isControllable_of_vecMul_eq_smul hz0 hzA hzB (hctrl A hA B hB)
    · obtain ⟨A, hA, B, hB, z, hz0, hzA, hzB⟩ :=
        exists_vecMul_eq_one_smul_of_not_hasFullRowRank_diagModify hnot
      exact not_isControllable_of_vecMul_eq_smul hz0 hzA hzB (hctrl A hA B hB)
  · rintro ⟨h1, h2⟩ A hA B hB; rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv hAv hBv
    let Aℂ := A.map (algebraMap ℝ ℂ); let Bℂ := B.map (algebraMap ℝ ℂ)
    have hAℂ := map_complex_mem_patternClassOver hA; have hBℂ := map_complex_mem_patternClassOver hB
    have hvA : v ᵥ* Aℂ = lam • v := by
      simpa [Aℂ, Matrix.transpose_map, Matrix.mulVec_transpose] using hAv
    have hvB : v ᵥ* Bℂ = 0 := by simpa [Bℂ, Matrix.transpose_map, Matrix.mulVec_transpose] using hBv
    by_cases hlam : lam = 0
    · rw [hlam, zero_smul] at hvA
      refine hv ((hasFullRowRank_iff_complex (Matrix.fromCols 𝓐 𝓑)).mp h1 _
        (fromCols_mem_patternClassOver_iff.mpr ⟨hAℂ, hBℂ⟩) ?_)
      change v ᵥ* Matrix.fromCols Aℂ Bℂ = 0 ᵥ* Matrix.fromCols Aℂ Bℂ
      rw [Matrix.zero_vecMul, Matrix.vecMul_fromCols, hvA, hvB]; ext (c | c) <;> rfl
    · have hvA' : v ᵥ* (Aℂ - lam • (1 : Matrix n n ℂ)) = 0 := by
        rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, hvA, sub_self]
      refine hv ((hasFullRowRank_iff_complex (Matrix.fromCols (diagModify 𝓐) 𝓑)).mp h2 _
        (fromCols_mem_patternClassOver_iff.mpr
          ⟨sub_smul_one_mem_patternClassOver_diagModify hAℂ hlam, hBℂ⟩) ?_)
      change v ᵥ* Matrix.fromCols (Aℂ - lam • (1 : Matrix n n ℂ)) Bℂ =
        0 ᵥ* Matrix.fromCols (Aℂ - lam • (1 : Matrix n n ℂ)) Bℂ
      rw [Matrix.zero_vecMul, Matrix.vecMul_fromCols, hvA', hvB]; ext (c | c) <;> rfl

/-- Graph-theoretic color-change characterization of `IsStronglyStructurallyControllable` on
`Fin`-indexed pattern matrices via `derivedSet`. -/
theorem isStronglyStructurallyControllable_iff_derivedSet {n m : ℕ}
    (𝓐 : PatternMatrix (Fin n) (Fin n)) (𝓑 : PatternMatrix (Fin n) (Fin m)) :
    IsStronglyStructurallyControllable 𝓐 𝓑 ↔
      derivedSet ((Matrix.fromCols 𝓐 𝓑).submatrix id finSumFinEquiv.symm) =
        Finset.univ.filter (fun v : Fin (max n (n + m)) ↦ v.1 < n) ∧
      derivedSet ((Matrix.fromCols (diagModify 𝓐) 𝓑).submatrix id finSumFinEquiv.symm) =
        Finset.univ.filter (fun v : Fin (max n (n + m)) ↦ v.1 < n) := by
  rw [isStronglyStructurallyControllable_iff_hasFullRowRank,
    ← hasFullRowRank_submatrix_iff (Equiv.refl (Fin n)) finSumFinEquiv.symm (Matrix.fromCols 𝓐 𝓑),
    ← hasFullRowRank_submatrix_iff (Equiv.refl (Fin n)) finSumFinEquiv.symm
      (Matrix.fromCols (diagModify 𝓐) 𝓑),
    hasFullRowRank_iff_derivedSet, hasFullRowRank_iff_derivedSet]; rfl

/-! ### 3. General multi-input multi-output structured networks -/

/-- A multi-input multi-output structured node system $(\mathcal{A}, \mathcal{B}, \mathcal{C})$. -/
@[ext] structure StructuredNode (n r p : Type*) where
  /-- State dynamics pattern matrix $\mathcal{A} \in \{0,\ast,?\}^{n \times n}$. -/
  A : PatternMatrix n n
  /-- Input pattern matrix $\mathcal{B} \in \{0,\ast,?\}^{n \times r}$. -/
  B : PatternMatrix n r
  /-- Output pattern matrix $\mathcal{C} \in \{0,\ast,?\}^{p \times n}$. -/
  C : PatternMatrix p n

/-- A structured network $(\mathcal{A}, \mathcal{B}, \mathcal{C}, \mathcal{W}, \mathcal{H})$
interconnecting `nodes` via coupling matrix `W` and external input matrix `H`. -/
@[ext] structure StructuredNetwork (ι m : Type*) (n r p : ι → Type*) where
  /-- Structured node system $(\mathcal{A}_k, \mathcal{B}_k, \mathcal{C}_k)$ at each node `k`. -/
  nodes : ∀ k : ι, StructuredNode (n k) (r k) (p k)
  /-- Interconnection pattern matrix $\mathcal{W}$ from stacked outputs to stacked inputs. -/
  W : PatternMatrix (Σ k, r k) (Σ k, p k)
  /-- External input pattern matrix $\mathcal{H}$ from external inputs `m` to stacked inputs. -/
  H : PatternMatrix (Σ k, r k) m

section NetworkBlocks
variable {ι m : Type*} {n r p : ι → Type*}

/-- Coupling block $\mathcal{W}_{kj} \in \{0,\ast,?\}^{r_k \times p_j}$ from node `j` to `k`. -/
def StructuredNetwork.WBlock (net : StructuredNetwork ι m n r p) (k j : ι) :
    PatternMatrix (r k) (p j) := Matrix.of fun a b ↦ net.W ⟨k, a⟩ ⟨j, b⟩
@[simp, grind =] lemma StructuredNetwork.WBlock_apply (net : StructuredNetwork ι m n r p)
    (k j : ι) (a : r k) (b : p j) : net.WBlock k j a b = net.W ⟨k, a⟩ ⟨j, b⟩ := rfl

/-- External control block $\mathcal{H}_k \in \{0,\ast,?\}^{r_k \times m}$ at node `k`. -/
def StructuredNetwork.HBlock (net : StructuredNetwork ι m n r p) (k : ι) : PatternMatrix (r k) m :=
  Matrix.of fun a l ↦ net.H ⟨k, a⟩ l
@[simp, grind =] lemma StructuredNetwork.HBlock_apply (net : StructuredNetwork ι m n r p)
    (k : ι) (a : r k) (l : m) : net.HBlock k a l = net.H ⟨k, a⟩ l := rfl
end NetworkBlocks

section NetworkBlockDiag
variable {ι m : Type*} [DecidableEq ι] {n r p : ι → Type*}

/-- Global block-diagonal state pattern matrix $\mathcal{A} = \mathrm{bdiag}(\mathcal{A}_k)$. -/
def StructuredNetwork.blockA (net : StructuredNetwork ι m n r p) :
    PatternMatrix (Σ k, n k) (Σ k, n k) := Matrix.blockDiagonal' fun k ↦ (net.nodes k).A
lemma StructuredNetwork.blockA_def (net : StructuredNetwork ι m n r p) :
    net.blockA = Matrix.blockDiagonal' (fun k ↦ (net.nodes k).A) := rfl

/-- Global block-diagonal input pattern matrix $\mathcal{B} = \mathrm{bdiag}(\mathcal{B}_k)$. -/
def StructuredNetwork.blockB (net : StructuredNetwork ι m n r p) :
    PatternMatrix (Σ k, n k) (Σ k, r k) := Matrix.blockDiagonal' fun k ↦ (net.nodes k).B
lemma StructuredNetwork.blockB_def (net : StructuredNetwork ι m n r p) :
    net.blockB = Matrix.blockDiagonal' (fun k ↦ (net.nodes k).B) := rfl

/-- Global block-diagonal output pattern matrix $\mathcal{C} = \mathrm{bdiag}(\mathcal{C}_k)$. -/
def StructuredNetwork.blockC (net : StructuredNetwork ι m n r p) :
    PatternMatrix (Σ k, p k) (Σ k, n k) := Matrix.blockDiagonal' fun k ↦ (net.nodes k).C
lemma StructuredNetwork.blockC_def (net : StructuredNetwork ι m n r p) :
    net.blockC = Matrix.blockDiagonal' (fun k ↦ (net.nodes k).C) := rfl

/-- Diagonal modification distributes nodewise across `StructuredNetwork.blockA`. -/
@[simp, grind =] theorem StructuredNetwork.diagModify_blockA [∀ k, DecidableEq (n k)]
    (net : StructuredNetwork ι m n r p) :
    diagModify net.blockA = Matrix.blockDiagonal' (fun k ↦ diagModify (net.nodes k).A) :=
  diagModify_blockDiagonal' fun k ↦ (net.nodes k).A

/-- `net.blockB` has unit-`star` columns iff each `(net.nodes k).B` has unit-`star` columns. -/
@[simp, grind =] theorem StructuredNetwork.hasUnitStarCols_blockB_iff
    (net : StructuredNetwork ι m n r p) :
    HasUnitStarCols net.blockB ↔ ∀ k, HasUnitStarCols (net.nodes k).B :=
  hasUnitStarCols_blockDiagonal'_iff fun k ↦ (net.nodes k).B

/-- `net.blockC` has unit-`star` rows iff each `(net.nodes k).C` has unit-`star` rows. -/
@[simp, grind =] theorem StructuredNetwork.hasUnitStarRows_blockC_iff
    (net : StructuredNetwork ι m n r p) :
    HasUnitStarRows net.blockC ↔ ∀ k, HasUnitStarRows (net.nodes k).C :=
  hasUnitStarRows_blockDiagonal'_iff fun k ↦ (net.nodes k).C
end NetworkBlockDiag

private lemma blockDiagonal'_mulVec_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    {X Y : ι → Type*} [∀ k, Fintype (Y k)] (M : ∀ k, Matrix (X k) (Y k) R)
    (z : (Σ k, Y k) → R) (k : ι) (i : X k) :
    (Matrix.blockDiagonal' M *ᵥ z) ⟨k, i⟩ = (M k *ᵥ fun b ↦ z ⟨k, b⟩) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single k]; · simp
  exact fun k' hk' ↦ Finset.sum_eq_zero fun b _ ↦ by
    rw [Matrix.blockDiagonal'_apply_ne M i b hk'.symm, zero_mul]

/-- Blockwise interconnection identity: for $A = \mathrm{bdiag}(A_k)$, $B = \mathrm{bdiag}(B_k)$,
and $C = \mathrm{bdiag}(C_k)$, the `k`-th node component of $(A + BWC)x + BHu$ equals
$A_k x_k + B_k \bigl(\sum_j W_{kj} C_j x_j + H_k u\bigr)$. -/
theorem blockDiagonal'_interconnection_mulVec {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    {n r p : ι → Type*} [∀ k, Fintype (n k)] [∀ k, Fintype (r k)] [∀ k, Fintype (p k)]
    (A_node : ∀ k, Matrix (n k) (n k) ℝ) (B_node : ∀ k, Matrix (n k) (r k) ℝ)
    (C_node : ∀ k, Matrix (p k) (n k) ℝ) (W : Matrix (Σ k, r k) (Σ k, p k) ℝ)
    (H : Matrix (Σ k, r k) m ℝ) (x : (Σ k, n k) → ℝ) (u : m → ℝ) (k : ι) (i : n k) :
    (((Matrix.blockDiagonal' A_node +
          Matrix.blockDiagonal' B_node * W * Matrix.blockDiagonal' C_node) *ᵥ x) +
        (Matrix.blockDiagonal' B_node * H) *ᵥ u) ⟨k, i⟩ =
      (A_node k *ᵥ (fun i' ↦ x ⟨k, i'⟩) + B_node k *ᵥ
        ((∑ j : ι, Matrix.of (fun a b ↦ W ⟨k, a⟩ ⟨j, b⟩) *ᵥ (C_node j *ᵥ fun i' ↦ x ⟨j, i'⟩)) +
          Matrix.of (fun a l ↦ H ⟨k, a⟩ l) *ᵥ u)) i := by
  have h1 := blockDiagonal'_mulVec_apply A_node x k i
  have hCx : Matrix.blockDiagonal' C_node *ᵥ x =
      fun ⟨j, b⟩ ↦ (C_node j *ᵥ fun i' ↦ x ⟨j, i'⟩) b :=
    funext fun ⟨j, b⟩ ↦ blockDiagonal'_mulVec_apply C_node x j b
  have h2 : ((Matrix.blockDiagonal' B_node * W * Matrix.blockDiagonal' C_node) *ᵥ x) ⟨k, i⟩ =
      (B_node k *ᵥ ∑ j : ι, Matrix.of (fun a b ↦ W ⟨k, a⟩ ⟨j, b⟩) *ᵥ
        (C_node j *ᵥ fun i' ↦ x ⟨j, i'⟩)) i := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec x, ← Matrix.mulVec_mulVec x, hCx,
      blockDiagonal'_mulVec_apply]
    have hW : (fun a ↦ (W *ᵥ fun ⟨j, b⟩ ↦ (C_node j *ᵥ fun i' ↦ x ⟨j, i'⟩) b) ⟨k, a⟩) =
        ∑ j : ι, Matrix.of (fun a b ↦ W ⟨k, a⟩ ⟨j, b⟩) *ᵥ (C_node j *ᵥ fun i' ↦ x ⟨j, i'⟩) := by
      ext a; rw [Fintype.sum_apply]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.of_apply]
    rw [hW]
  have h3 : ((Matrix.blockDiagonal' B_node * H) *ᵥ u) ⟨k, i⟩ =
      (B_node k *ᵥ (Matrix.of (fun a l ↦ H ⟨k, a⟩ l) *ᵥ u)) i := by
    rw [← Matrix.mulVec_mulVec u, blockDiagonal'_mulVec_apply]; rfl
  rw [Pi.add_apply, Matrix.add_mulVec, Pi.add_apply, h1, h2, h3,
    Pi.add_apply, Matrix.mulVec_add, Pi.add_apply, add_assoc]

/-- Pattern-class specialization of `blockDiagonal'_interconnection_mulVec` for realizations of a
`StructuredNetwork`. -/
theorem StructuredNetwork.interconnection_mulVec_of_mem_patternClass
    {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    {n r p : ι → Type*} [∀ k, Fintype (n k)] [∀ k, Fintype (r k)] [∀ k, Fintype (p k)]
    (net : StructuredNetwork ι m n r p)
    {A : Matrix (Σ k, n k) (Σ k, n k) ℝ} (hA : A ∈ patternClass net.blockA)
    {B : Matrix (Σ k, n k) (Σ k, r k) ℝ} (hB : B ∈ patternClass net.blockB)
    {C : Matrix (Σ k, p k) (Σ k, n k) ℝ} (hC : C ∈ patternClass net.blockC)
    (W : Matrix (Σ k, r k) (Σ k, p k) ℝ) (H : Matrix (Σ k, r k) m ℝ)
    (x : (Σ k, n k) → ℝ) (u : m → ℝ) (k : ι) (i : n k) :
    (((A + B * W * C) *ᵥ x) + (B * H) *ᵥ u) ⟨k, i⟩ =
      (Matrix.blockDiag' A k *ᵥ (fun i' ↦ x ⟨k, i'⟩) + Matrix.blockDiag' B k *ᵥ
        ((∑ j : ι, Matrix.of (fun a b ↦ W ⟨k, a⟩ ⟨j, b⟩) *ᵥ
            (Matrix.blockDiag' C j *ᵥ fun i' ↦ x ⟨j, i'⟩)) +
          Matrix.of (fun a l ↦ H ⟨k, a⟩ l) *ᵥ u)) i := by
  conv_lhs =>
    rw [eq_blockDiagonal'_of_mem_patternClass_blockDiagonal' hA,
      eq_blockDiagonal'_of_mem_patternClass_blockDiagonal' hB,
      eq_blockDiagonal'_of_mem_patternClass_blockDiagonal' hC]
  exact blockDiagonal'_interconnection_mulVec _ _ _ W H x u k i

section MimoControllability
variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
  {n r p : ι → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
  [∀ k, Fintype (r k)] [∀ k, Fintype (p k)]

/-- Strong structural controllability of a structured network
$(\mathcal{A}, \mathcal{B}, \mathcal{C}, \mathcal{W}, \mathcal{H})$: $(A + BWC, BH)$ is
controllable for all $(A, B, C, W, H)$ in the respective pattern classes. -/
def StructuredNetwork.IsControllable (net : StructuredNetwork ι m n r p) : Prop :=
  ∀ A ∈ patternClass net.blockA, ∀ B ∈ patternClass net.blockB,
    ∀ C ∈ patternClass net.blockC, ∀ W ∈ patternClass net.W, ∀ H ∈ patternClass net.H,
    Matrix.IsControllable (A + B * W * C) (B * H)

/-- Definitional equality for `StructuredNetwork.IsControllable`. -/
theorem StructuredNetwork.isControllable_def (net : StructuredNetwork ι m n r p) :
    net.IsControllable =
      ∀ A ∈ patternClass net.blockA, ∀ B ∈ patternClass net.blockB,
        ∀ C ∈ patternClass net.blockC, ∀ W ∈ patternClass net.W, ∀ H ∈ patternClass net.H,
        Matrix.IsControllable (A + B * W * C) (B * H) := rfl
end MimoControllability

/-! ### 4. Single-input single-output structured networks -/

/-- Embedding of `SisoNode n` as a `StructuredNode (Fin n) (Fin 1) (Fin 1)`. -/
def SisoNode.toStructuredNode {n : ℕ} (sys : SisoNode n) :
    StructuredNode (Fin n) (Fin 1) (Fin 1) := { A := sys.A, B := sys.B, C := sys.C }
@[simp, grind =] lemma SisoNode.toStructuredNode_A {n : ℕ} (sys : SisoNode n) :
    sys.toStructuredNode.A = sys.A := rfl
@[simp, grind =] lemma SisoNode.toStructuredNode_B {n : ℕ} (sys : SisoNode n) :
    sys.toStructuredNode.B = sys.B := rfl
@[simp, grind =] lemma SisoNode.toStructuredNode_C {n : ℕ} (sys : SisoNode n) :
    sys.toStructuredNode.C = sys.C := rfl

section SisoNetwork
variable {N m : ℕ} {n : Fin N → ℕ}

/-- The `StructuredNetwork` canonically associated to `N` SISO node systems, coupling matrix `𝓦`,
and external input matrix `𝓗`. -/
def sisoStructuredNetwork (nodes : ∀ k : Fin N, SisoNode (n k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    StructuredNetwork (Fin N) (Fin m) (fun k ↦ Fin (n k)) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) where
  nodes k := (nodes k).toStructuredNode
  W := 𝓦.submatrix Sigma.fst Sigma.fst
  H := 𝓗.submatrix Sigma.fst id
@[simp, grind =] lemma sisoStructuredNetwork_W_apply (nodes : ∀ k : Fin N, SisoNode (n k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m))
    (x y : Σ _ : Fin N, Fin 1) : (sisoStructuredNetwork nodes 𝓦 𝓗).W x y = 𝓦 x.1 y.1 := rfl
@[simp, grind =] lemma sisoStructuredNetwork_H_apply (nodes : ∀ k : Fin N, SisoNode (n k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m))
    (x : Σ _ : Fin N, Fin 1) (l : Fin m) : (sisoStructuredNetwork nodes 𝓦 𝓗).H x l = 𝓗 x.1 l := rfl
lemma sisoStructuredNetwork_WBlock_apply (nodes : ∀ k : Fin N, SisoNode (n k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m))
    (k j : Fin N) (a b : Fin 1) : (sisoStructuredNetwork nodes 𝓦 𝓗).WBlock k j a b = 𝓦 k j := rfl
lemma sisoStructuredNetwork_HBlock_apply (nodes : ∀ k : Fin N, SisoNode (n k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m))
    (k : Fin N) (a : Fin 1) (l : Fin m) :
    (sisoStructuredNetwork nodes 𝓦 𝓗).HBlock k a l = 𝓗 k l := rfl

/-- Strong structural controllability of a SISO structured network on `sisoBlockA nodes`,
`sisoBlockB nodes`, `sisoBlockC nodes`, `𝓦`, and `𝓗`. -/
def IsSisoNetworkControllable (nodes : ∀ k : Fin N, SisoNode (n k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) : Prop :=
  ∀ A ∈ patternClass (sisoBlockA nodes), ∀ B ∈ patternClass (sisoBlockB nodes),
    ∀ C ∈ patternClass (sisoBlockC nodes), ∀ W ∈ patternClass 𝓦, ∀ H ∈ patternClass 𝓗,
    Matrix.IsControllable (A + B * W * C) (B * H)

/-- Definitional equality for `IsSisoNetworkControllable`. -/
theorem isSisoNetworkControllable_def (nodes : ∀ k : Fin N, SisoNode (n k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable nodes 𝓦 𝓗 =
      ∀ A ∈ patternClass (sisoBlockA nodes), ∀ B ∈ patternClass (sisoBlockB nodes),
        ∀ C ∈ patternClass (sisoBlockC nodes), ∀ W ∈ patternClass 𝓦, ∀ H ∈ patternClass 𝓗,
        Matrix.IsControllable (A + B * W * C) (B * H) := rfl

private def sigmaFinOneEquiv : (Σ _ : Fin N, Fin 1) ≃ Fin N :=
  ⟨Sigma.fst, fun k ↦ ⟨k, 0⟩, fun ⟨_, i⟩ ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩

private lemma submatrix_mul_cancel {R p q s p' q' s' : Type*} [Semiring R] [Fintype q] [Fintype q']
    (f : p' → p) (e : q' ≃ q) (g : s' → s) (M : Matrix p q R) (N : Matrix q s R) :
    M.submatrix f e * N.submatrix e g = (M * N).submatrix f g := by
  ext i k; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact e.sum_comp fun j ↦ M (f i) j * N j (g k)

/-- Equivalence between `(sisoStructuredNetwork nodes 𝓦 𝓗).IsControllable` and
`IsSisoNetworkControllable nodes 𝓦 𝓗`. -/
theorem sisoStructuredNetwork_isControllable_iff (nodes : ∀ k : Fin N, SisoNode (n k))
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    (sisoStructuredNetwork nodes 𝓦 𝓗).IsControllable ↔ IsSisoNetworkControllable nodes 𝓦 𝓗 := by
  let net := sisoStructuredNetwork nodes 𝓦 𝓗
  let e : (Σ _ : Fin N, Fin 1) ≃ Fin N := sigmaFinOneEquiv
  have hB_eq : (sisoBlockB nodes).submatrix id e = net.blockB := by
    ext x ⟨k, i⟩; change net.blockB x ⟨k, 0⟩ = net.blockB x ⟨k, i⟩; rw [Fin.eq_zero i]
  have hC_eq : (sisoBlockC nodes).submatrix e id = net.blockC := by
    ext ⟨k, i⟩ x; change net.blockC ⟨k, 0⟩ x = net.blockC ⟨k, i⟩ x; rw [Fin.eq_zero i]
  have hW_sub : net.W.submatrix e.symm e.symm = 𝓦 := by ext; rfl
  have hH_sub : net.H.submatrix e.symm id = 𝓗 := by ext; rfl
  constructor
  · intro hctrl A hA B hB C hC W hW H hH
    have hB' : B.submatrix id e ∈ patternClass net.blockB :=
      hB_eq ▸ (mem_patternClass_submatrix_iff (Equiv.refl _) e).mpr hB
    have hC' : C.submatrix e id ∈ patternClass net.blockC :=
      hC_eq ▸ (mem_patternClass_submatrix_iff e (Equiv.refl _)).mpr hC
    have hBWC : B.submatrix id e * W.submatrix e e * C.submatrix e id = B * W * C := by
      rw [submatrix_mul_cancel id e e, submatrix_mul_cancel id e id]; rfl
    have hBH : B.submatrix id e * H.submatrix e id = B * H := by
      rw [submatrix_mul_cancel id e id]; rfl
    rw [← hBWC, ← hBH]
    exact hctrl A hA _ hB' _ hC' _ ((mem_patternClass_submatrix_iff e e).mpr hW)
      _ ((mem_patternClass_submatrix_iff e (Equiv.refl _)).mpr hH)
  · intro hctrl A hA B hB C hC W hW H hH
    have hW' : W.submatrix e.symm e.symm ∈ patternClass 𝓦 :=
      hW_sub ▸ (mem_patternClass_submatrix_iff e.symm e.symm).mpr hW
    have hH' : H.submatrix e.symm id ∈ patternClass 𝓗 :=
      hH_sub ▸ (mem_patternClass_submatrix_iff e.symm (Equiv.refl _)).mpr hH
    have hBWC : B.submatrix id e.symm * W.submatrix e.symm e.symm * C.submatrix e.symm id =
        B * W * C := by
      rw [submatrix_mul_cancel id e.symm e.symm, submatrix_mul_cancel id e.symm id]; rfl
    have hBH : B.submatrix id e.symm * H.submatrix e.symm id = B * H := by
      rw [submatrix_mul_cancel id e.symm id]; rfl
    rw [← hBWC, ← hBH]
    exact hctrl A hA _ ((mem_patternClass_submatrix_iff (Equiv.refl _) e.symm).mpr hB)
      _ ((mem_patternClass_submatrix_iff e.symm (Equiv.refl _)).mpr hC) _ hW' _ hH'

end SisoNetwork

/-! ### 5. Associated structured systems, algebraic criteria, and node-level necessity -/

private lemma interconnection_mem_patternClass {n r p m : Type*} [Fintype r] [Fintype p]
    {𝓐 : PatternMatrix n n} {𝓑 : PatternMatrix n r} {𝓒 : PatternMatrix p n}
    {𝓦 : PatternMatrix r p} {𝓗 : PatternMatrix r m}
    {A : Matrix n n ℝ} (hA : A ∈ patternClass 𝓐) {B : Matrix n r ℝ} (hB : B ∈ patternClass 𝓑)
    {C : Matrix p n ℝ} (hC : C ∈ patternClass 𝓒) {W : Matrix r p ℝ} (hW : W ∈ patternClass 𝓦)
    {H : Matrix r m ℝ} (hH : H ∈ patternClass 𝓗) :
    A + B * W * C ∈ patternClass (𝓐 + 𝓑 * 𝓦 * 𝓒) ∧ B * H ∈ patternClass (𝓑 * 𝓗) := by
  refine ⟨?_, patternClass_mul_subset 𝓑 𝓗 ⟨B, hB, H, hH, rfl⟩⟩
  rw [← patternClass_add]
  exact Set.add_mem_add hA (patternClass_mul_subset (𝓑 * 𝓦) 𝓒
    ⟨B * W, patternClass_mul_subset 𝓑 𝓦 ⟨B, hB, W, hW, rfl⟩, C, hC, rfl⟩)

private lemma forall_isControllable_interconnection_iff
    {n r p m : Type*} [Fintype n] [DecidableEq n] [Fintype r] [Fintype p] [Fintype m]
    {𝓐 : PatternMatrix n n} {𝓑 : PatternMatrix n r} {𝓒 : PatternMatrix p n}
    (h𝓑 : HasUnitStarCols 𝓑) (h𝓒 : HasUnitStarRows 𝓒)
    (𝓦 : PatternMatrix r p) (𝓗 : PatternMatrix r m) :
    (∀ A ∈ patternClass 𝓐, ∀ B ∈ patternClass 𝓑, ∀ C ∈ patternClass 𝓒,
        ∀ W ∈ patternClass 𝓦, ∀ H ∈ patternClass 𝓗,
        Matrix.IsControllable (A + B * W * C) (B * H)) ↔
      IsStronglyStructurallyControllable (𝓐 + 𝓑 * 𝓦 * 𝓒) (𝓑 * 𝓗) :=
  ⟨fun h _ hX _ hY ↦
    let ⟨A, hA, B, hB, C, hC, W, hW, H, hH, hXeq, hYeq⟩ :=
      exists_common_realization_of_unitStar h𝓑 h𝓒 hX hY
    hXeq ▸ hYeq ▸ h A hA B hB C hC W hW H hH,
   fun h _ hA _ hB _ hC _ hW _ hH ↦
    let ⟨hX, hY⟩ := interconnection_mem_patternClass hA hB hC hW hH; h _ hX _ hY⟩

section MimoCriteria
variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
  {n r p : ι → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
  [∀ k, Fintype (r k)] [∀ k, Fintype (p k)]

/-- Sufficiency without unit-`star` hypotheses: controllability of
$(\mathcal{A} + \mathcal{B}\mathcal{W}\mathcal{C}, \mathcal{B}\mathcal{H})$ implies controllability
of `net`. -/
theorem StructuredNetwork.isControllable_of_associated {net : StructuredNetwork ι m n r p}
    (h : IsStronglyStructurallyControllable
      (net.blockA + net.blockB * net.W * net.blockC) (net.blockB * net.H)) :
    net.IsControllable :=
  fun _ hA _ hB _ hC _ hW _ hH ↦
    let ⟨hX, hY⟩ := interconnection_mem_patternClass hA hB hC hW hH; h _ hX _ hY

/-- Equivalence between `net.IsControllable` and strong structural controllability of
$(\mathcal{A} + \mathcal{B}\mathcal{W}\mathcal{C}, \mathcal{B}\mathcal{H})$ when `net.blockB` has
unit-`star` columns and `net.blockC` has unit-`star` rows. -/
theorem StructuredNetwork.isControllable_iff_associated {net : StructuredNetwork ι m n r p}
    (hB : HasUnitStarCols net.blockB) (hC : HasUnitStarRows net.blockC) :
    net.IsControllable ↔ IsStronglyStructurallyControllable
      (net.blockA + net.blockB * net.W * net.blockC) (net.blockB * net.H) :=
  forall_isControllable_interconnection_iff hB hC net.W net.H

/-- Algebraic full-row-rank characterization of controllability for a structured network whose
input and output block pattern matrices satisfy unit-`star` conditions. -/
theorem StructuredNetwork.isControllable_iff_hasFullRowRank {net : StructuredNetwork ι m n r p}
    (hB : HasUnitStarCols net.blockB) (hC : HasUnitStarRows net.blockC) :
    net.IsControllable ↔
      HasFullRowRank
        (Matrix.fromCols (net.blockA + net.blockB * net.W * net.blockC) (net.blockB * net.H)) ∧
      HasFullRowRank
        (Matrix.fromCols (diagModify net.blockA + net.blockB * net.W * net.blockC)
          (net.blockB * net.H)) := by
  rw [net.isControllable_iff_associated hB hC,
    isStronglyStructurallyControllable_iff_hasFullRowRank, diagModify_add]

/-- General MIMO node-level necessity: if `net` is controllable, then every individual node system
`((net.nodes k).A, (net.nodes k).B)` is strongly structurally controllable. -/
theorem StructuredNetwork.isStronglyStructurallyControllable_node_of_isControllable
    {net : StructuredNetwork ι m n r p} (hctrl : net.IsControllable) (k : ι) :
    IsStronglyStructurallyControllable (net.nodes k).A (net.nodes k).B := by
  have hobstr : ∀ {A : Matrix (Σ l, n l) (Σ l, n l) ℝ} {B : Matrix (Σ l, n l) (Σ l, r l) ℝ}
      {z : (Σ l, n l) → ℝ} {lam : ℝ}, A ∈ patternClass net.blockA → B ∈ patternClass net.blockB →
      z ≠ 0 → z ᵥ* A = lam • z → z ᵥ* B = 0 → False := fun {A B z lam} hA hB hz0 hzA hzB ↦ by
    have hzX : z ᵥ* (A + B * canonicalMatrix ℝ net.W * canonicalMatrix ℝ net.blockC) = lam • z := by
      rw [Matrix.vecMul_add, Matrix.mul_assoc, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
        hzA, hzB, Matrix.zero_vecMul, Matrix.zero_vecMul, add_zero]
    have hzY : z ᵥ* (B * canonicalMatrix ℝ net.H) = 0 := by
      rw [← Matrix.vecMul_vecMul, hzB, Matrix.zero_vecMul]
    exact not_isControllable_of_vecMul_eq_smul hz0 hzX hzY
      (hctrl A hA B hB _ (canonicalMatrix_mem_patternClass _)
        _ (canonicalMatrix_mem_patternClass _) _ (canonicalMatrix_mem_patternClass _))
  have h1_blk : HasFullRowRank (Matrix.fromCols net.blockA net.blockB) := by_contra fun hnot ↦ by
    obtain ⟨A, hA, B, hB, z, hz0, hzA, hzB⟩ := exists_vecMul_eq_zero_of_not_hasFullRowRank hnot
    exact hobstr hA hB hz0 hzA hzB
  have h2_blk : HasFullRowRank (Matrix.fromCols (diagModify net.blockA) net.blockB) :=
    by_contra fun hnot ↦ by
      obtain ⟨A, hA, B, hB, z, hz0, hzA, hzB⟩ :=
        exists_vecMul_eq_one_smul_of_not_hasFullRowRank_diagModify hnot
      exact hobstr hA hB hz0 hzA hzB
  rw [net.diagModify_blockA] at h2_blk
  exact (isStronglyStructurallyControllable_iff_hasFullRowRank
    (net.nodes k).A (net.nodes k).B).mpr
      ⟨(hasFullRowRank_fromCols_blockDiagonal'_iff _ _).mp h1_blk k,
       (hasFullRowRank_fromCols_blockDiagonal'_iff _ _).mp h2_blk k⟩

end MimoCriteria

/-- For a single-$\ast$ SISO structured network, controllability is equivalent to strong structural
controllability of $(\mathcal{A} + \mathcal{B}\mathcal{W}\mathcal{C}, \mathcal{B}\mathcal{H})$. -/
theorem isSisoNetworkControllable_iff_associated {N m : ℕ} {n : Fin N → ℕ}
    {nodes : ∀ k : Fin N, SisoNode (n k)} (h : ∀ k, (nodes k).IsUnitStar)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable nodes 𝓦 𝓗 ↔ IsStronglyStructurallyControllable
      (sisoBlockA nodes + sisoBlockB nodes * 𝓦 * sisoBlockC nodes) (sisoBlockB nodes * 𝓗) :=
  forall_isControllable_interconnection_iff
    (hasUnitStarCols_sisoBlockB h) (hasUnitStarRows_sisoBlockC h) 𝓦 𝓗

/-- Algebraic full-row-rank characterization of controllability for a single-$\ast$ SISO structured
network via `sisoAugmentedMatrix`. -/
theorem isSisoNetworkControllable_iff_hasFullRowRank {N m : ℕ} {n : Fin N → ℕ}
    {nodes : ∀ k : Fin N, SisoNode (n k)} (h : ∀ k, (nodes k).IsUnitStar)
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable nodes 𝓦 𝓗 ↔
      HasFullRowRank (sisoAugmentedMatrix nodes 𝓦 𝓗) ∧
        HasFullRowRank (sisoAugmentedMatrix (fun k ↦ (nodes k).diagModify) 𝓦 𝓗) := by
  rw [isSisoNetworkControllable_iff_associated h,
    isStronglyStructurallyControllable_iff_hasFullRowRank, sisoAugmentedMatrix_diagModify]; rfl

/-- Single-integrator reduction: when every node is `standardNode .C2` ($\mathcal{A}_k = 0$,
$\mathcal{B}_k = \mathcal{C}_k = \ast$), SISO network controllability reduces to strong structural
controllability of $(\mathcal{W}, \mathcal{H})$. -/
theorem isSisoNetworkControllable_singleIntegrator_iff {N m : ℕ}
    (𝓦 : PatternMatrix (Fin N) (Fin N)) (𝓗 : PatternMatrix (Fin N) (Fin m)) :
    IsSisoNetworkControllable (fun _ : Fin N ↦ standardNode .C2) 𝓦 𝓗 ↔
      IsStronglyStructurallyControllable 𝓦 𝓗 := by
  let nodes : Fin N → SisoNode 1 := fun _ ↦ standardNode .C2
  let e := (sigmaFinOneEquiv (N := N)).symm
  rw [isSisoNetworkControllable_iff_associated (fun _ ↦ isUnitStar_standardNode .C2),
    ← isStronglyStructurallyControllable_submatrix_iff e (Equiv.refl (Fin m))]
  have hA : (sisoBlockA nodes).submatrix e e = 0 := by
    ext i j; obtain rfl | hij := eq_or_ne i j
    · exact Matrix.blockDiagonal'_apply_eq (fun k ↦ (nodes k).A) i 0 0
    · exact Matrix.blockDiagonal'_apply_ne (fun k ↦ (nodes k).A) 0 0 hij
  have hB : (sisoBlockB nodes).submatrix e id = 1 := by
    ext i j; obtain rfl | hij := eq_or_ne i j
    · rw [Matrix.one_apply_eq]; exact Matrix.blockDiagonal'_apply_eq (fun k ↦ (nodes k).B) i 0 0
    · rw [Matrix.one_apply_ne hij]
      exact Matrix.blockDiagonal'_apply_ne (fun k ↦ (nodes k).B) 0 0 hij
  have hC : (sisoBlockC nodes).submatrix id e = 1 := by
    ext i j; obtain rfl | hij := eq_or_ne i j
    · rw [Matrix.one_apply_eq]; exact Matrix.blockDiagonal'_apply_eq (fun k ↦ (nodes k).C) i 0 0
    · rw [Matrix.one_apply_ne hij]
      exact Matrix.blockDiagonal'_apply_ne (fun k ↦ (nodes k).C) 0 0 hij
  have hState : (sisoBlockA nodes + sisoBlockB nodes * 𝓦 * sisoBlockC nodes).submatrix e e = 𝓦 := by
    change (sisoBlockA nodes).submatrix e e +
      (sisoBlockB nodes * 𝓦 * sisoBlockC nodes).submatrix e e = 𝓦
    rw [hA, zero_add, ← submatrix_mul_cancel e (Equiv.refl _) e,
      ← submatrix_mul_cancel e (Equiv.refl _) (Equiv.refl _)]
    change (sisoBlockB nodes).submatrix e id * 𝓦 * (sisoBlockC nodes).submatrix id e = 𝓦
    rw [hB, hC, Matrix.one_mul, Matrix.mul_one]
  have hInput : (sisoBlockB nodes * 𝓗).submatrix e (Equiv.refl (Fin m)) = 𝓗 := by
    rw [← submatrix_mul_cancel e (Equiv.refl _) (Equiv.refl _) (sisoBlockB nodes) 𝓗]
    change (sisoBlockB nodes).submatrix e id * 𝓗 = 𝓗; rw [hB, Matrix.one_mul]
  rw [hState, hInput]

/-- Full row rank of $[\mathcal{A} + \mathcal{B}\mathcal{W}\mathcal{C}\;\;\mathcal{B}\mathcal{H}]$
implies full row rank of $[\mathcal{A}\;\;\mathcal{B}]$. -/
theorem hasFullRowRank_fromCols_of_interconnection
    {n r p m : Type*} [Fintype n] [Fintype r] [Fintype p]
    {𝓐 : PatternMatrix n n} {𝓑 : PatternMatrix n r} {𝓒 : PatternMatrix p n}
    {𝓦 : PatternMatrix r p} {𝓗 : PatternMatrix r m}
    (h : HasFullRowRank (Matrix.fromCols (𝓐 + 𝓑 * 𝓦 * 𝓒) (𝓑 * 𝓗))) :
    HasFullRowRank (Matrix.fromCols 𝓐 𝓑) := by
  rw [hasFullRowRank_iff_forall_vecMul_eq_zero] at h ⊢
  intro M hM z hz; have hblocks := mem_patternClass_fromCols_iff.mp hM
  rw [← Matrix.fromCols_toCols M, Matrix.vecMul_fromCols] at hz
  have hzA : z ᵥ* M.toCols₁ = 0 := funext fun j ↦ by simpa using congr_fun hz (Sum.inl j)
  have hzB : z ᵥ* M.toCols₂ = 0 := funext fun j ↦ by simpa using congr_fun hz (Sum.inr j)
  have ⟨hX, hY⟩ := interconnection_mem_patternClass hblocks.1 hblocks.2
    (canonicalMatrix_mem_patternClass 𝓒) (canonicalMatrix_mem_patternClass 𝓦)
    (canonicalMatrix_mem_patternClass 𝓗)
  refine h (Matrix.fromCols
      (M.toCols₁ + M.toCols₂ * canonicalMatrix ℝ 𝓦 * canonicalMatrix ℝ 𝓒)
      (M.toCols₂ * canonicalMatrix ℝ 𝓗))
    (fromCols_mem_patternClass_iff.mpr ⟨hX, hY⟩) z ?_
  rw [Matrix.vecMul_fromCols, Matrix.vecMul_add, Matrix.mul_assoc,
    ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    hzA, hzB, Matrix.zero_vecMul, Matrix.zero_vecMul, Matrix.zero_vecMul, add_zero]
  ext (c | c) <;> rfl

private lemma hasFullRowRank_fromCols_sisoBlock_iff {N : ℕ} {n : Fin N → ℕ}
    (nodes : ∀ k : Fin N, SisoNode (n k)) :
    HasFullRowRank (Matrix.fromCols (sisoBlockA nodes) (sisoBlockB nodes)) ↔
      ∀ k : Fin N, HasFullRowRank (Matrix.fromCols (nodes k).A (nodes k).B) := by
  let e_col : ((Σ k, Fin (n k)) ⊕ (Σ _ : Fin N, Fin 1)) ≃ ((Σ k, Fin (n k)) ⊕ Fin N) :=
    Equiv.sumCongr (Equiv.refl _) sigmaFinOneEquiv
  have hsub : (Matrix.fromCols (sisoBlockA nodes) (sisoBlockB nodes)).submatrix
      (Equiv.refl _) e_col =
      Matrix.fromCols (Matrix.blockDiagonal' fun k ↦ (nodes k).A)
        (Matrix.blockDiagonal' fun k ↦ (nodes k).B) := by
    ext x (y | ⟨k, i⟩); · rfl
    change (Matrix.blockDiagonal' fun k ↦ (nodes k).B) x ⟨k, 0⟩ =
      (Matrix.blockDiagonal' fun k ↦ (nodes k).B) x ⟨k, i⟩; rw [Fin.eq_zero i]
  rw [← hasFullRowRank_submatrix_iff (Equiv.refl _) e_col, hsub,
    hasFullRowRank_fromCols_blockDiagonal'_iff]

/-- Node-level necessity for single-$\ast$ SISO structured networks: if the network
$(\mathcal{A}, \mathcal{B}, \mathcal{C}, \mathcal{W}, \mathcal{H})$ is controllable, then every
individual node system $(\mathcal{A}_k, \mathcal{B}_k)$ is strongly structurally controllable. -/
theorem isStronglyStructurallyControllable_node_of_isSisoNetworkControllable
    {N m : ℕ} {n : Fin N → ℕ} {nodes : ∀ k : Fin N, SisoNode (n k)}
    (h : ∀ k, (nodes k).IsUnitStar)
    {𝓦 : PatternMatrix (Fin N) (Fin N)} {𝓗 : PatternMatrix (Fin N) (Fin m)}
    (hctrl : IsSisoNetworkControllable nodes 𝓦 𝓗) (k : Fin N) :
    IsStronglyStructurallyControllable (nodes k).A (nodes k).B := by
  obtain ⟨h1, h2⟩ := (isSisoNetworkControllable_iff_hasFullRowRank h 𝓦 𝓗).mp hctrl
  exact (isStronglyStructurallyControllable_iff_hasFullRowRank (nodes k).A (nodes k).B).mpr
    ⟨(hasFullRowRank_fromCols_sisoBlock_iff nodes).mp
        (hasFullRowRank_fromCols_of_interconnection h1) k,
     (hasFullRowRank_fromCols_sisoBlock_iff (fun j ↦ (nodes j).diagModify)).mp
        (hasFullRowRank_fromCols_of_interconnection h2) k⟩

/-- Non-vacuity witness: a heterogeneous $2$-node, $4$-state single-$\ast$ SISO structured network
coupling `standardNode .C1` and `standardNode .C4` in series is strongly structurally controllable,
whereas disconnecting the coupling destroys network controllability even though each node remains
controllable. -/
theorem exists_heterogeneous_sisoNetwork_controllable :
    let nodes : Fin 2 → SisoNode 2 := ![standardNode .C1, standardNode .C4]
    let 𝓦 : PatternMatrix (Fin 2) (Fin 2) := Matrix.of ![![0, 0], ![.star, 0]]
    let 𝓗 : PatternMatrix (Fin 2) (Fin 1) := Matrix.of ![![.star], ![0]]
    (∀ k, (nodes k).IsUnitStar) ∧ IsSisoNetworkControllable nodes 𝓦 𝓗 ∧
      (sisoStructuredNetwork nodes 𝓦 𝓗).IsControllable ∧ ¬ IsSisoNetworkControllable nodes 0 𝓗 := by
  have hunit : ∀ k : Fin 2, (![standardNode .C1, standardNode .C4] k).IsUnitStar := fun k ↦ by
    fin_cases k <;> [exact isUnitStar_standardNode .C1; exact isUnitStar_standardNode .C4]
  have hctrl : IsSisoNetworkControllable ![standardNode .C1, standardNode .C4]
      (Matrix.of ![![0, 0], ![.star, 0]]) (Matrix.of ![![.star], ![0]]) := by
    rw [isSisoNetworkControllable_iff_hasFullRowRank hunit,
      hasFullRowRank_iff_rowDerivedSet_eq_univ, hasFullRowRank_iff_rowDerivedSet_eq_univ]; decide
  refine ⟨hunit, hctrl, (sisoStructuredNetwork_isControllable_iff _ _ _).mpr hctrl, ?_⟩
  rw [isSisoNetworkControllable_iff_hasFullRowRank hunit,
    hasFullRowRank_iff_rowDerivedSet_eq_univ, hasFullRowRank_iff_rowDerivedSet_eq_univ]; decide

end Papers.arxiv_2012_09087
