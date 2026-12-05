/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xandru Mifsud, "λ–Core distance
   partitions", arXiv:2012.04020, https://arxiv.org/abs/2012.04020, DOI:
   https://doi.org/10.1016/j.laa.2020.12.012. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2012_04020.CoreDistance

/-!
# Equitable Partitions and Reconstruction of Core Distance Partitions

Equitable-partition spectral theory and $\mu$-CDP reconstruction from an equitable $\lambda$-CDP
for universal adjacency matrices of finite simple graphs:

1. **Constructible finite partitions**: equivalence between refinement `P ≤ Q` in `Finpartition s`
   and every block of `Q` being a disjoint union of a nonempty subcollection of blocks of `P`.
2. **Characteristic matrices and equitable divisors**: `partitionCharMatrix`,
   `charMatrix`, `cdpCharMatrix`, eigenvector lifting along equitable
   partitions, characteristic polynomial divisibility `B.charpoly ∣ U.charpoly`, and the
   multiplicity bridge `finrank (ker (B - μI)) = B.charpoly.roots.count μ` via
   `Matrix.symmetrizedEquitableQuotient`.
3. **Core-vertex inclusion, equality, and recursive CDP reconstruction**: active block indices
   `eqActiveBlocks` and recursive layer indices `eqLayerIndices`, inter-layer
   adjacency equitability when $\gamma_A \neq 0$, inclusion/equality with $\mu$-core vertices,
   layer-by-layer equality, and full $\mu$-CDP constructibility (`eqCVThm`).
4. **Concrete witness**: `pathGraph 3` at $\lambda = 0$ and $\mu = \sqrt{2}$ for $\mathbf{A}$.

## Main declarations

- **Constructible partitions**: `IsConstructibleFrom` (`_def`, `_iff`),
  `le_iff_forall_exists_biUnion`, `isConstructibleFrom_iff_le`.
- **Characteristic matrices & divisor theory**: `partitionCharMatrix` (`_def`, `_apply`,
  `_mulVec_apply`, `_mulVec_injective`), `mul_partitionCharMatrix_apply`,
  `partitionCharMatrix_mul_apply`,
  `mul_partitionCharMatrix_eq_iff_isEquitablePartition`,
  `mulVec_partitionCharMatrix_mulVec_of_mul_eq`,
  `charpoly_dvd_of_mul_partitionCharMatrix_eq`,
  `finrank_ker_sub_smul_eq_count_roots_of_equitable`,
  `eqActiveBlocks` (`_def`, `mem_eqActiveBlocks_iff`,
  `eqActiveBlocks_nonempty_of_mul_partitionCharMatrix_eq`), `eqLayerIndices` (`_zero`,
  `_succ`, `mem_eqLayerIndices_succ_iff`, `disjoint_eqLayerIndices_of_lt`),
  `partIndex` (`_def`, `_val`, `_surjective`), `charMatrix` (`_def`,
  `_apply`, `_eq_partitionCharMatrix`, `_mulVec_apply`, `_mulVec_injective`),
  `mul_finpartitionCharMatrix_eq_iff_isEquitablePartition`,
  `mul_finpartitionCharMatrix_eq_iff`.
- **$\lambda$-CDP reconstruction**: `cdpCharMatrix` (`_def`, `_apply`, `_mulVec_apply`,
  `_mulVec_injective`), `mul_cdpCharMatrix_eq_iff_isEquitablePartition`,
  `isCoreVertex_of_partitionCharMatrix_mulVec_eq`,
  `isCoreVertex_of_mul_partitionCharMatrix_eq`,
  `isCoreVertex_of_mul_cdpCharMatrix_eq`,
  `charpoly_dvd_univAdjMatrix_of_finpartition_eq`,
  `charpoly_dvd_univAdjMatrix_of_mul_partitionCharMatrix_eq`,
  `charpoly_dvd_univAdjMatrix_of_mul_cdpCharMatrix_eq`,
  `isRoot_univAdjMatrix_of_mul_cdpCharMatrix_eq`, `eqCVThm_subset`,
  `eqCVThm_subset_finset`, `map_cdpCharMatrix_ker_eq_univEigenspace`,
  `eqCVThm_eq_coreVertices`, `card_neighborFinset_inter_cdpLayerFinset_eq`,
  `exists_adj_cdpLayerFinset_of_exists_adj`, `eqCVThm_layer_eq`,
  `eqCVThm_eqLayerIndices_empty_of_gt`,
  `eqCVThm_eqLayerIndices_nonempty_of_le`,
  `eqCVThm_cdpLayerFinset_eq_biUnion`, `eqCVThm_reconstruct`,
  `eqCVThm`.
- **Concrete witness**: `pathGraphThreeDivisor`,
  `mul_cdpCharMatrix_pathGraph_three`, `charpoly_divisor_pathGraph_three`,
  `charpoly_univAdjMatrix_pathGraph_three`,
  `eqCVThm_witness_pathGraph_three`.

## Source correspondence

Corresponds to `main.tex`, Section 2.2 (`Relating the Core
Distance Partitions of Two Distinct Eigenvalues`, lines 169–209):
- Problem `\label{constProb}`: `IsConstructibleFrom`,
  `le_iff_forall_exists_biUnion`, `isConstructibleFrom_iff_le`.
- Characteristic/divisor matrices: `partitionCharMatrix`, `charMatrix`,
  `cdpCharMatrix`, `mul_partitionCharMatrix_eq_iff_isEquitablePartition`,
  `mul_finpartitionCharMatrix_eq_iff`.
- Remark `\label{eqVectRemark}`: `mulVec_partitionCharMatrix_mulVec_of_mul_eq`,
  `isCoreVertex_of_partitionCharMatrix_mulVec_eq`,
  `isCoreVertex_of_mul_partitionCharMatrix_eq`.
- Theorem `\label{charPolynDiv}`: `charpoly_dvd_of_mul_partitionCharMatrix_eq`,
  `charpoly_dvd_univAdjMatrix_of_finpartition_eq`,
  `charpoly_dvd_univAdjMatrix_of_mul_partitionCharMatrix_eq`,
  `charpoly_dvd_univAdjMatrix_of_mul_cdpCharMatrix_eq`.
- Remark `\label{eqCVThmRemark}` and Theorem `\label{eqCVThm}`: `eqActiveBlocks`,
  `eqLayerIndices`, `eqCVThm_subset`, `eqCVThm_subset_finset`,
  `eqCVThm_eq_coreVertices`, `eqCVThm_layer_eq`,
  `eqCVThm_reconstruct`, `eqCVThm`.

## Formalization Notes

None. (The hypothesis `γA ≠ 0` in `eqCVThm_reconstruct` and `eqCVThm` is
the paper's standing assumption from Section 1.1.)
-/

@[expose] public section

namespace Papers.arxiv_2012_04020

open SimpleGraph Matrix Finpartition

open scoped Matrix Polynomial

/-! ### 1. Constructible Finite Partitions -/


section Constructible

variable {V : Type*} [DecidableEq V] {s : Finset V}

/-- A finite partition `Q` of `s` is **constructible from** `P` when every block of `Q` is a
disjoint union of a nonempty subcollection of blocks of `P`. -/
def IsConstructibleFrom (Q P : Finpartition s) : Prop :=
  ∀ q ∈ Q.parts,
    ∃ S ⊆ P.parts, S.Nonempty ∧ (S : Set (Finset V)).PairwiseDisjoint id ∧ q = S.biUnion id

/-- Definitional expansion of `IsConstructibleFrom`. -/
theorem isConstructibleFrom_def (Q P : Finpartition s) :
    (IsConstructibleFrom Q) P ↔
      ∀ q ∈ Q.parts,
        ∃ S ⊆ P.parts, S.Nonempty ∧ (S : Set (Finset V)).PairwiseDisjoint id ∧ q = S.biUnion id :=
  Iff.rfl

/-- Characterization of `IsConstructibleFrom`. -/
@[simp, grind =]
theorem isConstructibleFrom_iff (Q P : Finpartition s) :
    (IsConstructibleFrom Q) P ↔
      ∀ q ∈ Q.parts,
        ∃ S ⊆ P.parts, S.Nonempty ∧ (S : Set (Finset V)).PairwiseDisjoint id ∧ q = S.biUnion id :=
  Iff.rfl

/-- Refinement `P ≤ Q` in `Finpartition s` is equivalent to every block of `Q` being a union of a
nonempty subcollection of blocks of `P`. -/
theorem le_iff_forall_exists_biUnion {P Q : Finpartition s} :
    P ≤ Q ↔ ∀ q ∈ Q.parts, ∃ S ⊆ P.parts, S.Nonempty ∧ q = S.biUnion id := by
  constructor
  · intro hPQ q hq
    refine ⟨P.parts.filter (· ⊆ q), Finset.filter_subset _ _, ?_, ?_⟩
    · obtain ⟨p, hp, hpq⟩ := Finpartition.exists_le_of_le hPQ hq
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpq⟩⟩
    · refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.biUnion_subset.mpr fun p hp ↦ ?_)
      · obtain ⟨p, hp, hxp⟩ := P.exists_mem (Q.le hq hx)
        obtain ⟨q', hq', hpq'⟩ := hPQ hp
        obtain rfl := Q.eq_of_mem_parts hq' hq (hpq' hxp) hx
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpq'⟩, hxp⟩
      · exact (Finset.mem_filter.mp hp).2
  · intro h p hp
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hp
    obtain ⟨q, hq, hxq⟩ := Q.exists_mem (P.le hp hx)
    obtain ⟨S, hSP, -, rfl⟩ := h q hq
    obtain ⟨p', hp'S, hxp'⟩ := Finset.mem_biUnion.mp hxq
    obtain rfl := P.eq_of_mem_parts hp (hSP hp'S) hx hxp'
    exact ⟨S.biUnion id, hq, Finset.subset_biUnion_of_mem id hp'S⟩

/-- `Q` is constructible from `P` if and only if `P ≤ Q` in `Finpartition s`. -/
theorem isConstructibleFrom_iff_le {Q P : Finpartition s} :
    (IsConstructibleFrom Q) P ↔ P ≤ Q := by
  rw [isConstructibleFrom_iff, le_iff_forall_exists_biUnion]
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · obtain ⟨S, h1, h2, -, h3⟩ := h q hq; exact ⟨S, h1, h2, h3⟩
  · obtain ⟨S, h1, h2, h3⟩ := h q hq; exact ⟨S, h1, h2, P.disjoint.subset h1, h3⟩

end Constructible


/-! ### 2. Characteristic Matrices, Equitable Divisors, and Multiplicity Bridge -/


section PartitionCharMatrix

variable {V ι : Type*}

/-- Characteristic matrix `C : Matrix V ι ℝ` of a partition map `π : V → ι`, with entry `1` at
`(v, π v)` and `0` elsewhere. -/
def partitionCharMatrix [DecidableEq ι] (π : V → ι) : Matrix V ι ℝ :=
  Matrix.of fun v i ↦ if π v = i then 1 else 0

/-- Definitional expansion of `partitionCharMatrix`. -/
theorem partitionCharMatrix_def [DecidableEq ι] (π : V → ι) :
    partitionCharMatrix π = Matrix.of fun v i ↦ if π v = i then 1 else 0 := rfl

/-- Entrywise evaluation of `partitionCharMatrix`. -/
@[simp, grind =]
theorem partitionCharMatrix_apply [DecidableEq ι] (π : V → ι) (v : V) (i : ι) :
    partitionCharMatrix π v i = if π v = i then 1 else 0 := rfl

/-- Multiplying `partitionCharMatrix π` by a block vector `x : ι → ℝ` lifts `x` along
`π`: `(partitionCharMatrix π *ᵥ x) v = x (π v)`. -/
@[simp, grind =]
theorem partitionCharMatrix_mulVec_apply [Fintype ι] [DecidableEq ι] (π : V → ι)
    (x : ι → ℝ) (v : V) :
    (partitionCharMatrix π *ᵥ x) v = x (π v) := by
  simp [Matrix.mulVec, dotProduct]

/-- When `π : V → ι` is surjective, the lifting map `x ↦ partitionCharMatrix π *ᵥ x` is
injective. -/
theorem partitionCharMatrix_mulVec_injective [Fintype ι] [DecidableEq ι] {π : V → ι}
    (hπ : Function.Surjective π) :
    Function.Injective (fun x : ι → ℝ ↦ partitionCharMatrix π *ᵥ x) := by
  intro x y hxy
  ext i
  obtain ⟨v, rfl⟩ := hπ i
  simpa using congrFun hxy v

/-- Entrywise evaluation of `U * partitionCharMatrix π` as a fiber sum over `{w | π w = j}`.
-/
theorem mul_partitionCharMatrix_apply [Fintype V] [DecidableEq ι]
    (U : Matrix V V ℝ) (π : V → ι) (v : V) (j : ι) :
    (U * partitionCharMatrix π) v j =
      ∑ w ∈ Finset.univ.filter (fun w ↦ π w = j), U v w := by
  simp [Matrix.mul_apply, Finset.sum_filter]

/-- Entrywise evaluation of `partitionCharMatrix π * B`. -/
@[simp, grind =]
theorem partitionCharMatrix_mul_apply [Fintype ι] [DecidableEq ι]
    (π : V → ι) (B : Matrix ι ι ℝ) (v : V) (j : ι) :
    (partitionCharMatrix π * B) v j = B (π v) j := by
  simp [Matrix.mul_apply]

/-- The matrix intertwining equation `U * partitionCharMatrix π = partitionCharMatrix π * B` holds
if and only if `π` is an equitable partition of `U` with quotient matrix `B`. -/
theorem mul_partitionCharMatrix_eq_iff_isEquitablePartition [Fintype V] [Fintype ι] [DecidableEq ι]
    (π : V → ι) (B : Matrix ι ι ℝ) (U : Matrix V V ℝ) :
    U * partitionCharMatrix π = partitionCharMatrix π * B ↔ Matrix.IsEquitablePartition π B U := by
  rw [isEquitablePartition_iff]
  refine ⟨fun h v j ↦ ?_, fun h ↦ Matrix.ext fun v j ↦ ?_⟩
  · have hvj := congrFun (congrFun h v) j
    rwa [mul_partitionCharMatrix_apply, partitionCharMatrix_mul_apply] at hvj
  · rw [mul_partitionCharMatrix_apply, partitionCharMatrix_mul_apply]
    exact h v j

/-- If `U * partitionCharMatrix π = partitionCharMatrix π * B` and `B *ᵥ x = μ • x`, then
`partitionCharMatrix π *ᵥ x` is a `μ`-eigenvector of `U`. -/
theorem mulVec_partitionCharMatrix_mulVec_of_mul_eq [Fintype V] [Fintype ι] [DecidableEq ι]
    {U : Matrix V V ℝ} {π : V → ι} {B : Matrix ι ι ℝ}
    (hUC : U * partitionCharMatrix π = partitionCharMatrix π * B)
    {x : ι → ℝ} {μ : ℝ} (hx : B *ᵥ x = μ • x) :
    U *ᵥ (partitionCharMatrix π *ᵥ x) = μ • (partitionCharMatrix π *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, hUC, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]

/-- If `π : V → ι` is surjective and `U * partitionCharMatrix π = partitionCharMatrix π * B`, then
`B.charpoly ∣ U.charpoly`. -/
theorem charpoly_dvd_of_mul_partitionCharMatrix_eq [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {π : V → ι} (hπ : Function.Surjective π)
    {B : Matrix ι ι ℝ} {U : Matrix V V ℝ}
    (hUC : U * partitionCharMatrix π = partitionCharMatrix π * B) :
    B.charpoly ∣ U.charpoly :=
  ((mul_partitionCharMatrix_eq_iff_isEquitablePartition π B U).mp hUC).charpoly_dvd hπ

/-- **Multiplicity bridge for divisor matrices**: when `π : V → ι` is surjective, `U` is Hermitian,
and `U * partitionCharMatrix π = partitionCharMatrix π * B`, the geometric `μ`-eigenspace dimension
of `B` equals the multiplicity of `μ` as a root of `B.charpoly`. -/
theorem finrank_ker_sub_smul_eq_count_roots_of_equitable
    [Fintype V] [Fintype ι] [DecidableEq ι] {π : V → ι} (hπ : Function.Surjective π)
    {U : Matrix V V ℝ} (hU : U.IsHermitian) {B : Matrix ι ι ℝ}
    (hUC : U * partitionCharMatrix π = partitionCharMatrix π * B) (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (B.toLin' - μ • LinearMap.id)) =
      B.charpoly.roots.count μ := by
  have hEq := (mul_partitionCharMatrix_eq_iff_isEquitablePartition π B U).mp hUC
  let S : Matrix ι ι ℝ := symmetrizedEquitableQuotient π B
  let d : ι → ℝ := fun a ↦ Real.sqrt ((Finset.univ.filter (fun v : V ↦ π v = a)).card : ℝ)
  have hd_pos : ∀ a : ι, 0 < d a := fun a ↦ let ⟨v, hv⟩ := hπ a
    Real.sqrt_pos.mpr <| Nat.cast_pos.mpr <|
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x a ↦ d a * x a, invFun := fun y a ↦ (d a)⁻¹ * y a
      map_add' := fun x y ↦ funext fun a ↦ mul_add (d a) (x a) (y a)
      map_smul' := fun c x ↦ funext fun a ↦ by simp [mul_left_comm]
      left_inv := fun x ↦ funext fun a ↦ by simp only [inv_mul_cancel_left₀ (hd_pos a).ne']
      right_inv := fun y ↦ funext fun a ↦ by simp only [mul_inv_cancel_left₀ (hd_pos a).ne'] }
  have hconj : ∀ x : ι → ℝ, S *ᵥ (e x) = e (B *ᵥ x) := fun x ↦ by
    ext a
    have he : ∀ (y : ι → ℝ) (c : ι), e y c = d c * y c := fun _ _ ↦ rfl
    simp only [he, Matrix.mulVec, dotProduct, S, symmetrizedEquitableQuotient_apply, d]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb0 : Real.sqrt ((Finset.univ.filter (fun v : V ↦ π v = b)).card : ℝ) ≠ 0 :=
      (hd_pos b).ne'
    field_simp [hb0]
  have hker : ∀ (M : Matrix ι ι ℝ) (x : ι → ℝ),
      x ∈ LinearMap.ker (M.toLin' - μ • LinearMap.id) ↔ M *ᵥ x = μ • x := fun M x ↦ by
    simp [LinearMap.mem_ker, sub_eq_zero]
  let kerEquiv : LinearMap.ker (B.toLin' - μ • LinearMap.id) ≃ₗ[ℝ]
      LinearMap.ker (S.toLin' - μ • LinearMap.id) :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨e x, (hker S _).mpr (by rw [hconj, (hker B x).mp hx, e.map_smul])⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, (hker B _).mpr <| e.injective <| by
        rw [← hconj, e.apply_symm_apply, (hker S y).mp hy, e.map_smul, e.apply_symm_apply]⟩
      map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
      map_smul' := fun c _ ↦ Subtype.ext (e.map_smul c _)
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
  rw [kerEquiv.finrank_eq,
    finrank_ker_sub_smul_eq_count_roots (hEq.isHermitian_symmetrizedEquitableQuotient hU) μ,
    charpoly_symmetrizedEquitableQuotient hπ B]

end PartitionCharMatrix

section ActiveBlocksAndLayers

/-- The finset `X_B` of block indices supporting at least one nonzero entry of a `μ`-eigenvector
of `B`. -/
noncomputable def eqActiveBlocks {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (μ : ℝ) :
    Finset ι := by
  classical exact Finset.univ.filter fun i ↦ ∃ b : ι → ℝ, B *ᵥ b = μ • b ∧ b i ≠ 0

/-- Definitional expansion of `eqActiveBlocks`. -/
theorem eqActiveBlocks_def {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (μ : ℝ) :
    eqActiveBlocks B μ =
      @Finset.filter ι (fun i ↦ ∃ b : ι → ℝ, B *ᵥ b = μ • b ∧ b i ≠ 0)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization of `eqActiveBlocks`. -/
@[simp, grind =]
theorem mem_eqActiveBlocks_iff {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (μ : ℝ) (i : ι) :
    i ∈ eqActiveBlocks B μ ↔ ∃ b : ι → ℝ, B *ᵥ b = μ • b ∧ b i ≠ 0 := by
  classical simp [eqActiveBlocks_def]

/-- When `π : V → Fin k` is surjective, `U` is Hermitian, `U * partitionCharMatrix π =
partitionCharMatrix π * B`, and `μ` is a root of `B.charpoly`, `eqActiveBlocks B μ` is nonempty.
-/
theorem eqActiveBlocks_nonempty_of_mul_partitionCharMatrix_eq {V : Type*} {k : ℕ}
    [Fintype V] {π : V → Fin k} (hπ : Function.Surjective π)
    {U : Matrix V V ℝ} (hU : U.IsHermitian) {B : Matrix (Fin k) (Fin k) ℝ}
    (hUC : U * partitionCharMatrix π = partitionCharMatrix π * B)
    {μ : ℝ} (hμ : B.charpoly.IsRoot μ) :
    (eqActiveBlocks B μ).Nonempty := by
  have hpos : 0 < B.charpoly.roots.count μ :=
    Multiset.count_pos.mpr ((Polynomial.mem_roots (Matrix.charpoly_monic B).ne_zero).mpr hμ)
  rw [← finrank_ker_sub_smul_eq_count_roots_of_equitable hπ hU hUC μ,
    Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff] at hpos
  obtain ⟨b, hbker, hb0⟩ := hpos
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb0
  exact ⟨i, (mem_eqActiveBlocks_iff B μ i).mpr
    ⟨b, by simpa [LinearMap.mem_ker, sub_eq_zero] using hbker, hi⟩⟩

private lemma eqLayerIndices_snd {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) (d : ℕ) :
    (Nat.rec (motive := fun _ ↦ Finset (Fin k) × Finset (Fin k))
      (eqActiveBlocks B μ, eqActiveBlocks B μ)
      (fun _ prev ↦
        let step := (Finset.univ.filter fun i : Fin k ↦
          ∃ j ∈ prev.1, (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) \ prev.2
        (step, prev.2 ∪ step))
      d).2 =
      Finset.biUnion (Finset.range (d + 1)) (fun m ↦
        (Nat.rec (motive := fun _ ↦ Finset (Fin k) × Finset (Fin k))
          (eqActiveBlocks B μ, eqActiveBlocks B μ)
          (fun _ prev ↦
            let step := (Finset.univ.filter fun i : Fin k ↦
              ∃ j ∈ prev.1, (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) \ prev.2
            (step, prev.2 ∪ step))
          m).1) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm, ← ih]

/-- Recursive index sets `X_B^d` reconstructing the distance layers of a second eigenvalue `μ`
from the equitable divisor matrix `B` of a `λ`-CDP. -/
noncomputable def eqLayerIndices {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) (d : ℕ) :
    Finset (Fin k) :=
  (Nat.rec (motive := fun _ ↦ Finset (Fin k) × Finset (Fin k))
    (eqActiveBlocks B μ, eqActiveBlocks B μ)
    (fun _ prev ↦
      let step := (Finset.univ.filter fun i : Fin k ↦
        ∃ j ∈ prev.1, (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) \ prev.2
      (step, prev.2 ∪ step))
    d).1

/-- Base case `d = 0` of `eqLayerIndices`. -/
@[simp, grind =]
theorem eqLayerIndices_zero {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) :
    eqLayerIndices B μ 0 = eqActiveBlocks B μ := rfl

/-- Inductive step `d + 1` of `eqLayerIndices`. -/
theorem eqLayerIndices_succ {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) (d : ℕ) :
    eqLayerIndices B μ (d + 1) =
      (Finset.univ.filter fun i : Fin k ↦
        ∃ j ∈ eqLayerIndices B μ d, (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) \
        Finset.biUnion (Finset.range (d + 1)) (eqLayerIndices B μ) := by
  change (Finset.univ.filter fun i : Fin k ↦
    ∃ j ∈ eqLayerIndices B μ d, (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) \ _ = _
  rw [eqLayerIndices_snd]; rfl

/-- Membership characterization of `eqLayerIndices` at `d + 1`. -/
@[simp, grind =]
theorem mem_eqLayerIndices_succ_iff {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ)
    (d : ℕ) (i : Fin k) :
    i ∈ eqLayerIndices B μ (d + 1) ↔
      (∃ j ∈ eqLayerIndices B μ d, (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) ∧
        ∀ m ≤ d, i ∉ eqLayerIndices B μ m := by
  rw [eqLayerIndices_succ, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_biUnion]; simp

/-- Distinct layers `eqLayerIndices B μ m` and `eqLayerIndices B μ d` (`m < d`) are disjoint. -/
theorem disjoint_eqLayerIndices_of_lt {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ)
    {m d : ℕ} (hmd : m < d) :
    Disjoint (eqLayerIndices B μ m) (eqLayerIndices B μ d) := by
  rw [Finset.disjoint_left]
  intro i him hid
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact ((mem_eqLayerIndices_succ_iff B μ d' i).mp hid).2 m (Nat.lt_succ_iff.mp hmd) him

end ActiveBlocksAndLayers


/-! ### 3. `Finpartition` Characteristic Matrix and Divisor Equitability -/


section CharMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical map sending each vertex `v : V` to the block of `P` containing `v`. -/
def partIndex (P : Finpartition (Finset.univ : Finset V)) (v : V) : P.parts :=
  ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩

/-- Definitional expansion of `partIndex`. -/
theorem partIndex_def (P : Finpartition (Finset.univ : Finset V)) (v : V) :
    (partIndex P) v = ⟨P.part v, P.part_mem.mpr (Finset.mem_univ v)⟩ := rfl

/-- Underlying finset block of `P.partIndex v`. -/
@[simp, grind =]
theorem partIndex_val (P : Finpartition (Finset.univ : Finset V)) (v : V) :
    ((partIndex P) v).1 = P.part v := rfl

/-- `P.partIndex` is surjective onto `P.parts`. -/
theorem partIndex_surjective (P : Finpartition (Finset.univ : Finset V)) :
    Function.Surjective (partIndex P) := fun p ↦
  let ⟨v, hv⟩ := P.nonempty_of_mem_parts p.2
  ⟨v, Subtype.ext (P.part_eq_of_mem p.2 hv)⟩

/-- Characteristic matrix `C : Matrix V P.parts ℝ` of `P`, with entry `1` at `(v, p)` when
`v ∈ p.1` and `0` otherwise. -/
def charMatrix (P : Finpartition (Finset.univ : Finset V)) : Matrix V P.parts ℝ :=
  Matrix.of fun v p ↦ if v ∈ p.1 then 1 else 0

/-- Definitional expansion of `charMatrix`. -/
theorem charMatrix_def (P : Finpartition (Finset.univ : Finset V)) :
    (charMatrix P) = Matrix.of fun v p ↦ if v ∈ p.1 then 1 else 0 := rfl

/-- Entrywise evaluation of `charMatrix`. -/
@[simp, grind =]
theorem charMatrix_apply (P : Finpartition (Finset.univ : Finset V)) (v : V) (p : P.parts) :
    (charMatrix P) v p = if v ∈ p.1 then 1 else 0 := rfl

/-- `charMatrix P` equals `partitionCharMatrix P.partIndex`. -/
theorem charMatrix_eq_partitionCharMatrix (P : Finpartition (Finset.univ : Finset V)) :
    (charMatrix P) = partitionCharMatrix (partIndex P) := by
  ext v p
  simp only [charMatrix_apply, partitionCharMatrix_apply, Subtype.ext_iff, partIndex_val,
    P.part_eq_iff_mem p.2]

/-- Multiplying `P.charMatrix` by `x : P.parts → ℝ` evaluates `x` at `P.partIndex v`. -/
@[simp, grind =]
theorem charMatrix_mulVec_apply (P : Finpartition (Finset.univ : Finset V))
    (x : P.parts → ℝ) (v : V) :
    ((charMatrix P) *ᵥ x) v = x ((partIndex P) v) := by
  rw [(charMatrix_eq_partitionCharMatrix P), partitionCharMatrix_mulVec_apply]

/-- The lifting map `x ↦ P.charMatrix *ᵥ x` is injective. -/
theorem charMatrix_mulVec_injective (P : Finpartition (Finset.univ : Finset V)) :
    Function.Injective (fun x : P.parts → ℝ ↦ (charMatrix P) *ᵥ x) := by
  simp_rw [(charMatrix_eq_partitionCharMatrix P)]
  exact partitionCharMatrix_mulVec_injective (partIndex_surjective P)

end CharMatrix



/-- `U * P.charMatrix = P.charMatrix * B` holds if and only if `P.partIndex` is an equitable
partition of `U` with quotient matrix `B`. -/
theorem mul_finpartitionCharMatrix_eq_iff_isEquitablePartition
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (B : Matrix P.parts P.parts ℝ)
    (U : Matrix V V ℝ) :
    U * (charMatrix P) = (charMatrix P) * B ↔ Matrix.IsEquitablePartition (partIndex P) B U := by
  rw [(charMatrix_eq_partitionCharMatrix P), mul_partitionCharMatrix_eq_iff_isEquitablePartition]

/-- Block-sum characterization of `U * P.charMatrix = P.charMatrix * B` for a `Finpartition` `P`.
-/
theorem mul_finpartitionCharMatrix_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (B : Matrix P.parts P.parts ℝ)
    (U : Matrix V V ℝ) :
    U * (charMatrix P) = (charMatrix P) * B ↔
      ∀ (p : P.parts), ∀ v ∈ p.1, ∀ (q : P.parts), ∑ w ∈ q.1, U v w = B p q := by
  rw [mul_finpartitionCharMatrix_eq_iff_isEquitablePartition, isEquitablePartition_iff]
  have hfilt : ∀ q : P.parts,
      Finset.univ.filter (fun w ↦ (partIndex P) w = q) = q.1 := fun q ↦ by
    ext w; simp [Subtype.ext_iff, partIndex_val, P.part_eq_iff_mem q.2]
  refine ⟨fun h p v hv q ↦ ?_, fun h v q ↦ ?_⟩
  · have hp : (partIndex P) v = p := Subtype.ext (P.part_eq_of_mem p.2 hv)
    simpa only [hfilt q, hp] using h v q
  · simpa only [hfilt q] using h ((partIndex P) v) v (P.mem_part (Finset.mem_univ v)) q


/-! ### 4. $\lambda$-CDP Characteristic Matrices and Reconstruction Theorems -/


section CDPCharMatrix

variable {V : Type*}

/-- Characteristic matrix of the `lam`-core distance partition `G.cdpIndex γA γD γI γJ lam`. -/
noncomputable def cdpCharMatrix (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Matrix V (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ :=
  partitionCharMatrix ((cdpIndex G) γA γD γI γJ lam)

/-- Definitional expansion of `cdpCharMatrix`. -/
theorem cdpCharMatrix_def (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (cdpCharMatrix G) γA γD γI γJ lam =
      partitionCharMatrix ((cdpIndex G) γA γD γI γJ lam) := rfl

/-- Entrywise evaluation of `cdpCharMatrix`. -/
@[simp, grind =]
theorem cdpCharMatrix_apply (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) (i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) :
    (cdpCharMatrix G) γA γD γI γJ lam v i =
      if (cdpIndex G) γA γD γI γJ lam v = i then 1 else 0 := by
  rw [cdpCharMatrix_def, partitionCharMatrix_apply]

/-- Multiplying `G.cdpCharMatrix γA γD γI γJ lam` by `x` evaluates `x` at `G.cdpIndex ... v`. -/
@[simp, grind =]
theorem cdpCharMatrix_mulVec_apply (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (x : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) → ℝ) (v : V) :
    ((cdpCharMatrix G) γA γD γI γJ lam *ᵥ x) v = x ((cdpIndex G) γA γD γI γJ lam v) := by
  rw [cdpCharMatrix_def, partitionCharMatrix_mulVec_apply]

/-- Equitability equivalence for `cdpCharMatrix`. -/
theorem mul_cdpCharMatrix_eq_iff_isEquitablePartition (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ)
    (U : Matrix V V ℝ) :
    U * (cdpCharMatrix G) γA γD γI γJ lam = (cdpCharMatrix G) γA γD γI γJ lam * B ↔
      Matrix.IsEquitablePartition ((cdpIndex G) γA γD γI γJ lam) B U := by
  rw [cdpCharMatrix_def, mul_partitionCharMatrix_eq_iff_isEquitablePartition]

private lemma coreDist_le_add_one_of_adj_unconn (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) {v w : V} (hadj : G.Adj v w) :
    (coreDist G) γA γD γI γJ lam v ≤ (coreDist G) γA γD γI γJ lam w + 1 := by
  obtain ⟨u, hu, hwu⟩ := (exists_coreDist_eq_dist G) γA γD γI γJ lam hlam w
  have htri := hadj.reachable.dist_triangle_left u
  rw [dist_eq_one_iff_adj.mpr hadj, ← hwu, add_comm] at htri
  exact ((coreDist_le_dist G) γA γD γI γJ lam hu).trans htri

private lemma cdpIndex_surjective_of_isRoot (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    Function.Surjective ((cdpIndex G) γA γD γI γJ lam) := by
  have hneV : Nonempty V := ((coreVertices_nonempty G) γA γD γI γJ lam hlam).nonempty
  obtain ⟨v₀, hv₀⟩ := (exists_coreDist_eq_maxCoreDist G) γA γD γI γJ lam
  intro i
  by_cases hD0 : (maxCoreDist G) γA γD γI γJ lam = 0
  · refine ⟨v₀, Fin.ext ?_⟩
    have hi0 : i.val = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.isLt (by rw [hD0]))
    rw [cdpIndex_val]
    exact hv₀.trans (hD0.trans hi0.symm)
  · have hreach : ∀ u ∈ (coreVertices G) γA γD γI γJ lam, G.Reachable v₀ u := by
      intro u hu
      by_contra hnr
      have h0le : (coreDist G) γA γD γI γJ lam v₀ ≤ 0 :=
        ((coreDist_le_dist G) γA γD γI γJ lam hu).trans_eq (dist_eq_zero_of_not_reachable hnr)
      exact hD0 (Nat.eq_zero_of_le_zero (hv₀ ▸ h0le))
    obtain ⟨u, hu, hvu⟩ := (exists_coreDist_eq_dist G) γA γD γI γJ lam hlam v₀
    obtain ⟨p, hp⟩ := (hreach u hu).exists_walk_length_eq_dist
    have hp_len : p.length = (maxCoreDist G) γA γD γI γJ lam := hp.trans (hvu.symm.trans hv₀)
    have hstep : ∀ t k : ℕ, t + k ≤ p.length →
        (coreDist G) γA γD γI γJ lam (p.getVert t) ≤
          (coreDist G) γA γD γI γJ lam (p.getVert (t + k)) + k := by
      intro t k
      induction k generalizing t with
      | zero => intro _; simp
      | succ k ih =>
        intro htk
        have hadj : G.Adj (p.getVert t) (p.getVert (t + 1)) := p.adj_getVert_succ (by omega)
        have h1 := (coreDist_le_add_one_of_adj_unconn G) γA γD γI γJ lam hlam hadj
        have h2 := ih (t + 1) (by omega)
        rw [show t + 1 + k = t + (k + 1) by omega] at h2
        omega
    set m : ℕ := (maxCoreDist G) γA γD γI γJ lam - i.val
    have hm_le : m ≤ p.length := by omega
    have hlo : (maxCoreDist G) γA γD γI γJ lam ≤
        (coreDist G) γA γD γI γJ lam (p.getVert m) + m := by
      simpa [Walk.getVert_zero, hv₀] using hstep 0 m (by simpa using hm_le)
    have hhi : (coreDist G) γA γD γI γJ lam (p.getVert m) ≤ p.length - m := by
      have h1 := hstep m (p.length - m) (by omega)
      have hu0 : (coreDist G) γA γD γI γJ lam u = 0 :=
        Nat.eq_zero_of_le_zero (((coreDist_le_dist G) γA γD γI γJ lam hu).trans_eq dist_self)
      rw [Nat.add_sub_cancel' hm_le, p.getVert_length, hu0, zero_add] at h1
      exact h1
    exact ⟨p.getVert m, Fin.ext (by rw [cdpIndex_val]; omega)⟩

private lemma cdpLayerFinset_nonempty_of_isRoot (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    (i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) :
    ((cdpLayerFinset G) γA γD γI γJ lam i).Nonempty :=
  let ⟨v, hv⟩ := (cdpIndex_surjective_of_isRoot G) γA γD γI γJ lam hlam i
  ⟨v, ((mem_cdpLayerFinset_iff G) γA γD γI γJ lam i v).mpr (by simpa using congrArg Fin.val hv)⟩

private lemma mem_cdpFinpartition_parts_iff_of_isRoot (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) (p : Finset V) :
    p ∈ ((cdpFinpartition G) γA γD γI γJ lam).parts ↔
      ∃ i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1),
        p = (cdpLayerFinset G) γA γD γI γJ lam i := by
  have hfilt : ∀ a : V,
      @Finset.filter V (fun b ↦ ((coreDistSetoid G) γA γD γI γJ lam).r a b)
          (Classical.decRel _ a) Finset.univ =
        (cdpLayerFinset G) γA γD γI γJ lam ((cdpIndex G) γA γD γI γJ lam a) := fun a ↦ by
    ext b; simp [coreDistSetoid_iff, eq_comm]
  rw [cdpFinpartition_def, Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts, Finset.mem_image]
  refine ⟨fun ⟨a, _, h⟩ ↦ ⟨(cdpIndex G) γA γD γI γJ lam a, h ▸ hfilt a⟩, fun ⟨i, hp⟩ ↦ ?_⟩
  obtain ⟨a, ha⟩ := (cdpIndex_surjective_of_isRoot G) γA γD γI γJ lam hlam i
  exact ⟨a, Finset.mem_univ a, by rw [hp, hfilt a, ha]⟩

/-- When `lam` is a root of `(G.univAdjMatrix γA γD γI γJ).charpoly`, left multiplication by
`G.cdpCharMatrix γA γD γI γJ lam` is injective. -/
theorem cdpCharMatrix_mulVec_injective (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam) :
    Function.Injective (fun x : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) → ℝ ↦
      (cdpCharMatrix G) γA γD γI γJ lam *ᵥ x) := by
  simp_rw [cdpCharMatrix_def]
  exact partitionCharMatrix_mulVec_injective
    ((cdpIndex_surjective_of_isRoot G) γA γD γI γJ lam hlam)

end CDPCharMatrix

section RemarkAndDivisibility

variable {V : Type*}

/-- If `partitionCharMatrix π *ᵥ x` is a `nu`-eigenvector of
`G.univAdjMatrix γA γD γI γJ` and `x i ≠ 0`, then every vertex `v` in block `π v = i` is a
`nu`-core vertex of `G`. -/
theorem isCoreVertex_of_partitionCharMatrix_mulVec_eq (G : SimpleGraph V) (γA γD γI γJ nu : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {π : V → ι} {x : ι → ℝ}
    (hUx : (univAdjMatrix G) γA γD γI γJ *ᵥ (partitionCharMatrix π *ᵥ x) =
      nu • (partitionCharMatrix π *ᵥ x))
    {i : ι} (hxi : x i ≠ 0) {v : V} (hv : π v = i) :
    (IsCoreVertex G) γA γD γI γJ nu v :=
  ⟨partitionCharMatrix π *ᵥ x, hUx, by simpa [hv] using hxi⟩

/-- If `U * C = C * B` for `U = G.univAdjMatrix γA γD γI γJ` and `C = partitionCharMatrix π`,
`B *ᵥ x = μ • x`, and `x i ≠ 0`, then every vertex `v` with `π v = i` is a `μ`-core vertex of `G`.
-/
theorem isCoreVertex_of_mul_partitionCharMatrix_eq (G : SimpleGraph V) (γA γD γI γJ μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {π : V → ι} {B : Matrix ι ι ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * partitionCharMatrix π =
      partitionCharMatrix π * B)
    {x : ι → ℝ} (hx : B *ᵥ x = μ • x) {i : ι} (hxi : x i ≠ 0) {v : V} (hv : π v = i) :
    (IsCoreVertex G) γA γD γI γJ μ v :=
  (isCoreVertex_of_partitionCharMatrix_mulVec_eq G) γA γD γI γJ μ
    (mulVec_partitionCharMatrix_mulVec_of_mul_eq hUC hx) hxi hv

/-- Specialization of `isCoreVertex_of_mul_partitionCharMatrix_eq` to
`G.cdpCharMatrix γA γD γI γJ lam`. -/
theorem isCoreVertex_of_mul_cdpCharMatrix_eq (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    {x : Fin ((maxCoreDist G) γA γD γI γJ lam + 1) → ℝ} (hx : B *ᵥ x = μ • x)
    {i : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)} (hxi : x i ≠ 0)
    {v : V} (hv : v ∈ (cdpLayerFinset G) γA γD γI γJ lam i) :
    (IsCoreVertex G) γA γD γI γJ μ v := by
  rw [cdpCharMatrix_def] at hUC
  exact (isCoreVertex_of_mul_partitionCharMatrix_eq G) γA γD γI γJ μ hUC hx hxi
    (Fin.ext (((mem_cdpLayerFinset_iff G) γA γD γI γJ lam i v).mp hv))

/-- Characteristic polynomial divisibility for an equitable finite partition: for any finite
partition `P : Finpartition (Finset.univ : Finset V)` with characteristic matrix `P.charMatrix` and
divisor matrix `B` satisfying `G.univAdjMatrix γA γD γI γJ * P.charMatrix = P.charMatrix * B`,
`B.charpoly ∣ (G.univAdjMatrix γA γD γI γJ).charpoly`. -/
theorem charpoly_dvd_univAdjMatrix_of_finpartition_eq
    (G : SimpleGraph V) (γA γD γI γJ : ℝ) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) (B : Matrix P.parts P.parts ℝ)
    (hUC : (univAdjMatrix G) γA γD γI γJ * (charMatrix P) = (charMatrix P) * B) :
    B.charpoly ∣ ((univAdjMatrix G) γA γD γI γJ).charpoly := by
  rw [(charMatrix_eq_partitionCharMatrix P)] at hUC
  exact charpoly_dvd_of_mul_partitionCharMatrix_eq (partIndex_surjective P) hUC

/-- Characteristic polynomial divisibility for an indexed equitable partition: for a surjective
partition map `π : V → Fin k` and divisor matrix `B` satisfying
`G.univAdjMatrix γA γD γI γJ * partitionCharMatrix π = partitionCharMatrix π * B`,
`B.charpoly ∣ (G.univAdjMatrix γA γD γI γJ).charpoly`. -/
theorem charpoly_dvd_univAdjMatrix_of_mul_partitionCharMatrix_eq
    (G : SimpleGraph V) (γA γD γI γJ : ℝ) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k : ℕ} {π : V → Fin k} (hπ : Function.Surjective π) (B : Matrix (Fin k) (Fin k) ℝ)
    (hUC : (univAdjMatrix G) γA γD γI γJ * partitionCharMatrix π =
      partitionCharMatrix π * B) :
    B.charpoly ∣ ((univAdjMatrix G) γA γD γI γJ).charpoly :=
  charpoly_dvd_of_mul_partitionCharMatrix_eq hπ hUC

/-- Characteristic polynomial divisibility for an equitable $\lambda$-CDP: when `lam` is an
eigenvalue of `G.univAdjMatrix γA γD γI γJ` and `G.cdpCharMatrix γA γD γI γJ lam` is equitable with
divisor matrix `B`, `B.charpoly ∣ (G.univAdjMatrix γA γD γI γJ).charpoly`. -/
theorem charpoly_dvd_univAdjMatrix_of_mul_cdpCharMatrix_eq
    (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B) :
    B.charpoly ∣ ((univAdjMatrix G) γA γD γI γJ).charpoly := by
  rw [cdpCharMatrix_def] at hUC
  exact charpoly_dvd_of_mul_partitionCharMatrix_eq
    ((cdpIndex_surjective_of_isRoot G) γA γD γI γJ lam hlam) hUC

/-- Every characteristic root `μ` of an equitable divisor matrix `B` of a $\lambda$-CDP is a
characteristic root of `G.univAdjMatrix γA γD γI γJ`. -/
theorem isRoot_univAdjMatrix_of_mul_cdpCharMatrix_eq
    (G : SimpleGraph V) (γA γD γI γJ lam : ℝ) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    {μ : ℝ} (hμ : B.charpoly.IsRoot μ) :
    ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot μ := by
  obtain ⟨q, hq⟩ := (charpoly_dvd_univAdjMatrix_of_mul_cdpCharMatrix_eq G) γA γD γI γJ lam hlam hUC
  rw [Polynomial.IsRoot.def, hq, Polynomial.eval_mul, hμ.eq_zero, zero_mul]

end RemarkAndDivisibility

section EquitableReconstruction

variable {V : Type*}

/-- Core-vertex inclusion for an equitable $\lambda$-CDP (set-level): when `lam` is an eigenvalue
of `U = G.univAdjMatrix γA γD γI γJ`, the `lam`-CDP has equitable divisor matrix `B`, and `μ` is an
eigenvalue of `B`, the union of blocks indexed by `eqActiveBlocks B μ` is a nonempty
pairwise-disjoint union of blocks of `G.cdpFinpartition γA γD γI γJ lam` contained in
`G.coreVertices γA γD γI γJ μ`. -/
theorem eqCVThm_subset (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hμ : B.charpoly.IsRoot μ) :
    (⋃ i ∈ eqActiveBlocks B μ,
      ((cdpLayerFinset G) γA γD γI γJ lam i : Set V)).Nonempty ∧
      (∀ i ∈ eqActiveBlocks B μ,
        (cdpLayerFinset G) γA γD γI γJ lam i ∈ ((cdpFinpartition G) γA γD γI γJ lam).parts) ∧
      (eqActiveBlocks B μ : Set (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))).PairwiseDisjoint
        (fun i ↦ ((cdpLayerFinset G) γA γD γI γJ lam i : Set V)) ∧
      ⋃ i ∈ eqActiveBlocks B μ, ((cdpLayerFinset G) γA γD γI γJ lam i : Set V) ⊆
        (coreVertices G) γA γD γI γJ μ := by
  have hUC' : (univAdjMatrix G) γA γD γI γJ *
      partitionCharMatrix ((cdpIndex G) γA γD γI γJ lam) =
      partitionCharMatrix ((cdpIndex G) γA γD γI γJ lam) * B := by
    simpa only [cdpCharMatrix_def] using hUC
  obtain ⟨i₀, hi₀⟩ := eqActiveBlocks_nonempty_of_mul_partitionCharMatrix_eq
    ((cdpIndex_surjective_of_isRoot G) γA γD γI γJ lam hlam)
    ((isHermitian_univAdjMatrix G) γA γD γI γJ) hUC' hμ
  obtain ⟨v₀, hv₀⟩ := (cdpLayerFinset_nonempty_of_isRoot G) γA γD γI γJ lam hlam i₀
  refine ⟨⟨v₀, Set.mem_iUnion₂.mpr ⟨i₀, hi₀, hv₀⟩⟩,
    fun i _ ↦ ((mem_cdpFinpartition_parts_iff_of_isRoot G) γA γD γI γJ lam hlam _).mpr ⟨i, rfl⟩,
    fun i _ j _ hij ↦ ?_, fun v hv ↦ ?_⟩
  · dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro v hvi hvj
    rw [Finset.mem_coe, mem_cdpLayerFinset_iff] at hvi hvj
    exact hij (Fin.ext (hvi.symm.trans hvj))
  · obtain ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨b, hb, hbi⟩ := (mem_eqActiveBlocks_iff B μ i).mp hi
    exact ((mem_coreVertices_iff G) γA γD γI γJ μ v).mpr
      ((isCoreVertex_of_mul_cdpCharMatrix_eq G) γA γD γI γJ lam μ hUC hb hbi hvi)

/-- Core-vertex inclusion for an equitable $\lambda$-CDP (finset-level): there is a nonempty
collection `S` of blocks of `G.cdpFinpartition γA γD γI γJ lam` (namely
`(eqActiveBlocks B μ).image (G.cdpLayerFinset γA γD γI γJ lam)`) whose disjoint union lies
in `G.coreVertices γA γD γI γJ μ`. -/
theorem eqCVThm_subset_finset (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hμ : B.charpoly.IsRoot μ) :
    let S : Finset (Finset V) :=
      (eqActiveBlocks B μ).image ((cdpLayerFinset G) γA γD γI γJ lam)
    S ⊆ ((cdpFinpartition G) γA γD γI γJ lam).parts ∧ S.Nonempty ∧
      (S : Set (Finset V)).PairwiseDisjoint id ∧
      (S.biUnion id : Set V) ⊆ (coreVertices G) γA γD γI γJ μ ∧
      (S.biUnion id : Set V) =
        ⋃ i ∈ eqActiveBlocks B μ, ((cdpLayerFinset G) γA γD γI γJ lam i : Set V) := by
  obtain ⟨⟨v₀, hv₀⟩, -, -, hsub⟩ := (eqCVThm_subset G) γA γD γI γJ lam μ hlam hUC hμ
  intro S
  have hS_parts : S ⊆ ((cdpFinpartition G) γA γD γI γJ lam).parts := fun p hp ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp hp
    ((mem_cdpFinpartition_parts_iff_of_isRoot G) γA γD γI γJ lam hlam _).mpr ⟨i, hi.symm⟩
  have hS_eq : (S.biUnion id : Set V) =
      ⋃ i ∈ eqActiveBlocks B μ, ((cdpLayerFinset G) γA γD γI γJ lam i : Set V) := by
    ext v; simp [S]
  rw [← hS_eq, Finset.mem_coe, Finset.mem_biUnion] at hv₀
  exact ⟨hS_parts, ⟨hv₀.choose, hv₀.choose_spec.1⟩,
    ((cdpFinpartition G) γA γD γI γJ lam).disjoint.subset hS_parts, hS_eq ▸ hsub, hS_eq⟩

/-- When `m_U(μ) = m_B(μ)`, lifting `LinearMap.ker (B.toLin' - μ • LinearMap.id)` by left
multiplication with `C = G.cdpCharMatrix γA γD γI γJ lam` yields `G.univEigenspace γA γD γI γJ μ`.
-/
theorem map_cdpCharMatrix_ker_eq_univEigenspace (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hm : ((univAdjMatrix G) γA γD γI γJ).charpoly.roots.count μ = B.charpoly.roots.count μ) :
    Submodule.map ((cdpCharMatrix G) γA γD γI γJ lam).mulVecLin
        (LinearMap.ker (B.toLin' - μ • LinearMap.id)) =
      (univEigenspace G) γA γD γI γJ μ := by
  let C := (cdpCharMatrix G) γA γD γI γJ lam
  let K_B := LinearMap.ker (B.toLin' - μ • LinearMap.id)
  have hUC' : (univAdjMatrix G) γA γD γI γJ *
      partitionCharMatrix ((cdpIndex G) γA γD γI γJ lam) =
      partitionCharMatrix ((cdpIndex G) γA γD γI γJ lam) * B := by
    simpa only [cdpCharMatrix_def] using hUC
  have hle : Submodule.map C.mulVecLin K_B ≤ (univEigenspace G) γA γD γI γJ μ := by
    rintro x ⟨b, hb, rfl⟩
    rw [mem_univEigenspace_iff]
    have hmul : B *ᵥ b = μ • b := by simpa [K_B, LinearMap.mem_ker, sub_eq_zero] using hb
    simpa [C, cdpCharMatrix_def] using mulVec_partitionCharMatrix_mulVec_of_mul_eq hUC' hmul
  have hinj : Function.Injective C.mulVecLin := fun x y hxy ↦
    partitionCharMatrix_mulVec_injective ((cdpIndex_surjective G) γA γD γI γJ lam hconn hlam)
      (by simpa [C, cdpCharMatrix_def] using hxy)
  have hdim : Module.finrank ℝ (Submodule.map C.mulVecLin K_B) =
      Module.finrank ℝ ((univEigenspace G) γA γD γI γJ μ) := by
    rw [← K_B.range_subtype, ← LinearMap.range_comp,
      LinearMap.finrank_range_of_inj (f := C.mulVecLin.comp K_B.subtype)
        (fun x y h ↦ Subtype.ext (hinj h)),
      finrank_ker_sub_smul_eq_count_roots_of_equitable
        ((cdpIndex_surjective G) γA γD γI γJ lam hconn hlam)
        ((isHermitian_univAdjMatrix G) γA γD γI γJ) hUC' μ,
      ← hm, (finrank_univEigenspace_eq_count_roots G) γA γD γI γJ μ]
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

/-- Core-vertex equality under equal eigenvalue multiplicities: if `G` is connected and
`m_U(μ) = m_B(μ)`, then `⋃ i ∈ eqActiveBlocks B μ, (G.cdpLayerFinset γA γD γI γJ lam i :
Set V) = G.coreVertices γA γD γI γJ μ`. -/
theorem eqCVThm_eq_coreVertices (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hμ : B.charpoly.IsRoot μ)
    (hm : ((univAdjMatrix G) γA γD γI γJ).charpoly.roots.count μ = B.charpoly.roots.count μ) :
    ⋃ i ∈ eqActiveBlocks B μ, ((cdpLayerFinset G) γA γD γI γJ lam i : Set V) =
      (coreVertices G) γA γD γI γJ μ := by
  refine Set.Subset.antisymm ((eqCVThm_subset G) γA γD γI γJ lam μ hlam hUC hμ).2.2.2 fun v hv ↦ ?_
  rw [mem_coreVertices_iff, isCoreVertex_iff_mem_univEigenspace,
    ← (map_cdpCharMatrix_ker_eq_univEigenspace G) γA γD γI γJ lam μ hconn hlam hUC hm] at hv
  obtain ⟨x, hxmap, hxv⟩ := hv
  obtain ⟨b, hbker, rfl⟩ := Submodule.mem_map.mp hxmap
  refine Set.mem_iUnion₂.mpr ⟨(cdpIndex G) γA γD γI γJ lam v,
    (mem_eqActiveBlocks_iff B μ _).mpr
      ⟨b, by simpa [LinearMap.mem_ker, sub_eq_zero] using hbker,
        by simpa [Matrix.mulVecLin_apply, cdpCharMatrix_mulVec_apply] using hxv⟩,
    by simp [mem_cdpLayerFinset_iff, cdpIndex_val]⟩

private lemma sum_cdpLayerFinset_univAdjMatrix_eq (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    {i j : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)} {u : V}
    (hu : u ∈ (cdpLayerFinset G) γA γD γI γJ lam i) :
    ∑ w ∈ (cdpLayerFinset G) γA γD γI γJ lam j, (univAdjMatrix G) γA γD γI γJ u w = B i j := by
  have hEq := ((mul_cdpCharMatrix_eq_iff_isEquitablePartition G) γA γD γI γJ lam B
    ((univAdjMatrix G) γA γD γI γJ)).mp hUC
  have hfilt : Finset.univ.filter (fun w ↦ (cdpIndex G) γA γD γI γJ lam w = j) =
      (cdpLayerFinset G) γA γD γI γJ lam j := by
    ext w; simp [Fin.ext_iff, cdpIndex_val, mem_cdpLayerFinset_iff]
  have hui : (cdpIndex G) γA γD γI γJ lam u = i :=
    Fin.ext (((mem_cdpLayerFinset_iff G) γA γD γI γJ lam i u).mp hu)
  simpa only [hfilt, hui] using (Matrix.isEquitablePartition_iff _ _ _).mp hEq u j

/-- **Adjacency-equitability between distinct $\lambda$-CDP layers**: when `γA ≠ 0` and
`G.univAdjMatrix γA γD γI γJ * C = C * B`, any two vertices `u, u'` in layer `i` have the same
number of neighbors in any distinct layer `j ≠ i`. -/
theorem card_neighborFinset_inter_cdpLayerFinset_eq (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hγA : γA ≠ 0)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    {i j : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)} (hij : i ≠ j)
    {u u' : V} (hu : u ∈ (cdpLayerFinset G) γA γD γI γJ lam i)
    (hu' : u' ∈ (cdpLayerFinset G) γA γD γI γJ lam i) :
    (G.neighborFinset u ∩ (cdpLayerFinset G) γA γD γI γJ lam j).card =
      (G.neighborFinset u' ∩ (cdpLayerFinset G) γA γD γI γJ lam j).card := by
  let L_j := (cdpLayerFinset G) γA γD γI γJ lam j
  have hsum : ∀ {x : V}, x ∈ (cdpLayerFinset G) γA γD γI γJ lam i →
      γA * ((G.neighborFinset x ∩ L_j).card : ℝ) + γJ * (L_j.card : ℝ) = B i j := by
    intro x hx
    rw [← (sum_cdpLayerFinset_univAdjMatrix_eq G) γA γD γI γJ lam hUC hx]
    have hterm : ∑ w ∈ L_j, (univAdjMatrix G) γA γD γI γJ x w =
        ∑ w ∈ L_j, ((if G.Adj x w then γA else 0) + γJ) := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hne : x ≠ w := fun hxw ↦ by
        subst hxw; rw [mem_cdpLayerFinset_iff] at hx hw; exact hij (Fin.ext (hx.symm.trans hw))
      rw [univAdjMatrix_apply]; by_cases hadj : G.Adj x w <;> simp [hne, hadj]
    have hfilter : L_j.filter (fun w ↦ G.Adj x w) = G.neighborFinset x ∩ L_j := by
      ext w; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
    rw [hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (L_j.card : ℝ) γJ,
      ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_comm _ γA]
  exact Nat.cast_injective <| mul_left_cancel₀ hγA <|
    add_right_cancel ((hsum hu).trans (hsum hu').symm)

/-- Under `γA ≠ 0` and equitability of `G.cdpCharMatrix γA γD γI γJ lam`, if some vertex in layer
`i` has a neighbor in a distinct layer `j ≠ i`, then every vertex in layer `i` has a neighbor in
layer `j`. -/
theorem exists_adj_cdpLayerFinset_of_exists_adj (G : SimpleGraph V) (γA γD γI γJ lam : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hγA : γA ≠ 0)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    {i j : Fin ((maxCoreDist G) γA γD γI γJ lam + 1)} (hij : i ≠ j)
    {u : V} (hu : u ∈ (cdpLayerFinset G) γA γD γI γJ lam i)
    (hadj : ∃ w ∈ (cdpLayerFinset G) γA γD γI γJ lam j, G.Adj u w)
    {u' : V} (hu' : u' ∈ (cdpLayerFinset G) γA γD γI γJ lam i) :
    ∃ w' ∈ (cdpLayerFinset G) γA γD γI γJ lam j, G.Adj u' w' := by
  obtain ⟨w, hw, huw⟩ := hadj
  have hpos : 0 < (G.neighborFinset u ∩ (cdpLayerFinset G) γA γD γI γJ lam j).card :=
    Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨(mem_neighborFinset G u w).mpr huw, hw⟩⟩
  rw [(card_neighborFinset_inter_cdpLayerFinset_eq G) γA γD γI γJ lam hγA hUC hij hu hu'] at hpos
  obtain ⟨w', hw'⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_inter, mem_neighborFinset] at hw'
  exact ⟨w', hw'.2, hw'.1⟩

/-- **Layer-by-layer reconstruction**: under `G.Connected`, `γA ≠ 0`, equitable `λ`-CDP with
divisor matrix `B`, `B.charpoly.IsRoot μ`, and `m_U(μ) = m_B(μ)`, the union of `λ`-CDP layers
indexed by `eqLayerIndices B μ d` equals `G.coreDistLayer γA γD γI γJ μ d` for every
`d : ℕ`. -/
theorem eqCVThm_layer_eq (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hγA : γA ≠ 0)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hμ : B.charpoly.IsRoot μ)
    (hm : ((univAdjMatrix G) γA γD γI γJ).charpoly.roots.count μ = B.charpoly.roots.count μ) :
    ∀ d : ℕ,
      ⋃ i ∈ eqLayerIndices B μ d, ((cdpLayerFinset G) γA γD γI γJ lam i : Set V) =
        (coreDistLayer G) γA γD γI γJ μ d := by
  have hμ_U := (isRoot_univAdjMatrix_of_mul_cdpCharMatrix_eq G) γA γD γI γJ lam hlam hUC hμ
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      rw [eqLayerIndices_zero,
        (eqCVThm_eq_coreVertices G) γA γD γI γJ lam μ hconn hlam hUC hμ hm,
        ← (coreDistLayer_zero_eq G) γA γD γI γJ μ hconn hμ_U]
    | succ d =>
      have hmem_ih : ∀ k ≤ d, ∀ v : V,
          (coreDist G) γA γD γI γJ μ v = k ↔
            (cdpIndex G) γA γD γI γJ lam v ∈ eqLayerIndices B μ k := by
        intro k hk v
        have hik := ih k (Nat.lt_succ_of_le hk)
        have hiff : v ∈ (coreDistLayer G) γA γD γI γJ μ k ↔
            v ∈ ⋃ i ∈ eqLayerIndices B μ k,
              ((cdpLayerFinset G) γA γD γI γJ lam i : Set V) := by rw [hik]
        rw [mem_coreDistLayer_iff, Set.mem_iUnion₂] at hiff
        refine ⟨fun hdv ↦ ?_, fun hi ↦ hiff.mpr
          ⟨(cdpIndex G) γA γD γI γJ lam v, hi, by simp [mem_cdpLayerFinset_iff]⟩⟩
        obtain ⟨i, hi, hvi⟩ := hiff.mp hdv
        have heq : (cdpIndex G) γA γD γI γJ lam v = i :=
          Fin.ext (((mem_cdpLayerFinset_iff G) γA γD γI γJ lam i v).mp hvi)
        rwa [heq]
      ext v; rw [Set.mem_iUnion₂, mem_coreDistLayer_iff]
      set i := (cdpIndex G) γA γD γI γJ lam v
      have hvi : v ∈ (cdpLayerFinset G) γA γD γI γJ lam i := by simp [i, mem_cdpLayerFinset_iff]
      constructor
      · rintro ⟨i', hi', hvi'⟩
        obtain rfl : i' = i :=
          Fin.ext (((mem_cdpLayerFinset_iff G) γA γD γI γJ lam i' v).mp hvi').symm
        obtain ⟨⟨j, hj, hstep⟩, hnot⟩ := (mem_eqLayerIndices_succ_iff B μ d i).mp hi'
        have hij : i ≠ j := fun h ↦ hnot d le_rfl (h ▸ hj)
        have hv_ge : d + 1 ≤ (coreDist G) γA γD γI γJ μ v := by
          by_contra hlt
          have hle : (coreDist G) γA γD γI γJ μ v ≤ d := Nat.lt_succ_iff.mp (Nat.lt_of_not_le hlt)
          exact hnot _ hle ((hmem_ih _ hle v).mp rfl)
        have hex_adj : ∃ w ∈ (cdpLayerFinset G) γA γD γI γJ lam j, G.Adj v w := by
          rcases hstep with hji | hij1
          · obtain ⟨u₀, hu₀⟩ := (cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam j
            have hu₀_pos : 0 < (coreDist G) γA γD γI γJ lam u₀ := by
              rw [((mem_cdpLayerFinset_iff G) γA γD γI γJ lam j u₀).mp hu₀]; omega
            obtain ⟨v₀, hv₀u₀, hv₀_dist⟩ :=
              (exists_adj_coreDist_pred_of_pos G) γA γD γI γJ lam hconn hlam hu₀_pos
            have hv₀_mem : v₀ ∈ (cdpLayerFinset G) γA γD γI γJ lam i := by
              rw [mem_cdpLayerFinset_iff]
              rw [((mem_cdpLayerFinset_iff G) γA γD γI γJ lam j u₀).mp hu₀] at hv₀_dist; omega
            exact (exists_adj_cdpLayerFinset_of_exists_adj G) γA γD γI γJ lam hγA hUC hij
              hv₀_mem ⟨u₀, hu₀, hv₀u₀.symm⟩ hvi
          · have hv_pos : 0 < (coreDist G) γA γD γI γJ lam v := by
              rw [← cdpIndex_val]; change 0 < (i : ℕ); omega
            obtain ⟨w, hvw, hw_dist⟩ :=
              (exists_adj_coreDist_pred_of_pos G) γA γD γI γJ lam hconn hlam hv_pos
            have hvi_val : (i : ℕ) = (coreDist G) γA γD γI γJ lam v := rfl
            exact ⟨w, ((mem_cdpLayerFinset_iff G) γA γD γI γJ lam j w).mpr (by omega), hvw⟩
        obtain ⟨w, hwj, hvw⟩ := hex_adj
        have hw_dist : (coreDist G) γA γD γI γJ μ w = d := (hmem_ih d le_rfl w).mpr <| by
          rwa [show (cdpIndex G) γA γD γI γJ lam w = j from
            Fin.ext (((mem_cdpLayerFinset_iff G) γA γD γI γJ lam j w).mp hwj)]
        have hv_le := (coreDist_le_add_one_of_adj G) γA γD γI γJ μ hconn hμ_U hvw
        omega
      · intro hv_eq
        refine ⟨i, (mem_eqLayerIndices_succ_iff B μ d i).mpr ⟨?_, ?_⟩, hvi⟩
        · have hv_pos : 0 < (coreDist G) γA γD γI γJ μ v := by omega
          obtain ⟨w, hvw, hw_dist⟩ :=
            (exists_adj_coreDist_pred_of_pos G) γA γD γI γJ μ hconn hμ_U hv_pos
          set j := (cdpIndex G) γA γD γI γJ lam w
          have hj : j ∈ eqLayerIndices B μ d := (hmem_ih d le_rfl w).mp (by omega)
          have h1 := (coreDist_le_add_one_of_adj G) γA γD γI γJ lam hconn hlam hvw
          have h2 := (coreDist_le_add_one_of_adj G) γA γD γI γJ lam hconn hlam hvw.symm
          have hiv : (i : ℕ) = (coreDist G) γA γD γI γJ lam v := (cdpIndex_val G) γA γD γI γJ lam v
          have hjw : (j : ℕ) = (coreDist G) γA γD γI γJ lam w := (cdpIndex_val G) γA γD γI γJ lam w
          have hij_ne : i ≠ j := fun hij_eq ↦ by
            have hi_mem : i ∈ eqLayerIndices B μ d := hij_eq ▸ hj
            have hvd : (coreDist G) γA γD γI γJ μ v = d := (hmem_ih d le_rfl v).mpr hi_mem
            omega
          have hval_ne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij_ne (Fin.ext h)
          exact ⟨j, hj, by omega⟩
        · intro m hm him; have hvm := (hmem_ih m hm v).mpr him; omega

/-- For `d > G.maxCoreDist γA γD γI γJ μ`, `eqLayerIndices B μ d` is empty. -/
theorem eqCVThm_eqLayerIndices_empty_of_gt (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hγA : γA ≠ 0)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hμ : B.charpoly.IsRoot μ)
    (hm : ((univAdjMatrix G) γA γD γI γJ).charpoly.roots.count μ = B.charpoly.roots.count μ)
    {d : ℕ} (hd : (maxCoreDist G) γA γD γI γJ μ < d) :
    eqLayerIndices B μ d = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  obtain ⟨v, hv⟩ := (cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam i
  have hmem : v ∈ (coreDistLayer G) γA γD γI γJ μ d := by
    rw [← (eqCVThm_layer_eq G) γA γD γI γJ lam μ hconn hγA hlam hUC hμ hm d]
    exact Set.mem_iUnion₂.mpr ⟨i, hi, hv⟩
  have hle := (coreDist_le_maxCoreDist G) γA γD γI γJ μ v
  rw [mem_coreDistLayer_iff] at hmem; omega

/-- For `d ≤ G.maxCoreDist γA γD γI γJ μ`, `eqLayerIndices B μ d` is nonempty. -/
theorem eqCVThm_eqLayerIndices_nonempty_of_le (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hγA : γA ≠ 0)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hμ : B.charpoly.IsRoot μ)
    (hm : ((univAdjMatrix G) γA γD γI γJ).charpoly.roots.count μ = B.charpoly.roots.count μ)
    {d : ℕ} (hd : d ≤ (maxCoreDist G) γA γD γI γJ μ) :
    (eqLayerIndices B μ d).Nonempty := by
  have hμ_U := (isRoot_univAdjMatrix_of_mul_cdpCharMatrix_eq G) γA γD γI γJ lam hlam hUC hμ
  obtain ⟨v, hv⟩ := (coreDistLayer_nonempty_of_le G) γA γD γI γJ μ hconn hμ_U hd
  rw [← (eqCVThm_layer_eq G) γA γD γI γJ lam μ hconn hγA hlam hUC hμ hm d, Set.mem_iUnion₂] at hv
  exact ⟨hv.choose, hv.choose_spec.1⟩

/-- Each `μ`-CDP layer `G.cdpLayerFinset γA γD γI γJ μ j` is the finite disjoint union of the
`lam`-CDP layers indexed by `eqLayerIndices B μ j.val`. -/
theorem eqCVThm_cdpLayerFinset_eq_biUnion (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hγA : γA ≠ 0)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hμ : B.charpoly.IsRoot μ)
    (hm : ((univAdjMatrix G) γA γD γI γJ).charpoly.roots.count μ = B.charpoly.roots.count μ)
    (j : Fin ((maxCoreDist G) γA γD γI γJ μ + 1)) :
    (cdpLayerFinset G) γA γD γI γJ μ j =
      (eqLayerIndices B μ j.val).biUnion ((cdpLayerFinset G) γA γD γI γJ lam) := by
  have hset := (eqCVThm_layer_eq G) γA γD γI γJ lam μ hconn hγA hlam hUC hμ hm j.val
  ext v
  have hv_iff : v ∈ (coreDistLayer G) γA γD γI γJ μ j.val ↔
      v ∈ ⋃ i ∈ eqLayerIndices B μ j.val,
        ((cdpLayerFinset G) γA γD γI γJ lam i : Set V) := by rw [hset]
  simpa [mem_cdpLayerFinset_iff, mem_coreDistLayer_iff, Finset.mem_biUnion] using hv_iff

/-- Reconstruction of the `μ`-CDP from an equitable `λ`-CDP: under `G.Connected`, `γA ≠ 0`,
equitable `λ`-CDP with divisor matrix `B`, `B.charpoly.IsRoot μ`, and `m_U(μ) = m_B(μ)`, the
`λ`-CDP refines the `μ`-CDP and every block of the `μ`-CDP is a disjoint union of a nonempty
subcollection of blocks of the `λ`-CDP. -/
theorem eqCVThm_reconstruct (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hγA : γA ≠ 0)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hμ : B.charpoly.IsRoot μ)
    (hm : ((univAdjMatrix G) γA γD γI γJ).charpoly.roots.count μ = B.charpoly.roots.count μ) :
    (cdpFinpartition G) γA γD γI γJ lam ≤ (cdpFinpartition G) γA γD γI γJ μ ∧
      (IsConstructibleFrom ((cdpFinpartition G) γA γD γI γJ μ))
        ((cdpFinpartition G) γA γD γI γJ lam) ∧
      ∀ q ∈ ((cdpFinpartition G) γA γD γI γJ μ).parts,
        ∃ S ⊆ ((cdpFinpartition G) γA γD γI γJ lam).parts,
          S.Nonempty ∧ (S : Set (Finset V)).PairwiseDisjoint id ∧ q = S.biUnion id := by
  have hμ_U := (isRoot_univAdjMatrix_of_mul_cdpCharMatrix_eq G) γA γD γI γJ lam hlam hUC hμ
  have hle : (cdpFinpartition G) γA γD γI γJ lam ≤ (cdpFinpartition G) γA γD γI γJ μ := by
    intro p hp
    obtain ⟨i, rfl⟩ := ((mem_cdpFinpartition_parts_iff G) γA γD γI γJ lam hconn hlam p).mp hp
    obtain ⟨v₀, hv₀⟩ := (cdpLayerFinset_nonempty G) γA γD γI γJ lam hconn hlam i
    set j := (cdpIndex G) γA γD γI γJ μ v₀
    refine ⟨(cdpLayerFinset G) γA γD γI γJ μ j,
      ((mem_cdpFinpartition_parts_iff G) γA γD γI γJ μ hconn hμ_U _).mpr ⟨j, rfl⟩, ?_⟩
    have hv₀_eq : v₀ ∈ (eqLayerIndices B μ j.val).biUnion
        ((cdpLayerFinset G) γA γD γI γJ lam) := by
      rw [← (eqCVThm_cdpLayerFinset_eq_biUnion G) γA γD γI γJ lam μ hconn hγA hlam hUC hμ hm j]
      simp [j, mem_cdpLayerFinset_iff, cdpIndex_val]
    obtain ⟨i', hi', hv₀i'⟩ := Finset.mem_biUnion.mp hv₀_eq
    have h1 := ((mem_cdpLayerFinset_iff G) γA γD γI γJ lam i' v₀).mp hv₀i'
    have h2 := ((mem_cdpLayerFinset_iff G) γA γD γI γJ lam i v₀).mp hv₀
    obtain rfl : i' = i := Fin.ext (h1.symm.trans h2)
    rw [(eqCVThm_cdpLayerFinset_eq_biUnion G) γA γD γI γJ lam μ hconn hγA hlam hUC hμ hm j]
    exact Finset.subset_biUnion_of_mem _ hi'
  have hconst := isConstructibleFrom_iff_le.mpr hle
  exact ⟨hle, hconst, (isConstructibleFrom_iff _ _).mp hconst⟩

/-- Unified equitable core-vertex inclusion and CDP reconstruction theorem: on a connected graph `G`
with `γA ≠ 0` and eigenvalue `lam` of `U = G.univAdjMatrix γA γD γI γJ`, if the `lam`-CDP is
equitable with divisor matrix `B` and `μ` is an eigenvalue of `B`, then there exists a nonempty
pairwise-disjoint subcollection `S` of blocks of `G.cdpFinpartition γA γD γI γJ lam` whose union
lies in `G.coreVertices γA γD γI γJ μ`; moreover, if `m_U(μ) = m_B(μ)`, then that union equals
`G.coreVertices γA γD γI γJ μ` and the `μ`-CDP is constructible from the `lam`-CDP. -/
theorem eqCVThm (G : SimpleGraph V) (γA γD γI γJ lam μ : ℝ)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hγA : γA ≠ 0)
    (hlam : ((univAdjMatrix G) γA γD γI γJ).charpoly.IsRoot lam)
    {B : Matrix (Fin ((maxCoreDist G) γA γD γI γJ lam + 1))
      (Fin ((maxCoreDist G) γA γD γI γJ lam + 1)) ℝ}
    (hUC : (univAdjMatrix G) γA γD γI γJ * (cdpCharMatrix G) γA γD γI γJ lam =
      (cdpCharMatrix G) γA γD γI γJ lam * B)
    (hμ : B.charpoly.IsRoot μ) :
    ∃ S ⊆ ((cdpFinpartition G) γA γD γI γJ lam).parts,
      S.Nonempty ∧
      (S : Set (Finset V)).PairwiseDisjoint id ∧
      (S.biUnion id : Set V) ⊆ (coreVertices G) γA γD γI γJ μ ∧
      (((univAdjMatrix G) γA γD γI γJ).charpoly.roots.count μ = B.charpoly.roots.count μ →
        (S.biUnion id : Set V) = (coreVertices G) γA γD γI γJ μ ∧
        (cdpFinpartition G) γA γD γI γJ lam ≤ (cdpFinpartition G) γA γD γI γJ μ ∧
        (IsConstructibleFrom ((cdpFinpartition G) γA γD γI γJ μ))
          ((cdpFinpartition G) γA γD γI γJ lam)) := by
  obtain ⟨hparts, hne, hdisj, hsub, heq⟩ :=
    (eqCVThm_subset_finset G) γA γD γI γJ lam μ hlam hUC hμ
  refine ⟨_, hparts, hne, hdisj, hsub, fun hm ↦ ?_⟩
  have hcv := (eqCVThm_eq_coreVertices G) γA γD γI γJ lam μ hconn hlam hUC hμ hm
  obtain ⟨hle, hconst, -⟩ :=
    (eqCVThm_reconstruct G) γA γD γI γJ lam μ hconn hγA hlam hUC hμ hm
  exact ⟨heq.trans hcv, hle, hconst⟩

end EquitableReconstruction

/-! ### 5. Concrete Witness on `pathGraph 3` -/

section ConcreteWitness

/-- Equitable divisor matrix `[[0, 1], [2, 0]]` of the `0`-CDP of `pathGraph 3` for `A`. -/
noncomputable def pathGraphThreeDivisor :
    Matrix (Fin ((maxCoreDist (pathGraph 3)) 1 0 0 0 0 + 1))
      (Fin ((maxCoreDist (pathGraph 3)) 1 0 0 0 0 + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 0 else 1) else (if j.val = 0 then 2 else 0)

/-- Definitional expansion of `pathGraphThreeDivisor`. -/
theorem pathGraphThreeDivisor_def :
    pathGraphThreeDivisor =
      Matrix.of fun i j ↦
        if i.val = 0 then (if j.val = 0 then 0 else 1) else (if j.val = 0 then 2 else 0) := rfl

/-- Entrywise evaluation of `pathGraphThreeDivisor`. -/
@[simp, grind =]
theorem pathGraphThreeDivisor_apply
    (i j : Fin ((maxCoreDist (pathGraph 3)) 1 0 0 0 0 + 1)) :
    pathGraphThreeDivisor i j =
      if i.val = 0 then (if j.val = 0 then 0 else 1) else (if j.val = 0 then 2 else 0) := rfl

private lemma coreDist_pathGraph_three (v : Fin 3) :
    (coreDist (pathGraph 3)) 1 0 0 0 0 v = if v = 1 then 1 else 0 := by
  have hconn := connected_pathGraph_three
  have hlam := isRoot_zero_univAdjMatrix_pathGraph_three
  have hd0 : (coreDist (pathGraph 3)) 1 0 0 0 0 0 = 0 :=
    ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 0).mpr
      (by rw [coreVertices_pathGraph_three]; simp)
  have hd2 : (coreDist (pathGraph 3)) 1 0 0 0 0 2 = 0 :=
    ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 2).mpr
      (by rw [coreVertices_pathGraph_three]; simp)
  have hd1_le : (coreDist (pathGraph 3)) 1 0 0 0 0 1 ≤ 1 := by
    simpa [hd0] using (coreDist_le_add_one_of_adj (pathGraph 3)) 1 0 0 0 0 hconn hlam
      (by simp [pathGraph_adj] : (pathGraph 3).Adj 1 0)
  have hd1_ne : (coreDist (pathGraph 3)) 1 0 0 0 0 1 ≠ 0 := fun h0 ↦ by
    have hmem := ((coreDist_eq_zero_iff (pathGraph 3)) 1 0 0 0 0 hconn hlam 1).mp h0
    rw [coreVertices_pathGraph_three] at hmem; simp at hmem
  fin_cases v
  · simpa using hd0
  · change (coreDist (pathGraph 3)) 1 0 0 0 0 1 = 1; omega
  · simpa using hd2

/-- On `pathGraph 3`, the `0`-CDP for the adjacency matrix is equitable with divisor matrix
`pathGraphThreeDivisor` (`[[0, 1], [2, 0]]`). -/
theorem mul_cdpCharMatrix_pathGraph_three :
    (univAdjMatrix (pathGraph 3)) 1 0 0 0 * (cdpCharMatrix (pathGraph 3)) 1 0 0 0 0 =
      (cdpCharMatrix (pathGraph 3)) 1 0 0 0 0 * pathGraphThreeDivisor := by
  rw [mul_cdpCharMatrix_eq_iff_isEquitablePartition, Matrix.isEquitablePartition_iff]
  intro v b
  have hlt : b.val < 2 := Nat.lt_of_lt_of_eq b.isLt (by rw [maxCoreDist_pathGraph_three])
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  rw [Finset.sum_filter, Fin.sum_univ_three]
  simp only [univAdjMatrix_adj, adjMatrix_apply, Fin.ext_iff, cdpIndex_val,
    coreDist_pathGraph_three, pathGraphThreeDivisor_apply]
  rcases hb with hb | hb <;> fin_cases v <;> simp [hb, pathGraph_adj, one_add_one_eq_two]

/-- Characteristic polynomial of `pathGraphThreeDivisor` is `X^2 - 2`. -/
theorem charpoly_divisor_pathGraph_three :
    pathGraphThreeDivisor.charpoly = Polynomial.X ^ 2 - Polynomial.C 2 := by
  let e : Fin ((maxCoreDist (pathGraph 3)) 1 0 0 0 0 + 1) ≃ Fin 2 :=
    finCongr (by rw [maxCoreDist_pathGraph_three])
  rw [← Matrix.charpoly_reindex e pathGraphThreeDivisor, Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, zero_ne_one,
    not_false_eq_true, one_ne_zero, Matrix.reindex_apply, Matrix.submatrix_apply,
    pathGraphThreeDivisor_apply, e, finCongr_symm_apply, Fin.val_cast, Fin.val_zero,
    Fin.val_one, ↓reduceIte, map_zero, sub_zero, map_one, map_ofNat]
  ring

/-- Characteristic polynomial of `(pathGraph 3).univAdjMatrix 1 0 0 0` is `X * (X^2 - 2)`. -/
theorem charpoly_univAdjMatrix_pathGraph_three :
    ((univAdjMatrix (pathGraph 3)) 1 0 0 0).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C 2) := by
  rw [univAdjMatrix_adj, Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, adjMatrix_apply, pathGraph_adj,
    map_ofNat]
  ring

/-- Full `eqCVThm` and `charPolynDiv` witness on `pathGraph 3` at `lam = 0` and `μ = Real.sqrt 2`:
`B.charpoly ∣ A.charpoly`, `m_A(√2) = 1 = m_B(√2)`, `CV_{√2} = Set.univ`, and the `√2`-CDP is
constructed from the `0`-CDP. -/
theorem eqCVThm_witness_pathGraph_three :
    let U := (univAdjMatrix (pathGraph 3)) 1 0 0 0
    let B := pathGraphThreeDivisor
    let μ := Real.sqrt 2
    B.charpoly ∣ U.charpoly ∧ B.charpoly.IsRoot μ ∧
      U.charpoly.roots.count μ = B.charpoly.roots.count μ ∧
      (coreVertices (pathGraph 3)) 1 0 0 0 μ = Set.univ ∧
      (cdpFinpartition (pathGraph 3)) 1 0 0 0 0 ≤ (cdpFinpartition (pathGraph 3)) 1 0 0 0 μ ∧
      (IsConstructibleFrom ((cdpFinpartition (pathGraph 3)) 1 0 0 0 μ))
        ((cdpFinpartition (pathGraph 3)) 1 0 0 0 0) := by
  intro U B μ
  have hsq : μ * μ = 2 := Real.mul_self_sqrt (by norm_num)
  have hBcp :
      B.charpoly = (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C (-μ)) := by
    rw [show B = pathGraphThreeDivisor from rfl, charpoly_divisor_pathGraph_three, ← hsq]
    simp only [map_mul, map_neg]; ring
  have hUcp : U.charpoly = Polynomial.X * B.charpoly := by
    dsimp only [U, B]; rw [charpoly_univAdjMatrix_pathGraph_three, charpoly_divisor_pathGraph_three]
  have hdvd : B.charpoly ∣ U.charpoly :=
    (charpoly_dvd_univAdjMatrix_of_mul_cdpCharMatrix_eq (pathGraph 3)) 1 0 0 0 0
      isRoot_zero_univAdjMatrix_pathGraph_three mul_cdpCharMatrix_pathGraph_three
  have hμ : B.charpoly.IsRoot μ := by simp [hBcp, Polynomial.IsRoot.def]
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by norm_num)
  have hBroots : B.charpoly.roots = {μ, -μ} := by
    have hne : (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C (-μ)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero μ) (Polynomial.X_sub_C_ne_zero (-μ))
    rw [hBcp, Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  have hUroots : U.charpoly.roots = 0 ::ₘ {μ, -μ} := by
    rw [hUcp, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero
      (Matrix.charpoly_monic B).ne_zero), Polynomial.roots_X, hBroots]; rfl
  have hm : U.charpoly.roots.count μ = B.charpoly.roots.count μ := by
    rw [hUroots, hBroots, Multiset.count_cons_of_ne hμ_pos.ne']
  have hAct : eqActiveBlocks B μ = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro i
    let b : Fin ((maxCoreDist (pathGraph 3)) 1 0 0 0 0 + 1) → ℝ :=
      fun j ↦ if j.val = 0 then 1 else μ
    have hBb : B *ᵥ b = μ • b := by
      ext j
      have hlt : j.val < 2 := Nat.lt_of_lt_of_eq j.isLt (by rw [maxCoreDist_pathGraph_three])
      have hj : j.val = 0 ∨ j.val = 1 := by omega
      have hsum : ∀ f : Fin ((maxCoreDist (pathGraph 3)) 1 0 0 0 0 + 1) → ℝ,
          ∑ k, f k = f ⟨0, by rw [maxCoreDist_pathGraph_three]; omega⟩ +
            f ⟨1, by rw [maxCoreDist_pathGraph_three]; omega⟩ := fun f ↦ by
        rw [← Equiv.sum_comp (finCongr (by rw [maxCoreDist_pathGraph_three])).symm,
          Fin.sum_univ_two]; rfl
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, b, B,
        pathGraphThreeDivisor_apply]
      rw [hsum]; rcases hj with hj | hj <;> simp [hj, hsq]
    exact (mem_eqActiveBlocks_iff B μ i).mpr ⟨b, hBb, by
      dsimp only [b]; split_ifs <;> [exact one_ne_zero; exact hμ_pos.ne']⟩
  have hCV : (coreVertices (pathGraph 3)) 1 0 0 0 μ = Set.univ := by
    rw [← (eqCVThm_eq_coreVertices (pathGraph 3)) 1 0 0 0 0 μ connected_pathGraph_three
      isRoot_zero_univAdjMatrix_pathGraph_three mul_cdpCharMatrix_pathGraph_three hμ hm, hAct]
    ext v
    refine ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ Set.mem_iUnion₂.mpr
      ⟨(cdpIndex (pathGraph 3)) 1 0 0 0 0 v, Finset.mem_univ _, by simp [mem_cdpLayerFinset_iff]⟩⟩
  obtain ⟨hle, hconst, -⟩ := (eqCVThm_reconstruct (pathGraph 3)) 1 0 0 0 0 μ
    connected_pathGraph_three (by norm_num) isRoot_zero_univAdjMatrix_pathGraph_three
    mul_cdpCharMatrix_pathGraph_three hμ hm
  exact ⟨hdvd, hμ, hm, hCV, hle, hconst⟩

end ConcreteWitness


end Papers.arxiv_2012_04020
