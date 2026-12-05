module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Chalvidal, Emilie Chouzenoux,
   "Block Distributed Majorize-Minimize Memory Gradient Algorithm and its application to 3D
   image restoration", arXiv:2002.02328 (v1), https://arxiv.org/abs/2002.02328v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RitzProjection
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Block Distributed Quadratic Majorants, Subspace Minimization, and Ablation Operators

This module formalizes the geometric, algebraic, and algorithmic foundations of the Block
Distributed Majorize-Minimize Memory Gradient (`BD3MG`) method of Chalvidal and Chouzenoux
(`arXiv:2002.02328v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2002_02328.blockRestrict`, `blockEmbed`, `blockUpdate`, `blockSlice`,
  `blockGrad`, `principalSubmatrix`: block coordinate operators and Loewner/quadratic bridges.
- `Papers.arxiv_2002_02328.blockQuadMajorant`, `IsBlockQuadraticMajorant`,
  `IsGlobalQuadraticMajorant`, `isGlobalQuadraticMajorant_smul_one_of_lipschitz`,
  `isBlockQuadraticMajorant_smul_one_of_lipschitz`: local and global quadratic majorants.
- `Papers.arxiv_2002_02328.memoryGradMatrix`, `subspaceMinimizerCoeff`, `bd3mgWorkerStep`,
  `literalMinimizerCoeffFinTwo`, `isLeast_blockQuadMajorant_bd3mgWorkerStep`,
  `inner_blockGrad_bd3mgWorkerStep`, `blockQuadMajorant_add_bd3mgWorkerStep`,
  `norm_blockGrad_le_mul_norm_bd3mgWorkerStep`: repaired Ritz–Galerkin subspace minimization.
- `Papers.arxiv_2002_02328.CFoldDisjointBlocks`, `PairwiseDisjointBlocks`, `activeUnion`,
  `masterUpdateBlocks`, `MasterState`, `initMasterState`, `masterStep`,
  `masterState_booking_invariant`, `delayedReadVec`, `paperLatencyDelay`,
  `IsSubspaceBD3MGSequence`, `isSubspaceBD3MGSequence_of_masterStep`: Master/Worker execution and
  zero-latency booked-block invariant.
- `Papers.arxiv_2002_02328.IsSmoothSemialgebraicObjective`, `HasBoundedActiveUnionDelay`,
  `HasEssentialCyclicBlocks`, `gammaMatrix`, `HasLiteralMajorantCurvature`,
  `HasMajorantCurvatureSqrt`: smoothness, semialgebraicity, delay, and curvature predicates.
- `Papers.arxiv_2002_02328.asyncGDStep`, `asyncCGStep`, `asyncCGStep_eq_asyncGDStep`,
  `asyncMMStep`, `asyncMMStep_eq_full_ritzProjection`,
  `exists_anisotropic_bd3mgWorkerStep_strict_memory_gain`: §3.2 ablations.

## Source correspondence

- `main.tex` (§2.1–§2.3, lines 135–224): block operators,
  , , , ,
  , .
- `main.tex` (§2.4–§2.5, lines 247–299): ,
  , , .
- `Implementation.tex` (§3.2, ,
  lines 34–59): `Async-GD`, `Async-CG`, `Async-MM`, and anisotropic memory-gain comparison.

## Formalization Notes

In `main.tex`:
- `\eqref{eq:disj}` (line 159) and  (line 184) write $\bigcap_c
  \mathcal{S}_c^k = \emptyset$, whereas Master Step (3) (line 201) enforces pairwise disjointness
  (`PairwiseDisjointBlocks`); both are formalized.
- `\eqref{eq:minimizer}` (line 170) and  Steps (4), (6) (lines 219–220)
  omit the minus sign and transposes on $\mathcal{D}_{(\mathcal{S})}(x)$; `subspaceMinimizerCoeff`
  and `bd3mgWorkerStep` formalize the repaired Ritz–Galerkin step alongside
  `literalMinimizerCoeffFinTwo`.
- Line 249 states $f(x^{k+1}) \le Q_{(\mathcal{S}_c^k)}(x^{k+1}_{(\mathcal{S}_c^k)},
  x^{k,\delta_k})$ asynchronously; `\eqref{Eq_PropMaj}` directly gives slice majorization
  `blockSlice_bd3mg_le_self`, recovering $f(x^{k+1}) \le f(x^k)$ when $\delta_k = 0$ (line 264).
- Assumptions 2 and 3 (, , lines 282–299) are accompanied by both
  literal (`HasBoundedActiveUnionDelay`, `HasLiteralMajorantCurvature`) and updated-block
  (`HasEssentialCyclicBlocks`, `HasMajorantCurvatureSqrt`) predicates.
-/

@[expose] public section

open scoped Matrix InnerProductSpace MatrixOrder Gradient NNReal

namespace Papers.arxiv_2002_02328

/-! ### 1. Block Coordinate Operators -/

section BlockOperators

variable {N : ℕ}

/-- Coordinate restriction `x_{(S)} ∈ ℝ^{|S|}` of `x : EuclideanSpace ℝ (Fin N)` to `S`. -/
def blockRestrict (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun i : S ↦ x.ofLp i.1

theorem blockRestrict_def (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    blockRestrict S x = WithLp.toLp 2 fun i : S ↦ x.ofLp i.1 := rfl
@[simp, grind =] theorem blockRestrict_ofLp (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (i : S) : (blockRestrict S x).ofLp i = x.ofLp i.1 := rfl
@[simp, grind =] theorem blockRestrict_zero (S : Finset (Fin N)) :
    blockRestrict S (0 : EuclideanSpace ℝ (Fin N)) = 0 := by ext i; rfl
@[simp, grind =] theorem blockRestrict_add (S : Finset (Fin N)) (x y : EuclideanSpace ℝ (Fin N)) :
    blockRestrict S (x + y) = blockRestrict S x + blockRestrict S y := by ext i; rfl
@[simp, grind =] theorem blockRestrict_sub (S : Finset (Fin N)) (x y : EuclideanSpace ℝ (Fin N)) :
    blockRestrict S (x - y) = blockRestrict S x - blockRestrict S y := by ext i; rfl
@[simp, grind =] theorem blockRestrict_neg (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    blockRestrict S (-x) = -blockRestrict S x := by ext i; rfl
@[simp, grind =] theorem blockRestrict_smul (S : Finset (Fin N)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : blockRestrict S (c • x) = c • blockRestrict S x := by
  ext i; rfl

/-- Continuous linear map packaging `blockRestrict S`. -/
noncomputable def blockRestrictCLM (S : Finset (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ S :=
  LinearMap.toContinuousLinearMap
    { toFun := blockRestrict S, map_add' := blockRestrict_add S, map_smul' := blockRestrict_smul S }

@[simp, grind =] theorem blockRestrictCLM_apply (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : blockRestrictCLM S x = blockRestrict S x := rfl

/-- Squared norm of `blockRestrict S x` as a coordinate sum over `S`. -/
theorem norm_blockRestrict_sq (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    ‖blockRestrict S x‖ ^ 2 = ∑ j ∈ S, ‖x.ofLp j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_coe_sort S fun j ↦ ‖x.ofLp j‖ ^ 2

/-- Restricting a vector to a coordinate block does not increase its Euclidean norm. -/
theorem norm_blockRestrict_le (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    ‖blockRestrict S x‖ ≤ ‖x‖ := by
  have hsq : ‖blockRestrict S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_blockRestrict_sq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (blockRestrict S x), norm_nonneg x]

/-- Zero-padded coordinate embedding of `v : EuclideanSpace ℝ S` into `EuclideanSpace ℝ (Fin N)`. -/
def blockEmbed (S : Finset (Fin N)) (v : EuclideanSpace ℝ S) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦ if hj : j ∈ S then v.ofLp ⟨j, hj⟩ else 0

theorem blockEmbed_def (S : Finset (Fin N)) (v : EuclideanSpace ℝ S) :
    blockEmbed S v = WithLp.toLp 2 fun j : Fin N ↦ if hj : j ∈ S then v.ofLp ⟨j, hj⟩ else 0 := rfl
@[simp, grind =] theorem blockEmbed_ofLp_of_mem (S : Finset (Fin N)) (v : EuclideanSpace ℝ S)
    {j : Fin N} (hj : j ∈ S) : (blockEmbed S v).ofLp j = v.ofLp ⟨j, hj⟩ := by
  simp [blockEmbed_def, hj]
@[simp, grind =] theorem blockEmbed_ofLp_of_notMem (S : Finset (Fin N)) (v : EuclideanSpace ℝ S)
    {j : Fin N} (hj : j ∉ S) : (blockEmbed S v).ofLp j = 0 := by simp [blockEmbed_def, hj]
@[simp, grind =] theorem blockEmbed_zero (S : Finset (Fin N)) :
    blockEmbed S (0 : EuclideanSpace ℝ S) = 0 := by ext j; by_cases hj : j ∈ S <;> simp [hj]
@[simp, grind =] theorem blockEmbed_add (S : Finset (Fin N)) (u v : EuclideanSpace ℝ S) :
    blockEmbed S (u + v) = blockEmbed S u + blockEmbed S v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]
@[simp, grind =] theorem blockEmbed_sub (S : Finset (Fin N)) (u v : EuclideanSpace ℝ S) :
    blockEmbed S (u - v) = blockEmbed S u - blockEmbed S v := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]
@[simp, grind =] theorem blockEmbed_neg (S : Finset (Fin N)) (v : EuclideanSpace ℝ S) :
    blockEmbed S (-v) = -blockEmbed S v := by ext j; by_cases hj : j ∈ S <;> simp [hj]
@[simp, grind =] theorem blockEmbed_smul (S : Finset (Fin N)) (c : ℝ) (v : EuclideanSpace ℝ S) :
    blockEmbed S (c • v) = c • blockEmbed S v := by ext j; by_cases hj : j ∈ S <;> simp [hj]

/-- Continuous linear map packaging `blockEmbed S`. -/
noncomputable def blockEmbedCLM (S : Finset (Fin N)) :
    EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := blockEmbed S, map_add' := blockEmbed_add S, map_smul' := blockEmbed_smul S }

@[simp, grind =] theorem blockEmbedCLM_apply (S : Finset (Fin N)) (v : EuclideanSpace ℝ S) :
    blockEmbedCLM S v = blockEmbed S v := rfl
@[simp, grind =] theorem blockRestrict_blockEmbed (S : Finset (Fin N)) (v : EuclideanSpace ℝ S) :
    blockRestrict S (blockEmbed S v) = v := by ext ⟨j, hj⟩; simp [hj]

/-- Adjointness of `blockRestrict` and `blockEmbed` with `blockEmbed` on the right. -/
theorem inner_blockEmbed_right (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ S) : ⟪x, blockEmbed S v⟫_ℝ = ⟪blockRestrict S x, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', RCLike.conj_to_real]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · exact (Finset.sum_coe_sort S fun j ↦ _).symm.trans
      (Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj])
  · intro j _ hj; simp [hj]

/-- Adjointness of `blockEmbed` and `blockRestrict` with `blockEmbed` on the left. -/
theorem inner_blockEmbed_left (S : Finset (Fin N)) (v : EuclideanSpace ℝ S)
    (x : EuclideanSpace ℝ (Fin N)) : ⟪blockEmbed S v, x⟫_ℝ = ⟪v, blockRestrict S x⟫_ℝ := by
  rw [real_inner_comm, inner_blockEmbed_right, real_inner_comm]

/-- Zero-padded block embedding is an isometry. -/
@[simp, grind =] theorem norm_blockEmbed (S : Finset (Fin N)) (v : EuclideanSpace ℝ S) :
    ‖blockEmbed S v‖ = ‖v‖ := by
  have hsq : ‖blockEmbed S v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_blockEmbed_right, blockRestrict_blockEmbed,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (blockEmbed S v), norm_nonneg v]

/-- Restricting an embedded vector to a disjoint block yields `0`. -/
theorem blockRestrict_blockEmbed_of_disjoint {S₁ S₂ : Finset (Fin N)} (hdisj : Disjoint S₁ S₂)
    (v₂ : EuclideanSpace ℝ S₂) : blockRestrict S₁ (blockEmbed S₂ v₂) = 0 := by
  ext ⟨j, hj₁⟩; simp [Finset.disjoint_left.mp hdisj hj₁]

/-- Embeddings supported on disjoint coordinate blocks are orthogonal. -/
theorem inner_blockEmbed_of_disjoint {S₁ S₂ : Finset (Fin N)} (hdisj : Disjoint S₁ S₂)
    (v₁ : EuclideanSpace ℝ S₁) (v₂ : EuclideanSpace ℝ S₂) :
    ⟪blockEmbed S₁ v₁, blockEmbed S₂ v₂⟫_ℝ = 0 := by
  rw [inner_blockEmbed_left, blockRestrict_blockEmbed_of_disjoint hdisj, inner_zero_right]

private lemma sum_biUnion_le_sum_of_nonneg {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (B : ι → Finset α) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ I.biUnion B, g a ≤ ∑ i ∈ I, ∑ a ∈ B i, g a := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ a ∈ B i ∪ s.biUnion B, g a ≤ ∑ a ∈ B i, g a + ∑ a ∈ s.biUnion B, g a := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg fun a (_ : a ∈ B i ∩ s.biUnion B) ↦ hg a]
    linarith

/-- Squared-norm covering inequality when blocks `(B i)_{i ∈ I}` cover `Fin N`. -/
theorem norm_sq_le_sum_norm_blockRestrict_sq {ι : Type*} (I : Finset ι)
    (B : ι → Finset (Fin N)) (hcov : (Finset.univ : Finset (Fin N)) ⊆ I.biUnion B)
    (x : EuclideanSpace ℝ (Fin N)) : ‖x‖ ^ 2 ≤ ∑ i ∈ I, ‖blockRestrict (B i) x‖ ^ 2 := by
  calc ‖x‖ ^ 2 = ∑ j : Fin N, ‖x.ofLp j‖ ^ 2 := EuclideanSpace.norm_sq_eq x
    _ ≤ ∑ j ∈ I.biUnion B, ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ i ∈ I, ∑ j ∈ B i, ‖x.ofLp j‖ ^ 2 := sum_biUnion_le_sum_of_nonneg I B fun _ ↦ sq_nonneg _
    _ = ∑ i ∈ I, ‖blockRestrict (B i) x‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (norm_blockRestrict_sq (B i) x).symm

/-- Norm covering inequality when blocks `(B i)_{i ∈ I}` cover `Fin N`. -/
theorem norm_le_sum_norm_blockRestrict {ι : Type*} (I : Finset ι)
    (B : ι → Finset (Fin N)) (hcov : (Finset.univ : Finset (Fin N)) ⊆ I.biUnion B)
    (x : EuclideanSpace ℝ (Fin N)) : ‖x‖ ≤ ∑ i ∈ I, ‖blockRestrict (B i) x‖ := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i ∈ I, ‖blockRestrict (B i) x‖) ^ 2 :=
    (norm_sq_le_sum_norm_blockRestrict_sq I B hcov x).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
  nlinarith [norm_nonneg x,
    Finset.sum_nonneg fun i (_ : i ∈ I) ↦ norm_nonneg (blockRestrict (B i) x)]

/-- In-place block coordinate update `x + blockEmbed S d` leaving off-block coordinates fixed. -/
def blockUpdate (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (d : EuclideanSpace ℝ S) :
    EuclideanSpace ℝ (Fin N) := x + blockEmbed S d
theorem blockUpdate_def (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (d : EuclideanSpace ℝ S) : blockUpdate S x d = x + blockEmbed S d := rfl
@[simp, grind =] theorem blockUpdate_zero (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    blockUpdate S x 0 = x := by simp [blockUpdate_def]
@[simp, grind =] theorem blockUpdate_ofLp_of_mem (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (d : EuclideanSpace ℝ S) {j : Fin N} (hj : j ∈ S) :
    (blockUpdate S x d).ofLp j = x.ofLp j + d.ofLp ⟨j, hj⟩ := by simp [blockUpdate_def, hj]
@[simp, grind =] theorem blockUpdate_ofLp_of_notMem (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (d : EuclideanSpace ℝ S) {j : Fin N} (hj : j ∉ S) :
    (blockUpdate S x d).ofLp j = x.ofLp j := by simp [blockUpdate_def, hj]
@[simp, grind =] theorem blockRestrict_blockUpdate_self (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (d : EuclideanSpace ℝ S) :
    blockRestrict S (blockUpdate S x d) = blockRestrict S x + d := by
  rw [blockUpdate_def, blockRestrict_add, blockRestrict_blockEmbed]
@[simp, grind =] theorem blockUpdate_sub_self (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N))
    (d : EuclideanSpace ℝ S) : blockUpdate S x d - x = blockEmbed S d :=
  add_sub_cancel_left x (blockEmbed S d)
/-- Euclidean norm of the block-update increment equals the block increment norm. -/
@[grind =] theorem norm_blockUpdate_sub_self (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (d : EuclideanSpace ℝ S) :
    ‖blockUpdate S x d - x‖ = ‖d‖ := by rw [blockUpdate_sub_self, norm_blockEmbed]
/-- Updating a disjoint coordinate block `S₂` leaves the restriction to `S₁` unchanged. -/
theorem blockRestrict_blockUpdate_of_disjoint {S₁ S₂ : Finset (Fin N)} (hdisj : Disjoint S₁ S₂)
    (x : EuclideanSpace ℝ (Fin N)) (d : EuclideanSpace ℝ S₂) :
    blockRestrict S₁ (blockUpdate S₂ x d) = blockRestrict S₁ x := by
  rw [blockUpdate_def, blockRestrict_add, blockRestrict_blockEmbed_of_disjoint hdisj, add_zero]

/-- Coordinate-slice functional `f_{(S)}(v; x̃)` fixing coordinates outside `S` to `x̃`. -/
def blockSlice (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (xTilde : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ S) : ℝ :=
  f (blockUpdate S xTilde (v - blockRestrict S xTilde))
theorem blockSlice_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (xTilde : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ S) :
    blockSlice f S xTilde v = f (blockUpdate S xTilde (v - blockRestrict S xTilde)) := rfl
@[simp, grind =] theorem blockSlice_self (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (xTilde : EuclideanSpace ℝ (Fin N)) :
    blockSlice f S xTilde (blockRestrict S xTilde) = f xTilde := by simp [blockSlice_def]
@[simp, grind =] theorem blockSlice_add_eq (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (xTilde : EuclideanSpace ℝ (Fin N)) (d : EuclideanSpace ℝ S) :
    blockSlice f S xTilde (blockRestrict S xTilde + d) = f (blockUpdate S xTilde d) := by
  rw [blockSlice_def, add_sub_cancel_left]

/-- Block gradient `∇_{(S)} f(x) ∈ ℝ^{|S|}`, the `S`-restriction of `gradient f x`. -/
noncomputable def blockGrad (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ S := blockRestrict S (gradient f x)
theorem blockGrad_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : blockGrad f S x = blockRestrict S (gradient f x) := rfl
@[simp, grind =] theorem blockGrad_ofLp (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (i : S) :
    (blockGrad f S x).ofLp i = (gradient f x).ofLp i.1 := rfl
/-- The Euclidean norm of `blockGrad f S x` never exceeds the full gradient norm `‖gradient f x‖`.
-/
theorem norm_blockGrad_le (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : ‖blockGrad f S x‖ ≤ ‖gradient f x‖ :=
  norm_blockRestrict_le S (gradient f x)

/-- If `f` is differentiable at `x`, `blockSlice f S x` has gradient `blockGrad f S x` at
`blockRestrict S x`. -/
theorem hasGradientAt_blockSlice_self {f : EuclideanSpace ℝ (Fin N) → ℝ} (S : Finset (Fin N))
    {x : EuclideanSpace ℝ (Fin N)} (hf : DifferentiableAt ℝ f x) :
    HasGradientAt (blockSlice f S x) (blockGrad f S x) (blockRestrict S x) := by
  let x₀ := x - blockEmbed S (blockRestrict S x)
  let g : EuclideanSpace ℝ S → EuclideanSpace ℝ (Fin N) := fun v ↦ x₀ + blockEmbedCLM S v
  have hg_eq : ∀ v, g v = blockUpdate S x (v - blockRestrict S x) := fun v ↦ by
    simp only [g, x₀, blockUpdate_def, blockEmbedCLM_apply, blockEmbed_sub]; abel
  have hg_fderiv : HasFDerivAt g (blockEmbedCLM S) (blockRestrict S x) := by
    have hadd := (hasFDerivAt_const x₀ (blockRestrict S x)).add (blockEmbedCLM S).hasFDerivAt
    rwa [zero_add] at hadd
  have hfg_x : HasFDerivAt f (fderiv ℝ f x) (g (blockRestrict S x)) := by
    have hg_self : g (blockRestrict S x) = x := by rw [hg_eq, sub_self, blockUpdate_zero]
    rw [hg_self]; exact hf.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hfg_x.comp (blockRestrict S x) hg_fderiv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ ?_)).congr_fderiv ?_
  · simp [Function.comp_apply, blockSlice_def, hg_eq]
  · ext v; rw [ContinuousLinearMap.comp_apply, blockEmbedCLM_apply, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      inner_blockEmbed_right, blockGrad_def]

/-- Principal submatrix `A_{(S)} ∈ ℝ^{|S| × |S|}` of `A : Matrix (Fin N) (Fin N) ℝ` on `S`. -/
def principalSubmatrix (A : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) : Matrix S S ℝ :=
  A.submatrix Subtype.val Subtype.val
theorem principalSubmatrix_def (A : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) :
    principalSubmatrix A S = A.submatrix Subtype.val Subtype.val := rfl
@[simp, grind =] theorem principalSubmatrix_apply (A : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N)) (i j : S) : principalSubmatrix A S i j = A i.1 j.1 := rfl
@[simp, grind =] theorem principalSubmatrix_zero (S : Finset (Fin N)) :
    principalSubmatrix (0 : Matrix (Fin N) (Fin N) ℝ) S = 0 := rfl
@[simp, grind =] theorem principalSubmatrix_one (S : Finset (Fin N)) :
    principalSubmatrix (1 : Matrix (Fin N) (Fin N) ℝ) S = 1 :=
  Matrix.submatrix_one Subtype.val Subtype.val_injective
@[simp, grind =] theorem principalSubmatrix_add (A B : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N)) :
    principalSubmatrix (A + B) S = principalSubmatrix A S + principalSubmatrix B S := rfl
@[simp, grind =] theorem principalSubmatrix_sub (A B : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N)) :
    principalSubmatrix (A - B) S = principalSubmatrix A S - principalSubmatrix B S := rfl
@[simp, grind =] theorem principalSubmatrix_smul (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N)) : principalSubmatrix (c • A) S = c • principalSubmatrix A S := rfl
@[simp, grind =] theorem principalSubmatrix_transpose (A : Matrix (Fin N) (Fin N) ℝ)
    (S : Finset (Fin N)) : (principalSubmatrix A S)ᵀ = principalSubmatrix Aᵀ S := rfl
/-- Every principal submatrix of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_principalSubmatrix {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef)
    (S : Finset (Fin N)) : (principalSubmatrix A S).PosSemidef := hA.submatrix Subtype.val
/-- Every principal submatrix of a positive definite matrix is positive definite. -/
theorem posDef_principalSubmatrix {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (S : Finset (Fin N)) : (principalSubmatrix A S).PosDef := hA.submatrix Subtype.val_injective
/-- Taking a principal submatrix preserves the Loewner partial order on matrices. -/
theorem principalSubmatrix_mono {A B : Matrix (Fin N) (Fin N) ℝ} (hAB : A ≤ B)
    (S : Finset (Fin N)) : principalSubmatrix A S ≤ principalSubmatrix B S := by
  rw [Matrix.le_iff] at hAB ⊢; rw [← principalSubmatrix_sub]
  exact posSemidef_principalSubmatrix hAB S

/-- Quadratic-form bridge between `A` on `blockEmbed S v` and `principalSubmatrix A S` on `v`. -/
theorem dotProduct_mulVec_blockEmbed (A : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N))
    (v : EuclideanSpace ℝ S) : (blockEmbed S v).ofLp ⬝ᵥ (A *ᵥ (blockEmbed S v).ofLp) =
      v.ofLp ⬝ᵥ (principalSubmatrix A S *ᵥ v.ofLp) := by
  have hmul : ∀ i : S, (A *ᵥ (blockEmbed S v).ofLp) i.1 =
      (principalSubmatrix A S *ᵥ v.ofLp) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, principalSubmatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact (Finset.sum_coe_sort S fun j ↦ _).symm.trans
        (Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj])
    · intro j _ hj; simp [hj]
  simp only [dotProduct]; rw [← Finset.sum_subset (Finset.subset_univ S)]
  · exact (Finset.sum_coe_sort S fun i ↦ _).symm.trans
      (Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [hi, hmul ⟨i, hi⟩])
  · intro i _ hi; simp [hi]
/-- Quadratic energy of a zero-extended block vector equals principal-submatrix energy. -/
@[grind =] theorem energyQuad_blockEmbed (A : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N))
    (v : EuclideanSpace ℝ S) : Matrix.energyQuad A (blockEmbed S v).ofLp =
      Matrix.energyQuad (principalSubmatrix A S) v.ofLp := dotProduct_mulVec_blockEmbed A S v
end BlockOperators

/-! ### 2. Block and Global Quadratic Majorants -/

section QuadraticMajorants

variable {N : ℕ}

/-- Block quadratic majorant `Q_{(S)}(v, x̃)` around `x̃` on block `S` with metric `AS`. -/
noncomputable def blockQuadMajorant (f : EuclideanSpace ℝ (Fin N) → ℝ) {S : Finset (Fin N)}
    (AS : Matrix S S ℝ) (xTilde : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ S) : ℝ :=
  f xTilde + ⟪blockGrad f S xTilde, v - blockRestrict S xTilde⟫_ℝ +
    (1 / 2 : ℝ) * Matrix.energyQuad AS (v - blockRestrict S xTilde).ofLp
theorem blockQuadMajorant_def (f : EuclideanSpace ℝ (Fin N) → ℝ) {S : Finset (Fin N)}
    (AS : Matrix S S ℝ) (xTilde : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ S) :
    blockQuadMajorant f AS xTilde v =
      f xTilde + ⟪blockGrad f S xTilde, v - blockRestrict S xTilde⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.energyQuad AS (v - blockRestrict S xTilde).ofLp := rfl
@[simp, grind =] theorem blockQuadMajorant_self (f : EuclideanSpace ℝ (Fin N) → ℝ)
    {S : Finset (Fin N)} (AS : Matrix S S ℝ) (xTilde : EuclideanSpace ℝ (Fin N)) :
    blockQuadMajorant f AS xTilde (blockRestrict S xTilde) = f xTilde := by
  simp [blockQuadMajorant_def]
@[simp, grind =] theorem blockQuadMajorant_add_eq (f : EuclideanSpace ℝ (Fin N) → ℝ)
    {S : Finset (Fin N)} (AS : Matrix S S ℝ) (xTilde : EuclideanSpace ℝ (Fin N))
    (d : EuclideanSpace ℝ S) : blockQuadMajorant f AS xTilde (blockRestrict S xTilde + d) =
      f xTilde + ⟪blockGrad f S xTilde, d⟫_ℝ + (1 / 2 : ℝ) * Matrix.energyQuad AS d.ofLp := by
  rw [blockQuadMajorant_def, add_sub_cancel_left]

/-- Family of symmetric positive-definite block quadratic majorants `A S x̃` for `f`. -/
def IsBlockQuadraticMajorant (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ) : Prop :=
  (∀ S xTilde, (A S xTilde).PosDef) ∧
    ∀ S xTilde v, blockSlice f S xTilde v ≤ blockQuadMajorant f (A S xTilde) xTilde v
theorem isBlockQuadraticMajorant_def (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ) :
    IsBlockQuadraticMajorant f A = ((∀ S xTilde, (A S xTilde).PosDef) ∧
      ∀ S xTilde v, blockSlice f S xTilde v ≤ blockQuadMajorant f (A S xTilde) xTilde v) := rfl
@[simp, grind =] theorem isBlockQuadraticMajorant_iff {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ} :
    IsBlockQuadraticMajorant f A ↔ (∀ S xTilde, (A S xTilde).PosDef) ∧
      ∀ S xTilde v, blockSlice f S xTilde v ≤ blockQuadMajorant f (A S xTilde) xTilde v := Iff.rfl

/-- Global symmetric positive-definite quadratic majorant `Afull` of `f` on `ℝ^N`. -/
def IsGlobalQuadraticMajorant (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (Afull : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  (∀ xTilde, (Afull xTilde).PosDef) ∧ ∀ xTilde y,
    f y ≤ f xTilde + ⟪gradient f xTilde, y - xTilde⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.energyQuad (Afull xTilde) (y - xTilde).ofLp
theorem isGlobalQuadraticMajorant_def (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (Afull : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ) :
    IsGlobalQuadraticMajorant f Afull = ((∀ xTilde, (Afull xTilde).PosDef) ∧ ∀ xTilde y,
      f y ≤ f xTilde + ⟪gradient f xTilde, y - xTilde⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.energyQuad (Afull xTilde) (y - xTilde).ofLp) := rfl
@[simp, grind =] theorem isGlobalQuadraticMajorant_iff {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {Afull : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} :
    IsGlobalQuadraticMajorant f Afull ↔ (∀ xTilde, (Afull xTilde).PosDef) ∧ ∀ xTilde y,
      f y ≤ f xTilde + ⟪gradient f xTilde, y - xTilde⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.energyQuad (Afull xTilde) (y - xTilde).ofLp := Iff.rfl

/-- Extracting principal submatrices turns any `IsGlobalQuadraticMajorant` into an
`IsBlockQuadraticMajorant`. -/
theorem IsGlobalQuadraticMajorant.isBlockQuadraticMajorant {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {Afull : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hA : IsGlobalQuadraticMajorant f Afull) :
    IsBlockQuadraticMajorant f (fun S xTilde ↦ principalSubmatrix (Afull xTilde) S) := by
  refine ⟨fun S xTilde ↦ posDef_principalSubmatrix (hA.1 xTilde) S, fun S xTilde v ↦ ?_⟩
  have hmaj := hA.2 xTilde (blockUpdate S xTilde (v - blockRestrict S xTilde))
  rwa [blockUpdate_sub_self, inner_blockEmbed_right, energyQuad_blockEmbed] at hmaj

/-- Standard descent inequality for a differentiable function with `Lnn`-Lipschitz gradient. -/
theorem le_add_inner_gradient_add_half_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {Lnn : ℝ≥0}
    (hf : Differentiable ℝ f) (hLip : LipschitzWith Lnn (gradient f)) (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + ((Lnn : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  let d : E := y - x; let g₀ : ℝ := ⟪gradient f x, d⟫_ℝ
  let φ : ℝ → ℝ := fun t ↦ (f x + t * g₀ + ((Lnn : ℝ) / 2) * t ^ 2 * ‖d‖ ^ 2) - f (x + t • d)
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (⟪gradient f x - gradient f (x + t • d), d⟫_ℝ + (Lnn : ℝ) * t * ‖d‖ ^ 2) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      have hsmul : HasDerivAt (fun s : ℝ ↦ s • d) ((1 : ℝ) • d) t := (hasDerivAt_id t).smul_const d
      rw [one_smul] at hsmul; exact hsmul.const_add x
    have hf_comp : HasDerivAt (fun s : ℝ ↦ f (x + s • d)) ⟪gradient f (x + t • d), d⟫_ℝ t := by
      have hfd := (hf (x + t • d)).hasFDerivAt.comp_hasDerivAt t hline
      rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hfd
    have h1 : HasDerivAt (fun s : ℝ ↦ f x + s * g₀) g₀ t := by
      have hm : HasDerivAt (fun s : ℝ ↦ s * g₀) (1 * g₀) t := (hasDerivAt_id t).mul_const g₀
      rw [one_mul] at hm; exact hm.const_add (f x)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((Lnn : ℝ) / 2) * s ^ 2 * ‖d‖ ^ 2)
        ((Lnn : ℝ) * t * ‖d‖ ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1; norm_num
      convert (hp.const_mul ((Lnn : ℝ) / 2)).mul_const (‖d‖ ^ 2) using 1; ring
    convert (h1.add h2).sub hf_comp using 1
    dsimp only [g₀]; rw [inner_sub_left]; ring
  have hφ_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ ⟪gradient f x - gradient f (x + t • d), d⟫_ℝ + (Lnn : ℝ) * t * ‖d‖ ^ 2 := by
    intro t ht
    have hcs := (abs_le.mp (abs_real_inner_le_norm (gradient f x - gradient f (x + t • d)) d)).1
    have hgrad_lip : ‖gradient f x - gradient f (x + t • d)‖ ≤ (Lnn : ℝ) * t * ‖d‖ := by
      calc ‖gradient f x - gradient f (x + t • d)‖
          = dist (gradient f x) (gradient f (x + t • d)) := (dist_eq_norm _ _).symm
        _ ≤ (Lnn : ℝ) * dist x (x + t • d) := hLip.dist_le_mul x (x + t • d)
        _ = (Lnn : ℝ) * (t * ‖d‖) := by
            rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
        _ = (Lnn : ℝ) * t * ‖d‖ := by ring
    nlinarith [mul_le_mul_of_nonneg_right hgrad_lip (norm_nonneg d)]
  have hmono : MonotoneOn φ (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt) (fun t ht ↦ hφ_nonneg t (interior_subset ht))
  have h01 : φ 0 ≤ φ 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = (f x + ⟪gradient f x, y - x⟫_ℝ + ((Lnn : ℝ) / 2) * ‖y - x‖ ^ 2) - f y := by
    simp [φ, g₀, d]
  linarith

/-- Quadratic energy of a scalar multiple of the identity matrix equals `α * ‖v‖ ^ 2`. -/
@[grind =] theorem energyQuad_smul_one {I : Type*} [Fintype I] [DecidableEq I] (α : ℝ)
    (v : EuclideanSpace ℝ I) :
    Matrix.energyQuad (α • (1 : Matrix I I ℝ)) v.ofLp = α * ‖v‖ ^ 2 := by
  rw [Matrix.energyQuad_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]

/-- Isotropic global quadratic majorant from Lipschitz continuity of `gradient f`. -/
theorem isGlobalQuadraticMajorant_smul_one_of_lipschitz {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {Lnn : ℝ≥0} {α : ℝ} (hf : Differentiable ℝ f) (hLip : LipschitzWith Lnn (gradient f))
    (hα_pos : 0 < α) (hLα : (Lnn : ℝ) ≤ α) :
    IsGlobalQuadraticMajorant f (fun _ ↦ α • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  refine ⟨fun _ ↦ Matrix.PosDef.smul Matrix.PosDef.one hα_pos, fun xTilde y ↦ ?_⟩
  rw [energyQuad_smul_one]
  nlinarith [le_add_inner_gradient_add_half_lipschitz hf hLip xTilde y, sq_nonneg ‖y - xTilde‖]

/-- Isotropic block quadratic majorant from Lipschitz continuity of `gradient f`. -/
theorem isBlockQuadraticMajorant_smul_one_of_lipschitz {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {Lnn : ℝ≥0} {α : ℝ} (hf : Differentiable ℝ f) (hLip : LipschitzWith Lnn (gradient f))
    (hα_pos : 0 < α) (hLα : (Lnn : ℝ) ≤ α) :
    IsBlockQuadraticMajorant f (fun S _ ↦ α • (1 : Matrix S S ℝ)) := by
  simpa only [principalSubmatrix_smul, principalSubmatrix_one] using
    (isGlobalQuadraticMajorant_smul_one_of_lipschitz hf hLip hα_pos hLα).isBlockQuadraticMajorant

end QuadraticMajorants

/-! ### 3. Subspace Minimization via `Matrix.ritzCoeff` and `Matrix.ritzProjection` -/

section SubspaceMinimization

variable {N : ℕ}

/-- Two-column memory-gradient search matrix `D_{(S)}(x) = [-∇_{(S)} f(x) | d_{(S)}]`. -/
noncomputable def memoryGradMatrix (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) : Matrix S (Fin 2) ℝ :=
  Matrix.of fun (i : S) (j : Fin 2) ↦ if j = 0 then -(blockGrad f S x).ofLp i else dMem.ofLp i
theorem memoryGradMatrix_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) :
    memoryGradMatrix f S x dMem = Matrix.of fun (i : S) (j : Fin 2) ↦
      if j = 0 then -(blockGrad f S x).ofLp i else dMem.ofLp i := rfl
@[simp, grind =] theorem memoryGradMatrix_apply_zero (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) (i : S) :
    memoryGradMatrix f S x dMem i 0 = -(blockGrad f S x).ofLp i := rfl
@[simp, grind =] theorem memoryGradMatrix_apply_one (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) (i : S) :
    memoryGradMatrix f S x dMem i 1 = dMem.ofLp i := rfl
/-- Linear-combination formula for multiplying `memoryGradMatrix f S x dMem` by `u : Fin 2 → ℝ`. -/
theorem memoryGradMatrix_mulVec (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) (u : Fin 2 → ℝ) :
    memoryGradMatrix f S x dMem *ᵥ u = -(u 0 • (blockGrad f S x).ofLp) + u 1 • dMem.ofLp := by
  ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, memoryGradMatrix_apply_zero,
    memoryGradMatrix_apply_one, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
@[simp, grind =] theorem memoryGradMatrix_mulVec_e0 (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) :
    memoryGradMatrix f S x dMem *ᵥ ![1, 0] = -(blockGrad f S x).ofLp := by
  rw [memoryGradMatrix_mulVec]; simp
@[simp, grind =] theorem memoryGradMatrix_mulVec_e1 (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) :
    memoryGradMatrix f S x dMem *ᵥ ![0, 1] = dMem.ofLp := by
  rw [memoryGradMatrix_mulVec]; simp
/-- Action of `(memoryGradMatrix f S x dMem)ᵀ` via dot products with `-∇_{(S)} f(x)` and `dMem`. -/
theorem memoryGradMatrix_transpose_mulVec (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) (v : S → ℝ) :
    (memoryGradMatrix f S x dMem)ᵀ *ᵥ v = ![-(blockGrad f S x).ofLp ⬝ᵥ v, dMem.ofLp ⬝ᵥ v] := by
  ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct]

/-- Repaired 2-vector minimizer coefficients solving `min_{u ∈ ℝ^2} Q_{(S)}(x_{(S)} + D u, x)`. -/
noncomputable def subspaceMinimizerCoeff (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (AS : Matrix S S ℝ) (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) : Fin 2 → ℝ :=
  -Matrix.ritzCoeff AS (memoryGradMatrix f S x dMem) (blockGrad f S x).ofLp
theorem subspaceMinimizerCoeff_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (AS : Matrix S S ℝ) (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) :
    subspaceMinimizerCoeff f S AS x dMem =
      -Matrix.ritzCoeff AS (memoryGradMatrix f S x dMem) (blockGrad f S x).ofLp := rfl

/-- Repaired `BD3MG` worker subspace increment `d'_{(S)} ∈ ℝ^{|S|}` via `Matrix.ritzProjection`. -/
noncomputable def bd3mgWorkerStep (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (AS : Matrix S S ℝ) (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) :
    EuclideanSpace ℝ S :=
  WithLp.toLp 2 (-Matrix.ritzProjection AS (memoryGradMatrix f S x dMem) (blockGrad f S x).ofLp)
theorem bd3mgWorkerStep_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (AS : Matrix S S ℝ) (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) :
    bd3mgWorkerStep f S AS x dMem = WithLp.toLp 2
      (-Matrix.ritzProjection AS (memoryGradMatrix f S x dMem) (blockGrad f S x).ofLp) := rfl

/-- Literal coefficient expression `(Dᵀ * A * D).pinv *ᵥ (D *ᵥ g)` on `Fin 2`. -/
noncomputable def literalMinimizerCoeffFinTwo (A D : Matrix (Fin 2) (Fin 2) ℝ)
    (g : Fin 2 → ℝ) : Fin 2 → ℝ := (Dᵀ * A * D).pinv *ᵥ (D *ᵥ g)
theorem literalMinimizerCoeffFinTwo_def (A D : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) :
    literalMinimizerCoeffFinTwo A D g = (Dᵀ * A * D).pinv *ᵥ (D *ᵥ g) := rfl
@[simp, grind =] theorem bd3mgWorkerStep_ofLp (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (S : Finset (Fin N)) (AS : Matrix S S ℝ) (x : EuclideanSpace ℝ (Fin N))
    (dMem : EuclideanSpace ℝ S) : (bd3mgWorkerStep f S AS x dMem).ofLp =
      memoryGradMatrix f S x dMem *ᵥ subspaceMinimizerCoeff f S AS x dMem := by
  rw [bd3mgWorkerStep_def, subspaceMinimizerCoeff_def, Matrix.mulVec_neg, Matrix.ritzProjection_def]

/-- Normal equations satisfied by `subspaceMinimizerCoeff` for positive-definite `AS`. -/
theorem subspaceMinimizerCoeff_normal_eq (f : EuclideanSpace ℝ (Fin N) → ℝ) {S : Finset (Fin N)}
    {AS : Matrix S S ℝ} (hA : AS.PosDef) (x : EuclideanSpace ℝ (Fin N))
    (dMem : EuclideanSpace ℝ S) :
    ((memoryGradMatrix f S x dMem)ᵀ * AS * memoryGradMatrix f S x dMem) *ᵥ
        subspaceMinimizerCoeff f S AS x dMem =
      -((memoryGradMatrix f S x dMem)ᵀ *ᵥ (blockGrad f S x).ofLp) := by
  rw [subspaceMinimizerCoeff_def, Matrix.mulVec_neg, hA.ritzCoeff_normal_eq]

/-- Galerkin orthogonality `D_{(S)}(x)ᵀ *ᵥ (∇_{(S)} f(x) + AS *ᵥ d'_{(S)}) = 0`. -/
theorem transpose_memoryGradMatrix_mulVec_grad_add_step (f : EuclideanSpace ℝ (Fin N) → ℝ)
    {S : Finset (Fin N)} {AS : Matrix S S ℝ} (hA : AS.PosDef) (x : EuclideanSpace ℝ (Fin N))
    (dMem : EuclideanSpace ℝ S) : (memoryGradMatrix f S x dMem)ᵀ *ᵥ
      ((blockGrad f S x).ofLp + AS *ᵥ (bd3mgWorkerStep f S AS x dMem).ofLp) = 0 := by
  simpa only [bd3mgWorkerStep_def, Matrix.mulVec_neg, sub_eq_add_neg] using
    hA.transpose_mulVec_sub_ritzProjection (memoryGradMatrix f S x dMem) (blockGrad f S x).ofLp

private lemma inner_eq_dotProduct_ofLp {I : Type*} [Fintype I] (u v : EuclideanSpace ℝ I) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', RCLike.conj_to_real, dotProduct]

private lemma blockQuadMajorant_complete_square (f : EuclideanSpace ℝ (Fin N) → ℝ)
    {S : Finset (Fin N)} {AS : Matrix S S ℝ} (hA : AS.PosDef)
    (x : EuclideanSpace ℝ (Fin N)) (w : S → ℝ) :
    let e : S → ℝ := -(AS⁻¹ *ᵥ (blockGrad f S x).ofLp)
    blockQuadMajorant f AS x (blockRestrict S x + WithLp.toLp 2 w) =
      f x - (1 / 2 : ℝ) * Matrix.energyQuad AS e + (1 / 2 : ℝ) * Matrix.energyQuad AS (e - w) := by
  intro e; have hsymm : AS.IsSymm := hA.isHermitian.isSymm
  have hAe : AS *ᵥ e = -(blockGrad f S x).ofLp := by
    dsimp only [e]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv AS ((Matrix.isUnit_iff_isUnit_det AS).mp hA.isUnit), Matrix.one_mulVec]
  have hdot : w ⬝ᵥ (AS *ᵥ e) = -((blockGrad f S x).ofLp ⬝ᵥ w) := by
    rw [hAe, dotProduct_neg, dotProduct_comm]
  have hexp : Matrix.energyQuad AS (e - w) =
      Matrix.energyQuad AS e + 2 * ((blockGrad f S x).ofLp ⬝ᵥ w) + Matrix.energyQuad AS w := by
    rw [Matrix.energyQuad_sub hsymm e w]
    have hcomm : e ⬝ᵥ (AS *ᵥ w) = w ⬝ᵥ (AS *ᵥ e) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hsymm.eq, dotProduct_comm]
    rw [hcomm, hdot]; ring
  rw [blockQuadMajorant_add_eq, inner_eq_dotProduct_ofLp, hexp]; dsimp only [WithLp.ofLp_toLp]; ring

/-- **Exact global `IsLeast` subspace minimization** of `blockQuadMajorant` over `u : Fin 2 → ℝ`. -/
theorem isLeast_blockQuadMajorant_bd3mgWorkerStep {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {S : Finset (Fin N)} {AS : Matrix S S ℝ} (hA : AS.PosDef) (x : EuclideanSpace ℝ (Fin N))
    (dMem : EuclideanSpace ℝ S) :
    IsLeast {r : ℝ | ∃ u : Fin 2 → ℝ, r = blockQuadMajorant f AS x
        (blockRestrict S x + WithLp.toLp 2 (memoryGradMatrix f S x dMem *ᵥ u))}
      (blockQuadMajorant f AS x (blockRestrict S x + bd3mgWorkerStep f S AS x dMem)) := by
  have hmem_step : bd3mgWorkerStep f S AS x dMem =
      WithLp.toLp 2 (memoryGradMatrix f S x dMem *ᵥ subspaceMinimizerCoeff f S AS x dMem) := by
    ext i; rw [bd3mgWorkerStep_ofLp]
  refine ⟨⟨subspaceMinimizerCoeff f S AS x dMem, by rw [← hmem_step]⟩, ?_⟩; rintro _ ⟨u, rfl⟩
  let e : S → ℝ := -(AS⁻¹ *ᵥ (blockGrad f S x).ofLp)
  have hAe : AS *ᵥ e = -(blockGrad f S x).ofLp := by
    dsimp only [e]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv AS ((Matrix.isUnit_iff_isUnit_det AS).mp hA.isUnit), Matrix.one_mulVec]
  have hstep_sq := blockQuadMajorant_complete_square f hA x (bd3mgWorkerStep f S AS x dMem).ofLp
  have hu_sq := blockQuadMajorant_complete_square f hA x (memoryGradMatrix f S x dMem *ᵥ u)
  dsimp only at hstep_sq hu_sq
  have htoLp_step : WithLp.toLp 2 (bd3mgWorkerStep f S AS x dMem).ofLp =
      bd3mgWorkerStep f S AS x dMem := rfl
  rw [htoLp_step] at hstep_sq; rw [hstep_sq, hu_sq]
  have hstep_ritz : (bd3mgWorkerStep f S AS x dMem).ofLp =
      Matrix.ritzProjection AS (memoryGradMatrix f S x dMem) (AS *ᵥ e) := by
    rw [bd3mgWorkerStep_def, hAe, Matrix.ritzProjection_neg]
  rw [hstep_ritz]; linarith [hA.energyQuad_sub_ritzProjection_le (memoryGradMatrix f S x dMem) e u]

/-- Directional inner product identity `⟪∇_{(S)} f(x), d'_{(S)}⟫ = -energyQuad AS d'_{(S)}`. -/
theorem inner_blockGrad_bd3mgWorkerStep {f : EuclideanSpace ℝ (Fin N) → ℝ} {S : Finset (Fin N)}
    {AS : Matrix S S ℝ} (hA : AS.PosDef) (x : EuclideanSpace ℝ (Fin N))
    (dMem : EuclideanSpace ℝ S) : ⟪blockGrad f S x, bd3mgWorkerStep f S AS x dMem⟫_ℝ =
      -Matrix.energyQuad AS (bd3mgWorkerStep f S AS x dMem).ofLp := by
  let d' := bd3mgWorkerStep f S AS x dMem; let y := subspaceMinimizerCoeff f S AS x dMem
  let D := memoryGradMatrix f S x dMem
  have horth : Dᵀ *ᵥ ((blockGrad f S x).ofLp + AS *ᵥ d'.ofLp) = 0 :=
    transpose_memoryGradMatrix_mulVec_grad_add_step f hA x dMem
  have hd' : d'.ofLp = D *ᵥ y := bd3mgWorkerStep_ofLp f S AS x dMem
  have hdot : d'.ofLp ⬝ᵥ ((blockGrad f S x).ofLp + AS *ᵥ d'.ofLp) = 0 := by
    calc d'.ofLp ⬝ᵥ ((blockGrad f S x).ofLp + AS *ᵥ d'.ofLp)
        = (D *ᵥ y) ⬝ᵥ ((blockGrad f S x).ofLp + AS *ᵥ d'.ofLp) := by rw [hd']
      _ = y ⬝ᵥ (Dᵀ *ᵥ ((blockGrad f S x).ofLp + AS *ᵥ d'.ofLp)) := by
          rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
      _ = 0 := by rw [horth, dotProduct_zero]
  rw [dotProduct_add, dotProduct_comm d'.ofLp, ← Matrix.energyQuad_apply] at hdot
  rw [inner_eq_dotProduct_ofLp]; linarith

/-- Exact quadratic majorant value after taking `bd3mgWorkerStep`. -/
theorem blockQuadMajorant_add_bd3mgWorkerStep {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {S : Finset (Fin N)} {AS : Matrix S S ℝ} (hA : AS.PosDef) (x : EuclideanSpace ℝ (Fin N))
    (dMem : EuclideanSpace ℝ S) :
    blockQuadMajorant f AS x (blockRestrict S x + bd3mgWorkerStep f S AS x dMem) =
      f x - (1 / 2 : ℝ) * Matrix.energyQuad AS (bd3mgWorkerStep f S AS x dMem).ofLp := by
  rw [blockQuadMajorant_add_eq, inner_blockGrad_bd3mgWorkerStep hA]; ring

/-- Taking `bd3mgWorkerStep` never increases the block quadratic majorant relative to `f x`. -/
theorem blockQuadMajorant_add_bd3mgWorkerStep_le_self {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {S : Finset (Fin N)} {AS : Matrix S S ℝ} (hA : AS.PosDef) (x : EuclideanSpace ℝ (Fin N))
    (dMem : EuclideanSpace ℝ S) :
    blockQuadMajorant f AS x (blockRestrict S x + bd3mgWorkerStep f S AS x dMem) ≤ f x := by
  rw [blockQuadMajorant_add_bd3mgWorkerStep hA]
  linarith [hA.posSemidef.energyQuad_nonneg (bd3mgWorkerStep f S AS x dMem).ofLp]

/-- Operator-norm bound for a positive-semidefinite matrix dominated by `νBar • 1`. -/
theorem norm_toLp_mulVec_le_of_posSemidef_le_smul_one {I : Type*} [Fintype I] [DecidableEq I]
    {AS : Matrix I I ℝ} {νBar : ℝ} (hA : AS.PosSemidef)
    (hhi : AS ≤ νBar • (1 : Matrix I I ℝ)) (hν : 0 ≤ νBar) (v : I → ℝ) :
    ‖WithLp.toLp 2 (AS *ᵥ v)‖ ≤ νBar * ‖WithLp.toLp 2 v‖ := by
  let R : Matrix I I ℝ := CFC.sqrt AS
  have hR_symm : Rᵀ = R := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg AS)).isHermitian.eq
  have hR_sq : R * R = AS := CFC.sqrt_mul_sqrt_self AS hA.nonneg
  have hR_step : ∀ u : I → ℝ,
      ‖WithLp.toLp 2 (R *ᵥ u)‖ ^ 2 ≤ νBar * ‖WithLp.toLp 2 u‖ ^ 2 := fun u ↦ by
    have hnorm_R : ‖WithLp.toLp 2 (R *ᵥ u)‖ ^ 2 = Matrix.energyQuad AS u := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_ofLp]; dsimp only [WithLp.ofLp_toLp]
      calc (R *ᵥ u) ⬝ᵥ (R *ᵥ u) = (u ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ u) := by rw [Matrix.vecMul_transpose]
        _ = (u ᵥ* R) ⬝ᵥ (R *ᵥ u) := by rw [hR_symm]
        _ = u ⬝ᵥ (R *ᵥ (R *ᵥ u)) := (Matrix.dotProduct_mulVec u R (R *ᵥ u)).symm
        _ = Matrix.energyQuad AS u := by rw [Matrix.mulVec_mulVec, hR_sq, Matrix.energyQuad_apply]
    have hsub := (Matrix.le_iff.mp hhi).energyQuad_nonneg u
    have hquad_sub : Matrix.energyQuad (νBar • (1 : Matrix I I ℝ) - AS) u =
        νBar * ‖WithLp.toLp 2 u‖ ^ 2 - Matrix.energyQuad AS u := by
      rw [Matrix.energyQuad_apply, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.energyQuad_apply,
        ← energyQuad_smul_one νBar (WithLp.toLp 2 u)]; rfl
    linarith
  have hAS_v : AS *ᵥ v = R *ᵥ (R *ᵥ v) := by rw [← hR_sq, Matrix.mulVec_mulVec]
  have hsq : ‖WithLp.toLp 2 (AS *ᵥ v)‖ ^ 2 ≤ (νBar * ‖WithLp.toLp 2 v‖) ^ 2 := by
    calc ‖WithLp.toLp 2 (AS *ᵥ v)‖ ^ 2 = ‖WithLp.toLp 2 (R *ᵥ (R *ᵥ v))‖ ^ 2 := by rw [hAS_v]
      _ ≤ νBar * ‖WithLp.toLp 2 (R *ᵥ v)‖ ^ 2 := hR_step (R *ᵥ v)
      _ ≤ νBar * (νBar * ‖WithLp.toLp 2 v‖ ^ 2) := mul_le_mul_of_nonneg_left (hR_step v) hν
      _ = (νBar * ‖WithLp.toLp 2 v‖) ^ 2 := by ring
  nlinarith [norm_nonneg (WithLp.toLp 2 (AS *ᵥ v)), mul_nonneg hν (norm_nonneg (WithLp.toLp 2 v))]

/-- **Gradient-to-step norm bound**: if `AS` is positive definite and `AS ≤ νBar • 1` with
`0 ≤ νBar`, then `‖blockGrad f S x‖ ≤ νBar * ‖bd3mgWorkerStep f S AS x dMem‖`. -/
theorem norm_blockGrad_le_mul_norm_bd3mgWorkerStep {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {S : Finset (Fin N)} {AS : Matrix S S ℝ} {νBar : ℝ} (hA : AS.PosDef)
    (hhi : AS ≤ νBar • (1 : Matrix S S ℝ)) (hν : 0 ≤ νBar) (x : EuclideanSpace ℝ (Fin N))
    (dMem : EuclideanSpace ℝ S) :
    ‖blockGrad f S x‖ ≤ νBar * ‖bd3mgWorkerStep f S AS x dMem‖ := by
  let g := blockGrad f S x; let d' := bd3mgWorkerStep f S AS x dMem
  have horth0 := congr_fun (transpose_memoryGradMatrix_mulVec_grad_add_step f hA x dMem) 0
  rw [memoryGradMatrix_transpose_mulVec] at horth0
  simp only [Matrix.cons_val_zero, Pi.zero_apply, neg_dotProduct, dotProduct_add] at horth0
  change -(g.ofLp ⬝ᵥ g.ofLp) + -(g.ofLp ⬝ᵥ (AS *ᵥ d'.ofLp)) = 0 at horth0
  have hgsq : ‖g‖ ^ 2 = -⟪g, WithLp.toLp 2 (AS *ᵥ d'.ofLp)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_ofLp, inner_eq_dotProduct_ofLp]
    dsimp only [WithLp.ofLp_toLp]; linarith
  have hcs : -⟪g, WithLp.toLp 2 (AS *ᵥ d'.ofLp)⟫_ℝ ≤
      ‖g‖ * ‖WithLp.toLp 2 (AS *ᵥ d'.ofLp)‖ :=
    by linarith [(abs_le.mp (abs_real_inner_le_norm g (WithLp.toLp 2 (AS *ᵥ d'.ofLp)))).1]
  have hop := norm_toLp_mulVec_le_of_posSemidef_le_smul_one hA.posSemidef hhi hν d'.ofLp
  have htoLp_d' : WithLp.toLp 2 d'.ofLp = d' := rfl
  rw [htoLp_d'] at hop
  by_cases hg : ‖g‖ = 0
  · rw [hg]; exact mul_nonneg hν (norm_nonneg d')
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg)
    have hineq : ‖g‖ * ‖g‖ ≤ ‖g‖ * (νBar * ‖d'‖) := by
      calc ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq ‖g‖).symm
        _ ≤ ‖g‖ * ‖WithLp.toLp 2 (AS *ᵥ d'.ofLp)‖ := by linarith
        _ ≤ ‖g‖ * (νBar * ‖d'‖) := mul_le_mul_of_nonneg_left hop hg_pos.le
    exact le_of_mul_le_mul_left hineq hg_pos

end SubspaceMinimization

/-! ### 4. Master/Worker State Machine and Convergence Assumptions -/

section MasterWorkerAndAssumptions

variable {N C : ℕ}

/-- Literal $C$-fold block intersection condition `(⋂ c : Fin C, (blocks c : Set (Fin N))) = ∅`. -/
def CFoldDisjointBlocks (blocks : Fin C → Finset (Fin N)) : Prop :=
  (⋂ c : Fin C, (blocks c : Set (Fin N))) = ∅
theorem cFoldDisjointBlocks_def (blocks : Fin C → Finset (Fin N)) :
    CFoldDisjointBlocks blocks = ((⋂ c : Fin C, (blocks c : Set (Fin N))) = ∅) := rfl
@[simp, grind =] theorem cFoldDisjointBlocks_iff {blocks : Fin C → Finset (Fin N)} :
    CFoldDisjointBlocks blocks ↔ (⋂ c : Fin C, (blocks c : Set (Fin N))) = ∅ := Iff.rfl

/-- Repaired pairwise block disjointness `Pairwise (Function.onFun Disjoint blocks)`. -/
def PairwiseDisjointBlocks (blocks : Fin C → Finset (Fin N)) : Prop :=
  Pairwise (Function.onFun Disjoint blocks)
theorem pairwiseDisjointBlocks_def (blocks : Fin C → Finset (Fin N)) :
    PairwiseDisjointBlocks blocks = Pairwise (Function.onFun Disjoint blocks) := rfl
@[simp, grind =] theorem pairwiseDisjointBlocks_iff {blocks : Fin C → Finset (Fin N)} :
    PairwiseDisjointBlocks blocks ↔ Pairwise (Function.onFun Disjoint blocks) := Iff.rfl

/-- Whenever `2 ≤ C`, pairwise disjointness of worker blocks implies `CFoldDisjointBlocks`. -/
theorem PairwiseDisjointBlocks.cFoldDisjointBlocks (hC : 2 ≤ C)
    {blocks : Fin C → Finset (Fin N)} (h : PairwiseDisjointBlocks blocks) :
    CFoldDisjointBlocks blocks := by
  rw [cFoldDisjointBlocks_iff, Set.eq_empty_iff_forall_notMem]; intro j hj
  let c₀ : Fin C := ⟨0, by omega⟩; let c₁ : Fin C := ⟨1, by omega⟩
  have hne : c₀ ≠ c₁ := fun heq ↦ by have hv := congrArg Fin.val heq; simp [c₀, c₁] at hv
  exact Finset.disjoint_left.mp (h hne) (by simpa using Set.mem_iInter.mp hj c₀)
    (by simpa using Set.mem_iInter.mp hj c₁)

/-- Active union of worker coordinate blocks `𝕊_k = ⋃_{c} S_c^k`. -/
def activeUnion (blocks : Fin C → Finset (Fin N)) : Finset (Fin N) := Finset.univ.biUnion blocks
theorem activeUnion_def (blocks : Fin C → Finset (Fin N)) :
    activeUnion blocks = Finset.univ.biUnion blocks := rfl
@[simp, grind =] theorem mem_activeUnion_iff {blocks : Fin C → Finset (Fin N)} {j : Fin N} :
    j ∈ activeUnion blocks ↔ ∃ c : Fin C, j ∈ blocks c := by simp [activeUnion_def]

/-- Block reassignment operator: worker `c` receives `S_next` while other workers keep `blocks`. -/
def masterUpdateBlocks (blocks : Fin C → Finset (Fin N)) (c : Fin C)
    (S_next : Finset (Fin N)) : Fin C → Finset (Fin N) := Function.update blocks c S_next
theorem masterUpdateBlocks_def (blocks : Fin C → Finset (Fin N)) (c : Fin C)
    (S_next : Finset (Fin N)) :
    masterUpdateBlocks blocks c S_next = Function.update blocks c S_next := rfl
@[simp, grind =] theorem masterUpdateBlocks_self (blocks : Fin C → Finset (Fin N)) (c : Fin C)
    (S_next : Finset (Fin N)) : masterUpdateBlocks blocks c S_next c = S_next := by
  rw [masterUpdateBlocks_def, Function.update_self]
@[simp, grind =] theorem masterUpdateBlocks_of_ne (blocks : Fin C → Finset (Fin N)) {c c' : Fin C}
    (S_next : Finset (Fin N)) (hne : c' ≠ c) :
    masterUpdateBlocks blocks c S_next c' = blocks c' := by
  rw [masterUpdateBlocks_def, Function.update_of_ne hne]

/-- Reassigning worker `c` to an unbooked coordinate subset preserves `PairwiseDisjointBlocks`. -/
theorem pairwiseDisjointBlocks_masterUpdateBlocks {blocks : Fin C → Finset (Fin N)}
    (hdisj : PairwiseDisjointBlocks blocks) (c : Fin C) {S_next : Finset (Fin N)}
    (hS : S_next ⊆ Finset.univ \ (activeUnion blocks \ blocks c)) :
    PairwiseDisjointBlocks (masterUpdateBlocks blocks c S_next) := by
  have hdisj_next : ∀ c' : Fin C, c' ≠ c → Disjoint S_next (blocks c') := by
    intro c' hne; rw [Finset.disjoint_left]; intro j hj_next hj_c'
    apply (Finset.mem_sdiff.mp (hS hj_next)).2; rw [Finset.mem_sdiff, mem_activeUnion_iff]
    exact ⟨⟨c', hj_c'⟩, Finset.disjoint_left.mp (hdisj hne) hj_c'⟩
  rw [pairwiseDisjointBlocks_iff]; intro c₁ c₂ h12; dsimp only [Function.onFun]
  by_cases hc₁ : c₁ = c
  · subst hc₁; rw [masterUpdateBlocks_self, masterUpdateBlocks_of_ne _ _ h12.symm]
    exact hdisj_next c₂ h12.symm
  · by_cases hc₂ : c₂ = c
    · subst hc₂; rw [masterUpdateBlocks_of_ne _ _ hc₁, masterUpdateBlocks_self]
      exact (hdisj_next c₁ hc₁).symm
    · rw [masterUpdateBlocks_of_ne _ _ hc₁, masterUpdateBlocks_of_ne _ _ hc₂]; exact hdisj h12

/-- Active-union update formula for `masterUpdateBlocks` under `PairwiseDisjointBlocks blocks`. -/
theorem activeUnion_masterUpdateBlocks {blocks : Fin C → Finset (Fin N)}
    (hdisj : PairwiseDisjointBlocks blocks) (c : Fin C) (S_next : Finset (Fin N)) :
    activeUnion (masterUpdateBlocks blocks c S_next) =
      (activeUnion blocks \ blocks c) ∪ S_next := by
  ext j; simp only [mem_activeUnion_iff, Finset.mem_union, Finset.mem_sdiff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c', hj⟩
    by_cases hc' : c' = c
    · subst hc'; rw [masterUpdateBlocks_self] at hj; exact Or.inr hj
    · rw [masterUpdateBlocks_of_ne _ _ hc'] at hj
      exact Or.inl ⟨⟨c', hj⟩, Finset.disjoint_left.mp (hdisj hc') hj⟩
  · rintro (⟨⟨c', hj⟩, hnotc⟩ | hj_next)
    · have hc' : c' ≠ c := fun heq ↦ hnotc (heq ▸ hj)
      exact ⟨c', by rwa [masterUpdateBlocks_of_ne _ _ hc']⟩
    · exact ⟨c, by rwa [masterUpdateBlocks_self]⟩

/-- Full distributed state of the `BD3MG` Master/Worker cluster. -/
@[ext]
structure MasterState (N C : ℕ) where
  /-- Current Master iteration counter `k`. -/
  iter : ℕ
  /-- Current global iterate `x^k ∈ ℝ^N`. -/
  x : EuclideanSpace ℝ (Fin N)
  /-- Currently booked coordinate block `S_c^k` for each worker `c`. -/
  blocks : Fin C → Finset (Fin N)
  /-- Global iterate snapshot sent to worker `c` at its most recent dispatch. -/
  xSent : Fin C → EuclideanSpace ℝ (Fin N)
  /-- Global increment vector whose restriction to `blocks c` forms worker `c`'s memory vector. -/
  memSent : Fin C → EuclideanSpace ℝ (Fin N)
  /-- Master iteration index at which worker `c`'s current task was dispatched. -/
  dispatchIter : Fin C → ℕ

/-- Initial `BD3MG` Master state at `x0` with initial worker blocks `blocks0`. -/
def initMasterState (x0 : EuclideanSpace ℝ (Fin N)) (blocks0 : Fin C → Finset (Fin N)) :
    MasterState N C :=
  { iter := 0, x := x0, blocks := blocks0, xSent := fun _ ↦ x0, memSent := 0, dispatchIter := 0 }
theorem initMasterState_def (x0 : EuclideanSpace ℝ (Fin N)) (blocks0 : Fin C → Finset (Fin N)) :
    initMasterState x0 blocks0 =
      { iter := 0, x := x0, blocks := blocks0, xSent := fun _ ↦ x0, memSent := 0,
        dispatchIter := 0 } := rfl
@[simp, grind =] theorem initMasterState_iter (x0 : EuclideanSpace ℝ (Fin N))
    (blocks0 : Fin C → Finset (Fin N)) : (initMasterState x0 blocks0).iter = 0 := rfl
@[simp, grind =] theorem initMasterState_x (x0 : EuclideanSpace ℝ (Fin N))
    (blocks0 : Fin C → Finset (Fin N)) : (initMasterState x0 blocks0).x = x0 := rfl
@[simp, grind =] theorem initMasterState_blocks (x0 : EuclideanSpace ℝ (Fin N))
    (blocks0 : Fin C → Finset (Fin N)) : (initMasterState x0 blocks0).blocks = blocks0 := rfl
@[simp, grind =] theorem initMasterState_xSent (x0 : EuclideanSpace ℝ (Fin N))
    (blocks0 : Fin C → Finset (Fin N)) (c : Fin C) :
    (initMasterState x0 blocks0).xSent c = x0 := rfl
@[simp, grind =] theorem initMasterState_memSent (x0 : EuclideanSpace ℝ (Fin N))
    (blocks0 : Fin C → Finset (Fin N)) : (initMasterState x0 blocks0).memSent = 0 := rfl
@[simp, grind =] theorem initMasterState_dispatchIter (x0 : EuclideanSpace ℝ (Fin N))
    (blocks0 : Fin C → Finset (Fin N)) (c : Fin C) :
    (initMasterState x0 blocks0).dispatchIter c = 0 := rfl

/-- One asynchronous Master/Worker transition when worker `c` returns its `BD3MG` step. -/
noncomputable def masterStep (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (state : MasterState N C) (c : Fin C) (S_next : Finset (Fin N)) : MasterState N C :=
  let Sc := state.blocks c; let xRead := state.xSent c
  let x' := blockUpdate Sc state.x
    (bd3mgWorkerStep f Sc (A Sc xRead) xRead (blockRestrict Sc (state.memSent c)))
  { iter := state.iter + 1, x := x', blocks := masterUpdateBlocks state.blocks c S_next,
    xSent := Function.update state.xSent c x',
    memSent := Function.update state.memSent c (x' - state.x),
    dispatchIter := Function.update state.dispatchIter c (state.iter + 1) }
theorem masterStep_def (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (state : MasterState N C) (c : Fin C) (S_next : Finset (Fin N)) :
    masterStep f A state c S_next =
      let Sc := state.blocks c; let xRead := state.xSent c
      let x' := blockUpdate Sc state.x
        (bd3mgWorkerStep f Sc (A Sc xRead) xRead (blockRestrict Sc (state.memSent c)))
      { iter := state.iter + 1, x := x', blocks := masterUpdateBlocks state.blocks c S_next,
        xSent := Function.update state.xSent c x',
        memSent := Function.update state.memSent c (x' - state.x),
        dispatchIter := Function.update state.dispatchIter c (state.iter + 1) } := rfl
@[simp, grind =] theorem masterStep_iter (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (state : MasterState N C) (c : Fin C) (S_next : Finset (Fin N)) :
    (masterStep f A state c S_next).iter = state.iter + 1 := rfl
@[simp, grind =] theorem masterStep_blocks (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (state : MasterState N C) (c : Fin C) (S_next : Finset (Fin N)) :
    (masterStep f A state c S_next).blocks = masterUpdateBlocks state.blocks c S_next := rfl

/-- Single-step preservation of pairwise disjoint blocks and zero booked-block latency. -/
theorem masterStep_preserves_booking (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (state : MasterState N C) (c : Fin C) {S_next : Finset (Fin N)}
    (hdisj : PairwiseDisjointBlocks state.blocks)
    (hbook : ∀ c' : Fin C,
      blockRestrict (state.blocks c') (state.xSent c') = blockRestrict (state.blocks c') state.x)
    (hS : S_next ⊆ Finset.univ \ (activeUnion state.blocks \ state.blocks c)) :
    PairwiseDisjointBlocks (masterStep f A state c S_next).blocks ∧ ∀ c' : Fin C,
      blockRestrict ((masterStep f A state c S_next).blocks c')
          ((masterStep f A state c S_next).xSent c') =
        blockRestrict ((masterStep f A state c S_next).blocks c')
          (masterStep f A state c S_next).x := by
  refine ⟨pairwiseDisjointBlocks_masterUpdateBlocks hdisj c hS, fun c' ↦ ?_⟩
  by_cases hc' : c' = c
  · subst hc'; simp [masterStep_def]
  · simp only [masterStep_def, Function.update_of_ne hc']
    rw [masterUpdateBlocks_of_ne _ _ hc', hbook c',
      blockRestrict_blockUpdate_of_disjoint (hdisj hc')]

/-- **In-flight booking invariant**: along any valid `MasterState` trace, worker blocks remain
pairwise disjoint, `xSent c` is a causal past iterate, and every booked block has zero latency. -/
theorem masterState_booking_invariant {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x0 : EuclideanSpace ℝ (Fin N)} {blocks0 : Fin C → Finset (Fin N)}
    (hdisj0 : PairwiseDisjointBlocks blocks0)
    {state : ℕ → MasterState N C} {cSeq : ℕ → Fin C} {SNext : ℕ → Finset (Fin N)}
    (hinit : state 0 = initMasterState x0 blocks0)
    (hstep : ∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k))
    (hS : ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k))) :
    ∀ k, (state k).iter = k ∧ PairwiseDisjointBlocks (state k).blocks ∧
      (∀ c : Fin C, (state k).dispatchIter c ≤ k ∧
        (state k).xSent c = (state ((state k).dispatchIter c)).x) ∧
      (∀ c : Fin C, blockRestrict ((state k).blocks c) ((state k).xSent c) =
        blockRestrict ((state k).blocks c) (state k).x) := by
  intro k; induction k with
  | zero =>
    refine ⟨by rw [hinit]; rfl, by rw [hinit]; exact hdisj0, fun c ↦ ?_,
      fun c ↦ by rw [hinit]; rfl⟩
    have hd0 : (state 0).dispatchIter c = 0 := by rw [hinit]; rfl
    rw [hd0]; exact ⟨le_rfl, by rw [hinit]; rfl⟩
  | succ k ih =>
    rcases ih with ⟨hiter, hdisj, hdisp, hbook⟩
    have hpres := masterStep_preserves_booking f A (state k) (cSeq k) hdisj hbook (hS k)
    rw [← hstep k] at hpres
    refine ⟨by rw [hstep k, masterStep_iter, hiter], hpres.1, fun c ↦ ?_, hpres.2⟩
    by_cases hc : c = cSeq k
    · subst hc
      have hdisp_eq : (state (k + 1)).dispatchIter (cSeq k) = k + 1 := by
        rw [hstep k, masterStep_def]; simp [hiter]
      refine ⟨hdisp_eq.le, ?_⟩; rw [hdisp_eq, hstep k, masterStep_def]; simp
    · have hdisp_eq : (state (k + 1)).dispatchIter c = (state k).dispatchIter c := by
        rw [hstep k, masterStep_def]; simp [hc]
      have hxSent_eq : (state (k + 1)).xSent c = (state k).xSent c := by
        rw [hstep k, masterStep_def]; simp [hc]
      rw [hdisp_eq, hxSent_eq]; exact ⟨(hdisp c).1.trans (Nat.le_succ k), (hdisp c).2⟩

/-- Asynchronously delayed read vector `x^{k, δ_k} = (x_n^{k - δ_{k,n}})_{n ∈ Fin N}`. -/
def delayedReadVec (x : ℕ → EuclideanSpace ℝ (Fin N)) (δ : ℕ → Fin N → ℕ) (k : ℕ) :
    EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun n : Fin N ↦ (x (k - δ k n)).ofLp n
theorem delayedReadVec_def (x : ℕ → EuclideanSpace ℝ (Fin N)) (δ : ℕ → Fin N → ℕ) (k : ℕ) :
    delayedReadVec x δ k = WithLp.toLp 2 fun n : Fin N ↦ (x (k - δ k n)).ofLp n := rfl
@[simp, grind =] theorem delayedReadVec_ofLp (x : ℕ → EuclideanSpace ℝ (Fin N))
    (δ : ℕ → Fin N → ℕ) (k : ℕ) (n : Fin N) :
    (delayedReadVec x δ k).ofLp n = (x (k - δ k n)).ofLp n := rfl
@[simp, grind =] theorem delayedReadVec_of_zero_delay (x : ℕ → EuclideanSpace ℝ (Fin N))
    {δ : ℕ → Fin N → ℕ} {k : ℕ} (hδ : ∀ n, δ k n = 0) :
    delayedReadVec x δ k = x k := by ext n; simp [hδ n]
/-- When all coordinates in `S` have zero read delay at step `k`, `delayedReadVec x δ k` agrees
with `x k` on `S`. -/
theorem blockRestrict_delayedReadVec_of_zero_on_block (x : ℕ → EuclideanSpace ℝ (Fin N))
    {δ : ℕ → Fin N → ℕ} {k : ℕ} {S : Finset (Fin N)} (hδ : ∀ n ∈ S, δ k n = 0) :
    blockRestrict S (delayedReadVec x δ k) = blockRestrict S (x k) := by
  ext ⟨n, hn⟩; simp [hδ n hn]

/-- Coordinate latency model `δ_{k,n} = k - max {k' ∈ [0, k] | n ∈ S_{k'}}`. -/
def paperLatencyDelay (S_union : ℕ → Finset (Fin N)) (k : ℕ) (n : Fin N) : ℕ :=
  match ((Finset.range (k + 1)).filter (fun k' ↦ n ∈ S_union k')).max with
  | (k' : ℕ) => k - k' | ⊥ => k
theorem paperLatencyDelay_def (S_union : ℕ → Finset (Fin N)) (k : ℕ) (n : Fin N) :
    paperLatencyDelay S_union k n =
      match ((Finset.range (k + 1)).filter (fun k' ↦ n ∈ S_union k')).max with
      | (k' : ℕ) => k - k' | ⊥ => k := rfl
/-- The coordinate latency `paperLatencyDelay S_union k n` never exceeds the current iteration `k`.
-/
theorem paperLatencyDelay_le (S_union : ℕ → Finset (Fin N)) (k : ℕ) (n : Fin N) :
    paperLatencyDelay S_union k n ≤ k := by
  rw [paperLatencyDelay_def]
  cases ((Finset.range (k + 1)).filter (fun k' ↦ n ∈ S_union k')).max with
  | bot => exact le_rfl | coe k' => exact Nat.sub_le k k'
@[simp, grind =] theorem paperLatencyDelay_eq_zero_of_mem {S_union : ℕ → Finset (Fin N)} {k : ℕ}
    {n : Fin N} (hn : n ∈ S_union k) : paperLatencyDelay S_union k n = 0 := by
  let s := (Finset.range (k + 1)).filter (fun k' ↦ n ∈ S_union k')
  have hk_mem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), hn⟩
  obtain ⟨m, hm⟩ := Finset.max_of_mem hk_mem
  have hkm : k ≤ m := WithBot.coe_le_coe.mp (hm ▸ Finset.le_max hk_mem)
  have hmk : m ≤ k := Nat.lt_succ_iff.mp
    (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_of_max hm)).1)
  rw [paperLatencyDelay_def]
  change (match s.max with | (k' : ℕ) => k - k' | ⊥ => k) = 0
  rw [hm, le_antisymm hmk hkm]; exact Nat.sub_self k

/-- Abstract iterate sequence predicate for `BD3MG` updates. -/
def IsSubspaceBD3MGSequence (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (S_upd : ℕ → Finset (Fin N))
    (δ : ℕ → Fin N → ℕ) (dMem : ∀ k, EuclideanSpace ℝ (S_upd k)) : Prop :=
  (∀ k n, δ k n ≤ k) ∧ (∀ k, ∀ n ∈ S_upd k, δ k n = 0) ∧ ∀ k, x (k + 1) =
    blockUpdate (S_upd k) (x k) (bd3mgWorkerStep f (S_upd k)
      (A (S_upd k) (delayedReadVec x δ k)) (delayedReadVec x δ k) (dMem k))
theorem isSubspaceBD3MGSequence_def (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (S_upd : ℕ → Finset (Fin N))
    (δ : ℕ → Fin N → ℕ) (dMem : ∀ k, EuclideanSpace ℝ (S_upd k)) :
    IsSubspaceBD3MGSequence f A x S_upd δ dMem = ((∀ k n, δ k n ≤ k) ∧
      (∀ k, ∀ n ∈ S_upd k, δ k n = 0) ∧ ∀ k, x (k + 1) = blockUpdate (S_upd k) (x k)
        (bd3mgWorkerStep f (S_upd k) (A (S_upd k) (delayedReadVec x δ k))
          (delayedReadVec x δ k) (dMem k))) := rfl
@[simp, grind =] theorem isSubspaceBD3MGSequence_iff {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {S_upd : ℕ → Finset (Fin N)}
    {δ : ℕ → Fin N → ℕ} {dMem : ∀ k, EuclideanSpace ℝ (S_upd k)} :
    IsSubspaceBD3MGSequence f A x S_upd δ dMem ↔ (∀ k n, δ k n ≤ k) ∧
      (∀ k, ∀ n ∈ S_upd k, δ k n = 0) ∧ ∀ k, x (k + 1) = blockUpdate (S_upd k) (x k)
        (bd3mgWorkerStep f (S_upd k) (A (S_upd k) (delayedReadVec x δ k))
          (delayedReadVec x δ k) (dMem k)) := Iff.rfl

/-- Every valid `MasterState` execution trace induces an `IsSubspaceBD3MGSequence`. -/
theorem isSubspaceBD3MGSequence_of_masterStep {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x0 : EuclideanSpace ℝ (Fin N)} {blocks0 : Fin C → Finset (Fin N)}
    (hdisj0 : PairwiseDisjointBlocks blocks0)
    {state : ℕ → MasterState N C} {cSeq : ℕ → Fin C} {SNext : ℕ → Finset (Fin N)}
    (hinit : state 0 = initMasterState x0 blocks0)
    (hstep : ∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k))
    (hS : ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k))) :
    let S_upd : ℕ → Finset (Fin N) := fun k ↦ (state k).blocks (cSeq k)
    let δ : ℕ → Fin N → ℕ := fun k n ↦
      if n ∈ S_upd k then 0 else (state k).iter - (state k).dispatchIter (cSeq k)
    let dMem : ∀ k, EuclideanSpace ℝ (S_upd k) := fun k ↦
      blockRestrict (S_upd k) ((state k).memSent (cSeq k))
    IsSubspaceBD3MGSequence f A (fun k ↦ (state k).x) S_upd δ dMem := by
  intro S_upd δ dMem; have hinv := masterState_booking_invariant hdisj0 hinit hstep hS
  refine ⟨fun k n ↦ ?_, fun k n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd hn h, fun k ↦ ?_⟩
  · dsimp only [δ]; split_ifs
    · exact Nat.zero_le k
    · rw [(hinv k).1]; exact Nat.sub_le k _
  · rcases hinv k with ⟨hiter, _, hdisp, hbook⟩
    have hread_eq : delayedReadVec (fun m ↦ (state m).x) δ k = (state k).xSent (cSeq k) := by
      ext n; simp only [delayedReadVec_ofLp, δ]
      by_cases hn : n ∈ S_upd k
      · simp only [hn, ↓reduceIte, Nat.sub_zero]
        simpa only [blockRestrict_ofLp] using
          (congr_fun (congrArg WithLp.ofLp (hbook (cSeq k))) ⟨n, hn⟩).symm
      · simp only [hn, ↓reduceIte, hiter]
        rw [Nat.sub_sub_self (hdisp (cSeq k)).1, (hdisp (cSeq k)).2]
    dsimp only; rw [hread_eq, hstep k, masterStep_def]

section SequenceDescent

variable {f : EuclideanSpace ℝ (Fin N) → ℝ}
  {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin N)} {S_upd : ℕ → Finset (Fin N)}
  {δ : ℕ → Fin N → ℕ} {dMem : ∀ k, EuclideanSpace ℝ (S_upd k)}

/-- **Repaired asynchronous slice descent** along any `IsSubspaceBD3MGSequence`. -/
theorem blockSlice_bd3mg_le_self (hMaj : IsBlockQuadraticMajorant f A)
    (hSeq : IsSubspaceBD3MGSequence f A x S_upd δ dMem) (k : ℕ) :
    blockSlice f (S_upd k) (delayedReadVec x δ k) (blockRestrict (S_upd k) (x (k + 1))) ≤
        blockQuadMajorant f (A (S_upd k) (delayedReadVec x δ k)) (delayedReadVec x δ k)
          (blockRestrict (S_upd k) (x (k + 1))) ∧
      blockQuadMajorant f (A (S_upd k) (delayedReadVec x δ k)) (delayedReadVec x δ k)
          (blockRestrict (S_upd k) (x (k + 1))) ≤ f (delayedReadVec x δ k) := by
  refine ⟨hMaj.2 (S_upd k) (delayedReadVec x δ k) (blockRestrict (S_upd k) (x (k + 1))), ?_⟩
  have hx_next : blockRestrict (S_upd k) (x (k + 1)) =
      blockRestrict (S_upd k) (delayedReadVec x δ k) +
        bd3mgWorkerStep f (S_upd k) (A (S_upd k) (delayedReadVec x δ k))
          (delayedReadVec x δ k) (dMem k) := by
    rw [hSeq.2.2 k, blockRestrict_blockUpdate_self,
      blockRestrict_delayedReadVec_of_zero_on_block x (hSeq.2.1 k)]
  rw [hx_next]; exact blockQuadMajorant_add_bd3mgWorkerStep_le_self
    (hMaj.1 (S_upd k) (delayedReadVec x δ k)) (delayedReadVec x δ k) (dMem k)

/-- **Synchronous block MM descent**: when `δ k = 0`, `f (x (k + 1)) ≤ Q ≤ f (x k)`. -/
theorem f_bd3mg_le_self_of_zero_delay (hMaj : IsBlockQuadraticMajorant f A)
    (hSeq : IsSubspaceBD3MGSequence f A x S_upd δ dMem) {k : ℕ} (hδ0 : ∀ n, δ k n = 0) :
    f (x (k + 1)) ≤
        blockQuadMajorant f (A (S_upd k) (x k)) (x k) (blockRestrict (S_upd k) (x (k + 1))) ∧
      blockQuadMajorant f (A (S_upd k) (x k)) (x k) (blockRestrict (S_upd k) (x (k + 1))) ≤
        f (x k) := by
  have hslice := blockSlice_bd3mg_le_self hMaj hSeq k
  rw [delayedReadVec_of_zero_delay x hδ0] at hslice
  have hslice_eq : blockSlice f (S_upd k) (x k) (blockRestrict (S_upd k) (x (k + 1))) =
      f (x (k + 1)) := by
    rw [hSeq.2.2 k, delayedReadVec_of_zero_delay x hδ0, blockRestrict_blockUpdate_self,
      blockSlice_add_eq]
  rwa [hslice_eq] at hslice

end SequenceDescent

/-- Smoothness, lower-boundedness, semialgebraicity, and `L`-Lipschitz-gradient regularity of `f`.
-/
def IsSmoothSemialgebraicObjective (f : EuclideanSpace ℝ (Fin N) → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ f ∧ BddBelow (Set.range f) ∧
    TauCeti.IsSemialgebraicMap (fun (x : Fin N → ℝ) (_ : Unit) ↦ f (WithLp.toLp 2 x)) ∧
    0 < L ∧ LipschitzWith (Real.toNNReal L) (gradient f)
theorem isSmoothSemialgebraicObjective_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (L : ℝ) :
    IsSmoothSemialgebraicObjective f L = (Differentiable ℝ f ∧ BddBelow (Set.range f) ∧
      TauCeti.IsSemialgebraicMap (fun (x : Fin N → ℝ) (_ : Unit) ↦ f (WithLp.toLp 2 x)) ∧
      0 < L ∧ LipschitzWith (Real.toNNReal L) (gradient f)) := rfl
@[simp, grind =] theorem isSmoothSemialgebraicObjective_iff {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {L : ℝ} : IsSmoothSemialgebraicObjective f L ↔ Differentiable ℝ f ∧ BddBelow (Set.range f) ∧
      TauCeti.IsSemialgebraicMap (fun (x : Fin N → ℝ) (_ : Unit) ↦ f (WithLp.toLp 2 x)) ∧
      0 < L ∧ LipschitzWith (Real.toNNReal L) (gradient f) := Iff.rfl
/-- An `IsSmoothSemialgebraicObjective` induces an `EReal`-valued semialgebraic function on
`Fin N → ℝ`. -/
theorem IsSmoothSemialgebraicObjective.isSemialgebraicEReal {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {L : ℝ} (hf : IsSmoothSemialgebraicObjective f L) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin N → ℝ ↦ (f (WithLp.toLp 2 x) : EReal)) :=
  VariationalAnalysis.isSemialgebraicEReal_coe hf.2.2.1
/-- An `IsSmoothSemialgebraicObjective` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem IsSmoothSemialgebraicObjective.contDiff_one {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {L : ℝ} (hf : IsSmoothSemialgebraicObjective f L) : ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_fderiv]; refine ⟨hf.1, ?_⟩; rw [← toDual_comp_gradient]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).continuous.comp
    hf.2.2.2.2.continuous
/-- Euclidean norm Lipschitz bound `‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖` for an
`IsSmoothSemialgebraicObjective`. -/
theorem IsSmoothSemialgebraicObjective.norm_gradient_sub_le {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {L : ℝ} (hf : IsSmoothSemialgebraicObjective f L) (x y : EuclideanSpace ℝ (Fin N)) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  have hlip := hf.2.2.2.2.dist_le_mul x y
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hf.2.2.2.1.le] at hlip

/-- Literal bounded active-union delay condition under `𝕊_{-l} = ∅` for `l ≥ 1`. -/
def HasBoundedActiveUnionDelay (S_union : ℕ → Finset (Fin N)) (τ : ℕ) : Prop :=
  ∀ k : ℕ, (Finset.univ : Finset (Fin N)) ⊆ (Finset.Icc (k - τ) k).biUnion S_union
theorem hasBoundedActiveUnionDelay_def (S_union : ℕ → Finset (Fin N)) (τ : ℕ) :
    HasBoundedActiveUnionDelay S_union τ =
      (∀ k : ℕ, (Finset.univ : Finset (Fin N)) ⊆ (Finset.Icc (k - τ) k).biUnion S_union) := rfl
@[simp, grind =] theorem hasBoundedActiveUnionDelay_iff {S_union : ℕ → Finset (Fin N)} {τ : ℕ} :
    HasBoundedActiveUnionDelay S_union τ ↔
      ∀ k : ℕ, (Finset.univ : Finset (Fin N)) ⊆ (Finset.Icc (k - τ) k).biUnion S_union := Iff.rfl
/-- Equivalence between truncated `ℕ`-window coverage `Finset.Icc (k - τ) k` and signed `ℤ`-window
coverage `[k - τ, k]` under the empty-set convention `𝕊_{-l} = ∅` for `l ≥ 1`. -/
theorem hasBoundedActiveUnionDelay_iff_int_window {S_union : ℕ → Finset (Fin N)} {τ : ℕ} :
    HasBoundedActiveUnionDelay S_union τ ↔ ∀ (k : ℕ) (n : Fin N),
      ∃ i : ℤ, (k : ℤ) - (τ : ℤ) ≤ i ∧ i ≤ (k : ℤ) ∧ 0 ≤ i ∧ n ∈ S_union i.toNat := by
  rw [hasBoundedActiveUnionDelay_iff]
  refine forall_congr' fun k ↦ ⟨fun hcov n ↦ ?_, fun hex n _ ↦ ?_⟩
  · obtain ⟨m, hmIcc, hmn⟩ := Finset.mem_biUnion.mp (hcov (Finset.mem_univ n))
    rw [Finset.mem_Icc] at hmIcc
    exact ⟨(m : ℤ), by omega, by omega, Int.natCast_nonneg m, by simpa using hmn⟩
  · obtain ⟨i, hlo, hhi, h0, hn⟩ := hex n
    exact Finset.mem_biUnion.mpr ⟨i.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hn⟩

/-- Essential cyclic block update condition on actually updated blocks `S_upd`. -/
def HasEssentialCyclicBlocks (S_upd : ℕ → Finset (Fin N)) (B : ℕ) : Prop :=
  ∀ k : ℕ, (Finset.univ : Finset (Fin N)) ⊆ (Finset.Icc k (k + B)).biUnion S_upd
theorem hasEssentialCyclicBlocks_def (S_upd : ℕ → Finset (Fin N)) (B : ℕ) :
    HasEssentialCyclicBlocks S_upd B =
      (∀ k : ℕ, (Finset.univ : Finset (Fin N)) ⊆ (Finset.Icc k (k + B)).biUnion S_upd) := rfl
@[simp, grind =] theorem hasEssentialCyclicBlocks_iff {S_upd : ℕ → Finset (Fin N)} {B : ℕ} :
    HasEssentialCyclicBlocks S_upd B ↔
      ∀ k : ℕ, (Finset.univ : Finset (Fin N)) ⊆ (Finset.Icc k (k + B)).biUnion S_upd := Iff.rfl
/-- Backward-window characterization of `HasEssentialCyclicBlocks` over `[k - B, k]` for `k ≥ B`. -/
theorem hasEssentialCyclicBlocks_iff_backward {S_upd : ℕ → Finset (Fin N)} {B : ℕ} :
    HasEssentialCyclicBlocks S_upd B ↔
      ∀ k ≥ B, (Finset.univ : Finset (Fin N)) ⊆ (Finset.Icc (k - B) k).biUnion S_upd := by
  rw [hasEssentialCyclicBlocks_iff]
  exact ⟨fun h k hk ↦ by simpa only [Nat.sub_add_cancel hk] using h (k - B),
    fun h k ↦ by simpa only [Nat.add_sub_cancel] using h (k + B) (Nat.le_add_left B k)⟩

/-- Delayed preconditioning difference matrix `Γ = A_{(S)}(xRead) - (1 / 2) • A_{(S)}(xCur)`. -/
noncomputable def gammaMatrix (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (S : Finset (Fin N)) (xRead xCur : EuclideanSpace ℝ (Fin N)) : Matrix S S ℝ :=
  A S xRead - (1 / 2 : ℝ) • A S xCur
theorem gammaMatrix_def (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (S : Finset (Fin N)) (xRead xCur : EuclideanSpace ℝ (Fin N)) :
    gammaMatrix A S xRead xCur = A S xRead - (1 / 2 : ℝ) • A S xCur := rfl
@[simp, grind =] theorem gammaMatrix_same
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    gammaMatrix A S x x = (1 / 2 : ℝ) • A S x := by ext i j; simp [gammaMatrix_def]; ring

/-- Exact one-step asynchronous `BD3MG` decrease inequality in terms of `gammaMatrix`. -/
theorem f_sub_le_inner_blockGrad_sub_energyQuad_gamma {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {S_upd : ℕ → Finset (Fin N)}
    {δ : ℕ → Fin N → ℕ} {dMem : ∀ k, EuclideanSpace ℝ (S_upd k)}
    (hMaj : IsBlockQuadraticMajorant f A)
    (hSeq : IsSubspaceBD3MGSequence f A x S_upd δ dMem) (k : ℕ) :
    f (x (k + 1)) - f (x k) ≤
      ⟪blockGrad f (S_upd k) (x k) - blockGrad f (S_upd k) (delayedReadVec x δ k),
        blockRestrict (S_upd k) (x (k + 1) - x k)⟫_ℝ -
      Matrix.energyQuad (gammaMatrix A (S_upd k) (delayedReadVec x δ k) (x k))
        (blockRestrict (S_upd k) (x (k + 1) - x k)).ofLp := by
  let S := S_upd k; let xR := delayedReadVec x δ k
  let d' := bd3mgWorkerStep f S (A S xR) xR (dMem k)
  have hd_eq : blockRestrict S (x (k + 1) - x k) = d' := by
    rw [hSeq.2.2 k, blockUpdate_sub_self, blockRestrict_blockEmbed]
  have hmaj_cur : f (x (k + 1)) ≤ f (x k) + ⟪blockGrad f S (x k), d'⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.energyQuad (A S (x k)) d'.ofLp := by
    have hm := hMaj.2 S (x k) (blockRestrict S (x k) + d')
    rwa [blockSlice_add_eq, ← hSeq.2.2 k, blockQuadMajorant_add_eq] at hm
  have horth := inner_blockGrad_bd3mgWorkerStep (f := f) (hMaj.1 S xR) xR (dMem k)
  have hgamma : Matrix.energyQuad (gammaMatrix A S xR (x k)) d'.ofLp =
      Matrix.energyQuad (A S xR) d'.ofLp - (1 / 2 : ℝ) * Matrix.energyQuad (A S (x k)) d'.ofLp := by
    simp only [gammaMatrix_def, Matrix.energyQuad_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
  change f (x (k + 1)) - f (x k) ≤
    ⟪blockGrad f S (x k) - blockGrad f S xR, blockRestrict S (x (k + 1) - x k)⟫_ℝ -
      Matrix.energyQuad (gammaMatrix A S xR (x k)) (blockRestrict S (x (k + 1) - x k)).ofLp
  rw [hd_eq, inner_sub_left, hgamma]; linarith

/-- Literal curvature condition on `Γ^k_c` across all workers `c : Fin C`. -/
def HasLiteralMajorantCurvature
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (δ : ℕ → Fin N → ℕ)
    (blocks : ℕ → Fin C → Finset (Fin N)) (L : ℝ) (τ : ℕ) (νLow νBar : ℝ) : Prop :=
  0 < νLow ∧ 0 < νBar ∧ ∀ (k : ℕ) (c : Fin C),
    (L * Real.sqrt τ + νLow) • 1 ≤ gammaMatrix A (blocks k c) (delayedReadVec x δ k) (x k) ∧
      gammaMatrix A (blocks k c) (delayedReadVec x δ k) (x k) ≤ νBar • 1
theorem hasLiteralMajorantCurvature_def
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (δ : ℕ → Fin N → ℕ)
    (blocks : ℕ → Fin C → Finset (Fin N)) (L : ℝ) (τ : ℕ) (νLow νBar : ℝ) :
    HasLiteralMajorantCurvature A x δ blocks L τ νLow νBar = (0 < νLow ∧ 0 < νBar ∧ ∀ k c,
      (L * Real.sqrt τ + νLow) • 1 ≤ gammaMatrix A (blocks k c) (delayedReadVec x δ k) (x k) ∧
        gammaMatrix A (blocks k c) (delayedReadVec x δ k) (x k) ≤ νBar • 1) := rfl
@[simp, grind =] theorem hasLiteralMajorantCurvature_iff
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {δ : ℕ → Fin N → ℕ}
    {blocks : ℕ → Fin C → Finset (Fin N)} {L : ℝ} {τ : ℕ} {νLow νBar : ℝ} :
    HasLiteralMajorantCurvature A x δ blocks L τ νLow νBar ↔ 0 < νLow ∧ 0 < νBar ∧ ∀ k c,
      (L * Real.sqrt τ + νLow) • 1 ≤ gammaMatrix A (blocks k c) (delayedReadVec x δ k) (x k) ∧
        gammaMatrix A (blocks k c) (delayedReadVec x δ k) (x k) ≤ νBar • 1 := Iff.rfl

/-- Repaired `L√τ` majorant curvature condition on `S_upd k` (including `A ≤ νBar • 1`). -/
def HasMajorantCurvatureSqrt
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (δ : ℕ → Fin N → ℕ)
    (S_upd : ℕ → Finset (Fin N)) (L : ℝ) (τ : ℕ) (νLow νBar : ℝ) : Prop :=
  0 < νLow ∧ 0 < νBar ∧ ∀ k : ℕ,
    (L * Real.sqrt τ + νLow) • 1 ≤ gammaMatrix A (S_upd k) (delayedReadVec x δ k) (x k) ∧
      gammaMatrix A (S_upd k) (delayedReadVec x δ k) (x k) ≤ νBar • 1 ∧
      A (S_upd k) (delayedReadVec x δ k) ≤ νBar • 1
theorem hasMajorantCurvatureSqrt_def
    (A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (δ : ℕ → Fin N → ℕ)
    (S_upd : ℕ → Finset (Fin N)) (L : ℝ) (τ : ℕ) (νLow νBar : ℝ) :
    HasMajorantCurvatureSqrt A x δ S_upd L τ νLow νBar = (0 < νLow ∧ 0 < νBar ∧ ∀ k,
      (L * Real.sqrt τ + νLow) • 1 ≤ gammaMatrix A (S_upd k) (delayedReadVec x δ k) (x k) ∧
        gammaMatrix A (S_upd k) (delayedReadVec x δ k) (x k) ≤ νBar • 1 ∧
        A (S_upd k) (delayedReadVec x δ k) ≤ νBar • 1) := rfl
@[simp, grind =] theorem hasMajorantCurvatureSqrt_iff
    {A : ∀ S : Finset (Fin N), EuclideanSpace ℝ (Fin N) → Matrix S S ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin N)} {δ : ℕ → Fin N → ℕ}
    {S_upd : ℕ → Finset (Fin N)} {L : ℝ} {τ : ℕ} {νLow νBar : ℝ} :
    HasMajorantCurvatureSqrt A x δ S_upd L τ νLow νBar ↔ 0 < νLow ∧ 0 < νBar ∧ ∀ k,
      (L * Real.sqrt τ + νLow) • 1 ≤ gammaMatrix A (S_upd k) (delayedReadVec x δ k) (x k) ∧
        gammaMatrix A (S_upd k) (delayedReadVec x δ k) (x k) ≤ νBar • 1 ∧
        A (S_upd k) (delayedReadVec x δ k) ≤ νBar • 1 := Iff.rfl

end MasterWorkerAndAssumptions

/-! ### 5. Ablation Algorithms and Anisotropic Memory Gain -/

section Ablations

variable {N : ℕ}

/-- Single-column gradient search matrix `[-∇_{(S)} f(x)] : Matrix S (Fin 1) ℝ`. -/
noncomputable def singleGradMatrix (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : Matrix S (Fin 1) ℝ :=
  Matrix.of fun (i : S) (_ : Fin 1) ↦ -(blockGrad f S x).ofLp i
theorem singleGradMatrix_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    singleGradMatrix f S x = Matrix.of fun (i : S) (_ : Fin 1) ↦ -(blockGrad f S x).ofLp i := rfl
@[simp, grind =] theorem singleGradMatrix_apply (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (i : S) (j : Fin 1) :
    singleGradMatrix f S x i j = -(blockGrad f S x).ofLp i := rfl

/-- Asynchronous gradient descent (`Async-GD`) worker step via 1-column Ritz projection. -/
noncomputable def asyncGDStep (f : EuclideanSpace ℝ (Fin N) → ℝ) (L : ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 (-Matrix.ritzProjection (L • (1 : Matrix S S ℝ)) (singleGradMatrix f S x)
    (blockGrad f S x).ofLp)
theorem asyncGDStep_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (L : ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : asyncGDStep f L S x = WithLp.toLp 2
      (-Matrix.ritzProjection (L • (1 : Matrix S S ℝ)) (singleGradMatrix f S x)
        (blockGrad f S x).ofLp) := rfl

/-- Closed-form identification of `asyncGDStep`: `-(L⁻¹ • blockGrad f S x)` for `0 < L`. -/
theorem asyncGDStep_eq (f : EuclideanSpace ℝ (Fin N) → ℝ) {L : ℝ} (hL : 0 < L)
    (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    asyncGDStep f L S x = -(L⁻¹ • blockGrad f S x) := by
  let g := blockGrad f S x; let D₁ := singleGradMatrix f S x; let A : Matrix S S ℝ := L • 1
  have hA : A.PosDef := Matrix.PosDef.smul Matrix.PosDef.one hL
  let y : Fin 1 → ℝ := fun _ ↦ -L⁻¹
  have hD₁y : D₁ *ᵥ y = L⁻¹ • g.ofLp := by
    ext i; simp only [D₁, g, y, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, singleGradMatrix_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hAD : A *ᵥ (L⁻¹ • g.ofLp) = g.ofLp := by
    dsimp only [A]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hnorm : (D₁ᵀ * A * D₁) *ᵥ y = D₁ᵀ *ᵥ g.ofLp := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hD₁y, hAD]
  have hproj := (hA.mulVec_eq_ritzProjection_of_normal_eq D₁ g.ofLp y hnorm).symm
  ext i; rw [asyncGDStep_def]
  change -(Matrix.ritzProjection A D₁ g.ofLp i) = -(L⁻¹ * g.ofLp i); rw [hproj, hD₁y]; rfl

/-- Asynchronous conjugate gradient (`Async-CG`) worker step: `bd3mgWorkerStep` with `L • 1`. -/
noncomputable def asyncCGStep (f : EuclideanSpace ℝ (Fin N) → ℝ) (L : ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) : EuclideanSpace ℝ S :=
  bd3mgWorkerStep f S (L • (1 : Matrix S S ℝ)) x dMem
theorem asyncCGStep_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (L : ℝ) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) :
    asyncCGStep f L S x dMem = bd3mgWorkerStep f S (L • (1 : Matrix S S ℝ)) x dMem := rfl

/-- **Isotropic collapse of `Async-CG` to `Async-GD`**: when `A_{(S)} = L • 1` (`0 < L`),
`asyncCGStep` equals `asyncGDStep` independently of `dMem`. -/
theorem asyncCGStep_eq_asyncGDStep (f : EuclideanSpace ℝ (Fin N) → ℝ) {L : ℝ} (hL : 0 < L)
    (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (dMem : EuclideanSpace ℝ S) :
    asyncCGStep f L S x dMem = asyncGDStep f L S x := by
  let g := blockGrad f S x; let D := memoryGradMatrix f S x dMem; let A : Matrix S S ℝ := L • 1
  have hA : A.PosDef := Matrix.PosDef.smul Matrix.PosDef.one hL
  let y : Fin 2 → ℝ := ![-L⁻¹, 0]
  have hDy : D *ᵥ y = L⁻¹ • g.ofLp := by dsimp only [D]; rw [memoryGradMatrix_mulVec]; simp [y, g]
  have hAD : A *ᵥ (L⁻¹ • g.ofLp) = g.ofLp := by
    dsimp only [A]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hnorm : (Dᵀ * A * D) *ᵥ y = Dᵀ *ᵥ g.ofLp := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDy, hAD]
  have hproj := (hA.mulVec_eq_ritzProjection_of_normal_eq D g.ofLp y hnorm).symm
  rw [asyncGDStep_eq f hL S x]; ext i; rw [asyncCGStep_def, bd3mgWorkerStep_def]
  change -(Matrix.ritzProjection A D g.ofLp i) = -(L⁻¹ * g.ofLp i); rw [hproj, hDy]; rfl

/-- Asynchronous MM (`Async-MM`) worker step `-AS⁻¹ *ᵥ ∇_{(S)} f(x)` without subspace reduction. -/
noncomputable def asyncMMStep (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (AS : Matrix S S ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 (-(AS⁻¹ *ᵥ (blockGrad f S x).ofLp))
theorem asyncMMStep_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (AS : Matrix S S ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    asyncMMStep f S AS x = WithLp.toLp 2 (-(AS⁻¹ *ᵥ (blockGrad f S x).ofLp)) := rfl
@[simp, grind =] theorem asyncMMStep_ofLp (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (AS : Matrix S S ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    (asyncMMStep f S AS x).ofLp = -(AS⁻¹ *ᵥ (blockGrad f S x).ofLp) := rfl
/-- Full-block Ritz–Galerkin representation of the `Async-MM` step `-AS⁻¹ *ᵥ ∇_{(S)} f(x)` for a
positive definite block curvature matrix `AS`. -/
theorem asyncMMStep_eq_full_ritzProjection {f : EuclideanSpace ℝ (Fin N) → ℝ} {S : Finset (Fin N)}
    {AS : Matrix S S ℝ} (hA : AS.PosDef) (x : EuclideanSpace ℝ (Fin N)) :
    asyncMMStep f S AS x =
      WithLp.toLp 2 (-Matrix.ritzProjection AS (1 : Matrix S S ℝ) (blockGrad f S x).ofLp) := by
  have hinj : Function.Injective (1 : Matrix S S ℝ).mulVec := fun u v huv ↦ by
    simpa only [Matrix.one_mulVec] using huv
  rw [hA.ritzProjection_eq_inv_of_injective hinj]; simp [asyncMMStep_def]

/-- Gradient-only 1-column MM Ritz step on block `S` with metric `AS`. -/
noncomputable def singleGradMMStep (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (AS : Matrix S S ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 (-Matrix.ritzProjection AS (singleGradMatrix f S x) (blockGrad f S x).ofLp)
theorem singleGradMMStep_def (f : EuclideanSpace ℝ (Fin N) → ℝ) (S : Finset (Fin N))
    (AS : Matrix S S ℝ) (x : EuclideanSpace ℝ (Fin N)) : singleGradMMStep f S AS x =
      WithLp.toLp 2 (-Matrix.ritzProjection AS (singleGradMatrix f S x) (blockGrad f S x).ofLp) :=
  rfl

/-- **Anisotropic memory-gain witness**: on `Fin 2` with `S = Finset.univ` and `AS = diag(4, 1)`,
the 2-column `bd3mgWorkerStep` achieves a strictly smaller `blockQuadMajorant` value than the
1-column gradient-only Ritz step `singleGradMMStep`. -/
theorem exists_anisotropic_bd3mgWorkerStep_strict_memory_gain :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (AS : Matrix (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2)) ℝ)
      (x : EuclideanSpace ℝ (Fin 2))
      (dMem : EuclideanSpace ℝ (Finset.univ : Finset (Fin 2))),
      AS.PosDef ∧ dMem ≠ 0 ∧
      blockQuadMajorant f AS x
          (blockRestrict Finset.univ x + bd3mgWorkerStep f Finset.univ AS x dMem) <
        blockQuadMajorant f AS x
          (blockRestrict Finset.univ x + singleGradMMStep f Finset.univ AS x) := by
  let S : Finset (Fin 2) := Finset.univ
  let i0 : S := ⟨0, Finset.mem_univ 0⟩; let i1 : S := ⟨1, Finset.mem_univ 1⟩
  have hsumS : ∀ φ : S → ℝ, ∑ i : S, φ i = φ i0 + φ i1 := fun φ ↦ by
    change ∑ i ∈ S.attach, φ i = φ i0 + φ i1
    have hatt : S.attach = {i0, i1} := by ext ⟨j, _⟩; fin_cases j <;> simp [i0, i1]
    have hne01 : i0 ≠ i1 := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [i0, i1] at hv
    rw [hatt, Finset.sum_pair hne01]
  let Afull : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let AS : Matrix S S ℝ := principalSubmatrix Afull S
  have hAS : AS.PosDef := posDef_principalSubmatrix
    (Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num) S
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ⟪x, z⟫_ℝ
  let dMem : EuclideanSpace ℝ S := WithLp.toLp 2 fun i : S ↦ if i.1 = 0 then 0 else 1
  have hdMem_ne : dMem ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun (congrArg WithLp.ofLp h0) i1; simp [dMem, i1] at h1
  have hgrad : gradient f x = x :=
    ((hasGradientAt_iff_hasFDerivAt.mpr
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x).hasFDerivAt)).gradient
  have hx0 : (gradient f x).ofLp 0 = 1 := by rw [hgrad]; rfl
  have hx1 : (gradient f x).ofLp 1 = 1 := by rw [hgrad]; rfl
  have hAS_mulVec : ∀ v : S → ℝ, AS *ᵥ v = fun i : S ↦ if i.1 = 0 then 4 * v i0 else v i1 := by
    intro v; ext ⟨j, hj⟩; simp only [Matrix.mulVec, dotProduct, hsumS]
    fin_cases j <;> simp [AS, Afull, i0, i1]
  let y₂ : Fin 2 → ℝ := ![1 / 4, -3 / 4]
  have hD₂ : memoryGradMatrix f S x dMem *ᵥ y₂ =
      fun i : S ↦ if i.1 = 0 then -1 / 4 else -1 := by
    ext ⟨j, hj⟩; rw [memoryGradMatrix_mulVec]
    fin_cases j <;> simp [y₂, dMem, hx0, hx1] <;> norm_num
  have hnorm₂ : ((memoryGradMatrix f S x dMem)ᵀ * AS * memoryGradMatrix f S x dMem) *ᵥ (-y₂) =
      (memoryGradMatrix f S x dMem)ᵀ *ᵥ (blockGrad f S x).ofLp := by
    rw [Matrix.mulVec_neg, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hD₂,
      hAS_mulVec]
    ext k; fin_cases k
    · simp only [memoryGradMatrix_transpose_mulVec, Pi.neg_apply, dotProduct, hsumS,
        blockGrad_ofLp, i0, i1, hx0, hx1]; norm_num
    · simp only [memoryGradMatrix_transpose_mulVec, Pi.neg_apply, dotProduct, hsumS,
        blockGrad_ofLp, dMem, i0, i1, hx0, hx1]; norm_num
  have hstep₂ : (bd3mgWorkerStep f S AS x dMem).ofLp = memoryGradMatrix f S x dMem *ᵥ y₂ := by
    have hproj := (hAS.mulVec_eq_ritzProjection_of_normal_eq
      (memoryGradMatrix f S x dMem) (blockGrad f S x).ofLp (-y₂) hnorm₂).symm
    rw [bd3mgWorkerStep_def]
    change -(Matrix.ritzProjection AS (memoryGradMatrix f S x dMem) (blockGrad f S x).ofLp) = _
    rw [hproj, Matrix.mulVec_neg, neg_neg]
  let y₁ : Fin 1 → ℝ := fun _ ↦ 2 / 5
  have hD₁ : singleGradMatrix f S x *ᵥ y₁ = fun _ : S ↦ -2 / 5 := by
    ext ⟨j, hj⟩; fin_cases j <;> simp [y₁, Matrix.mulVec, dotProduct, hx0, hx1] <;> norm_num
  have hnorm₁ : ((singleGradMatrix f S x)ᵀ * AS * singleGradMatrix f S x) *ᵥ (-y₁) =
      (singleGradMatrix f S x)ᵀ *ᵥ (blockGrad f S x).ofLp := by
    rw [Matrix.mulVec_neg, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hD₁,
      hAS_mulVec]
    ext k; fin_cases k
    simp only [Matrix.mulVec, Matrix.transpose_apply, singleGradMatrix_apply, Pi.neg_apply,
      dotProduct, hsumS, blockGrad_ofLp, i0, i1, hx0, hx1]; norm_num
  have hstep₁ : (singleGradMMStep f S AS x).ofLp = singleGradMatrix f S x *ᵥ y₁ := by
    have hproj := (hAS.mulVec_eq_ritzProjection_of_normal_eq
      (singleGradMatrix f S x) (blockGrad f S x).ofLp (-y₁) hnorm₁).symm
    rw [singleGradMMStep_def]
    change -(Matrix.ritzProjection AS (singleGradMatrix f S x) (blockGrad f S x).ofLp) = _
    rw [hproj, Matrix.mulVec_neg, neg_neg]
  have hval₂ : blockQuadMajorant f AS x (blockRestrict S x + bd3mgWorkerStep f S AS x dMem) =
      f x - 5 / 8 := by
    rw [blockQuadMajorant_add_bd3mgWorkerStep hAS, hstep₂, hD₂, Matrix.energyQuad_apply,
      hAS_mulVec]
    simp only [dotProduct, hsumS, i0, i1]; norm_num
  have hval₁ : blockQuadMajorant f AS x (blockRestrict S x + singleGradMMStep f S AS x) =
      f x - 2 / 5 := by
    rw [blockQuadMajorant_add_eq, inner_eq_dotProduct_ofLp, hstep₁, hD₁, Matrix.energyQuad_apply,
      hAS_mulVec]
    simp only [dotProduct, hsumS, blockGrad_ofLp, hx0, hx1, i0, i1]; norm_num; ring
  exact ⟨f, AS, x, dMem, hAS, hdMem_ne, by linarith⟩
end Ablations
end Papers.arxiv_2002_02328
