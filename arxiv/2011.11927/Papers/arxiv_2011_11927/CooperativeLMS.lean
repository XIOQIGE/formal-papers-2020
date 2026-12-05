module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Satoshi Takabe,
   "Acceleration of Cooperative Least Mean Square via Chebyshev Periodical Successive
   Over-Relaxation", arXiv:2011.11927 (v1), https://arxiv.org/abs/2011.11927. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2011_11927.LinearAlgebraHelpers

/-!
# Cooperative Least Mean Square Formulation and Global Iteration

This module formalizes the mathematical setup, regularized global objective function,
proximal gradient decomposition, agent-level cooperative LMS iteration, global error evolution,
and averaged squared error (ASE) performance measures for the cooperative Least Mean Square (LMS)
algorithm under standard Lean axioms.

## Main declarations

* `lmsObjective`, `IsLmsMinimizer`, `lmsNormalMatrix`, `lmsNormalVector`: standard centralized
  LMS objective and normal equations, with `isLmsMinimizer_iff_normalEq`,
  `posDef_lmsNormalMatrix_iff`, and `existsUnique_isLmsMinimizer`.
* `agentBlockDiag`, `consensusMatrix`: block-diagonal operator across agents and Kronecker-lifted
  average consensus operator `(I - η L) ⊗ I_N`.
* `laplacian_kronecker_quadratic_eq_sum_neighbor`: Dirichlet energy identity for `L ⊗ I_N`.
* `coopLmsObjective`, `IsCoopLmsMinimizer`, `coopLmsHessian`: regularized cooperative LMS global
  loss, Hessian positive definiteness (`posDef_coopLmsHessian`), and unique global minimizer
  (`existsUnique_isCoopLmsMinimizer`) on connected graphs.
* `localGradMatrix`, `localGradOffset`, `coopLmsBlockDiag`, `coopLmsOffset`: local and global
  gradient descent step operators (`gradStepLocal_eq_affine`, `gradStepGlobal_eq`,
  `consensusStepLocal_eq_consensusMatrix`).
* `coopLmsIter`, `coopLmsMatrix`, `coopLmsGlobalIter`, `IsCoopLmsFixedPoint`: equivalence between
  agent-level cooperative LMS iteration and global affine fixed-point evolution
  (`coopLmsIter_eq_coopLmsGlobalIter`, `coopLmsGlobalIter_sub_fixedPoint`,
  `coopLmsGlobalIter_sub_fixedPoint_eq_pow`).
* `coopAse`, `noncoopAse`: averaged squared error performance measures.
-/

@[expose] public section

open Finset Matrix
open scoped Kronecker

namespace Papers.arxiv_2011_11927

/-! ### Standard LMS problem -/

/-- Global centralized least mean square (LMS) objective function across all agents. -/
noncomputable def lmsObjective {V : Type*} [Fintype V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (x : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : V, ∑ i : Fin m, (y k i - (H k *ᵥ x) i) ^ 2

/-- Predicate stating that `xStar` is a global minimizer of `lmsObjective`. -/
def IsLmsMinimizer {V : Type*} [Fintype V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (xStar : Fin N → ℝ) : Prop :=
  ∀ x : Fin N → ℝ, lmsObjective H y xStar ≤ lmsObjective H y x

/-- Normal matrix `∑ k, H kᵀ * H k` of the centralized LMS problem. -/
def lmsNormalMatrix {V : Type*} [Fintype V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ k : V, (H k)ᵀ * H k

/-- Normal right-hand side vector `∑ k, H kᵀ *ᵥ y k` of the centralized LMS problem. -/
def lmsNormalVector {V : Type*} [Fintype V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) : Fin N → ℝ :=
  ∑ k : V, (H k)ᵀ *ᵥ y k

private theorem dotProduct_transpose_mulVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    u ⬝ᵥ (Aᵀ *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem dotProduct_lmsNormalMatrix_mulVec {V : Type*} [Fintype V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (d : Fin N → ℝ) :
    d ⬝ᵥ (lmsNormalMatrix H *ᵥ d) = ∑ k : V, ∑ i : Fin m, (H k *ᵥ d) i ^ 2 := by
  rw [lmsNormalMatrix, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]
  simp only [dotProduct, sq]

private theorem dotProduct_lmsNormalResidual {V : Type*} [Fintype V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (xStar d : Fin N → ℝ) :
    d ⬝ᵥ (lmsNormalMatrix H *ᵥ xStar - lmsNormalVector H y) =
      ∑ k : V, ∑ i : Fin m, (H k *ᵥ d) i * ((H k *ᵥ xStar) i - y k i) := by
  rw [lmsNormalMatrix, lmsNormalVector, dotProduct_sub, sum_mulVec, dotProduct_sum,
    dotProduct_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
  simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]

private theorem lmsObjective_add {V : Type*} [Fintype V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (xStar d : Fin N → ℝ) :
    lmsObjective H y (xStar + d) =
      lmsObjective H y xStar +
        d ⬝ᵥ (lmsNormalMatrix H *ᵥ xStar - lmsNormalVector H y) +
        (1 / 2 : ℝ) * (d ⬝ᵥ (lmsNormalMatrix H *ᵥ d)) := by
  rw [dotProduct_lmsNormalResidual, dotProduct_lmsNormalMatrix_mulVec]
  simp only [lmsObjective, mulVec_add, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- A vector minimizes `lmsObjective` if and only if it satisfies the normal equations. -/
theorem isLmsMinimizer_iff_normalEq {V : Type*} [Fintype V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (xStar : Fin N → ℝ) :
    IsLmsMinimizer H y xStar ↔ lmsNormalMatrix H *ᵥ xStar = lmsNormalVector H y := by
  refine ⟨fun hMin ↦ ?_, fun hEq x ↦ ?_⟩
  · set g := lmsNormalMatrix H *ᵥ xStar - lmsNormalVector H y
    set c := g ⬝ᵥ (lmsNormalMatrix H *ᵥ g)
    set s := g ⬝ᵥ g
    have hc : 0 ≤ c := by
      change 0 ≤ g ⬝ᵥ (lmsNormalMatrix H *ᵥ g)
      rw [dotProduct_lmsNormalMatrix_mulVec]
      exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hs : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g i)
    have hquad : ∀ t : ℝ, 0 ≤ -t * s + (1 / 2 : ℝ) * t ^ 2 * c := fun t ↦ by
      have hle := sub_nonneg.mpr (hMin (xStar + (-t) • g))
      rw [lmsObjective_add, smul_dotProduct, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at hle
      linarith
    have hs0 : s = 0 := by
      by_cases hc0 : c = 0
      · have h1 := hquad 1
        rw [hc0] at h1
        linarith
      · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have ht := hquad (s / c)
        have hid : -(s / c) * s + (1 / 2 : ℝ) * (s / c) ^ 2 * c = -(s ^ 2 / (2 * c)) := by
          field_simp
          ring
        rw [hid, neg_nonneg] at ht
        have hsq : s ^ 2 ≤ 0 := by
          by_contra! hpos
          exact absurd ht (not_le.mpr (div_pos hpos (by positivity)))
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg s))
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hs0)
  · have hx : x = xStar + (x - xStar) := (add_sub_cancel xStar x).symm
    rw [hx, lmsObjective_add, hEq, sub_self, dotProduct_zero, add_zero,
      dotProduct_lmsNormalMatrix_mulVec]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ k : V, ∑ i : Fin m, (H k *ᵥ (x - xStar)) i ^ 2 :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith

/-- The normal matrix `lmsNormalMatrix H` is positive definite if and only if the stacked
observation map has trivial kernel. -/
theorem posDef_lmsNormalMatrix_iff {V : Type*} [Fintype V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) :
    (lmsNormalMatrix H).PosDef ↔ ∀ x : Fin N → ℝ, (∀ k : V, H k *ᵥ x = 0) → x = 0 := by
  have hHerm : (lmsNormalMatrix H).IsHermitian :=
    isSelfAdjoint_sum Finset.univ fun k _ ↦ by
      have h := isHermitian_conjTranspose_mul_self (H k)
      rwa [conjTranspose_eq_transpose_of_trivial] at h
  rw [posDef_iff_dotProduct_mulVec]
  simp only [hHerm, true_and, star_trivial, dotProduct_lmsNormalMatrix_mulVec]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · by_contra hx0
    have hpos := h hx0
    simp [hx] at hpos
  · have hnonneg_k : ∀ k : V, 0 ≤ ∑ i : Fin m, (H k *ᵥ x) i ^ 2 :=
      fun k ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hnonneg : 0 ≤ ∑ k : V, ∑ i : Fin m, (H k *ᵥ x) i ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ hnonneg_k k
    refine lt_of_le_of_ne' hnonneg fun hzero ↦ hx (h x fun k ↦ ?_)
    have h1 : ∑ i : Fin m, (H k *ᵥ x) i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun k _ ↦ hnonneg_k k).mp hzero k
        (Finset.mem_univ k)
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin m)), (H k *ᵥ x) i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg _).mp h1
    ext i
    exact sq_eq_zero_iff.mp (h2 i (Finset.mem_univ i))

/-- When the stacked observation map has trivial kernel, the centralized LMS problem has a
unique global minimizer. -/
theorem existsUnique_isLmsMinimizer {V : Type*} [Fintype V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ)
    (hH : ∀ x : Fin N → ℝ, (∀ k : V, H k *ᵥ x = 0) → x = 0)
    (y : V → Fin m → ℝ) :
    ∃! xStar : Fin N → ℝ, IsLmsMinimizer H y xStar := by
  have hPosDef : (lmsNormalMatrix H).PosDef := (posDef_lmsNormalMatrix_iff H).mpr hH
  obtain ⟨xStar, hxStar⟩ :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hPosDef.isUnit (lmsNormalVector H y)
  refine ⟨xStar, (isLmsMinimizer_iff_normalEq H y xStar).mpr hxStar, fun x hx ↦ ?_⟩
  exact hPosDef.mulVec_injective (((isLmsMinimizer_iff_normalEq H y x).mp hx).trans hxStar.symm)

private theorem kronecker_one_mulVec_apply {V : Type*} [Fintype V] {N : ℕ}
    (M : Matrix V V ℝ) (χ : V × Fin N → ℝ) (k : V) (r : Fin N) :
    ((M ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ χ) (k, r) =
      (M *ᵥ (fun j ↦ χ (j, r))) k := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

/-- Quadratic form of the lifted graph Laplacian `L ⊗ I_N` as half the sum of squared neighbor
differences across all coordinates. -/
theorem laplacian_kronecker_quadratic_eq_sum_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ} (χ : V × Fin N → ℝ) :
    χ ⬝ᵥ (((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ χ) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, ∑ r : Fin N,
        (χ (i, r) - χ (j, r)) ^ 2 := by
  have h1 :
      χ ⬝ᵥ (((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ χ) =
        ∑ r : Fin N, (fun j ↦ χ (j, r)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (fun j ↦ χ (j, r))) := by
    simp only [dotProduct, Fintype.sum_prod_type, kronecker_one_mulVec_apply]
    exact Finset.sum_comm
  have h2 : ∀ v : V → ℝ,
      v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) =
        (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ G.neighborFinset i, (v i - v j) ^ 2 := by
    intro v
    rw [← toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ v, div_eq_mul_one_div, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp
  simp_rw [h1, h2, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-! ### Regularized cooperative LMS objective and strict convexity -/

/-- Global regularized objective function for cooperative LMS over a sensor network. -/
noncomputable def coopLmsObjective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (η : ℝ)
    (χ : V × Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : V, ∑ i : Fin m, (y k i - (H k *ᵥ (fun r ↦ χ (k, r))) i) ^ 2 +
    η * (χ ⬝ᵥ (((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ χ))

/-- Predicate stating that `χStar` is a global minimizer of `coopLmsObjective`. -/
def IsCoopLmsMinimizer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (η : ℝ)
    (χStar : V × Fin N → ℝ) : Prop :=
  ∀ χ : V × Fin N → ℝ, coopLmsObjective G H y η χStar ≤ coopLmsObjective G H y η χ

/-- Hessian matrix of the regularized cooperative LMS objective `coopLmsObjective`. -/
def coopLmsHessian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (η : ℝ) :
    Matrix (V × Fin N) (V × Fin N) ℝ :=
  agentBlockDiag (fun k ↦ (H k)ᵀ * H k) +
    (2 * η) • ((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))

private theorem dotProduct_agentBlockDiag_gram {V : Type*} [Fintype V] [DecidableEq V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (d : V × Fin N → ℝ) :
    d ⬝ᵥ (agentBlockDiag (fun k ↦ (H k)ᵀ * H k) *ᵥ d) =
      ∑ k : V, ∑ i : Fin m, (H k *ᵥ (fun r ↦ d (k, r))) i ^ 2 := by
  simp only [dotProduct, Fintype.sum_prod_type, agentBlockDiag_mulVec_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk :
      (∑ r : Fin N, d (k, r) * (((H k)ᵀ * H k) *ᵥ (fun s ↦ d (k, s))) r) =
        (fun r ↦ d (k, r)) ⬝ᵥ (((H k)ᵀ * H k) *ᵥ (fun s ↦ d (k, s))) := rfl
  rw [hk, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  simp only [dotProduct, sq]

private theorem dotProduct_coopLmsResidual {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (η : ℝ)
    (χStar d : V × Fin N → ℝ) :
    d ⬝ᵥ (coopLmsHessian G H η *ᵥ χStar - fun p ↦ ((H p.1)ᵀ *ᵥ y p.1) p.2) =
      (∑ k : V, ∑ i : Fin m,
        (H k *ᵥ (fun r ↦ d (k, r))) i * ((H k *ᵥ (fun r ↦ χStar (k, r))) i - y k i)) +
        (2 * η) * (d ⬝ᵥ (((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ χStar)) := by
  rw [coopLmsHessian, add_mulVec, smul_mulVec, add_sub_right_comm, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, Fintype.sum_prod_type, Pi.sub_apply, agentBlockDiag_mulVec_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hk :
      (∑ r : Fin N, d (k, r) * (((H k)ᵀ * H k) *ᵥ (fun s ↦ χStar (k, s))) r) -
        (∑ r : Fin N, d (k, r) * ((H k)ᵀ *ᵥ y k) r) =
        (fun r ↦ d (k, r)) ⬝ᵥ (((H k)ᵀ * H k) *ᵥ (fun s ↦ χStar (k, s))) -
          (fun r ↦ d (k, r)) ⬝ᵥ ((H k)ᵀ *ᵥ y k) := rfl
  rw [hk, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
  simp only [dotProduct, ← Finset.sum_sub_distrib]

private theorem coopLmsObjective_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (η : ℝ)
    (χStar d : V × Fin N → ℝ) :
    coopLmsObjective G H y η (χStar + d) =
      coopLmsObjective G H y η χStar +
        d ⬝ᵥ (coopLmsHessian G H η *ᵥ χStar - fun p ↦ ((H p.1)ᵀ *ᵥ y p.1) p.2) +
        (1 / 2 : ℝ) * (d ⬝ᵥ (coopLmsHessian G H η *ᵥ d)) := by
  set M_L := (G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)
  have hML_symm : M_L.IsSymm := by
    ext ⟨i, r⟩ ⟨j, s⟩
    simp [M_L, (G.isSymm_lapMatrix ℝ).apply i j, isSymm_one.apply r s]
  have hML_comm : χStar ⬝ᵥ (M_L *ᵥ d) = d ⬝ᵥ (M_L *ᵥ χStar) := by
    rw [dotProduct_comm, ← vecMul_transpose, hML_symm.eq, ← dotProduct_mulVec]
  have hML_expand :
      (χStar + d) ⬝ᵥ (M_L *ᵥ (χStar + d)) =
        χStar ⬝ᵥ (M_L *ᵥ χStar) + 2 * (d ⬝ᵥ (M_L *ᵥ χStar)) + d ⬝ᵥ (M_L *ᵥ d) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hML_comm]
    ring
  have hHess_d :
      d ⬝ᵥ (coopLmsHessian G H η *ᵥ d) =
        (∑ k : V, ∑ i : Fin m, (H k *ᵥ (fun r ↦ d (k, r))) i ^ 2) +
          (2 * η) * (d ⬝ᵥ (M_L *ᵥ d)) := by
    rw [coopLmsHessian, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, dotProduct_agentBlockDiag_gram]
  have hLMS_part :
      (1 / 2 : ℝ) * ∑ k : V, ∑ i : Fin m,
          (y k i - (H k *ᵥ (fun r ↦ (χStar + d) (k, r))) i) ^ 2 =
        (1 / 2 : ℝ) * ∑ k : V, ∑ i : Fin m,
            (y k i - (H k *ᵥ (fun r ↦ χStar (k, r))) i) ^ 2 +
          (∑ k : V, ∑ i : Fin m,
            (H k *ᵥ (fun r ↦ d (k, r))) i * ((H k *ᵥ (fun r ↦ χStar (k, r))) i - y k i)) +
          (1 / 2 : ℝ) * ∑ k : V, ∑ i : Fin m, (H k *ᵥ (fun r ↦ d (k, r))) i ^ 2 := by
    have hfun : ∀ k : V,
        (fun r ↦ (χStar + d) (k, r)) = (fun r ↦ χStar (k, r)) + (fun r ↦ d (k, r)) :=
      fun _ ↦ rfl
    simp_rw [hfun, mulVec_add, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp only [coopLmsObjective]
  rw [hLMS_part, hML_expand, dotProduct_coopLmsResidual, hHess_d]
  ring

/-- The cooperative LMS Hessian is positive definite when `G` is connected, `0 < η`, and the
stacked observation map has trivial kernel. -/
theorem posDef_coopLmsHessian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ}
    (hH : ∀ x : Fin N → ℝ, (∀ k : V, H k *ᵥ x = 0) → x = 0)
    {η : ℝ} (hη : 0 < η) :
    (coopLmsHessian G H η).PosDef := by
  set M_L := (G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)
  have hHerm : (coopLmsHessian G H η).IsHermitian := by
    refine IsHermitian.add (isHermitian_agentBlockDiag fun k ↦ ?_) ?_
    · have h := isHermitian_conjTranspose_mul_self (H k)
      rwa [conjTranspose_eq_transpose_of_trivial] at h
    · rw [isHermitian_iff_isSymm]
      ext ⟨i, r⟩ ⟨j, s⟩
      simp [(G.isSymm_lapMatrix ℝ).apply i j, isSymm_one.apply r s]
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun χ hχ ↦ ?_
  rw [star_trivial, coopLmsHessian, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_agentBlockDiag_gram]
  have hML_split :
      χ ⬝ᵥ (M_L *ᵥ χ) =
        ∑ r : Fin N, (fun j ↦ χ (j, r)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (fun j ↦ χ (j, r))) := by
    simp only [M_L, dotProduct, Fintype.sum_prod_type, kronecker_one_mulVec_apply]
    exact Finset.sum_comm
  have hML_nonneg : ∀ r : Fin N,
      0 ≤ (fun j ↦ χ (j, r)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (fun j ↦ χ (j, r))) :=
    fun r ↦ by simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg (fun j ↦ χ (j, r))
  have hterm1 : 0 ≤ ∑ k : V, ∑ i : Fin m, (H k *ᵥ (fun r ↦ χ (k, r))) i ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hterm2 : 0 ≤ (2 * η) * (χ ⬝ᵥ (M_L *ᵥ χ)) := by
    rw [hML_split]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ hML_nonneg r)
  refine lt_of_le_of_ne' (add_nonneg hterm1 hterm2) fun hzero ↦ hχ ?_
  have h1_zero : (∑ k : V, ∑ i : Fin m, (H k *ᵥ (fun r ↦ χ (k, r))) i ^ 2) = 0 :=
    le_antisymm (by linarith) hterm1
  have h2_zero : (2 * η) * (χ ⬝ᵥ (M_L *ᵥ χ)) = 0 :=
    le_antisymm (by linarith) hterm2
  have hML_zero : χ ⬝ᵥ (M_L *ᵥ χ) = 0 :=
    (mul_eq_zero.mp h2_zero).resolve_left (by positivity)
  rw [hML_split] at hML_zero
  have hconst : ∀ (k₁ k₂ : V) (r : Fin N), χ (k₁, r) = χ (k₂, r) := by
    intro k₁ k₂ r
    have hr : (fun j ↦ χ (j, r)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (fun j ↦ χ (j, r))) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun r _ ↦ hML_nonneg r).mp hML_zero r
        (Finset.mem_univ r)
    rw [← toLinearMap₂'_apply',
      G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ] at hr
    exact hr k₁ k₂ (hG.preconnected k₁ k₂)
  obtain ⟨k₀⟩ := hG.nonempty
  let x : Fin N → ℝ := fun r ↦ χ (k₀, r)
  have hx_eq : ∀ k : V, (fun r ↦ χ (k, r)) = x := fun k ↦ funext fun r ↦ hconst k k₀ r
  have hx0 : x = 0 := by
    refine hH x fun k ↦ ?_
    have hk : ∑ i : Fin m, (H k *ᵥ (fun r ↦ χ (k, r))) i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        fun k _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _).mp h1_zero k (Finset.mem_univ k)
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin m)), (H k *ᵥ (fun r ↦ χ (k, r))) i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg _).mp hk
    ext i
    rw [← hx_eq k]
    exact sq_eq_zero_iff.mp (hi i (Finset.mem_univ i))
  ext ⟨k, r⟩
  exact (hconst k k₀ r).trans (congrFun hx0 r)

/-- On a connected graph with `0 < η` and trivial stacked kernel, `coopLmsObjective` admits a
unique global minimizer. -/
theorem existsUnique_isCoopLmsMinimizer {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ)
    (hH : ∀ x : Fin N → ℝ, (∀ k : V, H k *ᵥ x = 0) → x = 0)
    (y : V → Fin m → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃! χStar : V × Fin N → ℝ, IsCoopLmsMinimizer G H y η χStar := by
  have hPosDef := posDef_coopLmsHessian hG hH hη
  let rhs : V × Fin N → ℝ := fun p ↦ ((H p.1)ᵀ *ᵥ y p.1) p.2
  obtain ⟨χStar, hχStar⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hPosDef.isUnit rhs
  have hMin : ∀ χ : V × Fin N → ℝ,
      IsCoopLmsMinimizer G H y η χ ↔ coopLmsHessian G H η *ᵥ χ = rhs := by
    intro χ
    refine ⟨fun h ↦ ?_, fun hEq χ' ↦ ?_⟩
    · set g := coopLmsHessian G H η *ᵥ χ - rhs
      have hg0 : g ⬝ᵥ g = 0 := by
        by_contra hne
        have hg_ne : g ≠ 0 := fun hg ↦ hne (by simp [hg])
        have hcpos : 0 < g ⬝ᵥ (coopLmsHessian G H η *ᵥ g) := by
          simpa using hPosDef.dotProduct_mulVec_pos hg_ne
        set s := g ⬝ᵥ g
        set c := g ⬝ᵥ (coopLmsHessian G H η *ᵥ g)
        have hle := sub_nonneg.mpr (h (χ + (-(s / c)) • g))
        rw [coopLmsObjective_add, smul_dotProduct, mulVec_smul, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hle
        have hid :
            -(s / c) * s + (1 / 2 : ℝ) * (-(s / c) * (-(s / c) * c)) = -(s ^ 2 / (2 * c)) := by
          field_simp
          ring
        have hle' : 0 ≤ -(s / c) * s + (1 / 2 : ℝ) * (-(s / c) * (-(s / c) * c)) := by
          linarith
        rw [hid, neg_nonneg] at hle'
        have hs0 : s = 0 := by
          by_contra hsne
          have hpos : 0 < s ^ 2 / (2 * c) := div_pos (sq_pos_of_ne_zero hsne) (by positivity)
          exact absurd hle' (not_le.mpr hpos)
        exact hne hs0
      exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hg0)
    · have hχ' : χ' = χ + (χ' - χ) := (add_sub_cancel χ χ').symm
      rw [hχ', coopLmsObjective_add, hEq, sub_self, dotProduct_zero, add_zero]
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ((χ' - χ) ⬝ᵥ (coopLmsHessian G H η *ᵥ (χ' - χ))) := by
        have := hPosDef.posSemidef.dotProduct_mulVec_nonneg (χ' - χ)
        rw [star_trivial] at this
        positivity
      linarith
  refine ⟨χStar, (hMin χStar).mpr hχStar, fun χ hχ ↦ ?_⟩
  exact hPosDef.mulVec_injective (((hMin χ).mp hχ).trans hχStar.symm)

/-! ### Gradient descent and average consensus steps -/

/-- Local gradient descent matrix `I_N - μ H_kᵀ H_k` for a single agent. -/
def localGradMatrix {m N : ℕ} (H : Matrix (Fin m) (Fin N) ℝ) (μ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  1 - μ • (Hᵀ * H)

/-- Definitional unfolding of `localGradMatrix`. -/
lemma localGradMatrix_def {m N : ℕ} (H : Matrix (Fin m) (Fin N) ℝ) (μ : ℝ) :
    localGradMatrix H μ = 1 - μ • (Hᵀ * H) :=
  rfl

/-- The local gradient descent matrix `localGradMatrix H μ` is Hermitian. -/
theorem isHermitian_localGradMatrix {m N : ℕ} (H : Matrix (Fin m) (Fin N) ℝ) (μ : ℝ) :
    (localGradMatrix H μ).IsHermitian := by
  have hgram : (Hᵀ * H).IsHermitian := by
    have h := isHermitian_conjTranspose_mul_self H
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  exact isHermitian_one.sub (hgram.smul (IsSelfAdjoint.all μ))

/-- Local gradient descent offset `μ H_kᵀ y_k` for a single agent. -/
def localGradOffset {m N : ℕ} (H : Matrix (Fin m) (Fin N) ℝ) (y : Fin m → ℝ) (μ : ℝ) :
    Fin N → ℝ :=
  μ • (Hᵀ *ᵥ y)

/-- Definitional unfolding of `localGradOffset`. -/
lemma localGradOffset_def {m N : ℕ} (H : Matrix (Fin m) (Fin N) ℝ) (y : Fin m → ℝ) (μ : ℝ) :
    localGradOffset H y μ = μ • (Hᵀ *ᵥ y) :=
  rfl

/-- Global block-diagonal matrix `D = blockDiag (I_N - μ H_kᵀ H_k)` of local gradient steps. -/
def coopLmsBlockDiag {V : Type*} [DecidableEq V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (μ : ℝ) :
    Matrix (V × Fin N) (V × Fin N) ℝ :=
  agentBlockDiag (fun k ↦ localGradMatrix (H k) μ)

/-- Definitional unfolding of `coopLmsBlockDiag`. -/
lemma coopLmsBlockDiag_def {V : Type*} [DecidableEq V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (μ : ℝ) :
    coopLmsBlockDiag H μ = agentBlockDiag (fun k ↦ localGradMatrix (H k) μ) :=
  rfl

/-- The block-diagonal gradient operator `coopLmsBlockDiag H μ` is Hermitian. -/
theorem isHermitian_coopLmsBlockDiag {V : Type*} [DecidableEq V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (μ : ℝ) :
    (coopLmsBlockDiag H μ).IsHermitian :=
  isHermitian_agentBlockDiag fun k ↦ isHermitian_localGradMatrix (H k) μ

/-- Global stacked offset vector `β = (μ H_kᵀ y_k)_{k ∈ V}` of local gradient steps. -/
def coopLmsOffset {V : Type*} {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (μ : ℝ) :
    V × Fin N → ℝ :=
  fun p ↦ localGradOffset (H p.1) (y p.1) μ p.2

/-- Definitional unfolding of `coopLmsOffset`. -/
lemma coopLmsOffset_def {V : Type*} {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (μ : ℝ) :
    coopLmsOffset H y μ = fun p ↦ localGradOffset (H p.1) (y p.1) μ p.2 :=
  rfl

/-- Local LMS gradient step rewritten in affine matrix form `A_k x + b_k`. -/
theorem gradStepLocal_eq_affine {m N : ℕ} (H : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (μ : ℝ) (x : Fin N → ℝ) :
    x + μ • (Hᵀ *ᵥ (y - H *ᵥ x)) =
      localGradMatrix H μ *ᵥ x + localGradOffset H y μ := by
  rw [localGradMatrix, localGradOffset, sub_mulVec, one_mulVec, smul_mulVec,
    mulVec_sub, smul_sub, mulVec_mulVec]
  abel

/-- Global stacked LMS gradient step rewritten via `coopLmsBlockDiag` and `coopLmsOffset`. -/
theorem gradStepGlobal_eq {V : Type*} [Fintype V] [DecidableEq V] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (μ : ℝ)
    (χ : V × Fin N → ℝ) :
    (fun p : V × Fin N ↦
      ((fun r ↦ χ (p.1, r)) +
        μ • ((H p.1)ᵀ *ᵥ (y p.1 - H p.1 *ᵥ (fun r ↦ χ (p.1, r))))) p.2) =
      coopLmsBlockDiag H μ *ᵥ χ + coopLmsOffset H y μ := by
  ext ⟨k, r⟩
  simp only [coopLmsBlockDiag, coopLmsOffset, Pi.add_apply, agentBlockDiag_mulVec_apply]
  exact congrFun (gradStepLocal_eq_affine (H k) (y k) μ (fun s ↦ χ (k, s))) r

/-- Local average consensus step rewritten via `consensusMatrix G N η`. -/
theorem consensusStepLocal_eq_consensusMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ} (η : ℝ)
    (χ : V × Fin N → ℝ) :
    (fun p : V × Fin N ↦
      χ p + η * ∑ j ∈ G.neighborFinset p.1, (χ (j, p.2) - χ p)) =
      consensusMatrix G N η *ᵥ χ := by
  ext ⟨k, r⟩
  exact (consensusMatrix_mulVec_apply G N η χ k r).symm

/-! ### Cooperative LMS algorithm and global error evolution -/

/-- Agent-level cooperative LMS iteration starting from zero initial state. -/
def coopLmsIter {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m N : ℕ} (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) : ℕ → V → Fin N → ℝ
  | 0, _, _ => 0
  | t + 1, k, r =>
    let u : V → Fin N → ℝ := fun j ↦
      coopLmsIter G H y η μ t j +
        μ • ((H j)ᵀ *ᵥ (y j - H j *ᵥ coopLmsIter G H y η μ t j))
    u k r + η * ∑ j ∈ G.neighborFinset k, (u j r - u k r)

@[simp]
theorem coopLmsIter_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m N : ℕ} (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) (k : V) (r : Fin N) :
    coopLmsIter G H y η μ 0 k r = 0 :=
  rfl

/-- Global iteration matrix `Q = (I - η L ⊗ I_N) D` of cooperative LMS. -/
def coopLmsMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (η μ : ℝ) :
    Matrix (V × Fin N) (V × Fin N) ℝ :=
  consensusMatrix G N η * coopLmsBlockDiag H μ

/-- Definitional unfolding of `coopLmsMatrix`. -/
lemma coopLmsMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (η μ : ℝ) :
    coopLmsMatrix G H η μ = consensusMatrix G N η * coopLmsBlockDiag H μ :=
  rfl

/-- Global vector form of the cooperative LMS affine iteration starting from zero. -/
def coopLmsGlobalIter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) : ℕ → V × Fin N → ℝ
  | 0 => 0
  | t + 1 =>
    coopLmsMatrix G H η μ *ᵥ coopLmsGlobalIter G H y η μ t +
      consensusMatrix G N η *ᵥ coopLmsOffset H y μ

@[simp]
theorem coopLmsGlobalIter_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (η μ : ℝ) :
    coopLmsGlobalIter G H y η μ 0 = 0 :=
  rfl

/-- Single-step recurrence for `coopLmsGlobalIter`. -/
theorem coopLmsGlobalIter_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ) (η μ : ℝ) (t : ℕ) :
    coopLmsGlobalIter G H y η μ (t + 1) =
      coopLmsMatrix G H η μ *ᵥ coopLmsGlobalIter G H y η μ t +
        consensusMatrix G N η *ᵥ coopLmsOffset H y μ :=
  rfl

/-- Equivalence between agent-level cooperative LMS `coopLmsIter` and the global affine
iteration `coopLmsGlobalIter`. -/
theorem coopLmsIter_eq_coopLmsGlobalIter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) (t : ℕ) (k : V) (r : Fin N) :
    coopLmsIter G H y η μ t k r = coopLmsGlobalIter G H y η μ t (k, r) := by
  induction t generalizing k r with
  | zero => rfl
  | succ t ih =>
    set χ := coopLmsGlobalIter G H y η μ t
    have hprev : ∀ j : V, coopLmsIter G H y η μ t j = fun s ↦ χ (j, s) :=
      fun j ↦ funext fun s ↦ ih j s
    let u : V → Fin N → ℝ := fun j ↦
      (fun s ↦ χ (j, s)) + μ • ((H j)ᵀ *ᵥ (y j - H j *ᵥ (fun s ↦ χ (j, s))))
    have hu_global : (fun p : V × Fin N ↦ u p.1 p.2) =
        coopLmsBlockDiag H μ *ᵥ χ + coopLmsOffset H y μ :=
      gradStepGlobal_eq H y μ χ
    have hstep :
        u k r + η * ∑ j ∈ G.neighborFinset k, (u j r - u k r) =
          (consensusMatrix G N η *ᵥ (fun p : V × Fin N ↦ u p.1 p.2)) (k, r) :=
      congrFun (consensusStepLocal_eq_consensusMatrix G η (fun p : V × Fin N ↦ u p.1 p.2)) (k, r)
    calc coopLmsIter G H y η μ (t + 1) k r
        = u k r + η * ∑ j ∈ G.neighborFinset k, (u j r - u k r) := by
            simp only [coopLmsIter, hprev]
            rfl
      _ = (consensusMatrix G N η *ᵥ (coopLmsBlockDiag H μ *ᵥ χ + coopLmsOffset H y μ)) (k, r) := by
            rw [hstep, hu_global]
      _ = coopLmsGlobalIter G H y η μ (t + 1) (k, r) := by
            simp only [coopLmsGlobalIter, coopLmsMatrix, mulVec_add, mulVec_mulVec, χ]

/-- Fixed-point condition for the cooperative LMS affine iteration. -/
def IsCoopLmsFixedPoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) (χStar : V × Fin N → ℝ) : Prop :=
  χStar = coopLmsMatrix G H η μ *ᵥ χStar + consensusMatrix G N η *ᵥ coopLmsOffset H y μ

/-- Definitional characterization of `IsCoopLmsFixedPoint`. -/
lemma isCoopLmsFixedPoint_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) (χStar : V × Fin N → ℝ) :
    IsCoopLmsFixedPoint G H y η μ χStar ↔
      χStar = coopLmsMatrix G H η μ *ᵥ χStar + consensusMatrix G N η *ᵥ coopLmsOffset H y μ :=
  Iff.rfl

/-- Single-step error recurrence for `coopLmsGlobalIter` relative to a fixed point `χStar`. -/
theorem coopLmsGlobalIter_sub_fixedPoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {y : V → Fin m → ℝ}
    {η μ : ℝ} {χStar : V × Fin N → ℝ}
    (hStar : IsCoopLmsFixedPoint G H y η μ χStar) (t : ℕ) :
    coopLmsGlobalIter G H y η μ (t + 1) - χStar =
      coopLmsMatrix G H η μ *ᵥ (coopLmsGlobalIter G H y η μ t - χStar) := by
  rw [coopLmsGlobalIter]
  conv_lhs => rhs; rw [hStar]
  rw [add_sub_add_right_eq_sub, mulVec_sub]

/-- Closed-form power representation `Q ^ t *ᵥ (-χStar)` for the global error at step `t`. -/
theorem coopLmsGlobalIter_sub_fixedPoint_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {y : V → Fin m → ℝ}
    {η μ : ℝ} {χStar : V × Fin N → ℝ}
    (hStar : IsCoopLmsFixedPoint G H y η μ χStar) (t : ℕ) :
    coopLmsGlobalIter G H y η μ t - χStar =
      (coopLmsMatrix G H η μ ^ t) *ᵥ (-χStar) := by
  induction t with
  | zero =>
    simp [coopLmsGlobalIter]
  | succ t ih =>
    rw [coopLmsGlobalIter_sub_fixedPoint G hStar t, ih, mulVec_mulVec, ← pow_succ']

/-! ### Averaged squared error performance measures -/

/-- Averaged squared error (ASE) of cooperative LMS relative to the centralized LMS solution
`xStar`. -/
noncomputable def coopAse {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m N : ℕ} (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) (L : ℕ) (xStar : Fin N → ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) *
    ∑ k : V, ∑ r : Fin N, (xStar r - coopLmsIter G H y η μ L k r) ^ 2

/-- Averaged squared error (ASE) of cooperative LMS relative to per-agent noncooperative LMS
solutions `xLocalStar`. -/
noncomputable def noncoopAse {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m N : ℕ} (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) (L : ℕ) (xLocalStar : V → Fin N → ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) *
    ∑ k : V, ∑ r : Fin N, (xLocalStar k r - coopLmsIter G H y η μ L k r) ^ 2

/-- Nonnegativity of the cooperative LMS averaged squared error. -/
theorem coopAse_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m N : ℕ} (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) (L : ℕ) (xStar : Fin N → ℝ) :
    0 ≤ coopAse G H y η μ L xStar := by
  unfold coopAse
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of the noncooperative benchmark averaged squared error. -/
theorem noncoopAse_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m N : ℕ} (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) (L : ℕ) (xLocalStar : V → Fin N → ℝ) :
    0 ≤ noncoopAse G H y η μ L xLocalStar := by
  unfold noncoopAse
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On a nonempty network, the cooperative LMS averaged squared error vanishes if and only if
every agent's estimate equals `xStar`. -/
theorem coopAse_eq_zero_iff {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) (L : ℕ) (xStar : Fin N → ℝ) :
    coopAse G H y η μ L xStar = 0 ↔ ∀ k : V, coopLmsIter G H y η μ L k = xStar := by
  unfold coopAse
  have hcard : (1 / (Fintype.card V : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mul_eq_zero, or_iff_right hcard]
  have hnonneg_k : ∀ k : V, 0 ≤ ∑ r : Fin N, (xStar r - coopLmsIter G H y η μ L k r) ^ 2 :=
    fun k ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg_k k]
  refine ⟨fun hk k ↦ ?_, fun hk k _ ↦ ?_⟩
  · have hr := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun r _ ↦ sq_nonneg _).mp
      (hk k (Finset.mem_univ k))
    ext r
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (hr r (Finset.mem_univ r)))).symm
  · simp [hk k]

end Papers.arxiv_2011_11927
