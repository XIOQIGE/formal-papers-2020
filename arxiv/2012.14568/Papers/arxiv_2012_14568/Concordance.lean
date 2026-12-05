module

public import Papers.arxiv_2012_14568.UnivariateQuasiconvex

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Concordant Order, Orthogonal Decomposition, and Sublevel Compactness

This module formalizes the concordant order and structural geometric decompositions from
Section 2 of He-Jing Hong and Ze-Chun Hu,
*Unlinking Theorem for Symmetric Quasi-convex Polynomials*
(`arXiv:2012.14568`, `main.tex`).

## Main declarations

- `MvPolynomial.concordantOrder`: the concordant order
  `r = dim(S_U^⊥) - dim(S_U^⊥ ∩ S_V)` of two polynomials `U` and `V` on
  `EuclideanSpace ℝ (Fin n)`.
- `MvPolynomial.concordantOrder_symm`: symmetry `concordantOrder U V = concordantOrder V U`.
- `MvPolynomial.splitH₁`, `MvPolynomial.splitH₂`, `MvPolynomial.splitH₃`: the mutually
  orthogonal three-way subspace decomposition
  `EuclideanSpace ℝ (Fin n) = H₁ ⊕⊥ H₂ ⊕⊥ H₃` with `H₁ = S_U^⊥ ∩ (S_U^⊥ ∩ S_V)^⊥`,
  `H₂ = S_U^⊥ ∩ S_V`, and `H₃ = S_U`, together with `finrank ℝ (splitH₁ U V) = concordantOrder U V`
  and coordinate reductions for `U` and `V`.
- `MvPolynomial.areUnlinked_of_concordantOrder_eq_zero`: two quasi-convex polynomials vanishing at
  `0` with concordant order `0` are unlinked.
- `MvPolynomial.isCompact_sublevel_constancySubspace_orthogonal` and
  `MvPolynomial.exists_norm_gt_evalEuclidean_gt`: compactness and coercivity of sublevel sets of a
  nonnegative quasi-convex polynomial restricted to `(constancySubspace U)ᗮ`.

## Source correspondence

- `main.tex`:
  - Definition 2.5 (lines 305–310): `MvPolynomial.concordantOrder`.
  - Symmetry remark (lines 312–316): `MvPolynomial.concordantOrder_symm`.
  - Proof of Theorem 2.6 (zero-order unlinking & basis split, lines 335–354):
    `MvPolynomial.splitH₁`, `MvPolynomial.splitH₂`, `MvPolynomial.splitH₃`,
    `MvPolynomial.areUnlinked_of_concordantOrder_eq_zero`.
-/

public section

noncomputable section

open Filter ProbabilityTheory Topology
open scoped RealInnerProductSpace

namespace Papers.«arxiv_2012_14568»

open ProbabilityTheory

namespace MvPolynomial

variable {n : ℕ}

/-- The **concordant order** of two polynomials `U, V : MvPolynomial (Fin n) ℝ`, defined as
`dim (S_U^⊥) - dim (S_U^⊥ ∩ S_V)` where `S_U = constancySubspace U` and
`S_V = constancySubspace V`. -/
@[expose]
def concordantOrder (U V : MvPolynomial (Fin n) ℝ) : ℕ :=
  Module.finrank ℝ ↥(constancySubspace U)ᗮ -
    Module.finrank ℝ ↥((constancySubspace U)ᗮ ⊓ constancySubspace V)

theorem concordantOrder_def (U V : MvPolynomial (Fin n) ℝ) :
    concordantOrder U V =
      Module.finrank ℝ ↥(constancySubspace U)ᗮ -
        Module.finrank ℝ ↥((constancySubspace U)ᗮ ⊓ constancySubspace V) :=
  rfl

/-- Symmetry of the concordant order: `concordantOrder U V = concordantOrder V U`. -/
theorem concordantOrder_symm (U V : MvPolynomial (Fin n) ℝ) :
    concordantOrder U V = concordantOrder V U := by
  let A := constancySubspace U
  let B := constancySubspace V
  let N := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  have hsup : Module.finrank ℝ ↥(Aᗮ ⊔ B) + Module.finrank ℝ ↥(Aᗮ ⊓ B) =
      Module.finrank ℝ ↥Aᗮ + Module.finrank ℝ ↥B :=
    Submodule.finrank_sup_add_finrank_inf_eq Aᗮ B
  have hsup_orth : (Aᗮ ⊔ B)ᗮ = A ⊓ Bᗮ := by
    ext x
    rw [Submodule.mem_orthogonal, Submodule.mem_inf]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · rw [← Submodule.orthogonal_orthogonal A, Submodule.mem_orthogonal]
        intro u hu
        exact hx u (Submodule.mem_sup_left hu)
      · rw [Submodule.mem_orthogonal]
        intro v hv
        exact hx v (Submodule.mem_sup_right hv)
    · rintro ⟨hxA, hxB⟩ w hw
      rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
      rw [inner_add_left,
        (Submodule.mem_orthogonal _ _).mp (A.le_orthogonal_orthogonal hxA) u hu,
        (Submodule.mem_orthogonal _ _).mp hxB v hv, add_zero]
  have h1 : Module.finrank ℝ ↥(Aᗮ ⊔ B) + Module.finrank ℝ ↥(A ⊓ Bᗮ) = N := by
    rw [← hsup_orth]
    exact Submodule.finrank_add_finrank_orthogonal (Aᗮ ⊔ B)
  have hB_orth : Module.finrank ℝ ↥B + Module.finrank ℝ ↥Bᗮ = N :=
    Submodule.finrank_add_finrank_orthogonal B
  have hle_inf : Module.finrank ℝ ↥(Aᗮ ⊓ B) ≤ Module.finrank ℝ ↥Aᗮ :=
    Submodule.finrank_mono inf_le_left
  have hle_B : Module.finrank ℝ ↥(A ⊓ Bᗮ) ≤ Module.finrank ℝ ↥Bᗮ :=
    Submodule.finrank_mono inf_le_right
  have hcomm : (Bᗮ ⊓ A : Submodule ℝ (EuclideanSpace ℝ (Fin n))) = A ⊓ Bᗮ := inf_comm _ _
  rw [concordantOrder_def, concordantOrder_def]
  change Module.finrank ℝ ↥Aᗮ - Module.finrank ℝ ↥(Aᗮ ⊓ B) =
    Module.finrank ℝ ↥Bᗮ - Module.finrank ℝ ↥(Bᗮ ⊓ A)
  rw [hcomm]
  omega

/-- First summand `H₁ = S_U^⊥ ∩ (S_U^⊥ ∩ S_V)^⊥` of the orthogonal three-way decomposition
associated with `(U, V)`. -/
@[expose]
def splitH₁ (U V : MvPolynomial (Fin n) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (constancySubspace U)ᗮ ⊓ ((constancySubspace U)ᗮ ⊓ constancySubspace V)ᗮ

theorem splitH₁_def (U V : MvPolynomial (Fin n) ℝ) :
    splitH₁ U V = (constancySubspace U)ᗮ ⊓ ((constancySubspace U)ᗮ ⊓ constancySubspace V)ᗮ :=
  rfl

/-- Second summand `H₂ = S_U^⊥ ∩ S_V` of the orthogonal three-way decomposition. -/
@[expose]
def splitH₂ (U V : MvPolynomial (Fin n) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (constancySubspace U)ᗮ ⊓ constancySubspace V

theorem splitH₂_def (U V : MvPolynomial (Fin n) ℝ) :
    splitH₂ U V = (constancySubspace U)ᗮ ⊓ constancySubspace V :=
  rfl

/-- Third summand `H₃ = S_U` of the orthogonal three-way decomposition. -/
@[expose]
def splitH₃ (U : MvPolynomial (Fin n) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  constancySubspace U

theorem splitH₃_def (U : MvPolynomial (Fin n) ℝ) :
    splitH₃ U = constancySubspace U :=
  rfl

/-- The first summand `splitH₁ U V` lies in `(constancySubspace U)ᗮ`. -/
theorem splitH₁_le_constancySubspace_orthogonal (U V : MvPolynomial (Fin n) ℝ) :
    splitH₁ U V ≤ (constancySubspace U)ᗮ :=
  inf_le_left

/-- The second summand `splitH₂ U V` lies in `(constancySubspace U)ᗮ`. -/
theorem splitH₂_le_constancySubspace_orthogonal (U V : MvPolynomial (Fin n) ℝ) :
    splitH₂ U V ≤ (constancySubspace U)ᗮ :=
  inf_le_left

/-- The second summand `splitH₂ U V` lies in `constancySubspace V`. -/
theorem splitH₂_le_constancySubspace (U V : MvPolynomial (Fin n) ℝ) :
    splitH₂ U V ≤ constancySubspace V :=
  inf_le_right

/-- The dimension of `splitH₁ U V` equals `concordantOrder U V`. -/
theorem finrank_splitH₁ (U V : MvPolynomial (Fin n) ℝ) :
    Module.finrank ℝ ↥(splitH₁ U V) = concordantOrder U V := by
  have hle : splitH₂ U V ≤ (constancySubspace U)ᗮ := splitH₂_le_constancySubspace_orthogonal U V
  have hdim := Submodule.finrank_add_inf_finrank_orthogonal hle
  have heq : (splitH₂ U V)ᗮ ⊓ (constancySubspace U)ᗮ = splitH₁ U V := inf_comm _ _
  rw [heq] at hdim
  rw [concordantOrder_def]
  change Module.finrank ℝ ↥(splitH₁ U V) =
    Module.finrank ℝ ↥(constancySubspace U)ᗮ - Module.finrank ℝ ↥(splitH₂ U V)
  omega

/-- `splitH₁ U V` and `splitH₂ U V` are orthogonal submodules. -/
theorem splitH₁_orthogonal_splitH₂ (U V : MvPolynomial (Fin n) ℝ) :
    splitH₁ U V ⟂ splitH₂ U V :=
  inf_le_right

/-- `splitH₁ U V` and `splitH₃ U` are orthogonal submodules. -/
theorem splitH₁_orthogonal_splitH₃ (U V : MvPolynomial (Fin n) ℝ) :
    splitH₁ U V ⟂ splitH₃ U :=
  inf_le_left

/-- `splitH₂ U V` and `splitH₃ U` are orthogonal submodules. -/
theorem splitH₂_orthogonal_splitH₃ (U V : MvPolynomial (Fin n) ℝ) :
    splitH₂ U V ⟂ splitH₃ U :=
  inf_le_left

/-- The three summands `(splitH₁ U V, splitH₂ U V, splitH₃ U)` are mutually orthogonal. -/
theorem pairwise_orthogonal_splitH (U V : MvPolynomial (Fin n) ℝ) :
    Pairwise fun i j : Fin 3 ↦
      (![splitH₁ U V, splitH₂ U V, splitH₃ U] i) ⟂
        (![splitH₁ U V, splitH₂ U V, splitH₃ U] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact splitH₁_orthogonal_splitH₂ U V
  · exact splitH₁_orthogonal_splitH₃ U V
  · exact (splitH₁_orthogonal_splitH₂ U V).symm
  · exact absurd rfl hij
  · exact splitH₂_orthogonal_splitH₃ U V
  · exact (splitH₁_orthogonal_splitH₃ U V).symm
  · exact (splitH₂_orthogonal_splitH₃ U V).symm
  · exact absurd rfl hij

/-- Every nonzero vector in `splitH₁ U V` lies outside `constancySubspace V`. -/
theorem notMem_constancySubspace_of_mem_splitH₁_ne_zero {U V : MvPolynomial (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ splitH₁ U V) (hy0 : y ≠ 0) :
    y ∉ constancySubspace V := by
  intro hyV
  have hyH₂ : y ∈ splitH₂ U V := ⟨hy.1, hyV⟩
  have hy_orth : ⟪y, y⟫ = 0 := (splitH₁_orthogonal_splitH₂ U V).inner_eq hy hyH₂
  exact hy0 (inner_self_eq_zero.mp hy_orth)

/-- `splitH₁ U V` and `splitH₂ U V` span `(constancySubspace U)ᗮ`. -/
theorem splitH₁_sup_splitH₂_eq (U V : MvPolynomial (Fin n) ℝ) :
    splitH₁ U V ⊔ splitH₂ U V = (constancySubspace U)ᗮ := by
  have hinf : (splitH₂ U V)ᗮ ⊓ (constancySubspace U)ᗮ = splitH₁ U V := inf_comm _ _
  rw [sup_comm, ← hinf]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (splitH₂_le_constancySubspace_orthogonal U V)

/-- Every `x : EuclideanSpace ℝ (Fin n)` equals the sum of its orthogonal projections onto
`splitH₁ U V`, `splitH₂ U V`, and `splitH₃ U`. -/
theorem starProjection_splitH_sum_eq (U V : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (splitH₁ U V).starProjection x + (splitH₂ U V).starProjection x +
        (splitH₃ U).starProjection x = x := by
  let z : EuclideanSpace ℝ (Fin n) :=
    (splitH₁ U V).starProjection x + (splitH₂ U V).starProjection x +
      (splitH₃ U).starProjection x
  have hperp : ∀ y : EuclideanSpace ℝ (Fin n), ⟪x - z, y⟫ = 0 := by
    have htop : splitH₁ U V ⊔ splitH₂ U V ⊔ splitH₃ U = ⊤ := by
      rw [splitH₁_sup_splitH₂_eq, splitH₃_def, sup_comm]
      exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
    intro y
    have hy_top : y ∈ splitH₁ U V ⊔ splitH₂ U V ⊔ splitH₃ U := by
      rw [htop]
      trivial
    rcases Submodule.mem_sup.mp hy_top with ⟨y₁₂, hy₁₂, y₃, hy₃, rfl⟩
    rcases Submodule.mem_sup.mp hy₁₂ with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    have hz₁ : ⟪x - z, y₁⟫ = 0 := by
      have h12 : ⟪(splitH₂ U V).starProjection x, y₁⟫ = 0 :=
        (splitH₁_orthogonal_splitH₂ U V).symm.inner_eq
          (Submodule.starProjection_apply_mem _ x) hy₁
      have h13 : ⟪(splitH₃ U).starProjection x, y₁⟫ = 0 :=
        (splitH₁_orthogonal_splitH₃ U V).symm.inner_eq
          (Submodule.starProjection_apply_mem _ x) hy₁
      have hdiff : x - z = (x - (splitH₁ U V).starProjection x) -
          (splitH₂ U V).starProjection x - (splitH₃ U).starProjection x := by
        dsimp only [z]
        abel
      rw [hdiff, inner_sub_left, inner_sub_left,
        Submodule.starProjection_inner_eq_zero x y₁ hy₁, h12, h13, sub_zero, sub_zero]
    have hz₂ : ⟪x - z, y₂⟫ = 0 := by
      have h21 : ⟪(splitH₁ U V).starProjection x, y₂⟫ = 0 :=
        (splitH₁_orthogonal_splitH₂ U V).inner_eq (Submodule.starProjection_apply_mem _ x) hy₂
      have h23 : ⟪(splitH₃ U).starProjection x, y₂⟫ = 0 :=
        (splitH₂_orthogonal_splitH₃ U V).symm.inner_eq
          (Submodule.starProjection_apply_mem _ x) hy₂
      have hdiff : x - z = (x - (splitH₂ U V).starProjection x) -
          (splitH₁ U V).starProjection x - (splitH₃ U).starProjection x := by
        dsimp only [z]
        abel
      rw [hdiff, inner_sub_left, inner_sub_left,
        Submodule.starProjection_inner_eq_zero x y₂ hy₂, h21, h23, sub_zero, sub_zero]
    have hz₃ : ⟪x - z, y₃⟫ = 0 := by
      have h31 : ⟪(splitH₁ U V).starProjection x, y₃⟫ = 0 :=
        (splitH₁_orthogonal_splitH₃ U V).inner_eq (Submodule.starProjection_apply_mem _ x) hy₃
      have h32 : ⟪(splitH₂ U V).starProjection x, y₃⟫ = 0 :=
        (splitH₂_orthogonal_splitH₃ U V).inner_eq (Submodule.starProjection_apply_mem _ x) hy₃
      have hdiff : x - z = (x - (splitH₃ U).starProjection x) -
          (splitH₁ U V).starProjection x - (splitH₂ U V).starProjection x := by
        dsimp only [z]
        abel
      rw [hdiff, inner_sub_left, inner_sub_left,
        Submodule.starProjection_inner_eq_zero x y₃ hy₃, h31, h32, sub_zero, sub_zero]
    rw [inner_add_right, inner_add_right, hz₁, hz₂, hz₃, add_zero, add_zero]
  have hxz : x - z = 0 := inner_self_eq_zero.mp (hperp (x - z))
  exact (sub_eq_zero.mp hxz).symm

/-- `U` depends only on the sum of projections onto `splitH₁ U V` and `splitH₂ U V`. -/
theorem evalEuclidean_eq_splitH₁_add_splitH₂ {U V : MvPolynomial (Fin n) ℝ}
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U))
    (hU0 : evalEuclidean U 0 = 0) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean U x =
      evalEuclidean U ((splitH₁ U V).starProjection x + (splitH₂ U V).starProjection x) := by
  have hx := starProjection_splitH_sum_eq U V x
  conv_lhs => rw [← hx]
  exact evalEuclidean_add_mem_constancySubspace hU_qc hU0
    (Submodule.starProjection_apply_mem (splitH₃ U) x) _

/-- `V` depends only on the sum of projections onto `splitH₁ U V` and `splitH₃ U`. -/
theorem evalEuclidean_eq_splitH₁_add_splitH₃ {U V : MvPolynomial (Fin n) ℝ}
    (hV_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V))
    (hV0 : evalEuclidean V 0 = 0) (x : EuclideanSpace ℝ (Fin n)) :
    evalEuclidean V x =
      evalEuclidean V ((splitH₁ U V).starProjection x + (splitH₃ U).starProjection x) := by
  have hre : x = ((splitH₁ U V).starProjection x + (splitH₃ U).starProjection x) +
      (splitH₂ U V).starProjection x := by
    nth_rw 1 [← starProjection_splitH_sum_eq U V x]
    abel
  conv_lhs => rw [hre]
  exact evalEuclidean_add_mem_constancySubspace hV_qc hV0
    (splitH₂_le_constancySubspace U V (Submodule.starProjection_apply_mem (splitH₂ U V) x)) _

/-- Two quasi-convex polynomials vanishing at `0` with concordant order `0` are unlinked. -/
theorem areUnlinked_of_concordantOrder_eq_zero {U V : MvPolynomial (Fin n) ℝ}
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U)) (hU0 : evalEuclidean U 0 = 0)
    (hV_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean V)) (hV0 : evalEuclidean V 0 = 0)
    (hr : concordantOrder U V = 0) :
    AreUnlinked (evalEuclidean U) (evalEuclidean V) := by
  have hinf_eq : (constancySubspace U)ᗮ ⊓ constancySubspace V = (constancySubspace U)ᗮ := by
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    rw [concordantOrder_def] at hr
    omega
  have hle_V : (constancySubspace U)ᗮ ≤ constancySubspace V := by
    rw [← hinf_eq]
    exact inf_le_right
  let k : ℕ := Module.finrank ℝ ↥(constancySubspace U)ᗮ
  have hdim_add : k + Module.finrank ℝ ↥(constancySubspace U) = n := by
    have h := Submodule.finrank_add_finrank_orthogonal (constancySubspace U)
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    omega
  have hk : k ≤ n := by omega
  have hdim_U : Module.finrank ℝ ↥(constancySubspace U) = n - k := by omega
  let b₁ : OrthonormalBasis (Fin k) ℝ ↥(constancySubspace U)ᗮ :=
    stdOrthonormalBasis ℝ ↥(constancySubspace U)ᗮ
  let b₂ : OrthonormalBasis (Fin (Module.finrank ℝ ↥(constancySubspace U))) ℝ
      ↥(constancySubspace U) :=
    stdOrthonormalBasis ℝ ↥(constancySubspace U)
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let w : Fin k ⊕ Fin (n - k) → EuclideanSpace ℝ (Fin n) :=
    Sum.elim (fun i ↦ (b₁ i : EuclideanSpace ℝ (Fin n)))
      (fun j ↦ (b₂ ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin n)))
  have hw_orth : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro p q
    rcases p with i | i <;> rcases q with j | j
    · have hsub := (orthonormal_iff_ite.mp b₁.orthonormal) i j
      dsimp only [w, Sum.elim_inl]
      have hij : (Sum.inl i : Fin k ⊕ Fin (n - k)) = Sum.inl j ↔ i = j := by simp
      simp only [hij]
      exact hsub
    · have h0 : ⟪(b₁ i : EuclideanSpace ℝ (Fin n)),
          (b₂ ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin n))⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp (b₁ i).2 _ (b₂ ⟨j.1, by omega⟩).2
      dsimp only [w, Sum.elim_inl, Sum.elim_inr]
      simp [h0]
    · have h0 : ⟪(b₂ ⟨i.1, by omega⟩ : EuclideanSpace ℝ (Fin n)),
          (b₁ j : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp (b₁ j).2 _ (b₂ ⟨i.1, by omega⟩).2
      dsimp only [w, Sum.elim_inl, Sum.elim_inr]
      simp [h0]
    · have hij_fin : (⟨i.1, by omega⟩ : Fin (Module.finrank ℝ ↥(constancySubspace U))) =
          ⟨j.1, by omega⟩ ↔ i = j := by
        simp [Fin.ext_iff]
      have hsub := (orthonormal_iff_ite.mp b₂.orthonormal)
        ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      have hij : (Sum.inr i : Fin k ⊕ Fin (n - k)) = Sum.inr j ↔ i = j := by simp
      dsimp only [w, Sum.elim_inr]
      simp only [hij, ← hij_fin]
      exact hsub
  let v : Fin n → EuclideanSpace ℝ (Fin n) := w ∘ e.symm
  have hv_orth : Orthonormal ℝ v := hw_orth.comp _ e.symm.injective
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin]
    exact (Submodule.eq_top_of_finrank_eq hcard).ge
  let ob : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hv_orth hv_span
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ob.repr.symm
  have hL_decomp : ∀ x : EuclideanSpace ℝ (Fin n),
      L x = (∑ i : Fin k, x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ •
          (b₁ i : EuclideanSpace ℝ (Fin n))) +
        (∑ j : Fin (n - k), x ⟨k + j.1, by omega⟩ •
          (b₂ ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin n))) := by
    intro x
    have hsum := ob.sum_repr_symm x
    change ∑ i : Fin n, x i • ob i = _ at hsum
    rw [← hsum]
    have hob : ∀ i : Fin n, ob i = v i := fun i ↦ by rw [OrthonormalBasis.coe_mk]
    simp_rw [hob]
    rw [← Equiv.sum_comp e (fun i ↦ x i • v i), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he_inl : e (Sum.inl i) = ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by
        ext
        simp [e]
      have hv_inl : v (e (Sum.inl i)) = (b₁ i : EuclideanSpace ℝ (Fin n)) := by
        simp [v, w]
      rw [hv_inl, he_inl]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he_inr : e (Sum.inr j) = ⟨k + j.1, by omega⟩ := by
        ext
        simp [e]
      have hv_inr : v (e (Sum.inr j)) = (b₂ ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin n)) := by
        simp [v, w]
      rw [hv_inr, he_inr]
  rw [areUnlinked_def]
  refine ⟨L, k, hk, ?_, ?_⟩
  · refine ⟨fun u ↦ evalEuclidean U (∑ i : Fin k, u i • (b₁ i : EuclideanSpace ℝ (Fin n))),
      fun x ↦ ?_⟩
    rw [hL_decomp x]
    have htail_mem : (∑ j : Fin (n - k), x ⟨k + j.1, by omega⟩ •
        (b₂ ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin n))) ∈ constancySubspace U :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b₂ ⟨j.1, by omega⟩).2
    exact evalEuclidean_add_mem_constancySubspace hU_qc hU0 htail_mem _
  · refine ⟨fun w' ↦ evalEuclidean V (∑ j : Fin (n - k),
        w' j • (b₂ ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin n))),
      fun x ↦ ?_⟩
    rw [hL_decomp x, add_comm]
    have hhead_mem : (∑ i : Fin k, x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ •
        (b₁ i : EuclideanSpace ℝ (Fin n))) ∈ constancySubspace V :=
      hle_V (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₁ i).2)
    exact evalEuclidean_add_mem_constancySubspace hV_qc hV0 hhead_mem _

/-- Any sublevel set `{w ∈ (constancySubspace U)ᗮ | evalEuclidean U w ≤ c}` of a nonnegative
quasi-convex polynomial vanishing at `0` is compact. -/
theorem isCompact_sublevel_constancySubspace_orthogonal {U : MvPolynomial (Fin n) ℝ}
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U)) (hU0 : evalEuclidean U 0 = 0)
    (hU_nonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ evalEuclidean U x) (c : ℝ) :
    IsCompact {w : EuclideanSpace ℝ (Fin n) |
      w ∈ (constancySubspace U)ᗮ ∧ evalEuclidean U w ≤ c} := by
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    {w | w ∈ (constancySubspace U)ᗮ ∧ evalEuclidean U w ≤ c}
  have hK_closed : IsClosed K :=
    ((constancySubspace U)ᗮ.isClosed_of_finiteDimensional).inter
      (isClosed_le (continuous_evalEuclidean U) continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    by_contra hnot
    rw [Metric.isBounded_iff_subset_closedBall 0] at hnot
    push Not at hnot
    have hex : ∀ m : ℕ, ∃ w ∈ K, (m : ℝ) + 1 < ‖w‖ := fun m ↦ by
      have h := hnot ((m : ℝ) + 1)
      rw [Set.not_subset] at h
      obtain ⟨w, hwK, hwB⟩ := h
      refine ⟨w, hwK, ?_⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hwB
    choose w hwK hw_norm using hex
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ ((constancySubspace U)ᗮ : Set _)
    have hS_compact : IsCompact S :=
      Metric.isCompact_of_isClosed_isBounded
        (Metric.isClosed_sphere.inter (constancySubspace U)ᗮ.isClosed_of_finiteDimensional)
        (Metric.isBounded_sphere.subset Set.inter_subset_left)
    let u : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ (‖w m‖)⁻¹ • w m
    have hu_mem : ∀ m : ℕ, u m ∈ S := fun m ↦ by
      have hpos : 0 < ‖w m‖ := lt_trans (by positivity) (hw_norm m)
      refine ⟨?_, (constancySubspace U)ᗮ.smul_mem _ (hwK m).1⟩
      simp [u, norm_smul, hpos.ne']
    obtain ⟨u₀, hu₀S, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq hu_mem
    have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀S.1
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
    have hu₀_notMem : u₀ ∉ constancySubspace U := fun hu₀U ↦ by
      have h0 : ⟪u₀, u₀⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hu₀S.2 u₀ hu₀U
      exact hu₀_ne (inner_self_eq_zero.mp h0)
    have hnonconst : ∃ t₁ t₂ : ℝ,
        (MvPolynomial.restrictLine U 0 u₀).eval t₁ ≠
          (MvPolynomial.restrictLine U 0 u₀).eval t₂ := by
      have hnot := mt (mem_constancySubspace_iff hU_qc hU0 u₀).mpr hu₀_notMem
      push Not at hnot
      obtain ⟨t₁, ht₁⟩ := hnot
      refine ⟨t₁, 0, ?_⟩
      rw [eval_restrictLine, eval_restrictLine, zero_add, zero_smul, add_zero, hU0]
      exact ht₁
    have htop : Tendsto (fun t ↦ (MvPolynomial.restrictLine U 0 u₀).eval t) atTop atTop :=
      Polynomial.tendsto_atTop_of_nonneg (fun t ↦ by
        rw [eval_restrictLine]
        exact hU_nonneg _) hnonconst
    obtain ⟨l₀, hl₀_val, hl₀_pos⟩ := ((htop.eventually_gt_atTop (max c 0)).and
      (eventually_gt_atTop (0 : ℝ))).exists
    rw [eval_restrictLine, zero_add] at hl₀_val
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ evalEuclidean U (l₀ • v)) :=
      (continuous_evalEuclidean U).comp (continuous_const_smul l₀)
    have hnear : ∀ᶠ k in atTop, max c 0 < evalEuclidean U (l₀ • u (φ k)) :=
      (hcont.continuousAt.tendsto.comp hφ_lim).eventually (isOpen_Ioi.mem_nhds hl₀_val)
    have hlarge : ∀ᶠ k in atTop, l₀ ≤ ‖w (φ k)‖ := by
      rw [eventually_atTop]
      obtain ⟨N, hN⟩ := exists_nat_gt l₀
      refine ⟨N, fun k hk ↦ ?_⟩
      have h1 : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      have h2 := hw_norm (φ k)
      linarith
    obtain ⟨k, hk_val, hk_norm⟩ := (hnear.and hlarge).exists
    have hw_pos : 0 < ‖w (φ k)‖ := lt_of_lt_of_le hl₀_pos hk_norm
    let α : ℝ := l₀ / ‖w (φ k)‖
    have hα0 : 0 ≤ α := div_nonneg hl₀_pos.le hw_pos.le
    have hα1 : α ≤ 1 := (div_le_one hw_pos).mpr hk_norm
    have hconv : l₀ • u (φ k) = α • w (φ k) + (1 - α) • (0 : EuclideanSpace ℝ (Fin n)) := by
      dsimp only [α, u]
      rw [smul_zero, add_zero, smul_smul, div_eq_mul_inv]
    have hqc := (quasiconvexOn_univ_iff_Icc.mp hU_qc) α ⟨hα0, hα1⟩ (w (φ k)) 0
    rw [← hconv, hU0] at hqc
    exact not_le_of_gt hk_val (hqc.trans (max_le_max_right 0 (hwK (φ k)).2))
  exact Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd

/-- Outside a sufficiently large ball in `(constancySubspace U)ᗮ`, a nonnegative quasi-convex
polynomial vanishing at `0` exceeds `c`. -/
theorem exists_norm_gt_evalEuclidean_gt {U : MvPolynomial (Fin n) ℝ}
    (hU_qc : QuasiconvexOn ℝ Set.univ (evalEuclidean U)) (hU0 : evalEuclidean U 0 = 0)
    (hU_nonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ evalEuclidean U x) (c : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ (constancySubspace U)ᗮ, R < ‖w‖ → c < evalEuclidean U w := by
  have hcomp := isCompact_sublevel_constancySubspace_orthogonal hU_qc hU0 hU_nonneg c
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hcomp.isBounded
  refine ⟨max R₀ 1, by positivity, fun w hw hnorm ↦ ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have hmem : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ := hR₀ ⟨hw, hle⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact not_lt_of_ge hmem (lt_of_le_of_lt (le_max_left R₀ 1) hnorm)

end MvPolynomial

end Papers.«arxiv_2012_14568»
