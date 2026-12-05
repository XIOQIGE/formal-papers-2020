module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_08544.FuzzySphereRep
public import Papers.arxiv_2005_08544.OperatorSystemSpectralTriple

import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# The Fuzzy Sphere Spectral Triple

This module formalizes the Hilbert--Schmidt spinor Hilbert space $\mathbb{C}^2 \otimes L(V_{d+1})$,
the left-multiplication operator system $L(V_{d+1}) \subseteq B(\mathbb{C}^2 \otimes L(V_{d+1}))$,
the self-adjoint Grosse--Prešnajder / Barrett fuzzy-sphere Dirac operator
$D_{d+1} = \sum_{j < k} \sigma^j \sigma^k \otimes [L_{jk}, \cdot]$, the fuzzy-sphere spectral
triple $(L(V_{d+1}), \mathbb{C}^2 \otimes L(V_{d+1}), D_{d+1})$, and weak-$^*$ agreement of its
Connes distance from Section 3.3 (`eq:dirac-fuzzy-S2`, `eq:spectral-triple-fuzzy-S2`, `L613-632`)
of Walter D. van Suijlekom, *Gromov--Hausdorff convergence of state spaces for spectral truncations*
(`arXiv:2005.08544v1`).

All results are proved under standard Lean axioms.
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2005_08544

noncomputable section

private def diracPauli (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single a 1)

private lemma diracPauli_zero : diracPauli 0 = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracPauli, TauCeti.pauli_apply]

private lemma diracPauli_one : diracPauli 1 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracPauli, TauCeti.pauli_apply]

private lemma diracPauli_two : diracPauli 2 = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracPauli, TauCeti.pauli_apply]

/-! ### Hilbert–Schmidt Space, Fuzzy Dirac Operator, and Fuzzy Sphere Spectral Triple -/

section FuzzySpectralTriple

/-- Hilbert–Schmidt carrier space `L(V_{d+1})` modeled by matrix entries in the orthonormal
weight basis of `FuzzyV d`, with inner product `⟪A, B⟫ = tr(A^* B)`. -/
abbrev FuzzyHS (d : ℕ) : Type := EuclideanSpace ℂ (Fin (d + 1) × Fin (d + 1))

/-- Canonical `ℂ`-linear isomorphism `L(V_{d+1}) ≃ₗ[ℂ] FuzzyHS d` taking `T` to its matrix
entries `T_{ij} = ⟪e_i, T e_j⟫`. -/
def fuzzyMatEquiv (d : ℕ) : (FuzzyV d →L[ℂ] FuzzyV d) ≃ₗ[ℂ] FuzzyHS d where
  toFun T := WithLp.toLp 2 fun p : Fin (d + 1) × Fin (d + 1) ↦
    T (EuclideanSpace.single p.2 1) p.1
  map_add' S T := by ext p; simp
  map_smul' c T := by ext p; simp
  invFun A := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦
        ∑ j : Fin (d + 1), A (i, j) * v j
      map_add' := fun u v ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext i; simp [Finset.mul_sum, mul_left_comm] }
  left_inv T := by
    ext v i
    have hv := ((EuclideanSpace.basisFun (Fin (d + 1)) ℂ).toBasis.sum_repr v).symm
    conv_rhs => rw [hv, map_sum]
    have hproj : ∀ (f : Fin (d + 1) → FuzzyV d),
        (∑ j : Fin (d + 1), f j) i = ∑ j : Fin (d + 1), f j i := fun f ↦
      map_sum (EuclideanSpace.proj i : FuzzyV d →L[ℂ] ℂ) f Finset.univ
    rw [hproj]
    simp [map_smul, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, mul_comm]
  right_inv A := by
    ext p
    simp [EuclideanSpace.single]

@[simp]
theorem fuzzyMatEquiv_apply (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d)
    (p : Fin (d + 1) × Fin (d + 1)) :
    fuzzyMatEquiv d T p = T (EuclideanSpace.single p.2 1) p.1 := by rfl

theorem fuzzyMatEquiv_symm_apply (d : ℕ) (A : FuzzyHS d) (v : FuzzyV d) (i : Fin (d + 1)) :
    (fuzzyMatEquiv d).symm A v i = ∑ j : Fin (d + 1), A (i, j) * v j := by rfl

theorem fuzzyMatEquiv_mul_apply (d : ℕ) (S T : FuzzyV d →L[ℂ] FuzzyV d) (i j : Fin (d + 1)) :
    fuzzyMatEquiv d (S * T) (i, j) =
      ∑ r : Fin (d + 1), fuzzyMatEquiv d S (i, r) * fuzzyMatEquiv d T (r, j) := by
  have h := fuzzyMatEquiv_symm_apply d (fuzzyMatEquiv d S) (T (EuclideanSpace.single j 1)) i
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

theorem fuzzyMatEquiv_adjoint_apply (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) (i j : Fin (d + 1)) :
    fuzzyMatEquiv d (ContinuousLinearMap.adjoint T) (i, j) =
      starRingEnd ℂ (fuzzyMatEquiv d T (j, i)) := by
  have h1 : fuzzyMatEquiv d (ContinuousLinearMap.adjoint T) (i, j) =
      ⟪EuclideanSpace.single i 1,
        ContinuousLinearMap.adjoint T (EuclideanSpace.single j 1)⟫_ℂ := by
    simp [EuclideanSpace.inner_single_left]
  have h2 : fuzzyMatEquiv d T (j, i) =
      ⟪EuclideanSpace.single j 1, T (EuclideanSpace.single i 1)⟫_ℂ := by
    simp [EuclideanSpace.inner_single_left]
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

/-- Trace of an endomorphism of `FuzzyV d` equals the sum of its diagonal matrix entries. -/
theorem trace_fuzzyCLM_eq_sum (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    LinearMap.trace ℂ (FuzzyV d) (T : FuzzyV d →ₗ[ℂ] FuzzyV d) =
      ∑ i : Fin (d + 1), fuzzyMatEquiv d T (i, i) := by
  let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr]

/-- The inner product on `FuzzyHS d` is the Hilbert–Schmidt inner product `tr(S^* T)`. -/
theorem inner_fuzzyMatEquiv_eq_trace (d : ℕ) (S T : FuzzyV d →L[ℂ] FuzzyV d) :
    ⟪fuzzyMatEquiv d S, fuzzyMatEquiv d T⟫_ℂ =
      LinearMap.trace ℂ (FuzzyV d)
        ((ContinuousLinearMap.adjoint S * T : FuzzyV d →L[ℂ] FuzzyV d) :
          FuzzyV d →ₗ[ℂ] FuzzyV d) := by
  rw [trace_fuzzyCLM_eq_sum, PiLp.inner_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fuzzyMatEquiv_mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fuzzyMatEquiv_adjoint_apply, RCLike.inner_apply, mul_comm]

theorem norm_sq_fuzzyMatEquiv (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖fuzzyMatEquiv d T‖ ^ 2 = ∑ j : Fin (d + 1), ‖T (EuclideanSpace.single j 1)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- Left multiplication operator `A ↦ T * A` on `FuzzyHS d`. -/
def fuzzyLeftMul (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyHS d →L[ℂ] FuzzyHS d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ fuzzyMatEquiv d (T * (fuzzyMatEquiv d).symm A)
      map_add' := fun A B ↦ by simp [mul_add]
      map_smul' := fun c A ↦ by simp }

@[simp]
theorem fuzzyLeftMul_apply (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) (A : FuzzyHS d) :
    fuzzyLeftMul d T A = fuzzyMatEquiv d (T * (fuzzyMatEquiv d).symm A) := by rfl

theorem fuzzyLeftMul_fuzzyMatEquiv (d : ℕ) (S T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyLeftMul d S (fuzzyMatEquiv d T) = fuzzyMatEquiv d (S * T) := by
  simp [fuzzyLeftMul_apply]

theorem fuzzyLeftMul_adjoint (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ContinuousLinearMap.adjoint (fuzzyLeftMul d T) =
      fuzzyLeftMul d (ContinuousLinearMap.adjoint T) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (fuzzyLeftMul d (ContinuousLinearMap.adjoint T))
    (fuzzyLeftMul d T)).mpr fun A B ↦ ?_).symm
  obtain ⟨X, rfl⟩ := (fuzzyMatEquiv d).surjective A
  obtain ⟨Y, rfl⟩ := (fuzzyMatEquiv d).surjective B
  rw [fuzzyLeftMul_fuzzyMatEquiv, fuzzyLeftMul_fuzzyMatEquiv, inner_fuzzyMatEquiv_eq_trace,
    inner_fuzzyMatEquiv_eq_trace]
  congr 1
  change ((ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T ∘L X) * Y :
      FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d) = _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  rfl

@[simp]
theorem norm_fuzzyLeftMul (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖fuzzyLeftMul d T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun A ↦ ?_
    obtain ⟨X, rfl⟩ := (fuzzyMatEquiv d).surjective A
    rw [fuzzyLeftMul_fuzzyMatEquiv]
    have hsq : ‖fuzzyMatEquiv d (T * X)‖ ^ 2 ≤ (‖T‖ * ‖fuzzyMatEquiv d X‖) ^ 2 := by
      rw [norm_sq_fuzzyMatEquiv, mul_pow, norm_sq_fuzzyMatEquiv, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (X (EuclideanSpace.single j 1))) 2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    let X : FuzzyV d →L[ℂ] FuzzyV d :=
      InnerProductSpace.rankOne ℂ v (EuclideanSpace.single (0 : Fin (d + 1)) 1)
    have hXe : ∀ j : Fin (d + 1),
        X (EuclideanSpace.single j 1) = if j = 0 then v else 0 := fun j ↦ by
      simp [X, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left,
        EuclideanSpace.single, eq_comm]
    have hXnorm : ‖fuzzyMatEquiv d X‖ = ‖v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [norm_sq_fuzzyMatEquiv]; simp [hXe, apply_ite norm])
    have hTXnorm : ‖fuzzyMatEquiv d (T * X)‖ = ‖T v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [norm_sq_fuzzyMatEquiv]
        simp [ContinuousLinearMap.mul_def, hXe, apply_ite T, apply_ite norm])
    rw [← hTXnorm, ← hXnorm, ← fuzzyLeftMul_fuzzyMatEquiv]
    exact (fuzzyLeftMul d T).le_opNorm (fuzzyMatEquiv d X)

/-- Commutator operator `A ↦ [L, A]` on `FuzzyHS d`. -/
def fuzzyAd (d : ℕ) (L : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyHS d →L[ℂ] FuzzyHS d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦
        fuzzyMatEquiv d (L * (fuzzyMatEquiv d).symm A - (fuzzyMatEquiv d).symm A * L)
      map_add' := fun A B ↦ by simp [mul_add, add_mul]; abel
      map_smul' := fun c A ↦ by simp [smul_sub] }

@[simp]
theorem fuzzyAd_apply (d : ℕ) (L : FuzzyV d →L[ℂ] FuzzyV d) (A : FuzzyHS d) :
    fuzzyAd d L A =
      fuzzyMatEquiv d (L * (fuzzyMatEquiv d).symm A - (fuzzyMatEquiv d).symm A * L) := by rfl

theorem fuzzyAd_fuzzyMatEquiv (d : ℕ) (L X : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyAd d L (fuzzyMatEquiv d X) = fuzzyMatEquiv d (L * X - X * L) := by
  simp [fuzzyAd_apply]

theorem fuzzyAd_adjoint (d : ℕ) (L : FuzzyV d →L[ℂ] FuzzyV d) :
    ContinuousLinearMap.adjoint (fuzzyAd d L) =
      fuzzyAd d (ContinuousLinearMap.adjoint L) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (fuzzyAd d (ContinuousLinearMap.adjoint L))
    (fuzzyAd d L)).mpr fun A B ↦ ?_).symm
  obtain ⟨X, rfl⟩ := (fuzzyMatEquiv d).surjective A
  obtain ⟨Y, rfl⟩ := (fuzzyMatEquiv d).surjective B
  rw [fuzzyAd_fuzzyMatEquiv, fuzzyAd_fuzzyMatEquiv, inner_fuzzyMatEquiv_eq_trace,
    inner_fuzzyMatEquiv_eq_trace]
  have hadj : ContinuousLinearMap.adjoint
      (ContinuousLinearMap.adjoint L * X - X * ContinuousLinearMap.adjoint L) =
      ContinuousLinearMap.adjoint X * L - L * ContinuousLinearMap.adjoint X := by
    rw [map_sub]
    change ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint L ∘L X) -
      ContinuousLinearMap.adjoint (X ∘L ContinuousLinearMap.adjoint L) = _
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
    rfl
  rw [hadj, sub_mul, mul_sub, mul_assoc, mul_assoc]
  simp only [ContinuousLinearMap.toLinearMap_sub, map_sub]
  congr 1
  simpa [mul_assoc] using LinearMap.trace_mul_comm ℂ
    ((L : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d)
    ((ContinuousLinearMap.adjoint X * Y : FuzzyV d →L[ℂ] FuzzyV d) : FuzzyV d →ₗ[ℂ] FuzzyV d)

theorem fuzzyAd_comm_fuzzyLeftMul (d : ℕ) (L T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyAd d L * fuzzyLeftMul d T - fuzzyLeftMul d T * fuzzyAd d L =
      fuzzyLeftMul d (L * T - T * L) := by
  ext A p
  obtain ⟨X, rfl⟩ := (fuzzyMatEquiv d).surjective A
  have hL : (fuzzyAd d L * fuzzyLeftMul d T - fuzzyLeftMul d T * fuzzyAd d L) (fuzzyMatEquiv d X) =
      fuzzyMatEquiv d ((L * (T * X) - (T * X) * L) - T * (L * X - X * L)) := by
    rw [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fuzzyLeftMul_fuzzyMatEquiv,
      fuzzyAd_fuzzyMatEquiv, fuzzyAd_fuzzyMatEquiv, fuzzyLeftMul_fuzzyMatEquiv, ← map_sub]
  rw [hL, fuzzyLeftMul_fuzzyMatEquiv]
  refine congrArg (fun Z : FuzzyV d →L[ℂ] FuzzyV d ↦ fuzzyMatEquiv d Z p) ?_
  rw [mul_sub, sub_mul, mul_assoc, mul_assoc, mul_assoc]
  abel

/-- The fuzzy-sphere spinor Hilbert space `ℂ² ⊗ L(V_{d+1})`. -/
abbrev FuzzySpinorH (d : ℕ) : Type := PiLp 2 (fun _ : Fin 2 ↦ FuzzyHS d)

/-- Tensor-product operator `M ⊗ B` on `FuzzySpinorH d = ℂ² ⊗ FuzzyHS d`. -/
def fuzzySpinorTensorOp (d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (B : FuzzyHS d →L[ℂ] FuzzyHS d) : FuzzySpinorH d →L[ℂ] FuzzySpinorH d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun i : Fin 2 ↦ ∑ j : Fin 2, M i j • B (ψ j)
      map_add' := fun ψ φ ↦ PiLp.ext fun i ↦ by
        simp [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ PiLp.ext fun i ↦ by
        simp only [PiLp.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _ }

@[simp]
theorem fuzzySpinorTensorOp_apply (d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (B : FuzzyHS d →L[ℂ] FuzzyHS d) (ψ : FuzzySpinorH d) (i : Fin 2) :
    fuzzySpinorTensorOp d M B ψ i = ∑ j : Fin 2, M i j • B (ψ j) := by rfl

theorem fuzzySpinorTensorOp_adjoint (d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (B : FuzzyHS d →L[ℂ] FuzzyHS d) :
    ContinuousLinearMap.adjoint (fuzzySpinorTensorOp d M B) =
      fuzzySpinorTensorOp d Mᴴ (ContinuousLinearMap.adjoint B) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff
    (fuzzySpinorTensorOp d Mᴴ (ContinuousLinearMap.adjoint B))
    (fuzzySpinorTensorOp d M B)).mpr fun φ ψ ↦ ?_).symm
  simp only [PiLp.inner_apply, fuzzySpinorTensorOp_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, ContinuousLinearMap.adjoint_inner_left, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp

/-- General `2 × 2` block left-multiplication operator on `FuzzySpinorH d` for a matrix
`T : Fin 2 → Fin 2 → L(V_{d+1})`. -/
def fuzzySpinorBlockOp (d : ℕ) (T : Fin 2 → Fin 2 → (FuzzyV d →L[ℂ] FuzzyV d)) :
    FuzzySpinorH d →L[ℂ] FuzzySpinorH d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        ∑ j : Fin 2, fuzzyLeftMul d (T i j) (ψ j)
      map_add' := fun ψ φ ↦ PiLp.ext fun i ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ PiLp.ext fun i ↦ by simp [map_smul] }

@[simp]
theorem fuzzySpinorBlockOp_apply (d : ℕ) (T : Fin 2 → Fin 2 → (FuzzyV d →L[ℂ] FuzzyV d))
    (ψ : FuzzySpinorH d) (i : Fin 2) :
    fuzzySpinorBlockOp d T ψ i = ∑ j : Fin 2, fuzzyLeftMul d (T i j) (ψ j) := by rfl

/-- Diagonal `*-algebra` representation of `L(V_{d+1})` on `FuzzySpinorH d = ℂ² ⊗ L(V_{d+1})`. -/
def fuzzyOpMul (d : ℕ) :
    (FuzzyV d →L[ℂ] FuzzyV d) →⋆ₐ[ℂ] (FuzzySpinorH d →L[ℂ] FuzzySpinorH d) where
  toFun T := fuzzySpinorTensorOp d 1 (fuzzyLeftMul d T)
  map_one' := by ext ψ i p; fin_cases i <;> simp [Fin.sum_univ_two]
  map_mul' S T := by
    ext ψ i p
    obtain ⟨X0, hX0⟩ := (fuzzyMatEquiv d).surjective (ψ 0)
    obtain ⟨X1, hX1⟩ := (fuzzyMatEquiv d).surjective (ψ 1)
    fin_cases i <;>
      simp [Fin.sum_univ_two, ← hX0, ← hX1, mul_assoc]
  map_zero' := by ext ψ i p; simp
  map_add' S T := by ext ψ i p; fin_cases i <;> simp [Fin.sum_univ_two, add_mul]
  commutes' c := by
    ext ψ i p
    fin_cases i <;> simp [Algebra.algebraMap_eq_smul_one, Fin.sum_univ_two]
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      fuzzySpinorTensorOp_adjoint, Matrix.conjTranspose_one, fuzzyLeftMul_adjoint]

@[simp]
theorem fuzzyOpMul_apply (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) (ψ : FuzzySpinorH d) (i : Fin 2) :
    fuzzyOpMul d T ψ i = fuzzyLeftMul d T (ψ i) := by
  change (fuzzySpinorTensorOp d 1 (fuzzyLeftMul d T) ψ) i = _
  fin_cases i <;> simp [Fin.sum_univ_two]

@[simp]
theorem norm_fuzzyOpMul (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖fuzzyOpMul d T‖ = ‖T‖ := by
  rw [← norm_fuzzyLeftMul d T]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ ?_
    have hsq : ‖fuzzyOpMul d T ψ‖ ^ 2 ≤ (‖fuzzyLeftMul d T‖ * ‖ψ‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [fuzzyOpMul_apply, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((fuzzyLeftMul d T).le_opNorm (ψ i)) 2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A ↦ ?_
    let ψ : FuzzySpinorH d := WithLp.toLp 2 ![A, 0]
    have hψ : ‖ψ‖ = ‖A‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [ψ])
    have hTψ : ‖fuzzyOpMul d T ψ‖ = ‖fuzzyLeftMul d T A‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [ψ])
    rw [← hTψ, ← hψ]
    exact (fuzzyOpMul d T).le_opNorm ψ

theorem fuzzyOpMul_injective (d : ℕ) : Function.Injective (fuzzyOpMul d) := by
  intro S T h
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← norm_fuzzyOpMul d, map_sub, h, sub_self, norm_zero]

theorem nonneg_fuzzyOpMul_iff (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    0 ≤ fuzzyOpMul d T ↔ 0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff_complex, ContinuousLinearMap.isPositive_iff_complex]
  constructor
  · intro h v
    let X : FuzzyV d →L[ℂ] FuzzyV d :=
      InnerProductSpace.rankOne ℂ v (EuclideanSpace.single (0 : Fin (d + 1)) 1)
    let ψ : FuzzySpinorH d := WithLp.toLp 2 ![fuzzyMatEquiv d X, 0]
    have hXe : ∀ j : Fin (d + 1),
        X (EuclideanSpace.single j 1) = if j = 0 then v else 0 := fun j ↦ by
      simp [X, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left,
        EuclideanSpace.single, eq_comm]
    have hinner : ⟪fuzzyOpMul d T ψ, ψ⟫_ℂ = ⟪T v, v⟫_ℂ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [ψ, fuzzyOpMul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
        inner_zero_left, add_zero, fuzzyLeftMul_fuzzyMatEquiv, inner_fuzzyMatEquiv_eq_trace,
        trace_fuzzyCLM_eq_sum]
      have hsum : ∀ i : Fin (d + 1),
          fuzzyMatEquiv d (ContinuousLinearMap.adjoint (T * X) * X) (i, i) =
            if i = 0 then ⟪T v, v⟫_ℂ else 0 := fun i ↦ by
        rw [fuzzyMatEquiv_apply, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, hXe i]
        split_ifs with hi
        · subst hi
          have h1 : (ContinuousLinearMap.adjoint (T * X) v) 0 =
              ⟪EuclideanSpace.single 0 1, ContinuousLinearMap.adjoint (T * X) v⟫_ℂ := by
            simp [EuclideanSpace.inner_single_left]
          rw [h1, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, hXe 0]
          simp
        · simp
      simp [hsum]
    simpa [hinner] using h ψ
  · intro h ψ
    have hcomp : ∀ i : Fin 2,
        ((RCLike.re ⟪fuzzyLeftMul d T (ψ i), ψ i⟫_ℂ : ℝ) : ℂ) =
          ⟪fuzzyLeftMul d T (ψ i), ψ i⟫_ℂ ∧
        0 ≤ RCLike.re ⟪fuzzyLeftMul d T (ψ i), ψ i⟫_ℂ := fun i ↦ by
      obtain ⟨X, hX⟩ := (fuzzyMatEquiv d).surjective (ψ i)
      rw [← hX, fuzzyLeftMul_fuzzyMatEquiv, inner_fuzzyMatEquiv_eq_trace, trace_fuzzyCLM_eq_sum]
      have htr : ∑ j : Fin (d + 1),
            fuzzyMatEquiv d (ContinuousLinearMap.adjoint (T * X) * X) (j, j) =
          ∑ j : Fin (d + 1), ⟪T (X (EuclideanSpace.single j 1)),
            X (EuclideanSpace.single j 1)⟫_ℂ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : fuzzyMatEquiv d (ContinuousLinearMap.adjoint (T * X) * X) (j, j) =
            ⟪EuclideanSpace.single j 1,
              ContinuousLinearMap.adjoint (T * X) (X (EuclideanSpace.single j 1))⟫_ℂ := by
          simp [EuclideanSpace.inner_single_left]
        rw [h1, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply]
      rw [htr, map_sum, Complex.ofReal_sum]
      exact ⟨Finset.sum_congr rfl fun j _ ↦ (h (X (EuclideanSpace.single j 1))).1,
        Finset.sum_nonneg fun j _ ↦ (h (X (EuclideanSpace.single j 1))).2⟩
    rw [PiLp.inner_apply, map_sum, Complex.ofReal_sum]
    exact ⟨Finset.sum_congr rfl fun i _ ↦ by simpa [fuzzyOpMul_apply] using (hcomp i).1,
      Finset.sum_nonneg fun i _ ↦ by simpa [fuzzyOpMul_apply] using (hcomp i).2⟩

/-- The fuzzy-sphere operator system `L(V_{d+1}) ⊆ B(ℂ² ⊗ L(V_{d+1}))`. -/
def fuzzyOpSys (d : ℕ) : OperatorSubsystem (FuzzySpinorH d →L[ℂ] FuzzySpinorH d) :=
  OperatorSubsystem.ofStarSubalgebra (fuzzyOpMul d).range

@[simp]
theorem mem_fuzzyOpSys_iff (d : ℕ) (S : FuzzySpinorH d →L[ℂ] FuzzySpinorH d) :
    S ∈ fuzzyOpSys d ↔ ∃ T : FuzzyV d →L[ℂ] FuzzyV d, fuzzyOpMul d T = S := by rfl

/-- Canonical `ℂ`-linear isomorphism `L(V_{d+1}) →ₗ[ℂ] fuzzyOpSys d`. -/
def fuzzyOpOfCLM (d : ℕ) : (FuzzyV d →L[ℂ] FuzzyV d) →ₗ[ℂ] fuzzyOpSys d where
  toFun T := ⟨fuzzyOpMul d T, ⟨T, rfl⟩⟩
  map_add' S T := Subtype.ext (map_add (fuzzyOpMul d) S T)
  map_smul' c T := Subtype.ext (map_smul (fuzzyOpMul d) c T)

@[simp]
theorem coe_fuzzyOpOfCLM (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    (fuzzyOpOfCLM d T : FuzzySpinorH d →L[ℂ] FuzzySpinorH d) = fuzzyOpMul d T := by rfl

@[simp]
theorem fuzzyOpOfCLM_one (d : ℕ) : fuzzyOpOfCLM d 1 = 1 :=
  Subtype.ext (map_one (fuzzyOpMul d))

theorem norm_fuzzyOpOfCLM (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖fuzzyOpOfCLM d T‖ = ‖T‖ :=
  norm_fuzzyOpMul d T

private def fuzzyOpEquiv (d : ℕ) : (FuzzyV d →L[ℂ] FuzzyV d) ≃ₗ[ℂ] fuzzyOpSys d :=
  { fuzzyOpOfCLM d,
    Equiv.ofBijective (fuzzyOpOfCLM d)
      ⟨fun _ _ h ↦ fuzzyOpMul_injective d (congrArg Subtype.val h),
        fun y ↦ by obtain ⟨T, hT⟩ := y.2; exact ⟨T, Subtype.ext hT⟩⟩ with }

/-- Inverse `ℂ`-linear isomorphism `fuzzyOpSys d →ₗ[ℂ] L(V_{d+1})`. -/
def clmOfFuzzyOp (d : ℕ) : fuzzyOpSys d →ₗ[ℂ] (FuzzyV d →L[ℂ] FuzzyV d) :=
  (fuzzyOpEquiv d).symm.toLinearMap

@[simp]
theorem clmOfFuzzyOp_fuzzyOpOfCLM (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    clmOfFuzzyOp d (fuzzyOpOfCLM d T) = T :=
  (fuzzyOpEquiv d).symm_apply_apply T

@[simp]
theorem fuzzyOpOfCLM_clmOfFuzzyOp (d : ℕ) (x : fuzzyOpSys d) :
    fuzzyOpOfCLM d (clmOfFuzzyOp d x) = x :=
  (fuzzyOpEquiv d).apply_symm_apply x

@[simp]
theorem fuzzyOpMul_clmOfFuzzyOp (d : ℕ) (x : fuzzyOpSys d) :
    fuzzyOpMul d (clmOfFuzzyOp d x) = (x : FuzzySpinorH d →L[ℂ] FuzzySpinorH d) :=
  congrArg Subtype.val (fuzzyOpOfCLM_clmOfFuzzyOp d x)

@[simp]
theorem norm_clmOfFuzzyOp (d : ℕ) (x : fuzzyOpSys d) :
    ‖clmOfFuzzyOp d x‖ = ‖x‖ := by
  rw [← norm_fuzzyOpMul d, fuzzyOpMul_clmOfFuzzyOp]
  rfl

/-- The fuzzy-sphere Dirac operator `D_{d+1} = ∑_{j < k} σ^j σ^k ⊗ [L_{jk}, ·]`. -/
def fuzzyDiracCLM (d : ℕ) : FuzzySpinorH d →L[ℂ] FuzzySpinorH d :=
  fuzzySpinorTensorOp d (diracPauli 0 * diracPauli 1) (fuzzyAd d (fuzzyGen d 0 1)) +
  fuzzySpinorTensorOp d (diracPauli 0 * diracPauli 2) (fuzzyAd d (fuzzyGen d 0 2)) +
  fuzzySpinorTensorOp d (diracPauli 1 * diracPauli 2) (fuzzyAd d (fuzzyGen d 1 2))

theorem fuzzyDiracCLM_def (d : ℕ) :
    fuzzyDiracCLM d =
      fuzzySpinorTensorOp d
        (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 1 1))
        (fuzzyAd d (fuzzyGen d 0 1)) +
      fuzzySpinorTensorOp d
        (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 2 1))
        (fuzzyAd d (fuzzyGen d 0 2)) +
      fuzzySpinorTensorOp d
        (TauCeti.pauli (Pi.single 1 1) * TauCeti.pauli (Pi.single 2 1))
        (fuzzyAd d (fuzzyGen d 1 2)) := by rfl

private lemma diracPauli_mul_conjTranspose_of_lt {j k : Fin 3} (hjk : j < k) :
    (diracPauli j * diracPauli k)ᴴ = -(diracPauli j * diracPauli k) := by
  fin_cases j <;> fin_cases k
  all_goals first | exact absurd hjk (by decide) | (
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [diracPauli_zero, diracPauli_one, diracPauli_two])

private lemma isSelfAdjoint_fuzzyDiracTerm (d : ℕ) {j k : Fin 3} (hjk : j < k) :
    IsSelfAdjoint (fuzzySpinorTensorOp d (diracPauli j * diracPauli k)
      (fuzzyAd d (fuzzyGen d j k))) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, fuzzySpinorTensorOp_adjoint,
    diracPauli_mul_conjTranspose_of_lt hjk, fuzzyAd_adjoint, fuzzyGen_adjoint]
  ext ψ i p
  simp only [fuzzySpinorTensorOp_apply, Matrix.neg_apply, neg_smul]
  refine congrArg (fun x : FuzzyHS d ↦ x p) (Finset.sum_congr rfl fun r _ ↦ ?_)
  obtain ⟨X, hX⟩ := (fuzzyMatEquiv d).surjective (ψ r)
  rw [← hX, fuzzyAd_fuzzyMatEquiv, fuzzyAd_fuzzyMatEquiv]
  have hneg : -(fuzzyGen d j k) * X - X * -(fuzzyGen d j k) =
      -(fuzzyGen d j k * X - X * fuzzyGen d j k) := by
    rw [neg_mul, mul_neg]
    abel
  rw [hneg, map_neg, smul_neg, neg_neg]

theorem isSelfAdjoint_fuzzyDiracCLM (d : ℕ) : IsSelfAdjoint (fuzzyDiracCLM d) :=
  ((isSelfAdjoint_fuzzyDiracTerm d (by decide : (0 : Fin 3) < 1)).add
    (isSelfAdjoint_fuzzyDiracTerm d (by decide : (0 : Fin 3) < 2))).add
    (isSelfAdjoint_fuzzyDiracTerm d (by decide : (1 : Fin 3) < 2))

/-- Commutator identity `[D_{d+1}, T] = ∑_{j < k} σ^j σ^k ⊗ [L_{jk}, T]`. -/
theorem commutator_fuzzyDiracCLM (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyDiracCLM d * fuzzyOpMul d T - fuzzyOpMul d T * fuzzyDiracCLM d =
      fuzzySpinorTensorOp d (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 1 1))
        (fuzzyLeftMul d (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1)) +
      fuzzySpinorTensorOp d (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 2 1))
        (fuzzyLeftMul d (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2)) +
      fuzzySpinorTensorOp d (TauCeti.pauli (Pi.single 1 1) * TauCeti.pauli (Pi.single 2 1))
        (fuzzyLeftMul d (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2)) := by
  have hterm (M : Matrix (Fin 2) (Fin 2) ℂ) (L : FuzzyV d →L[ℂ] FuzzyV d) :
      fuzzySpinorTensorOp d M (fuzzyAd d L) * fuzzyOpMul d T -
        fuzzyOpMul d T * fuzzySpinorTensorOp d M (fuzzyAd d L) =
      fuzzySpinorTensorOp d M (fuzzyLeftMul d (L * T - T * L)) := by
    ext ψ i p
    have hc := fuzzyAd_comm_fuzzyLeftMul d L T
    simp only [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      PiLp.sub_apply, fuzzySpinorTensorOp_apply, fuzzyOpMul_apply, map_sum, map_smul,
      ← Finset.sum_sub_distrib, ← smul_sub]
    refine congrArg (fun x : FuzzyHS d ↦ x p) (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 1
    exact congrArg (fun K : FuzzyHS d →L[ℂ] FuzzyHS d ↦ K (ψ j)) hc
  set D01 := fuzzySpinorTensorOp d (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 1 1))
    (fuzzyAd d (fuzzyGen d 0 1))
  set D02 := fuzzySpinorTensorOp d (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 2 1))
    (fuzzyAd d (fuzzyGen d 0 2))
  set D12 := fuzzySpinorTensorOp d (TauCeti.pauli (Pi.single 1 1) * TauCeti.pauli (Pi.single 2 1))
    (fuzzyAd d (fuzzyGen d 1 2))
  have hrearr : (D01 + D02 + D12) * fuzzyOpMul d T - fuzzyOpMul d T * (D01 + D02 + D12) =
      (D01 * fuzzyOpMul d T - fuzzyOpMul d T * D01) +
      (D02 * fuzzyOpMul d T - fuzzyOpMul d T * D02) +
      (D12 * fuzzyOpMul d T - fuzzyOpMul d T * D12) := by
    simp only [add_mul, mul_add]; abel
  rw [fuzzyDiracCLM_def, hrearr, hterm, hterm, hterm]

/-- Block-matrix form of the fuzzy-sphere commutator `[D_{d+1}, T]`. -/
theorem commutator_fuzzyDiracCLM_eq_blockOp (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyDiracCLM d * fuzzyOpMul d T - fuzzyOpMul d T * fuzzyDiracCLM d =
      fuzzySpinorBlockOp d fun i j ↦
        (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 1 1)) i j •
          (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1) +
        (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 2 1)) i j •
          (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) +
        (TauCeti.pauli (Pi.single 1 1) * TauCeti.pauli (Pi.single 2 1)) i j •
          (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) := by
  rw [commutator_fuzzyDiracCLM]
  ext ψ i p
  simp only [add_apply, PiLp.add_apply, fuzzySpinorTensorOp_apply,
    fuzzySpinorBlockOp_apply, ← Finset.sum_add_distrib]
  refine congrArg (fun x : FuzzyHS d ↦ x p) (Finset.sum_congr rfl fun j _ ↦ ?_)
  obtain ⟨X, hX⟩ := (fuzzyMatEquiv d).surjective (ψ j)
  rw [← hX]
  simp only [fuzzyLeftMul_fuzzyMatEquiv, add_mul, smul_mul_assoc, map_add, map_smul]

/-- The fuzzy-sphere spectral triple `(L(V_{d+1}), ℂ² ⊗ L(V_{d+1}), D_{d+1})`. -/
@[expose] def fuzzySpectralTriple (d : ℕ) : OperatorSystemSpectralTriple (FuzzySpinorH d) where
  opSys := fuzzyOpSys d
  denseSubspace := ⊤
  dense_denseSubspace := by simp [Dense]
  dirac := (fuzzyDiracCLM d : FuzzySpinorH d →ₗ[ℂ] FuzzySpinorH d).toPMap ⊤
  isSelfAdjoint_dirac := LinearPMap.isSelfAdjoint_toPMap_top (isSelfAdjoint_fuzzyDiracCLM d)
  hasCompactResolvent_dirac := by
    have hD := LinearPMap.isSelfAdjoint_toPMap_top (isSelfAdjoint_fuzzyDiracCLM d)
    rw [hD.hasCompactResolvent_iff_isCompactOperator_resolvent (z := Complex.I)
      (by simp : RCLike.im Complex.I ≠ 0)]
    exact LinearMap.HasFiniteRange.of_finite_dom.isCompactOperator
  isOperatorLipschitz_mem x :=
    LinearPMap.IsOperatorLipschitz.toPMap_top (fuzzyDiracCLM d)
      ((x : fuzzyOpSys d) : FuzzySpinorH d →L[ℂ] FuzzySpinorH d)

theorem commutatorCLM_fuzzySpectralTriple (d : ℕ) (x : (fuzzySpectralTriple d).denseSubspace) :
    (fuzzySpectralTriple d).commutatorCLM x =
      fuzzyDiracCLM d * fuzzyOpMul d (clmOfFuzzyOp d x.1) -
        fuzzyOpMul d (clmOfFuzzyOp d x.1) * fuzzyDiracCLM d := by
  ext ψ i p
  let ψdom : (fuzzySpectralTriple d).dirac.domain := ⟨ψ, Submodule.mem_top⟩
  have h := (fuzzySpectralTriple d).commutatorCLM_apply_coe x ψdom
  have hval : ((x.1 : fuzzyOpSys d) : FuzzySpinorH d →L[ℂ] FuzzySpinorH d) =
      fuzzyOpMul d (clmOfFuzzyOp d x.1) := (fuzzyOpMul_clmOfFuzzyOp d x.1).symm
  have h1 : (fuzzySpectralTriple d).commutatorCLM x ψ =
      fuzzyDiracCLM d (fuzzyOpMul d (clmOfFuzzyOp d x.1) ψ) -
        fuzzyOpMul d (clmOfFuzzyOp d x.1) (fuzzyDiracCLM d ψ) := by
    rw [h]
    change fuzzyDiracCLM d (((x.1 : fuzzyOpSys d) : FuzzySpinorH d →L[ℂ] FuzzySpinorH d) ψ) -
      ((x.1 : fuzzyOpSys d) : FuzzySpinorH d →L[ℂ] FuzzySpinorH d) (fuzzyDiracCLM d ψ) = _
    rw [hval]
  rw [h1]
  rfl

theorem lipSeminorm_fuzzySpectralTriple (d : ℕ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) =
      ‖fuzzyDiracCLM d * fuzzyOpMul d T - fuzzyOpMul d T * fuzzyDiracCLM d‖ := by
  have hmem : fuzzyOpOfCLM d T ∈ (fuzzySpectralTriple d).denseSubspace := Submodule.mem_top
  rw [(fuzzySpectralTriple d).lipSeminorm_of_mem hmem,
    commutatorCLM_fuzzySpectralTriple d ⟨fuzzyOpOfCLM d T, hmem⟩, clmOfFuzzyOp_fuzzyOpOfCLM]

/-- Weak-`*` agreement for the fuzzy-sphere spectral triple: Connes's distance on the state space
of `L(V_{d+1})` is finite, separates states, and metrizes the weak-`*` topology. -/
theorem fuzzySpectralTriple_agreesWithWeakStar (d : ℕ) :
    (fuzzySpectralTriple d).AgreesWithWeakStar := by
  have : FiniteDimensional ℂ (fuzzySpectralTriple d).opSys :=
    Module.Finite.of_injective (fuzzySpectralTriple d).opSys.subtypeCLM.toLinearMap
      Subtype.coe_injective
  refine (fuzzySpectralTriple d).agreesWithWeakStar_of_finiteDimensional fun x hx ↦ ?_
  set T : FuzzyV d →L[ℂ] FuzzyV d := clmOfFuzzyOp d x.1
  rw [commutatorCLM_fuzzySpectralTriple, commutator_fuzzyDiracCLM_eq_blockOp] at hx
  let F : Fin 2 → Fin 2 → (FuzzyV d →L[ℂ] FuzzyV d) := fun i j ↦
    (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 1 1)) i j •
        (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1) +
      (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 2 1)) i j •
        (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) +
      (TauCeti.pauli (Pi.single 1 1) * TauCeti.pauli (Pi.single 2 1)) i j •
        (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2)
  have hxF : fuzzySpinorBlockOp d F = 0 := hx
  have h01_mat : TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 1 1) =
      !![Complex.I, 0; 0, -Complex.I] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [TauCeti.pauli_apply]
  have h02_mat : TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 2 1) =
      !![0, -1; 1, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [TauCeti.pauli_apply]
  have h12_mat : TauCeti.pauli (Pi.single 1 1) * TauCeti.pauli (Pi.single 2 1) =
      !![0, Complex.I; Complex.I, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [TauCeti.pauli_apply]
  have hentry (i j : Fin 2) : F i j = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_fuzzyLeftMul d (F i j)]
    have hzero : fuzzyLeftMul d (F i j) = 0 := by
      ext A p
      let ψ : FuzzySpinorH d := WithLp.toLp 2 fun r : Fin 2 ↦ if r = j then A else 0
      have hψ := congrArg (fun L : FuzzySpinorH d →L[ℂ] FuzzySpinorH d ↦ L ψ i p) hxF
      simp only [fuzzySpinorBlockOp_apply, zero_apply, PiLp.zero_apply] at hψ
      have hsum : (∑ r : Fin 2, fuzzyLeftMul d (F i r) (ψ r)) = fuzzyLeftMul d (F i j) A := by
        rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [ψ, hr])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
        simp [ψ]
      rw [hsum] at hψ
      exact hψ
    rw [hzero, norm_zero]
  have hc01 : fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1 = 0 := by
    have h := hentry 0 0
    simpa [F, h01_mat, h02_mat, h12_mat] using h
  have h01_e : (T * fuzzyGen d 0 2 - fuzzyGen d 0 2 * T) +
      Complex.I • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) = 0 := by
    have h := hentry 0 1
    simpa [F, h01_mat, h02_mat, h12_mat] using h
  have h10_e : (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) +
      Complex.I • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) = 0 := by
    have h := hentry 1 0
    simpa [F, h01_mat, h02_mat, h12_mat] using h
  have hc02 : fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2 = 0 := by
    have h2 : (2 : ℂ) • (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) = 0 := by
      rw [two_smul]
      have hdiff : ((fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) +
          Complex.I • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2)) -
        ((T * fuzzyGen d 0 2 - fuzzyGen d 0 2 * T) +
          Complex.I • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2)) = 0 := by
        rw [h10_e, h01_e, sub_self]
      abel_nf at hdiff ⊢
      exact hdiff
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute_fuzzyGen d hc01 hc02
  refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
  apply Subtype.ext
  change c • (1 : FuzzySpinorH d →L[ℂ] FuzzySpinorH d) =
    (x.1 : FuzzySpinorH d →L[ℂ] FuzzySpinorH d)
  have hxT : (x.1 : FuzzySpinorH d →L[ℂ] FuzzySpinorH d) = fuzzyOpMul d T :=
    (fuzzyOpMul_clmOfFuzzyOp d x.1).symm
  rw [hxT, hc, map_smul, map_one]

end FuzzySpectralTriple

end

end Papers.arxiv_2005_08544
