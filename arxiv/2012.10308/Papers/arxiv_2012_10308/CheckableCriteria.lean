module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ya-Chi Chu, Ruey-Lin
   Sheu, "On Separation of level sets for a pair of quadratic functions", arXiv:2012.10308,
   https://arxiv.org/abs/2012.10308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2012_10308.LinearQuadraticCondition

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-!
# Checkable Linear-Quadratic Separation Criteria

Formalizes the eigenvalue inertia count identities (`sigNeg_eq_card_eigenvalues_neg`,
`sigPos_eq_card_eigenvalues_pos`), construction of a nullspace basis matrix for `\mathcal{N}(c^T)`
(`exists_nullspaceBasis_of_ne_zero`), and Corollary
(`separates_affine_iff_checkable_of_basis`, `separates_affine_iff_checkable`) from Section 2 of
H.-Q. Nguyen, Y.-C. Chu, and R.-L. Sheu, "On Separation of level sets for a pair of quadratic
functions" (`arXiv:2012.10308`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_10308.sigNeg_eq_card_eigenvalues_neg`,
  `Papers.arxiv_2012_10308.sigPos_eq_card_eigenvalues_pos`: inertia indices `_root_.sigNeg` and
  `_root_.sigPos` match negative and positive eigenvalue counts of real symmetric matrices.
- `Papers.arxiv_2012_10308.exists_nullspaceBasis_of_ne_zero`: existence of a full-column-rank
  nullspace matrix `V : Matrix (Fin n) (Fin (n - 1)) ℝ` for `c ≠ 0`.
- `Papers.arxiv_2012_10308.separates_affine_iff_checkable_of_basis`,
  `Papers.arxiv_2012_10308.separates_affine_iff_checkable`: Corollary .

## Source correspondence

- `Sep-level_20210105.tex` (`arXiv:2012.10308`):
  - Corollary  (lines 596–632): `separates_affine_iff_checkable_of_basis`,
    `separates_affine_iff_checkable`.

## Formalization Notes

None. (In `Sep-level_20210105.tex` lines 602 and 609, `(V^T A V^T)^\dagger` is a typographical
extra transpose matching `(V^T A V)^\dagger` in `(2.23)` at line 629; line 627 `\preceq 0` in the
proof of `(c)` corresponds to `V^T A V \succeq 0` in statement `(c)`.)
-/

public section

open Filter Set Topology
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2012_10308

section SpectralInertiaAndRange

private lemma dotProduct_mulVec_comm_symm' {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (x y : Fin n → ℝ) : x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma equiv_weightedSumSquares_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
    A.toQuadraticForm'.Equivalent (QuadraticMap.weightedSumSquares ℝ hAh.eigenvalues) := by
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, hstar] using (Unitary.coe_mul_star_self hAh.eigenvectorUnitary)
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, hstar] using (Unitary.coe_star_mul_self hAh.eigenvectorUnitary)
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := Uᵀ.mulVec
      map_add' := Uᵀ.mulVec_add
      map_smul' := fun r x ↦ by simp [Matrix.mulVec_smul]
      invFun := U.mulVec
      left_inv := fun x ↦ by rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
      right_inv := fun x ↦ by rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec] }
  have hspec : A = U * Matrix.diagonal hAh.eigenvalues * Uᵀ := by
    have h := hAh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, hstar, Function.comp_def] using h
  refine ⟨⟨L, fun x ↦ ?_⟩⟩
  change QuadraticMap.weightedSumSquares ℝ hAh.eigenvalues (Uᵀ *ᵥ x) = A.toQuadraticForm' x
  rw [Matrix.toQuadraticForm'_apply, QuadraticMap.weightedSumSquares_apply]
  conv_rhs => rw [hspec]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp [dotProduct, Matrix.mulVec_diagonal, smul_eq_mul, mul_left_comm]

/-- For a real symmetric matrix `A`, `_root_.sigNeg A.toQuadraticForm'` equals the number of
strictly negative eigenvalues of `A`. -/
theorem sigNeg_eq_card_eigenvalues_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    _root_.sigNeg A.toQuadraticForm' =
      Fintype.card {i : Fin n // (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i < 0} := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares (equiv_weightedSumSquares_eigenvalues hA),
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rfl

/-- For a real symmetric matrix `A`, `_root_.sigPos A.toQuadraticForm'` equals the number of
strictly positive eigenvalues of `A`. -/
theorem sigPos_eq_card_eigenvalues_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    _root_.sigPos A.toQuadraticForm' =
      Fintype.card {i : Fin n // 0 < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i} := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares (equiv_weightedSumSquares_eigenvalues hA),
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rfl

private lemma range_eq_forall_ker_dotProduct_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (v : Fin n → ℝ) :
    v ∈ Set.range M.mulVec ↔ ∀ x : Fin n → ℝ, M *ᵥ x = 0 → v ⬝ᵥ x = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ x hx
    rw [dotProduct_comm, dotProduct_mulVec_comm_symm' hM x u, hx, dotProduct_zero]
  · intro hker
    let hMh := Matrix.isHermitian_iff_isSymm.mpr hM
    let B := hMh.eigenvectorBasis
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hrep : (∑ i : Fin n, (v ⬝ᵥ ⇑(B i)) • ⇑(B i)) = v := by
      have hB := congrArg WithLp.ofLp (B.sum_repr' y)
      simpa [y, OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm] using hB
    let u : Fin n → ℝ := ∑ i : Fin n,
      (if hMh.eigenvalues i = 0 then 0 else (v ⬝ᵥ ⇑(B i)) / hMh.eigenvalues i) • ⇑(B i)
    refine ⟨u, ?_⟩
    rw [Matrix.mulVec_sum]
    calc (∑ i : Fin n, M *ᵥ ((if hMh.eigenvalues i = 0 then 0 else
            (v ⬝ᵥ ⇑(B i)) / hMh.eigenvalues i) • ⇑(B i)))
        = ∑ i : Fin n, (v ⬝ᵥ ⇑(B i)) • ⇑(B i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mulVec_smul, hMh.mulVec_eigenvectorBasis i, smul_smul]
          by_cases hi : hMh.eigenvalues i = 0
          · have hMz : M *ᵥ ⇑(B i) = 0 := by
              rw [hMh.mulVec_eigenvectorBasis i, hi, zero_smul]
            simp [hi, hker _ hMz]
          · simp [hi, div_mul_cancel₀ _ hi, B]
      _ = v := hrep

private lemma isSymm_transpose_mul_self_mul {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (V : Matrix (Fin n) (Fin m) ℝ) : (Vᵀ * A * V).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

private lemma pinv_neg_of_matrix {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : (-M).pinv = -M.pinv := by
  classical
  symm
  rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hMP := Matrix.isMoorePenroseInverse_pinv M
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hMP.1]
  · simp [hMP.2.1]
  · simpa using hMP.2.2.1
  · simpa using hMP.2.2.2

end SpectralInertiaAndRange

section NullspaceBasis

private lemma vecMul_eq_zero_of_replicateRow_mul_eq_zero {n m : ℕ} {c : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} (h : Matrix.replicateRow (Fin 1) c * V = 0) :
    c ᵥ* V = 0 := by
  ext j
  have hij := congrFun (congrFun h 0) j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hij

private lemma isNullspaceMatrix_replicateRow_iff {n m : ℕ} {c : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin m) ℝ} :
    Matrix.IsNullspaceMatrix (Matrix.replicateRow (Fin 1) c) V ↔
      c ᵥ* V = 0 ∧ ∀ x : Fin n → ℝ, c ⬝ᵥ x = 0 → ∃ u : Fin m → ℝ, x = V *ᵥ u := by
  rw [Matrix.isNullspaceMatrix_iff]
  constructor
  · rintro ⟨hmul, hspan⟩
    refine ⟨vecMul_eq_zero_of_replicateRow_mul_eq_zero hmul, fun x hx ↦ hspan x ?_⟩
    ext _; simpa [Matrix.mulVec, dotProduct] using hx
  · rintro ⟨hcv, hspan⟩
    refine ⟨?_, fun x hx ↦ hspan x ?_⟩
    · ext _ j
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun hcv j
    · simpa [Matrix.mulVec, dotProduct] using congrFun hx 0

/-- For any nonzero vector `c : Fin n → ℝ`, there exists an `n × (n - 1)` matrix `V` forming a
basis of the nullspace `\mathcal{N}(c^T)`. -/
theorem exists_nullspaceBasis_of_ne_zero {n : ℕ} {c : Fin n → ℝ} (hc : c ≠ 0) :
    ∃ V : Matrix (Fin n) (Fin (n - 1)) ℝ,
      Matrix.IsNullspaceMatrix (Matrix.replicateRow (Fin 1) c) V ∧
        Function.Injective V.mulVec := by
  obtain ⟨i₀, hc0⟩ := Function.ne_iff.mp hc
  have hn : 0 < n := i₀.pos
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  let i₀' : Fin (n - 1 + 1) := Fin.cast hsub.symm i₀
  let k : Fin (n - 1) → Fin n := fun j ↦ Fin.cast hsub (i₀'.succAbove j)
  have hk_ne : ∀ j : Fin (n - 1), k j ≠ i₀ := fun j h ↦
    Fin.succAbove_ne i₀' j (Fin.ext (by
      have hv := congrArg Fin.val h
      simpa [k, i₀'] using hv))
  have hk_inj : Function.Injective k := fun j₁ j₂ h ↦
    Fin.succAbove_right_injective (Fin.ext (by
      have hv := congrArg Fin.val h
      simpa [k] using hv))
  have hk_cov : ∀ i : Fin n, i ≠ i₀ → ∃ j : Fin (n - 1), k j = i := fun i hi ↦ by
    have hi' : Fin.cast hsub.symm i ≠ i₀' := fun h ↦ hi (Fin.ext (by
      have hv := congrArg Fin.val h
      simpa [i₀'] using hv))
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi'
    exact ⟨j, Fin.ext (by have hv := congrArg Fin.val hj; simpa [k] using hv)⟩
  let V : Matrix (Fin n) (Fin (n - 1)) ℝ :=
    Matrix.of fun i j ↦
      (Pi.single (k j) (1 : ℝ) : Fin n → ℝ) i -
        (c (k j) / c i₀) * (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i
  have hmul_k (u : Fin (n - 1) → ℝ) (j' : Fin (n - 1)) : (V *ᵥ u) (k j') = u j' := by
    simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply]
    rw [Finset.sum_eq_single j']
    · simp [(hk_ne j').symm]
    · intro j _ hjj'
      have hkj : k j' ≠ k j := fun h ↦ hjj' (hk_inj h.symm)
      simp [hkj, (hk_ne j').symm]
    · intro hj'; exact absurd (Finset.mem_univ j') hj'
  have hcv : c ᵥ* V = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, V, Matrix.of_apply, Pi.zero_apply]
    have hsplit : (∑ i : Fin n, c i * ((Pi.single (k j) (1 : ℝ) : Fin n → ℝ) i -
        (c (k j) / c i₀) * (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i)) =
        (∑ i : Fin n, c i * (Pi.single (k j) (1 : ℝ) : Fin n → ℝ) i) -
        (∑ i : Fin n, c i * ((c (k j) / c i₀) * (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : (∑ i : Fin n, c i * (Pi.single (k j) (1 : ℝ) : Fin n → ℝ) i) = c (k j) := by
      rw [Finset.sum_eq_single (k j)]
      · simp
      · intro i _ hi; simp [hi]
      · intro hk'; exact absurd (Finset.mem_univ _) hk'
    have h2 : (∑ i : Fin n, c i * ((c (k j) / c i₀) * (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i)) =
        c (k j) := by
      rw [Finset.sum_eq_single i₀]
      · simp [mul_div_cancel₀ _ hc0]
      · intro i _ hi; simp [hi]
      · intro hi'; exact absurd (Finset.mem_univ _) hi'
    rw [hsplit, h1, h2, sub_self]
  refine ⟨V, isNullspaceMatrix_replicateRow_iff.mpr ⟨hcv, fun x hx ↦ ?_⟩, fun u₁ u₂ hu ↦ ?_⟩
  · let u : Fin (n - 1) → ℝ := fun j ↦ x (k j)
    refine ⟨u, funext fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · rw [hi]
      have hdot : c ⬝ᵥ (V *ᵥ u) = 0 := by
        rw [Matrix.dotProduct_mulVec, hcv, zero_dotProduct]
      have hsum_eq : (∑ j ∈ Finset.univ.erase i₀, c j * x j) =
          ∑ j ∈ Finset.univ.erase i₀, c j * (V *ᵥ u) j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨j', rfl⟩ := hk_cov j (Finset.mem_erase.mp hj).1
        rw [hmul_k u j']
      have hx' := hx
      have hdot' := hdot
      simp only [dotProduct] at hx' hdot'
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hx' hdot'
      rw [hsum_eq] at hx'
      have hmul : c i₀ * x i₀ = c i₀ * (V *ᵥ u) i₀ := by linarith
      exact mul_left_cancel₀ hc0 hmul
    · obtain ⟨j', rfl⟩ := hk_cov i hi
      exact (hmul_k u j').symm
  · ext j'
    have := congrFun hu (k j')
    simpa [hmul_k] using this

end NullspaceBasis

section CheckableCriteria

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {c : Fin n → ℝ} (hc : c ≠ 0) :
    0 < c ⬝ᵥ c := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have hle : c i ^ 2 ≤ c ⬝ᵥ c := by
    have hmem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hsub := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (c j)) hmem
    simpa [dotProduct, sq] using hsub
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi) hle

private lemma affine_nullspace_parametrization {n m : ℕ} {c : Fin n → ℝ} (hc : c ≠ 0) (c₀ : ℝ)
    {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : Matrix.IsNullspaceMatrix (Matrix.replicateRow (Fin 1) c) V) :
    let x₀ : Fin n → ℝ := (-c₀ / (c ⬝ᵥ c)) • c
    (c ⬝ᵥ x₀ + c₀ = 0) ∧
      (∀ u : Fin m → ℝ, c ⬝ᵥ (x₀ + V *ᵥ u) + c₀ = 0) ∧
      (∀ x : Fin n → ℝ, c ⬝ᵥ x + c₀ = 0 → ∃ u : Fin m → ℝ, x = x₀ + V *ᵥ u) := by
  obtain ⟨hcv, hspan⟩ := isNullspaceMatrix_replicateRow_iff.mp hV
  have hcc : c ⬝ᵥ c ≠ 0 := (dotProduct_self_pos_of_ne_zero hc).ne'
  intro x₀
  have hx0 : c ⬝ᵥ x₀ + c₀ = 0 := by
    dsimp [x₀]
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcc]
    ring
  refine ⟨hx0, fun u ↦ ?_, fun x hx ↦ ?_⟩
  · rw [dotProduct_add, Matrix.dotProduct_mulVec, hcv, zero_dotProduct, add_zero]; exact hx0
  · obtain ⟨u, hu⟩ := hspan (x - x₀) (by rw [dotProduct_sub]; linarith)
    exact ⟨u, by linear_combination hu⟩

private lemma pos_on_hyperplane_iff_psd_range_pinv {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (a : Fin n → ℝ) (a₀ : ℝ) {c : Fin n → ℝ} (hc : c ≠ 0) (c₀ : ℝ)
    {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : Matrix.IsNullspaceMatrix (Matrix.replicateRow (Fin 1) c) V) :
    let f := Matrix.inhomogQuad A a a₀
    let x₀ : Fin n → ℝ := (-c₀ / (c ⬝ᵥ c)) • c
    let w : Fin m → ℝ := Vᵀ *ᵥ (A *ᵥ x₀ + a)
    (∀ x : Fin n → ℝ, c ⬝ᵥ x + c₀ = 0 → 0 < f x) ↔
      0 ≤ Vᵀ * A * V ∧ w ∈ Set.range (Vᵀ * A * V).mulVec ∧
        0 < f x₀ - w ⬝ᵥ (Vᵀ * A * V).pinv *ᵥ w := by
  intro f x₀ w
  let M : Matrix (Fin m) (Fin m) ℝ := Vᵀ * A * V
  have hM : M.IsSymm := isSymm_transpose_mul_self_mul hA V
  obtain ⟨_, hmem, hsurj⟩ := affine_nullspace_parametrization hc c₀ hV
  have hF (u : Fin m → ℝ) : f (x₀ + V *ᵥ u) = u ⬝ᵥ M *ᵥ u + 2 * (w ⬝ᵥ u) + f x₀ := by
    rw [add_comm x₀ (V *ᵥ u)]
    dsimp [f]
    rw [inhomogQuad_linear_expansion hA a a₀ x₀ (V *ᵥ u)]
    have h1 : (V *ᵥ u) ⬝ᵥ A *ᵥ (V *ᵥ u) = u ⬝ᵥ M *ᵥ u := by
      dsimp [M]
      symm
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    have h2 : (A *ᵥ x₀ + a) ⬝ᵥ (V *ᵥ u) = w ⬝ᵥ u := by
      dsimp [w]
      rw [dotProduct_comm (Vᵀ *ᵥ (A *ᵥ x₀ + a)) u, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [h1, h2]
  constructor
  · intro hpos
    have hFu : ∀ u : Fin m → ℝ, 0 < u ⬝ᵥ M *ᵥ u + 2 * (w ⬝ᵥ u) + f x₀ := fun u ↦ by
      rw [← hF u]; exact hpos _ (hmem u)
    have hquad_nonneg : ∀ u : Fin m → ℝ, 0 ≤ u ⬝ᵥ M *ᵥ u := fun u ↦ by
      refine quad_nonneg_of_forall_real
        (a₂ := u ⬝ᵥ M *ᵥ u) (a₁ := 2 * (w ⬝ᵥ u)) (a₀ := f x₀) fun t ↦ ?_
      have ht := (hFu (t • u)).le
      rwa [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_smul, smul_eq_mul,
        show t * (t * (u ⬝ᵥ M *ᵥ u)) + 2 * (t * (w ⬝ᵥ u)) + f x₀ =
          (u ⬝ᵥ M *ᵥ u) * t ^ 2 + 2 * (w ⬝ᵥ u) * t + f x₀ by ring] at ht
    have hM_nonneg : 0 ≤ M := by
      have hneg : -M ≤ 0 := Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mpr
        ⟨hM.neg, fun u ↦ by
          simp only [Matrix.neg_mulVec, dotProduct_neg, neg_nonpos]; exact hquad_nonneg u⟩
      exact neg_nonpos.mp hneg
    have hw_range : w ∈ Set.range M.mulVec := by
      rw [range_eq_forall_ker_dotProduct_of_isSymm hM]
      intro u hu
      have hlin : 2 * (w ⬝ᵥ u) = 0 :=
        linear_eq_zero_of_forall_gt (a₁ := 2 * (w ⬝ᵥ u)) (a₀ := f x₀) fun t ↦ by
          have ht := hFu (t • u)
          rw [Matrix.mulVec_smul, hu, smul_zero, dotProduct_zero, zero_add,
            dotProduct_smul, smul_eq_mul] at ht
          linarith
      linarith
    have hpinv_eq : M *ᵥ (M.pinv *ᵥ w) = w :=
      (Matrix.isMoorePenroseInverse_pinv M).isInnerInverse.exists_mulVec_eq_iff.mp hw_range
    have hmin_eq : f (x₀ + V *ᵥ (-(M.pinv *ᵥ w))) = f x₀ - w ⬝ᵥ M.pinv *ᵥ w := by
      rw [hF (-(M.pinv *ᵥ w)), Matrix.mulVec_neg, hpinv_eq, dotProduct_neg, neg_dotProduct,
        dotProduct_neg, neg_neg]
      have hcomm : (M.pinv *ᵥ w) ⬝ᵥ w = w ⬝ᵥ (M.pinv *ᵥ w) := dotProduct_comm _ _
      linarith
    refine ⟨hM_nonneg, hw_range, ?_⟩
    rw [← hmin_eq]
    exact hpos _ (hmem _)
  · rintro ⟨hM_nonneg, hw_range, hmin_pos⟩ x hx
    obtain ⟨u, rfl⟩ := hsurj x hx
    have hM_psd : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hM_nonneg
    have hpinv_eq : M *ᵥ (M.pinv *ᵥ w) = w :=
      (Matrix.isMoorePenroseInverse_pinv M).isInnerInverse.exists_mulVec_eq_iff.mp hw_range
    let u0 : Fin m → ℝ := -(M.pinv *ᵥ w)
    have hMu0 : M *ᵥ u0 + w = 0 := by simp [u0, Matrix.mulVec_neg, hpinv_eq]
    have hshift : u = (u - u0) + u0 := by abel
    have hval : f (x₀ + V *ᵥ u) =
        (u - u0) ⬝ᵥ M *ᵥ (u - u0) + (f x₀ - w ⬝ᵥ M.pinv *ᵥ w) := by
      rw [hF u]
      have hquad := inhomogQuad_linear_expansion hM w (f x₀) u0 (u - u0)
      rw [← hshift, Matrix.inhomogQuad_apply, Matrix.inhomogQuad_apply, hMu0, zero_dotProduct,
        mul_zero, add_zero] at hquad
      have hu0_val : u0 ⬝ᵥ M *ᵥ u0 + 2 * (w ⬝ᵥ u0) + f x₀ = f x₀ - w ⬝ᵥ M.pinv *ᵥ w := by
        dsimp [u0]
        rw [Matrix.mulVec_neg, hpinv_eq, dotProduct_neg, neg_dotProduct, dotProduct_neg, neg_neg,
          dotProduct_comm (M.pinv *ᵥ w) w]
        ring
      rw [hquad, hu0_val]
    have hq_nonneg : 0 ≤ (u - u0) ⬝ᵥ M *ᵥ (u - u0) := by
      simpa using hM_psd.dotProduct_mulVec_nonneg (u - u0)
    linarith

private lemma checkable_pos_branch_iff {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (a : Fin n → ℝ) (a₀ : ℝ) {c : Fin n → ℝ} (hc : c ≠ 0) (c₀ : ℝ)
    {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : Matrix.IsNullspaceMatrix (Matrix.replicateRow (Fin 1) c) V) :
    let f := Matrix.inhomogQuad A a a₀
    let h : (Fin n → ℝ) → ℝ := fun x ↦ c ⬝ᵥ x + c₀
    let x₀ : Fin n → ℝ := (-c₀ / (c ⬝ᵥ c)) • c
    let w : Fin m → ℝ := Vᵀ *ᵥ (A *ᵥ x₀ + a)
    let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
    SepLQCond f h ↔
      Fintype.card {i : Fin n // hAh.eigenvalues i < 0} = 1 ∧
        a ∈ Set.range A.mulVec ∧ c ∈ Set.range A.mulVec ∧
        0 ≤ Vᵀ * A * V ∧ w ∈ Set.range (Vᵀ * A * V).mulVec ∧
        0 < f x₀ - w ⬝ᵥ (Vᵀ * A * V).pinv *ᵥ w := by
  intro f h x₀ w hAh
  constructor
  · intro hsepLQ
    rw [sepLQCond_iff] at hsepLQ
    obtain ⟨m', δ, α, T, c', c₀', hn, hm1, hmn, hδ, hδ0, hα, hc0, hfT, hhT, hpos⟩ := hsepLQ
    have hinv := sigNeg_eq_and_sigPos_eq_of_hasAffineScaledForm_canonicalForm1 hA hm1 hmn hδ
      ((hasAffineScaledForm_iff _ _).mpr ⟨α, T, hα, hfT⟩)
    have hsig : Fintype.card {i : Fin n // hAh.eigenvalues i < 0} = 1 := by
      rw [← sigNeg_eq_card_eigenvalues_neg hA]; exact hinv.1
    have ha_range : a ∈ Set.range A.mulVec := hinv.2.2.1
    let L := T.linear
    have hc_range : c ∈ Set.range A.mulVec := by
      rw [range_eq_forall_ker_dotProduct_of_isSymm hA]
      intro z hz
      have hTy (u : Fin n → ℝ) : T u = L u + T 0 := by simpa [L] using T.map_vadd 0 u
      have h0 : f (T 0) = α := by simpa [f, canonicalForm1_apply] using hfT 0
      have hquad (u : Fin n → ℝ) : L u ⬝ᵥ A *ᵥ L u =
          α * (-(∑ i : Fin n, if (i : ℕ) < 1 then u i ^ 2 else 0) +
            δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then u i ^ 2 else 0)) := by
        have hp := hfT u
        have hn' := hfT (-u)
        have hca : canonicalForm1 n 1 m' δ 1 (-u) = canonicalForm1 n 1 m' δ 1 u := by
          simp [canonicalForm1_apply]
        dsimp [f] at hp hn' h0
        rw [hTy u, inhomogQuad_linear_expansion hA a a₀ (T 0) (L u), h0] at hp
        rw [hTy (-u), map_neg, inhomogQuad_linear_expansion hA a a₀ (T 0) (-L u), hca,
          Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_neg, neg_neg, h0] at hn'
        rw [canonicalForm1_apply] at hp hn'
        linarith
      let y := L.symm z
      have hLy : L y = z := L.apply_symm_apply z
      have hLyz : ∀ u : Fin n → ℝ, L u ⬝ᵥ A *ᵥ L y =
          α * (-(if (0 : ℕ) < 1 then u ⟨0, hn⟩ * y ⟨0, hn⟩ else 0) +
            δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then u i * y i else 0)) := by
        intro u
        have hy0 : (∑ i : Fin n, if (i : ℕ) < 1 then (u i + y i) ^ 2 else 0) -
            (∑ i : Fin n, if (i : ℕ) < 1 then (u i - y i) ^ 2 else 0) =
            4 * (u ⟨0, hn⟩ * y ⟨0, hn⟩) := by
          have hsub_ite (i : Fin n) :
              (if (i : ℕ) < 1 then (u i + y i) ^ 2 else 0) -
                (if (i : ℕ) < 1 then (u i - y i) ^ 2 else 0) =
                if (i : ℕ) < 1 then (u i + y i) ^ 2 - (u i - y i) ^ 2 else 0 := by
            split_ifs <;> ring
          rw [← Finset.sum_sub_distrib]
          simp_rw [hsub_ite]
          rw [sum_ite_lt_one hn (fun i ↦ (u i + y i) ^ 2 - (u i - y i) ^ 2)]
          ring
        have hy1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then (u i + y i) ^ 2 else 0) -
            (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then (u i - y i) ^ 2 else 0) =
            4 * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then u i * y i else 0) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        have hdiff : 4 * (L u ⬝ᵥ A *ᵥ L y) = α * (-(4 * (u ⟨0, hn⟩ * y ⟨0, hn⟩)) +
            δ * (4 * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then u i * y i else 0))) := by
          calc 4 * (L u ⬝ᵥ A *ᵥ L y)
              = (L (u + y) ⬝ᵥ A *ᵥ L (u + y)) - (L (u - y) ⬝ᵥ A *ᵥ L (u - y)) := by
                  simp only [map_add, map_sub, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add,
                    add_dotProduct, dotProduct_sub, sub_dotProduct,
                    dotProduct_mulVec_comm_symm' hA (L y) (L u)]
                  ring
            _ = α * (-((∑ i : Fin n, if (i : ℕ) < 1 then (u i + y i) ^ 2 else 0) -
                  (∑ i : Fin n, if (i : ℕ) < 1 then (u i - y i) ^ 2 else 0)) +
                  δ * ((∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then (u i + y i) ^ 2 else 0) -
                  (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then (u i - y i) ^ 2 else 0))) := by
                  rw [hquad (u + y), hquad (u - y)]
                  simp only [Pi.add_apply, Pi.sub_apply]
                  ring
            _ = α * (-(4 * (u ⟨0, hn⟩ * y ⟨0, hn⟩)) +
                  δ * (4 * (∑ i : Fin n,
                    if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then u i * y i else 0))) := by
                  rw [hy0, hy1]
        simp only [Nat.zero_lt_one, ↓reduceIte]; linarith
      have hy0_zero : y ⟨0, hn⟩ = 0 := by
        have h0 := hLyz (Pi.single ⟨0, hn⟩ 1)
        rw [hLy, hz, dotProduct_zero] at h0
        have hsum_z : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then
            (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) i * y i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            split_ifs with hi
            · have hii0 : i ≠ ⟨0, hn⟩ := fun h ↦ by
                have := congrArg Fin.val h; change (i : ℕ) = 0 at this; omega
              simp [hii0]
            · rfl
        rw [hsum_z, mul_zero, add_zero] at h0
        simp only [Nat.zero_lt_one, ↓reduceIte, Pi.single_eq_same, one_mul] at h0
        rcases mul_eq_zero.mp h0.symm with hα0 | hy0
        · exact absurd hα0 hα.ne'
        · linarith
      have hy_mid_zero : δ = 1 → ∀ i : Fin n, 1 ≤ (i : ℕ) → (i : ℕ) < m' → y i = 0 := by
        rintro rfl i hi1 him'
        have hi0 := hLyz (Pi.single i 1)
        rw [hLy, hz, dotProduct_zero] at hi0
        have hii0 : i ≠ ⟨0, hn⟩ := fun h ↦ by
          have := congrArg Fin.val h; change (i : ℕ) = 0 at this; omega
        have hsingle : (∑ k : Fin n, if 1 ≤ (k : ℕ) ∧ (k : ℕ) < m' then
            (Pi.single i (1 : ℝ) : Fin n → ℝ) k * y k else 0) = y i := by
          rw [Finset.sum_eq_single i]
          · simp [hi1, him']
          · intro k _ hki
            split_ifs with hk
            · simp [hki]
            · rfl
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        rw [hsingle, one_mul] at hi0
        simp only [Nat.zero_lt_one, ↓reduceIte, Pi.single_eq_of_ne hii0.symm, zero_mul, neg_zero,
          zero_add] at hi0
        exact (mul_eq_zero.mp hi0.symm).resolve_left hα.ne'
      have hh_diff : c ⬝ᵥ z = h (T y) - h (T 0) := by
        have hT0 : T y = L y + T 0 := by simpa using T.map_vadd 0 y
        simp only [h, hT0, hLy, dotProduct_add]; ring
      rw [hh_diff, hhT y, hhT 0, hy0_zero]
      have h0sum : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then
          c' i * (0 : Fin n → ℝ) i else 0) = 0 := by
        simp
      rw [h0sum, mul_zero, zero_add]
      have hysum : δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then c' i * y i else 0) = 0 := by
        rcases hδ with rfl | rfl
        · simp
        · rw [one_mul]
          exact Finset.sum_eq_zero fun i _ ↦ by
            by_cases hi : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m'
            · simp [hi, hy_mid_zero rfl i hi.1 hi.2]
            · simp [hi]
      rw [hysum, zero_add]
      simp
    have hpos_hyper : ∀ x : Fin n → ℝ, c ⬝ᵥ x + c₀ = 0 → 0 < f x := by
      intro x hx
      obtain ⟨y, rfl⟩ := T.surjective x
      have hhy : c' ⟨0, hn⟩ * y ⟨0, hn⟩ +
          δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then c' i * y i else 0) + c₀' = 0 := by
        rw [← hhT y]; exact hx
      have hcan_pos : 0 < canonicalForm1 n 1 m' δ 1 y := by
        have hsum : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then
            (c' i / c' ⟨0, hn⟩) * y i else 0) =
            (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then c' i * y i else 0) / c' ⟨0, hn⟩ := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> [ring; simp]
        have hy0 : y ⟨0, hn⟩ = -(δ * (∑ i : Fin n,
            if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then (c' i / c' ⟨0, hn⟩) * y i else 0) +
            c₀' / c' ⟨0, hn⟩) := by
          rw [hsum]
          apply mul_left_cancel₀ hc0
          have hid : c' ⟨0, hn⟩ * -(δ * ((∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then
              c' i * y i else 0) / c' ⟨0, hn⟩) + c₀' / c' ⟨0, hn⟩) =
              -(δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then c' i * y i else 0) + c₀') := by
            rw [mul_neg, mul_add, mul_div_cancel₀ _ hc0, mul_left_comm, mul_div_cancel₀ _ hc0]
          rw [hid]; linarith
        have hs0 : (∑ i : Fin n, if (i : ℕ) < 1 then y i ^ 2 else 0) = y ⟨0, hn⟩ ^ 2 :=
          sum_ite_lt_one hn (fun i ↦ y i ^ 2)
        rw [canonicalForm1_apply, hs0, hy0, neg_sq]
        exact hpos y
      change 0 < f (T y); rw [hfT y]; exact mul_pos hα hcan_pos
    obtain ⟨hM_nonneg, hw_range, hmin_pos⟩ :=
      (pos_on_hyperplane_iff_psd_range_pinv hA a a₀ hc c₀ hV).mp hpos_hyper
    exact ⟨hsig, ha_range, hc_range, hM_nonneg, hw_range, hmin_pos⟩
  · rintro ⟨hsig, ha_range, hc_range, hM_nonneg, hw_range, hmin_pos⟩
    have hpos_hyper : ∀ x : Fin n → ℝ, c ⬝ᵥ x + c₀ = 0 → 0 < f x :=
      (pos_on_hyperplane_iff_psd_range_pinv hA a a₀ hc c₀ hV).mpr ⟨hM_nonneg, hw_range, hmin_pos⟩
    have hsig_neg : _root_.sigNeg A.toQuadraticForm' = 1 := by
      rw [sigNeg_eq_card_eigenvalues_neg hA]; exact hsig
    set p := _root_.sigPos A.toQuadraticForm'
    set m' := 1 + p
    have hm1 : 1 ≤ m' := Nat.le_add_right 1 p
    have hmn : m' ≤ n := by
      have h := sigPos_add_sigNeg_le_of_isSymm hA
      rw [hsig_neg] at h
      omega
    have hn : 0 < n := by omega
    let i₀ : Fin n := ⟨0, hn⟩
    obtain ⟨L, hL⟩ := exists_linearEquiv_diagonal_of_isSymm hA
    rw [hsig_neg] at hL
    have ha_neg : -a ∈ Set.range A.mulVec := by
      obtain ⟨xa, hxa⟩ := ha_range
      exact ⟨-xa, by rw [Matrix.mulVec_neg, hxa]⟩
    obtain ⟨xc, hxc⟩ := ha_neg
    have hxc0 : A *ᵥ xc + a = 0 := by rw [hxc, neg_add_cancel]
    let θ := f xc
    let δ : ℝ := if p = 0 then 0 else 1
    have hδ : δ = 0 ∨ δ = 1 := by dsimp [δ]; split_ifs <;> simp
    have hδ0 : δ = 0 → m' = 1 := fun hd ↦ by
      dsimp [δ] at hd; split_ifs at hd with hp0 <;> [omega; norm_num at hd]
    have hfL (y : Fin n → ℝ) : f (L y + xc) =
        -(∑ i : Fin n, if (i : ℕ) < 1 then y i ^ 2 else 0) +
          δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then y i ^ 2 else 0) + θ := by
      dsimp [f, θ]
      rw [inhomogQuad_linear_expansion hA a a₀ xc (L y), hxc0, zero_dotProduct, mul_zero,
        add_zero, hL y]
      rcases eq_or_ne p 0 with hp0 | hpne
      · have hm_eq : m' = 1 := by omega
        have hd0 : δ = 0 := by dsimp [δ]; simp [hp0]
        have hsum_z : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then y i ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            by_cases hi : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m'
            · exfalso; omega
            · simp [hi]
        rw [hsum_z, hd0, zero_mul, add_zero]
      · have hd1 : δ = 1 := by dsimp [δ]; simp [hpne]
        rw [hd1, one_mul]
    let c' : Fin n → ℝ := fun i ↦ c ⬝ᵥ L (Pi.single i 1)
    let c₀' : ℝ := h xc
    have hhL (y : Fin n → ℝ) : h (L y + xc) = c' ⬝ᵥ y + c₀' := by
      have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hdot : c ⬝ᵥ L y = c' ⬝ᵥ y := by
        calc c ⬝ᵥ L y
            = c ⬝ᵥ L (∑ i : Fin n, y i • Pi.single i (1 : ℝ)) := by nth_rw 1 [hy]
          _ = ∑ i : Fin n, y i * c' i := by
              simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, c']
          _ = c' ⬝ᵥ y := by simp only [dotProduct, mul_comm]
      simp only [h, dotProduct_add, hdot, c₀']; ring
    have hc'0 : c' i₀ ≠ 0 := by
      intro hcz
      have hc'ne : ∃ j : Fin n, c' j ≠ 0 := by
        by_contra! hzero
        apply hc
        ext k
        obtain ⟨y, hy⟩ := L.surjective (Pi.single k 1)
        have hcz' : c ⬝ᵥ L y = c' ⬝ᵥ y := by
          have h1 := hhL y
          simp only [h, dotProduct_add, c₀'] at h1
          linarith
        have hcy : c ⬝ᵥ L y = 0 := by
          rw [hcz']; simp [dotProduct, hzero]
        simpa [hy, dotProduct_single] using hcy
      obtain ⟨j, hj⟩ := hc'ne
      have hji0 : j ≠ i₀ := fun heq ↦ by subst heq; exact hj hcz
      have hbad : ∀ t : ℝ, 0 < -(t ^ 2) + δ * (-c₀' / c' j) ^ 2 + θ := fun t ↦ by
        let y : Fin n → ℝ := t • Pi.single i₀ 1 + (-c₀' / c' j) • Pi.single j 1
        have hhy : h (L y + xc) = 0 := by
          rw [hhL y]
          simp only [y, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
            hcz, mul_zero, zero_add]
          field_simp [hj]; ring
        have hf_pos := hpos_hyper (L y + xc) hhy
        have hs0 : (∑ i : Fin n, if (i : ℕ) < 1 then y i ^ 2 else 0) = t ^ 2 := by
          rw [sum_ite_lt_one hn]; simp [y, i₀, hji0.symm]
        have hs1_le : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then y i ^ 2 else 0) ≤
            (-c₀' / c' j) ^ 2 := by
          by_cases hjm : 1 ≤ (j : ℕ) ∧ (j : ℕ) < m'
          · have hsum_j : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then y i ^ 2 else 0) =
                (-c₀' / c' j) ^ 2 := by
              rw [Finset.sum_eq_single j]
              · simp [hjm, y, hji0]
              · intro k _ hkj
                split_ifs with hk
                · have hki0 : k ≠ i₀ := fun heq ↦ by
                    have := congrArg Fin.val heq; change (k : ℕ) = 0 at this; omega
                  simp [y, hki0, hkj]
                · rfl
              · intro hj'; exact absurd (Finset.mem_univ j) hj'
            exact hsum_j.le
          · have hsum_z : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then y i ^ 2 else 0) = 0 :=
              Finset.sum_eq_zero fun k _ ↦ by
                split_ifs with hk
                · have hki0 : k ≠ i₀ := fun heq ↦ by
                    have := congrArg Fin.val heq; change (k : ℕ) = 0 at this; omega
                  have hkj : k ≠ j := fun heq ↦ by subst heq; exact hjm hk
                  simp [y, hki0, hkj]
                · rfl
            rw [hsum_z]; positivity
        have hδ_nn : 0 ≤ δ := by rcases hδ with hd | hd <;> simp [hd]
        rw [hfL y, hs0] at hf_pos
        nlinarith [mul_le_mul_of_nonneg_left hs1_le hδ_nn]
      have hneg1 := quad_nonneg_of_forall_real
        (a₂ := -1) (a₁ := 0) (a₀ := δ * (-c₀' / c' j) ^ 2 + θ) fun t ↦ by
          have := (hbad t).le; linarith
      norm_num at hneg1
    have hθ_pos : 0 < θ := by
      let y₀ : Fin n → ℝ := (-c₀' / c' i₀) • Pi.single i₀ 1
      have hhy₀ : h (L y₀ + xc) = 0 := by
        rw [hhL y₀]
        simp only [y₀, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
        field_simp [hc'0]; ring
      have hf_pos := hpos_hyper (L y₀ + xc) hhy₀
      have hs0 : (∑ i : Fin n, if (i : ℕ) < 1 then y₀ i ^ 2 else 0) = (-c₀' / c' i₀) ^ 2 := by
        rw [sum_ite_lt_one hn]; simp [y₀, i₀]
      have hs1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then y₀ i ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          split_ifs with hi
          · have hii0 : i ≠ i₀ := fun heq ↦ by
              have := congrArg Fin.val heq; change (i : ℕ) = 0 at this; omega
            simp [y₀, hii0]
          · rfl
      rw [hfL y₀, hs0, hs1, mul_zero, add_zero] at hf_pos
      linarith [sq_nonneg (-c₀' / c' i₀)]
    let r := Real.sqrt θ
    have hr : 0 < r := Real.sqrt_pos.mpr hθ_pos
    have hrsq : r ^ 2 = θ := Real.sq_sqrt hθ_pos.le
    let S_lin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun z ↦ L (r • z)
        map_add' := fun z₁ z₂ ↦ by rw [smul_add, map_add]
        map_smul' := fun s z ↦ by rw [smul_comm, map_smul]; rfl
        invFun := fun z ↦ r⁻¹ • L.symm z
        left_inv := fun z ↦ by simp [inv_smul_smul₀ hr.ne']
        right_inv := fun z ↦ by simp [smul_inv_smul₀ hr.ne'] }
    let T' : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
      S_lin.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ xc)
    have hT'_apply (z : Fin n → ℝ) : T' z = L (r • z) + xc := by
      simp [T', S_lin, add_comm]
    have htail_c' : ∀ i : Fin n, m' ≤ (i : ℕ) → c' i = 0 := by
      intro i him'
      have hz := (range_eq_forall_ker_dotProduct_of_isSymm hA c).mp hc_range (L (Pi.single i 1))
      have hker : A *ᵥ L (Pi.single i 1) = 0 := by
        have hdot : ∀ u : Fin n → ℝ, u ⬝ᵥ A *ᵥ L (Pi.single i 1) = 0 := fun u ↦ by
          obtain ⟨v, rfl⟩ := L.surjective u
          have hsum := hL (v + Pi.single i 1)
          have hsub := hL (v - Pi.single i 1)
          change _ = -(∑ k : Fin n, if (k : ℕ) < 1 then
              (v k + (Pi.single i (1 : ℝ) : Fin n → ℝ) k) ^ 2 else 0) +
              ∑ k : Fin n, if 1 ≤ (k : ℕ) ∧ (k : ℕ) < m' then
                (v k + (Pi.single i (1 : ℝ) : Fin n → ℝ) k) ^ 2 else 0 at hsum
          change _ = -(∑ k : Fin n, if (k : ℕ) < 1 then
              (v k - (Pi.single i (1 : ℝ) : Fin n → ℝ) k) ^ 2 else 0) +
              ∑ k : Fin n, if 1 ≤ (k : ℕ) ∧ (k : ℕ) < m' then
                (v k - (Pi.single i (1 : ℝ) : Fin n → ℝ) k) ^ 2 else 0 at hsub
          simp only [map_add, map_sub, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add,
            add_dotProduct, dotProduct_sub, sub_dotProduct,
            dotProduct_mulVec_comm_symm' hA (L (Pi.single i 1)) (L v)] at hsum hsub
          have hii0 : i ≠ i₀ := fun heq ↦ by
            have := congrArg Fin.val heq; change (i : ℕ) = 0 at this; omega
          have h0diff : (∑ k : Fin n, if (k : ℕ) < 1 then
              (v k + (Pi.single i (1 : ℝ) : Fin n → ℝ) k) ^ 2 else 0) -
              (∑ k : Fin n, if (k : ℕ) < 1 then
                (v k - (Pi.single i (1 : ℝ) : Fin n → ℝ) k) ^ 2 else 0) = 0 := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_eq_zero fun k _ ↦ by
              split_ifs with hk
              · have hk0 : k = i₀ := Fin.ext (by change (k : ℕ) = 0; omega)
                subst hk0; simp [hii0.symm]
              · simp
          have h1diff : (∑ k : Fin n, if 1 ≤ (k : ℕ) ∧ (k : ℕ) < m' then
              (v k + (Pi.single i (1 : ℝ) : Fin n → ℝ) k) ^ 2 else 0) -
              (∑ k : Fin n, if 1 ≤ (k : ℕ) ∧ (k : ℕ) < m' then
                (v k - (Pi.single i (1 : ℝ) : Fin n → ℝ) k) ^ 2 else 0) = 0 := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_eq_zero fun k _ ↦ by
              split_ifs with hk
              · have hki : k ≠ i := fun heq ↦ by subst heq; omega
                simp [hki]
              · simp
          linarith
        ext k
        simpa [single_dotProduct] using hdot (Pi.single k 1)
      exact hz hker
    let d' : Fin n → ℝ := fun i ↦ r * c' i
    have hd'0 : d' i₀ ≠ 0 := mul_ne_zero hr.ne' hc'0
    rw [sepLQCond_iff]
    refine ⟨m', δ, θ, T', d', c₀', hn, hm1, hmn, hδ, hδ0, hθ_pos, hd'0, ?_, ?_, ?_⟩
    · intro z
      rw [hT'_apply z, hfL (r • z)]
      have hs0 : (∑ i : Fin n, if (i : ℕ) < 1 then (r * z i) ^ 2 else 0) =
          θ * ∑ i : Fin n, if (i : ℕ) < 1 then z i ^ 2 else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> [rw [mul_pow, hrsq]; simp]
      have hs1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then (r * z i) ^ 2 else 0) =
          θ * ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then z i ^ 2 else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> [rw [mul_pow, hrsq]; simp]
      simp only [Pi.smul_apply, smul_eq_mul, hs0, hs1, canonicalForm1_apply]
      ring
    · intro z
      rw [hT'_apply z, hhL (r • z)]
      have hdot_eq : c' ⬝ᵥ (r • z) = d' i₀ * z i₀ +
          δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then d' i * z i else 0) := by
        rw [dotProduct_smul, smul_eq_mul, Finset.mul_sum, dotProduct]
        have hi0_eq : r * (c' i₀ * z i₀) =
            ∑ i : Fin n, if i = i₀ then r * (c' i * z i) else 0 := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro b _ hbi; simp [hbi]
          · intro hi'; exact absurd (Finset.mem_univ i₀) hi'
        have hsum_single : d' i₀ * z i₀ =
            ∑ i : Fin n, if i = i₀ then r * (c' i * z i) else 0 := by
          rw [← hi0_eq]; dsimp [d']; ring
        rw [hsum_single, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hii0 : i = i₀
        · subst hii0; dsimp only [i₀]; simp
        · have hi1 : 1 ≤ (i : ℕ) := by
            by_contra! hlt; exact hii0 (Fin.ext (by change (i : ℕ) = 0; omega))
          by_cases him' : (i : ℕ) < m'
          · rcases hδ with hd | hd
            · have := hδ0 hd; omega
            · simp [hii0, hi1, him', d', hd]; ring
          · simp [hii0, him', htail_c' i (by omega)]
      rw [hdot_eq]
    · intro z
      let y' : Fin n → ℝ := Function.update z i₀ (-(δ * (∑ i : Fin n,
        if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then (d' i / d' i₀) * z i else 0) + c₀' / d' i₀))
      have hy'0 : h (T' y') = 0 := by
        have hT'_eq := hT'_apply y'
        have hdot_y' : h (T' y') = d' i₀ * y' i₀ +
            δ * (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then d' i * y' i else 0) + c₀' := by
          rw [hT'_eq, hhL (r • y')]
          have hi0_eq : d' i₀ * y' i₀ =
              ∑ i : Fin n, if i = i₀ then r * (c' i * y' i) else 0 := by
            rw [Finset.sum_eq_single i₀]
            · simp [d', mul_assoc]
            · intro b _ hbi; simp [hbi]
            · intro hi'; exact absurd (Finset.mem_univ i₀) hi'
          rw [dotProduct_smul, smul_eq_mul, dotProduct, Finset.mul_sum, hi0_eq, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hii0 : i = i₀
          · subst hii0; dsimp only [i₀]; simp
          · have hi1 : 1 ≤ (i : ℕ) := by
              by_contra! hlt; exact hii0 (Fin.ext (by change (i : ℕ) = 0; omega))
            by_cases him' : (i : ℕ) < m'
            · rcases hδ with hd | hd
              · have := hδ0 hd; omega
              · simp [hii0, hi1, him', d', hd]; ring
            · simp [hii0, him', htail_c' i (by omega)]
        have hs1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then d' i * y' i else 0) =
            (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then d' i * z i else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            split_ifs with hi
            · have hii0 : i ≠ i₀ := fun heq ↦ by
                have := congrArg Fin.val heq; change (i : ℕ) = 0 at this; omega
              simp [y', hii0]
            · rfl
        have hs2 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then
            (d' i / d' i₀) * z i else 0) =
            (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then d' i * z i else 0) / d' i₀ := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> [ring; simp]
        rw [hdot_y', hs1]; simp only [y', Function.update_self]; rw [hs2]
        field_simp [hd'0]; ring
      have hf_pos := hpos_hyper (T' y') hy'0
      have hf_y' : f (T' y') = θ * canonicalForm1 n 1 m' δ 1 y' := by
        rw [hT'_apply y', hfL (r • y')]
        have hs0 : (∑ i : Fin n, if (i : ℕ) < 1 then (r * y' i) ^ 2 else 0) =
            θ * ∑ i : Fin n, if (i : ℕ) < 1 then y' i ^ 2 else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> [rw [mul_pow, hrsq]; simp]
        have hs1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then (r * y' i) ^ 2 else 0) =
            θ * ∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then y' i ^ 2 else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> [rw [mul_pow, hrsq]; simp]
        simp only [Pi.smul_apply, smul_eq_mul, hs0, hs1, canonicalForm1_apply]; ring
      have hcan_pos : 0 < canonicalForm1 n 1 m' δ 1 y' := by
        rw [hf_y'] at hf_pos; exact pos_of_mul_pos_right hf_pos hθ_pos.le
      have hs0 : (∑ i : Fin n, if (i : ℕ) < 1 then y' i ^ 2 else 0) = y' i₀ ^ 2 :=
        sum_ite_lt_one hn (fun i ↦ y' i ^ 2)
      have hs1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then y' i ^ 2 else 0) =
          (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then z i ^ 2 else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by
          split_ifs with hi
          · have hii0 : i ≠ i₀ := fun heq ↦ by
              have := congrArg Fin.val heq; change (i : ℕ) = 0 at this; omega
            simp [y', hii0]
          · rfl
      have hy0_sq : y' i₀ ^ 2 = (δ * (∑ i : Fin n,
          if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m' then (d' i / d' i₀) * z i else 0) + c₀' / d' i₀) ^ 2 := by
        simp [y']; ring
      rw [canonicalForm1_apply, hs0, hs1, hy0_sq] at hcan_pos
      simpa [i₀] using hcan_pos

/-- Spectral and Schur-complement checkable criterion for linear-quadratic separation
(parametric in a nullspace matrix `V` of `\mathcal{N}(c^T)`): for an affine hyperplane `{h = 0}`
with `h x = c ⬝ᵥ x + c₀` (`c ≠ 0`) and nullspace matrix `V : Matrix (Fin n) (Fin m) ℝ` of `c^T`,
`{h = 0}` separates `{f = 0}` if and only if conditions `(a)–(c)` or `(a')–(c')` hold. -/
theorem separates_affine_iff_checkable_of_basis {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (a : Fin n → ℝ) (a₀ : ℝ) {c : Fin n → ℝ} (hc : c ≠ 0) (c₀ : ℝ)
    {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : Matrix.IsNullspaceMatrix (Matrix.replicateRow (Fin 1) c) V) :
    let f := Matrix.inhomogQuad A a a₀
    let h : (Fin n → ℝ) → ℝ := fun x ↦ c ⬝ᵥ x + c₀
    let x₀ : Fin n → ℝ := (-c₀ / (c ⬝ᵥ c)) • c
    let w : Fin m → ℝ := Vᵀ *ᵥ (A *ᵥ x₀ + a)
    let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
    Separates {x : Fin n → ℝ | f x = 0} h ↔
      (Fintype.card {i : Fin n // hAh.eigenvalues i < 0} = 1 ∧
          a ∈ Set.range A.mulVec ∧ c ∈ Set.range A.mulVec ∧
          0 ≤ Vᵀ * A * V ∧ w ∈ Set.range (Vᵀ * A * V).mulVec ∧
          0 < f x₀ - w ⬝ᵥ (Vᵀ * A * V).pinv *ᵥ w) ∨
        (Fintype.card {i : Fin n // 0 < hAh.eigenvalues i} = 1 ∧
          a ∈ Set.range A.mulVec ∧ c ∈ Set.range A.mulVec ∧
          Vᵀ * A * V ≤ 0 ∧ w ∈ Set.range (Vᵀ * A * V).mulVec ∧
          f x₀ - w ⬝ᵥ (Vᵀ * A * V).pinv *ᵥ w < 0) := by
  intro f h x₀ w hAh
  dsimp only [f, h]
  have hiff₁ := separation_LQ_condition_iff hA a a₀ c c₀
  dsimp only at hiff₁
  rw [hiff₁]
  refine or_congr (checkable_pos_branch_iff hA a a₀ hc c₀ hV) ?_
  have hneg_f : (-fun x ↦ Matrix.inhomogQuad A a a₀ x) = Matrix.inhomogQuad (-A) (-a) (-a₀) :=
    funext fun x ↦ (Matrix.inhomogQuad_neg A a a₀ x).symm
  have hiff₂ := checkable_pos_branch_iff hA.neg (-a) (-a₀) hc c₀ hV
  dsimp only at hiff₂
  rw [hneg_f, hiff₂]
  have heig_pos :
      Fintype.card {i : Fin n // (Matrix.isHermitian_iff_isSymm.mpr hA.neg).eigenvalues i < 0} =
        Fintype.card {i : Fin n // 0 < hAh.eigenvalues i} := by
    have h1 := sigNeg_eq_card_eigenvalues_neg hA.neg
    have h2 := sigPos_eq_card_eigenvalues_pos hA
    have hneg_form : (-A).toQuadraticForm' = -A.toQuadraticForm' := by
      ext x; simp [Matrix.toQuadraticForm'_apply]
    rw [hneg_form, _root_.sigNeg_neg] at h1
    linarith
  have ha_neg : (-a) ∈ Set.range (-A).mulVec ↔ a ∈ Set.range A.mulVec := by
    constructor
    · rintro ⟨x, hx⟩; rw [Matrix.neg_mulVec, neg_inj] at hx; exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩; exact ⟨x, by simp [Matrix.neg_mulVec, hx]⟩
  have hc_neg : c ∈ Set.range (-A).mulVec ↔ c ∈ Set.range A.mulVec := by
    constructor
    · rintro ⟨x, hx⟩; exact ⟨-x, by simpa [Matrix.neg_mulVec, Matrix.mulVec_neg] using hx⟩
    · rintro ⟨x, hx⟩; exact ⟨-x, by simp [Matrix.neg_mulVec, Matrix.mulVec_neg, hx]⟩
  have hmat_neg : Vᵀ * (-A) * V = -(Vᵀ * A * V) := by
    simp only [Matrix.mul_neg, Matrix.neg_mul]
  have hw_neg : Vᵀ *ᵥ ((-A) *ᵥ x₀ + -a) = -w := by
    dsimp [w]
    rw [Matrix.neg_mulVec, ← neg_add, Matrix.mulVec_neg]
  have hle_neg : (0 : Matrix (Fin m) (Fin m) ℝ) ≤ -(Vᵀ * A * V) ↔ Vᵀ * A * V ≤ 0 := neg_nonneg
  have hwr_neg : (-w) ∈ Set.range (-(Vᵀ * A * V)).mulVec ↔
      w ∈ Set.range (Vᵀ * A * V).mulVec := by
    constructor
    · rintro ⟨u, hu⟩; rw [Matrix.neg_mulVec, neg_inj] at hu; exact ⟨u, hu⟩
    · rintro ⟨u, hu⟩; exact ⟨u, by simp [Matrix.neg_mulVec, hu]⟩
  have hpinv_val :
      (-A).inhomogQuad (-a) (-a₀) x₀ - (-w) ⬝ᵥ (-(Vᵀ * A * V)).pinv *ᵥ (-w) =
        -(f x₀ - w ⬝ᵥ (Vᵀ * A * V).pinv *ᵥ w) := by
    rw [← hneg_f, Pi.neg_apply, pinv_neg_of_matrix, Matrix.mulVec_neg, Matrix.neg_mulVec,
      neg_neg, neg_dotProduct]
    change -f x₀ - -(w ⬝ᵥ (Vᵀ * A * V).pinv *ᵥ w) = -(f x₀ - w ⬝ᵥ (Vᵀ * A * V).pinv *ᵥ w)
    ring
  rw [heig_pos, ha_neg, hc_neg, hmat_neg, hw_neg, hle_neg, hwr_neg, hpinv_val]
  dsimp only [f]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ by constructor <;> intro <;> linarith

/-- Universal basis form of the spectral and Schur-complement criterion: an affine hyperplane
`{h = 0}` (`h x = c ⬝ᵥ x + c₀`) separates `{f = 0}` if and only if `c ≠ 0` and for every basis
matrix `V : Matrix (Fin n) (Fin (n - 1)) ℝ` of `\mathcal{N}(c^T)`, either `(a)–(c)` or
`(a')–(c')` holds. -/
theorem separates_affine_iff_checkable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (a : Fin n → ℝ) (a₀ : ℝ) (c : Fin n → ℝ) (c₀ : ℝ) :
    let f := Matrix.inhomogQuad A a a₀
    let h : (Fin n → ℝ) → ℝ := fun x ↦ c ⬝ᵥ x + c₀
    let x₀ : Fin n → ℝ := (-c₀ / (c ⬝ᵥ c)) • c
    let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
    Separates {x : Fin n → ℝ | f x = 0} h ↔
      c ≠ 0 ∧
      ∀ V : Matrix (Fin n) (Fin (n - 1)) ℝ,
        Matrix.IsNullspaceMatrix (Matrix.replicateRow (Fin 1) c) V →
        Function.Injective V.mulVec →
          let w : Fin (n - 1) → ℝ := Vᵀ *ᵥ (A *ᵥ x₀ + a)
          (Fintype.card {i : Fin n // hAh.eigenvalues i < 0} = 1 ∧
              a ∈ Set.range A.mulVec ∧ c ∈ Set.range A.mulVec ∧
              0 ≤ Vᵀ * A * V ∧ w ∈ Set.range (Vᵀ * A * V).mulVec ∧
              0 < f x₀ - w ⬝ᵥ (Vᵀ * A * V).pinv *ᵥ w) ∨
            (Fintype.card {i : Fin n // 0 < hAh.eigenvalues i} = 1 ∧
              a ∈ Set.range A.mulVec ∧ c ∈ Set.range A.mulVec ∧
              Vᵀ * A * V ≤ 0 ∧ w ∈ Set.range (Vᵀ * A * V).mulVec ∧
              f x₀ - w ⬝ᵥ (Vᵀ * A * V).pinv *ᵥ w < 0) := by
  intro f h x₀ hAh
  constructor
  · intro hsep
    have hc : c ≠ 0 := by
      intro hc0
      obtain ⟨⟨u, _, hupos⟩, ⟨v, _, hvneg⟩⟩ := hsep.twoSidedSlater
      simp only [h, hc0, zero_dotProduct, zero_add] at hupos hvneg
      linarith
    refine ⟨hc, fun V hV _ ↦ ?_⟩
    exact (separates_affine_iff_checkable_of_basis hA a a₀ hc c₀ hV).mp hsep
  · rintro ⟨hc, hforall⟩
    obtain ⟨V, hV, hVinj⟩ := exists_nullspaceBasis_of_ne_zero hc
    exact (separates_affine_iff_checkable_of_basis hA a a₀ hc c₀ hV).mpr (hforall V hV hVinj)

end CheckableCriteria

end Papers.arxiv_2012_10308
