module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, Victor M. Calo, "A boundary
   penalization technique to remove outliers from isogeometric analysis on tensor-product
   meshes", arXiv:2010.08159 (v1), https://arxiv.org/abs/2010.08159v1, DOI:
   https://doi.org/10.1016/j.cma.2021.113907. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_08159.DispersionDefs

/-!
# Analytical Eigenpairs of Banded Toeplitz Matrices with Boundary Reflection

This module proves Toeplitz structure, bandedness, symmetry, persymmetry, boundary block
disjointness, discrete sine (DST-I) and cosine (DCT-II) orthogonal diagonalizations, invertibility
and positive-definiteness criteria, eigenvector linear independence, closed-form generalized
eigenpair theorems, and bandwidth-overlap counterexamples from Section 5 of Quanling Deng and
Victor M. Calo, *"A boundary penalization technique to remove outliers from isogeometric analysis
on tensor-product meshes"* (`arXiv:2010.08159v1`).

## Main declarations

* `Papers.arxiv_2010_08159.dirichletBoundaryMatrix_eq_additive`,
  `Papers.arxiv_2010_08159.neumannBoundaryMatrix_eq_additive`: block-disjointness coincidence
  with additive boundary reflections, alongside Toeplitz, banded, symmetric, and persymmetric laws.
* `Papers.arxiv_2010_08159.dstOneMatrix_mul_bandedToeplitz_sub_dirichlet`,
  `Papers.arxiv_2010_08159.case1_analytical_eigenpairs_additive`,
  `Papers.arxiv_2010_08159.case1_analytical_eigenpairs`: DST-I diagonalization, invertibility,
  positive definiteness, linear independence, and Dirichlet generalized eigenpairs.
* `Papers.arxiv_2010_08159.dctTwoMatrix_transpose_mul_bandedToeplitz_add_neumann`,
  `Papers.arxiv_2010_08159.case2_analytical_eigenpairs_additive`,
  `Papers.arxiv_2010_08159.case2_analytical_eigenpairs`: DCT-II diagonalization, invertibility,
  positive definiteness, linear independence, and Neumann generalized eigenpairs.
* `Papers.arxiv_2010_08159.not_case1_eigenpair_literal_overlap`,
  `Papers.arxiv_2010_08159.not_case2_eigenpair_literal_overlap`: sharp overlap counterexamples.

## Source correspondence

* `or4IGArev.tex` (`arXiv:2010.08159v1`), Section 5: , , , ,
  , , , and line 434.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2010_08159/README.md` for notes on the omitted
bandwidth bounds in  and .
-/

public section

namespace Papers.arxiv_2010_08159

open scoped Matrix

/-! ### 1. Symmetry, Toeplitz, Bandedness, Persymmetry, and Block Disjointness -/

/-- Sum of two persymmetric matrices is persymmetric. -/
theorem IsPersymmetric.add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPersymmetric A) (hB : IsPersymmetric B) : IsPersymmetric (A + B) := by
  rw [isPersymmetric_iff] at hA hB ⊢; exact fun i k ↦ by simp [hA i k, hB i k]

/-- Difference of two persymmetric matrices is persymmetric. -/
theorem IsPersymmetric.sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPersymmetric A) (hB : IsPersymmetric B) : IsPersymmetric (A - B) := by
  rw [isPersymmetric_iff] at hA hB ⊢; exact fun i k ↦ by simp [hA i k, hB i k]

/-- Scalar multiple of a persymmetric matrix is persymmetric. -/
theorem IsPersymmetric.smul {n : ℕ} (c : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPersymmetric A) : IsPersymmetric (c • A) := by
  rw [isPersymmetric_iff] at hA ⊢; exact fun i k ↦ by simp [hA i k]

/-- Every `bandedToeplitz` matrix has constant diagonals (`Matrix.IsToeplitz`). -/
theorem isToeplitz_bandedToeplitz (n m : ℕ) (ξ : ℕ → ℝ) : (bandedToeplitz n m ξ).IsToeplitz :=
  bandedToeplitz_def n m ξ ▸ Matrix.isToeplitz_toeplitz n _

/-- `bandedToeplitz n m ξ` has lower and upper bandwidth $m$. -/
theorem isBanded_bandedToeplitz (n m : ℕ) (ξ : ℕ → ℝ) : (bandedToeplitz n m ξ).IsBanded m m := by
  rw [Matrix.isBanded_def]; intro i k _; rw [bandedToeplitz_apply]; split_ifs <;> [omega; rfl]

/-- `bandedToeplitz n m ξ` is symmetric. -/
theorem isSymm_bandedToeplitz (n m : ℕ) (ξ : ℕ → ℝ) : (bandedToeplitz n m ξ).IsSymm := by
  ext i k; rw [Matrix.transpose_apply, bandedToeplitz_apply, bandedToeplitz_apply,
    show ((i : ℤ) - (k : ℤ)).natAbs = ((k : ℤ) - (i : ℤ)).natAbs by omega]

/-- `bandedToeplitz n m ξ` is persymmetric across the anti-diagonal. -/
theorem isPersymmetric_bandedToeplitz (n m : ℕ) (ξ : ℕ → ℝ) :
    IsPersymmetric (bandedToeplitz n m ξ) := by
  rw [isPersymmetric_iff]; intro i k; rw [bandedToeplitz_apply, bandedToeplitz_apply,
    show ((Fin.rev i : Fin n) : ℤ) - (Fin.rev k : Fin n) = (k : ℤ) - i by simp [Fin.val_rev]]

/-- The literal Dirichlet boundary modification matrix `dirichletBoundaryMatrix` is symmetric. -/
theorem isSymm_dirichletBoundaryMatrix (n m : ℕ) (ξ : ℕ → ℝ) :
    (dirichletBoundaryMatrix n m ξ).IsSymm := by
  ext i k; rw [Matrix.transpose_apply, dirichletBoundaryMatrix_apply, dirichletBoundaryMatrix_apply,
    add_comm (n - k.1), add_comm k.1 i.1]

/-- The additive Dirichlet boundary reflection matrix `dirichletBoundaryAdditive` is symmetric. -/
theorem isSymm_dirichletBoundaryAdditive (n m : ℕ) (ξ : ℕ → ℝ) :
    (dirichletBoundaryAdditive n m ξ).IsSymm := by
  ext i k; rw [Matrix.transpose_apply, dirichletBoundaryAdditive_apply,
    dirichletBoundaryAdditive_apply, add_comm k.1 i.1, add_comm (n - k.1)]

/-- `dirichletBoundaryAdditive` is persymmetric for every dimension $n$ and bandwidth $m$. -/
theorem isPersymmetric_dirichletBoundaryAdditive (n m : ℕ) (ξ : ℕ → ℝ) :
    IsPersymmetric (dirichletBoundaryAdditive n m ξ) := by
  rw [isPersymmetric_iff]; intro i k; rw [dirichletBoundaryAdditive_apply,
    dirichletBoundaryAdditive_apply,
    show (Fin.rev k).1 + (Fin.rev i).1 + 2 = (n - i.1) + (n - k.1) by simp [Fin.val_rev]; omega,
    show (n - (Fin.rev k).1) + (n - (Fin.rev i).1) = i.1 + k.1 + 2 by simp [Fin.val_rev]; omega,
    add_comm]

/-- For $m \le n$, `dirichletBoundaryMatrix` has disjoint blocks and equals the additive form. -/
theorem dirichletBoundaryMatrix_eq_additive {n m : ℕ} (hmn : m ≤ n) (ξ : ℕ → ℝ) :
    dirichletBoundaryMatrix n m ξ = dirichletBoundaryAdditive n m ξ := by
  ext i k; rw [dirichletBoundaryMatrix_apply, dirichletBoundaryAdditive_apply]
  split_ifs <;> first | omega | simp

/-- For $m \le n$, `dirichletBoundaryMatrix n m ξ` is persymmetric. -/
theorem isPersymmetric_dirichletBoundaryMatrix {n m : ℕ} (hmn : m ≤ n) (ξ : ℕ → ℝ) :
    IsPersymmetric (dirichletBoundaryMatrix n m ξ) :=
  dirichletBoundaryMatrix_eq_additive hmn ξ ▸ isPersymmetric_dirichletBoundaryAdditive n m ξ

/-- The literal Neumann boundary modification matrix `neumannBoundaryMatrix` is symmetric. -/
theorem isSymm_neumannBoundaryMatrix (n m : ℕ) (ξ : ℕ → ℝ) :
    (neumannBoundaryMatrix n m ξ).IsSymm := by
  ext i k; rw [Matrix.transpose_apply, neumannBoundaryMatrix_apply, neumannBoundaryMatrix_apply,
    add_comm (n - 1 - k.1), add_comm k.1 i.1]

/-- The additive Neumann boundary reflection matrix `neumannBoundaryAdditive` is symmetric. -/
theorem isSymm_neumannBoundaryAdditive (n m : ℕ) (ξ : ℕ → ℝ) :
    (neumannBoundaryAdditive n m ξ).IsSymm := by
  ext i k; rw [Matrix.transpose_apply, neumannBoundaryAdditive_apply, neumannBoundaryAdditive_apply,
    add_comm k.1 i.1, add_comm (n - 1 - k.1)]

/-- `neumannBoundaryAdditive` is persymmetric for every dimension $n$ and bandwidth $m$. -/
theorem isPersymmetric_neumannBoundaryAdditive (n m : ℕ) (ξ : ℕ → ℝ) :
    IsPersymmetric (neumannBoundaryAdditive n m ξ) := by
  rw [isPersymmetric_iff]; intro i k; rw [neumannBoundaryAdditive_apply,
    neumannBoundaryAdditive_apply, show (Fin.rev k).1 + (Fin.rev i).1 + 1 =
      (n - 1 - i.1) + (n - 1 - k.1) + 1 by simp [Fin.val_rev]; omega,
    show (n - 1 - (Fin.rev k).1) + (n - 1 - (Fin.rev i).1) + 1 = i.1 + k.1 + 1 by
      simp [Fin.val_rev]; omega, add_comm]

/-- For $m < n$, `neumannBoundaryMatrix` has disjoint blocks and equals the additive form. -/
theorem neumannBoundaryMatrix_eq_additive {n m : ℕ} (hmn : m < n) (ξ : ℕ → ℝ) :
    neumannBoundaryMatrix n m ξ = neumannBoundaryAdditive n m ξ := by
  ext i k; rw [neumannBoundaryMatrix_apply, neumannBoundaryAdditive_apply]
  split_ifs <;> first | omega | simp

/-- For $m < n$, `neumannBoundaryMatrix n m ξ` is persymmetric. -/
theorem isPersymmetric_neumannBoundaryMatrix {n m : ℕ} (hmn : m < n) (ξ : ℕ → ℝ) :
    IsPersymmetric (neumannBoundaryMatrix n m ξ) :=
  neumannBoundaryMatrix_eq_additive hmn ξ ▸ isPersymmetric_neumannBoundaryAdditive n m ξ

/-! ### 2. Shared Orthogonal Diagonalization and Stencil-Decomposition Helpers -/

private theorem isUnit_diagonal_real_iff {n : ℕ} (d : Fin n → ℝ) :
    IsUnit (Matrix.diagonal d) ↔ ∀ j : Fin n, d j ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ j hdj ↦ ?_, fun hd ↦ ⟨⟨Matrix.diagonal d, Matrix.diagonal fun j ↦ (d j)⁻¹,
    ?_, ?_⟩, rfl⟩⟩
  · have hjj := congr_fun (congr_fun (hu ▸ u.mul_inv : Matrix.diagonal d * ↑u⁻¹ = 1) j) j
    rw [Matrix.diagonal_mul, Matrix.one_apply_eq, hdj, zero_mul] at hjj; exact zero_ne_one hjj
  · rw [Matrix.diagonal_mul_diagonal, show (fun j ↦ d j * (d j)⁻¹) = fun _ ↦ 1 from
      funext fun j ↦ mul_inv_cancel₀ (hd j), Matrix.diagonal_one]
  · rw [Matrix.diagonal_mul_diagonal, show (fun j ↦ (d j)⁻¹ * d j) = fun _ ↦ 1 from
      funext fun j ↦ inv_mul_cancel₀ (hd j), Matrix.diagonal_one]

section OrthogonalHelpers
variable {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}

private theorem eq_orthogonal_mul_diagonal
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) (hMQ : M * Q = Q * Matrix.diagonal d) :
    Qᵀ * M * Q = Matrix.diagonal d ∧ M = Q * Matrix.diagonal d * Qᵀ := by
  have hdiag : Qᵀ * M * Q = Matrix.diagonal d := by
    rw [Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
  refine ⟨hdiag, by calc M = (Q * Qᵀ) * M * (Q * Qᵀ) := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Qᵀ * M * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * Matrix.diagonal d * Qᵀ := by rw [hdiag]⟩

private theorem isUnit_iff_of_mul_orthogonal_eq
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) (hMQ : M * Q = Q * Matrix.diagonal d) :
    IsUnit M ↔ ∀ j : Fin n, d j ≠ 0 := by
  obtain ⟨hdiag, hrec⟩ := eq_orthogonal_mul_diagonal hQtQ hQQt hMQ
  have hUQ : IsUnit Q := ⟨⟨Q, Qᵀ, hQQt, hQtQ⟩, rfl⟩
  have hUQt : IsUnit Qᵀ := ⟨⟨Qᵀ, Q, hQtQ, hQQt⟩, rfl⟩
  rw [← isUnit_diagonal_real_iff]
  exact ⟨fun hUM ↦ hdiag ▸ (hUQt.mul hUM).mul hUQ, fun hUd ↦ hrec ▸ (hUQ.mul hUd).mul hUQt⟩

private theorem posDef_iff_of_mul_orthogonal_eq
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) (hMQ : M * Q = Q * Matrix.diagonal d) :
    M.PosDef ↔ ∀ j : Fin n, 0 < d j := by
  obtain ⟨hdiag, hrec⟩ := eq_orthogonal_mul_diagonal hQtQ hQQt hMQ
  refine ⟨fun hM j ↦ ?_, fun hd ↦ ?_⟩
  · have hinjQ : Function.Injective Q.mulVec := fun x y hxy ↦ by
      simpa only [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec] using congr_arg Qᵀ.mulVec hxy
    have hpd : (Matrix.diagonal d).PosDef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hdiag] using
        hM.conjTranspose_mul_mul_same hinjQ
    simpa [Finsupp.sum_single_index] using hpd.2 (x := Finsupp.single j 1) (by simp)
  · have hinjQt : Function.Injective Qᵀ.mulVec := fun x y hxy ↦ by
      simpa only [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec] using congr_arg Q.mulVec hxy
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, ← hrec] using
      (Matrix.PosDef.diagonal hd).conjTranspose_mul_mul_same hinjQt

end OrthogonalHelpers

private theorem linearIndependent_smul_orthogonal {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (u : Fin n → Fin n → ℝ) (hself : ∀ k, dotProduct (u k) (u k) ≠ 0)
    (horth : ∀ {j k}, j ≠ k → dotProduct (u j) (u k) = 0) :
    LinearIndependent ℝ (fun j : Fin n ↦ c • u j) := by
  rw [Fintype.linearIndependent_iff]; intro a ha k
  have hdot : dotProduct (∑ j : Fin n, a j • (c • u j)) (u k) = 0 := by rw [ha, zero_dotProduct]
  simp only [smul_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul] at hdot
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [horth hjk, mul_zero])
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)] at hdot
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_right (hself k))).resolve_right hc

private theorem generalizedEigenpair_of_stencil {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℝ}
    {m : ℕ} {μ ν : ℕ → ℝ} {θ c : ℝ} {u : Fin n → ℝ} (hc : c ≠ 0) (hu : u ≠ 0)
    (hA : A *ᵥ u = stencilCosSum m μ θ • u) (hB : B *ᵥ u = stencilCosSum m ν θ • u)
    (hν : stencilCosSum m ν θ ≠ 0) :
    FiniteElement.IsGeneralizedEigenpair B A
      (stencilCosSum m μ θ / stencilCosSum m ν θ) (c • u) := by
  rw [FiniteElement.isGeneralizedEigenpair_iff]; refine ⟨smul_ne_zero hc hu, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hA, hB, smul_smul, smul_smul, smul_smul]
  congr 1; field_simp

private theorem not_eigenpair_of_row0 {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} {v : Fin n → ℝ} (h : (A *ᵥ v) 0 ≠ lam * v 0) :
    ¬ FiniteElement.IsGeneralizedEigenpair 1 A lam v := by
  rw [FiniteElement.isGeneralizedEigenpair_iff]; rintro ⟨_, heig⟩
  exact h (by simpa [Matrix.one_mulVec] using congr_fun heig 0)

private theorem sum_boole_eq {n : ℕ} {p : Fin n → Prop} [DecidablePred p] {f : Fin n → ℝ}
    {m : ℕ} (hm : m < n) (hp : ∀ k : Fin n, p k ↔ k.1 = m) :
    (∑ k : Fin n, (if p k then (1 : ℝ) else 0) * f k) = f ⟨m, hm⟩ :=
  (Finset.sum_eq_single ⟨m, hm⟩ (fun k _ hk ↦ by simp [(hp k).not.mpr (Fin.val_ne_of_ne hk)])
    (fun h ↦ (h (Finset.mem_univ _)).elim)).trans (by simp [(hp ⟨m, hm⟩).mpr rfl])

private theorem sum_boole_zero {n : ℕ} {p : Fin n → Prop} [DecidablePred p] {f : Fin n → ℝ}
    (hp : ∀ k : Fin n, ¬ p k) : (∑ k : Fin n, (if p k then (1 : ℝ) else 0) * f k) = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by simp [hp k]

private theorem finset_sum_range_indicator (m d : ℕ) (ξ : ℕ → ℝ) :
    (if d ≤ m then ξ d else 0) =
      ∑ l ∈ Finset.range (m + 1), ξ l * (if d = l then (1 : ℝ) else 0) := by
  simp [Finset.mem_range]

private theorem boundary_stencil_mulVec {n : ℕ} (m : ℕ) (ξ : ℕ → ℝ) (θ sgn : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (L R : Fin n → Fin n → ℕ) (v : Fin n → ℝ)
    (hM : ∀ i k, M i k = bandedToeplitz n m ξ i k +
      sgn * ((if L i k ≤ m then ξ (L i k) else 0) + (if R i k ≤ m then ξ (R i k) else 0)))
    (hL0 : ∀ i k, L i k ≠ 0) (hR0 : ∀ i k, R i k ≠ 0)
    (hpos : ∀ l, 1 ≤ l → l ≤ m → ∀ i : Fin n,
      ((∑ k : Fin n, (if k.1 = i.1 + l then (1 : ℝ) else 0) * v k) +
          sgn * (∑ k : Fin n, (if R i k = l then (1 : ℝ) else 0) * v k)) +
        ((∑ k : Fin n, (if k.1 + l = i.1 then (1 : ℝ) else 0) * v k) +
          sgn * (∑ k : Fin n, (if L i k = l then (1 : ℝ) else 0) * v k)) =
      2 * Real.cos ((l : ℝ) * θ) * v i) : M *ᵥ v = stencilCosSum m ξ θ • v := by
  let B : ℕ → Matrix (Fin n) (Fin n) ℝ := fun l ↦ Matrix.of fun i k ↦
    (if ((k : ℤ) - (i : ℤ)).natAbs = l then (1 : ℝ) else 0) +
      sgn * ((if L i k = l then (1 : ℝ) else 0) + (if R i k = l then (1 : ℝ) else 0))
  have hMeq : M = ∑ l ∈ Finset.range (m + 1), ξ l • B l := by
    ext i k; rw [hM i k, Matrix.sum_apply, bandedToeplitz_apply,
      finset_sum_range_indicator m ((k : ℤ) - (i : ℤ)).natAbs ξ,
      finset_sum_range_indicator m (L i k) ξ, finset_sum_range_indicator m (R i k) ξ]
    simp only [Matrix.smul_apply, B, Matrix.of_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h0 : B 0 *ᵥ v = v := by
    ext i; rw [Matrix.mulVec, dotProduct]
    refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)).trans
      (by simp [B, hL0 i i, hR0 i i])
    have := Fin.val_ne_of_ne hki; simp [B, show (k : ℤ) - (i : ℤ) ≠ 0 by omega, hL0 i k, hR0 i k]
  rw [hMeq, Matrix.sum_mulVec, stencilCosSum_def, Finset.range_eq_Ico,
    show Finset.Ico 0 (m + 1) = insert 0 (Finset.Icc 1 m) by ext l; simp; omega,
    Finset.sum_insert (by simp), Matrix.smul_mulVec, h0, add_smul, mul_smul, Finset.sum_smul]
  congr 2; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨hl1, hlm⟩ := Finset.mem_Icc.mp hl
  have hBl : B l *ᵥ v = (2 * Real.cos ((l : ℝ) * θ)) • v := by
    ext i; rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hpos l hl1 hlm i]
    have hsplit : ∀ k : Fin n, (if ((k : ℤ) - (i : ℤ)).natAbs = l then (1 : ℝ) else 0) =
        (if k.1 = i.1 + l then 1 else 0) + (if k.1 + l = i.1 then 1 else 0) := fun k ↦ by
      split_ifs <;> first | omega | ring
    simp only [B, Matrix.of_apply, hsplit]
    simp_rw [mul_add, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [Matrix.smul_mulVec, hBl, smul_smul, smul_smul]; congr 1; ring

private theorem mul_col_scale_eq_diagonal {n : ℕ} (M Q : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → Fin n → ℝ) (s d : Fin n → ℝ) (hQ : ∀ k j, Q k j = s j * u j k)
    (hMu : ∀ j, M *ᵥ u j = d j • u j) : M * Q = Q * Matrix.diagonal d := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal]
  have hlhs : (∑ k : Fin n, M i k * Q k j) = s j * (M *ᵥ u j) i := by
    simp only [hQ, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hMu j, Pi.smul_apply, smul_eq_mul, hQ]; ring

/-! ### 3. Case 1: Analytical Eigenpairs for Banded Toeplitz Minus Dirichlet Matrix -/

private noncomputable def sinModeExt (n : ℕ) (j : Fin n) (r : ℤ) : ℝ :=
  Real.sin ((r : ℝ) * (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)))

private theorem sinModeExt_nat (n : ℕ) (j k : Fin n) :
    Matrix.discreteSineMode n j k = sinModeExt n j ((k.1 : ℤ) + 1) := by
  rw [Matrix.discreteSineMode_apply, sinModeExt]; congr 1; push_cast; ring

private theorem sinModeExt_mul_span (n : ℕ) (j : Fin n) (c : ℤ) :
    sinModeExt n j (c * ((n : ℤ) + 1)) = 0 := by
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [sinModeExt, show ((c * ((n : ℤ) + 1) : ℤ) : ℝ) * (((j.1 + 1 : ℕ) : ℝ) * Real.pi /
      ((n : ℝ) + 1)) = ((c * ((j.1 : ℤ) + 1) : ℤ) : ℝ) * Real.pi by push_cast; field_simp,
    Real.sin_int_mul_pi]

private theorem sinModeExt_reflect (n : ℕ) (j : Fin n) (r : ℤ) :
    sinModeExt n j (2 * ((n : ℤ) + 1) - r) = -sinModeExt n j r := by
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  let θ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)
  rw [sinModeExt, sinModeExt, show ((2 * ((n : ℤ) + 1) - r : ℤ) : ℝ) * θ =
      ((j.1 + 1 : ℤ) : ℝ) * (2 * Real.pi) - (r : ℝ) * θ by dsimp [θ]; push_cast; field_simp,
    Real.sin_sub, Real.cos_int_mul_two_pi, show ((j.1 + 1 : ℤ) : ℝ) * (2 * Real.pi) =
      ((2 * (j.1 + 1) : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]; dsimp [θ]; ring

private theorem dirichlet_half_pos {n l : ℕ} (hln : l ≤ n + 2) (i j : Fin n) :
    (∑ k : Fin n, (if k.1 = i.1 + l then (1 : ℝ) else 0) * Matrix.discreteSineMode n j k) -
      (∑ k : Fin n, (if (n - i.1) + (n - k.1) = l then (1 : ℝ) else 0) *
        Matrix.discreteSineMode n j k) = sinModeExt n j ((i.1 : ℤ) + 1 + (l : ℤ)) := by
  by_cases hlt : i.1 + l < n
  · rw [congr_arg₂ (· - ·) (sum_boole_eq hlt fun _ ↦ Iff.rfl) (sum_boole_zero fun _ ↦ by omega),
      sub_zero, sinModeExt_nat]; exact congr_arg (sinModeExt n j) (by dsimp; omega)
  · by_cases heq : i.1 + l = n
    · rw [congr_arg₂ (· - ·) (sum_boole_zero fun _ ↦ by omega) (sum_boole_zero fun _ ↦ by omega),
        sub_zero, show (i.1 : ℤ) + 1 + (l : ℤ) = 1 * ((n : ℤ) + 1) by omega, sinModeExt_mul_span]
    · by_cases hle2 : i.1 + l ≤ 2 * n
      · rw [congr_arg₂ (· - ·) (sum_boole_zero fun _ ↦ by omega)
          (sum_boole_eq (m := 2 * n - (i.1 + l)) (by omega) fun _ ↦ by omega), zero_sub,
          sinModeExt_nat, show (((2 * n - (i.1 + l) : ℕ) : ℤ) + 1) =
            2 * ((n : ℤ) + 1) - ((i.1 : ℤ) + 1 + (l : ℤ)) by omega, sinModeExt_reflect, neg_neg]
      · rw [congr_arg₂ (· - ·) (sum_boole_zero fun _ ↦ by omega) (sum_boole_zero fun _ ↦ by omega),
          sub_zero, show (i.1 : ℤ) + 1 + (l : ℤ) = 2 * ((n : ℤ) + 1) by omega, sinModeExt_mul_span]

private theorem dirichlet_half_neg {n l : ℕ} (hln : l ≤ n + 2) (i j : Fin n) :
    (∑ k : Fin n, (if k.1 + l = i.1 then (1 : ℝ) else 0) * Matrix.discreteSineMode n j k) -
      (∑ k : Fin n, (if i.1 + k.1 + 2 = l then (1 : ℝ) else 0) *
        Matrix.discreteSineMode n j k) = sinModeExt n j ((i.1 : ℤ) + 1 - (l : ℤ)) := by
  by_cases hle : l ≤ i.1
  · rw [congr_arg₂ (· - ·) (sum_boole_eq (m := i.1 - l) (by omega) fun _ ↦ by omega)
      (sum_boole_zero fun _ ↦ by omega), sub_zero, sinModeExt_nat]
    exact congr_arg (sinModeExt n j) (by dsimp; omega)
  · by_cases heq1 : l = i.1 + 1
    · rw [congr_arg₂ (· - ·) (sum_boole_zero fun _ ↦ by omega) (sum_boole_zero fun _ ↦ by omega),
        sub_zero, show (i.1 : ℤ) + 1 - (l : ℤ) = 0 * ((n : ℤ) + 1) by omega, sinModeExt_mul_span]
    · by_cases hle2 : l ≤ i.1 + n + 1
      · rw [congr_arg₂ (· - ·) (sum_boole_zero fun _ ↦ by omega)
          (sum_boole_eq (m := l - i.1 - 2) (by omega) fun _ ↦ by omega), zero_sub, sinModeExt_nat,
          show (((l - i.1 - 2 : ℕ) : ℤ) + 1) = -((i.1 : ℤ) + 1 - (l : ℤ)) by omega,
          sinModeExt, sinModeExt, Int.cast_neg, neg_mul, Real.sin_neg, neg_neg]
      · rw [congr_arg₂ (· - ·) (sum_boole_zero fun _ ↦ by omega) (sum_boole_zero fun _ ↦ by omega),
          sub_zero, show (i.1 : ℤ) + 1 - (l : ℤ) = (-1) * ((n : ℤ) + 1) by omega,
          sinModeExt_mul_span]

/-- Discrete sine modes `Matrix.discreteSineMode n j` are exact eigenvectors of
`bandedToeplitz n m ξ - dirichletBoundaryAdditive n m ξ` whenever $m \le n + 2$. -/
theorem mulVec_bandedToeplitz_sub_dirichlet_discreteSineMode {n m : ℕ} (hmn : m ≤ n + 2)
    (ξ : ℕ → ℝ) (j : Fin n) :
    (bandedToeplitz n m ξ - dirichletBoundaryAdditive n m ξ) *ᵥ Matrix.discreteSineMode n j =
      stencilCosSum m ξ (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) •
        Matrix.discreteSineMode n j := by
  refine boundary_stencil_mulVec m ξ _ (-1) _ (fun i k ↦ i.1 + k.1 + 2)
    (fun i k ↦ (n - i.1) + (n - k.1)) _
    (fun i k ↦ by rw [Matrix.sub_apply, dirichletBoundaryAdditive_apply]; ring)
    (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) fun l _ hlm i ↦ ?_
  let θ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)
  have htrig : sinModeExt n j ((i.1 : ℤ) + 1 + (l : ℤ)) +
      sinModeExt n j ((i.1 : ℤ) + 1 - (l : ℤ)) =
      2 * Real.cos ((l : ℝ) * θ) * Matrix.discreteSineMode n j i := by
    rw [sinModeExt_nat]; simp only [sinModeExt]
    rw [show (((i.1 : ℤ) + 1 + (l : ℤ) : ℤ) : ℝ) * θ =
          (((i.1 : ℤ) + 1 : ℤ) : ℝ) * θ + (l : ℝ) * θ by push_cast; ring,
      show (((i.1 : ℤ) + 1 - (l : ℤ) : ℤ) : ℝ) * θ =
          (((i.1 : ℤ) + 1 : ℤ) : ℝ) * θ - (l : ℝ) * θ by push_cast; ring,
      Real.sin_add, Real.sin_sub]; dsimp [θ]; ring
  linarith [dirichlet_half_pos (by omega : l ≤ n + 2) i j,
    dirichlet_half_neg (by omega : l ≤ n + 2) i j]

private theorem bandedToeplitz_sub_dirichlet_mul_dstOneMatrix {n m : ℕ} (hmn : m ≤ n + 2)
    (ξ : ℕ → ℝ) :
    (bandedToeplitz n m ξ - dirichletBoundaryAdditive n m ξ) * Matrix.dstOneMatrix n =
      Matrix.dstOneMatrix n * Matrix.diagonal (fun j : Fin n ↦
        stencilCosSum m ξ (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))) :=
  mul_col_scale_eq_diagonal _ _ (Matrix.discreteSineMode n) _ _
    (fun k j ↦ Matrix.dstOneMatrix_apply n k j)
    (mulVec_bandedToeplitz_sub_dirichlet_discreteSineMode hmn ξ)

private theorem dstOne_transpose_mul_self (n : ℕ) :
    (Matrix.dstOneMatrix n)ᵀ * Matrix.dstOneMatrix n = 1 ∧
      Matrix.dstOneMatrix n * (Matrix.dstOneMatrix n)ᵀ = 1 := by
  rw [(Matrix.isSymm_dstOneMatrix n).eq, Matrix.dstOneMatrix_mul_self]; exact ⟨rfl, rfl⟩

/-- Simultaneous DST-I diagonalization of `bandedToeplitz n m ξ - dirichletBoundaryAdditive n m ξ`
for $m \le n + 2$. -/
theorem dstOneMatrix_mul_bandedToeplitz_sub_dirichlet {n m : ℕ} (hmn : m ≤ n + 2) (ξ : ℕ → ℝ) :
    Matrix.dstOneMatrix n * (bandedToeplitz n m ξ - dirichletBoundaryAdditive n m ξ) *
        Matrix.dstOneMatrix n = Matrix.diagonal (fun j : Fin n ↦
          stencilCosSum m ξ (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))) := by
  simpa only [(Matrix.isSymm_dstOneMatrix n).eq] using
    (eq_orthogonal_mul_diagonal (dstOne_transpose_mul_self n).1 (dstOne_transpose_mul_self n).2
      (bandedToeplitz_sub_dirichlet_mul_dstOneMatrix hmn ξ)).1

/-- Invertibility of `bandedToeplitz n m ν - dirichletBoundaryAdditive n m ν` via its cosine
stencil symbol ($m \le n + 2$). -/
theorem isUnit_bandedToeplitz_sub_dirichlet_iff {n m : ℕ} (hmn : m ≤ n + 2) (ν : ℕ → ℝ) :
    IsUnit (bandedToeplitz n m ν - dirichletBoundaryAdditive n m ν) ↔
      ∀ j : Fin n, stencilCosSum m ν (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) ≠ 0 :=
  isUnit_iff_of_mul_orthogonal_eq (dstOne_transpose_mul_self n).1 (dstOne_transpose_mul_self n).2
    (bandedToeplitz_sub_dirichlet_mul_dstOneMatrix hmn ν)

/-- Positive-definiteness of `bandedToeplitz n m ν - dirichletBoundaryAdditive n m ν` via its
cosine stencil symbol ($m \le n + 2$). -/
theorem posDef_bandedToeplitz_sub_dirichlet_iff {n m : ℕ} (hmn : m ≤ n + 2) (ν : ℕ → ℝ) :
    (bandedToeplitz n m ν - dirichletBoundaryAdditive n m ν).PosDef ↔
      ∀ j : Fin n, 0 < stencilCosSum m ν (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) :=
  posDef_iff_of_mul_orthogonal_eq (dstOne_transpose_mul_self n).1 (dstOne_transpose_mul_self n).2
    (bandedToeplitz_sub_dirichlet_mul_dstOneMatrix hmn ν)

/-- For $c \ne 0$, the $n$ Dirichlet mode vectors `case1Eigenvector n c j` are linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_case1Eigenvector (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℝ (fun j : Fin n ↦ case1Eigenvector n c j) := by
  simp_rw [case1Eigenvector_def]
  exact linearIndependent_smul_orthogonal hc _
    (fun k ↦ by rw [Matrix.dotProduct_discreteSineMode_self]; positivity)
    Matrix.dotProduct_discreteSineMode_eq_zero

/-- Analytical generalized eigenpairs for $G^{(\mu)} - H^{(\mu)}_{\mathrm{add}}$ and
$G^{(\nu)} - H^{(\nu)}_{\mathrm{add}}$ when $m \le n + 2$. -/
theorem case1_analytical_eigenpairs_additive {n m : ℕ} (hmn : m ≤ n + 2) {μ ν : ℕ → ℝ}
    (hB : IsUnit (bandedToeplitz n m ν - dirichletBoundaryAdditive n m ν)) {c : ℝ} (hc : c ≠ 0)
    (j : Fin n) : FiniteElement.IsGeneralizedEigenpair
      (bandedToeplitz n m ν - dirichletBoundaryAdditive n m ν)
      (bandedToeplitz n m μ - dirichletBoundaryAdditive n m μ)
      (case1Eigenvalue n m μ ν j) (case1Eigenvector n c j) :=
  case1Eigenvalue_def n m μ ν j ▸ case1Eigenvector_def n c j ▸
    generalizedEigenpair_of_stencil hc (Matrix.discreteSineMode_ne_zero n j)
      (mulVec_bandedToeplitz_sub_dirichlet_discreteSineMode hmn μ j)
      (mulVec_bandedToeplitz_sub_dirichlet_discreteSineMode hmn ν j)
      ((isUnit_bandedToeplitz_sub_dirichlet_iff hmn ν).mp hB j)

/-- Analytical generalized eigenpairs for $G^{(\mu)} - H^{(\mu)}$ and $G^{(\nu)} - H^{(\nu)}$
with the literal Dirichlet boundary matrix when $m \le n$. -/
theorem case1_analytical_eigenpairs {n m : ℕ} (hmn : m ≤ n) {μ ν : ℕ → ℝ}
    (hB : IsUnit (bandedToeplitz n m ν - dirichletBoundaryMatrix n m ν)) {c : ℝ} (hc : c ≠ 0)
    (j : Fin n) : FiniteElement.IsGeneralizedEigenpair
      (bandedToeplitz n m ν - dirichletBoundaryMatrix n m ν)
      (bandedToeplitz n m μ - dirichletBoundaryMatrix n m μ)
      (case1Eigenvalue n m μ ν j) (case1Eigenvector n c j) := by
  rw [dirichletBoundaryMatrix_eq_additive hmn] at hB ⊢; rw [dirichletBoundaryMatrix_eq_additive hmn]
  exact case1_analytical_eigenpairs_additive (by omega) hB hc j

/-- Counterexample showing literal Dirichlet overlap at $n = 2, m = 3$ breaks the sine formula. -/
theorem not_case1_eigenpair_literal_overlap :
    let μ : ℕ → ℝ := fun k ↦ if k = 3 then 1 else 0
    let ν : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let B := bandedToeplitz 2 3 ν - dirichletBoundaryMatrix 2 3 ν
    let A := bandedToeplitz 2 3 μ - dirichletBoundaryMatrix 2 3 μ
    2 ≤ (3 : ℕ) ∧ IsUnit B ∧ (1 : ℝ) ≠ 0 ∧ ¬ FiniteElement.IsGeneralizedEigenpair B A
        (case1Eigenvalue 2 3 μ ν 0) (case1Eigenvector 2 1 0) := by
  intro μ ν B A
  have hB1 : B = 1 := by ext i k; fin_cases i <;> fin_cases k <;> simp [B, ν]
  refine ⟨by omega, hB1 ▸ isUnit_one, one_ne_zero, hB1 ▸ not_eigenpair_of_row0 fun h0 ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.sub_apply,
    bandedToeplitz_apply, dirichletBoundaryMatrix_apply, case1Eigenvector_apply,
    case1Eigenvalue_def, stencilCosSum_def, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
    Fin.val_zero, Fin.val_one, μ, ν] at h0
  norm_num [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three, show 3 * (Real.pi / 3) = Real.pi by ring, Real.cos_pi] at h0

/-- Counterexample showing additive Dirichlet overlap at $n = 1, m = 4$ breaks the sine formula. -/
theorem not_case1_eigenpair_additive_overlap :
    let μ : ℕ → ℝ := fun k ↦ if k = 4 then 1 else 0
    let ν : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let B := bandedToeplitz 1 4 ν - dirichletBoundaryAdditive 1 4 ν
    let A := bandedToeplitz 1 4 μ - dirichletBoundaryAdditive 1 4 μ
    IsUnit B ∧ ¬ FiniteElement.IsGeneralizedEigenpair B A
        (case1Eigenvalue 1 4 μ ν 0) (case1Eigenvector 1 1 0) := by
  intro μ ν B A
  have hB1 : B = 1 := by ext i k; fin_cases i; fin_cases k; simp [B, ν]
  have hA0 : A = 0 := by ext i k; fin_cases i; fin_cases k; simp [A, μ]
  refine ⟨hB1 ▸ isUnit_one, hB1 ▸ hA0 ▸ not_eigenpair_of_row0 fun h0 ↦ ?_⟩
  simp only [Matrix.zero_mulVec, Pi.zero_apply, case1Eigenvector_apply, case1Eigenvalue_def,
    stencilCosSum_def, show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide, Fin.val_zero,
    μ, ν] at h0
  norm_num [show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_two_pi] at h0

/-! ### 4. Case 2: Analytical Eigenpairs for Banded Toeplitz Plus Neumann Matrix -/

private noncomputable def cosModeExt (n : ℕ) (j : Fin n) (r : ℤ) : ℝ :=
  Real.cos (((2 * (r : ℝ) + 1) * (j.1 : ℝ) * Real.pi) / (2 * (n : ℝ)))

private theorem cosModeExt_reflect_left (n : ℕ) (j : Fin n) (r : ℤ) :
    cosModeExt n j (-1 - r) = cosModeExt n j r := by
  rw [cosModeExt, cosModeExt, show ((2 * ((-1 - r : ℤ) : ℝ) + 1) * (j.1 : ℝ) * Real.pi) /
      (2 * (n : ℝ)) = -(((2 * (r : ℝ) + 1) * (j.1 : ℝ) * Real.pi) / (2 * (n : ℝ))) by
    push_cast; ring, Real.cos_neg]

private theorem cosModeExt_reflect_right {n : ℕ} (hn : 0 < n) (j : Fin n) (r : ℤ) :
    cosModeExt n j (2 * (n : ℤ) - 1 - r) = cosModeExt n j r := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [cosModeExt, cosModeExt, show ((2 * ((2 * (n : ℤ) - 1 - r : ℤ) : ℝ) + 1) * (j.1 : ℝ) *
      Real.pi) / (2 * (n : ℝ)) = ((j.1 : ℤ) : ℝ) * (2 * Real.pi) - ((2 * (r : ℝ) + 1) * (j.1 : ℝ) *
      Real.pi) / (2 * (n : ℝ)) by push_cast; field_simp; ring,
    Real.cos_sub, Real.cos_int_mul_two_pi, show ((j.1 : ℤ) : ℝ) * (2 * Real.pi) =
      ((2 * (j.1 : ℤ) : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]; ring

private theorem neumann_half_pos {n l : ℕ} (hln : l ≤ n) (i j : Fin n) :
    (∑ k : Fin n, (if k.1 = i.1 + l then (1 : ℝ) else 0) * Matrix.discreteCosineMode n j k) +
      (∑ k : Fin n, (if (n - 1 - i.1) + (n - 1 - k.1) + 1 = l then (1 : ℝ) else 0) *
        Matrix.discreteCosineMode n j k) = cosModeExt n j ((i.1 : ℤ) + (l : ℤ)) := by
  by_cases hlt : i.1 + l < n
  · rw [congr_arg₂ (· + ·) (sum_boole_eq hlt fun _ ↦ Iff.rfl) (sum_boole_zero fun _ ↦ by omega),
      add_zero, Matrix.discreteCosineMode_apply]; simp [cosModeExt]
  · rw [congr_arg₂ (· + ·) (sum_boole_zero fun _ ↦ by omega)
      (sum_boole_eq (m := 2 * n - 1 - (i.1 + l)) (by omega) fun _ ↦ by omega),
      zero_add, Matrix.discreteCosineMode_apply]
    change cosModeExt n j ((2 * n - 1 - (i.1 + l) : ℕ) : ℤ) = _
    rw [show ((2 * n - 1 - (i.1 + l) : ℕ) : ℤ) = 2 * (n : ℤ) - 1 - ((i.1 : ℤ) + (l : ℤ)) by omega,
      cosModeExt_reflect_right (Nat.zero_lt_of_lt i.isLt)]

private theorem neumann_half_neg {n l : ℕ} (hln : l ≤ n) (i j : Fin n) :
    (∑ k : Fin n, (if k.1 + l = i.1 then (1 : ℝ) else 0) * Matrix.discreteCosineMode n j k) +
      (∑ k : Fin n, (if i.1 + k.1 + 1 = l then (1 : ℝ) else 0) *
        Matrix.discreteCosineMode n j k) = cosModeExt n j ((i.1 : ℤ) - (l : ℤ)) := by
  by_cases hle : l ≤ i.1
  · rw [congr_arg₂ (· + ·) (sum_boole_eq (m := i.1 - l) (by omega) fun _ ↦ by omega)
      (sum_boole_zero fun _ ↦ by omega), add_zero, Matrix.discreteCosineMode_apply]
    change cosModeExt n j ((i.1 - l : ℕ) : ℤ) = _; exact congr_arg (cosModeExt n j) (by omega)
  · rw [congr_arg₂ (· + ·) (sum_boole_zero fun _ ↦ by omega)
      (sum_boole_eq (m := l - i.1 - 1) (by omega) fun _ ↦ by omega),
      zero_add, Matrix.discreteCosineMode_apply]
    change cosModeExt n j ((l - i.1 - 1 : ℕ) : ℤ) = _
    rw [show ((l - i.1 - 1 : ℕ) : ℤ) = -1 - ((i.1 : ℤ) - (l : ℤ)) by omega, cosModeExt_reflect_left]

/-- Discrete cosine modes `Matrix.discreteCosineMode n j` are exact eigenvectors of
`bandedToeplitz n m ξ + neumannBoundaryAdditive n m ξ` whenever $m \le n$. -/
theorem mulVec_bandedToeplitz_add_neumann_discreteCosineMode
    {n m : ℕ} (hmn : m ≤ n) (ξ : ℕ → ℝ) (j : Fin n) :
    (bandedToeplitz n m ξ + neumannBoundaryAdditive n m ξ) *ᵥ Matrix.discreteCosineMode n j =
      stencilCosSum m ξ ((j.1 : ℝ) * Real.pi / (n : ℝ)) • Matrix.discreteCosineMode n j := by
  refine boundary_stencil_mulVec m ξ _ 1 _ (fun i k ↦ i.1 + k.1 + 1)
    (fun i k ↦ (n - 1 - i.1) + (n - 1 - k.1) + 1) _
    (fun i k ↦ by rw [Matrix.add_apply, neumannBoundaryAdditive_apply, one_mul])
    (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) fun l _ hlm i ↦ ?_
  simp only [one_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i.isLt).ne'
  let A := (2 * (i.1 : ℝ) + 1) * (j.1 : ℝ) * Real.pi / (2 * (n : ℝ))
  let B := (l : ℝ) * ((j.1 : ℝ) * Real.pi / (n : ℝ))
  have htrig : cosModeExt n j ((i.1 : ℤ) + (l : ℤ)) + cosModeExt n j ((i.1 : ℤ) - (l : ℤ)) =
      2 * Real.cos B * Real.cos A := by
    simp only [cosModeExt]
    rw [show ((2 * (((i.1 : ℤ) + (l : ℤ) : ℤ) : ℝ) + 1) * (j.1 : ℝ) * Real.pi) / (2 * (n : ℝ)) =
          A + B by dsimp [A, B]; push_cast; field_simp; ring,
      show ((2 * (((i.1 : ℤ) - (l : ℤ) : ℤ) : ℝ) + 1) * (j.1 : ℝ) * Real.pi) / (2 * (n : ℝ)) =
          A - B by dsimp [A, B]; push_cast; field_simp; ring,
      Real.cos_add, Real.cos_sub]; ring
  rw [Matrix.discreteCosineMode_apply]
  linarith [neumann_half_pos (by omega : l ≤ n) i j, neumann_half_neg (by omega : l ≤ n) i j]

private theorem bandedToeplitz_add_neumann_mul_dctTwoMatrix {n m : ℕ} (hmn : m ≤ n) (ξ : ℕ → ℝ) :
    (bandedToeplitz n m ξ + neumannBoundaryAdditive n m ξ) * Matrix.dctTwoMatrix n =
      Matrix.dctTwoMatrix n *
        Matrix.diagonal (fun j : Fin n ↦ stencilCosSum m ξ ((j.1 : ℝ) * Real.pi / (n : ℝ))) :=
  mul_col_scale_eq_diagonal _ _ (Matrix.discreteCosineMode n) _ _
    (fun k j ↦ Matrix.dctTwoMatrix_apply n k j)
    (mulVec_bandedToeplitz_add_neumann_discreteCosineMode hmn ξ)

/-- Simultaneous DCT-II diagonalization of `bandedToeplitz n m ξ + neumannBoundaryAdditive n m ξ`
for $m \le n$. -/
theorem dctTwoMatrix_transpose_mul_bandedToeplitz_add_neumann {n m : ℕ} (hmn : m ≤ n) (ξ : ℕ → ℝ) :
    (Matrix.dctTwoMatrix n)ᵀ * (bandedToeplitz n m ξ + neumannBoundaryAdditive n m ξ) *
        Matrix.dctTwoMatrix n =
      Matrix.diagonal (fun j : Fin n ↦ stencilCosSum m ξ ((j.1 : ℝ) * Real.pi / (n : ℝ))) :=
  (eq_orthogonal_mul_diagonal (Matrix.dctTwoMatrix_transpose_mul_self n)
    (Matrix.dctTwoMatrix_mul_transpose n) (bandedToeplitz_add_neumann_mul_dctTwoMatrix hmn ξ)).1

/-- Invertibility of `bandedToeplitz n m ν + neumannBoundaryAdditive n m ν` via its cosine stencil
symbol ($m \le n$). -/
theorem isUnit_bandedToeplitz_add_neumann_iff {n m : ℕ} (hmn : m ≤ n) (ν : ℕ → ℝ) :
    IsUnit (bandedToeplitz n m ν + neumannBoundaryAdditive n m ν) ↔
      ∀ j : Fin n, stencilCosSum m ν ((j.1 : ℝ) * Real.pi / (n : ℝ)) ≠ 0 :=
  isUnit_iff_of_mul_orthogonal_eq (Matrix.dctTwoMatrix_transpose_mul_self n)
    (Matrix.dctTwoMatrix_mul_transpose n) (bandedToeplitz_add_neumann_mul_dctTwoMatrix hmn ν)

/-- Positive-definiteness of `bandedToeplitz n m ν + neumannBoundaryAdditive n m ν` via its cosine
stencil symbol ($m \le n$). -/
theorem posDef_bandedToeplitz_add_neumann_iff {n m : ℕ} (hmn : m ≤ n) (ν : ℕ → ℝ) :
    (bandedToeplitz n m ν + neumannBoundaryAdditive n m ν).PosDef ↔
      ∀ j : Fin n, 0 < stencilCosSum m ν ((j.1 : ℝ) * Real.pi / (n : ℝ)) :=
  posDef_iff_of_mul_orthogonal_eq (Matrix.dctTwoMatrix_transpose_mul_self n)
    (Matrix.dctTwoMatrix_mul_transpose n) (bandedToeplitz_add_neumann_mul_dctTwoMatrix hmn ν)

private theorem discreteCosineMode_ne_zero (n : ℕ) (j : Fin n) :
    Matrix.discreteCosineMode n j ≠ 0 := fun hj0 ↦ by
  have hdot := Matrix.dotProduct_discreteCosineMode_self n j; rw [hj0, zero_dotProduct] at hdot
  have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt); split_ifs at hdot <;> linarith

/-- For $c \ne 0$, the $n$ Neumann mode vectors `case2Eigenvector n c j` are linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_case2Eigenvector (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℝ (fun j : Fin n ↦ case2Eigenvector n c j) := by
  simp_rw [case2Eigenvector_def]
  refine linearIndependent_smul_orthogonal hc _ (fun k ↦ ?_)
    Matrix.dotProduct_discreteCosineMode_eq_zero
  rw [Matrix.dotProduct_discreteCosineMode_self]
  have : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt); split_ifs <;> positivity

/-- Analytical generalized eigenpairs for $G^{(\mu)} + H^{(\mu)}_{\mathrm{add}}$ and
$G^{(\nu)} + H^{(\nu)}_{\mathrm{add}}$ when $m \le n$. -/
theorem case2_analytical_eigenpairs_additive {n m : ℕ} (hmn : m ≤ n) {μ ν : ℕ → ℝ}
    (hB : IsUnit (bandedToeplitz n m ν + neumannBoundaryAdditive n m ν)) {c : ℝ} (hc : c ≠ 0)
    (j : Fin n) : FiniteElement.IsGeneralizedEigenpair
      (bandedToeplitz n m ν + neumannBoundaryAdditive n m ν)
      (bandedToeplitz n m μ + neumannBoundaryAdditive n m μ)
      (case2Eigenvalue n m μ ν j) (case2Eigenvector n c j) :=
  case2Eigenvalue_def n m μ ν j ▸ case2Eigenvector_def n c j ▸
    generalizedEigenpair_of_stencil hc (discreteCosineMode_ne_zero n j)
      (mulVec_bandedToeplitz_add_neumann_discreteCosineMode hmn μ j)
      (mulVec_bandedToeplitz_add_neumann_discreteCosineMode hmn ν j)
      ((isUnit_bandedToeplitz_add_neumann_iff hmn ν).mp hB j)

/-- Analytical generalized eigenpairs for $G^{(\mu)} + H^{(\mu)}$ and $G^{(\nu)} + H^{(\nu)}$
with the literal Neumann boundary matrix when $m < n$. -/
theorem case2_analytical_eigenpairs {n m : ℕ} (hmn : m < n) {μ ν : ℕ → ℝ}
    (hB : IsUnit (bandedToeplitz n m ν + neumannBoundaryMatrix n m ν)) {c : ℝ} (hc : c ≠ 0)
    (j : Fin n) : FiniteElement.IsGeneralizedEigenpair
      (bandedToeplitz n m ν + neumannBoundaryMatrix n m ν)
      (bandedToeplitz n m μ + neumannBoundaryMatrix n m μ)
      (case2Eigenvalue n m μ ν j) (case2Eigenvector n c j) := by
  rw [neumannBoundaryMatrix_eq_additive hmn] at hB ⊢; rw [neumannBoundaryMatrix_eq_additive hmn]
  exact case2_analytical_eigenpairs_additive (by omega) hB hc j

/-- Counterexample showing literal Neumann overlap at $n = 2, m = 2$ breaks the cosine formula. -/
theorem not_case2_eigenpair_literal_overlap :
    let μ : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 0
    let ν : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let B := bandedToeplitz 2 2 ν + neumannBoundaryMatrix 2 2 ν
    let A := bandedToeplitz 2 2 μ + neumannBoundaryMatrix 2 2 μ
    IsUnit B ∧ (1 : ℝ) ≠ 0 ∧ ¬ FiniteElement.IsGeneralizedEigenpair B A
        (case2Eigenvalue 2 2 μ ν 1) (case2Eigenvector 2 1 1) := by
  intro μ ν B A
  have hB1 : B = 1 := by ext i k; fin_cases i <;> fin_cases k <;> simp [B, ν]
  refine ⟨hB1 ▸ isUnit_one, one_ne_zero, hB1 ▸ not_eigenpair_of_row0 fun h0 ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.add_apply,
    bandedToeplitz_apply, neumannBoundaryMatrix_apply, case2Eigenvector_apply,
    case2Eigenvalue_def, stencilCosSum_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Fin.val_zero, Fin.val_one, μ, ν] at h0
  norm_num [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi] at h0

/-- Counterexample showing additive Neumann overlap at $n = 2, m = 3$ breaks the cosine formula. -/
theorem not_case2_eigenpair_additive_overlap :
    let μ : ℕ → ℝ := fun k ↦ if k = 3 then 1 else 0
    let ν : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    let B := bandedToeplitz 2 3 ν + neumannBoundaryAdditive 2 3 ν
    let A := bandedToeplitz 2 3 μ + neumannBoundaryAdditive 2 3 μ
    IsUnit B ∧ ¬ FiniteElement.IsGeneralizedEigenpair B A
        (case2Eigenvalue 2 3 μ ν 0) (case2Eigenvector 2 1 0) := by
  intro μ ν B A
  have hB1 : B = 1 := by ext i k; fin_cases i <;> fin_cases k <;> simp [B, ν]
  refine ⟨hB1 ▸ isUnit_one, hB1 ▸ not_eigenpair_of_row0 fun h0 ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.add_apply,
    bandedToeplitz_apply, neumannBoundaryAdditive_apply, case2Eigenvector_apply,
    case2Eigenvalue_def, stencilCosSum_def, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
    Fin.val_zero, Fin.val_one, μ, ν] at h0
  norm_num at h0

end Papers.arxiv_2010_08159
