module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Frédéric Champagnat and Cédric Herzet, "Translation-invariant interpolation of parametric
dictionaries", arXiv:2011.14452 (v1), https://arxiv.org/abs/2011.14452. Original paper copyright
(c) 2020 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2011_14452.Defs

/-!
# Polar Decomposition for Translation-Invariant Dictionary Interpolation

Closed-form construction and necessary and sufficient Gram-matrix characterization for
translation-invariant rank-`K` approximations of parametric dictionaries in real inner product
spaces:

1. **Closed-form polar approximation**: harmonic evaluation coefficients
   (`Papers.arxiv_2011_14452.polarCoeff`), Gram-inverse basis vectors
   (`Papers.arxiv_2011_14452.polarBasisVec`), and the resulting rank-`K` polar atom approximation
   (`Papers.arxiv_2011_14452.polarApproxAtom`).
2. **Polar decomposition theorem**: necessary condition
   (`Papers.arxiv_2011_14452.polar_decomposition_forward`), bi-orthogonality of polar basis vectors
   (`Papers.arxiv_2011_14452.inner_polarBasisVec`), exact node interpolation
   (`Papers.arxiv_2011_14452.interpolatesOn_polarApproxAtom`), global raised-cosine inner-product
   identity (`Papers.arxiv_2011_14452.inner_polarApproxAtom_eq`,
   `Papers.arxiv_2011_14452.hasRaisedCosineInnerOn_polarApproxAtom`), constructive and existential
   converse (`Papers.arxiv_2011_14452.polar_decomposition_converse`,
   `Papers.arxiv_2011_14452.exists_lowRankAtom_of_gram_eq`), and full equivalence
   (`Papers.arxiv_2011_14452.polar_decomposition_iff`).
3. **Structural corollaries**: continuity (`Papers.arxiv_2011_14452.continuous_polarApproxAtom`),
   translation invariance (`Papers.arxiv_2011_14452.isTranslationInvariantOn_polarApproxAtom`),
   unit-norm weight normalization and atom norm preservation
   (`Papers.arxiv_2011_14452.sum_weights_eq_one_of_isUnitNormOn`,
   `Papers.arxiv_2011_14452.norm_polarApproxAtom_eq_one_of_isUnitNormOn`), strict positivity of
   harmonic weights (`Papers.arxiv_2011_14452.weights_pos_of_gram_eq`), and global positive
   semidefiniteness of the induced raised-cosine kernel
   (`Papers.arxiv_2011_14452.posSemidef_raisedCosineKernel_of_gram_eq`).

## Main declarations

* `Papers.arxiv_2011_14452.polarCoeff`, `Papers.arxiv_2011_14452.polarCoeff_def`,
  `Papers.arxiv_2011_14452.polarCoeff_apply`
* `Papers.arxiv_2011_14452.polarBasisVec`, `Papers.arxiv_2011_14452.polarBasisVec_def`,
  `Papers.arxiv_2011_14452.polarBasisVec_apply`
* `Papers.arxiv_2011_14452.polarApproxAtom`, `Papers.arxiv_2011_14452.polarApproxAtom_def`,
  `Papers.arxiv_2011_14452.polarApproxAtom_apply`
* `Papers.arxiv_2011_14452.polar_decomposition_forward`
* `Papers.arxiv_2011_14452.inner_polarBasisVec`
* `Papers.arxiv_2011_14452.interpolatesOn_polarApproxAtom`
* `Papers.arxiv_2011_14452.inner_polarApproxAtom_eq`
* `Papers.arxiv_2011_14452.hasRaisedCosineInnerOn_polarApproxAtom`
* `Papers.arxiv_2011_14452.polar_decomposition_converse`
* `Papers.arxiv_2011_14452.exists_lowRankAtom_of_gram_eq`
* `Papers.arxiv_2011_14452.polar_decomposition_iff`
* `Papers.arxiv_2011_14452.continuous_polarApproxAtom`
* `Papers.arxiv_2011_14452.isTranslationInvariantOn_polarApproxAtom`
* `Papers.arxiv_2011_14452.sum_weights_eq_one_of_isUnitNormOn`
* `Papers.arxiv_2011_14452.norm_polarApproxAtom_eq_one_of_isUnitNormOn`
* `Papers.arxiv_2011_14452.weights_pos_of_gram_eq`
* `Papers.arxiv_2011_14452.posSemidef_raisedCosineKernel_of_gram_eq`

## Source correspondence

Corresponds to `arXiv:2011.14452v1` (`itwist20iti.tex`):
* Section II, Theorem 1 and Main Question: `Papers.arxiv_2011_14452.polar_decomposition_forward`,
  `Papers.arxiv_2011_14452.polar_decomposition_converse`,
  `Papers.arxiv_2011_14452.exists_lowRankAtom_of_gram_eq`,
  `Papers.arxiv_2011_14452.polar_decomposition_iff`
* Section II, Eq. (10): Gram-matrix raised-cosine factorization condition in
  `Papers.arxiv_2011_14452.polar_decomposition_forward` and
  `Papers.arxiv_2011_14452.polar_decomposition_iff`
* Section II, Eq. (11): `Papers.arxiv_2011_14452.polarCoeff`
* Section II, Eq. (12): `Papers.arxiv_2011_14452.polarBasisVec`
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2011_14452

/-- Harmonic evaluation coefficient functions
`c_k(θ) = lam₀ + ∑ ℓ : Fin (K / 2), lam ℓ * Real.cos ⟪ω ℓ, θ - θNode k⟫_ℝ` for the
closed-form polar rank-`K` dictionary approximation. -/
noncomputable def polarCoeff {d K : ℕ} (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ)
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  raisedCosineKernel lam₀ lam ω θ (θNode k)

/-- Definitional function equality for `Papers.arxiv_2011_14452.polarCoeff`. -/
theorem polarCoeff_def {d K : ℕ} (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ)
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) :
    polarCoeff lam₀ lam ω θNode =
      fun k θ ↦ raisedCosineKernel lam₀ lam ω θ (θNode k) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2011_14452.polarCoeff`. -/
@[simp, grind =]
theorem polarCoeff_apply {d K : ℕ} (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ)
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K)
    (θ : EuclideanSpace ℝ (Fin d)) :
    polarCoeff lam₀ lam ω θNode k θ = raisedCosineKernel lam₀ lam ω θ (θNode k) :=
  rfl

/-- Basis vectors `∑ j : Fin K, (gramMatrix a θNode)⁻¹ k j • a (θNode j)` for the closed-form
polar rank-`K` dictionary approximation. -/
noncomputable def polarBasisVec {d K : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) : H :=
  ∑ j : Fin K, (gramMatrix a θNode)⁻¹ k j • a (θNode j)

/-- Definitional function equality for `Papers.arxiv_2011_14452.polarBasisVec`. -/
theorem polarBasisVec_def {d K : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) :
    polarBasisVec a θNode =
      fun k ↦ ∑ j : Fin K, (gramMatrix a θNode)⁻¹ k j • a (θNode j) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2011_14452.polarBasisVec`. -/
@[simp, grind =]
theorem polarBasisVec_apply {d K : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    polarBasisVec a θNode k = ∑ j : Fin K, (gramMatrix a θNode)⁻¹ k j • a (θNode j) :=
  rfl

/-- Closed-form rank-`K` polar dictionary approximation
`lowRankAtom (polarBasisVec a θNode) (polarCoeff lam₀ lam ω θNode) θ`. -/
noncomputable def polarApproxAtom {d K : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ)
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : H :=
  lowRankAtom (polarBasisVec a θNode) (polarCoeff lam₀ lam ω θNode) θ

/-- Definitional function equality for `Papers.arxiv_2011_14452.polarApproxAtom`. -/
theorem polarApproxAtom_def {d K : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ)
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)) :
    polarApproxAtom a θNode lam₀ lam ω =
      lowRankAtom (polarBasisVec a θNode) (polarCoeff lam₀ lam ω θNode) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2011_14452.polarApproxAtom`. -/
@[simp, grind =]
theorem polarApproxAtom_apply {d K : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : EuclideanSpace ℝ (Fin d) → H)
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ)
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    polarApproxAtom a θNode lam₀ lam ω θ =
      lowRankAtom (polarBasisVec a θNode) (polarCoeff lam₀ lam ω θNode) θ :=
  rfl

private lemma matrix_mul_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 := by
  rcases hM with ⟨u, rfl⟩
  have hdet : (↑u : Matrix n n ℝ).det * (↑u⁻¹ : Matrix n n ℝ).det = 1 := by
    rw [← Matrix.det_mul, u.mul_inv, Matrix.det_one]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet))

private lemma matrix_inv_mul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 := by
  rw [mul_eq_one_comm]
  exact matrix_mul_inv_of_isUnit hM

private lemma isUnit_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) : IsUnit Mᵀ := by
  rcases hM with ⟨u, rfl⟩
  refine ⟨⟨(↑u)ᵀ, (↑u⁻¹)ᵀ, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.transpose_mul, u.inv_mul, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, u.mul_inv, Matrix.transpose_one]

/-- Necessary condition of the polar decomposition theorem: if a rank-`K` approximation
`lowRankAtom v c` interpolates `a` at `θNode` in `Θ` and has raised-cosine inner product on `Θ`
with parameters `(lam₀, lam, ω)`, then `gramMatrix a θNode` agrees with
`raisedCosineKernel lam₀ lam ω` at all node pairs. -/
theorem polar_decomposition_forward {d K : ℕ} {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d) → H}
    {θNode : Fin K → EuclideanSpace ℝ (Fin d)} (hΘ : ∀ j : Fin K, θNode j ∈ Θ)
    {v : Fin K → H} {c : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam₀ : ℝ} {lam : Fin (K / 2) → ℝ}
    {ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)}
    (hinterp : InterpolatesOn a θNode (lowRankAtom v c))
    (hinner : HasRaisedCosineInnerOn Θ (lowRankAtom v c) lam₀ lam ω) :
    ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j) := by
  intro i j
  rw [gramMatrix_apply, ← interpolatesOn_iff.mp hinterp i, ← interpolatesOn_iff.mp hinterp j]
  exact hasRaisedCosineInnerOn_iff.mp hinner (hΘ i) (hΘ j)

/-- Inner product between two polar basis vectors `polarBasisVec a θNode k` and
`polarBasisVec a θNode k'` equals `(gramMatrix a θNode)⁻¹ k k'` when the sampled atoms
`fun j ↦ a (θNode j)` are linearly independent. -/
theorem inner_polarBasisVec {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : EuclideanSpace ℝ (Fin d) → H} {θNode : Fin K → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j))) (k k' : Fin K) :
    ⟪polarBasisVec a θNode k, polarBasisVec a θNode k'⟫_ℝ = (gramMatrix a θNode)⁻¹ k k' := by
  have hunit : IsUnit (gramMatrix a θNode) := gramMatrix_isUnit_of_linearIndependent a θNode hli
  have hmul : gramMatrix a θNode * (gramMatrix a θNode)⁻¹ = 1 := matrix_mul_inv_of_isUnit hunit
  have hinvT : ((gramMatrix a θNode)⁻¹)ᵀ = (gramMatrix a θNode)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
  simp only [polarBasisVec_apply]
  rw [sum_inner]
  trans ∑ j : Fin K, (gramMatrix a θNode)⁻¹ k j *
      (∑ j' : Fin K, gramMatrix a θNode j j' * (gramMatrix a θNode)⁻¹ j' k')
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, ← gramMatrix_apply]
    have hsym : (gramMatrix a θNode)⁻¹ k' j' = (gramMatrix a θNode)⁻¹ j' k' := by
      simpa only [Matrix.transpose_apply] using (congrFun (congrFun hinvT k') j').symm
    rw [hsym]
    ring
  · simp only [← Matrix.mul_apply, hmul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- When the sampled atoms `fun j ↦ a (θNode j)` are linearly independent and their Gram matrix
agrees with `raisedCosineKernel lam₀ lam ω` at the nodes, `polarApproxAtom a θNode lam₀ lam ω`
interpolates `a` at every node `θNode j`. -/
theorem interpolatesOn_polarApproxAtom {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : EuclideanSpace ℝ (Fin d) → H} {θNode : Fin K → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j)))
    {lam₀ : ℝ} {lam : Fin (K / 2) → ℝ} {ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)}
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) :
    InterpolatesOn a θNode (polarApproxAtom a θNode lam₀ lam ω) := by
  have hunit : IsUnit (gramMatrix a θNode) := gramMatrix_isUnit_of_linearIndependent a θNode hli
  have hmul : gramMatrix a θNode * (gramMatrix a θNode)⁻¹ = 1 := matrix_mul_inv_of_isUnit hunit
  rw [interpolatesOn_iff]
  intro j
  simp only [polarApproxAtom_apply, lowRankAtom_apply, polarCoeff_apply, polarBasisVec_apply]
  trans ∑ i : Fin K,
      (∑ k : Fin K, gramMatrix a θNode j k * (gramMatrix a θNode)⁻¹ k i) • a (θNode i)
  · simp_rw [Finset.smul_sum, smul_smul, ← hgram j]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]
  · simp only [← Matrix.mul_apply, hmul, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private noncomputable def polarFeature {d K : ℕ}
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (r : Fin K) : ℝ :=
  if h : r.1 / 2 < K / 2 then
    if r.1 % 2 = 0 then Real.cos ⟪ω ⟨r.1 / 2, h⟩, θ⟫_ℝ
    else Real.sin ⟪ω ⟨r.1 / 2, h⟩, θ⟫_ℝ
  else 1

private def polarWeightDiag (K : ℕ) (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ)
    (r : Fin K) : ℝ :=
  if h : r.1 / 2 < K / 2 then lam ⟨r.1 / 2, h⟩ else lam₀

private lemma polarWeightDiag_two_mul {K : ℕ} (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ)
    (ℓ : Fin (K / 2)) (h : 2 * ℓ.1 < K) :
    polarWeightDiag K lam₀ lam ⟨2 * ℓ.1, h⟩ = lam ℓ := by
  have h1 : (2 * ℓ.1) / 2 < K / 2 := by omega
  have h2 : (⟨(2 * ℓ.1) / 2, h1⟩ : Fin (K / 2)) = ℓ := by ext; dsimp; omega
  simp only [polarWeightDiag, h1, ↓reduceDIte, h2]

private lemma polarWeightDiag_two_mul_add_one {K : ℕ} (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ)
    (ℓ : Fin (K / 2)) (h : 2 * ℓ.1 + 1 < K) :
    polarWeightDiag K lam₀ lam ⟨2 * ℓ.1 + 1, h⟩ = lam ℓ := by
  have h1 : (2 * ℓ.1 + 1) / 2 < K / 2 := by omega
  have h2 : (⟨(2 * ℓ.1 + 1) / 2, h1⟩ : Fin (K / 2)) = ℓ := by ext; dsimp; omega
  simp only [polarWeightDiag, h1, ↓reduceDIte, h2]

private lemma polarWeightDiag_two_mul_half {K : ℕ} (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ)
    (h : 2 * (K / 2) < K) :
    polarWeightDiag K lam₀ lam ⟨2 * (K / 2), h⟩ = lam₀ := by
  have h1 : ¬ ((2 * (K / 2)) / 2 < K / 2) := by omega
  simp only [polarWeightDiag, h1, ↓reduceDIte]

private lemma polarFeature_two_mul {d K : ℕ}
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin (K / 2)) (h : 2 * ℓ.1 < K) :
    polarFeature ω θ ⟨2 * ℓ.1, h⟩ = Real.cos ⟪ω ℓ, θ⟫_ℝ := by
  have h1 : (2 * ℓ.1) / 2 < K / 2 := by omega
  have h2 : (2 * ℓ.1) % 2 = 0 := by omega
  have h3 : (⟨(2 * ℓ.1) / 2, h1⟩ : Fin (K / 2)) = ℓ := by ext; dsimp; omega
  simp only [polarFeature, h1, ↓reduceDIte, h2, ↓reduceIte, h3]

private lemma polarFeature_two_mul_add_one {d K : ℕ}
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (ℓ : Fin (K / 2)) (h : 2 * ℓ.1 + 1 < K) :
    polarFeature ω θ ⟨2 * ℓ.1 + 1, h⟩ = Real.sin ⟪ω ℓ, θ⟫_ℝ := by
  have h1 : (2 * ℓ.1 + 1) / 2 < K / 2 := by omega
  have h2 : (2 * ℓ.1 + 1) % 2 ≠ 0 := by omega
  have h3 : (⟨(2 * ℓ.1 + 1) / 2, h1⟩ : Fin (K / 2)) = ℓ := by ext; dsimp; omega
  simp only [polarFeature, h1, ↓reduceDIte, h2, ↓reduceIte, h3]

private lemma polarFeature_two_mul_half {d K : ℕ}
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (h : 2 * (K / 2) < K) :
    polarFeature ω θ ⟨2 * (K / 2), h⟩ = 1 := by
  have h1 : ¬ ((2 * (K / 2)) / 2 < K / 2) := by omega
  simp only [polarFeature, h1, ↓reduceDIte]

private def evenPolarEquiv {K : ℕ} (hK : Even K) :
    Fin (K / 2) ⊕ Fin (K / 2) ≃ Fin K where
  toFun := Sum.elim
    (fun ℓ ↦ ⟨2 * ℓ.1, by have hmod := Nat.even_iff.mp hK; omega⟩)
    (fun ℓ ↦ ⟨2 * ℓ.1 + 1, by have hmod := Nat.even_iff.mp hK; omega⟩)
  invFun r :=
    if h : r.1 % 2 = 0 then Sum.inl ⟨r.1 / 2, by have hmod := Nat.even_iff.mp hK; omega⟩
    else Sum.inr ⟨r.1 / 2, by have hmod := Nat.even_iff.mp hK; omega⟩
  left_inv x := by
    rcases x with ℓ | ℓ
    · have h : (2 * ℓ.1) % 2 = 0 := by omega
      simp only [Sum.elim_inl, h, ↓reduceDIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have h : ¬ ((2 * ℓ.1 + 1) % 2 = 0) := by omega
      simp only [Sum.elim_inr, h, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv r := by
    have hmod := Nat.even_iff.mp hK
    by_cases h : r.1 % 2 = 0
    · simp only [h, ↓reduceDIte, Sum.elim_inl]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega

private def oddPolarEquiv {K : ℕ} (hK : Odd K) :
    (Fin (K / 2) ⊕ Fin (K / 2)) ⊕ Unit ≃ Fin K where
  toFun := Sum.elim
    (Sum.elim
      (fun ℓ ↦ ⟨2 * ℓ.1, by have hmod := Nat.odd_iff.mp hK; omega⟩)
      (fun ℓ ↦ ⟨2 * ℓ.1 + 1, by have hmod := Nat.odd_iff.mp hK; omega⟩))
    (fun _ ↦ ⟨2 * (K / 2), by have hmod := Nat.odd_iff.mp hK; omega⟩)
  invFun r :=
    if h : r.1 / 2 < K / 2 then
      if r.1 % 2 = 0 then Sum.inl (Sum.inl ⟨r.1 / 2, h⟩)
      else Sum.inl (Sum.inr ⟨r.1 / 2, h⟩)
    else Sum.inr ()
  left_inv x := by
    rcases x with (ℓ | ℓ) | ⟨⟩
    · have h1 : (2 * ℓ.1) / 2 < K / 2 := by omega
      have h2 : (2 * ℓ.1) % 2 = 0 := by omega
      simp only [Sum.elim_inl, h1, ↓reduceDIte, h2, ↓reduceIte]
      exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    · have h1 : (2 * ℓ.1 + 1) / 2 < K / 2 := by omega
      have h2 : (2 * ℓ.1 + 1) % 2 ≠ 0 := by omega
      simp only [Sum.elim_inl, Sum.elim_inr, h1, ↓reduceDIte, h2, ↓reduceIte]
      exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp; omega))
    · have h1 : ¬ ((2 * (K / 2)) / 2 < K / 2) := by omega
      simp only [Sum.elim_inr, h1, ↓reduceDIte]
  right_inv r := by
    have hmod := Nat.odd_iff.mp hK
    by_cases h1 : r.1 / 2 < K / 2
    · by_cases h2 : r.1 % 2 = 0
      · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, Sum.elim_inl]; ext; dsimp; omega
      · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
        ext; dsimp; omega
    · simp only [h1, ↓reduceDIte, Sum.elim_inr]; ext; dsimp; omega

private lemma weight_mul_cos_sub {d : ℕ} (c : ℝ) (w θ θ' : EuclideanSpace ℝ (Fin d)) :
    c * Real.cos ⟪w, θ⟫_ℝ * Real.cos ⟪w, θ'⟫_ℝ +
      c * Real.sin ⟪w, θ⟫_ℝ * Real.sin ⟪w, θ'⟫_ℝ =
      c * Real.cos ⟪w, θ - θ'⟫_ℝ := by
  have hmul :
      c * Real.cos ⟪w, θ⟫_ℝ * Real.cos ⟪w, θ'⟫_ℝ +
        c * Real.sin ⟪w, θ⟫_ℝ * Real.sin ⟪w, θ'⟫_ℝ =
        c * (Real.cos ⟪w, θ⟫_ℝ * Real.cos ⟪w, θ'⟫_ℝ +
          Real.sin ⟪w, θ⟫_ℝ * Real.sin ⟪w, θ'⟫_ℝ) := by
    ring
  rw [hmul, ← Real.cos_sub, ← inner_sub_right]

private lemma sum_polarWeightDiag_mul_polarFeature {d K : ℕ}
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀) (lam : Fin (K / 2) → ℝ)
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    (∑ r : Fin K, polarWeightDiag K lam₀ lam r *
      polarFeature ω θ r * polarFeature ω θ' r) =
      raisedCosineKernel lam₀ lam ω θ θ' := by
  rcases Nat.even_or_odd K with hEven | hOdd
  · rw [← Fintype.sum_equiv (evenPolarEquiv hEven)
      (fun x ↦ polarWeightDiag K lam₀ lam (evenPolarEquiv hEven x) *
        polarFeature ω θ (evenPolarEquiv hEven x) *
        polarFeature ω θ' (evenPolarEquiv hEven x)) _ (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type]
    simp only [evenPolarEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      polarWeightDiag_two_mul, polarWeightDiag_two_mul_add_one,
      polarFeature_two_mul, polarFeature_two_mul_add_one]
    rw [← Finset.sum_add_distrib, raisedCosineKernel_apply,
      (isConsistentDCWeight_even hEven).mp hK, zero_add]
    exact Finset.sum_congr rfl fun ℓ _ ↦ weight_mul_cos_sub (lam ℓ) (ω ℓ) θ θ'
  · rw [← Fintype.sum_equiv (oddPolarEquiv hOdd)
      (fun x ↦ polarWeightDiag K lam₀ lam (oddPolarEquiv hOdd x) *
        polarFeature ω θ (oddPolarEquiv hOdd x) *
        polarFeature ω θ' (oddPolarEquiv hOdd x)) _ (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [oddPolarEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      polarWeightDiag_two_mul, polarWeightDiag_two_mul_add_one, polarWeightDiag_two_mul_half,
      polarFeature_two_mul, polarFeature_two_mul_add_one, polarFeature_two_mul_half, mul_one,
      Fintype.sum_unique]
    rw [← Finset.sum_add_distrib, raisedCosineKernel_apply, add_comm lam₀]
    congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦ weight_mul_cos_sub (lam ℓ) (ω ℓ) θ θ'

private noncomputable def polarFeatureMatrix {d K : ℕ}
    (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (θNode : Fin K → EuclideanSpace ℝ (Fin d)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i r ↦ polarFeature ω (θNode i) r

private def polarWeightMatrix (K : ℕ) (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (polarWeightDiag K lam₀ lam)

private lemma gramMatrix_eq_polarFeatureMatrix_mul {d K : ℕ} {H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : EuclideanSpace ℝ (Fin d) → H} {θNode : Fin K → EuclideanSpace ℝ (Fin d)}
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀)
    (lam : Fin (K / 2) → ℝ) (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) :
    gramMatrix a θNode =
      polarFeatureMatrix ω θNode * polarWeightMatrix K lam₀ lam *
        (polarFeatureMatrix ω θNode)ᵀ := by
  ext i j
  rw [hgram i j, ← sum_polarWeightDiag_mul_polarFeature hK lam ω (θNode i) (θNode j),
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [polarWeightMatrix, Matrix.mul_diagonal, Matrix.transpose_apply]
  simp only [polarFeatureMatrix, Matrix.of_apply]
  ring

private lemma isUnit_polarFeatureMatrix {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : EuclideanSpace ℝ (Fin d) → H} {θNode : Fin K → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j)))
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀)
    (lam : Fin (K / 2) → ℝ) (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) :
    IsUnit (polarFeatureMatrix ω θNode) := by
  have hG : IsUnit (gramMatrix a θNode) := gramMatrix_isUnit_of_linearIndependent a θNode hli
  have hGmul : gramMatrix a θNode * (gramMatrix a θNode)⁻¹ = 1 := matrix_mul_inv_of_isUnit hG
  have hGeq := gramMatrix_eq_polarFeatureMatrix_mul hK lam ω hgram
  set U := polarFeatureMatrix ω θNode
  set B := (polarWeightMatrix K lam₀ lam * Uᵀ) * (gramMatrix a θNode)⁻¹
  have hUB : U * B = 1 := by
    calc
      U * B = (U * polarWeightMatrix K lam₀ lam * Uᵀ) * (gramMatrix a θNode)⁻¹ := by
        simp only [B, Matrix.mul_assoc]
      _ = gramMatrix a θNode * (gramMatrix a θNode)⁻¹ := by rw [← hGeq]
      _ = 1 := hGmul
  exact ⟨⟨U, B, hUB, mul_eq_one_comm.mp hUB⟩, rfl⟩

/-- Global inner-product identity for the closed-form polar rank-`K` approximation: when
`fun j ↦ a (θNode j)` is linearly independent, `lam₀` has consistent parity for `K`, and
`gramMatrix a θNode` matches `raisedCosineKernel lam₀ lam ω` at the nodes, the inner product
`⟪polarApproxAtom a θNode lam₀ lam ω θ, polarApproxAtom a θNode lam₀ lam ω θ'⟫_ℝ` equals
`raisedCosineKernel lam₀ lam ω θ θ'` for all `θ, θ' : EuclideanSpace ℝ (Fin d)`. -/
theorem inner_polarApproxAtom_eq {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : EuclideanSpace ℝ (Fin d) → H} {θNode : Fin K → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j)))
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀)
    {lam : Fin (K / 2) → ℝ} {ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)}
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j))
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    ⟪polarApproxAtom a θNode lam₀ lam ω θ,
      polarApproxAtom a θNode lam₀ lam ω θ'⟫_ℝ =
      raisedCosineKernel lam₀ lam ω θ θ' := by
  set G := gramMatrix a θNode
  set U := polarFeatureMatrix ω θNode
  set D := polarWeightMatrix K lam₀ lam
  set W := D * Uᵀ
  have hG : IsUnit G := gramMatrix_isUnit_of_linearIndependent a θNode hli
  have hGmul : G * G⁻¹ = 1 := matrix_mul_inv_of_isUnit hG
  have hU : IsUnit U := isUnit_polarFeatureMatrix hli hK lam ω hgram
  have hUmul : U⁻¹ * U = 1 := matrix_inv_mul_of_isUnit hU
  have hUW : U * W = G := by
    simpa only [W, Matrix.mul_assoc] using
      (gramMatrix_eq_polarFeatureMatrix_mul hK lam ω hgram).symm
  have hWGU : W * G⁻¹ * U = 1 := by
    calc
      W * G⁻¹ * U = 1 * (W * G⁻¹ * U) := by rw [Matrix.one_mul]
      _ = (U⁻¹ * U) * (W * G⁻¹ * U) := by rw [hUmul]
      _ = U⁻¹ * ((U * W) * G⁻¹ * U) := by simp only [Matrix.mul_assoc]
      _ = U⁻¹ * (G * G⁻¹ * U) := by rw [hUW]
      _ = U⁻¹ * (1 * U) := by rw [hGmul]
      _ = U⁻¹ * U := by rw [Matrix.one_mul]
      _ = 1 := hUmul
  let u : Fin K → ℝ := fun r ↦ polarFeature ω θ r
  let w : Fin K → ℝ := fun r ↦ polarWeightDiag K lam₀ lam r * polarFeature ω θ' r
  have hc1 : ∀ k : Fin K, polarCoeff lam₀ lam ω θNode k θ = (u ᵥ* W) k := by
    intro k
    rw [polarCoeff_apply, ← sum_polarWeightDiag_mul_polarFeature hK lam ω θ (θNode k)]
    simp only [Matrix.vecMul, dotProduct, W, D, U, polarWeightMatrix, polarFeatureMatrix,
      Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.of_apply, u]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hc2 : ∀ k' : Fin K, polarCoeff lam₀ lam ω θNode k' θ' = (U *ᵥ w) k' := by
    intro k'
    rw [polarCoeff_apply, raisedCosineKernel_symm,
      ← sum_polarWeightDiag_mul_polarFeature hK lam ω (θNode k') θ']
    simp only [Matrix.mulVec, dotProduct, U, polarFeatureMatrix, Matrix.of_apply, w]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  simp only [polarApproxAtom_apply, lowRankAtom_apply]
  rw [sum_inner]
  trans ∑ k : Fin K, ∑ k' : Fin K, (u ᵥ* W) k * (G⁻¹ k k' * (U *ᵥ w) k')
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_polarBasisVec hli k k', hc1 k, hc2 k']
    ring
  · have hdot :
        (∑ k : Fin K, ∑ k' : Fin K, (u ᵥ* W) k * (G⁻¹ k k' * (U *ᵥ w) k')) =
          dotProduct (u ᵥ* W) (G⁻¹ *ᵥ (U *ᵥ w)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hWGU, Matrix.vecMul_one,
      ← sum_polarWeightDiag_mul_polarFeature hK lam ω θ θ']
    simp only [dotProduct, u, w]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring

/-- The closed-form polar rank-`K` approximation `polarApproxAtom a θNode lam₀ lam ω` has a
raised-cosine inner product on any parameter set `Θ` with parameters `(lam₀, lam, ω)`. -/
theorem hasRaisedCosineInnerOn_polarApproxAtom {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    {a : EuclideanSpace ℝ (Fin d) → H} {θNode : Fin K → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j)))
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀)
    {lam : Fin (K / 2) → ℝ} {ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)}
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) :
    HasRaisedCosineInnerOn Θ (polarApproxAtom a θNode lam₀ lam ω) lam₀ lam ω := by
  rw [hasRaisedCosineInnerOn_iff]
  intro θ θ' _ _
  exact inner_polarApproxAtom_eq hli hK hgram θ θ'

/-- Constructive converse of the polar decomposition theorem: when `fun j ↦ a (θNode j)` is
linearly independent, `lam₀` has consistent parity for `K`, and `gramMatrix a θNode` matches
`raisedCosineKernel lam₀ lam ω` at the nodes, `polarApproxAtom a θNode lam₀ lam ω` both
interpolates `a` at `θNode` and has raised-cosine inner product on `Θ`. -/
theorem polar_decomposition_converse {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    {a : EuclideanSpace ℝ (Fin d) → H} {θNode : Fin K → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j)))
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀)
    {lam : Fin (K / 2) → ℝ} {ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)}
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) :
    InterpolatesOn a θNode (polarApproxAtom a θNode lam₀ lam ω) ∧
      HasRaisedCosineInnerOn Θ (polarApproxAtom a θNode lam₀ lam ω) lam₀ lam ω :=
  ⟨interpolatesOn_polarApproxAtom hli hgram,
    hasRaisedCosineInnerOn_polarApproxAtom Θ hli hK hgram⟩

/-- Existential converse of the polar decomposition theorem: when `fun j ↦ a (θNode j)` is
linearly independent, `lam₀` has consistent parity for `K`, and `gramMatrix a θNode` matches
`raisedCosineKernel lam₀ lam ω` at the nodes, there exist basis vectors `v` and coefficient
functions `c` whose `lowRankAtom v c` interpolates `a` at `θNode` and has raised-cosine inner
product on `Θ`. -/
theorem exists_lowRankAtom_of_gram_eq {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    {a : EuclideanSpace ℝ (Fin d) → H} {θNode : Fin K → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j)))
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀)
    {lam : Fin (K / 2) → ℝ} {ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)}
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) :
    ∃ (v : Fin K → H) (c : Fin K → EuclideanSpace ℝ (Fin d) → ℝ),
      InterpolatesOn a θNode (lowRankAtom v c) ∧
        HasRaisedCosineInnerOn Θ (lowRankAtom v c) lam₀ lam ω := by
  refine ⟨polarBasisVec a θNode, polarCoeff lam₀ lam ω θNode, ?_⟩
  rw [← polarApproxAtom_def]
  exact polar_decomposition_converse Θ hli hK hgram

/-- Necessary and sufficient characterization of translation-invariant rank-`K` interpolation:
for linearly independent sampled atoms `fun j ↦ a (θNode j)` in `Θ` and rank-consistent `lam₀`,
there exists a rank-`K` approximation `lowRankAtom v c` interpolating `a` at `θNode` with
raised-cosine inner product `(lam₀, lam, ω)` on `Θ` if and only if `gramMatrix a θNode` equals
`raisedCosineKernel lam₀ lam ω` at all node pairs. -/
theorem polar_decomposition_iff {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d) → H}
    {θNode : Fin K → EuclideanSpace ℝ (Fin d)} (hΘ : ∀ j : Fin K, θNode j ∈ Θ)
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j)))
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀)
    (lam : Fin (K / 2) → ℝ) (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)) :
    (∃ (v : Fin K → H) (c : Fin K → EuclideanSpace ℝ (Fin d) → ℝ),
      InterpolatesOn a θNode (lowRankAtom v c) ∧
        HasRaisedCosineInnerOn Θ (lowRankAtom v c) lam₀ lam ω) ↔
      ∀ i j : Fin K,
        gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j) := by
  constructor
  · rintro ⟨v, c, hinterp, hinner⟩
    exact polar_decomposition_forward hΘ hinterp hinner
  · intro hgram
    exact exists_lowRankAtom_of_gram_eq Θ hli hK hgram

/-- Continuity of the closed-form polar rank-`K` dictionary approximation
`polarApproxAtom a θNode lam₀ lam ω` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_polarApproxAtom {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : EuclideanSpace ℝ (Fin d) → H) (θNode : Fin K → EuclideanSpace ℝ (Fin d))
    (lam₀ : ℝ) (lam : Fin (K / 2) → ℝ) (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)) :
    Continuous (polarApproxAtom a θNode lam₀ lam ω) := by
  rw [polarApproxAtom_def, lowRankAtom_def]
  have hterm : ∀ k : Fin K,
      Continuous (fun θ ↦ polarCoeff lam₀ lam ω θNode k θ • polarBasisVec a θNode k) := by
    intro k
    rw [polarCoeff_def]
    exact (continuous_raisedCosineKernel_left lam₀ lam ω (θNode k)).smul continuous_const
  fun_prop

/-- Translation invariance of `polarApproxAtom a θNode lam₀ lam ω` on any parameter set `Θ`
under the polar decomposition hypotheses. -/
theorem isTranslationInvariantOn_polarApproxAtom {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    {a : EuclideanSpace ℝ (Fin d) → H} {θNode : Fin K → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j)))
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀)
    {lam : Fin (K / 2) → ℝ} {ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)}
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) :
    IsTranslationInvariantOn Θ (polarApproxAtom a θNode lam₀ lam ω) :=
  isTranslationInvariantOn_of_hasRaisedCosineInnerOn
    (hasRaisedCosineInnerOn_polarApproxAtom Θ hli hK hgram)

/-- When `a` has unit norm on `Θ`, `K ≠ 0`, all nodes `θNode j` lie in `Θ`, and
`gramMatrix a θNode` matches `raisedCosineKernel lam₀ lam ω` at the nodes, the kernel weights
sum to one: `lam₀ + ∑ ℓ : Fin (K / 2), lam ℓ = 1`. -/
theorem sum_weights_eq_one_of_isUnitNormOn {d K : ℕ} [NeZero K] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d) → H}
    (ha : IsUnitNormOn Θ a)
    {θNode : Fin K → EuclideanSpace ℝ (Fin d)} (hΘ : ∀ j : Fin K, θNode j ∈ Θ)
    {lam₀ : ℝ} {lam : Fin (K / 2) → ℝ} {ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)}
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) :
    lam₀ + ∑ ℓ : Fin (K / 2), lam ℓ = 1 := by
  have h0 : ‖a (θNode 0)‖ = 1 := isUnitNormOn_iff.mp ha (θNode 0) (hΘ 0)
  have hdiag : gramMatrix a θNode 0 0 = 1 := by
    rw [gramMatrix_apply, real_inner_self_eq_norm_sq, h0, one_pow]
  rw [← raisedCosineKernel_self lam₀ lam ω (θNode 0), ← hgram 0 0, hdiag]

/-- When `a` has unit norm on `Θ` and the polar decomposition hypotheses hold with `K ≠ 0`,
`polarApproxAtom a θNode lam₀ lam ω θ` has unit norm `‖polarApproxAtom ... θ‖ = 1` for every
`θ : EuclideanSpace ℝ (Fin d)`. -/
theorem norm_polarApproxAtom_eq_one_of_isUnitNormOn {d K : ℕ} [NeZero K] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d) → H}
    (ha : IsUnitNormOn Θ a)
    {θNode : Fin K → EuclideanSpace ℝ (Fin d)} (hΘ : ∀ j : Fin K, θNode j ∈ Θ)
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j)))
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀)
    {lam : Fin (K / 2) → ℝ} {ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)}
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖polarApproxAtom a θNode lam₀ lam ω θ‖ = 1 := by
  have hsum : lam₀ + ∑ ℓ : Fin (K / 2), lam ℓ = 1 :=
    sum_weights_eq_one_of_isUnitNormOn ha hΘ hgram
  have hsq : ‖polarApproxAtom a θNode lam₀ lam ω θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_polarApproxAtom_eq hli hK hgram θ θ,
      raisedCosineKernel_self, hsum]
  nlinarith [norm_nonneg (polarApproxAtom a θNode lam₀ lam ω θ)]

/-- Strict positivity of harmonic weights: when `fun j ↦ a (θNode j)` is linearly independent,
`lam₀` has consistent parity for `K`, and `gramMatrix a θNode` equals
`raisedCosineKernel lam₀ lam ω` at all node pairs, every harmonic weight `lam ℓ` satisfies
`0 < lam ℓ`. -/
theorem weights_pos_of_gram_eq {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : EuclideanSpace ℝ (Fin d) → H} {θNode : Fin K → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j)))
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀)
    {lam : Fin (K / 2) → ℝ} {ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d)}
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) :
    ∀ ℓ : Fin (K / 2), 0 < lam ℓ := by
  have hpos : (gramMatrix a θNode).PosDef :=
    gramMatrix_posDef_of_linearIndependent a θNode hli
  have hGeq : gramMatrix a θNode =
      polarFeatureMatrix ω θNode * polarWeightMatrix K lam₀ lam *
        (polarFeatureMatrix ω θNode)ᵀ :=
    gramMatrix_eq_polarFeatureMatrix_mul hK lam ω hgram
  have hU : IsUnit (polarFeatureMatrix ω θNode) :=
    isUnit_polarFeatureMatrix hli hK lam ω hgram
  have hUt : IsUnit (polarFeatureMatrix ω θNode)ᵀ := isUnit_transpose hU
  have hUtmul : (polarFeatureMatrix ω θNode)ᵀ * ((polarFeatureMatrix ω θNode)ᵀ)⁻¹ = 1 :=
    matrix_mul_inv_of_isUnit hUt
  intro ℓ
  have hr : 2 * ℓ.1 < K := by omega
  let r : Fin K := ⟨2 * ℓ.1, hr⟩
  let e : Fin K → ℝ := Pi.single r 1
  let x : Fin K → ℝ := ((polarFeatureMatrix ω θNode)ᵀ)⁻¹ *ᵥ e
  have hUtx : (polarFeatureMatrix ω θNode)ᵀ *ᵥ x = e := by
    rw [Matrix.mulVec_mulVec, hUtmul, Matrix.one_mulVec]
  have hx : x ≠ 0 := by
    intro hx0
    have he0 : e = 0 := by
      rw [← hUtx, hx0, Matrix.mulVec_zero]
    have h1 : (1 : ℝ) = 0 := by
      simpa only [e, Pi.single_eq_same, Pi.zero_apply] using congrFun he0 r
    exact one_ne_zero h1
  have hquad : 0 < dotProduct x (gramMatrix a θNode *ᵥ x) :=
    hpos.dotProduct_mulVec_pos hx
  have hquad_eq : dotProduct x (gramMatrix a θNode *ᵥ x) = lam ℓ := by
    rw [hGeq, ← Matrix.mulVec_mulVec, hUtx, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hUtx]
    simp only [dotProduct, polarWeightMatrix, Matrix.mulVec_diagonal, e, Pi.single_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, r, polarWeightDiag_two_mul, mul_one]
  exact hquad_eq ▸ hquad

/-- Global positive semidefiniteness of the raised-cosine kernel induced by a Gram-matrix
factorization: under linear independence of `fun j ↦ a (θNode j)` and rank-consistent `lam₀`,
if `gramMatrix a θNode` agrees with `raisedCosineKernel lam₀ lam ω` at all node pairs, then
`raisedCosineKernel lam₀ lam ω` is positive semidefinite on all of `EuclideanSpace ℝ (Fin d)`. -/
theorem posSemidef_raisedCosineKernel_of_gram_eq {d K : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : EuclideanSpace ℝ (Fin d) → H} {θNode : Fin K → EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : Fin K ↦ a (θNode j)))
    {lam₀ : ℝ} (hK : IsConsistentDCWeight K lam₀)
    (lam : Fin (K / 2) → ℝ) (ω : Fin (K / 2) → EuclideanSpace ℝ (Fin d))
    (hgram : ∀ i j : Fin K,
      gramMatrix a θNode i j = raisedCosineKernel lam₀ lam ω (θNode i) (θNode j)) :
    (Matrix.of (raisedCosineKernel lam₀ lam ω)).PosSemidef := by
  refine posSemidef_raisedCosineKernel_of_nonneg lam₀ lam ω ?_ fun ℓ ↦
    (weights_pos_of_gram_eq hli hK hgram ℓ).le
  rcases Nat.even_or_odd K with hEven | hOdd
  · rw [(isConsistentDCWeight_even hEven).mp hK]
  · exact ((isConsistentDCWeight_odd hOdd).mp hK).le

end Papers.arxiv_2011_14452
