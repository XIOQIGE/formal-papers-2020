module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Krumm, Philipp A. Hoehn, Markus P.
   Mueller, "Quantum reference frame transformations as symmetries and the paradox of the third
   particle", Quantum 5, 530 (2021) (accepted 2021-06-18; arXiv:2011.01951, updated 2021-08-21),
   https://arxiv.org/abs/2011.01951, DOI: https://doi.org/10.22331/q-2021-08-27-530. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Algebra.Star.Subalgebra
public import Papers.arxiv_2011_01951.Defs

/-!
# Group-Averaging Projectors, Invariant Subalgebras, and State Equivalences

This module defines the coherent and incoherent group-averaging projectors, the operator
subalgebras $\mathcal{A}_{\mathrm{phys}}$, $\mathcal{A}_{\mathrm{alg}}$,
$\mathcal{A}_{\mathrm{inv}}$, and $\mathcal{A}'_{\mathrm{inv}}$, and symmetry and observational
state equivalences.

## Main declarations

* `Papers.arxiv_2011_01951.physProj`, `Papers.arxiv_2011_01951.physAvgSym`,
  `Papers.arxiv_2011_01951.physAvgGlobal`, `Papers.arxiv_2011_01951.physSuperop`,
  `Papers.arxiv_2011_01951.invTwirlSym`, `Papers.arxiv_2011_01951.invTwirlGlobal`,
  `Papers.arxiv_2011_01951.algProj`: coherent and incoherent group-averaging superoperators.
* `Papers.arxiv_2011_01951.invSubalgebra`, `Papers.arxiv_2011_01951.globalInvSubalgebra`,
  `Papers.arxiv_2011_01951.physSubalgebra`, `Papers.arxiv_2011_01951.algSubalgebra`:
  invariant, relational, and alignable-image operator subalgebras.
* `Papers.arxiv_2011_01951.SymEquiv`, `Papers.arxiv_2011_01951.PureSymEquiv`,
  `Papers.arxiv_2011_01951.ObsEquiv`: symmetry and observational state equivalences, together
  with `toEuclideanLin_one` and `toEuclideanLin_mul_apply`.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex`): `def_invobs`, `projector`,
  `DefEquivalence`, and
  $\mathcal{A}_{\mathrm{alg}}$ (`qrf.tex:825`).
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder

theorem toEuclideanLin_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ξ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) ξ = ξ := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]

private theorem toEuclideanLin_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ξ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (0 : Matrix ι ι ℂ) ξ = 0 := by
  ext x
  change ((0 : Matrix ι ι ℂ) *ᵥ ξ.ofLp) x = 0
  simp

theorem toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ξ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (A * B) ξ =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ξ) := by
  ext x
  change ((A * B) *ᵥ ξ.ofLp) x = (A *ᵥ (B *ᵥ ξ.ofLp)) x
  rw [Matrix.mulVec_mulVec]

/-- Two operators in `SystemMat G N` coincide whenever they agree on every character basis vector
$|\mathbf{j}; \chi\rangle$. -/
theorem eq_of_toEuclideanLin_charState_eq {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] {A B : SystemMat G N}
    (h : ∀ (j : Fin (N - 1) → G) (χ : MulChar G ℂ),
      Matrix.toEuclideanLin A (charState j χ) = Matrix.toEuclideanLin B (charState j χ)) :
    A = B := by
  apply Matrix.toEuclideanLin.injective
  ext ξ x
  have hξ := (charOrthonormalBasis G N).sum_repr ξ
  have hexp : ∑ p : (Fin (N - 1) → G) × MulChar G ℂ,
      ⟪charState p.1 p.2, ξ⟫_ℂ • charState p.1 p.2 = ξ := by
    simpa [OrthonormalBasis.repr_apply_apply] using hξ
  have hAB : Matrix.toEuclideanLin A ξ = Matrix.toEuclideanLin B ξ := by
    rw [← hexp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_smul, h p.1 p.2]
  exact congrArg (fun v : SystemSpace G N ↦ v x) hAB

theorem charState_mem_physSubspace {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (h : Fin (N - 1) → G) :
    charState h 1 ∈ physSubspace G N := by
  rw [physSubspace_def]
  exact Submodule.subset_span ⟨h, rfl⟩

theorem charState_mem_orthogonal_physSubspace {G : Type*} [CommGroup G] [Fintype G]
    {N : ℕ} [NeZero N] (h : Fin (N - 1) → G) {χ : MulChar G ℂ} (hχ : χ ≠ 1) :
    charState h χ ∈ (physSubspace G N)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [physSubspace_def] at hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨j, rfl⟩
    exact inner_charState_of_ne (Or.inr hχ.symm)
  · simp
  · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
  · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]

/-- Explicit eigenbasis projector $\sum_{\mathbf{h} \in \mathcal{G}^{N-1}}
|\mathbf{h}; \mathbf{1}\rangle\langle\mathbf{h}; \mathbf{1}|$ onto $\mathcal{H}_{\mathrm{phys}}$. -/
noncomputable def physProj (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) : SystemMat G N :=
  ∑ h : Fin (N - 1) → G, ketBra (charState h 1) (charState h 1)

theorem physProj_def (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) :
    physProj G N = ∑ h : Fin (N - 1) → G, ketBra (charState h 1) (charState h 1) := by
  rfl

@[simp]
theorem physProj_conjTranspose (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) :
    (physProj G N)ᴴ = physProj G N := by
  rw [physProj_def, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun h _ ↦ ketBra_conjTranspose _ _

@[simp]
theorem toEuclideanLin_physProj_charState {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (h : Fin (N - 1) → G) (χ : MulChar G ℂ) [Decidable (χ = 1)] :
    Matrix.toEuclideanLin (physProj G N) (charState h χ) =
      if χ = 1 then charState h 1 else 0 := by
  classical
  rw [physProj_def, map_sum, LinearMap.sum_apply, Finset.sum_eq_single h]
  · rw [toEuclideanLin_ketBra, inner_charState]
    by_cases hχ : χ = 1
    · subst hχ; simp
    · simp [Ne.symm hχ, hχ]
  · intro j _ hj
    rw [toEuclideanLin_ketBra, inner_charState_of_ne (Or.inl hj), zero_smul]
  · simp

theorem physProj_mul_physProj (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) [NeZero N] :
    physProj G N * physProj G N = physProj G N := by
  rw [physProj_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single h]
  · rw [ketBra_mul_ketBra, inner_charState_self, one_smul]
  · intro j _ hj
    rw [ketBra_mul_ketBra, inner_charState_of_ne (Or.inl hj.symm), zero_smul]
  · simp

theorem isStarProjection_physProj (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) [NeZero N] :
    IsStarProjection (physProj G N) :=
  isStarProjection_iff'.mpr ⟨physProj_mul_physProj G N, physProj_conjTranspose G N⟩

/-- Coherent group-averaging operator $\Pi_{\mathrm{phys}} =
\frac{1}{|\mathcal{U}_{\mathrm{sym}}|} \sum_{U \in \mathcal{U}_{\mathrm{sym}}} U$. -/
noncomputable def physAvgSym (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) : SystemMat G N :=
  ((Fintype.card {U : SystemMat G N // IsGSystemSymmetry U} : ℂ)⁻¹) •
    ∑ U : {U : SystemMat G N // IsGSystemSymmetry U}, U.1

theorem physAvgSym_def (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) :
    physAvgSym G N =
      ((Fintype.card {U : SystemMat G N // IsGSystemSymmetry U} : ℂ)⁻¹) •
        ∑ U : {U : SystemMat G N // IsGSystemSymmetry U}, U.1 := by
  rfl

/-- Coherent group-averaging operator $\Pi'_{\mathrm{phys}} =
\frac{1}{|\mathcal{G}|} \sum_{g \in \mathcal{G}} U_g^{\otimes N}$. -/
noncomputable def physAvgGlobal (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) :
    SystemMat G N :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, globalTransMat G N g

theorem physAvgGlobal_def (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) :
    physAvgGlobal G N = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, globalTransMat G N g := by
  rfl

/-- Relational compression superoperator $\hat\Pi_{\mathrm{phys}}(A) =
\Pi_{\mathrm{phys}} A \Pi_{\mathrm{phys}}$. -/
noncomputable def physSuperop (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) : SystemMat G N →ₗ[ℂ] SystemMat G N where
  toFun A := physAvgSym G N * A * physAvgSym G N
  map_add' A B := by simp [mul_add, add_mul]
  map_smul' c A := by simp

@[simp]
theorem physSuperop_apply {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (A : SystemMat G N) :
    physSuperop G N A = physAvgSym G N * A * physAvgSym G N := by
  rfl

/-- Projector $\Pi_{\mathbf{h}; \chi \neq \mathbf{1}} = \sum_{\chi \neq \mathbf{1}}
|\mathbf{h}; \chi\rangle\langle\mathbf{h}; \chi|$ onto the non-trivial character span within
$\mathcal{H}_{\mathbf{h}}$. -/
noncomputable def nonTrivSectorProj {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (h : Fin (N - 1) → G) : SystemMat G N :=
  let _ := Classical.decEq (MulChar G ℂ)
  ∑ χ ∈ Finset.univ.erase (1 : MulChar G ℂ), ketBra (charState h χ) (charState h χ)

theorem nonTrivSectorProj_def {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (h : Fin (N - 1) → G) :
    nonTrivSectorProj h =
      (let _ := Classical.decEq (MulChar G ℂ)
       ∑ χ ∈ Finset.univ.erase (1 : MulChar G ℂ), ketBra (charState h χ) (charState h χ)) := by
  rfl

@[simp]
theorem nonTrivSectorProj_conjTranspose {G : Type*} [CommGroup G] [Fintype G] {N : ℕ}
    (h : Fin (N - 1) → G) :
    (nonTrivSectorProj h)ᴴ = nonTrivSectorProj h := by
  classical
  let s : Finset (MulChar G ℂ) := Finset.univ.erase 1
  change (∑ χ ∈ s, ketBra (charState h χ) (charState h χ))ᴴ =
    ∑ χ ∈ s, ketBra (charState h χ) (charState h χ)
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun χ _ ↦ ketBra_conjTranspose _ _

theorem nonTrivSectorProj_mul_nonTrivSectorProj {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (h₁ h₂ : Fin (N - 1) → G) :
    nonTrivSectorProj h₁ * nonTrivSectorProj h₂ =
      if h₁ = h₂ then nonTrivSectorProj h₁ else 0 := by
  classical
  change (∑ χ₁ ∈ Finset.univ.erase (1 : MulChar G ℂ), ketBra (charState h₁ χ₁) (charState h₁ χ₁)) *
    (∑ χ₂ ∈ Finset.univ.erase (1 : MulChar G ℂ), ketBra (charState h₂ χ₂) (charState h₂ χ₂)) =
      if h₁ = h₂ then nonTrivSectorProj h₁ else 0
  by_cases hh : h₁ = h₂
  · subst hh
    simp only [↓reduceIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ₁ hχ₁ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single χ₁]
    · rw [ketBra_mul_ketBra, inner_charState_self, one_smul]
    · intro χ₂ _ hχ₂
      rw [ketBra_mul_ketBra, inner_charState_of_ne (Or.inr hχ₂.symm), zero_smul]
    · intro hnot; exact absurd hχ₁ hnot
  · simp only [hh, ↓reduceIte, Finset.sum_mul]
    refine Finset.sum_eq_zero fun χ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun χ₂ _ ↦ ?_
    rw [ketBra_mul_ketBra, inner_charState_of_ne (Or.inl hh), zero_smul]

@[simp]
theorem toEuclideanLin_nonTrivSectorProj_charState {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {N : ℕ} [NeZero N] (h j : Fin (N - 1) → G) (χ : MulChar G ℂ)
    [Decidable (h = j ∧ χ ≠ 1)] :
    Matrix.toEuclideanLin (nonTrivSectorProj h) (charState j χ) =
      if h = j ∧ χ ≠ 1 then charState j χ else 0 := by
  classical
  let s : Finset (MulChar G ℂ) := Finset.univ.erase 1
  change Matrix.toEuclideanLin
    (∑ χ' ∈ s, ketBra (charState h χ') (charState h χ')) (charState j χ) =
      if h = j ∧ χ ≠ 1 then charState j χ else 0
  rw [map_sum, LinearMap.sum_apply]
  by_cases hc : h = j ∧ χ ≠ 1
  · rcases hc with ⟨rfl, hχ⟩
    have hcond : (if h = h ∧ χ ≠ 1 then charState h χ else 0) = charState h χ := by simp [hχ]
    rw [hcond, Finset.sum_eq_single χ]
    · rw [toEuclideanLin_ketBra, inner_charState_self, one_smul]
    · intro χ' _ hχ'
      rw [toEuclideanLin_ketBra, inner_charState_of_ne (Or.inr hχ'), zero_smul]
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨hχ, Finset.mem_univ χ⟩) hnot
  · have hcond : (if h = j ∧ χ ≠ 1 then charState j χ else 0) = 0 := by simp [hc]
    rw [hcond]
    refine Finset.sum_eq_zero fun χ' hχ' ↦ ?_
    have hne1 : χ' ≠ 1 := (Finset.mem_erase.mp hχ').1
    have hdisj : h ≠ j ∨ χ' ≠ χ := by
      by_cases hh : h = j
      · right; rintro rfl; exact hc ⟨hh, hne1⟩
      · exact Or.inl hh
    rw [toEuclideanLin_ketBra, inner_charState_of_ne hdisj, zero_smul]

theorem physProj_add_sum_nonTrivSectorProj (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] :
    physProj G N + ∑ h : Fin (N - 1) → G, nonTrivSectorProj h = 1 := by
  classical
  refine eq_of_toEuclideanLin_charState_eq fun j χ ↦ ?_
  rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
    toEuclideanLin_physProj_charState, toEuclideanLin_one]
  by_cases hχ : χ = 1
  · subst hχ
    simp only [↓reduceIte]
    have hz : ∑ x : Fin (N - 1) → G,
        Matrix.toEuclideanLin (nonTrivSectorProj x) (charState j 1) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp
    rw [hz, add_zero]
  · simp only [hχ, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single j]
    · simp [hχ]
    · intro k _ hk; simp [hk]
    · simp

/-- Incoherent $\mathcal{U}_{\mathrm{sym}}$-twirling superoperator $\Pi_{\mathrm{inv}}$. -/
noncomputable def invTwirlSym (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) : SystemMat G N →ₗ[ℂ] SystemMat G N where
  toFun ρ :=
    ((Fintype.card {U : SystemMat G N // IsGSystemSymmetry U} : ℂ)⁻¹) •
      ∑ U : {U : SystemMat G N // IsGSystemSymmetry U}, conjAction U.1 ρ
  map_add' ρ₁ ρ₂ := by simp [conjAction_apply_eq, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by simp [conjAction_apply_eq, Finset.smul_sum, smul_comm c]

@[simp]
theorem invTwirlSym_apply {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} (ρ : SystemMat G N) :
    invTwirlSym G N ρ =
      ((Fintype.card {U : SystemMat G N // IsGSystemSymmetry U} : ℂ)⁻¹) •
        ∑ U : {U : SystemMat G N // IsGSystemSymmetry U}, conjAction U.1 ρ := by
  rfl

/-- Incoherent $\mathcal{G}$-twirling superoperator $\Pi'_{\mathrm{inv}}$. -/
noncomputable def invTwirlGlobal (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) :
    SystemMat G N →ₗ[ℂ] SystemMat G N where
  toFun ρ :=
    ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, conjAction (globalTransMat G N g) ρ
  map_add' ρ₁ ρ₂ := by simp [conjAction_apply_eq, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by simp [conjAction_apply_eq, Finset.smul_sum, smul_comm c]

@[simp]
theorem invTwirlGlobal_apply {G : Type*} [CommGroup G] [Fintype G] {N : ℕ} (ρ : SystemMat G N) :
    invTwirlGlobal G N ρ =
      ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, conjAction (globalTransMat G N g) ρ := by
  rfl

/-- The invariant subalgebra $\mathcal{A}_{\mathrm{inv}} =
\{ A \in \mathcal{L}(\mathcal{H}^{\otimes N}) \mid \forall U \in \mathcal{U}_{\mathrm{sym}},
U A = A U \}$. -/
noncomputable def invSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] : StarSubalgebra ℂ (SystemMat G N) where
  carrier := {A : SystemMat G N | ∀ U : SystemMat G N, IsGSystemSymmetry U → U * A = A * U}
  mul_mem' {A B} hA hB U hU := by rw [← mul_assoc, hA U hU, mul_assoc, hB U hU, mul_assoc]
  one_mem' _ _ := by simp
  add_mem' {A B} hA hB U hU := by rw [mul_add, add_mul, hA U hU, hB U hU]
  algebraMap_mem' c _ _ := by simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {A} hA U hU := by
    change U * Aᴴ = Aᴴ * U
    have h := congrArg Matrix.conjTranspose (hA Uᴴ (isGSystemSymmetry_conjTranspose hU))
    simpa [Matrix.conjTranspose_mul] using h.symm

@[simp]
theorem mem_invSubalgebra_iff {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {A : SystemMat G N} :
    A ∈ invSubalgebra G N ↔ ∀ U : SystemMat G N, IsGSystemSymmetry U → U * A = A * U := by
  rfl

/-- An invariant observable is a self-adjoint operator $A = A^\dagger \in
\mathcal{A}_{\mathrm{inv}}$. -/
def IsInvariantObservable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (A : SystemMat G N) : Prop :=
  A ∈ invSubalgebra G N ∧ A.IsHermitian

theorem isInvariantObservable_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] (A : SystemMat G N) :
    IsInvariantObservable A ↔ A ∈ invSubalgebra G N ∧ A.IsHermitian := by
  rfl

/-- The global-translation-invariant subalgebra $\mathcal{A}'_{\mathrm{inv}} =
\{ A \in \mathcal{L}(\mathcal{H}^{\otimes N}) \mid \forall g \in \mathcal{G},
U_g^{\otimes N} A = A U_g^{\otimes N} \}$. -/
noncomputable def globalInvSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) : StarSubalgebra ℂ (SystemMat G N) where
  carrier := {A : SystemMat G N |
    ∀ g : G, globalTransMat G N g * A = A * globalTransMat G N g}
  mul_mem' {A B} hA hB g := by rw [← mul_assoc, hA g, mul_assoc, hB g, mul_assoc]
  one_mem' _ := by simp
  add_mem' {A B} hA hB g := by rw [mul_add, add_mul, hA g, hB g]
  algebraMap_mem' c _ := by simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {A} hA g := by
    change globalTransMat G N g * Aᴴ = Aᴴ * globalTransMat G N g
    have h := congrArg Matrix.conjTranspose (hA g⁻¹)
    simpa [Matrix.conjTranspose_mul] using h.symm

@[simp]
theorem mem_globalInvSubalgebra_iff {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} {A : SystemMat G N} :
    A ∈ globalInvSubalgebra G N ↔
      ∀ g : G, globalTransMat G N g * A = A * globalTransMat G N g := by
  rfl

/-- The relational operator subalgebra $\mathcal{A}_{\mathrm{phys}}$ consisting of operators fully
supported on the relational subspace $\mathcal{H}_{\mathrm{phys}}$. -/
noncomputable def physSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (N : ℕ) :
    NonUnitalStarSubalgebra ℂ (SystemMat G N) where
  carrier := {A : SystemMat G N |
    (∀ ψ : SystemSpace G N, Matrix.toEuclideanLin A ψ ∈ physSubspace G N) ∧
    (∀ ψ ∈ (physSubspace G N)ᗮ, Matrix.toEuclideanLin A ψ = 0)}
  mul_mem' {A B} hA hB := by
    refine ⟨fun ψ ↦ ?_, fun ψ hψ ↦ ?_⟩
    · rw [toEuclideanLin_mul_apply]
      exact hA.1 (Matrix.toEuclideanLin B ψ)
    · rw [toEuclideanLin_mul_apply, hB.2 ψ hψ, map_zero]
  zero_mem' :=
    ⟨fun ψ ↦ by rw [toEuclideanLin_zero]; exact (physSubspace G N).zero_mem,
     fun ψ _ ↦ toEuclideanLin_zero ψ⟩
  add_mem' {A B} hA hB :=
    ⟨fun ψ ↦ by rw [map_add, LinearMap.add_apply]; exact add_mem (hA.1 ψ) (hB.1 ψ),
     fun ψ hψ ↦ by rw [map_add, LinearMap.add_apply, hA.2 ψ hψ, hB.2 ψ hψ, add_zero]⟩
  smul_mem' c {A} hA :=
    ⟨fun ψ ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hA.1 ψ),
     fun ψ hψ ↦ by rw [map_smul, LinearMap.smul_apply, hA.2 ψ hψ, smul_zero]⟩
  star_mem' {A} hA := by
    change (∀ ψ, Matrix.toEuclideanLin Aᴴ ψ ∈ physSubspace G N) ∧
      ∀ ψ ∈ (physSubspace G N)ᗮ, Matrix.toEuclideanLin Aᴴ ψ = 0
    refine ⟨fun ψ ↦ ?_, fun ψ hψ ↦ ?_⟩
    · rw [← Submodule.orthogonal_orthogonal (physSubspace G N)]
      refine (Submodule.mem_orthogonal _ _).mpr fun φ hφ ↦ ?_
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        hA.2 φ hφ, inner_zero_left]
    · refine ext_inner_left ℂ fun φ ↦ ?_
      rw [inner_zero_right, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal (physSubspace G N) ψ).mp hψ _ (hA.1 φ)

@[simp]
theorem mem_physSubalgebra_iff {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ}
    {A : SystemMat G N} :
    A ∈ physSubalgebra G N ↔
      (∀ ψ : SystemSpace G N, Matrix.toEuclideanLin A ψ ∈ physSubspace G N) ∧
      (∀ ψ ∈ (physSubspace G N)ᗮ, Matrix.toEuclideanLin A ψ = 0) := by
  rfl

theorem physProj_mem_physSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) :
    physProj G N ∈ physSubalgebra G N := by
  rw [mem_physSubalgebra_iff]
  refine ⟨fun ψ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [physProj_def, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun h _ ↦ ?_
    rw [toEuclideanLin_ketBra]
    exact Submodule.smul_mem _ _ (charState_mem_physSubspace h)
  · rw [physProj_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [toEuclideanLin_ketBra,
      (Submodule.mem_orthogonal _ _).mp hψ _ (charState_mem_physSubspace h), zero_smul]

theorem mul_nonTrivSectorProj_eq_zero_of_mem_physSubalgebra {G : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] {N : ℕ} [NeZero N] {A : SystemMat G N}
    (hA : A ∈ physSubalgebra G N) (h : Fin (N - 1) → G) :
    A * nonTrivSectorProj h = 0 := by
  classical
  refine eq_of_toEuclideanLin_charState_eq fun j χ ↦ ?_
  rw [toEuclideanLin_mul_apply, toEuclideanLin_nonTrivSectorProj_charState, toEuclideanLin_zero]
  by_cases hc : h = j ∧ χ ≠ 1
  · have hcond : (if h = j ∧ χ ≠ 1 then charState j χ else 0) = charState j χ := by simp [hc]
    rw [hcond]
    exact (mem_physSubalgebra_iff.mp hA).2 _ (charState_mem_orthogonal_physSubspace j hc.2)
  · have hcond : (if h = j ∧ χ ≠ 1 then charState j χ else 0) = 0 := by simp [hc]
    rw [hcond, map_zero]

theorem nonTrivSectorProj_mul_eq_zero_of_mem_physSubalgebra {G : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] {N : ℕ} [NeZero N] {A : SystemMat G N}
    (hA : A ∈ physSubalgebra G N) (h : Fin (N - 1) → G) :
    nonTrivSectorProj h * A = 0 := by
  rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_mul, nonTrivSectorProj_conjTranspose,
    Matrix.conjTranspose_zero]
  exact mul_nonTrivSectorProj_eq_zero_of_mem_physSubalgebra (star_mem hA) h

/-- The alignable-image subalgebra $\mathcal{A}_{\mathrm{alg}} =
\{ A_{\mathrm{phys}} + \sum_{\mathbf{h} \in \mathcal{G}^{N-1}} a_{\mathbf{h}}
\Pi_{\mathbf{h}; \chi \neq \mathbf{1}} \mid A_{\mathrm{phys}} \in \mathcal{A}_{\mathrm{phys}},
a_{\mathbf{h}} \in \mathbb{C} \}$. -/
noncomputable def algSubalgebra (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) [NeZero N] : StarSubalgebra ℂ (SystemMat G N) where
  carrier := {A : SystemMat G N |
    ∃ B ∈ physSubalgebra G N, ∃ a : (Fin (N - 1) → G) → ℂ,
      A = B + ∑ h : Fin (N - 1) → G, a h • nonTrivSectorProj h}
  mul_mem' {A₁ A₂} h₁ h₂ := by
    classical
    rcases h₁ with ⟨B₁, hB₁, a₁, rfl⟩
    rcases h₂ with ⟨B₂, hB₂, a₂, rfl⟩
    refine ⟨B₁ * B₂, mul_mem hB₁ hB₂, fun h ↦ a₁ h * a₂ h, ?_⟩
    have hB₁P : B₁ * ∑ h, a₂ h • nonTrivSectorProj h = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun h _ ↦ by
        rw [mul_smul_comm, mul_nonTrivSectorProj_eq_zero_of_mem_physSubalgebra hB₁, smul_zero]
    have hPB₂ : (∑ h, a₁ h • nonTrivSectorProj h) * B₂ = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun h _ ↦ by
        rw [smul_mul_assoc, nonTrivSectorProj_mul_eq_zero_of_mem_physSubalgebra hB₂, smul_zero]
    have hPP : (∑ h, a₁ h • nonTrivSectorProj h) * (∑ j, a₂ j • nonTrivSectorProj j) =
        ∑ h, (a₁ h * a₂ h) • nonTrivSectorProj h := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single h]
      · rw [smul_mul_smul_comm, nonTrivSectorProj_mul_nonTrivSectorProj]
        simp
      · intro j _ hj
        rw [smul_mul_smul_comm, nonTrivSectorProj_mul_nonTrivSectorProj]
        simp [hj.symm]
      · simp
    calc
      (B₁ + ∑ h, a₁ h • nonTrivSectorProj h) * (B₂ + ∑ j, a₂ j • nonTrivSectorProj j)
        = B₁ * B₂ + B₁ * (∑ j, a₂ j • nonTrivSectorProj j) +
            ((∑ h, a₁ h • nonTrivSectorProj h) * B₂ +
              (∑ h, a₁ h • nonTrivSectorProj h) * (∑ j, a₂ j • nonTrivSectorProj j)) := by
            noncomm_ring
      _ = B₁ * B₂ + ∑ h, (a₁ h * a₂ h) • nonTrivSectorProj h := by
            rw [hB₁P, hPB₂, hPP, add_zero, zero_add]
  one_mem' := by
    refine ⟨physProj G N, physProj_mem_physSubalgebra G N, fun _ ↦ 1, ?_⟩
    simpa using (physProj_add_sum_nonTrivSectorProj G N).symm
  add_mem' {A₁ A₂} h₁ h₂ := by
    rcases h₁ with ⟨B₁, hB₁, a₁, rfl⟩
    rcases h₂ with ⟨B₂, hB₂, a₂, rfl⟩
    refine ⟨B₁ + B₂, add_mem hB₁ hB₂, fun h ↦ a₁ h + a₂ h, ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  algebraMap_mem' c := by
    refine ⟨c • physProj G N, SMulMemClass.smul_mem c (physProj_mem_physSubalgebra G N),
      fun _ ↦ c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, ← physProj_add_sum_nonTrivSectorProj G N, smul_add,
      Finset.smul_sum]
  star_mem' {A} hA := by
    rcases hA with ⟨B, hB, a, rfl⟩
    refine ⟨Bᴴ, star_mem hB, fun h ↦ star (a h), ?_⟩
    change (B + ∑ h, a h • nonTrivSectorProj h)ᴴ = _
    simp [Matrix.conjTranspose_sum]

@[simp]
theorem mem_algSubalgebra_iff {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {A : SystemMat G N} :
    A ∈ algSubalgebra G N ↔
      ∃ B ∈ physSubalgebra G N, ∃ a : (Fin (N - 1) → G) → ℂ,
        A = B + ∑ h : Fin (N - 1) → G, a h • nonTrivSectorProj h := by
  rfl

/-- Hilbert-Schmidt orthogonal projection $\Pi_{\mathrm{alg}}$ onto $\mathcal{A}_{\mathrm{alg}}$. -/
noncomputable def algProj (G : Type*) [CommGroup G] [Fintype G] (N : ℕ) :
    SystemMat G N →ₗ[ℂ] SystemMat G N where
  toFun X :=
    physProj G N * X * physProj G N +
      if Fintype.card G ≤ 1 then 0
      else ∑ h : Fin (N - 1) → G,
        ((((Fintype.card G : ℂ) - 1)⁻¹ * (nonTrivSectorProj h * X).trace) • nonTrivSectorProj h)
  map_add' X Y := by
    split_ifs <;>
      simp [mul_add, add_mul, Matrix.trace_add, add_smul, Finset.sum_add_distrib,
        add_add_add_comm]
  map_smul' c X := by
    split_ifs
    · simp [mul_smul_comm, smul_mul_assoc]
    · simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
        smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [smul_smul]; ring_nf

theorem algProj_apply {G : Type*} [CommGroup G] [Fintype G] {N : ℕ} (X : SystemMat G N) :
    algProj G N X =
      physProj G N * X * physProj G N +
        if Fintype.card G ≤ 1 then 0
        else ∑ h : Fin (N - 1) → G,
          ((((Fintype.card G : ℂ) - 1)⁻¹ * (nonTrivSectorProj h * X).trace) •
            nonTrivSectorProj h) := by
  rfl

/-- Symmetry equivalence $\rho \simeq \sigma$: $\sigma = U \rho U^\dagger$ for some
$U \in \mathcal{U}_{\mathrm{sym}}$. -/
def SymEquiv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ}
    (ρ σ : SystemMat G N) : Prop :=
  ∃ U : SystemMat G N, IsGSystemSymmetry U ∧ σ = conjAction U ρ

theorem symEquiv_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ}
    (ρ σ : SystemMat G N) :
    SymEquiv ρ σ ↔ ∃ U : SystemMat G N, IsGSystemSymmetry U ∧ σ = conjAction U ρ := by
  rfl

/-- Pure-state symmetry equivalence $|\psi\rangle \simeq |\psi'\rangle$:
$|\psi'\rangle = U|\psi\rangle$ for some $U \in \mathcal{U}_{\mathrm{sym}}^*$. -/
def PureSymEquiv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ}
    (ψ ψ' : SystemSpace G N) : Prop :=
  ∃ U : SystemMat G N, IsPhaseSymmetry U ∧ ψ' = Matrix.toEuclideanLin U ψ

theorem pureSymEquiv_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ}
    (ψ ψ' : SystemSpace G N) :
    PureSymEquiv ψ ψ' ↔
      ∃ U : SystemMat G N, IsPhaseSymmetry U ∧ ψ' = Matrix.toEuclideanLin U ψ := by
  rfl

/-- Observational equivalence $\rho \sim \sigma$: identical expectation values
$\mathrm{tr}(A\rho) = \mathrm{tr}(A\sigma)$ on all invariant observables $A = A^\dagger \in
\mathcal{A}_{\mathrm{inv}}$. -/
def ObsEquiv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} [NeZero N]
    (ρ σ : SystemMat G N) : Prop :=
  ∀ A : SystemMat G N, IsInvariantObservable A → (A * ρ).trace = (A * σ).trace

theorem obsEquiv_def {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} [NeZero N]
    (ρ σ : SystemMat G N) :
    ObsEquiv ρ σ ↔
      ∀ A : SystemMat G N, IsInvariantObservable A → (A * ρ).trace = (A * σ).trace := by
  rfl

theorem obsEquiv_iff_forall_invSubalgebra {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {N : ℕ} [NeZero N] {ρ σ : SystemMat G N} :
    ObsEquiv ρ σ ↔ ∀ A ∈ invSubalgebra G N, (A * ρ).trace = (A * σ).trace := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ h A hA.1⟩
  let B₁ : SystemMat G N := (2⁻¹ : ℂ) • (A + Aᴴ)
  let B₂ : SystemMat G N := (2⁻¹ * Complex.I : ℂ) • (Aᴴ - A)
  have hAstar : Aᴴ ∈ invSubalgebra G N := star_mem hA
  have hB₁ : IsInvariantObservable B₁ := by
    refine ⟨Subalgebra.smul_mem _ (add_mem hA hAstar) _, ?_⟩
    ext i j; simp [B₁, add_comm]
  have hB₂ : IsInvariantObservable B₂ := by
    refine ⟨Subalgebra.smul_mem _ (sub_mem hAstar hA) _, ?_⟩
    ext i j; simp [B₂, sub_eq_add_neg]; ring
  have hdecomp : A = B₁ + Complex.I • B₂ := by
    ext i j
    simp only [B₁, B₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI2 : (Complex.I : ℂ) * (2⁻¹ * Complex.I) = -(2⁻¹ : ℂ) := by
      calc
        Complex.I * (2⁻¹ * Complex.I) = 2⁻¹ * (Complex.I * Complex.I) := by ring
        _ = -(2⁻¹ : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [← mul_assoc, hI2]; ring
  calc
    (A * ρ).trace = ((B₁ + Complex.I • B₂) * ρ).trace := by rw [hdecomp]
    _ = (B₁ * ρ).trace + Complex.I * (B₂ * ρ).trace := by
          rw [add_mul, Matrix.trace_add, smul_mul_assoc Complex.I B₂,
            Matrix.trace_smul, smul_eq_mul]
    _ = (B₁ * σ).trace + Complex.I * (B₂ * σ).trace := by rw [h B₁ hB₁, h B₂ hB₂]
    _ = ((B₁ + Complex.I • B₂) * σ).trace := by
          rw [add_mul, Matrix.trace_add, smul_mul_assoc Complex.I B₂,
            Matrix.trace_smul, smul_eq_mul]
    _ = (A * σ).trace := by rw [← hdecomp]

end Papers.arxiv_2011_01951
