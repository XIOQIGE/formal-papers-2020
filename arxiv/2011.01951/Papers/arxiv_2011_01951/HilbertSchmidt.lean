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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Hilbert Spaces, Ket-Bra Operators, and Hilbert-Schmidt Duality

This module sets up the finite-dimensional Hilbert-space and matrix-operator infrastructure for
$N$-particle quantum systems over a finite configuration space $\mathcal{G}$: the single-particle
space $\ell^2(\mathcal{G})$, the $N$-particle space $\ell^2(\mathcal{G}^N)$ and its canonical
identification with $\ell^2(\mathcal{G})^{\otimes N}$, classical configuration kets, rank-one
ket-bra matrices $|\psi\rangle\langle\varphi|$, unitary conjugation channels, and the
Hilbert-Schmidt inner product and adjoint.

## Main declarations

* `Papers.arxiv_2011_01951.ParticleSpace`, `Papers.arxiv_2011_01951.SystemSpace`,
  `Papers.arxiv_2011_01951.SystemMat`: canonical Hilbert spaces and operator algebras.
* `Papers.arxiv_2011_01951.piTensorSystemEquiv`: canonical linear equivalence between
  $\bigotimes_{i < N} \ell^2(\mathcal{G})$ and `SystemSpace G N`.
* `Papers.arxiv_2011_01951.configKet`, `Papers.arxiv_2011_01951.ketBra`: classical
  configuration basis vectors $|\mathbf{x}\rangle$ and rank-one matrices
  $|\psi\rangle\langle\varphi|$.
* `Papers.arxiv_2011_01951.hsInner`, `Papers.arxiv_2011_01951.hsAdjoint`: Hilbert-Schmidt
  inner product $\langle A, B\rangle_{\mathrm{HS}} = \mathrm{tr}(A^\dagger B)$ and adjoint
  superoperator $\Phi^\dagger$.
* `Papers.arxiv_2011_01951.permMat`, `Papers.arxiv_2011_01951.conjAction`,
  `Papers.arxiv_2011_01951.conjChannel`: unitary permutation matrices and unitary conjugation.

## Source correspondence

* `arXiv:2011.01951` (*Quantum* 5, 530 (2021)) (`qrf.tex`): `DefGSystem` Hilbert space
  $\mathcal{H}^{\otimes N}$,
  Hilbert-Schmidt inner product (`SubsecGroupAveraging`, `Section:Paradox`), `def_trel`.
-/

public section

namespace Papers.arxiv_2011_01951

open scoped InnerProductSpace Matrix ComplexOrder TensorProduct

/-- The single-particle Hilbert space $\mathcal{H} = \ell^2(\mathcal{G})$ over `G`. -/
abbrev ParticleSpace (G : Type*) : Type _ :=
  EuclideanSpace ℂ G

/-- The $N$-particle kinematical Hilbert space $\mathcal{H}^{\otimes N} \cong \ell^2(\mathcal{G}^N)$
indexed by $N$-tuples of configurations in `G`. -/
abbrev SystemSpace (G : Type*) (N : ℕ) : Type _ :=
  EuclideanSpace ℂ (Fin N → G)

/-- The *-algebra of linear operators $\mathcal{L}(\mathcal{H}^{\otimes N})$ represented in the
distinguished configuration basis of $\mathcal{G}^N$. -/
abbrev SystemMat (G : Type*) (N : ℕ) : Type _ :=
  Matrix (Fin N → G) (Fin N → G) ℂ

/-- Canonical linear isomorphism identifying $\bigotimes_{i < N} \ell^2(\mathcal{G})$ with
`SystemSpace G N`. -/
noncomputable def piTensorSystemEquiv (G : Type*) [Fintype G] (N : ℕ) :
    (⨂[ℂ] (_ : Fin N), ParticleSpace G) ≃ₗ[ℂ] SystemSpace G N :=
  (Basis.piTensorProduct fun _ : Fin N ↦
    (EuclideanSpace.basisFun G ℂ).toBasis).equiv
      (EuclideanSpace.basisFun (Fin N → G) ℂ).toBasis (Equiv.refl _)

/-- The $N$-particle classical configuration basis vector
$|g_1, \dots, g_N\rangle \in \mathcal{H}^{\otimes N}$. -/
noncomputable def configKet {G : Type*} {N : ℕ} (x : Fin N → G) : SystemSpace G N :=
  let _ := Classical.decEq (Fin N → G)
  EuclideanSpace.single x 1

theorem configKet_def {G : Type*} {N : ℕ} (x : Fin N → G) :
    configKet x =
      (let _ := Classical.decEq (Fin N → G)
       EuclideanSpace.single x 1) := by
  rfl

@[simp]
theorem configKet_apply_self {G : Type*} {N : ℕ} (x : Fin N → G) :
    configKet x x = 1 := by
  classical
  simp [configKet_def]

theorem configKet_apply_of_ne {G : Type*} {N : ℕ} {x y : Fin N → G} (h : y ≠ x) :
    configKet x y = 0 := by
  classical
  simp [configKet_def, h]

theorem configKet_apply {G : Type*} [DecidableEq G] {N : ℕ} (x y : Fin N → G) :
    configKet x y = if y = x then 1 else 0 := by
  by_cases h : y = x
  · subst h; simp
  · simp [configKet_apply_of_ne h, h]

@[simp]
theorem inner_configKet_left {G : Type*} [Fintype G] {N : ℕ}
    (x : Fin N → G) (ψ : SystemSpace G N) :
    ⟪configKet x, ψ⟫_ℂ = ψ x := by
  classical
  rw [PiLp.inner_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [configKet_apply_of_ne hy]
  · simp

@[simp]
theorem inner_configKet_right {G : Type*} [Fintype G] {N : ℕ}
    (ψ : SystemSpace G N) (x : Fin N → G) :
    ⟪ψ, configKet x⟫_ℂ = star (ψ x) := by
  rw [← inner_conj_symm, inner_configKet_left]
  rfl

theorem inner_configKet_self {G : Type*} [Fintype G] {N : ℕ} (x : Fin N → G) :
    ⟪configKet x, configKet x⟫_ℂ = 1 := by
  rw [inner_configKet_left, configKet_apply_self]

theorem inner_configKet_of_ne {G : Type*} [Fintype G] {N : ℕ} {x y : Fin N → G} (h : x ≠ y) :
    ⟪configKet x, configKet y⟫_ℂ = 0 := by
  rw [inner_configKet_left, configKet_apply_of_ne h]

@[simp]
theorem norm_configKet {G : Type*} [Fintype G] {N : ℕ} (x : Fin N → G) :
    ‖configKet x‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_configKet_self]
  simp

theorem sum_smul_configKet {G : Type*} [Fintype G] {N : ℕ} (ψ : SystemSpace G N) :
    (∑ x : Fin N → G, ψ x • configKet x) = ψ := by
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [inner_smul_right]

theorem configKet_injective {G : Type*} {N : ℕ} :
    Function.Injective (configKet (G := G) (N := N)) := by
  intro x y h
  by_contra hne
  have h1 : configKet x x = configKet y x := congrArg (fun v ↦ v x) h
  rw [configKet_apply_self, configKet_apply_of_ne hne] at h1
  exact one_ne_zero h1

/-- Rank-one operator $|\psi\rangle\langle\varphi|$ on `EuclideanSpace ℂ ι`. -/
def ketBra {ι : Type*} (ψ φ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun x y ↦ ψ x * star (φ y)

theorem ketBra_def {ι : Type*} (ψ φ : EuclideanSpace ℂ ι) :
    ketBra ψ φ = Matrix.of fun x y ↦ ψ x * star (φ y) := by
  rfl

@[simp]
theorem ketBra_apply {ι : Type*} (ψ φ : EuclideanSpace ℂ ι) (x y : ι) :
    ketBra ψ φ x y = ψ x * star (φ y) := by
  rfl

@[simp]
theorem ketBra_conjTranspose {ι : Type*} (ψ φ : EuclideanSpace ℂ ι) :
    (ketBra ψ φ)ᴴ = ketBra φ ψ := by
  ext x y; simp [ketBra_apply, mul_comm]

@[simp]
theorem ketBra_zero_left {ι : Type*} (φ : EuclideanSpace ℂ ι) :
    ketBra 0 φ = 0 := by
  ext x y; simp

@[simp]
theorem ketBra_zero_right {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    ketBra ψ 0 = 0 := by
  ext x y; simp

theorem ketBra_add_left {ι : Type*} (ψ₁ ψ₂ φ : EuclideanSpace ℂ ι) :
    ketBra (ψ₁ + ψ₂) φ = ketBra ψ₁ φ + ketBra ψ₂ φ := by
  ext x y; simp [add_mul]

theorem ketBra_add_right {ι : Type*} (ψ φ₁ φ₂ : EuclideanSpace ℂ ι) :
    ketBra ψ (φ₁ + φ₂) = ketBra ψ φ₁ + ketBra ψ φ₂ := by
  ext x y; simp [mul_add]

theorem ketBra_smul_left {ι : Type*} (c : ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    ketBra (c • ψ) φ = c • ketBra ψ φ := by
  ext x y; simp [mul_assoc]

theorem ketBra_smul_right {ι : Type*} (c : ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    ketBra ψ (c • φ) = star c • ketBra ψ φ := by
  ext x y; simp [mul_left_comm]

@[simp]
theorem toEuclideanLin_ketBra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ φ ξ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (ketBra ψ φ) ξ = ⟪φ, ξ⟫_ℂ • ψ := by
  ext x
  change (ketBra ψ φ *ᵥ ξ.ofLp) x = (⟪φ, ξ⟫_ℂ • ψ).ofLp x
  rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
  simp [ketBra_apply, Finset.mul_sum, mul_comm, mul_left_comm]

@[simp]
theorem ketBra_mul_ketBra {ι : Type*} [Fintype ι]
    (ψ₁ φ₁ ψ₂ φ₂ : EuclideanSpace ℂ ι) :
    ketBra ψ₁ φ₁ * ketBra ψ₂ φ₂ = ⟪φ₁, ψ₂⟫_ℂ • ketBra ψ₁ φ₂ := by
  ext x y
  rw [Matrix.mul_apply, PiLp.inner_apply]
  simp only [ketBra_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    ∑ z : ι, ψ₁ x * star (φ₁ z) * (ψ₂ z * star (φ₂ y)) =
        (∑ z : ι, ψ₂ z * star (φ₁ z)) * (ψ₁ x * star (φ₂ y)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    _ = (∑ z : ι, ψ₂ z * (starRingEnd ℂ) (φ₁ z)) * (ψ₁ x * star (φ₂ y)) := rfl

theorem mul_ketBra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    A * ketBra ψ φ = ketBra (Matrix.toEuclideanLin A ψ) φ := by
  ext x y
  rw [Matrix.mul_apply, ketBra_apply]
  change (∑ z : ι, A x z * (ψ z * star (φ y))) = (A *ᵥ ψ.ofLp) x * star (φ y)
  rw [Matrix.mulVec, dotProduct]
  simp [Finset.sum_mul, mul_assoc]

theorem ketBra_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ φ : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    ketBra ψ φ * A = ketBra ψ (Matrix.toEuclideanLin Aᴴ φ) := by
  rw [← Matrix.conjTranspose_inj, Matrix.conjTranspose_mul, ketBra_conjTranspose,
    mul_ketBra, ketBra_conjTranspose]

@[simp]
theorem trace_ketBra {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    (ketBra ψ φ).trace = ⟪φ, ψ⟫_ℂ := by
  rw [Matrix.trace, PiLp.inner_apply]
  simp [ketBra_apply]

theorem posSemidef_ketBra_self {ι : Type*} [Finite ι] (ψ : EuclideanSpace ℂ ι) :
    (ketBra ψ ψ).PosSemidef := by
  have _ := Fintype.ofFinite ι
  have h : ketBra ψ ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
    ext x y; simp [ketBra_apply, Matrix.vecMulVec_apply]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star ψ.ofLp

theorem isDensityMatrix_ketBra_self {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : (ketBra ψ ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨posSemidef_ketBra_self ψ, ?_⟩
  rw [trace_ketBra, inner_self_eq_norm_sq_to_K, hψ]
  simp

theorem isStarProjection_ketBra_self {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) : IsStarProjection (ketBra ψ ψ) := by
  rw [isStarProjection_iff']
  refine ⟨?_, ketBra_conjTranspose ψ ψ⟩
  rw [ketBra_mul_ketBra, inner_self_eq_norm_sq_to_K, hψ]
  simp

/-- Unitary matrix of a permutation `σ : ι ≃ ι` acting by $|x\rangle \mapsto |\sigma(x)\rangle$. -/
noncomputable def permMat {ι : Type*} (σ : ι ≃ ι) : Matrix ι ι ℂ :=
  let _ := Classical.decEq ι
  Matrix.of fun x y ↦ if x = σ y then 1 else 0

@[simp]
theorem toEuclideanLin_permMat_configKet {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (σ : (Fin N → G) ≃ (Fin N → G)) (x : Fin N → G) :
    Matrix.toEuclideanLin (permMat σ) (configKet x) = configKet (σ x) := by
  ext y
  change (permMat σ *ᵥ (configKet x).ofLp) y = (configKet (σ x)).ofLp y
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [permMat, configKet_apply]
  · intro z _ hzx; simp [configKet_apply_of_ne hzx]
  · simp

@[simp]
theorem permMat_one {ι : Type*} [DecidableEq ι] :
    permMat (Equiv.refl ι) = (1 : Matrix ι ι ℂ) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [permMat]
  · simp [permMat, h]

theorem permMat_trans {ι : Type*} [Fintype ι] (σ₁ σ₂ : ι ≃ ι) :
    permMat (σ₁.trans σ₂) = permMat σ₂ * permMat σ₁ := by
  classical
  ext x z
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ₁ z)]
  · by_cases h : x = σ₂ (σ₁ z)
    · simp [permMat, h]
    · simp [permMat, h]
  · intro y _ hy; simp [permMat, hy]
  · simp

theorem permMat_conjTranspose {ι : Type*} (σ : ι ≃ ι) :
    (permMat σ)ᴴ = permMat σ.symm := by
  classical
  ext x y; simp [permMat, σ.eq_symm_apply, eq_comm]

theorem permMat_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) :
    permMat σ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  calc
    permMat σ * (permMat σ)ᴴ = permMat σ * permMat σ.symm := by rw [permMat_conjTranspose]
    _ = permMat (σ.symm.trans σ) := (permMat_trans σ.symm σ).symm
    _ = 1 := by simp [permMat_one]

/-- Unitary conjugation action $\rho \mapsto U \rho U^\dagger$ on operators. -/
def conjAction {ι : Type*} [Fintype ι] (U ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  U * ρ * Uᴴ

@[simp]
theorem conjAction_apply_eq {ι : Type*} [Fintype ι] (U ρ : Matrix ι ι ℂ) :
    conjAction U ρ = U * ρ * Uᴴ := by
  rfl

/-- Linear conjugation channel $\rho \mapsto U \rho U^\dagger$. -/
def conjChannel {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun ρ := conjAction U ρ
  map_add' ρ₁ ρ₂ := by simp [conjAction, mul_add, add_mul]
  map_smul' c ρ := by simp [conjAction, mul_smul_comm, smul_mul_assoc]

@[simp]
theorem conjChannel_apply {ι : Type*} [Fintype ι] (U ρ : Matrix ι ι ℂ) :
    conjChannel U ρ = conjAction U ρ := by
  rfl

/-- The Hilbert-Schmidt inner product $\langle A, B\rangle_{\mathrm{HS}} = \mathrm{tr}(A^\dagger B)$
on matrices over $\mathbb{C}$. -/
def hsInner {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : ℂ :=
  (Aᴴ * B).trace

theorem hsInner_def {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsInner A B = (Aᴴ * B).trace := by
  rfl

@[simp]
theorem hsInner_zero_left {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) :
    hsInner 0 B = 0 := by
  simp [hsInner_def]

@[simp]
theorem hsInner_zero_right {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    hsInner A 0 = 0 := by
  simp [hsInner_def]

theorem hsInner_add_left {ι : Type*} [Fintype ι] (A₁ A₂ B : Matrix ι ι ℂ) :
    hsInner (A₁ + A₂) B = hsInner A₁ B + hsInner A₂ B := by
  simp [hsInner_def, add_mul, Matrix.trace_add]

theorem hsInner_add_right {ι : Type*} [Fintype ι] (A B₁ B₂ : Matrix ι ι ℂ) :
    hsInner A (B₁ + B₂) = hsInner A B₁ + hsInner A B₂ := by
  simp [hsInner_def, mul_add, Matrix.trace_add]

theorem hsInner_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (A B : Matrix ι ι ℂ) :
    hsInner (c • A) B = star c * hsInner A B := by
  simp [hsInner_def, Matrix.conjTranspose_smul, smul_mul_assoc]

theorem hsInner_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (A B : Matrix ι ι ℂ) :
    hsInner A (c • B) = c * hsInner A B := by
  simp [hsInner_def, mul_smul_comm]

theorem hsInner_conj_symm {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    star (hsInner A B) = hsInner B A := by
  rw [hsInner_def, hsInner_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

@[simp]
theorem hsInner_self_eq_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} :
    hsInner A A = 0 ↔ A = 0 := by
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff

theorem hsInner_ketBra_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ φ : EuclideanSpace ℂ ι) (B : Matrix ι ι ℂ) :
    hsInner (ketBra ψ φ) B = ⟪ψ, Matrix.toEuclideanLin B φ⟫_ℂ := by
  rw [hsInner_def, ketBra_conjTranspose, ← Matrix.trace_mul_comm, mul_ketBra, trace_ketBra]

theorem hsInner_ketBra {ι : Type*} [Fintype ι]
    (ψ₁ φ₁ ψ₂ φ₂ : EuclideanSpace ℂ ι) :
    hsInner (ketBra ψ₁ φ₁) (ketBra ψ₂ φ₂) = ⟪ψ₁, ψ₂⟫_ℂ * ⟪φ₂, φ₁⟫_ℂ := by
  classical
  rw [hsInner_ketBra_left, toEuclideanLin_ketBra, inner_smul_right, mul_comm]

theorem eq_of_forall_hsInner_left {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (h : ∀ X : Matrix ι ι ℂ, hsInner X A = hsInner X B) : A = B := by
  have h0 : hsInner (A - B) (A - B) = 0 := by
    rw [hsInner_def, mul_sub, Matrix.trace_sub, ← hsInner_def, ← hsInner_def, h (A - B), sub_self]
  exact sub_eq_zero.mp (hsInner_self_eq_zero.mp h0)

/-- The Hilbert-Schmidt adjoint $\Phi^\dagger$ of a $\mathbb{C}$-linear superoperator $\Phi$. -/
noncomputable def hsAdjoint {ι κ : Type*} [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  let _ := Classical.decEq ι
  { toFun := fun Y ↦ Matrix.of fun i j ↦ hsInner (Φ (Matrix.single i j 1)) Y
    map_add' := fun Y₁ Y₂ ↦ by ext i j; simp [hsInner_add_right]
    map_smul' := fun c Y ↦ by ext i j; simp [hsInner_smul_right] }

@[simp]
theorem hsInner_hsAdjoint_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    hsInner X (hsAdjoint Φ Y) = hsInner (Φ X) Y := by
  classical
  have hX : X = ∑ i : ι, ∑ j : ι, X i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · rw [Matrix.sum_apply, Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [Matrix.single, hcb]
      · simp
    · intro c _ hca
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp [Matrix.single, hca]
    · simp
  have hsum : ∀ s : Finset ι, ∀ f : ι → Matrix ι ι ℂ,
      hsInner (Φ (∑ i ∈ s, f i)) Y = ∑ i ∈ s, hsInner (Φ (f i)) Y := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.sum_cons, Finset.sum_cons, map_add, hsInner_add_left, ih]
  calc
    hsInner X (hsAdjoint Φ Y)
      = ∑ i : ι, ∑ j : ι, star (X i j) * hsInner (Φ (Matrix.single i j 1)) Y := by
          rw [hsInner_def, Matrix.trace]
          change ∑ j : ι, ∑ i : ι, star (X i j) * hsInner (Φ (Matrix.single i j 1)) Y = _
          exact Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, hsInner (Φ (X i j • Matrix.single i j 1)) Y := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [LinearMap.map_smul, hsInner_smul_left]
    _ = hsInner (Φ (∑ i : ι, ∑ j : ι, X i j • Matrix.single i j (1 : ℂ))) Y := by
          rw [hsum]
          refine Finset.sum_congr rfl fun i _ ↦ (hsum _ _).symm
    _ = hsInner (Φ X) Y := by rw [← hX]

@[simp]
theorem hsInner_hsAdjoint_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Y : Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    hsInner (hsAdjoint Φ Y) X = hsInner Y (Φ X) := by
  rw [← hsInner_conj_symm, hsInner_hsAdjoint_right, hsInner_conj_symm]

theorem eq_hsAdjoint_of_forall_hsInner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (h : ∀ (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ), hsInner (Φ X) Y = hsInner X (Ψ Y)) :
    Ψ = hsAdjoint Φ := by
  ext Y i j
  have hY : Ψ Y = hsAdjoint Φ Y := eq_of_forall_hsInner_left fun X ↦
    (h X Y).symm.trans (hsInner_hsAdjoint_right Φ X Y).symm
  rw [hY]

theorem trace_mul_hsAdjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ)
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    (Φ X * Y).trace = (X * hsAdjoint Φ Y).trace := by
  have h := (hsInner_hsAdjoint_right Φ Xᴴ Y).symm
  have h1 : (Φ Xᴴ)ᴴ = Φ X := by rw [← hΦ Xᴴ, Matrix.conjTranspose_conjTranspose]
  rw [hsInner_def, hsInner_def, Matrix.conjTranspose_conjTranspose, h1] at h
  exact h

theorem hsAdjoint_conjTranspose {ι κ : Type*} [Finite ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ)
    (Y : Matrix κ κ ℂ) :
    (hsAdjoint Φ Y)ᴴ = hsAdjoint Φ Yᴴ := by
  have _ := Fintype.ofFinite ι
  refine eq_of_forall_hsInner_left fun X ↦ ?_
  calc
    hsInner X (hsAdjoint Φ Y)ᴴ = (Xᴴ * (hsAdjoint Φ Y)ᴴ).trace := rfl
    _ = ((hsAdjoint Φ Y * X)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
    _ = star (X * hsAdjoint Φ Y).trace := by rw [Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
    _ = star (Φ X * Y).trace := by rw [← trace_mul_hsAdjoint Φ hΦ]
    _ = ((Φ X * Y)ᴴ).trace := by rw [Matrix.trace_conjTranspose]
    _ = (Yᴴ * (Φ X)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
    _ = ((Φ X)ᴴ * Yᴴ).trace := Matrix.trace_mul_comm _ _
    _ = hsInner X (hsAdjoint Φ Yᴴ) := (hsInner_hsAdjoint_right Φ X Yᴴ).symm

theorem eq_hsAdjoint_of_forall_trace_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ)
    (Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (h : ∀ (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ), (Φ X * Y).trace = (X * Ψ Y).trace) :
    Ψ = hsAdjoint Φ := by
  refine eq_hsAdjoint_of_forall_hsInner Φ Ψ fun X Y ↦ ?_
  rw [hsInner_def, ← hΦ X, h Xᴴ Y, ← hsInner_def]

end Papers.arxiv_2011_01951
