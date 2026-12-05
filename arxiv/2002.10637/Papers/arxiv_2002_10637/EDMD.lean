module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaowu Pan, Nicholas Arnold-Medabalimi,
   Karthik Duraisamy, "Sparsity-promoting algorithms for the discovery of informative Koopman
   invariant subspaces", arXiv:2002.10637, https://arxiv.org/abs/2002.10637, DOI:
   https://doi.org/10.1017/jfm.2021.271. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_10637.FrobeniusLeastSquares
public import Papers.arxiv_2002_10637.KoopmanSubspace

/-!
# Extended Dynamic Mode Decomposition (Discrete and Continuous Time)

Formalization of discrete- and continuous-time Extended Dynamic Mode Decomposition (EDMD) from
Pan, Arnold-Medabalimi, and Duraisamy (`arXiv:2002.10637`), connecting matrix Frobenius
least-squares (`FrobeniusLeastSquares`) and Koopman subspace theory (`KoopmanSubspace`).

## Main declarations

- **Discrete-time EDMD**: `edmdCost`, `edmdTrajCost`, `edmdG`, `edmdA`, `edmdKOpt`, `edmdK`,
  `edmdCost_eq_sum`, `edmdG_eq_sum_outer`, `posSemidef_edmdG`, `edmdA_eq_sum_outer`,
  `edmdK_eq_pinv`, `edmdKOpt_eq_pinv`, `isMin_edmdCost_iff_normalEq`,
  `minNorm_edmdCost_iff_eq_edmdKOpt`, `existsUnique_minNorm_edmdCost`,
  `edmdKOpt_eq_edmdK_of_vecMul_injective`, `eq_edmdK_of_isMin_edmdCost`.
- **Eigenfunctions & Koopman modes**: `edmdEigenfun`, `observableSnapshotMatrix`,
  `observableSnapshotMatrix_ofReal_eq_stateSnapshotMatrix`, `edmdModeMatrix`,
  `edmdK_mulVec_of_eigen_eq_on_snapshots`, `edmdK_mulVec_of_isDiscreteKoopmanEigenfunction`,
  `edmdK_eq_of_isDiscreteKoopmanInvariantSubspace`,
  `forall_apply_eq_edmdK_of_isDiscreteKoopmanInvariantSubspace`,
  `minNorm_edmdModeMatrix_iff_eq`, `existsUnique_minNorm_edmdModeMatrix`,
  `eq_edmdModeMatrix_of_isMin_of_mulVec_injective`, `edmdEigenfun_reconstruct_of_range_le`,
  `edmdEigenfun_reconstruct_apply_of_range_le`,
  `edmdEigenfun_reconstruct_forall_of_mulVec_injective`.
- **Continuous-time EDMD & eigenvalue bridge**: `contFeatureDerivMatrix`, `edmdContG`,
  `edmdContA`, `edmdContK`, `edmdContCost`, `edmdContG_eq_edmdG`, `posSemidef_edmdContG`,
  `contFeatureDerivMatrix_apply_eq_sum_partial`, `fderiv_single_eq_deriv`,
  `edmdContA_eq_sum_outer`, `edmdContK_eq_pinv`, `hasDerivWithinAt_of_differentiableAt`,
  `hasKoopmanGenerator_of_differentiable`, `minNorm_edmdContCost_iff_eq_edmdContK`,
  `existsUnique_minNorm_edmdContCost`, `eq_edmdContK_of_isMin_edmdContCost`,
  `edmdContK_mulVec_of_isKoopmanGenEigenfunction`, `edmdContK_eq_of_hasKoopmanGenerator`,
  `edmdK_mulVec_complexExp_of_isKoopmanGenEigenfunction`,
  `exp_smul_mulVec_eq_complexExp_smul`.
- **Intended-domain witnesses**: `discrete_edmd_nonlinear_fin3_fin2_witness`,
  `continuous_edmd_fixedPoint_witness`.

## Source correspondence

- **Section 2.1.1, Eqs. (2.4)–(2.10)**: discrete EDMD cost, normal matrices `G` and `A`, and
  unique minimal-norm solutions `edmdKOpt` and `edmdK`.
- **Section 2.1.1, Eqs. (2.11)–(2.13)**: `edmdEigenfun`, `observableSnapshotMatrix`,
  `edmdModeMatrix`, and modal reconstruction.
- **Section 2.3.1**: `edmdK_mulVec_of_isDiscreteKoopmanEigenfunction` and
  `edmdK_eq_of_isDiscreteKoopmanInvariantSubspace`.
- **Section 2.1.2, Eqs. (2.14)–(2.17)**: continuous-time EDMD formulation and continuous-to-discrete
  `exp (mu * Δt)` eigenvalue conversion.
-/

@[expose] public section

open Dynamics.Semigroup Set
open scoped Matrix ComplexOrder

noncomputable section

namespace Papers.arxiv_2002_10637

private lemma pinv_conjTranspose_mul_self_mul_conjTranspose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℂ) : (Mᴴ * M).pinv * Mᴴ = M.pinv := by
  calc (Mᴴ * M).pinv * Mᴴ = M.pinv * M.pinvᴴ * Mᴴ := by rw [pinv_conjTranspose_mul_self_eq]
    _ = M.pinv * (M * M.pinv)ᴴ := by rw [Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = M.pinv * (M * M.pinv) := by rw [(Matrix.isHermitian_mul_pinv M).eq]
    _ = M.pinv * M * M.pinv := (Matrix.mul_assoc _ _ _).symm
    _ = M.pinv := Matrix.pinv_mul_self_mul_pinv M

private lemma pinv_mul_self_eq_one_of_mulVec_injective {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℂ} (hM : Function.Injective M.mulVec) : M.pinv * M = 1 := by
  have hunit : IsUnit (Mᴴ * M).det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hM)
  rw [Matrix.pinv_eq_of_mulVec_injective hM, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]

private lemma pinv_mul_mulVec_eq_smul {m n : ℕ} {L R : Matrix (Fin m) (Fin n) ℂ}
    {v : Fin n → ℂ} {lam : ℂ} (hL : Function.Injective L.mulVec) (hR : R *ᵥ v = lam • (L *ᵥ v)) :
    (L.pinv * R) *ᵥ v = lam • v := by
  rw [← Matrix.mulVec_mulVec, hR, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    pinv_mul_self_eq_one_of_mulVec_injective hL, Matrix.one_mulVec]

/-! ### 1. Discrete-time EDMD cost, normal matrices, and least-squares uniqueness -/

section DiscreteEDMD

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

private lemma isMin_frobenius_norm_bilinear_sub_iff {m n p q : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (L : Matrix m p ℂ) (B : Matrix m n ℂ) (R : Matrix q n ℂ) (K : Matrix p q ℂ) :
    (∀ K' : Matrix p q ℂ, ‖B - L * K * R‖ ≤ ‖B - L * K' * R‖) ↔
      L * K * R = L * (L.pinv * B * R.pinv) * R :=
  ⟨fun hmin ↦ (frobenius_norm_sq_bilinear_sub_eq_iff L B R K).mp (congrArg (· ^ 2)
    (le_antisymm (hmin _) (frobenius_norm_bilinear_sub_pinv_le L B R K))),
   fun h K' ↦ h ▸ frobenius_norm_bilinear_sub_pinv_le L B R K'⟩

/-- Discrete-time EDMD squared Frobenius residual cost `‖(Ψ_x' - Ψ_x * K) * A'‖_F^2`. -/
def edmdCost {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ) (x_prev x_next : Fin M → X)
    (A' : Matrix (Fin L) (Fin L') ℂ) (K : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  ‖(snapshotFeatureMatrix ψ x_next - snapshotFeatureMatrix ψ x_prev * K) * A'‖ ^ 2
lemma edmdCost_def {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ) (x_prev x_next : Fin M → X)
    (A' : Matrix (Fin L) (Fin L') ℂ) : edmdCost ψ x_prev x_next A' = fun K ↦
    ‖(snapshotFeatureMatrix ψ x_next - snapshotFeatureMatrix ψ x_prev * K) * A'‖ ^ 2 := rfl
@[simp, grind =] lemma edmdCost_apply {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ)
    (x_prev x_next : Fin M → X) (A' : Matrix (Fin L) (Fin L') ℂ) (K : Matrix (Fin L) (Fin L) ℂ) :
    edmdCost ψ x_prev x_next A' K =
      ‖(snapshotFeatureMatrix ψ x_next - snapshotFeatureMatrix ψ x_prev * K) * A'‖ ^ 2 := rfl

/-- Sequential-trajectory specialization of `edmdCost` on `x : Fin (M + 1) → X`. -/
def edmdTrajCost {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ) (x : Fin (M + 1) → X)
    (A' : Matrix (Fin L) (Fin L') ℂ) (K : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  edmdCost ψ (trajPrev x) (trajNext x) A' K
lemma edmdTrajCost_def {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ) (x : Fin (M + 1) → X)
    (A' : Matrix (Fin L) (Fin L') ℂ) :
    edmdTrajCost ψ x A' = edmdCost ψ (trajPrev x) (trajNext x) A' := rfl
@[simp, grind =] lemma edmdTrajCost_apply {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ)
    (x : Fin (M + 1) → X) (A' : Matrix (Fin L) (Fin L') ℂ) (K : Matrix (Fin L) (Fin L) ℂ) :
    edmdTrajCost ψ x A' K =
      ‖(snapshotFeatureMatrix ψ (trajNext x) -
        snapshotFeatureMatrix ψ (trajPrev x) * K) * A'‖ ^ 2 := rfl

/-- Discrete-time EDMD Gram matrix `G = Ψ_xᴴ * Ψ_x`. -/
def edmdG {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ) (x : Fin M → X) : Matrix (Fin L) (Fin L) ℂ :=
  (snapshotFeatureMatrix ψ x)ᴴ * snapshotFeatureMatrix ψ x
lemma edmdG_def {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ) (x : Fin M → X) :
    edmdG ψ x = (snapshotFeatureMatrix ψ x)ᴴ * snapshotFeatureMatrix ψ x := rfl
@[simp, grind =] lemma edmdG_apply {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ) (x : Fin M → X)
    (i j : Fin L) : edmdG ψ x i j = ∑ m : Fin M, star (ψ i (x m)) * ψ j (x m) := by
  simp [edmdG_def, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Discrete-time EDMD cross-correlation matrix `A = Ψ_xᴴ * Ψ_x'`. -/
def edmdA {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ) (x_prev x_next : Fin M → X) :
    Matrix (Fin L) (Fin L) ℂ := (snapshotFeatureMatrix ψ x_prev)ᴴ * snapshotFeatureMatrix ψ x_next
lemma edmdA_def {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ) (x_prev x_next : Fin M → X) :
    edmdA ψ x_prev x_next =
      (snapshotFeatureMatrix ψ x_prev)ᴴ * snapshotFeatureMatrix ψ x_next := rfl
@[simp, grind =] lemma edmdA_apply {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ)
    (x_prev x_next : Fin M → X) (i j : Fin L) :
    edmdA ψ x_prev x_next i j = ∑ m : Fin M, star (ψ i (x_prev m)) * ψ j (x_next m) := by
  simp [edmdA_def, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- General minimum-norm EDMD Koopman matrix `G⁺ * A * (A' * A'ᴴ) * (A' * A'ᴴ)⁺`. -/
def edmdKOpt {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ) (x_prev x_next : Fin M → X)
    (A' : Matrix (Fin L) (Fin L') ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  (edmdG ψ x_prev).pinv * edmdA ψ x_prev x_next * (A' * A'ᴴ) * (A' * A'ᴴ).pinv
lemma edmdKOpt_def {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ) (x_prev x_next : Fin M → X)
    (A' : Matrix (Fin L) (Fin L') ℂ) : edmdKOpt ψ x_prev x_next A' =
    (edmdG ψ x_prev).pinv * edmdA ψ x_prev x_next * (A' * A'ᴴ) * (A' * A'ᴴ).pinv := rfl
@[simp, grind =] lemma edmdKOpt_apply {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ)
    (x_prev x_next : Fin M → X) (A' : Matrix (Fin L) (Fin L') ℂ) (i j : Fin L) :
    edmdKOpt ψ x_prev x_next A' i j =
      ((edmdG ψ x_prev).pinv * edmdA ψ x_prev x_next * (A' * A'ᴴ) * (A' * A'ᴴ).pinv) i j := rfl

/-- Standard discrete-time EDMD matrix `K_EDMD = G⁺ * A`. -/
def edmdK {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ) (x_prev x_next : Fin M → X) :
    Matrix (Fin L) (Fin L) ℂ := (edmdG ψ x_prev).pinv * edmdA ψ x_prev x_next
lemma edmdK_def {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ) (x_prev x_next : Fin M → X) :
    edmdK ψ x_prev x_next = (edmdG ψ x_prev).pinv * edmdA ψ x_prev x_next := rfl
@[simp, grind =] lemma edmdK_apply {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ)
    (x_prev x_next : Fin M → X) (i j : Fin L) :
    edmdK ψ x_prev x_next i j = ((edmdG ψ x_prev).pinv * edmdA ψ x_prev x_next) i j := rfl

/-- Entrywise expansion of `edmdCost` as `∑ l, ∑ m, ‖((Ψ(x'_m) - Ψ(x_m) K) a_l)‖^2`. -/
theorem edmdCost_eq_sum {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ) (x_prev x_next : Fin M → X)
    (A' : Matrix (Fin L) (Fin L') ℂ) (K : Matrix (Fin L) (Fin L) ℂ) :
    edmdCost ψ x_prev x_next A' K = ∑ l : Fin L', ∑ m : Fin M,
      ‖((fun j ↦ ψ j (x_next m)) - (fun i ↦ ψ i (x_prev m)) ᵥ* K) ⬝ᵥ (fun j ↦ A' j l)‖ ^ 2 := by
  rw [edmdCost_apply, frobenius_norm_sq_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Rank-one outer-product sum representation `edmdG = ∑ m, Ψ(x_m)ᴴ * Ψ(x_m)`. -/
theorem edmdG_eq_sum_outer {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ) (x : Fin M → X) :
    edmdG ψ x = ∑ m : Fin M, Matrix.vecMulVec (star fun i ↦ ψ i (x m)) (fun j ↦ ψ j (x m)) := by
  ext i j; simp [edmdG_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `edmdG ψ x` is Hermitian and positive semidefinite. -/
theorem posSemidef_edmdG {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ) (x : Fin M → X) :
    (edmdG ψ x).PosSemidef := by
  rw [edmdG_def]; exact Matrix.posSemidef_conjTranspose_mul_self (snapshotFeatureMatrix ψ x)

/-- Rank-one outer-product sum representation `edmdA = ∑ m, Ψ(x_m)ᴴ * Ψ(x'_m)`. -/
theorem edmdA_eq_sum_outer {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ)
    (x_prev x_next : Fin M → X) : edmdA ψ x_prev x_next =
    ∑ m : Fin M, Matrix.vecMulVec (star fun i ↦ ψ i (x_prev m)) (fun j ↦ ψ j (x_next m)) := by
  ext i j; simp [edmdA_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Pseudoinverse identity `edmdK = Ψ_x⁺ * Ψ_x'`. -/
theorem edmdK_eq_pinv {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ) (x_prev x_next : Fin M → X) :
    edmdK ψ x_prev x_next =
      (snapshotFeatureMatrix ψ x_prev).pinv * snapshotFeatureMatrix ψ x_next := by
  rw [edmdK_def, edmdG_def, edmdA_def, ← Matrix.mul_assoc,
    pinv_conjTranspose_mul_self_mul_conjTranspose]

/-- Bilinear pseudoinverse identity `edmdKOpt = Ψ_x⁺ * (Ψ_x' * A') * A'⁺`. -/
theorem edmdKOpt_eq_pinv {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ)
    (x_prev x_next : Fin M → X) (A' : Matrix (Fin L) (Fin L') ℂ) : edmdKOpt ψ x_prev x_next A' =
    (snapshotFeatureMatrix ψ x_prev).pinv * (snapshotFeatureMatrix ψ x_next * A') * A'.pinv := by
  rw [edmdKOpt_def, ← edmdK_def, edmdK_eq_pinv, Matrix.mul_assoc _ (A' * A'ᴴ),
    self_mul_conjTranspose_mul_pinv_eq]
  simp only [Matrix.mul_assoc]

private lemma edmdCost_le_iff_frobenius {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ)
    (x_prev x_next : Fin M → X) (A' : Matrix (Fin L) (Fin L') ℂ)
    (K₁ K₂ : Matrix (Fin L) (Fin L) ℂ) :
    edmdCost ψ x_prev x_next A' K₁ ≤ edmdCost ψ x_prev x_next A' K₂ ↔
      ‖snapshotFeatureMatrix ψ x_next * A' - snapshotFeatureMatrix ψ x_prev * K₁ * A'‖ ≤
        ‖snapshotFeatureMatrix ψ x_next * A' - snapshotFeatureMatrix ψ x_prev * K₂ * A'‖ := by
  simp only [edmdCost_apply, Matrix.sub_mul, Matrix.mul_assoc]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Normal-equations characterization of global minimizers of `edmdCost`. -/
theorem isMin_edmdCost_iff_normalEq {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ)
    (x_prev x_next : Fin M → X) (A' : Matrix (Fin L) (Fin L') ℂ) (K : Matrix (Fin L) (Fin L) ℂ) :
    (∀ K', edmdCost ψ x_prev x_next A' K ≤ edmdCost ψ x_prev x_next A' K') ↔
      edmdG ψ x_prev * K * (A' * A'ᴴ) = edmdA ψ x_prev x_next * (A' * A'ᴴ) := by
  simp_rw [edmdCost_le_iff_frobenius]
  rw [isMin_frobenius_norm_bilinear_sub_iff, bilinear_mul_eq_pinv_iff_normal_eq,
    ← Matrix.mul_assoc ((snapshotFeatureMatrix ψ x_prev)ᴴ) (snapshotFeatureMatrix ψ x_next) A',
    Matrix.mul_assoc _ A' A'ᴴ, edmdG_def, edmdA_def]

/-- Characterization of `edmdKOpt` as the unique minimum-norm global minimizer of `edmdCost`. -/
theorem minNorm_edmdCost_iff_eq_edmdKOpt {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ)
    (x_prev x_next : Fin M → X) (A' : Matrix (Fin L) (Fin L') ℂ) (K₀ : Matrix (Fin L) (Fin L) ℂ) :
    ((∀ K, edmdCost ψ x_prev x_next A' K₀ ≤ edmdCost ψ x_prev x_next A' K) ∧ ∀ K,
      (∀ K', edmdCost ψ x_prev x_next A' K ≤ edmdCost ψ x_prev x_next A' K') → ‖K₀‖ ≤ ‖K‖) ↔
      K₀ = edmdKOpt ψ x_prev x_next A' := by
  simp_rw [edmdCost_le_iff_frobenius]
  rw [minNorm_frobenius_bilinear_sub_iff_eq, edmdKOpt_eq_pinv]

/-- Existence and uniqueness of the minimum-norm Frobenius minimizer of `edmdCost`. -/
theorem existsUnique_minNorm_edmdCost {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ)
    (x_prev x_next : Fin M → X) (A' : Matrix (Fin L) (Fin L') ℂ) :
    ∃! K₀ : Matrix (Fin L) (Fin L) ℂ,
      (∀ K, edmdCost ψ x_prev x_next A' K₀ ≤ edmdCost ψ x_prev x_next A' K) ∧ ∀ K,
        (∀ K', edmdCost ψ x_prev x_next A' K ≤ edmdCost ψ x_prev x_next A' K') → ‖K₀‖ ≤ ‖K‖ :=
  ⟨edmdKOpt ψ x_prev x_next A', (minNorm_edmdCost_iff_eq_edmdKOpt _ _ _ _ _).mpr rfl,
    fun _ hK ↦ (minNorm_edmdCost_iff_eq_edmdKOpt _ _ _ _ _).mp hK⟩

/-- When `A'` has full row rank (`Function.Injective A'.vecMul`), `edmdKOpt` reduces to `edmdK`
independently of `A'`. -/
theorem edmdKOpt_eq_edmdK_of_vecMul_injective {X : Type*} {M L L' : ℕ} (ψ : Fin L → X → ℂ)
    (x_prev x_next : Fin M → X) {A' : Matrix (Fin L) (Fin L') ℂ}
    (hA' : Function.Injective A'.vecMul) : edmdKOpt ψ x_prev x_next A' = edmdK ψ x_prev x_next := by
  have hunit := (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective A').mpr hA'
  rw [edmdKOpt_def, ← edmdK_def, Matrix.mul_assoc (edmdK ψ x_prev x_next),
    Matrix.IsUnit.pinv_eq_inv hunit,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.mul_one]

/-- When `Ψ_x` has full column rank and `A'` has full row rank, every global minimizer of
`edmdCost` equals `edmdK`. -/
theorem eq_edmdK_of_isMin_edmdCost {X : Type*} {M L L' : ℕ} {ψ : Fin L → X → ℂ}
    {x_prev x_next : Fin M → X} {A' : Matrix (Fin L) (Fin L') ℂ} {K : Matrix (Fin L) (Fin L) ℂ}
    (hΨ : Function.Injective (snapshotFeatureMatrix ψ x_prev).mulVec)
    (hA' : Function.Injective A'.vecMul)
    (hmin : ∀ K', edmdCost ψ x_prev x_next A' K ≤ edmdCost ψ x_prev x_next A' K') :
    K = edmdK ψ x_prev x_next := by
  have hnorm := (isMin_edmdCost_iff_normalEq ψ x_prev x_next A' K).mp hmin
  have hdetA := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective A').mpr hA')
  have hGA : edmdG ψ x_prev * K = edmdA ψ x_prev x_next := by
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetA, Matrix.mul_one] using
      congrArg (· * (A' * A'ᴴ)⁻¹) hnorm
  have hunitG : IsUnit (edmdG ψ x_prev) := by
    rw [edmdG_def]; exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr hΨ
  calc K = ((edmdG ψ x_prev)⁻¹ * edmdG ψ x_prev) * K := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunitG), Matrix.one_mul]
    _ = (edmdG ψ x_prev)⁻¹ * edmdA ψ x_prev x_next := by rw [Matrix.mul_assoc, hGA]
    _ = edmdK ψ x_prev x_next := by rw [edmdK_def, Matrix.IsUnit.pinv_eq_inv hunitG]

end DiscreteEDMD

/-! ### 2. EDMD eigenfunctions, exact recovery, and Koopman mode regression -/

section EigenfunctionsAndModes

/-- Dictionary-represented observable `φ(x) = Ψ(x) v = ∑ l, ψ_l(x) * v_l`. -/
def edmdEigenfun {X : Type*} {L : ℕ} (ψ : Fin L → X → ℂ) (v : Fin L → ℂ) (x : X) : ℂ :=
  ∑ l : Fin L, ψ l x * v l
lemma edmdEigenfun_def {X : Type*} {L : ℕ} (ψ : Fin L → X → ℂ) (v : Fin L → ℂ) :
    edmdEigenfun ψ v = fun x ↦ ∑ l : Fin L, ψ l x * v l := rfl
@[simp, grind =] lemma edmdEigenfun_apply {X : Type*} {L : ℕ} (ψ : Fin L → X → ℂ)
    (v : Fin L → ℂ) (x : X) : edmdEigenfun ψ v x = ∑ l : Fin L, ψ l x * v l := rfl

/-- Vector-valued observable snapshot matrix `G_snap ∈ ℂ^{M × Q}` with `(m, q)` entry `g (x m) q`.
Specializes to `stateSnapshotMatrix` when `g x j = (eval x j : ℂ)`. -/
def observableSnapshotMatrix {X : Type*} {M Q : ℕ} (g : X → Fin Q → ℂ) (x : Fin M → X) :
    Matrix (Fin M) (Fin Q) ℂ := Matrix.of fun m q ↦ g (x m) q
lemma observableSnapshotMatrix_def {X : Type*} {M Q : ℕ} (g : X → Fin Q → ℂ) (x : Fin M → X) :
    observableSnapshotMatrix g x = Matrix.of fun m q ↦ g (x m) q := rfl
@[simp, grind =] lemma observableSnapshotMatrix_apply {X : Type*} {M Q : ℕ} (g : X → Fin Q → ℂ)
    (x : Fin M → X) (m : Fin M) (q : Fin Q) : observableSnapshotMatrix g x m q = g (x m) q := rfl

/-- `observableSnapshotMatrix` specializes to `stateSnapshotMatrix` for real-valued state
observables `eval : X → EuclideanSpace ℝ (Fin N)`. -/
theorem observableSnapshotMatrix_ofReal_eq_stateSnapshotMatrix {X : Type*} {M N : ℕ}
    (eval : X → EuclideanSpace ℝ (Fin N)) (x : Fin M → X) :
    observableSnapshotMatrix (fun y j ↦ (eval y j : ℂ)) x = stateSnapshotMatrix eval x := by
  ext m j; simp only [observableSnapshotMatrix_apply, stateSnapshotMatrix_apply]

/-- Least-squares Koopman mode matrix `B = (Ψ_x * V)⁺ * G_snap`. -/
def edmdModeMatrix {X : Type*} {M L R Q : ℕ} (ψ : Fin L → X → ℂ) (x : Fin M → X)
    (V : Matrix (Fin L) (Fin R) ℂ) (g : X → Fin Q → ℂ) : Matrix (Fin R) (Fin Q) ℂ :=
  (snapshotFeatureMatrix ψ x * V).pinv * observableSnapshotMatrix g x
lemma edmdModeMatrix_def {X : Type*} {M L R Q : ℕ} (ψ : Fin L → X → ℂ) (x : Fin M → X)
    (V : Matrix (Fin L) (Fin R) ℂ) (g : X → Fin Q → ℂ) :
    edmdModeMatrix ψ x V g = (snapshotFeatureMatrix ψ x * V).pinv * observableSnapshotMatrix g x :=
  rfl
@[simp, grind =] lemma edmdModeMatrix_apply {X : Type*} {M L R Q : ℕ} (ψ : Fin L → X → ℂ)
    (x : Fin M → X) (V : Matrix (Fin L) (Fin R) ℂ) (g : X → Fin Q → ℂ) (r : Fin R) (q : Fin Q) :
    edmdModeMatrix ψ x V g r q =
      ((snapshotFeatureMatrix ψ x * V).pinv * observableSnapshotMatrix g x) r q := rfl

private lemma snapshotFeatureMatrix_mulVec_apply {X : Type*} {M L : ℕ} (ψ : Fin L → X → ℂ)
    (x : Fin M → X) (v : Fin L → ℂ) (m : Fin M) :
    (snapshotFeatureMatrix ψ x *ᵥ v) m = edmdEigenfun ψ v (x m) := by
  simp only [Matrix.mulVec, dotProduct, snapshotFeatureMatrix_apply, edmdEigenfun_apply]

/-- **Single-eigenfunction recovery on full-column-rank snapshots**: if `edmdEigenfun ψ v`
satisfies the eigenfunction relation on `(x_prev m, x_next m)` and `Ψ_x` has full column rank,
then `edmdK ψ x_prev x_next *ᵥ v = lam • v` without requiring all of `span ψ` to be invariant. -/
theorem edmdK_mulVec_of_eigen_eq_on_snapshots {X : Type*} {M L : ℕ} {ψ : Fin L → X → ℂ}
    {x_prev x_next : Fin M → X} {v : Fin L → ℂ} {lam : ℂ}
    (hg : ∀ m : Fin M, edmdEigenfun ψ v (x_next m) = lam * edmdEigenfun ψ v (x_prev m))
    (hinj : Function.Injective (snapshotFeatureMatrix ψ x_prev).mulVec) :
    edmdK ψ x_prev x_next *ᵥ v = lam • v := by
  rw [edmdK_eq_pinv]
  exact pinv_mul_mulVec_eq_smul hinj <| by
    ext m; rw [Pi.smul_apply, smul_eq_mul, snapshotFeatureMatrix_mulVec_apply,
      snapshotFeatureMatrix_mulVec_apply, hg m]

/-- **Exact EDMD eigenfunction recovery (Section 2.3.1)**: any discrete Koopman
eigenfunction `edmdEigenfun ψ v` of `T` yields an exact eigenvector `v` of `edmdK` whenever
`x_next m = T (x_prev m)` and `Ψ_x` has full column rank, without requiring `span ψ` invariance. -/
theorem edmdK_mulVec_of_isDiscreteKoopmanEigenfunction {X : Type*} {M L : ℕ} {T : X → X}
    {ψ : Fin L → X → ℂ} {x_prev x_next : Fin M → X} {v : Fin L → ℂ} {lam : ℂ}
    (hg : IsDiscreteKoopmanEigenfunction T (edmdEigenfun ψ v) lam)
    (hx : ∀ m : Fin M, x_next m = T (x_prev m))
    (hinj : Function.Injective (snapshotFeatureMatrix ψ x_prev).mulVec) :
    edmdK ψ x_prev x_next *ᵥ v = lam • v :=
  edmdK_mulVec_of_eigen_eq_on_snapshots (fun m ↦ by rw [hx m, hg.apply (x_prev m)]) hinj

/-- **Exact subspace recovery**: if `span ψ` is discrete Koopman-invariant under `T` with matrix
`K`, `x_next m = T (x_prev m)`, and `Ψ_x` has full column rank, then `edmdK ψ x_prev x_next = K`. -/
theorem edmdK_eq_of_isDiscreteKoopmanInvariantSubspace {X : Type*} {M L : ℕ} {T : X → X}
    {ψ : Fin L → X → ℂ} {x_prev x_next : Fin M → X} {K : Matrix (Fin L) (Fin L) ℂ}
    (hK : ∀ j x, ψ j (T x) = ∑ i, ψ i x * K i j) (hx : ∀ m : Fin M, x_next m = T (x_prev m))
    (hinj : Function.Injective (snapshotFeatureMatrix ψ x_prev).mulVec) :
    edmdK ψ x_prev x_next = K := by
  have hfeat : snapshotFeatureMatrix ψ x_next = snapshotFeatureMatrix ψ x_prev * K := by
    ext m j; simp only [snapshotFeatureMatrix_apply, Matrix.mul_apply, hx m, hK j (x_prev m)]
  rw [edmdK_eq_pinv, hfeat, ← Matrix.mul_assoc, pinv_mul_self_eq_one_of_mulVec_injective hinj,
    Matrix.one_mul]

/-- If `span ψ` is discrete Koopman-invariant under `T`, `x_next m = T (x_prev m)`, and `Ψ_x`
has full column rank, then `edmdK ψ x_prev x_next` reproduces `U_T ψ_j` globally on `X`. -/
theorem forall_apply_eq_edmdK_of_isDiscreteKoopmanInvariantSubspace {X : Type*} {M L : ℕ}
    {T : X → X} {ψ : Fin L → X → ℂ} {x_prev x_next : Fin M → X}
    (hinv : IsDiscreteKoopmanInvariantSubspace T (Submodule.span ℂ (Set.range ψ)))
    (hx : ∀ m : Fin M, x_next m = T (x_prev m))
    (hinj : Function.Injective (snapshotFeatureMatrix ψ x_prev).mulVec) :
    ∀ j x, ψ j (T x) = ∑ i, ψ i x * edmdK ψ x_prev x_next i j := by
  obtain ⟨K, hK⟩ := (isDiscreteKoopmanInvariantSubspace_span_iff T ψ).mp hinv
  rwa [edmdK_eq_of_isDiscreteKoopmanInvariantSubspace hK hx hinj]

section ModeFrobenius

open scoped Matrix.Norms.Frobenius

/-- Characterization of `edmdModeMatrix` as the unique minimum-norm Frobenius minimizer of
`B ↦ ‖G_snap - (Ψ_x * V) * B‖`. -/
theorem minNorm_edmdModeMatrix_iff_eq {X : Type*} {M L R Q : ℕ} (ψ : Fin L → X → ℂ)
    (x : Fin M → X) (V : Matrix (Fin L) (Fin R) ℂ) (g : X → Fin Q → ℂ)
    (B₀ : Matrix (Fin R) (Fin Q) ℂ) :
    ((∀ B, ‖observableSnapshotMatrix g x - (snapshotFeatureMatrix ψ x * V) * B₀‖ ≤
        ‖observableSnapshotMatrix g x - (snapshotFeatureMatrix ψ x * V) * B‖) ∧ ∀ B,
      (∀ B', ‖observableSnapshotMatrix g x - (snapshotFeatureMatrix ψ x * V) * B‖ ≤
        ‖observableSnapshotMatrix g x - (snapshotFeatureMatrix ψ x * V) * B'‖) → ‖B₀‖ ≤ ‖B‖) ↔
      B₀ = edmdModeMatrix ψ x V g := by
  simpa only [Matrix.pinv_one, Matrix.mul_one, ← edmdModeMatrix_def] using
    minNorm_frobenius_bilinear_sub_iff_eq (snapshotFeatureMatrix ψ x * V)
      (observableSnapshotMatrix g x) (1 : Matrix (Fin Q) (Fin Q) ℂ) B₀

/-- Existence and uniqueness of the minimum-norm Frobenius Koopman mode matrix
`B = (Ψ_x * V)⁺ * G_snap`. -/
theorem existsUnique_minNorm_edmdModeMatrix {X : Type*} {M L R Q : ℕ} (ψ : Fin L → X → ℂ)
    (x : Fin M → X) (V : Matrix (Fin L) (Fin R) ℂ) (g : X → Fin Q → ℂ) :
    ∃! B₀ : Matrix (Fin R) (Fin Q) ℂ,
      (∀ B, ‖observableSnapshotMatrix g x - (snapshotFeatureMatrix ψ x * V) * B₀‖ ≤
        ‖observableSnapshotMatrix g x - (snapshotFeatureMatrix ψ x * V) * B‖) ∧ ∀ B,
      (∀ B', ‖observableSnapshotMatrix g x - (snapshotFeatureMatrix ψ x * V) * B‖ ≤
        ‖observableSnapshotMatrix g x - (snapshotFeatureMatrix ψ x * V) * B'‖) → ‖B₀‖ ≤ ‖B‖ :=
  ⟨edmdModeMatrix ψ x V g, (minNorm_edmdModeMatrix_iff_eq _ _ _ _ _).mpr rfl,
    fun _ hB ↦ (minNorm_edmdModeMatrix_iff_eq _ _ _ _ _).mp hB⟩

/-- When `Ψ_x * V` has full column rank, every Frobenius least-squares Koopman mode matrix equals
`edmdModeMatrix ψ x V g`. -/
theorem eq_edmdModeMatrix_of_isMin_of_mulVec_injective {X : Type*} {M L R Q : ℕ}
    {ψ : Fin L → X → ℂ} {x : Fin M → X} {V : Matrix (Fin L) (Fin R) ℂ} {g : X → Fin Q → ℂ}
    {B : Matrix (Fin R) (Fin Q) ℂ}
    (hinj : Function.Injective (snapshotFeatureMatrix ψ x * V).mulVec)
    (hmin : ∀ B', ‖observableSnapshotMatrix g x - (snapshotFeatureMatrix ψ x * V) * B‖ ≤
      ‖observableSnapshotMatrix g x - (snapshotFeatureMatrix ψ x * V) * B'‖) :
    B = edmdModeMatrix ψ x V g := by
  rw [eq_of_isMin_frobenius_norm_left_sub_of_mulVec_injective hinj hmin,
    ← Matrix.pinv_eq_of_mulVec_injective hinj, edmdModeMatrix_def]

end ModeFrobenius

/-- **Exact snapshot reconstruction from Koopman modes**: whenever the columns of `G_snap` lie in
the column space of `Ψ_x * V`, `(Ψ_x * V) * edmdModeMatrix ψ x V g = G_snap`. -/
theorem edmdEigenfun_reconstruct_of_range_le {X : Type*} {M L R Q : ℕ}
    {ψ : Fin L → X → ℂ} {x : Fin M → X} {V : Matrix (Fin L) (Fin R) ℂ} {g : X → Fin Q → ℂ}
    (hrange : LinearMap.range (observableSnapshotMatrix g x).mulVecLin ≤
      LinearMap.range (snapshotFeatureMatrix ψ x * V).mulVecLin) :
    (snapshotFeatureMatrix ψ x * V) * edmdModeMatrix ψ x V g = observableSnapshotMatrix g x := by
  rw [edmdModeMatrix_def, ← Matrix.mul_assoc]; exact mul_pinv_mul_eq_self_of_range_le hrange

/-- Pointwise snapshot form of `edmdEigenfun_reconstruct_of_range_le`:
`g (x m) q = ∑ r, edmdEigenfun ψ (fun l ↦ V l r) (x m) * edmdModeMatrix ψ x V g r q`. -/
theorem edmdEigenfun_reconstruct_apply_of_range_le {X : Type*} {M L R Q : ℕ}
    {ψ : Fin L → X → ℂ} {x : Fin M → X} {V : Matrix (Fin L) (Fin R) ℂ} {g : X → Fin Q → ℂ}
    (hrange : LinearMap.range (observableSnapshotMatrix g x).mulVecLin ≤
      LinearMap.range (snapshotFeatureMatrix ψ x * V).mulVecLin) (m : Fin M) (q : Fin Q) :
    g (x m) q = ∑ r : Fin R, edmdEigenfun ψ (fun l ↦ V l r) (x m) * edmdModeMatrix ψ x V g r q := by
  have hmat := congrFun (congrFun (edmdEigenfun_reconstruct_of_range_le hrange) m) q
  simp only [observableSnapshotMatrix_apply, Matrix.mul_apply, snapshotFeatureMatrix_apply] at hmat
  exact hmat.symm

/-- Global reconstruction on `X` from Koopman modes when `g` lies in the span of the EDMD
eigenfunctions and `Ψ_x * V` has full column rank. -/
theorem edmdEigenfun_reconstruct_forall_of_mulVec_injective {X : Type*} {M L R Q : ℕ}
    {ψ : Fin L → X → ℂ} {x : Fin M → X} {V : Matrix (Fin L) (Fin R) ℂ} {g : X → Fin Q → ℂ}
    (hspan : ∀ q : Fin Q, ∃ b : Fin R → ℂ, ∀ y : X,
      g y q = ∑ r : Fin R, edmdEigenfun ψ (fun l ↦ V l r) y * b r)
    (hinj : Function.Injective (snapshotFeatureMatrix ψ x * V).mulVec) :
    ∀ (y : X) (q : Fin Q), g y q =
      ∑ r : Fin R, edmdEigenfun ψ (fun l ↦ V l r) y * edmdModeMatrix ψ x V g r q := by
  intro y q; obtain ⟨b, hb⟩ := hspan q
  have hcol : (snapshotFeatureMatrix ψ x * V) *ᵥ b = (observableSnapshotMatrix g x)ᵀ q := by
    ext m; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, snapshotFeatureMatrix_apply,
      Matrix.transpose_apply, observableSnapshotMatrix_apply, edmdEigenfun_apply] at hb ⊢
    exact (hb (x m)).symm
  have hB : b = fun r ↦ edmdModeMatrix ψ x V g r q := by
    rw [show b = (snapshotFeatureMatrix ψ x * V).pinv *ᵥ ((observableSnapshotMatrix g x)ᵀ q) by
      rw [← hcol, Matrix.mulVec_mulVec, pinv_mul_self_eq_one_of_mulVec_injective hinj,
        Matrix.one_mulVec]]
    ext r; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, edmdModeMatrix_apply,
      Matrix.mul_apply]
  rw [hb y]; exact Finset.sum_congr rfl fun r _ ↦ by rw [congrFun hB r]

end EigenfunctionsAndModes

/-! ### 3. Continuous-time EDMD and continuous-to-discrete eigenvalue bridge -/

section ContinuousEDMD

/-- Continuous-time EDMD directional derivative matrix with `(m, l)` entry
`fderiv ℝ (ψ l) (x m) (xdot m)`. -/
def contFeatureDerivMatrix {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin L) ℂ :=
  Matrix.of fun m l ↦ fderiv ℝ (ψ l) (x m) (xdot m)
lemma contFeatureDerivMatrix_def {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) :
    contFeatureDerivMatrix ψ x xdot = Matrix.of fun m l ↦ fderiv ℝ (ψ l) (x m) (xdot m) := rfl
@[simp, grind =] lemma contFeatureDerivMatrix_apply {M L N : ℕ}
    (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ) (x xdot : Fin M → EuclideanSpace ℝ (Fin N))
    (m : Fin M) (l : Fin L) : contFeatureDerivMatrix ψ x xdot m l = fderiv ℝ (ψ l) (x m) (xdot m) :=
  rfl

/-- Continuous-time EDMD Gram matrix `G = Ψ_xᴴ * Ψ_x`. -/
def edmdContG {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin L) (Fin L) ℂ :=
  (snapshotFeatureMatrix ψ x)ᴴ * snapshotFeatureMatrix ψ x
lemma edmdContG_def {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdContG ψ x = (snapshotFeatureMatrix ψ x)ᴴ * snapshotFeatureMatrix ψ x := rfl
@[simp, grind =] lemma edmdContG_apply {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin L) :
    edmdContG ψ x i j = ∑ m : Fin M, star (ψ i (x m)) * ψ j (x m) := by
  simp [edmdContG_def, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Identification of `edmdContG` with `edmdG`. -/
theorem edmdContG_eq_edmdG {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : edmdContG ψ x = edmdG ψ x := rfl

/-- `edmdContG ψ x` is Hermitian and positive semidefinite. -/
theorem posSemidef_edmdContG {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x : Fin M → EuclideanSpace ℝ (Fin N)) : (edmdContG ψ x).PosSemidef := by
  rw [edmdContG_eq_edmdG]; exact posSemidef_edmdG ψ x

/-- Continuous-time EDMD derivative cross-correlation matrix `A = Ψ_xᴴ * DΨ_{x, xdot}`. -/
def edmdContA {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin L) (Fin L) ℂ :=
  (snapshotFeatureMatrix ψ x)ᴴ * contFeatureDerivMatrix ψ x xdot
lemma edmdContA_def {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdContA ψ x xdot = (snapshotFeatureMatrix ψ x)ᴴ * contFeatureDerivMatrix ψ x xdot := rfl
@[simp, grind =] lemma edmdContA_apply {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin L) :
    edmdContA ψ x xdot i j = ∑ m : Fin M, star (ψ i (x m)) * fderiv ℝ (ψ j) (x m) (xdot m) := by
  simp [edmdContA_def, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Continuous-time EDMD generator approximation matrix `K_EDMD = G⁺ * A`. -/
def edmdContK {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin L) (Fin L) ℂ :=
  (edmdContG ψ x).pinv * edmdContA ψ x xdot
lemma edmdContK_def {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdContK ψ x xdot = (edmdContG ψ x).pinv * edmdContA ψ x xdot := rfl
@[simp, grind =] lemma edmdContK_apply {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin L) :
    edmdContK ψ x xdot i j = ((edmdContG ψ x).pinv * edmdContA ψ x xdot) i j := rfl

section ContCost

open scoped Matrix.Norms.Frobenius

/-- Continuous-time EDMD squared Frobenius residual cost `‖DΨ_{x, xdot} - Ψ_x * K‖_F^2`. -/
def edmdContCost {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) (K : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  ‖contFeatureDerivMatrix ψ x xdot - snapshotFeatureMatrix ψ x * K‖ ^ 2
lemma edmdContCost_def {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) : edmdContCost ψ x xdot = fun K ↦
    ‖contFeatureDerivMatrix ψ x xdot - snapshotFeatureMatrix ψ x * K‖ ^ 2 := rfl
@[simp, grind =] lemma edmdContCost_apply {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) (K : Matrix (Fin L) (Fin L) ℂ) :
    edmdContCost ψ x xdot K =
      ‖contFeatureDerivMatrix ψ x xdot - snapshotFeatureMatrix ψ x * K‖ ^ 2 := rfl

private lemma edmdContCost_le_iff_frobenius {M L N : ℕ}
    (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ) (x xdot : Fin M → EuclideanSpace ℝ (Fin N))
    (K₁ K₂ : Matrix (Fin L) (Fin L) ℂ) :
    edmdContCost ψ x xdot K₁ ≤ edmdContCost ψ x xdot K₂ ↔
      ‖contFeatureDerivMatrix ψ x xdot - snapshotFeatureMatrix ψ x * K₁‖ ≤
        ‖contFeatureDerivMatrix ψ x xdot - snapshotFeatureMatrix ψ x * K₂‖ := by
  simp only [edmdContCost_apply]; exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Pseudoinverse identity `edmdContK = Ψ_x⁺ * DΨ_{x, xdot}`. -/
theorem edmdContK_eq_pinv {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) :
    edmdContK ψ x xdot = (snapshotFeatureMatrix ψ x).pinv * contFeatureDerivMatrix ψ x xdot := by
  rw [edmdContK_def, edmdContG_def, edmdContA_def, ← Matrix.mul_assoc,
    pinv_conjTranspose_mul_self_mul_conjTranspose]

/-- Characterization of `edmdContK` as the unique minimum-norm Frobenius minimizer of
`edmdContCost`. -/
theorem minNorm_edmdContCost_iff_eq_edmdContK {M L N : ℕ}
    (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ) (x xdot : Fin M → EuclideanSpace ℝ (Fin N))
    (K₀ : Matrix (Fin L) (Fin L) ℂ) :
    ((∀ K, edmdContCost ψ x xdot K₀ ≤ edmdContCost ψ x xdot K) ∧
      ∀ K, (∀ K', edmdContCost ψ x xdot K ≤ edmdContCost ψ x xdot K') → ‖K₀‖ ≤ ‖K‖) ↔
      K₀ = edmdContK ψ x xdot := by
  simp_rw [edmdContCost_le_iff_frobenius]
  simpa only [Matrix.pinv_one, Matrix.mul_one, ← edmdContK_eq_pinv] using
    minNorm_frobenius_bilinear_sub_iff_eq (snapshotFeatureMatrix ψ x)
      (contFeatureDerivMatrix ψ x xdot) (1 : Matrix (Fin L) (Fin L) ℂ) K₀

/-- Existence and uniqueness of the minimum-norm Frobenius minimizer of `edmdContCost`. -/
theorem existsUnique_minNorm_edmdContCost {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) :
    ∃! K₀ : Matrix (Fin L) (Fin L) ℂ,
      (∀ K, edmdContCost ψ x xdot K₀ ≤ edmdContCost ψ x xdot K) ∧
      ∀ K, (∀ K', edmdContCost ψ x xdot K ≤ edmdContCost ψ x xdot K') → ‖K₀‖ ≤ ‖K‖ :=
  ⟨edmdContK ψ x xdot, (minNorm_edmdContCost_iff_eq_edmdContK _ _ _ _).mpr rfl,
    fun _ hK ↦ (minNorm_edmdContCost_iff_eq_edmdContK _ _ _ _).mp hK⟩

/-- When `Ψ_x` has full column rank, every minimizer of `edmdContCost` equals `edmdContK`. -/
theorem eq_edmdContK_of_isMin_edmdContCost {M L N : ℕ}
    {ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ} {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    {K : Matrix (Fin L) (Fin L) ℂ} (hinj : Function.Injective (snapshotFeatureMatrix ψ x).mulVec)
    (hmin : ∀ K', edmdContCost ψ x xdot K ≤ edmdContCost ψ x xdot K') : K = edmdContK ψ x xdot := by
  simp_rw [edmdContCost_le_iff_frobenius] at hmin
  rw [eq_of_isMin_frobenius_norm_left_sub_of_mulVec_injective hinj hmin,
    ← Matrix.pinv_eq_of_mulVec_injective hinj, edmdContK_eq_pinv]

end ContCost

/-- Coordinate partial-derivative expansion of `contFeatureDerivMatrix`:
`fderiv ℝ (ψ l) (x m) (xdot m) = ∑ q, (xdot m q : ℂ) * ∂_{x_q} ψ_l(x_m)`. -/
theorem contFeatureDerivMatrix_apply_eq_sum_partial {M L N : ℕ}
    (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ) (x xdot : Fin M → EuclideanSpace ℝ (Fin N))
    (m : Fin M) (l : Fin L) : contFeatureDerivMatrix ψ x xdot m l =
      ∑ q : Fin N, (xdot m q : ℂ) * fderiv ℝ (ψ l) (x m) (EuclideanSpace.single q (1 : ℝ)) := by
  have hsum : ∑ q : Fin N, (xdot m q) • EuclideanSpace.single q (1 : ℝ) = xdot m := by
    have h := (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr' (xdot m)
    simp_rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply] at h; exact h
  conv_lhs => rw [contFeatureDerivMatrix_apply, ← hsum]
  rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, Complex.real_smul]

/-- Identification of `fderiv ℝ g x₀ (EuclideanSpace.single q 1)` with the coordinate directional
derivative `deriv (fun s ↦ g (x₀ + s • EuclideanSpace.single q 1)) 0` when differentiable. -/
theorem fderiv_single_eq_deriv {N : ℕ} {g : EuclideanSpace ℝ (Fin N) → ℂ}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hg : DifferentiableAt ℝ g x₀) (q : Fin N) :
    fderiv ℝ g x₀ (EuclideanSpace.single q (1 : ℝ)) =
      deriv (fun s : ℝ ↦ g (x₀ + s • EuclideanSpace.single q (1 : ℝ))) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • EuclideanSpace.single q (1 : ℝ))
      (EuclideanSpace.single q (1 : ℝ)) 0 := by
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single q (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single q (1 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single q (1 : ℝ))
    simpa only [one_smul] using hsmul.const_add x₀
  have hg' : HasFDerivAt g (fderiv ℝ g x₀) (x₀ + (0 : ℝ) • EuclideanSpace.single q (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt (0 : ℝ) hline).deriv.symm

/-- Rank-one outer-product sum representation `edmdContA = ∑ m, Ψ(x_m)ᴴ * (xdot_m · ∇_x) Ψ(x_m)`. -/
theorem edmdContA_eq_sum_outer {M L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) : edmdContA ψ x xdot = ∑ m : Fin M,
    Matrix.vecMulVec (star fun i ↦ ψ i (x m)) (fun j ↦ fderiv ℝ (ψ j) (x m) (xdot m)) := by
  ext i j; simp [edmdContA_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Chain rule connecting `fderiv ℝ g x₀ v` to the forward right derivative along an orbit
satisfying `Φ 0 x₀ = x₀` and `HasDerivWithinAt (fun t ↦ Φ t x₀) v (Ici 0) 0`. -/
theorem hasDerivWithinAt_of_differentiableAt {N : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {g : EuclideanSpace ℝ (Fin N) → ℂ} {x₀ v : EuclideanSpace ℝ (Fin N)} (hΦ0 : Φ 0 x₀ = x₀)
    (hflow : HasDerivWithinAt (fun t : ℝ ↦ Φ t x₀) v (Ici (0 : ℝ)) 0)
    (hg : DifferentiableAt ℝ g x₀) :
    HasDerivWithinAt (fun t : ℝ ↦ g (Φ t x₀)) (fderiv ℝ g x₀ v) (Ici (0 : ℝ)) 0 := by
  have hg' : HasFDerivAt g (fderiv ℝ g (Φ 0 x₀)) (Φ 0 x₀) := by rw [hΦ0]; exact hg.hasFDerivAt
  have hcomp := hg'.comp_hasDerivWithinAt 0 hflow; rwa [hΦ0] at hcomp

/-- Global infinitesimal Koopman generator characterization for a differentiable observable `g`
along an ODE semiflow `Φ` generated by vector field `F`. -/
theorem hasKoopmanGenerator_of_differentiable {N : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {g : EuclideanSpace ℝ (Fin N) → ℂ}
    (hΦ : IsSemiflow Φ) (hflow : ∀ y, HasDerivWithinAt (fun t : ℝ ↦ Φ t y) (F y) (Ici (0 : ℝ)) 0)
    (hg : Differentiable ℝ g) : HasKoopmanGenerator Φ g (fun y ↦ fderiv ℝ g y (F y)) :=
  fun y ↦ hasDerivWithinAt_of_differentiableAt (hΦ.map_zero y) (hflow y) (hg y)

private lemma fderiv_edmdEigenfun_apply {L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (v : Fin L → ℂ) {y w : EuclideanSpace ℝ (Fin N)}
    (hdiff : ∀ l : Fin L, DifferentiableAt ℝ (ψ l) y) :
    fderiv ℝ (edmdEigenfun ψ v) y w = ∑ l : Fin L, fderiv ℝ (ψ l) y w * v l := by
  have heq : edmdEigenfun ψ v = fun z ↦ ∑ l : Fin L, v l • ψ l z := by
    ext z; simp only [edmdEigenfun_apply, smul_eq_mul, mul_comm]
  rw [heq, fderiv_fun_sum (A := fun l z ↦ v l • ψ l z) (fun l _ ↦ (hdiff l).const_smul (v l)),
    FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [fderiv_fun_const_smul (hdiff l) (v l), smul_apply, smul_eq_mul, mul_comm]

private lemma differentiableAt_edmdEigenfun {L N : ℕ} (ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ)
    (v : Fin L → ℂ) {y : EuclideanSpace ℝ (Fin N)}
    (hdiff : ∀ l : Fin L, DifferentiableAt ℝ (ψ l) y) :
    DifferentiableAt ℝ (edmdEigenfun ψ v) y := by
  have heq : edmdEigenfun ψ v = fun z ↦ ∑ l : Fin L, v l • ψ l z := by
    ext z; simp only [edmdEigenfun_apply, smul_eq_mul, mul_comm]
  rw [heq]; exact DifferentiableAt.fun_sum fun l _ ↦ (hdiff l).const_smul (v l)

/-- **Exact continuous-time EDMD eigenfunction recovery**: if `edmdEigenfun ψ v` is a
differentiable Koopman generator eigenfunction of `Φ` with eigenvalue `mu`, the snapshots satisfy
the ODE right-derivative relation at `t = 0`, and `Ψ_x` has full column rank, then
`edmdContK ψ x xdot *ᵥ v = mu • v`. -/
theorem edmdContK_mulVec_of_isKoopmanGenEigenfunction {M L N : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ} {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    {v : Fin L → ℂ} {mu : ℂ} (hΦ : IsSemiflow Φ)
    (hflow : ∀ m : Fin M, HasDerivWithinAt (fun t : ℝ ↦ Φ t (x m)) (xdot m) (Ici (0 : ℝ)) 0)
    (hdiff : ∀ l m, DifferentiableAt ℝ (ψ l) (x m))
    (hgen : IsKoopmanGenEigenfunction Φ (edmdEigenfun ψ v) mu)
    (hinj : Function.Injective (snapshotFeatureMatrix ψ x).mulVec) :
    edmdContK ψ x xdot *ᵥ v = mu • v := by
  rw [edmdContK_eq_pinv]; refine pinv_mul_mulVec_eq_smul hinj ?_; ext m
  have h1 := hasDerivWithinAt_of_differentiableAt (hΦ.map_zero (x m)) (hflow m)
    (differentiableAt_edmdEigenfun ψ v fun l ↦ hdiff l m)
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ edmdEigenfun ψ v (Φ t (x m)))
      (mu * edmdEigenfun ψ v (x m)) (Ici (0 : ℝ)) 0 :=
    (isKoopmanGenEigenfunction_iff_forall.mp hgen) (x m)
  have heq := (h1.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
    (h2.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
  rw [fderiv_edmdEigenfun_apply ψ v fun l ↦ hdiff l m] at heq
  simpa only [Matrix.mulVec, dotProduct, contFeatureDerivMatrix_apply, Pi.smul_apply, smul_eq_mul,
    snapshotFeatureMatrix_apply, edmdEigenfun_apply] using heq

/-- **Exact continuous-time subspace recovery**: if each dictionary element `ψ j` has generator
image `∑ i, ψ i * K i j` on `x m`, the flow has derivative `xdot m` at `t = 0`, `ψ` is
differentiable at `x m`, and `Ψ_x` has full column rank, then `edmdContK ψ x xdot = K`. -/
theorem edmdContK_eq_of_hasKoopmanGenerator {M L N : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ} {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    {K : Matrix (Fin L) (Fin L) ℂ} (hΦ : IsSemiflow Φ)
    (hflow : ∀ m : Fin M, HasDerivWithinAt (fun t : ℝ ↦ Φ t (x m)) (xdot m) (Ici (0 : ℝ)) 0)
    (hdiff : ∀ l m, DifferentiableAt ℝ (ψ l) (x m))
    (hgen : ∀ j : Fin L, HasKoopmanGenerator Φ (ψ j) (fun y ↦ ∑ i : Fin L, ψ i y * K i j))
    (hinj : Function.Injective (snapshotFeatureMatrix ψ x).mulVec) : edmdContK ψ x xdot = K := by
  have hderiv : contFeatureDerivMatrix ψ x xdot = snapshotFeatureMatrix ψ x * K := by
    ext m j
    have h1 := hasDerivWithinAt_of_differentiableAt (hΦ.map_zero (x m)) (hflow m) (hdiff j m)
    have heq := (h1.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
      ((hgen j (x m)).derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
    simpa only [contFeatureDerivMatrix_apply, Matrix.mul_apply, snapshotFeatureMatrix_apply] using
      heq
  rw [edmdContK_eq_pinv, hderiv, ← Matrix.mul_assoc,
    pinv_mul_self_eq_one_of_mulVec_injective hinj, Matrix.one_mul]

/-- **Continuous-to-discrete EDMD eigenvalue bridge**: under a semiflow `Φ`, a continuous-orbit
differentiable generator eigenfunction `edmdEigenfun ψ v` with eigenvalue `mu` gives both
continuous EDMD eigenvalue `mu` and discrete EDMD eigenvalue `Complex.exp (mu * Δt)` on snapshots
`(x m, Φ Δt (x m))` for `0 ≤ Δt`, and when `v ≠ 0` gives a genuine
`IsDiscreteKoopmanEigenfunction (Φ Δt)`. -/
theorem edmdK_mulVec_complexExp_of_isKoopmanGenEigenfunction {M L N : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ} {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    {v : Fin L → ℂ} {mu : ℂ} (hΦ : IsSemiflow Φ)
    (hflow : ∀ m : Fin M, HasDerivWithinAt (fun t : ℝ ↦ Φ t (x m)) (xdot m) (Ici (0 : ℝ)) 0)
    (hdiff : ∀ l m, DifferentiableAt ℝ (ψ l) (x m))
    (hcont : HasContinuousKoopmanOrbit Φ (edmdEigenfun ψ v))
    (hgen : IsKoopmanGenEigenfunction Φ (edmdEigenfun ψ v) mu)
    (hinj : Function.Injective (snapshotFeatureMatrix ψ x).mulVec) (hv : v ≠ 0) {Δt : ℝ}
    (hΔt : 0 ≤ Δt) :
    edmdContK ψ x xdot *ᵥ v = mu • v ∧
    IsDiscreteKoopmanEigenfunction (Φ Δt) (edmdEigenfun ψ v) (Complex.exp (mu * (Δt : ℂ))) ∧
    edmdK ψ x (fun m ↦ Φ Δt (x m)) *ᵥ v = Complex.exp (mu * (Δt : ℂ)) • v := by
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp fun h0 ↦ hv (hinj (by rwa [Matrix.mulVec_zero]))
  have hne : ∃ y, edmdEigenfun ψ v y ≠ 0 :=
    ⟨x m₀, by simpa only [snapshotFeatureMatrix_mulVec_apply, Pi.zero_apply] using hm₀⟩
  have hdisc := isDiscreteKoopmanEigenfunction_of_isKoopmanGenEigenfunction hΦ hcont hgen hne hΔt
  exact ⟨edmdContK_mulVec_of_isKoopmanGenEigenfunction hΦ hflow hdiff hgen hinj, hdisc,
    edmdK_mulVec_of_isDiscreteKoopmanEigenfunction hdisc (fun _ ↦ rfl) hinj⟩

section MatrixExpBridge

open scoped Matrix.Norms.Operator

/-- Matrix-exponential eigenvalue conversion: if `K *ᵥ v = mu • v`, then
`NormedSpace.exp (Δt • K) *ᵥ v = Complex.exp (mu * Δt) • v`. -/
theorem exp_smul_mulVec_eq_complexExp_smul {L : ℕ} {K : Matrix (Fin L) (Fin L) ℂ}
    {v : Fin L → ℂ} {mu : ℂ} (hK : K *ᵥ v = mu • v) (Δt : ℂ) :
    NormedSpace.exp (Δt • K) *ᵥ v = Complex.exp (mu * Δt) • v := by
  have hpow : ∀ n : ℕ, ((Δt • K) ^ n) *ᵥ v = ((mu * Δt) ^ n) • v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec, hK,
        smul_smul, smul_smul, pow_succ']; congr 1; ring
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Δt • K)
  have hcont : Continuous fun M : Matrix (Fin L) (Fin L) ℂ ↦ M *ᵥ v := by
    rw [continuous_pi_iff]; intro i; simp only [Matrix.mulVec, dotProduct]; fun_prop
  have hsum_v : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • ((mu * Δt) ^ n • v)))
      (NormedSpace.exp (Δt • K) *ᵥ v) := by
    refine (hsum.map (AddMonoidHom.mk' (fun M : Matrix (Fin L) (Fin L) ℂ ↦ M *ᵥ v)
      (fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v)) hcont).congr_fun fun n ↦ ?_
    symm; change ((n.factorial : ℂ)⁻¹ • (Δt • K) ^ n) *ᵥ v = _; rw [Matrix.smul_mulVec, hpow n]
  have hsum_exp : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (mu * Δt) ^ n))
      (Complex.exp (mu * Δt)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (mu * Δt)
  exact hsum_v.unique <| (hsum_exp.smul_const v).congr_fun fun n ↦ by simp [smul_smul]

end MatrixExpBridge

end ContinuousEDMD

/-! ### 4. Joint intended-domain non-vacuity witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- **Concrete discrete-time EDMD non-vacuity witness** on `EuclideanSpace ℝ (Fin 2)` with
`T(x₀, x₁) = (2 x₀, 3 x₁ + x₀²)`, dictionary `ψ = ![x₀², x₁]`, and 3 snapshots
(`Fin 3 × Fin 2`): verifies full column rank of `Ψ_x`, exact subspace and eigenfunction recovery,
`A'` independence for full row rank `A'₁`, and strict norm drop / non-uniqueness for rank-deficient
`A'₂`. -/
theorem discrete_edmd_nonlinear_fin3_fin2_witness :
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0, 3 * x 1 + x 0 ^ 2]
    let ψ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ :=
      ![fun x ↦ ((x 0 ^ 2 : ℝ) : ℂ), fun x ↦ (x 1 : ℂ)]
    let x_prev : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]
    let x_next : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun m ↦ T (x_prev m)
    let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4, 1], ![0, 3]]
    let A'₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![0, 1]]
    let A'₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
    Function.Injective (snapshotFeatureMatrix ψ x_prev).mulVec ∧
    IsDiscreteKoopmanInvariantSubspace T (Submodule.span ℂ (Set.range ψ)) ∧
    edmdK ψ x_prev x_next = K ∧ edmdK ψ x_prev x_next *ᵥ ![1, -1] = (3 : ℂ) • ![1, -1] ∧
    Function.Injective A'₁.vecMul ∧ edmdKOpt ψ x_prev x_next A'₁ = K ∧
    (∀ K', (∀ K'', edmdCost ψ x_prev x_next A'₁ K' ≤ edmdCost ψ x_prev x_next A'₁ K'') →
      K' = K) ∧
    ¬ Function.Injective A'₂.vecMul ∧
    edmdKOpt ψ x_prev x_next A'₂ = Matrix.of ![![4, 0], ![0, 0]] ∧
    edmdKOpt ψ x_prev x_next A'₂ ≠ K ∧
    edmdCost ψ x_prev x_next A'₂ (edmdKOpt ψ x_prev x_next A'₂) = 0 ∧
    edmdCost ψ x_prev x_next A'₂ K = 0 ∧ ‖edmdKOpt ψ x_prev x_next A'₂‖ < ‖K‖ := by
  intro T ψ x_prev x_next K A'₁ A'₂
  have hΨ_inj : Function.Injective (snapshotFeatureMatrix ψ x_prev).mulVec := fun v w hvw ↦ by
    ext i; have h0 := congrFun hvw 0; have h1 := congrFun hvw 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, snapshotFeatureMatrix_apply, ψ, x_prev,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    norm_num at h0 h1; fin_cases i <;> assumption
  have hK : ∀ j x, ψ j (T x) = ∑ i, ψ i x * K i j := fun j x ↦ by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.sum_univ_two, ψ, T, K,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, mul_zero, add_zero, mul_one,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow] <;> ring
  have hedmdK := edmdK_eq_of_isDiscreteKoopmanInvariantSubspace hK (fun _ ↦ rfl) hΨ_inj
  have heig : IsDiscreteKoopmanEigenfunction T (edmdEigenfun ψ ![1, -1]) 3 :=
    ⟨⟨WithLp.toLp 2 ![1, 0], by simp [edmdEigenfun_apply, ψ, Fin.sum_univ_two]⟩, fun x ↦ by
      simp only [edmdEigenfun_apply, Fin.sum_univ_two, ψ, T, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_neg, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_add]; ring⟩
  have hA1_inj : Function.Injective A'₁.vecMul := fun v w hvw ↦ by
    ext i; have h0 := congrFun hvw 0; have h1 := congrFun hvw 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, A'₁, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at h0 h1
    fin_cases i <;> [exact h0; (rw [h0] at h1; exact add_left_cancel h1)]
  have hA2_not_inj : ¬ Function.Injective A'₂.vecMul := fun hinj ↦ by
    have h01 := congrFun (hinj (show A'₂.vecMul ![0, 1] = A'₂.vecMul ![0, 0] by
      ext i; fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, A'₂])) 1
    simp at h01
  have hA2_mul : A'₂ * A'₂ᴴ = Matrix.of ![![(1 : ℂ), 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A'₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hKOpt2 : edmdKOpt ψ x_prev x_next A'₂ = Matrix.of ![![4, 0], ![0, 0]] := by
    rw [edmdKOpt_def, ← edmdK_def, hedmdK, hA2_mul, Matrix.pinv_fin_two_proj]
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]
  have hcost_K : edmdCost ψ x_prev x_next A'₂ K = 0 := by
    rw [edmdCost_apply, show snapshotFeatureMatrix ψ x_next = snapshotFeatureMatrix ψ x_prev * K by
      ext m j; simp only [snapshotFeatureMatrix_apply, Matrix.mul_apply, x_next, hK j (x_prev m)],
      sub_self, Matrix.zero_mul, norm_zero, sq, mul_zero]
  exact ⟨hΨ_inj, (isDiscreteKoopmanInvariantSubspace_span_iff T ψ).mpr ⟨K, hK⟩, hedmdK,
    edmdK_mulVec_of_isDiscreteKoopmanEigenfunction heig (fun _ ↦ rfl) hΨ_inj, hA1_inj,
    by rw [edmdKOpt_eq_edmdK_of_vecMul_injective ψ x_prev x_next hA1_inj, hedmdK],
    fun K' hmin ↦ by rw [eq_edmdK_of_isMin_edmdCost hΨ_inj hA1_inj hmin, hedmdK],
    hA2_not_inj, hKOpt2, fun h ↦ by
      have h11 := congrFun (congrFun (hKOpt2.symm.trans h) 1) 1; simp [K] at h11,
    le_antisymm (((minNorm_edmdCost_iff_eq_edmdKOpt ψ x_prev x_next A'₂ _).mpr rfl).1 K |>.trans
      hcost_K.le) (sq_nonneg _), hcost_K, (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [hKOpt2, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
      norm_num [Fin.sum_univ_two, K]⟩

private lemma differentiableAt_coord {j : Fin 2} (y : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) y :=
  (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) j).differentiableAt

private lemma differentiableAt_coord_sq (y : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) y := by
  simpa only [sq] using (differentiableAt_coord (j := 0) y).fun_mul (differentiableAt_coord y)

private lemma hasDerivWithinAt_fixedPointFlow_vec {mu lam : ℝ} (h : lam ≠ 2 * mu)
    (y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivWithinAt (fun t : ℝ ↦ fixedPointFlow mu lam t y)
      (WithLp.toLp 2 ![mu * y 0, lam * (y 1 - y 0 ^ 2)]) (Ici (0 : ℝ)) 0 := by
  have hsf0 : fixedPointFlow mu lam 0 y = y := (isSemiflow_fixedPointFlow h).map_zero y
  have h0' : HasFDerivAt (fun t : ℝ ↦ fixedPointFlow mu lam t y 0)
      (ContinuousLinearMap.toSpanSingleton ℝ (mu * y 0)) 0 := by
    have h0 := (hasDerivAt_fixedPointFlow_zero mu lam y 0).hasFDerivAt
    rwa [congrFun (congrArg WithLp.ofLp hsf0) 0] at h0
  have h1' : HasFDerivAt (fun t : ℝ ↦ fixedPointFlow mu lam t y 1)
      (ContinuousLinearMap.toSpanSingleton ℝ (lam * (y 1 - y 0 ^ 2))) 0 := by
    have h1 := (hasDerivAt_fixedPointFlow_one h y 0).hasFDerivAt
    rwa [congrFun (congrArg WithLp.ofLp hsf0) 0, congrFun (congrArg WithLp.ofLp hsf0) 1] at h1
  have hpi : HasFDerivAt (fun t : ℝ ↦ fun i : Fin 2 ↦ fixedPointFlow mu lam t y i)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (![mu * y 0, lam * (y 1 - y 0 ^ 2)] i)) 0 := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp 0
    hpi).hasDerivAt.hasDerivWithinAt.congr_deriv ?_
  ext i; fin_cases i <;> simp

/-- **Concrete continuous-time EDMD non-vacuity witness** on `fixedPointFlow (-1 / 20) (-1)` with
dictionary `![fpEig₁ (-1 / 20) (-1), fpEig₂, fpEig₃]` at three non-collinear states: verifies
non-collinearity, full column rank of `Ψ_x`, exact `edmdContK = diagonal ![-1, -1/20, -1/10]`,
eigenvalue bridge `exp (mu * Δt)` for `0 ≤ Δt`, and global state reconstruction via `fpModesMatrix`.
-/
theorem continuous_edmd_fixedPoint_witness :
    let Φ := fixedPointFlow (-1 / 20) (-1)
    let ψ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℂ := ![fpEig₁ (-1 / 20) (-1), fpEig₂, fpEig₃]
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
    let xdot : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      fun m ↦ WithLp.toLp 2 ![(-1 / 20 : ℝ) * x m 0, (-1 : ℝ) * (x m 1 - x m 0 ^ 2)]
    let eigvals : Fin 3 → ℂ := ![-1, -1 / 20, -1 / 10]
    LinearIndependent ℝ ![x 1 - x 0, x 2 - x 0] ∧
    Function.Injective (snapshotFeatureMatrix ψ x).mulVec ∧
    (∀ m : Fin 3, HasDerivWithinAt (fun t : ℝ ↦ Φ t (x m)) (xdot m) (Ici (0 : ℝ)) 0) ∧
    (∀ l m, DifferentiableAt ℝ (ψ l) (x m)) ∧ edmdContK ψ x xdot = Matrix.diagonal eigvals ∧
    (∀ i : Fin 3, edmdContK ψ x xdot *ᵥ Pi.single i 1 = eigvals i • Pi.single i 1) ∧
    (∀ ⦃Δt : ℝ⦄, 0 ≤ Δt → ∀ i : Fin 3, edmdK ψ x (fun m ↦ Φ Δt (x m)) *ᵥ Pi.single i 1 =
      Complex.exp (eigvals i * (Δt : ℂ)) • Pi.single i 1) ∧
    edmdModeMatrix ψ x (1 : Matrix (Fin 3) (Fin 3) ℂ) (fun y j ↦ (y j : ℂ)) =
      (fpModesMatrix (-1 / 20) (-1))ᵀ ∧
    (∀ (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2), (y j : ℂ) = ∑ i : Fin 3,
      edmdEigenfun ψ (fun l ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) l i) y *
        edmdModeMatrix ψ x (1 : Matrix (Fin 3) (Fin 3) ℂ) (fun z k ↦ (z k : ℂ)) i j) := by
  intro Φ ψ x xdot eigvals
  have hne : (-1 : ℝ) ≠ 2 * (-1 / 20 : ℝ) := by norm_num
  have hsf : IsSemiflow Φ := isSemiflow_fixedPointFlow hne
  have hlin : LinearIndependent ℝ ![x 1 - x 0, x 2 - x 0] := by
    rw [Fintype.linearIndependent_iff]; intro a ha; rw [Fin.sum_univ_two] at ha
    have h0 := congrFun (congrArg WithLp.ofLp ha) 0; have h1 := congrFun (congrArg WithLp.ofLp ha) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1
    norm_num at h0 h1; intro i; fin_cases i <;> dsimp <;> linarith
  have hΨ_inj : Function.Injective (snapshotFeatureMatrix ψ x).mulVec := fun v w hvw ↦ by
    ext i; have h0 := congrFun hvw 0; have h1 := congrFun hvw 1; have h2 := congrFun hvw 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, snapshotFeatureMatrix_apply, ψ, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, fpEig₁_apply, fpEig₂_apply, fpEig₃_apply] at h0 h1 h2
    norm_num at h0 h1 h2
    have hv0 : v 0 = w 0 := h0; rw [hv0] at h1 h2
    have hv1 : v 1 = w 1 := (mul_eq_zero.mp (show 2 * (v 1 - w 1) = 0 by
      linear_combination h1 - h2)).resolve_left (by norm_num) |> sub_eq_zero.mp
    have hv2 : v 2 = w 2 := by linear_combination h1 - hv1
    fin_cases i <;> assumption
  have hflow : ∀ m : Fin 3, HasDerivWithinAt (fun t : ℝ ↦ Φ t (x m)) (xdot m) (Ici (0 : ℝ)) 0 :=
    fun m ↦ hasDerivWithinAt_fixedPointFlow_vec hne (x m)
  have hdiff : ∀ l m, DifferentiableAt ℝ (ψ l) (x m) := fun l m ↦ by
    fin_cases l
    · exact (Complex.ofRealCLM.differentiableAt.comp (x m) ((differentiableAt_coord (x m)).sub
        ((differentiableAt_coord_sq (x m)).const_mul _))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ fpEig₁_apply _ _ z)
    · exact (Complex.ofRealCLM.differentiableAt.comp (x m)
        (differentiableAt_coord (x m))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ fpEig₂_apply z)
    · exact (Complex.ofRealCLM.differentiableAt.comp (x m)
        (differentiableAt_coord_sq (x m))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ fpEig₃_apply z)
  have hψ_gen : ∀ l : Fin 3, IsKoopmanGenEigenfunction Φ (ψ l) (eigvals l) := fun l ↦ by
    match l with
    | 0 => simpa only [ψ, eigvals, Matrix.cons_val_zero, Complex.ofReal_neg, Complex.ofReal_one]
        using isKoopmanGenEigenfunction_fpEig₁ hne
    | 1 => simpa only [ψ, eigvals, Matrix.cons_val_one, Matrix.tail_cons, Matrix.cons_val_zero,
        Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
        isKoopmanGenEigenfunction_fpEig₂ hne
    | 2 => simpa only [ψ, eigvals, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        show ((2 * (-1 / 20 : ℝ) : ℝ) : ℂ) = (-1 / 10 : ℂ) by norm_num] using
        isKoopmanGenEigenfunction_fpEig₃ hne
  have hgen_comp : ∀ l : Fin 3,
      HasKoopmanGenerator Φ (ψ l) (fun y ↦ ∑ i : Fin 3, ψ i y * Matrix.diagonal eigvals i l) := by
    intro l; rw [show (fun y ↦ ∑ i : Fin 3, ψ i y * Matrix.diagonal eigvals i l) = eigvals l • ψ l
      by ext y; simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul, mul_comm]]
    exact hψ_gen l
  have hbridge : ∀ i : Fin 3, edmdContK ψ x xdot *ᵥ Pi.single i 1 = eigvals i • Pi.single i 1 ∧
      ∀ ⦃Δt : ℝ⦄, 0 ≤ Δt → edmdK ψ x (fun m ↦ Φ Δt (x m)) *ᵥ Pi.single i 1 =
        Complex.exp (eigvals i * (Δt : ℂ)) • Pi.single i 1 := fun i ↦ by
    have hev : edmdEigenfun ψ (Pi.single i 1) = ψ i := by
      ext y; simp only [edmdEigenfun_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hcont : HasContinuousKoopmanOrbit Φ (edmdEigenfun ψ (Pi.single i 1)) := by
      rw [hev]; fin_cases i <;> [exact hasContinuousKoopmanOrbit_fpEig₁ hne;
        exact hasContinuousKoopmanOrbit_fpEig₂ _ _; exact hasContinuousKoopmanOrbit_fpEig₃ _ _]
    have hne_vec : (Pi.single i (1 : ℂ) : Fin 3 → ℂ) ≠ 0 := fun h0 ↦ by
      have hi := congrFun h0 i; simp at hi
    exact ⟨(edmdK_mulVec_complexExp_of_isKoopmanGenEigenfunction hsf hflow hdiff hcont
        (by rw [hev]; exact hψ_gen i) hΨ_inj hne_vec zero_le_one).1,
      fun Δt hΔt ↦ (edmdK_mulVec_complexExp_of_isKoopmanGenEigenfunction hsf hflow hdiff hcont
        (by rw [hev]; exact hψ_gen i) hΨ_inj hne_vec hΔt).2.2⟩
  have hreconstruct_pt : ∀ (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 2),
      (y j : ℂ) = ∑ i : Fin 3, ψ i y * fpModesMatrix (-1 / 20) (-1) j i := fun y j ↦ by
    fin_cases j
    · simp [Fin.sum_univ_three, ψ, fpModesMatrix_apply]
    · simp [Fin.sum_univ_three, ψ, fpModesMatrix_apply, fpEig₁_apply, fpEig₃_apply]; ring
  have hmodes_span : ∀ j : Fin 2, ∃ b : Fin 3 → ℂ, ∀ y : EuclideanSpace ℝ (Fin 2),
      (y j : ℂ) = ∑ i : Fin 3,
        edmdEigenfun ψ (fun l ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) l i) y * b i := fun j ↦
    ⟨fun i ↦ fpModesMatrix (-1 / 20) (-1) j i, fun y ↦ by
      simpa only [edmdEigenfun_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hreconstruct_pt y j⟩
  have hV_inj : Function.Injective (snapshotFeatureMatrix ψ x *
      (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec := by rwa [Matrix.mul_one]
  have hmode_eq : edmdModeMatrix ψ x (1 : Matrix (Fin 3) (Fin 3) ℂ) (fun y j ↦ (y j : ℂ)) =
      (fpModesMatrix (-1 / 20) (-1))ᵀ := by
    have hsnap : observableSnapshotMatrix (fun y j ↦ (y j : ℂ)) x =
        (snapshotFeatureMatrix ψ x * (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
          (fpModesMatrix (-1 / 20) (-1))ᵀ := by
      ext m j; rw [Matrix.mul_one, observableSnapshotMatrix_apply, Matrix.mul_apply]
      simpa only [snapshotFeatureMatrix_apply, Matrix.transpose_apply] using hreconstruct_pt (x m) j
    rw [edmdModeMatrix_def, hsnap, ← Matrix.mul_assoc,
      pinv_mul_self_eq_one_of_mulVec_injective hV_inj, Matrix.one_mul]
  exact ⟨hlin, hΨ_inj, hflow, hdiff,
    edmdContK_eq_of_hasKoopmanGenerator hsf hflow hdiff hgen_comp hΨ_inj,
    fun i ↦ (hbridge i).1, fun _ hΔt i ↦ (hbridge i).2 hΔt, hmode_eq,
    edmdEigenfun_reconstruct_forall_of_mulVec_injective hmodes_span hV_inj⟩

end Witnesses

end Papers.arxiv_2002_10637
