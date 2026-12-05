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

public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Papers.arxiv_2002_10637.FrobeniusLeastSquares
public import Papers.arxiv_2002_10637.KoopmanSubspace

/-!
# Multi-Task ElasticNet Feature Selection and Sparse DMD Relaxation

Formalization of Section 3.2 (Eqs. (3.6)–(3.14)) and its fixed-point attractor regime
(Section 4.1.1) from Pan, Arnold-Medabalimi, and Duraisamy (`arXiv:2002.10637`), covering
multi-step prediction and initial-condition scaling matrices, the complex row $\ell_{2,1}$ norm
and its `PiLp` block-group-norm equivalence, multi-task ElasticNet strict convexity and unique
minimization, unbiased least-squares refitting, and multi-task Lasso relaxation of
sparsity-promoting DMD (`spDMD`).

## Main declarations

- **Multi-step prediction & scaling**: `multiStepPredMatrix`, `diagInit`, `multiStepScaledMatrix`,
  `multiStepScaledMatrix_mul_diagInit`, `multiStepPredMatrix_mul_invDiagInit`,
  `multiStepPredMatrix_mul_invDiagInit_mul`, `snapshotFeatureMatrix_eq_multiStepPredMatrix`,
  `snapshotFeatureMatrix_iterate_eq_multiStepPredMatrix`.
- **Complex row $\ell_{2,1}$ norm & `PiLp` bridge**: `complexRowL2Norm`, `complexRowL2L1Norm`,
  `matrixBlockLpEquiv`, `complexRowL2L1Norm_eq_weightedGroupL21`, `continuous_complexRowL2L1Norm`,
  `convexOn_complexRowL2L1Norm`.
- **Complex $\ell_{2,1}$ witness & Figure 2 benchmark matrices**:
  `l21_missing_norm_complex_counterexample`, `binarySingleRowMatrix`, `binaryDiagMatrix`,
  `binaryOnePerRowMatrix`, `binarySplitTwoRowsMatrix`, `binarySplitRowZeroOneMatrix`,
  `complexRowL2L1Norm_binarySingleRowMatrix`, `complexRowL2L1Norm_binaryDiagMatrix`,
  `complexRowL2L1Norm_binaryOnePerRowMatrix`, `complexRowL2L1Norm_binarySplitTwoRowsMatrix`,
  `complexRowL2L1Norm_binarySplitRowZeroOneMatrix`, `fig_l21_norm_ineq`,
  `fig_l21_fin_five_strict`, `fig_l21_exact_panels_fin_five`.
- **Multi-task ElasticNet & unbiased refit**: `multiTaskElasticNetObj`,
  `multiTaskElasticNetObj_nonneg`, `continuous_multiTaskElasticNetObj`,
  `convexOn_multiTaskElasticNetObj`, `strictConvexOn_multiTaskElasticNetObj`,
  `existsUnique_isMinOn_multiTaskElasticNetObj`, `isMinOn_multiTaskElasticNetObj_scaled_iff`,
  `eq_pinv_mul_of_isMinOn_multiTaskElasticNetObj_zero`,
  `isMinOn_multiTaskElasticNetObj_zero_iff_eq_pinv_mul`.
- **Multi-task Lasso & `spDMD` relaxation**: `multiTaskLassoObj`, `spDmdObj`,
  `complexRowL2L1Norm_diagonal_mul_transpose`, `multiTaskLassoObj_diagonal_mul_transpose`,
  `multiTaskLasso_relaxes_spDmd`.
- **Intended-domain witnesses**: `fixedPoint_collinear_elasticNet_witness`,
  `spDmd_strict_relaxation_gap_witness`.

## Source correspondence

- **Section 3.2, Eqs. (3.6)–(3.8)**: `multiStepPredMatrix`, `diagInit`, `multiStepScaledMatrix`,
  and exact bridges to `snapshotFeatureMatrix`.
- **Section 3.2, Eqs. (3.9)–(3.11) and Figure 2**: `complexRowL2Norm`, `complexRowL2L1Norm`,
  `multiTaskElasticNetObj`, strict convexity, unique minimization, Figure 2 binary matrices, and
  unbiased refit `B = Ψ_{L_r}⁺ X`.
- **Section 3.2.1, Eqs. (3.12)–(3.14)**: `multiTaskLassoObj`, `spDmdObj`, and
  `multiTaskLasso_relaxes_spDmd`.
- **Section 4.1.1**: fixed-point witness with $\rho = 99/100$.

## Formalization notes

- **Section 3.2, Eq. (3.11)**: The intermediate display writes `‖W‖_{2,1} = ∑_i √(∑_j W_{ij}^2)`
  without modulus bars around `W_{ij}`, while the right-hand side writes `∑_i ‖w_i‖_2` for
  `W ∈ ℂ^{\hat{L} × N}`. Over `ℂ`, `W_{ij}^2` need not be nonnegative
  (`l21_missing_norm_complex_counterexample`); the formalization uses the standard complex
  Euclidean row norm `∑_j ‖W_{ij}‖^2` (`complexRowL2Norm`), matching `∑_i ‖w_i‖_2`.
-/

@[expose] public section

open Dynamics.Semigroup Set
open scoped Matrix ComplexOrder

noncomputable section

namespace Papers.arxiv_2002_10637

/-! ### 1. Multi-step prediction and initial-condition scaling matrices -/

section MultiStepPrediction

/-- Multi-step Koopman prediction feature matrix `\hat{Ψ}_{\hat{L}} ∈ ℂ^{M × L}` with
`(m, l)` entry `exp (lam l * (m * Δt)) * φ l x₀`. -/
def multiStepPredMatrix {X : Type*} (M : ℕ) {L : ℕ} (φ : Fin L → X → ℂ) (x₀ : X)
    (lam : Fin L → ℂ) (Δt : ℝ) : Matrix (Fin M) (Fin L) ℂ :=
  Matrix.of fun (m : Fin M) (l : Fin L) ↦
    Complex.exp (lam l * (((m : ℕ) : ℂ) * (Δt : ℂ))) * φ l x₀
lemma multiStepPredMatrix_def {X : Type*} (M : ℕ) {L : ℕ} (φ : Fin L → X → ℂ) (x₀ : X)
    (lam : Fin L → ℂ) (Δt : ℝ) : multiStepPredMatrix M φ x₀ lam Δt = Matrix.of fun (m : Fin M)
      (l : Fin L) ↦ Complex.exp (lam l * (((m : ℕ) : ℂ) * (Δt : ℂ))) * φ l x₀ := rfl
@[simp, grind =] lemma multiStepPredMatrix_apply {X : Type*} (M : ℕ) {L : ℕ} (φ : Fin L → X → ℂ)
    (x₀ : X) (lam : Fin L → ℂ) (Δt : ℝ) (m : Fin M) (l : Fin L) :
    multiStepPredMatrix M φ x₀ lam Δt m l =
      Complex.exp (lam l * (((m : ℕ) : ℂ) * (Δt : ℂ))) * φ l x₀ := rfl

/-- Diagonal initial-condition observable matrix `Λ_{ini} = diag (φ 0 x₀, ..., φ (L-1) x₀)`. -/
def diagInit {X : Type*} {L : ℕ} (φ : Fin L → X → ℂ) (x₀ : X) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal fun l ↦ φ l x₀
lemma diagInit_def {X : Type*} {L : ℕ} (φ : Fin L → X → ℂ) (x₀ : X) :
    diagInit φ x₀ = Matrix.diagonal fun l ↦ φ l x₀ := rfl
@[simp, grind =] lemma diagInit_apply {X : Type*} {L : ℕ} (φ : Fin L → X → ℂ) (x₀ : X)
    (i j : Fin L) : diagInit φ x₀ i j = Matrix.diagonal (fun l ↦ φ l x₀) i j := rfl

/-- Scaled multi-step prediction feature matrix `\hat{Ψ}_{L,scaled} ∈ ℂ^{M × L}` with `(m, l)`
entry `exp (lam l * (m * Δt))`. -/
def multiStepScaledMatrix (M : ℕ) {L : ℕ} (lam : Fin L → ℂ) (Δt : ℝ) : Matrix (Fin M) (Fin L) ℂ :=
  Matrix.of fun (m : Fin M) (l : Fin L) ↦ Complex.exp (lam l * (((m : ℕ) : ℂ) * (Δt : ℂ)))
lemma multiStepScaledMatrix_def (M : ℕ) {L : ℕ} (lam : Fin L → ℂ) (Δt : ℝ) :
    multiStepScaledMatrix M lam Δt = Matrix.of fun (m : Fin M) (l : Fin L) ↦
      Complex.exp (lam l * (((m : ℕ) : ℂ) * (Δt : ℂ))) := rfl
@[simp, grind =] lemma multiStepScaledMatrix_apply (M : ℕ) {L : ℕ} (lam : Fin L → ℂ) (Δt : ℝ)
    (m : Fin M) (l : Fin L) : multiStepScaledMatrix M lam Δt m l =
    Complex.exp (lam l * (((m : ℕ) : ℂ) * (Δt : ℂ))) := rfl

/-- Explicit inverse of `diagInit φ x₀` when every initial observable value `φ l x₀` is nonzero. -/
theorem inv_diagInit_eq_diagonal {X : Type*} {L : ℕ} {φ : Fin L → X → ℂ} {x₀ : X}
    (hφ : ∀ l : Fin L, φ l x₀ ≠ 0) : (diagInit φ x₀)⁻¹ = Matrix.diagonal fun l ↦ (φ l x₀)⁻¹ := by
  have hmul : diagInit φ x₀ * Matrix.diagonal (fun l ↦ (φ l x₀)⁻¹) = 1 := by
    rw [diagInit_def, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, mul_inv_cancel₀ (hφ j)]
  exact Matrix.inv_eq_right_inv hmul

/-- Left-inverse identity `(diagInit φ x₀)⁻¹ * diagInit φ x₀ = 1` when `∀ l, φ l x₀ ≠ 0`. -/
theorem inv_diagInit_mul_diagInit {X : Type*} {L : ℕ} {φ : Fin L → X → ℂ} {x₀ : X}
    (hφ : ∀ l : Fin L, φ l x₀ ≠ 0) : (diagInit φ x₀)⁻¹ * diagInit φ x₀ = 1 := by
  rw [inv_diagInit_eq_diagonal hφ, diagInit_def, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, inv_mul_cancel₀ (hφ j)]

/-- Right-inverse identity `diagInit φ x₀ * (diagInit φ x₀)⁻¹ = 1` when `∀ l, φ l x₀ ≠ 0`. -/
theorem diagInit_mul_inv_diagInit {X : Type*} {L : ℕ} {φ : Fin L → X → ℂ} {x₀ : X}
    (hφ : ∀ l : Fin L, φ l x₀ ≠ 0) : diagInit φ x₀ * (diagInit φ x₀)⁻¹ = 1 := by
  rw [inv_diagInit_eq_diagonal hφ, diagInit_def, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, mul_inv_cancel₀ (hφ j)]

/-- Unscaled factorization `multiStepScaledMatrix M lam Δt * diagInit φ x₀ =
multiStepPredMatrix M φ x₀ lam Δt`. -/
theorem multiStepScaledMatrix_mul_diagInit {X : Type*} (M : ℕ) {L : ℕ} (φ : Fin L → X → ℂ)
    (x₀ : X) (lam : Fin L → ℂ) (Δt : ℝ) :
    multiStepScaledMatrix M lam Δt * diagInit φ x₀ = multiStepPredMatrix M φ x₀ lam Δt := by
  ext m l
  simp only [Matrix.mul_apply, multiStepScaledMatrix_apply, diagInit_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, multiStepPredMatrix_apply]

/-- Initial-condition scaling normalization `multiStepPredMatrix * (diagInit φ x₀)⁻¹ =
multiStepScaledMatrix` when `∀ l, φ l x₀ ≠ 0`. -/
theorem multiStepPredMatrix_mul_invDiagInit {X : Type*} (M : ℕ) {L : ℕ} {φ : Fin L → X → ℂ}
    {x₀ : X} (hφ : ∀ l : Fin L, φ l x₀ ≠ 0) (lam : Fin L → ℂ) (Δt : ℝ) :
    multiStepPredMatrix M φ x₀ lam Δt * (diagInit φ x₀)⁻¹ = multiStepScaledMatrix M lam Δt := by
  rw [← multiStepScaledMatrix_mul_diagInit M φ x₀ lam Δt, Matrix.mul_assoc,
    diagInit_mul_inv_diagInit hφ, Matrix.mul_one]

/-- Recovery of the unscaled prediction product from scaled mode coefficients `B'` via
`B = (diagInit φ x₀)⁻¹ * B'` when `∀ l, φ l x₀ ≠ 0`. -/
theorem multiStepPredMatrix_mul_invDiagInit_mul {X : Type*} {M L N : ℕ} {φ : Fin L → X → ℂ}
    {x₀ : X} (hφ : ∀ l : Fin L, φ l x₀ ≠ 0) (lam : Fin L → ℂ) (Δt : ℝ)
    (B' : Matrix (Fin L) (Fin N) ℂ) : multiStepPredMatrix M φ x₀ lam Δt * ((diagInit φ x₀)⁻¹ * B') =
    multiStepScaledMatrix M lam Δt * B' := by
  rw [← Matrix.mul_assoc, multiStepPredMatrix_mul_invDiagInit M hφ lam Δt]

/-- Exact bridge to `snapshotFeatureMatrix` along uniform continuous semiflow samples
`Φ (m * Δt) x₀` for Koopman generator eigenfunctions when `0 ≤ Δt`. -/
theorem snapshotFeatureMatrix_eq_multiStepPredMatrix {X : Type*} {M L : ℕ} {Φ : ℝ → X → X}
    {φ : Fin L → X → ℂ} {x₀ : X} {lam : Fin L → ℂ} {Δt : ℝ} (hΦ : IsSemiflow Φ)
    (hcont : ∀ l : Fin L, HasContinuousKoopmanOrbit Φ (φ l))
    (hgen : ∀ l : Fin L, IsKoopmanGenEigenfunction Φ (φ l) (lam l)) (hΔt : 0 ≤ Δt) :
    snapshotFeatureMatrix φ (fun m : Fin M ↦ Φ ((m : ℝ) * Δt) x₀) =
      multiStepPredMatrix M φ x₀ lam Δt := by
  ext m l
  rw [snapshotFeatureMatrix_apply, multiStepPredMatrix_apply,
    hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction (hcont l) (hgen l)
      (mul_nonneg (Nat.cast_nonneg m) hΔt) x₀]
  push_cast; rfl

/-- Scaled bridge from `snapshotFeatureMatrix` along uniform continuous semiflow samples to
`multiStepScaledMatrix` when `∀ l, φ l x₀ ≠ 0` and `0 ≤ Δt`. -/
theorem snapshotFeatureMatrix_mul_invDiagInit_eq_multiStepScaledMatrix {X : Type*} {M L : ℕ}
    {Φ : ℝ → X → X} {φ : Fin L → X → ℂ} {x₀ : X} {lam : Fin L → ℂ} {Δt : ℝ} (hΦ : IsSemiflow Φ)
    (hcont : ∀ l : Fin L, HasContinuousKoopmanOrbit Φ (φ l))
    (hgen : ∀ l : Fin L, IsKoopmanGenEigenfunction Φ (φ l) (lam l)) (hΔt : 0 ≤ Δt)
    (hφ : ∀ l : Fin L, φ l x₀ ≠ 0) :
    snapshotFeatureMatrix φ (fun m : Fin M ↦ Φ ((m : ℝ) * Δt) x₀) * (diagInit φ x₀)⁻¹ =
      multiStepScaledMatrix M lam Δt := by
  rw [snapshotFeatureMatrix_eq_multiStepPredMatrix hΦ hcont hgen hΔt,
    multiStepPredMatrix_mul_invDiagInit M hφ lam Δt]

/-- Exact discrete-iterate bridge to `snapshotFeatureMatrix` along `T^[m] x₀` for discrete
Koopman eigenfunctions with eigenvalues `Complex.exp (lam l * Δt)`. -/
theorem snapshotFeatureMatrix_iterate_eq_multiStepPredMatrix {X : Type*} {M L : ℕ} {T : X → X}
    {φ : Fin L → X → ℂ} {x₀ : X} {lam : Fin L → ℂ} {Δt : ℝ}
    (heig : ∀ l : Fin L, IsDiscreteKoopmanEigenfunction T (φ l) (Complex.exp (lam l * (Δt : ℂ)))) :
    snapshotFeatureMatrix φ (fun m : Fin M ↦ T^[m] x₀) = multiStepPredMatrix M φ x₀ lam Δt := by
  ext m l
  rw [snapshotFeatureMatrix_apply, multiStepPredMatrix_apply, (heig l).iterate_eq m x₀,
    ← Complex.exp_nat_mul]
  congr 2; ring

end MultiStepPrediction

/-! ### 2. Complex row $\ell_{2,1}$ norm, `PiLp` bridge, and Figure 2 -/

section ComplexRowL2L1

/-- Row-wise Euclidean $\ell_2$ norm `‖W_i‖_2 = √(∑ j, ‖W i j‖^2)` of row `i` of `W`. -/
def complexRowL2Norm {m n : Type*} [Fintype n] (W : Matrix m n ℂ) (i : m) : ℝ :=
  Real.sqrt (∑ j : n, ‖W i j‖ ^ 2)
lemma complexRowL2Norm_def {m n : Type*} [Fintype n] (W : Matrix m n ℂ) (i : m) :
    complexRowL2Norm W i = Real.sqrt (∑ j : n, ‖W i j‖ ^ 2) := rfl

lemma complexRowL2Norm_eq_norm_toLp {m n : Type*} [Fintype n] (W : Matrix m n ℂ) (i : m) :
    complexRowL2Norm W i = ‖WithLp.toLp 2 (fun j : n ↦ W i j)‖ := by
  rw [complexRowL2Norm_def, PiLp.norm_eq_of_L2]

lemma complexRowL2Norm_nonneg {m n : Type*} [Fintype n] (W : Matrix m n ℂ) (i : m) :
    0 ≤ complexRowL2Norm W i := Real.sqrt_nonneg _

@[simp, grind =] lemma complexRowL2Norm_zero {m n : Type*} [Fintype n] (i : m) :
    complexRowL2Norm (0 : Matrix m n ℂ) i = 0 := by simp [complexRowL2Norm_def]

@[simp, grind =] lemma complexRowL2Norm_neg {m n : Type*} [Fintype n] (W : Matrix m n ℂ)
    (i : m) : complexRowL2Norm (-W) i = complexRowL2Norm W i := by simp [complexRowL2Norm_def]

/-- Complex scalar homogeneity `complexRowL2Norm (c • W) i = ‖c‖ * complexRowL2Norm W i`. -/
theorem complexRowL2Norm_smul {m n : Type*} [Fintype n] (c : ℂ) (W : Matrix m n ℂ) (i : m) :
    complexRowL2Norm (c • W) i = ‖c‖ * complexRowL2Norm W i := by
  rw [complexRowL2Norm_eq_norm_toLp, complexRowL2Norm_eq_norm_toLp, ← norm_smul c]
  exact congrArg norm (by ext j; rfl)

/-- Real scalar homogeneity `complexRowL2Norm (r • W) i = |r| * complexRowL2Norm W i`. -/
theorem complexRowL2Norm_real_smul {m n : Type*} [Fintype n] (r : ℝ) (W : Matrix m n ℂ) (i : m) :
    complexRowL2Norm (r • W) i = |r| * complexRowL2Norm W i := by
  rw [complexRowL2Norm_eq_norm_toLp, complexRowL2Norm_eq_norm_toLp, ← Real.norm_eq_abs,
    ← norm_smul r]
  exact congrArg norm (by ext j; rfl)

/-- Row-wise triangle inequality for `complexRowL2Norm`. -/
theorem complexRowL2Norm_add_le {m n : Type*} [Fintype n] (W₁ W₂ : Matrix m n ℂ) (i : m) :
    complexRowL2Norm (W₁ + W₂) i ≤ complexRowL2Norm W₁ i + complexRowL2Norm W₂ i := by
  rw [complexRowL2Norm_eq_norm_toLp, complexRowL2Norm_eq_norm_toLp, complexRowL2Norm_eq_norm_toLp]
  exact (congrArg norm (by ext j; rfl : (WithLp.toLp 2 fun j ↦ (W₁ + W₂) i j) =
    WithLp.toLp 2 (fun j ↦ W₁ i j) + WithLp.toLp 2 (fun j ↦ W₂ i j))).trans_le
    (norm_add_le _ _)

/-- Continuity of `complexRowL2Norm · i` on `Matrix m n ℂ`. -/
@[continuity, fun_prop]
theorem continuous_complexRowL2Norm {m n : Type*} [Fintype n] (i : m) :
    Continuous fun W : Matrix m n ℂ ↦ complexRowL2Norm W i :=
  Continuous.sqrt (by fun_prop)

/-- Global convexity of `complexRowL2Norm · i` on `Matrix m n ℂ`. -/
theorem convexOn_complexRowL2Norm {m n : Type*} [Fintype n] (i : m) :
    ConvexOn ℝ Set.univ fun W : Matrix m n ℂ ↦ complexRowL2Norm W i := by
  refine ⟨convex_univ, fun W₁ _ W₂ _ a b ha hb _ ↦ ?_⟩
  calc complexRowL2Norm (a • W₁ + b • W₂) i
      ≤ complexRowL2Norm (a • W₁) i + complexRowL2Norm (b • W₂) i :=
        complexRowL2Norm_add_le (a • W₁) (b • W₂) i
    _ = |a| * complexRowL2Norm W₁ i + |b| * complexRowL2Norm W₂ i := by
        rw [complexRowL2Norm_real_smul, complexRowL2Norm_real_smul]
    _ = a • complexRowL2Norm W₁ i + b • complexRowL2Norm W₂ i := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul, smul_eq_mul]

/-- Complex row $\ell_{2,1}$ norm `‖W‖_{2,1} = ∑ i, √(∑ j, ‖W i j‖^2)`. -/
def complexRowL2L1Norm {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℂ) : ℝ :=
  ∑ i : m, complexRowL2Norm W i
lemma complexRowL2L1Norm_def {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℂ) :
    complexRowL2L1Norm W = ∑ i : m, complexRowL2Norm W i := rfl

lemma complexRowL2L1Norm_nonneg {m n : Type*} [Fintype m] [Fintype n] (W : Matrix m n ℂ) :
    0 ≤ complexRowL2L1Norm W := Finset.sum_nonneg fun i _ ↦ complexRowL2Norm_nonneg W i

@[simp, grind =] lemma complexRowL2L1Norm_zero {m n : Type*} [Fintype m] [Fintype n] :
    complexRowL2L1Norm (0 : Matrix m n ℂ) = 0 := by simp [complexRowL2L1Norm_def]

@[simp, grind =] lemma complexRowL2L1Norm_neg {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℂ) : complexRowL2L1Norm (-W) = complexRowL2L1Norm W := by
  simp [complexRowL2L1Norm_def]

/-- Complex scalar homogeneity `complexRowL2L1Norm (c • W) = ‖c‖ * complexRowL2L1Norm W`. -/
theorem complexRowL2L1Norm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (W : Matrix m n ℂ) :
    complexRowL2L1Norm (c • W) = ‖c‖ * complexRowL2L1Norm W := by
  simp only [complexRowL2L1Norm_def, complexRowL2Norm_smul, Finset.mul_sum]

/-- Real scalar homogeneity `complexRowL2L1Norm (r • W) = |r| * complexRowL2L1Norm W`. -/
theorem complexRowL2L1Norm_real_smul {m n : Type*} [Fintype m] [Fintype n] (r : ℝ)
    (W : Matrix m n ℂ) : complexRowL2L1Norm (r • W) = |r| * complexRowL2L1Norm W := by
  simp only [complexRowL2L1Norm_def, complexRowL2Norm_real_smul, Finset.mul_sum]

/-- Triangle inequality for `complexRowL2L1Norm`. -/
theorem complexRowL2L1Norm_add_le {m n : Type*} [Fintype m] [Fintype n] (W₁ W₂ : Matrix m n ℂ) :
    complexRowL2L1Norm (W₁ + W₂) ≤ complexRowL2L1Norm W₁ + complexRowL2L1Norm W₂ := by
  simp only [complexRowL2L1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ complexRowL2Norm_add_le W₁ W₂ i

section MatrixBlockLpBridge

open scoped Matrix.Norms.Frobenius

/-- Canonical `ℝ`-linear isometric equivalence identifying Frobenius-normed `Matrix m n ℂ` with
the row-blocked `PiLp 2` product `PiLp 2 (fun _ : m ↦ PiLp 2 (fun _ : n ↦ ℂ))`. -/
def matrixBlockLpEquiv (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℂ ≃ₗᵢ[ℝ] PiLp 2 (fun _ : m ↦ PiLp 2 (fun _ : n ↦ ℂ)) where
  toFun W := WithLp.toLp 2 fun i : m ↦ WithLp.toLp 2 fun j : n ↦ W i j
  invFun x := Matrix.of fun i j ↦ x i j
  left_inv W := by ext i j; rfl
  right_inv x := by ext i j; rfl
  map_add' W₁ W₂ := by ext i j; rfl
  map_smul' r W := by ext i j; rfl
  norm_map' W := by
    change ‖WithLp.toLp 2 fun i : m ↦ WithLp.toLp 2 fun j : n ↦ W i j‖ = ‖W‖
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two]

@[simp, grind =] lemma matrixBlockLpEquiv_apply {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℂ) (i : m) (j : n) : matrixBlockLpEquiv m n W i j = W i j := rfl

@[simp, grind =] lemma matrixBlockLpEquiv_symm_apply {m n : Type*} [Fintype m] [Fintype n]
    (x : PiLp 2 (fun _ : m ↦ PiLp 2 (fun _ : n ↦ ℂ))) (i : m) (j : n) :
    (matrixBlockLpEquiv m n).symm x i j = x i j := rfl

/-- Exact equality between `complexRowL2L1Norm` and `Optimization.weightedGroupL21 1` via
`matrixBlockLpEquiv`. -/
theorem complexRowL2L1Norm_eq_weightedGroupL21 {m n : Type*} [Fintype m] [Fintype n]
    (W : Matrix m n ℂ) :
    complexRowL2L1Norm W = Optimization.weightedGroupL21 1 (matrixBlockLpEquiv m n W) := by
  rw [complexRowL2L1Norm_def, Optimization.weightedGroupL21_def, one_mul]
  exact Finset.sum_congr rfl fun i _ ↦ complexRowL2Norm_eq_norm_toLp W i

/-- Continuity of `complexRowL2L1Norm` on Frobenius-normed matrices. -/
@[continuity, fun_prop]
theorem continuous_complexRowL2L1Norm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (complexRowL2L1Norm : Matrix m n ℂ → ℝ) := by
  have heq : (complexRowL2L1Norm : Matrix m n ℂ → ℝ) =
      fun W ↦ Optimization.weightedGroupL21 1 (matrixBlockLpEquiv m n W) :=
    funext complexRowL2L1Norm_eq_weightedGroupL21
  rw [heq]
  exact (Optimization.continuous_weightedGroupL21 1).comp (matrixBlockLpEquiv m n).continuous

/-- Global convexity of `complexRowL2L1Norm` on `Matrix m n ℂ`, transferred from
`Optimization.convexOn_weightedGroupL21`. -/
theorem convexOn_complexRowL2L1Norm {m n : Type*} [Fintype m] [Fintype n] :
    ConvexOn ℝ Set.univ (complexRowL2L1Norm : Matrix m n ℂ → ℝ) := by
  have heq : (complexRowL2L1Norm : Matrix m n ℂ → ℝ) =
      fun W ↦ Optimization.weightedGroupL21 1 (matrixBlockLpEquiv m n W) :=
    funext complexRowL2L1Norm_eq_weightedGroupL21
  rw [heq]
  exact (Optimization.convexOn_weightedGroupL21 (H := fun _ : m ↦ PiLp 2 (fun _ : n ↦ ℂ))
    zero_le_one).comp_linearMap (matrixBlockLpEquiv m n).toLinearEquiv.toLinearMap

end MatrixBlockLpBridge

/-- **Complex row $\ell_{2,1}$ norm convention witness (Section 3.2, Eq. (3.11))**: omitting
modulus bars around complex matrix entries yields `∑ j, W 0 j ^ 2 = -1` (real part `-1 < 0`) for
`W = Matrix.of ![![Complex.I, 0]]`, whereas the complex row $\ell_{2,1}$ norm satisfies
`complexRowL2L1Norm W = 1`. -/
theorem l21_missing_norm_complex_counterexample :
    let W : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![Complex.I, 0]]
    (∑ j : Fin 2, W 0 j ^ 2).re = -1 ∧ (∑ j : Fin 2, W 0 j ^ 2).re < 0 ∧
      complexRowL2L1Norm W = 1 := by
  intro W
  have hsum : (∑ j : Fin 2, W 0 j ^ 2) = (-1 : ℂ) := by simp [W, Fin.sum_univ_two]
  have hre : (∑ j : Fin 2, W 0 j ^ 2).re = -1 := by rw [hsum]; simp
  refine ⟨hre, by linarith, ?_⟩
  rw [complexRowL2L1Norm_def, Fin.sum_univ_one, complexRowL2Norm_def]
  norm_num [W, Fin.sum_univ_two]

section FigL21

/-- $N \times N$ binary matrix with all `N` ones concentrated in row `0` (Figure 2, left). -/
def binarySingleRowMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (i _ : Fin N) ↦ if (i : ℕ) = 0 then 1 else 0
lemma binarySingleRowMatrix_def (N : ℕ) : binarySingleRowMatrix N =
    Matrix.of fun (i _ : Fin N) ↦ if (i : ℕ) = 0 then 1 else 0 := rfl
@[simp, grind =] lemma binarySingleRowMatrix_apply (N : ℕ) (i j : Fin N) :
    binarySingleRowMatrix N i j = if (i : ℕ) = 0 then 1 else 0 := rfl

/-- $N \times N$ binary identity matrix (one `1` per row along the diagonal). -/
def binaryDiagMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if i = j then 1 else 0
lemma binaryDiagMatrix_def (N : ℕ) :
    binaryDiagMatrix N = Matrix.of fun i j ↦ if i = j then 1 else 0 := rfl
@[simp, grind =] lemma binaryDiagMatrix_apply (N : ℕ) (i j : Fin N) :
    binaryDiagMatrix N i j = if i = j then 1 else 0 := rfl

/-- $N \times N$ binary matrix placing exactly one `1` in each row `i` at column `colIdx i`
(Figure 2, right corresponds to `N = 5`, `colIdx = ![0, 2, 1, 2, 4]`). -/
def binaryOnePerRowMatrix {N : ℕ} (colIdx : Fin N → Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if j = colIdx i then 1 else 0
lemma binaryOnePerRowMatrix_def {N : ℕ} (colIdx : Fin N → Fin N) :
    binaryOnePerRowMatrix colIdx = Matrix.of fun i j ↦ if j = colIdx i then 1 else 0 := rfl
@[simp, grind =] lemma binaryOnePerRowMatrix_apply {N : ℕ} (colIdx : Fin N → Fin N)
    (i j : Fin N) :
    binaryOnePerRowMatrix colIdx i j = if j = colIdx i then 1 else 0 := rfl

/-- $N \times N$ binary matrix with one `1` at `(0, 0)` and `N - 1` ones in row `1`. -/
def binarySplitTwoRowsMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (i j : Fin N) ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else if (i : ℕ) = 1 ∧ (j : ℕ) ≠ 0 then 1 else 0
lemma binarySplitTwoRowsMatrix_def (N : ℕ) : binarySplitTwoRowsMatrix N =
    Matrix.of fun (i j : Fin N) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1
      else if (i : ℕ) = 1 ∧ (j : ℕ) ≠ 0 then 1 else 0 := rfl
@[simp, grind =] lemma binarySplitTwoRowsMatrix_apply (N : ℕ) (i j : Fin N) :
    binarySplitTwoRowsMatrix N i j =
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1
      else if (i : ℕ) = 1 ∧ (j : ℕ) ≠ 0 then 1 else 0 := rfl

/-- $N \times N$ binary matrix placing `N - 1` ones in row `0` (all columns except `j₀`) and one
`1` in row `1` at column `j₀` (Figure 2, middle corresponds to `N = 5`, `j₀ = 2`). -/
def binarySplitRowZeroOneMatrix {N : ℕ} (j₀ : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (i j : Fin N) ↦
    if (i : ℕ) = 0 ∧ j ≠ j₀ then 1 else if (i : ℕ) = 1 ∧ j = j₀ then 1 else 0
lemma binarySplitRowZeroOneMatrix_def {N : ℕ} (j₀ : Fin N) :
    binarySplitRowZeroOneMatrix j₀ = Matrix.of fun (i j : Fin N) ↦
      if (i : ℕ) = 0 ∧ j ≠ j₀ then 1 else if (i : ℕ) = 1 ∧ j = j₀ then 1 else 0 := rfl
@[simp, grind =] lemma binarySplitRowZeroOneMatrix_apply {N : ℕ} (j₀ : Fin N) (i j : Fin N) :
    binarySplitRowZeroOneMatrix j₀ i j =
      if (i : ℕ) = 0 ∧ j ≠ j₀ then 1 else if (i : ℕ) = 1 ∧ j = j₀ then 1 else 0 := rfl

/-- Exact $\ell_{2,1}$ norm `√N` of `binarySingleRowMatrix N` for `1 ≤ N`. -/
theorem complexRowL2L1Norm_binarySingleRowMatrix {N : ℕ} (hN : 1 ≤ N) :
    complexRowL2L1Norm (binarySingleRowMatrix N) = Real.sqrt (N : ℝ) := by
  let i₀ : Fin N := ⟨0, hN⟩
  rw [complexRowL2L1Norm_def,
    Finset.sum_eq_single i₀ (fun i _ hi ↦ by
      have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [complexRowL2Norm_def, hi0]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  simp [complexRowL2Norm_def, i₀]

/-- Exact $\ell_{2,1}$ norm `N` of `binaryDiagMatrix N`. -/
theorem complexRowL2L1Norm_binaryDiagMatrix (N : ℕ) :
    complexRowL2L1Norm (binaryDiagMatrix N) = (N : ℝ) := by
  rw [complexRowL2L1Norm_def]
  have hrow : ∀ i : Fin N, complexRowL2Norm (binaryDiagMatrix N) i = 1 := fun i ↦ by
    rw [complexRowL2Norm_def, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  simp [hrow]

/-- Exact $\ell_{2,1}$ norm `N` of `binaryOnePerRowMatrix colIdx` for any column-choice map
`colIdx : Fin N → Fin N`. -/
theorem complexRowL2L1Norm_binaryOnePerRowMatrix {N : ℕ} (colIdx : Fin N → Fin N) :
    complexRowL2L1Norm (binaryOnePerRowMatrix colIdx) = (N : ℝ) := by
  rw [complexRowL2L1Norm_def]
  have hrow : ∀ i : Fin N, complexRowL2Norm (binaryOnePerRowMatrix colIdx) i = 1 := fun i ↦ by
    rw [complexRowL2Norm_def, Finset.sum_eq_single (colIdx i) (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ (colIdx i)) h)]
    simp
  simp [hrow]

/-- Exact $\ell_{2,1}$ norm `1 + √(N - 1)` of `binarySplitRowZeroOneMatrix j₀` for `2 ≤ N`. -/
theorem complexRowL2L1Norm_binarySplitRowZeroOneMatrix {N : ℕ} (hN : 2 ≤ N) (j₀ : Fin N) :
    complexRowL2L1Norm (binarySplitRowZeroOneMatrix j₀) = 1 + Real.sqrt ((N : ℝ) - 1) := by
  have hN1 : 1 ≤ N := by omega
  let i₀ : Fin N := ⟨0, hN1⟩
  let i₁ : Fin N := ⟨1, hN⟩
  have hi01 : i₁ ≠ i₀ := fun h ↦ by cases congrArg Fin.val h
  have hr0 : complexRowL2Norm (binarySplitRowZeroOneMatrix j₀) i₀ = Real.sqrt ((N : ℝ) - 1) := by
    rw [complexRowL2Norm_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have h0 : ‖binarySplitRowZeroOneMatrix j₀ i₀ j₀‖ ^ 2 = 0 := by simp [i₀]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, ‖binarySplitRowZeroOneMatrix j₀ i₀ j‖ ^ 2 =
        (N : ℝ) - 1 := by
      have hconst : ∀ j ∈ Finset.univ.erase j₀,
          ‖binarySplitRowZeroOneMatrix j₀ i₀ j‖ ^ 2 = (1 : ℝ) := fun j hj ↦ by
        simp [i₀, (Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_sub hN1, Nat.cast_one]
    rw [h0, zero_add, hrest]
  have hr1 : complexRowL2Norm (binarySplitRowZeroOneMatrix j₀) i₁ = 1 := by
    rw [complexRowL2Norm_def, Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [i₁, hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    simp [i₁]
  rw [complexRowL2L1Norm_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hr0,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i₁⟩), hr1]
  have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
      complexRowL2Norm (binarySplitRowZeroOneMatrix j₀) i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi1 : (i : ℕ) ≠ 1 := fun h1 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h1)
      have hi0 : (i : ℕ) ≠ 0 :=
        fun h0 ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h0)
      simp [complexRowL2Norm_def, hi0, hi1]
  rw [hrest, add_zero, add_comm]

/-- Exact $\ell_{2,1}$ norm `1 + √(N - 1)` of `binarySplitTwoRowsMatrix N` for `1 ≤ N`. -/
theorem complexRowL2L1Norm_binarySplitTwoRowsMatrix {N : ℕ} (hN : 1 ≤ N) :
    complexRowL2L1Norm (binarySplitTwoRowsMatrix N) = 1 + Real.sqrt ((N : ℝ) - 1) := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hr0 : complexRowL2Norm (binarySplitTwoRowsMatrix N) i₀ = 1 := by
    rw [complexRowL2Norm_def, Finset.sum_eq_single i₀ (fun j _ hj ↦ by
        have hj0 : (j : ℕ) ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        simp [i₀, hj0]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp [i₀]
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [complexRowL2L1Norm_def, Fin.sum_univ_one, show (0 : Fin 1) = i₀ from rfl, hr0]; norm_num
  · let i₁ : Fin N := ⟨1, hN2⟩
    have hi01 : i₁ ≠ i₀ := fun h ↦ by cases congrArg Fin.val h
    have hr1 : complexRowL2Norm (binarySplitTwoRowsMatrix N) i₁ = Real.sqrt ((N : ℝ) - 1) := by
      rw [complexRowL2Norm_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h0 : ‖binarySplitTwoRowsMatrix N i₁ i₀‖ ^ 2 = 0 := by simp [i₁, i₀]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, ‖binarySplitTwoRowsMatrix N i₁ j‖ ^ 2 =
          (N : ℝ) - 1 := by
        have hconst : ∀ j ∈ Finset.univ.erase i₀,
            ‖binarySplitTwoRowsMatrix N i₁ j‖ ^ 2 = (1 : ℝ) := fun j hj ↦ by
          have hj0 : (j : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
          simp [i₁, hj0]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]
      rw [h0, zero_add, hrest]
    rw [complexRowL2L1Norm_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hr0,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ i₁⟩), hr1]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
        complexRowL2Norm (binarySplitTwoRowsMatrix N) i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi1 : (i : ℕ) ≠ 1 := fun h1 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h1)
        have hi0 : (i : ℕ) ≠ 0 :=
          fun h0 ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h0)
        simp [complexRowL2Norm_def, hi0, hi1]
    rw [hrest, add_zero]

/-- General algebraic inequality `√N ≤ 1 + √(N - 1) ≤ N` for all `1 ≤ N`. -/
theorem sqrt_le_one_add_sqrt_sub_one_le {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (N : ℝ) ≤ 1 + Real.sqrt ((N : ℝ) - 1) ∧
      1 + Real.sqrt ((N : ℝ) - 1) ≤ (N : ℝ) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hk_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr h1
  have hle1 : Real.sqrt (N : ℝ) ≤ 1 + Real.sqrt ((N : ℝ) - 1) := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (zero_le_one.trans h1), add_sq, Real.sq_sqrt hk_nn]
    nlinarith [Real.sqrt_nonneg ((N : ℝ) - 1)]
  have hle2 : 1 + Real.sqrt ((N : ℝ) - 1) ≤ (N : ℝ) := by
    suffices h : Real.sqrt ((N : ℝ) - 1) ≤ (N : ℝ) - 1 by linarith
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) hk_nn).mp ?_
    rw [Real.sq_sqrt hk_nn]
    have hnat : ((N - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith : N - 1 ≤ (N - 1) ^ 2)
    rwa [Nat.cast_sub hN, Nat.cast_one] at hnat
  exact ⟨hle1, hle2⟩

/-- Row-count penalty ordering for the three Figure 2 binary matrices (`1 ≤ N`). -/
theorem fig_l21_norm_ineq {N : ℕ} (hN : 1 ≤ N) :
    complexRowL2L1Norm (binarySingleRowMatrix N) ≤
      complexRowL2L1Norm (binarySplitTwoRowsMatrix N) ∧
    complexRowL2L1Norm (binarySplitTwoRowsMatrix N) ≤
      complexRowL2L1Norm (binaryDiagMatrix N) := by
  rw [complexRowL2L1Norm_binarySingleRowMatrix hN,
    complexRowL2L1Norm_binarySplitTwoRowsMatrix hN, complexRowL2L1Norm_binaryDiagMatrix N]
  exact sqrt_le_one_add_sqrt_sub_one_le hN

/-- Concrete `N = 5` values and strict inequalities `√5 < 3 < 5` for Figure 2. -/
theorem fig_l21_fin_five_strict :
    complexRowL2L1Norm (binarySingleRowMatrix 5) = Real.sqrt 5 ∧
    complexRowL2L1Norm (binarySplitTwoRowsMatrix 5) = 3 ∧
    complexRowL2L1Norm (binaryDiagMatrix 5) = 5 ∧
    Real.sqrt 5 < 3 ∧ (3 : ℝ) < 5 ∧
    complexRowL2L1Norm (binarySingleRowMatrix 5) <
      complexRowL2L1Norm (binarySplitTwoRowsMatrix 5) ∧
    complexRowL2L1Norm (binarySplitTwoRowsMatrix 5) <
      complexRowL2L1Norm (binaryDiagMatrix 5) := by
  have h1 : complexRowL2L1Norm (binarySingleRowMatrix 5) = Real.sqrt 5 := by
    simpa using complexRowL2L1Norm_binarySingleRowMatrix (N := 5) (by norm_num)
  have h2 : complexRowL2L1Norm (binarySplitTwoRowsMatrix 5) = 3 := by
    rw [complexRowL2L1Norm_binarySplitTwoRowsMatrix (N := 5) (by norm_num),
      show ((5 : ℕ) : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h3 : complexRowL2L1Norm (binaryDiagMatrix 5) = 5 := by
    simpa using complexRowL2L1Norm_binaryDiagMatrix 5
  have hlt1 : Real.sqrt 5 < 3 := by
    refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨h1, h2, h3, hlt1, by norm_num, by linarith, by linarith⟩

/-- Exact `N = 5` values and strict inequalities `√5 < 3 < 5` for the three literal `5 × 5` binary
matrices drawn in Figure 2 (`j₀ = 2` in the middle panel and `colIdx = ![0, 2, 1, 2, 4]` in the
right panel). -/
theorem fig_l21_exact_panels_fin_five :
    let W_left := binarySingleRowMatrix 5
    let W_mid := binarySplitRowZeroOneMatrix (2 : Fin 5)
    let W_right := binaryOnePerRowMatrix (![0, 2, 1, 2, 4] : Fin 5 → Fin 5)
    complexRowL2L1Norm W_left = Real.sqrt 5 ∧
    complexRowL2L1Norm W_mid = 3 ∧
    complexRowL2L1Norm W_right = 5 ∧
    complexRowL2L1Norm W_left < complexRowL2L1Norm W_mid ∧
    complexRowL2L1Norm W_mid < complexRowL2L1Norm W_right := by
  intro W_left W_mid W_right
  have h1 : complexRowL2L1Norm W_left = Real.sqrt 5 := by
    simpa [W_left] using complexRowL2L1Norm_binarySingleRowMatrix (N := 5) (by norm_num)
  have h2 : complexRowL2L1Norm W_mid = 3 := by
    dsimp only [W_mid]
    rw [complexRowL2L1Norm_binarySplitRowZeroOneMatrix (N := 5) (by norm_num) (2 : Fin 5),
      show ((5 : ℕ) : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have h3 : complexRowL2L1Norm W_right = 5 := by
    simpa [W_right] using
      complexRowL2L1Norm_binaryOnePerRowMatrix (![0, 2, 1, 2, 4] : Fin 5 → Fin 5)
  have hlt1 : Real.sqrt 5 < 3 := by
    refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨h1, h2, h3, by linarith, by linarith⟩

end FigL21

end ComplexRowL2L1

/-! ### 3. Multi-task ElasticNet optimization, strict convexity, uniqueness, and refit -/

section MultiTaskElasticNet

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) : ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

private lemma frobenius_norm_sq_add_smul_eq {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) {a b : ℝ} (hab : a + b = 1) :
    ‖a • A + b • B‖ ^ 2 + a * b * ‖A - B‖ ^ 2 = a * ‖A‖ ^ 2 + b * ‖B‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, hsq, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination ((A i j).re ^ 2 * a + (B i j).re ^ 2 * b + (A i j).im ^ 2 * a +
    (B i j).im ^ 2 * b) * hab

/-- Exact global convexity of `B' ↦ ‖B'‖^2` on Frobenius-normed complex matrices, proved via the
real-scalar squared-norm identity to avoid `rclikeToReal` diamonds. -/
theorem convexOn_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n] :
    ConvexOn ℝ Set.univ fun B' : Matrix m n ℂ ↦ ‖B'‖ ^ 2 := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  have hid := frobenius_norm_sq_add_smul_eq A B hab
  have hnn : 0 ≤ a * b * ‖A - B‖ ^ 2 := by positivity
  simp only [smul_eq_mul]; linarith

/-- Exact global strict convexity of `B' ↦ ‖B'‖^2` on Frobenius-normed complex matrices. -/
theorem strictConvexOn_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n] :
    StrictConvexOn ℝ Set.univ fun B' : Matrix m n ℂ ↦ ‖B'‖ ^ 2 := by
  refine ⟨convex_univ, fun A _ B _ hAB a b ha hb hab ↦ ?_⟩
  have hid := frobenius_norm_sq_add_smul_eq A B hab
  have hpos : 0 < ‖A - B‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB))
  have hlt : 0 < a * b * ‖A - B‖ ^ 2 := mul_pos (mul_pos ha hb) hpos
  simp only [smul_eq_mul]; linarith

/-- Multi-task ElasticNet objective (Section 3.2, Eq. (3.9)):
`J(B') = (1 / (2M)) * ‖X - \hat{Ψ}_{scaled} * B'‖_F^2 + α * ρ * ‖B'‖_{2,1} +
(α * (1 - ρ) / 2) * ‖B'‖_F^2`. -/
def multiTaskElasticNetObj {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (α ρ : ℝ) (B' : Matrix (Fin L) (Fin N) ℂ) : ℝ :=
  (1 / (2 * (M : ℝ))) * ‖Xmat - Ψ_scaled * B'‖ ^ 2 + α * ρ * complexRowL2L1Norm B' +
    (α * (1 - ρ) / 2) * ‖B'‖ ^ 2
lemma multiTaskElasticNetObj_def {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (α ρ : ℝ) :
    multiTaskElasticNetObj Xmat Ψ_scaled α ρ = fun B' ↦
      (1 / (2 * (M : ℝ))) * ‖Xmat - Ψ_scaled * B'‖ ^ 2 + α * ρ * complexRowL2L1Norm B' +
        (α * (1 - ρ) / 2) * ‖B'‖ ^ 2 := rfl
@[simp, grind =] lemma multiTaskElasticNetObj_apply {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (α ρ : ℝ) (B' : Matrix (Fin L) (Fin N) ℂ) :
    multiTaskElasticNetObj Xmat Ψ_scaled α ρ B' =
      (1 / (2 * (M : ℝ))) * ‖Xmat - Ψ_scaled * B'‖ ^ 2 + α * ρ * complexRowL2L1Norm B' +
        (α * (1 - ρ) / 2) * ‖B'‖ ^ 2 := rfl

/-- Nonnegativity of `multiTaskElasticNetObj` when `0 ≤ α` and `0 ≤ ρ ≤ 1`. -/
theorem multiTaskElasticNetObj_nonneg {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) {α ρ : ℝ} (hα : 0 ≤ α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (B' : Matrix (Fin L) (Fin N) ℂ) : 0 ≤ multiTaskElasticNetObj Xmat Ψ_scaled α ρ B' := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hnorm : 0 ≤ complexRowL2L1Norm B' := complexRowL2L1Norm_nonneg B'
  rw [multiTaskElasticNetObj_apply]; positivity

/-- Continuity of `multiTaskElasticNetObj` in `B'`. -/
@[continuity, fun_prop]
theorem continuous_multiTaskElasticNetObj {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (α ρ : ℝ) :
    Continuous (multiTaskElasticNetObj Xmat Ψ_scaled α ρ) := by
  have hmul : Continuous fun B' : Matrix (Fin L) (Fin N) ℂ ↦ Ψ_scaled * B' := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.mul_apply]; fun_prop
  have hsub : Continuous fun B' : Matrix (Fin L) (Fin N) ℂ ↦ ‖Xmat - Ψ_scaled * B'‖ ^ 2 :=
    ((continuous_const.sub hmul).norm).pow 2
  exact ((continuous_const.mul hsub).add
    (continuous_const.mul continuous_complexRowL2L1Norm)).add
    (continuous_const.mul (continuous_norm.pow 2))

private lemma convexOn_dataFit {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) :
    ConvexOn ℝ Set.univ fun B' : Matrix (Fin L) (Fin N) ℂ ↦ ‖Xmat - Ψ_scaled * B'‖ ^ 2 := by
  refine ⟨convex_univ, fun B₁ _ B₂ _ a b ha hb hab ↦ ?_⟩
  have haff : Xmat - Ψ_scaled * (a • B₁ + b • B₂) =
      a • (Xmat - Ψ_scaled * B₁) + b • (Xmat - Ψ_scaled * B₂) := by
    have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    calc Xmat i j - ((a : ℂ) * (Ψ_scaled * B₁) i j + (b : ℂ) * (Ψ_scaled * B₂) i j)
        = ((a : ℂ) + (b : ℂ)) * Xmat i j -
            ((a : ℂ) * (Ψ_scaled * B₁) i j + (b : ℂ) * (Ψ_scaled * B₂) i j) := by
          rw [hab', one_mul]
      _ = (a : ℂ) * (Xmat i j - (Ψ_scaled * B₁) i j) +
            (b : ℂ) * (Xmat i j - (Ψ_scaled * B₂) i j) := by ring
  dsimp only; rw [haff]
  exact (convexOn_frobenius_norm_sq (m := Fin M) (n := Fin N)).2 (mem_univ _) (mem_univ _) ha hb hab

/-- Global convexity of `multiTaskElasticNetObj` for `0 ≤ α` and `0 ≤ ρ ≤ 1`. -/
theorem convexOn_multiTaskElasticNetObj {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) {α ρ : ℝ} (hα : 0 ≤ α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ConvexOn ℝ Set.univ (multiTaskElasticNetObj Xmat Ψ_scaled α ρ) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab ↦ ?_⟩
  have h1 := (convexOn_dataFit Xmat Ψ_scaled).2 (mem_univ A) (mem_univ B) ha hb hab
  have h2 := (convexOn_complexRowL2L1Norm (m := Fin L) (n := Fin N)).2
    (mem_univ A) (mem_univ B) ha hb hab
  have h3 := (convexOn_frobenius_norm_sq (m := Fin L) (n := Fin N)).2
    (mem_univ A) (mem_univ B) ha hb hab
  have hc1 : 0 ≤ 1 / (2 * (M : ℝ)) := by positivity
  have hc2 : 0 ≤ α * ρ := mul_nonneg hα hρ0
  have hc3 : 0 ≤ α * (1 - ρ) / 2 := by linarith [mul_nonneg hα (sub_nonneg.mpr hρ1)]
  simp only [multiTaskElasticNetObj_apply, smul_eq_mul] at h1 h2 h3 ⊢; nlinarith

/-- Global strict convexity of `multiTaskElasticNetObj` for `0 < α` and `0 ≤ ρ < 1`. -/
theorem strictConvexOn_multiTaskElasticNetObj {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) {α ρ : ℝ} (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    StrictConvexOn ℝ Set.univ (multiTaskElasticNetObj Xmat Ψ_scaled α ρ) := by
  refine ⟨convex_univ, fun A _ B _ hAB a b ha hb hab ↦ ?_⟩
  have h1 := (convexOn_dataFit Xmat Ψ_scaled).2 (mem_univ A) (mem_univ B) ha.le hb.le hab
  have h2 := (convexOn_complexRowL2L1Norm (m := Fin L) (n := Fin N)).2
    (mem_univ A) (mem_univ B) ha.le hb.le hab
  have h3 := (strictConvexOn_frobenius_norm_sq (m := Fin L) (n := Fin N)).2
    (mem_univ A) (mem_univ B) hAB ha hb hab
  have hc1 : 0 ≤ 1 / (2 * (M : ℝ)) := by positivity
  have hc2 : 0 ≤ α * ρ := mul_nonneg hα.le hρ0
  have hc3 : 0 < α * (1 - ρ) / 2 := by linarith [mul_pos hα (sub_pos.mpr hρ1)]
  simp only [multiTaskElasticNetObj_apply, smul_eq_mul] at h1 h2 h3 ⊢; nlinarith

/-- Quadratic coercivity lower bound for `multiTaskElasticNetObj` when `0 ≤ α` and `0 ≤ ρ`. -/
theorem frobenius_norm_sq_le_multiTaskElasticNetObj {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) {α ρ : ℝ} (hα : 0 ≤ α) (hρ0 : 0 ≤ ρ)
    (B' : Matrix (Fin L) (Fin N) ℂ) :
    (α * (1 - ρ) / 2) * ‖B'‖ ^ 2 ≤ multiTaskElasticNetObj Xmat Ψ_scaled α ρ B' := by
  have hfit : 0 ≤ (1 / (2 * (M : ℝ))) * ‖Xmat - Ψ_scaled * B'‖ ^ 2 := by positivity
  have hl21 : 0 ≤ α * ρ * complexRowL2L1Norm B' :=
    mul_nonneg (mul_nonneg hα hρ0) (complexRowL2L1Norm_nonneg B')
  rw [multiTaskElasticNetObj_apply]; linarith

/-- **Existence and uniqueness of the multi-task ElasticNet minimizer** (Section 3.2, Eq. (3.9)):
for `0 < M`, `0 < α`, and `0 ≤ ρ < 1`, there is a unique
`B' : Matrix (Fin L) (Fin N) ℂ` minimizing `multiTaskElasticNetObj Xmat Ψ_scaled α ρ` on
`Set.univ`. -/
theorem existsUnique_isMinOn_multiTaskElasticNetObj {M L N : ℕ} (hM : 0 < M)
    (Xmat : Matrix (Fin M) (Fin N) ℂ) (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) {α ρ : ℝ}
    (hα : 0 < α) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃! B' : Matrix (Fin L) (Fin N) ℂ,
      IsMinOn (multiTaskElasticNetObj Xmat Ψ_scaled α ρ) Set.univ B' := by
  let f := multiTaskElasticNetObj Xmat Ψ_scaled α ρ
  let c : ℝ := α * (1 - ρ) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith [mul_pos hα (sub_pos.mpr hρ1)]
  have hMpos : (0 : ℝ) < 1 / (2 * (M : ℝ)) := one_div_pos.mpr (by positivity)
  let C₀ : ℝ := f 0
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp only [C₀, f]; rw [multiTaskElasticNetObj_apply]
    have h0 : 0 ≤ (1 / (2 * (M : ℝ))) * ‖Xmat - Ψ_scaled * (0 : Matrix (Fin L) (Fin N) ℂ)‖ ^ 2 :=
      mul_nonneg hMpos.le (sq_nonneg _)
    have h1 : 0 ≤ α * ρ * complexRowL2L1Norm (0 : Matrix (Fin L) (Fin N) ℂ) := by simp
    have h2 : 0 ≤ α * (1 - ρ) / 2 * ‖(0 : Matrix (Fin L) (Fin N) ℂ)‖ ^ 2 := by simp
    linarith
  let R : ℝ := Real.sqrt (C₀ / c) + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨Bstar, _, hBstar_min⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin L) (Fin N) ℂ) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
      (continuous_multiTaskElasticNetObj Xmat Ψ_scaled α ρ).continuousOn
  have hmin_univ : IsMinOn f Set.univ Bstar := fun B' _ ↦ by
    by_cases hle : ‖B'‖ ≤ R
    · exact hBstar_min (mem_closedBall_zero_iff.mpr hle)
    · have hgt : R < ‖B'‖ := lt_of_not_ge hle
      have hBstar_le_0 : f Bstar ≤ C₀ := hBstar_min (Metric.mem_closedBall_self hR_pos.le)
      have hC₀_le_R : C₀ ≤ c * R ^ 2 := by
        have hsq : C₀ / c ≤ R ^ 2 := by
          rw [← Real.sqrt_le_left hR_pos.le]; dsimp only [R]; linarith
        calc C₀ = c * (C₀ / c) := by field_simp [hc_pos.ne']
          _ ≤ c * R ^ 2 := mul_le_mul_of_nonneg_left hsq hc_pos.le
      have hR_lt_B' : c * R ^ 2 < c * ‖B'‖ ^ 2 :=
        mul_lt_mul_of_pos_left ((sq_lt_sq₀ hR_pos.le (norm_nonneg _)).mpr hgt) hc_pos
      have hlow : c * ‖B'‖ ^ 2 ≤ f B' :=
        frobenius_norm_sq_le_multiTaskElasticNetObj Xmat Ψ_scaled hα.le hρ0 B'
      exact hBstar_le_0.trans ((hC₀_le_R.trans_lt hR_lt_B').le.trans hlow)
  have hstrict := strictConvexOn_multiTaskElasticNetObj Xmat Ψ_scaled hα hρ0 hρ1
  exact ⟨Bstar, hmin_univ, fun B'' hB'' ↦
    hstrict.eq_of_isMinOn hB'' hmin_univ (mem_univ _) (mem_univ _)⟩

/-- Initial-condition rescaling equivalence for `multiTaskElasticNetObj`
(Section 3.2, Eqs. (3.7)–(3.10)): when `∀ l, φ l x₀ ≠ 0`, `B'` minimizes `multiTaskElasticNetObj
Xmat (multiStepScaledMatrix M lam Δt) α ρ` if and only if `B = (diagInit φ x₀)⁻¹ * B'` minimizes
the equivalent `diagInit`-weighted problem using the unscaled `multiStepPredMatrix`. -/
theorem isMinOn_multiTaskElasticNetObj_scaled_iff {X : Type*} {M L N : ℕ} {φ : Fin L → X → ℂ}
    {x₀ : X} (hφ : ∀ l : Fin L, φ l x₀ ≠ 0) (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (lam : Fin L → ℂ) (Δt α ρ : ℝ) (B' : Matrix (Fin L) (Fin N) ℂ) :
    IsMinOn (multiTaskElasticNetObj Xmat (multiStepScaledMatrix M lam Δt) α ρ) Set.univ B' ↔
      IsMinOn (fun B : Matrix (Fin L) (Fin N) ℂ ↦
        (1 / (2 * (M : ℝ))) * ‖Xmat - multiStepPredMatrix M φ x₀ lam Δt * B‖ ^ 2 +
          α * ρ * complexRowL2L1Norm (diagInit φ x₀ * B) +
          (α * (1 - ρ) / 2) * ‖diagInit φ x₀ * B‖ ^ 2) Set.univ ((diagInit φ x₀)⁻¹ * B') := by
  let D := diagInit φ x₀
  have hD_inv : D * D⁻¹ = 1 := diagInit_mul_inv_diagInit hφ
  have hinv_D : D⁻¹ * D = 1 := inv_diagInit_mul_diagInit hφ
  have heq : ∀ U : Matrix (Fin L) (Fin N) ℂ,
      multiTaskElasticNetObj Xmat (multiStepScaledMatrix M lam Δt) α ρ U =
        (1 / (2 * (M : ℝ))) * ‖Xmat - multiStepPredMatrix M φ x₀ lam Δt * (D⁻¹ * U)‖ ^ 2 +
          α * ρ * complexRowL2L1Norm (D * (D⁻¹ * U)) +
          (α * (1 - ρ) / 2) * ‖D * (D⁻¹ * U)‖ ^ 2 := fun U ↦ by
    rw [multiStepPredMatrix_mul_invDiagInit_mul hφ, ← Matrix.mul_assoc, hD_inv, Matrix.one_mul,
      multiTaskElasticNetObj_apply]
  constructor
  · intro hmin B _
    have hU : multiTaskElasticNetObj Xmat (multiStepScaledMatrix M lam Δt) α ρ B' ≤
        multiTaskElasticNetObj Xmat (multiStepScaledMatrix M lam Δt) α ρ (D * B) :=
      hmin (mem_univ (D * B))
    rw [heq B', heq (D * B), ← Matrix.mul_assoc D⁻¹ D B, hinv_D, Matrix.one_mul] at hU
    exact hU
  · intro hmin U _
    have hB := hmin (mem_univ (D⁻¹ * U))
    dsimp only at hB
    change multiTaskElasticNetObj Xmat (multiStepScaledMatrix M lam Δt) α ρ B' ≤
      multiTaskElasticNetObj Xmat (multiStepScaledMatrix M lam Δt) α ρ U
    rw [heq B', heq U]; exact hB

/-- **Unbiased zero-penalty refit theorem (Section 3.2)**: when `0 < M`, `α = 0`, and
`Ψ_Lr` has full column rank (`Function.Injective Ψ_Lr.mulVec`), every global minimizer `B` of
`multiTaskElasticNetObj Xmat Ψ_Lr 0 ρ` equals `Ψ_Lr.pinv * Xmat` and
`(Ψ_Lrᴴ * Ψ_Lr)⁻¹ * Ψ_Lrᴴ * Xmat`. -/
theorem eq_pinv_mul_of_isMinOn_multiTaskElasticNetObj_zero {M L_r N : ℕ} (hM : 0 < M)
    {Xmat : Matrix (Fin M) (Fin N) ℂ} {Ψ_Lr : Matrix (Fin M) (Fin L_r) ℂ} {ρ : ℝ}
    (hinj : Function.Injective Ψ_Lr.mulVec) {B : Matrix (Fin L_r) (Fin N) ℂ}
    (hmin : IsMinOn (multiTaskElasticNetObj Xmat Ψ_Lr 0 ρ) Set.univ B) :
    B = Ψ_Lr.pinv * Xmat ∧ B = (Ψ_Lrᴴ * Ψ_Lr)⁻¹ * Ψ_Lrᴴ * Xmat := by
  have hMpos : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
  have hnorm_min : ∀ B' : Matrix (Fin L_r) (Fin N) ℂ,
      ‖Xmat - Ψ_Lr * B‖ ≤ ‖Xmat - Ψ_Lr * B'‖ := fun B' ↦ by
    have hle := hmin (mem_univ B')
    simp only [multiTaskElasticNetObj_apply, zero_mul, add_zero, zero_div] at hle
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((mul_le_mul_iff_right₀ hMpos).mp hle)
  have hB := eq_of_isMin_frobenius_norm_left_sub_of_mulVec_injective hinj hnorm_min
  exact ⟨by rw [hB, Matrix.pinv_eq_of_mulVec_injective hinj], hB⟩

/-- Exact characterization of the zero-penalty unbiased refit minimizer (`α = 0`) when `0 < M`
and `Function.Injective Ψ_Lr.mulVec`. -/
theorem isMinOn_multiTaskElasticNetObj_zero_iff_eq_pinv_mul {M L_r N : ℕ} (hM : 0 < M)
    {Xmat : Matrix (Fin M) (Fin N) ℂ} {Ψ_Lr : Matrix (Fin M) (Fin L_r) ℂ} {ρ : ℝ}
    (hinj : Function.Injective Ψ_Lr.mulVec) (B : Matrix (Fin L_r) (Fin N) ℂ) :
    IsMinOn (multiTaskElasticNetObj Xmat Ψ_Lr 0 ρ) Set.univ B ↔ B = Ψ_Lr.pinv * Xmat := by
  constructor
  · intro hmin; exact (eq_pinv_mul_of_isMinOn_multiTaskElasticNetObj_zero hM hinj hmin).1
  · rintro rfl U _
    have hMnn : (0 : ℝ) ≤ 1 / (2 * (M : ℝ)) := by positivity
    change multiTaskElasticNetObj Xmat Ψ_Lr 0 ρ (Ψ_Lr.pinv * Xmat) ≤
      multiTaskElasticNetObj Xmat Ψ_Lr 0 ρ U
    simp only [multiTaskElasticNetObj_apply, zero_mul, add_zero, zero_div]
    rw [frobenius_norm_sq_left_sub_eq Ψ_Lr Xmat U]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hMnn

end MultiTaskElasticNet

/-! ### 4. Multi-task Lasso and `spDMD` relaxation -/

section MultiTaskLassoAndSpDMD

open scoped Matrix.Norms.Frobenius

/-- Multi-task Lasso objective (Section 3.2.1, Eq. (3.12)), the `ρ = 1` specialization
of `multiTaskElasticNetObj`. -/
def multiTaskLassoObj {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (α : ℝ) (B' : Matrix (Fin L) (Fin N) ℂ) : ℝ :=
  multiTaskElasticNetObj Xmat Ψ_scaled α 1 B'
lemma multiTaskLassoObj_def {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (α : ℝ) :
    multiTaskLassoObj Xmat Ψ_scaled α = multiTaskElasticNetObj Xmat Ψ_scaled α 1 := rfl
@[simp, grind =] lemma multiTaskLassoObj_apply {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (α : ℝ) (B' : Matrix (Fin L) (Fin N) ℂ) :
    multiTaskLassoObj Xmat Ψ_scaled α B' =
      (1 / (2 * (M : ℝ))) * ‖Xmat - Ψ_scaled * B'‖ ^ 2 + α * complexRowL2L1Norm B' := by
  simp [multiTaskLassoObj_def, multiTaskElasticNetObj_apply]

/-- Nonnegativity of `multiTaskLassoObj` when `0 ≤ α`. -/
theorem multiTaskLassoObj_nonneg {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) {α : ℝ} (hα : 0 ≤ α)
    (B' : Matrix (Fin L) (Fin N) ℂ) : 0 ≤ multiTaskLassoObj Xmat Ψ_scaled α B' :=
  multiTaskElasticNetObj_nonneg Xmat Ψ_scaled hα zero_le_one le_rfl B'

/-- Continuity of `multiTaskLassoObj` in `B'`. -/
@[continuity, fun_prop]
theorem continuous_multiTaskLassoObj {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (α : ℝ) :
    Continuous (multiTaskLassoObj Xmat Ψ_scaled α) :=
  continuous_multiTaskElasticNetObj Xmat Ψ_scaled α 1

/-- Global convexity of `multiTaskLassoObj` when `0 ≤ α`. -/
theorem convexOn_multiTaskLassoObj {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) {α : ℝ} (hα : 0 ≤ α) :
    ConvexOn ℝ Set.univ (multiTaskLassoObj Xmat Ψ_scaled α) :=
  convexOn_multiTaskElasticNetObj Xmat Ψ_scaled hα zero_le_one le_rfl

/-- Sparsity-promoting DMD (`spDMD`) objective (Section 3.2.1, Eq. (3.14)), restricting the mode
matrix to rank-1 amplitude-scaled modes `B' = Matrix.diagonal a * Φᵀ`. -/
def spDmdObj {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (Φ : Matrix (Fin N) (Fin L) ℂ) (α : ℝ)
    (a : Fin L → ℂ) : ℝ :=
  (1 / (2 * (M : ℝ))) * ‖Xmat - Ψ_scaled * (Matrix.diagonal a * Φᵀ)‖ ^ 2 + α * ∑ i : Fin L, ‖a i‖
lemma spDmdObj_def {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (Φ : Matrix (Fin N) (Fin L) ℂ) (α : ℝ) :
    spDmdObj Xmat Ψ_scaled Φ α = fun a ↦
      (1 / (2 * (M : ℝ))) * ‖Xmat - Ψ_scaled * (Matrix.diagonal a * Φᵀ)‖ ^ 2 +
        α * ∑ i : Fin L, ‖a i‖ := rfl
@[simp, grind =] lemma spDmdObj_apply {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (Φ : Matrix (Fin N) (Fin L) ℂ) (α : ℝ)
    (a : Fin L → ℂ) : spDmdObj Xmat Ψ_scaled Φ α a =
      (1 / (2 * (M : ℝ))) * ‖Xmat - Ψ_scaled * (Matrix.diagonal a * Φᵀ)‖ ^ 2 +
        α * ∑ i : Fin L, ‖a i‖ := rfl

/-- Nonnegativity of `spDmdObj` when `0 ≤ α`. -/
theorem spDmdObj_nonneg {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) (Φ : Matrix (Fin N) (Fin L) ℂ) {α : ℝ} (hα : 0 ≤ α)
    (a : Fin L → ℂ) : 0 ≤ spDmdObj Xmat Ψ_scaled Φ α a := by rw [spDmdObj_apply]; positivity

/-- When every column `i` of `Φ` is unit-norm (`∑ j, ‖Φ j i‖^2 = 1`), the complex row $\ell_{2,1}$
norm of `Matrix.diagonal a * Φᵀ` equals `∑ i, ‖a i‖`. -/
theorem complexRowL2L1Norm_diagonal_mul_transpose {L N : ℕ} {Φ : Matrix (Fin N) (Fin L) ℂ}
    (hΦ : ∀ i : Fin L, ∑ j : Fin N, ‖Φ j i‖ ^ 2 = 1) (a : Fin L → ℂ) :
    complexRowL2L1Norm (Matrix.diagonal a * Φᵀ) = ∑ i : Fin L, ‖a i‖ := by
  rw [complexRowL2L1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complexRowL2Norm_def]
  have hrow : ∀ j : Fin N, (Matrix.diagonal a * Φᵀ) i j = a i * Φ j i := fun j ↦ by
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  simp_rw [hrow, norm_mul, mul_pow, ← Finset.mul_sum, hΦ i, mul_one, Real.sqrt_sq (norm_nonneg _)]

/-- On `B' = Matrix.diagonal a * Φᵀ` with unit-norm columns in `Φ`, `multiTaskLassoObj` reduces
identically to `spDmdObj`. -/
theorem multiTaskLassoObj_diagonal_mul_transpose {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) {Φ : Matrix (Fin N) (Fin L) ℂ}
    (hΦ : ∀ i : Fin L, ∑ j : Fin N, ‖Φ j i‖ ^ 2 = 1) (α : ℝ) (a : Fin L → ℂ) :
    multiTaskLassoObj Xmat Ψ_scaled α (Matrix.diagonal a * Φᵀ) = spDmdObj Xmat Ψ_scaled Φ α a := by
  rw [multiTaskLassoObj_apply, complexRowL2L1Norm_diagonal_mul_transpose hΦ a, spDmdObj_apply]

/-- **Multi-task Lasso relaxes `spDMD` (Section 3.2.1, Eqs. (3.12)–(3.14))**: for `0 ≤ α` and
unit-norm columns `∀ i, ∑ j, ‖Φ j i‖^2 = 1`, both objective ranges are bounded below and the
multi-task Lasso infimum is at most the `spDMD` infimum. -/
theorem multiTaskLasso_relaxes_spDmd {M L N : ℕ} (Xmat : Matrix (Fin M) (Fin N) ℂ)
    (Ψ_scaled : Matrix (Fin M) (Fin L) ℂ) {Φ : Matrix (Fin N) (Fin L) ℂ} {α : ℝ} (hα : 0 ≤ α)
    (hΦ : ∀ i : Fin L, ∑ j : Fin N, ‖Φ j i‖ ^ 2 = 1) :
    BddBelow (Set.range (multiTaskLassoObj Xmat Ψ_scaled α)) ∧
    BddBelow (Set.range (spDmdObj Xmat Ψ_scaled Φ α)) ∧
    sInf (Set.range (multiTaskLassoObj Xmat Ψ_scaled α)) ≤
      sInf (Set.range (spDmdObj Xmat Ψ_scaled Φ α)) := by
  have hb1 : BddBelow (Set.range (multiTaskLassoObj Xmat Ψ_scaled α)) :=
    ⟨0, by rintro _ ⟨B', rfl⟩; exact multiTaskLassoObj_nonneg Xmat Ψ_scaled hα B'⟩
  have hb2 : BddBelow (Set.range (spDmdObj Xmat Ψ_scaled Φ α)) :=
    ⟨0, by rintro _ ⟨a, rfl⟩; exact spDmdObj_nonneg Xmat Ψ_scaled Φ hα a⟩
  have hle : sInf (Set.range (multiTaskLassoObj Xmat Ψ_scaled α)) ≤
      sInf (Set.range (spDmdObj Xmat Ψ_scaled Φ α)) := by
    refine csInf_le_csInf hb1 ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro y ⟨a, rfl⟩
    exact ⟨Matrix.diagonal a * Φᵀ, multiTaskLassoObj_diagonal_mul_transpose Xmat Ψ_scaled hΦ α a⟩
  exact ⟨hb1, hb2, hle⟩

end MultiTaskLassoAndSpDMD

/-! ### 5. Joint intended-domain non-vacuity witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

private lemma collinear_lasso_nonunique_helper {Xmat Ψ_scaled : Matrix (Fin 2) (Fin 2) ℂ}
    (hcol_eq : ∀ m : Fin 2, Ψ_scaled m 0 = Ψ_scaled m 1)
    (hbeat : multiTaskLassoObj Xmat Ψ_scaled 1 (Matrix.of ![![1, 0], ![0, 0]]) <
      multiTaskLassoObj Xmat Ψ_scaled 1 0) :
    ∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ, B₁ ≠ B₂ ∧
      IsMinOn (multiTaskLassoObj Xmat Ψ_scaled 1) Set.univ B₁ ∧
      IsMinOn (multiTaskLassoObj Xmat Ψ_scaled 1) Set.univ B₂ := by
  let emb0 : Matrix (Fin 1) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun r ↦
    Matrix.of fun (i j : Fin 2) ↦ if i = 0 then r 0 j else 0
  let g : Matrix (Fin 1) (Fin 2) ℂ → ℝ := fun r ↦ multiTaskLassoObj Xmat Ψ_scaled 1 (emb0 r)
  have hcol_norm : ∀ r : Matrix (Fin 1) (Fin 2) ℂ,
      complexRowL2L1Norm (emb0 r) = complexRowL2L1Norm r := fun r ↦ by
    rw [complexRowL2L1Norm_def, Fin.sum_univ_two, complexRowL2L1Norm_def, Fin.sum_univ_one]
    have hz : complexRowL2Norm (emb0 r) 1 = 0 := by simp [emb0, complexRowL2Norm_def]
    rw [hz, add_zero]; simp [emb0, complexRowL2Norm_def]
  have hrow_norm_le : ∀ r : Matrix (Fin 1) (Fin 2) ℂ, ‖r‖ ≤ complexRowL2L1Norm r := fun r ↦ by
    rw [complexRowL2L1Norm_def, Fin.sum_univ_one, complexRowL2Norm_def, Matrix.frobenius_norm_def,
      ← Real.sqrt_eq_rpow, Fin.sum_univ_one]
    simp only [Real.rpow_two, le_refl]
  have hcont_g : Continuous g := (continuous_multiTaskLassoObj Xmat Ψ_scaled 1).comp <|
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      fin_cases i
      · exact (continuous_apply j).comp (continuous_apply 0)
      · exact continuous_const
  let R := g 0 + 1
  have hR_pos : 0 < R := by
    have h0 : 0 ≤ g 0 := multiTaskLassoObj_nonneg Xmat Ψ_scaled zero_le_one _
    linarith
  obtain ⟨r₀, _, hr₀_min⟩ :=
    (isCompact_closedBall (0 : Matrix (Fin 1) (Fin 2) ℂ) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hcont_g.continuousOn
  have hr₀_univ : IsMinOn g Set.univ r₀ := fun r _ ↦ by
    change g r₀ ≤ g r
    by_cases hle : ‖r‖ ≤ R
    · exact hr₀_min (mem_closedBall_zero_iff.mpr hle)
    · have hgt : R < ‖r‖ := lt_of_not_ge hle
      dsimp only [R] at hgt
      have hg0 : g r₀ ≤ g 0 := hr₀_min (Metric.mem_closedBall_self hR_pos.le)
      have hlow : ‖r‖ ≤ g r := by
        have hfit : 0 ≤ (1 / (2 * (2 : ℝ))) * ‖Xmat - Ψ_scaled * emb0 r‖ ^ 2 := by positivity
        calc ‖r‖ ≤ complexRowL2L1Norm r := hrow_norm_le r
          _ = 1 * complexRowL2L1Norm (emb0 r) := by rw [one_mul, hcol_norm]
          _ ≤ g r := by dsimp only [g]; rw [multiTaskLassoObj_apply]; linarith
      linarith
  let B₁ := emb0 r₀
  let B₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun (i j : Fin 2) ↦ if i = 1 then r₀ 0 j else 0
  have hcollapse : ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      let r : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ B 0 j + B 1 j
      g r ≤ multiTaskLassoObj Xmat Ψ_scaled 1 B := fun B ↦ by
    intro r
    have hmul_eq : Ψ_scaled * emb0 r = Ψ_scaled * B := by
      ext m j
      simp [Matrix.mul_apply, Fin.sum_univ_two, emb0, hcol_eq m, r]; ring
    have hl21_le : complexRowL2L1Norm r ≤ complexRowL2L1Norm B := by
      rw [complexRowL2L1Norm_def, Fin.sum_univ_one, complexRowL2L1Norm_def, Fin.sum_univ_two,
        complexRowL2Norm_eq_norm_toLp, complexRowL2Norm_eq_norm_toLp,
        complexRowL2Norm_eq_norm_toLp]
      have hadd : WithLp.toLp 2 (fun j : Fin 2 ↦ r 0 j) =
          WithLp.toLp 2 (fun j : Fin 2 ↦ B 0 j) + WithLp.toLp 2 (fun j : Fin 2 ↦ B 1 j) := by
        ext j; rfl
      rw [hadd]; exact norm_add_le _ _
    dsimp only [g]; rw [multiTaskLassoObj_apply, multiTaskLassoObj_apply, hmul_eq, hcol_norm]
    linarith
  have hB₁_min : IsMinOn (multiTaskLassoObj Xmat Ψ_scaled 1) Set.univ B₁ := fun B _ ↦
    (hr₀_univ (mem_univ _)).trans (hcollapse B)
  have hB₂_eq : multiTaskLassoObj Xmat Ψ_scaled 1 B₂ = multiTaskLassoObj Xmat Ψ_scaled 1 B₁ := by
    have hmul_eq : Ψ_scaled * B₂ = Ψ_scaled * B₁ := by
      ext m j
      simp [B₁, B₂, emb0, Matrix.mul_apply, hcol_eq m]
    have hl21_eq : complexRowL2L1Norm B₂ = complexRowL2L1Norm B₁ := by
      rw [complexRowL2L1Norm_def, Fin.sum_univ_two, complexRowL2L1Norm_def, Fin.sum_univ_two]
      have h0 : complexRowL2Norm B₂ 0 = 0 := by simp [B₂, complexRowL2Norm_def]
      have h1 : complexRowL2Norm B₁ 1 = 0 := by simp [B₁, emb0, complexRowL2Norm_def]
      have hcross : complexRowL2Norm B₂ 1 = complexRowL2Norm B₁ 0 := by
        simp [B₁, B₂, emb0, complexRowL2Norm_def]
      rw [h0, h1, hcross, zero_add, add_zero]
    rw [multiTaskLassoObj_apply, multiTaskLassoObj_apply, hmul_eq, hl21_eq]
  have hB₂_min : IsMinOn (multiTaskLassoObj Xmat Ψ_scaled 1) Set.univ B₂ := fun B _ ↦ by
    rw [hB₂_eq]; exact hB₁_min (mem_univ B)
  have hr₀_ne : r₀ ≠ 0 := fun hr0 ↦ by
    let r_cand : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]]
    have hmin_le := hr₀_univ (mem_univ r_cand)
    have hemb0 : emb0 0 = 0 := by ext i j; simp [emb0]
    have hemb_cand : emb0 r_cand = Matrix.of ![![1, 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [emb0, r_cand]
    rw [hr0] at hmin_le
    change g 0 ≤ g r_cand at hmin_le
    dsimp only [g] at hmin_le
    rw [hemb0, hemb_cand] at hmin_le; linarith
  have hB12_ne : B₁ ≠ B₂ := fun heq ↦ hr₀_ne <| by
    ext i j; fin_cases i
    have h0j := congrFun (congrFun heq 0) j
    simpa [B₁, B₂, emb0] using h0j
  exact ⟨B₁, B₂, hB12_ne, hB₁_min, hB₂_min⟩

/-- **Correlated/collinear `Fin 2 × Fin 2` fixed-point witness (Sections 3.2 and 4.1.1)**: on
`fixedPointFlow (-1/20) (-1)` with collinear Koopman eigenfunctions `[fpEig₂, 3 • fpEig₂]`
(`lam = ![-1/20, -1/20]`, `x₀ = (4, 4)`), scaled step `Δt = 1`, `M = 2`, `α = 1`, and
`ρ = 99/100`:
1. `snapshotFeatureMatrix` equals `multiStepPredMatrix`, and `(diagInit φ x₀)⁻¹` recovers
   collinear `Ψ_scaled = multiStepScaledMatrix` (`¬ Function.Injective Ψ_scaled.mulVec`).
2. `multiTaskElasticNetObj Xmat Ψ_scaled 1 (99 / 100)` admits a unique global minimizer `B'` with
   exact `diagInit` rescaling `B = (diagInit φ x₀)⁻¹ * B'`.
3. By contrast, pure multi-task Lasso (`ρ = 1`, `α = 1`) admits at least two distinct global
   minimizers on the same collinear trajectory. -/
theorem fixedPoint_collinear_elasticNet_witness :
    let Φ := fixedPointFlow (-1 / 20) (-1)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 4]
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ := ![fpEig₂, (3 : ℂ) • fpEig₂]
    let lam : Fin 2 → ℂ := ![-1 / 20, -1 / 20]
    let xPts : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun m ↦ Φ ((m : ℝ) * 1) x₀
    let Xmat : Matrix (Fin 2) (Fin 2) ℂ := stateSnapshotMatrix id xPts
    let Ψ_pred := multiStepPredMatrix 2 φ x₀ lam 1
    let Ψ_scaled := multiStepScaledMatrix 2 lam 1
    IsSemiflow Φ ∧
    (∀ l : Fin 2, HasContinuousKoopmanOrbit Φ (φ l)) ∧
    (∀ l : Fin 2, IsKoopmanGenEigenfunction Φ (φ l) (lam l)) ∧
    (∀ l : Fin 2, φ l x₀ ≠ 0) ∧
    snapshotFeatureMatrix φ xPts = Ψ_pred ∧
    Ψ_pred * (diagInit φ x₀)⁻¹ = Ψ_scaled ∧
    ¬ Function.Injective Ψ_scaled.mulVec ∧
    (∃! B' : Matrix (Fin 2) (Fin 2) ℂ,
      IsMinOn (multiTaskElasticNetObj Xmat Ψ_scaled 1 (99 / 100)) Set.univ B') ∧
    (∀ B' : Matrix (Fin 2) (Fin 2) ℂ,
      IsMinOn (multiTaskElasticNetObj Xmat Ψ_scaled 1 (99 / 100)) Set.univ B' →
        let B := (diagInit φ x₀)⁻¹ * B'
        Ψ_pred * B = Ψ_scaled * B' ∧ diagInit φ x₀ * B = B') ∧
    (∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ, B₁ ≠ B₂ ∧
      IsMinOn (multiTaskLassoObj Xmat Ψ_scaled 1) Set.univ B₁ ∧
      IsMinOn (multiTaskLassoObj Xmat Ψ_scaled 1) Set.univ B₂) := by
  intro Φ x₀ φ lam xPts Xmat Ψ_pred Ψ_scaled
  have hne : (-1 : ℝ) ≠ 2 * (-1 / 20 : ℝ) := by norm_num
  have hsf : IsSemiflow Φ := isSemiflow_fixedPointFlow hne
  have hcont2 := hasContinuousKoopmanOrbit_fpEig₂ (-1 / 20) (-1)
  have hgen2 := isKoopmanGenEigenfunction_fpEig₂ hne
  have hcont : ∀ l : Fin 2, HasContinuousKoopmanOrbit Φ (φ l) := fun l ↦ by
    fin_cases l
    · exact hcont2
    · intro x; exact continuousOn_const.mul (hcont2 x)
  have hgen : ∀ l : Fin 2, IsKoopmanGenEigenfunction Φ (φ l) (lam l) := by
    intro l; dsimp only [Φ, φ, lam]
    have hlam : ((-1 / 20 : ℝ) : ℂ) = (-1 / 20 : ℂ) := by push_cast; rfl
    match l with
    | 0 => simpa only [Matrix.cons_val_zero, hlam] using hgen2
    | 1 =>
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, isKoopmanGenEigenfunction_iff,
        smul_comm (3 : ℂ), hlam] using hgen2.smul (3 : ℂ)
  have hφ_ne : ∀ l : Fin 2, φ l x₀ ≠ 0 := fun l ↦ by
    fin_cases l <;> simp [φ, fpEig₂_apply, x₀]
  have hsnap : snapshotFeatureMatrix φ xPts = Ψ_pred :=
    snapshotFeatureMatrix_eq_multiStepPredMatrix hsf hcont hgen zero_le_one
  have hscale : Ψ_pred * (diagInit φ x₀)⁻¹ = Ψ_scaled :=
    multiStepPredMatrix_mul_invDiagInit 2 hφ_ne lam 1
  have hcol_eq : ∀ m : Fin 2, Ψ_scaled m 0 = Ψ_scaled m 1 := fun m ↦ by
    simp [Ψ_scaled, multiStepScaledMatrix_apply, lam]
  have hnot_inj : ¬ Function.Injective Ψ_scaled.mulVec := fun hinj ↦ by
    have heq : Ψ_scaled.mulVec ![1, -1] = Ψ_scaled.mulVec ![0, 0] := by
      ext m; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcol_eq m]
    have h01 := congrFun (hinj heq) 0; simp at h01
  have hexU := existsUnique_isMinOn_multiTaskElasticNetObj (by norm_num : 0 < 2)
    Xmat Ψ_scaled (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 99 / 100)
    (by norm_num : (99 / 100 : ℝ) < 1)
  have hrescale : ∀ B' : Matrix (Fin 2) (Fin 2) ℂ,
      IsMinOn (multiTaskElasticNetObj Xmat Ψ_scaled 1 (99 / 100)) Set.univ B' →
        let B := (diagInit φ x₀)⁻¹ * B'
        Ψ_pred * B = Ψ_scaled * B' ∧ diagInit φ x₀ * B = B' := fun B' _ ↦
    ⟨multiStepPredMatrix_mul_invDiagInit_mul hφ_ne lam 1 B',
     by rw [← Matrix.mul_assoc, diagInit_mul_inv_diagInit hφ_ne, Matrix.one_mul]⟩
  have hbeat : multiTaskLassoObj Xmat Ψ_scaled 1 (Matrix.of ![![1, 0], ![0, 0]]) <
      multiTaskLassoObj Xmat Ψ_scaled 1 0 := by
    let B_cand : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
    have hX00 : Xmat 0 0 = 4 := by
      simp [Xmat, stateSnapshotMatrix_apply, xPts, hsf.map_zero, x₀]
    have hX10 : Xmat 1 0 = ((4 * Real.exp (-1 / 20 : ℝ) : ℝ) : ℂ) := by
      simp only [Xmat, stateSnapshotMatrix_apply, id_eq, xPts, Φ, Fin.val_one, Nat.cast_one,
        mul_one, fixedPointFlow_apply_zero, x₀, Matrix.cons_val_zero]
      push_cast; ring
    have hPsi00 : Ψ_scaled 0 0 = 1 := by simp [Ψ_scaled, multiStepScaledMatrix_apply, lam]
    have hPsi10 : Ψ_scaled 1 0 = (Real.exp (-1 / 20 : ℝ) : ℂ) := by
      simp [Ψ_scaled, multiStepScaledMatrix_apply, lam, Complex.ofReal_exp]
    have hdiff_sq : ‖Xmat‖ ^ 2 - ‖Xmat - Ψ_scaled * B_cand‖ ^ 2 =
        7 + 7 * Real.exp (-1 / 20 : ℝ) ^ 2 := by
      simp only [frobenius_norm_sq_eq_sum, Fin.sum_univ_two]
      have hcol1_0 : (Xmat - Ψ_scaled * B_cand) 0 1 = Xmat 0 1 := by
        simp [B_cand, Matrix.mul_apply]
      have hcol1_1 : (Xmat - Ψ_scaled * B_cand) 1 1 = Xmat 1 1 := by
        simp [B_cand, Matrix.mul_apply]
      have hcol0_0 : (Xmat - Ψ_scaled * B_cand) 0 0 = 3 := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, B_cand, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, hX00, hPsi00]
        norm_num
      have hcol0_1 : (Xmat - Ψ_scaled * B_cand) 1 0 =
          ((3 * Real.exp (-1 / 20 : ℝ) : ℝ) : ℂ) := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, B_cand, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, hX10, hPsi10]
        push_cast; ring
      rw [hcol1_0, hcol1_1, hcol0_0, hcol0_1, hX00, hX10]
      simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    have hl21_cand : complexRowL2L1Norm B_cand = 1 := by
      rw [complexRowL2L1Norm_def, Fin.sum_univ_two, complexRowL2Norm_def, complexRowL2Norm_def]
      norm_num [B_cand, Fin.sum_univ_two]
    have h0_eq : multiTaskLassoObj Xmat Ψ_scaled 1 0 = (1 / 4 : ℝ) * ‖Xmat‖ ^ 2 := by
      rw [multiTaskLassoObj_apply, Matrix.mul_zero, sub_zero, complexRowL2L1Norm_zero, mul_zero,
        add_zero]; norm_num
    have hcand_eq : multiTaskLassoObj Xmat Ψ_scaled 1 B_cand =
        (1 / 4 : ℝ) * ‖Xmat - Ψ_scaled * B_cand‖ ^ 2 + 1 := by
      rw [multiTaskLassoObj_apply, hl21_cand, one_mul]; norm_num
    have hexp_pos : 0 < Real.exp (-1 / 20 : ℝ) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    linarith
  exact ⟨hsf, hcont, hgen, hφ_ne, hsnap, hscale, hnot_inj, hexU, hrescale,
    collinear_lasso_nonunique_helper hcol_eq hbeat⟩

/-- **Strict `spDMD` vs multi-task Lasso relaxation gap witness** (Section 3.2.1,
Eqs. (3.12)–(3.14)): with `Ψ_scaled = multiStepScaledMatrix 2 ![0, Complex.I * Real.pi] 1`,
orthonormal modes `Φ = 1`,
`Xmat = stateSnapshotMatrix id ![WithLp.toLp 2 ![0, 4], WithLp.toLp 2 ![0, 4]]`, and `α = 1`,
both infima are bounded below and `sInf (Set.range (multiTaskLassoObj Xmat Ψ_scaled 1)) <
sInf (Set.range (spDmdObj Xmat Ψ_scaled Φ 1))`. -/
theorem spDmd_strict_relaxation_gap_witness :
    let Ψ_scaled := multiStepScaledMatrix 2 ![0, Complex.I * Real.pi] 1
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Xmat : Matrix (Fin 2) (Fin 2) ℂ :=
      stateSnapshotMatrix id ![WithLp.toLp 2 ![0, 4], WithLp.toLp 2 ![0, 4]]
    (∀ i : Fin 2, ∑ j : Fin 2, ‖Φ j i‖ ^ 2 = 1) ∧
    BddBelow (Set.range (multiTaskLassoObj Xmat Ψ_scaled 1)) ∧
    BddBelow (Set.range (spDmdObj Xmat Ψ_scaled Φ 1)) ∧
    sInf (Set.range (multiTaskLassoObj Xmat Ψ_scaled 1)) ≤ 4 ∧
    8 ≤ sInf (Set.range (spDmdObj Xmat Ψ_scaled Φ 1)) ∧
    sInf (Set.range (multiTaskLassoObj Xmat Ψ_scaled 1)) <
      sInf (Set.range (spDmdObj Xmat Ψ_scaled Φ 1)) := by
  intro Ψ_scaled Φ Xmat
  have hΦ : ∀ i : Fin 2, ∑ j : Fin 2, ‖Φ j i‖ ^ 2 = 1 := fun i ↦ by
    fin_cases i <;> simp [Φ, Fin.sum_univ_two]
  have ⟨hb1, hb2, _⟩ := multiTaskLasso_relaxes_spDmd Xmat Ψ_scaled zero_le_one hΦ
  have hΨ_eq : Ψ_scaled = Matrix.of ![![(1 : ℂ), 1], ![1, -1]] := by
    ext m l; fin_cases m <;> fin_cases l <;>
      simp [Ψ_scaled, multiStepScaledMatrix_apply, mul_comm Complex.I (Real.pi : ℂ),
        Complex.exp_pi_mul_I]
  have hX_eq : Xmat = Matrix.of ![![(0 : ℂ), 4], ![0, 4]] := by
    ext m j; fin_cases m <;> fin_cases j <;> simp [Xmat, stateSnapshotMatrix_apply]
  let B_opt : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 4], ![0, 0]]
  have hfit0 : Xmat - Ψ_scaled * B_opt = 0 := by
    rw [hX_eq, hΨ_eq]; ext m j; fin_cases m <;> fin_cases j <;> simp [B_opt]
  have hlasso_B : multiTaskLassoObj Xmat Ψ_scaled 1 B_opt = 4 := by
    rw [multiTaskLassoObj_apply, hfit0, norm_zero, sq, mul_zero, mul_zero, zero_add, one_mul,
      complexRowL2L1Norm_def, Fin.sum_univ_two, complexRowL2Norm_def, complexRowL2Norm_def]
    simp [B_opt, Fin.sum_univ_two]
  have hinf_lasso : sInf (Set.range (multiTaskLassoObj Xmat Ψ_scaled 1)) ≤ 4 :=
    (csInf_le hb1 ⟨B_opt, rfl⟩).trans hlasso_B.le
  have hsp_lb : ∀ a : Fin 2 → ℂ, 8 ≤ spDmdObj Xmat Ψ_scaled Φ 1 a := fun a ↦ by
    have hdiag : Matrix.diagonal a * Φᵀ = Matrix.diagonal a := by simp [Φ]
    have hnorm_ge : 32 ≤ ‖Xmat - Ψ_scaled * (Matrix.diagonal a * Φᵀ)‖ ^ 2 := by
      rw [hdiag, hX_eq, hΨ_eq]
      simp only [frobenius_norm_sq_eq_sum, Fin.sum_univ_two]
      have h01 : (Matrix.of ![![(0 : ℂ), 4], ![0, 4]] -
          Matrix.of ![![(1 : ℂ), 1], ![1, -1]] * Matrix.diagonal a) 0 1 = 4 - a 1 := by
        rw [Matrix.sub_apply, Matrix.mul_diagonal]; simp
      have h11 : (Matrix.of ![![(0 : ℂ), 4], ![0, 4]] -
          Matrix.of ![![(1 : ℂ), 1], ![1, -1]] * Matrix.diagonal a) 1 1 = 4 + a 1 := by
        rw [Matrix.sub_apply, Matrix.mul_diagonal]; simp [sub_eq_add_neg]
      rw [h01, h11]
      have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      have hpara : 32 ≤ ‖4 - a 1‖ ^ 2 + ‖4 + a 1‖ ^ 2 := by
        rw [hsq, hsq]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.re_ofNat, Complex.im_ofNat]
        nlinarith [sq_nonneg (a 1).re, sq_nonneg (a 1).im]
      nlinarith [sq_nonneg ‖(Matrix.of ![![(0 : ℂ), 4], ![0, 4]] -
          Matrix.of ![![(1 : ℂ), 1], ![1, -1]] * Matrix.diagonal a) 0 0‖,
        sq_nonneg ‖(Matrix.of ![![(0 : ℂ), 4], ![0, 4]] -
          Matrix.of ![![(1 : ℂ), 1], ![1, -1]] * Matrix.diagonal a) 1 0‖]
    have hpen_nn : 0 ≤ 1 * ∑ i : Fin 2, ‖a i‖ :=
      mul_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ norm_nonneg (a i))
    rw [spDmdObj_apply]; nlinarith
  have hinf_sp : 8 ≤ sInf (Set.range (spDmdObj Xmat Ψ_scaled Φ 1)) := by
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro y ⟨a, rfl⟩; exact hsp_lb a
  exact ⟨hΦ, hb1, hb2, hinf_lasso, hinf_sp, by linarith⟩

end Witnesses

end Papers.arxiv_2002_10637
