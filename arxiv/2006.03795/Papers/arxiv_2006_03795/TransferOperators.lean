module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Naoya Takeishi, "An MCMC
   Method for Uncertainty Set Generation via Operator-Theoretic Metrics", arXiv:2006.03795 (v1),
   https://arxiv.org/abs/2006.03795, DOI: https://doi.org/10.1109/CDC42340.2020.9304222.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.MeanInequalities

/-!
# Transfer Operators, Stochastic Duality, and Dynamical System Kernels

This module formalizes Section III.A–III.C of Srinivasan and Takeishi (`arXiv:2006.03795v1`):

1. **Deterministic composition Koopman operators**: pointwise pullback `koopmanEval` and linear
   operator `koopmanLin` for `F : M → M`, contravariant functoriality `koopmanEval_comp`,
   iterate identity `koopmanEval_iterate`, scalar and vector-valued eigenfunction propagation
   `Φ (F^[t] x) = (Λ ^ t) *ᵥ Φ x`, and almost-everywhere bridges to `MeasureTheory.koopmanL2CLM`.
2. **Finite-state stochastic Koopman and Perron–Frobenius operators**: Markov transition matrix
   predicate `IsTransitionMatrix`, the stochastic Koopman operator `stochasticKoopmanMat`
   (constant preservation, monotonicity, `‖·‖_∞` contractivity, and matrix-power iterate law),
   the right-adjoint Perron–Frobenius operator `perronFrobeniusMat`, exact bilinear duality, a
   coupling bridge to `MeasureTheory.stochasticKoopman`, and a concrete `Fin 2` asymmetric Markov
   chain witness.
3. **Finite observable dictionaries and regularized DMD/EDMD estimators**: weighted and empirical
   cross-covariance matrices `crossCovMat` and `empiricalCrossCovMat`, symmetry and positive
   semidefiniteness of `C_XX`, strict positive definiteness (`Matrix.PosDef`) and invertibility
   (`IsUnit`) of `C_XX + ε • 1` for `ε > 0`, regularized Koopman and Perron–Frobenius estimators
   `dmdKoopmanEst` and `dmdPerronFrobeniusEst`, exact recovery on linear-invariant observable
   subspaces, and a concrete `Fin 2` witness.
4. **Dynamical system kernels**: the baseline Frobenius trace inner product `traceKernel`
   (symmetry, bilinearity, Cauchy–Schwarz inequality, and positive definiteness) and the
   finite-dimensional Perron–Frobenius Binet–Cauchy kernel `pfBinetCauchyKernel` built from
   `Matrix.compound` (principal-minor expansion, symmetry, order-`0` and order-`1` reductions,
   self-kernel nonnegativity, and a concrete `Fin 2` witness).

## Main declarations

- Deterministic Koopman: `koopmanEval`, `koopmanLin`, `koopmanEval_comp`, `koopmanEval_iterate`,
  `koopman_scalar_eigenfunction_iterate`, `koopman_vec_eigenfunction_iterate`,
  `coeFn_koopmanL2CLM_eq_koopmanEval`, `coeFn_koopmanL2CLM_pow_eq_koopmanEval`.
- Stochastic transfer & duality: `IsTransitionMatrix`, `stochasticKoopmanMat`,
  `stochasticKoopmanMat_const`, `stochasticKoopmanMat_mono`, `norm_stochasticKoopmanMat_le`,
  `stochasticKoopmanMat_pow_apply`, `perronFrobeniusMat`,
  `sum_mul_stochasticKoopmanMat_eq_sum_perronFrobeniusMat_mul`,
  `stochasticKoopman_eq_stochasticKoopmanMat`, `twoStateMarkovMat_witness`.
- Cross-covariances & DMD/EDMD: `crossCovMat`, `empiricalCrossCovMat`, `crossCovMat_self_isSymm`,
  `crossCovMat_self_posSemidef`, `posDef_add_smul_one_of_posSemidef`,
  `isUnit_add_smul_one_of_posSemidef`, `dmdKoopmanEst`, `dmdPerronFrobeniusEst`,
  `dmdKoopmanEst_eq_of_linear_observable`, `dmdKoopmanEst_zero_eq_of_linear_observable`,
  `finTwoDmd_witness`.
- Kernels: `traceKernel`, `traceKernel_symm`, `traceKernel_sq_le`, `traceKernel_self_eq_zero_iff`,
  `pfCrossGram`, `pfBinetCauchyKernel`, `pfBinetCauchyKernel_eq_sum_principalMinor`,
  `pfBinetCauchyKernel_symm`, `pfBinetCauchyKernel_self_nonneg`, `finTwoBinetCauchy_witness`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2006.03795v1`, Section III):

- Section III.A (Transfer operator theory of nonlinear dynamics, lines 153–179):
  `koopmanEval`, `koopmanLin`, `koopmanEval_comp`, `koopmanEval_iterate`,
  `koopman_scalar_eigenfunction_iterate`, `koopman_vec_eigenfunction_iterate`,
  `coeFn_koopmanL2CLM_eq_koopmanEval`, `coeFn_koopmanL2CLM_pow_eq_koopmanEval`.
- Section III.B (Transfer operators for stochastic processes, lines 180–211, Eq. (1),
  Eqs. (2)–(3)): `IsTransitionMatrix`, `stochasticKoopmanMat`, `stochasticKoopmanMat_const`,
  `stochasticKoopmanMat_mono`, `norm_stochasticKoopmanMat_le`, `stochasticKoopmanMat_pow_apply`,
  `perronFrobeniusMat`, `sum_mul_stochasticKoopmanMat_eq_sum_perronFrobeniusMat_mul`,
  `stochasticKoopman_eq_stochasticKoopmanMat`, `twoStateMarkovMat_witness`, `crossCovMat`,
  `empiricalCrossCovMat`, `crossCovMat_self_isSymm`, `crossCovMat_self_posSemidef`,
  `posDef_add_smul_one_of_posSemidef`, `isUnit_add_smul_one_of_posSemidef`, `dmdKoopmanEst`,
  `dmdPerronFrobeniusEst`, `dmdKoopmanEst_eq_of_linear_observable`,
  `dmdKoopmanEst_zero_eq_of_linear_observable`, `finTwoDmd_witness`.
- Section III.C (Kernels over dynamical systems, lines 212–227, Eq. (4)):
  `traceKernel`, `traceKernel_symm`, `traceKernel_sq_le`, `traceKernel_self_eq_zero_iff`,
  `pfCrossGram`, `pfBinetCauchyKernel`, `pfBinetCauchyKernel_eq_sum_principalMinor`,
  `pfBinetCauchyKernel_symm`, `pfBinetCauchyKernel_self_nonneg`, `finTwoBinetCauchy_witness`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the Section III.B Perron–Frobenius pushforward
variable clarification (`root.tex` line 192) and the reconciliation of Eq. (2)'s cross-covariance
ordering with Section V.B (`root.tex` line 517).
-/

@[expose] public section

open Filter Function Matrix Set
open scoped BoundedContinuousFunction Matrix

namespace Papers.arxiv_2006_03795

/-! ### 1. Deterministic Composition Koopman Operators -/

section DeterministicKoopman

section Pointwise

variable {M α : Type*}

/-- Pointwise deterministic composition Koopman operator `φ ↦ φ ∘ F` for `F : M → M`. -/
def koopmanEval (F : M → M) (φ : M → α) : M → α := fun x ↦ φ (F x)

/-- Definitional unfolding of `koopmanEval`. -/
lemma koopmanEval_def (F : M → M) (φ : M → α) : koopmanEval F φ = fun x ↦ φ (F x) := rfl

/-- Pointwise evaluation of `koopmanEval F φ` at `x`. -/
@[simp, grind =]
lemma koopmanEval_apply (F : M → M) (φ : M → α) (x : M) : koopmanEval F φ x = φ (F x) := rfl

/-- The identity dynamics induces the identity Koopman pullback. -/
@[simp]
theorem koopmanEval_id (φ : M → α) : koopmanEval (id : M → M) φ = φ := rfl

/-- Contravariant functoriality of the deterministic Koopman operator under map composition. -/
theorem koopmanEval_comp (F G : M → M) (φ : M → α) :
    koopmanEval (F ∘ G) φ = koopmanEval G (koopmanEval F φ) := rfl

/-- Evaluating observables along `F^[t]` agrees with iterating `koopmanEval F` `t` times. -/
theorem koopmanEval_iterate (F : M → M) (t : ℕ) (φ : M → α) :
    koopmanEval (F^[t]) φ = (koopmanEval F)^[t] φ := by
  induction t generalizing φ with
  | zero => rfl
  | succ t ih =>
    ext x
    rw [koopmanEval_apply, Function.iterate_succ_apply', Function.iterate_succ_apply]
    change koopmanEval (F^[t]) (koopmanEval F φ) x = (koopmanEval F)^[t] (koopmanEval F φ) x
    rw [ih]

end Pointwise

section Linear

variable (R : Type*) [Semiring R] {M : Type*}

/-- The deterministic Koopman operator on scalar observables `M → R` as an `R`-linear map. -/
def koopmanLin (F : M → M) : (M → R) →ₗ[R] (M → R) where
  toFun := koopmanEval F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `koopmanLin`. -/
lemma koopmanLin_def (F : M → M) (φ : M → R) : koopmanLin R F φ = koopmanEval F φ := rfl

/-- Pointwise evaluation of `koopmanLin R F φ`. -/
@[simp, grind =]
lemma koopmanLin_apply (F : M → M) (φ : M → R) (x : M) : koopmanLin R F φ x = φ (F x) := rfl

/-- The identity dynamics induces the identity linear Koopman operator. -/
@[simp]
theorem koopmanLin_id : koopmanLin R (id : M → M) = LinearMap.id := rfl

/-- Contravariant composition law for `koopmanLin`: `K_{F ∘ G} = K_G ∘ K_F`. -/
theorem koopmanLin_comp (F G : M → M) :
    koopmanLin R (F ∘ G) = (koopmanLin R G).comp (koopmanLin R F) := rfl

/-- Powers of `koopmanLin R F` act as composition with the `t`-fold iterate `F^[t]`. -/
theorem koopmanLin_pow_apply (F : M → M) (t : ℕ) (φ : M → R) :
    (koopmanLin R F ^ t) φ = koopmanEval (F^[t]) φ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext x
    rw [koopmanLin_apply, koopmanEval_apply, koopmanEval_apply, Function.iterate_succ_apply]

end Linear

/-- Scalar Koopman eigenfunction propagation: `φ (F x) = lam * φ x` implies
`φ (F^[t] x) = lam ^ t * φ x`. -/
theorem koopman_scalar_eigenfunction_iterate {R M : Type*} [Semiring R] {F : M → M}
    {φ : M → R} {lam : R} (heig : ∀ x, φ (F x) = lam * φ x) (t : ℕ) (x : M) :
    φ (F^[t] x) = lam ^ t * φ x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', heig, ih, pow_succ', mul_assoc]

/-- Vector-valued Koopman eigenfunction propagation: `Φ (F x) = Λ *ᵥ Φ x` implies
`Φ (F^[t] x) = (Λ ^ t) *ᵥ Φ x`. -/
theorem koopman_vec_eigenfunction_iterate {R M : Type*} [CommRing R] {d : ℕ} {F : M → M}
    {Φ : M → (Fin d → R)} {Λ : Matrix (Fin d) (Fin d) R}
    (heig : ∀ x, Φ (F x) = Λ *ᵥ Φ x) (t : ℕ) (x : M) :
    Φ (F^[t] x) = (Λ ^ t) *ᵥ Φ x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', heig, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Almost-everywhere bridge between `MeasureTheory.koopmanL2CLM` and `koopmanEval`. -/
theorem coeFn_koopmanL2CLM_eq_koopmanEval {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} (F : X → X) (hF : MeasureTheory.MeasurePreserving F μ μ)
    (φ : MeasureTheory.Lp ℂ 2 μ) :
    ⇑(MeasureTheory.koopmanL2CLM F hF φ) =ᵐ[μ] koopmanEval F ⇑φ :=
  MeasureTheory.coeFn_koopmanL2 F hF φ

/-- Almost-everywhere iterate bridge between powers `(MeasureTheory.koopmanL2CLM F hF ^ t)` and
iterates `(koopmanEval F)^[t]`. -/
theorem coeFn_koopmanL2CLM_pow_eq_koopmanEval {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} (F : X → X) (hF : MeasureTheory.MeasurePreserving F μ μ)
    (t : ℕ) (φ : MeasureTheory.Lp ℂ 2 μ) :
    ⇑((MeasureTheory.koopmanL2CLM F hF ^ t) φ) =ᵐ[μ] (koopmanEval F)^[t] ⇑φ := by
  rw [← koopmanEval_iterate]
  exact MeasureTheory.coeFn_koopmanL2CLM_pow F hF t φ

end DeterministicKoopman

/-! ### 2. Finite-State Stochastic Koopman and Perron–Frobenius Operators -/

section StochasticTransfer

section FiniteState

variable {S : Type*} [Fintype S]

/-- Row-stochastic Markov transition matrix predicate on a finite state space `S`. -/
structure IsTransitionMatrix (P : Matrix S S ℝ) : Prop where
  /-- Nonnegativity of transition probabilities `P x y`. -/
  nonneg : ∀ x y, 0 ≤ P x y
  /-- Row-sum normalization `∑ y, P x y = 1`. -/
  row_sum : ∀ x, ∑ y, P x y = 1

/-- Characterization of `IsTransitionMatrix` by entrywise nonnegativity and unit row sums. -/
theorem isTransitionMatrix_iff (P : Matrix S S ℝ) :
    IsTransitionMatrix P ↔ (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = 1) :=
  ⟨fun h ↦ ⟨h.nonneg, h.row_sum⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The identity matrix on a finite state space is a Markov transition matrix. -/
theorem isTransitionMatrix_one [DecidableEq S] : IsTransitionMatrix (1 : Matrix S S ℝ) where
  nonneg x y := by by_cases h : x = y <;> simp [Matrix.one_apply, h]
  row_sum x := by simp [Matrix.one_apply]

/-- The product of two Markov transition matrices is a Markov transition matrix. -/
theorem IsTransitionMatrix.mul {P Q : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hQ : IsTransitionMatrix Q) :
    IsTransitionMatrix (P * Q) where
  nonneg x z := Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP.nonneg x y) (hQ.nonneg y z)
  row_sum x := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.row_sum, mul_one]
    exact hP.row_sum x

/-- Every nonnegative matrix power `P ^ t` of a Markov transition matrix is a transition matrix. -/
theorem IsTransitionMatrix.pow [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (t : ℕ) : IsTransitionMatrix (P ^ t) := by
  induction t with
  | zero => exact isTransitionMatrix_one
  | succ t ih => rw [pow_succ]; exact ih.mul hP

/-- Finite-state stochastic Koopman operator `(stochasticKoopmanMat P g) x = ∑ y, P x y * g y`. -/
def stochasticKoopmanMat (P : Matrix S S ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun g x := ∑ y, P x y * g y
  map_add' g₁ g₂ := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c g := by ext x; simp [Finset.mul_sum, mul_left_comm]

/-- Definitional unfolding of `stochasticKoopmanMat`. -/
lemma stochasticKoopmanMat_def (P : Matrix S S ℝ) (g : S → ℝ) :
    stochasticKoopmanMat P g = fun x ↦ ∑ y, P x y * g y := rfl

/-- Pointwise evaluation of `stochasticKoopmanMat P g` at state `x`. -/
@[simp, grind =]
lemma stochasticKoopmanMat_apply (P : Matrix S S ℝ) (g : S → ℝ) (x : S) :
    stochasticKoopmanMat P g x = ∑ y, P x y * g y := rfl

/-- Matrix-vector product form `stochasticKoopmanMat P g = P *ᵥ g`. -/
theorem stochasticKoopmanMat_eq_mulVec (P : Matrix S S ℝ) (g : S → ℝ) :
    stochasticKoopmanMat P g = P *ᵥ g := rfl

/-- `stochasticKoopmanMat P` preserves constant observables when `IsTransitionMatrix P`. -/
theorem stochasticKoopmanMat_const {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (c : ℝ) :
    stochasticKoopmanMat P (fun _ ↦ c) = fun _ ↦ c := by
  ext x
  rw [stochasticKoopmanMat_apply, ← Finset.sum_mul, hP.row_sum x, one_mul]

/-- `stochasticKoopmanMat P` fixes the unit observable `1` when `IsTransitionMatrix P`. -/
@[simp]
theorem stochasticKoopmanMat_one {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) :
    stochasticKoopmanMat P 1 = 1 :=
  stochasticKoopmanMat_const hP 1

/-- Order monotonicity of `stochasticKoopmanMat P` for a Markov transition matrix `P`. -/
theorem stochasticKoopmanMat_mono {P : Matrix S S ℝ} (hP : IsTransitionMatrix P)
    {g₁ g₂ : S → ℝ} (hg : g₁ ≤ g₂) :
    stochasticKoopmanMat P g₁ ≤ stochasticKoopmanMat P g₂ := fun x ↦
  Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hg y) (hP.nonneg x y)

/-- Positivity preservation of `stochasticKoopmanMat P` for a Markov transition matrix `P`. -/
theorem stochasticKoopmanMat_nonneg {P : Matrix S S ℝ} (hP : IsTransitionMatrix P)
    {g : S → ℝ} (hg : 0 ≤ g) : 0 ≤ stochasticKoopmanMat P g := fun x ↦
  Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP.nonneg x y) (hg y)

/-- Pointwise bound `|stochasticKoopmanMat P g x| ≤ ‖g‖` in the sup norm on `S → ℝ`. -/
theorem abs_stochasticKoopmanMat_apply_le {P : Matrix S S ℝ} (hP : IsTransitionMatrix P)
    (g : S → ℝ) (x : S) :
    |stochasticKoopmanMat P g x| ≤ ‖g‖ := by
  calc
    |∑ y, P x y * g y| ≤ ∑ y, |P x y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, P x y * |g y| := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hP.nonneg x y)]
    _ ≤ ∑ y, P x y * ‖g‖ :=
      Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm g y)
          (hP.nonneg x y)
    _ = (∑ y, P x y) * ‖g‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖g‖ := by rw [hP.row_sum x, one_mul]

/-- Sup-norm contractivity `‖stochasticKoopmanMat P g‖ ≤ ‖g‖` on `S → ℝ`. -/
theorem norm_stochasticKoopmanMat_le {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (g : S → ℝ) :
    ‖stochasticKoopmanMat P g‖ ≤ ‖g‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg g)]
  intro x
  rw [Real.norm_eq_abs]
  exact abs_stochasticKoopmanMat_apply_le hP g x

/-- Multi-step iterate law `(stochasticKoopmanMat P ^ t) g x = ∑ y, (P ^ t) x y * g y`. -/
theorem stochasticKoopmanMat_pow_apply [DecidableEq S] (P : Matrix S S ℝ) (t : ℕ) (g : S → ℝ)
    (x : S) :
    (stochasticKoopmanMat P ^ t) g x = ∑ y, (P ^ t) x y * g y := by
  have hvec : ∀ k : ℕ, (stochasticKoopmanMat P ^ k) g = (P ^ k) *ᵥ g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, stochasticKoopmanMat_eq_mulVec,
        Matrix.mulVec_mulVec, ← pow_succ']
  rw [hvec t, Matrix.mulVec, dotProduct]

/-- Finite-state Perron–Frobenius pushforward `(perronFrobeniusMat P ρ) y = ∑ x, P x y * ρ x`. -/
def perronFrobeniusMat (P : Matrix S S ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun ρ y := ∑ x, P x y * ρ x
  map_add' ρ₁ ρ₂ := by ext y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ρ := by ext y; simp [Finset.mul_sum, mul_left_comm]

/-- Definitional unfolding of `perronFrobeniusMat`. -/
lemma perronFrobeniusMat_def (P : Matrix S S ℝ) (ρ : S → ℝ) :
    perronFrobeniusMat P ρ = fun y ↦ ∑ x, P x y * ρ x := rfl

/-- Pointwise evaluation of `perronFrobeniusMat P ρ` at state `y`. -/
@[simp, grind =]
lemma perronFrobeniusMat_apply (P : Matrix S S ℝ) (ρ : S → ℝ) (y : S) :
    perronFrobeniusMat P ρ y = ∑ x, P x y * ρ x := rfl

/-- Transpose matrix-vector product form `perronFrobeniusMat P ρ = Pᵀ *ᵥ ρ`. -/
theorem perronFrobeniusMat_eq_transpose_mulVec (P : Matrix S S ℝ) (ρ : S → ℝ) :
    perronFrobeniusMat P ρ = Pᵀ *ᵥ ρ := rfl

/-- Exact pairing duality between `stochasticKoopmanMat P` and its right adjoint
`perronFrobeniusMat P`:
`∑ x, ρ x * stochasticKoopmanMat P g x = ∑ y, perronFrobeniusMat P ρ y * g y`. -/
theorem sum_mul_stochasticKoopmanMat_eq_sum_perronFrobeniusMat_mul (P : Matrix S S ℝ)
    (ρ g : S → ℝ) :
    ∑ x, ρ x * stochasticKoopmanMat P g x = ∑ y, perronFrobeniusMat P ρ y * g y := by
  simp only [stochasticKoopmanMat_apply, perronFrobeniusMat_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Total mass conservation of `perronFrobeniusMat P` when `IsTransitionMatrix P`. -/
theorem sum_perronFrobeniusMat {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (ρ : S → ℝ) :
    ∑ y, perronFrobeniusMat P ρ y = ∑ x, ρ x := by
  have hdual := sum_mul_stochasticKoopmanMat_eq_sum_perronFrobeniusMat_mul P ρ 1
  have h1 : ∀ x : S, stochasticKoopmanMat P 1 x = 1 := fun x ↦ by
    rw [stochasticKoopmanMat_one hP, Pi.one_apply]
  simpa [h1] using hdual.symm

/-- Multi-step iterate law `(perronFrobeniusMat P ^ t) ρ y = ∑ x, (P ^ t) x y * ρ x`. -/
theorem perronFrobeniusMat_pow_apply [DecidableEq S] (P : Matrix S S ℝ) (t : ℕ) (ρ : S → ℝ)
    (y : S) :
    (perronFrobeniusMat P ^ t) ρ y = ∑ x, (P ^ t) x y * ρ x := by
  have hvec : ∀ k : ℕ, (perronFrobeniusMat P ^ k) ρ = (P ^ k)ᵀ *ᵥ ρ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, perronFrobeniusMat_eq_transpose_mulVec,
        Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← pow_succ]
  rw [hvec t, Matrix.mulVec, dotProduct]
  rfl

end FiniteState

/-- Transition matrix induced on `S` by a random map `f : Ω → S → S` over `(Ω, μ)`. -/
noncomputable def transitionMatrixOfRandomMap {Ω S : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DecidableEq S] (μ : MeasureTheory.Measure Ω) (f : Ω → S → S) :
    Matrix S S ℝ :=
  Matrix.of fun x y ↦ ∑ ω, if f ω x = y then μ.real {ω} else 0

/-- Entry formula for `transitionMatrixOfRandomMap`. -/
@[simp, grind =]
lemma transitionMatrixOfRandomMap_apply {Ω S : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DecidableEq S] (μ : MeasureTheory.Measure Ω) (f : Ω → S → S) (x y : S) :
    transitionMatrixOfRandomMap μ f x y = ∑ ω, if f ω x = y then μ.real {ω} else 0 := rfl

/-- Any random map `f : Ω → S → S` on a finite probability space `(Ω, μ)` induces a Markov
transition matrix `transitionMatrixOfRandomMap μ f`. -/
theorem isTransitionMatrix_transitionMatrixOfRandomMap {Ω S : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype S] [DecidableEq S]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → S → S) :
    IsTransitionMatrix (transitionMatrixOfRandomMap μ f) where
  nonneg x y := Finset.sum_nonneg fun ω _ ↦ by
    split_ifs
    · exact MeasureTheory.measureReal_nonneg
    · exact le_rfl
  row_sum x := by
    simp only [transitionMatrixOfRandomMap_apply]
    rw [Finset.sum_comm]
    have hsum : ∀ ω : Ω, (∑ y : S, if f ω x = y then μ.real {ω} else 0) = μ.real {ω} := fun ω ↦ by
      simp
    simp_rw [hsum]
    have huniv : (∑ ω : Ω, μ.real {ω}) = μ.real Set.univ := by
      simp [MeasureTheory.sum_measureReal_singleton]
    rw [huniv, MeasureTheory.probReal_univ]

/-- Bridge between `MeasureTheory.stochasticKoopman` and `stochasticKoopmanMat` on a finite
discrete state space `S` driven by a random map `f : Ω → S → S` on a finite probability space. -/
theorem stochasticKoopman_eq_stochasticKoopmanMat {Ω S : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [TopologicalSpace S] [DiscreteTopology S]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (f : Ω → S → S)
    (φ : S →ᵇ ℝ) (x : S) :
    MeasureTheory.stochasticKoopman μ f (fun _ ↦ continuous_of_discreteTopology)
        (fun _ ↦ measurable_of_countable _) φ x =
      stochasticKoopmanMat (transitionMatrixOfRandomMap μ f) φ x := by
  rw [MeasureTheory.stochasticKoopman_apply,
    MeasureTheory.integral_fintype (hf := MeasureTheory.Integrable.of_finite),
    stochasticKoopmanMat_apply]
  simp only [transitionMatrixOfRandomMap_apply, Finset.sum_mul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hinner :
      (∑ y : S, (if f ω x = y then μ.real {ω} else 0) * φ y) = μ.real {ω} * φ (f ω x) := by
    simp
  exact hinner.symm

/-- Concrete asymmetric two-state Markov transition matrix on `Fin 2` with transition probabilities
`P 0 0 = 3/4`, `P 0 1 = 1/4`, `P 1 0 = 1/2`, `P 1 1 = 1/2`. -/
noncomputable def twoStateMarkovMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (3 / 4 : ℝ) else 1 / 4) else (1 / 2 : ℝ)

/-- Witness theorem verifying `IsTransitionMatrix twoStateMarkovMat`, its stationary distribution
`(2/3, 1/3)` under `perronFrobeniusMat`, and strict asymmetry between `stochasticKoopmanMat` and
`perronFrobeniusMat`. -/
theorem twoStateMarkovMat_witness :
    IsTransitionMatrix twoStateMarkovMat ∧
      perronFrobeniusMat twoStateMarkovMat (![(2 / 3 : ℝ), 1 / 3]) = ![(2 / 3 : ℝ), 1 / 3] ∧
      stochasticKoopmanMat twoStateMarkovMat (![(1 : ℝ), 0]) 1 ≠
        perronFrobeniusMat twoStateMarkovMat (![(1 : ℝ), 0]) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [twoStateMarkovMat]; norm_num
    · fin_cases i <;> simp [Fin.sum_univ_two, twoStateMarkovMat]; norm_num
  · ext j
    fin_cases j <;> simp [Fin.sum_univ_two, twoStateMarkovMat] <;> norm_num
  · simp [Fin.sum_univ_two, twoStateMarkovMat]

end StochasticTransfer

/-! ### 3. Observable Dictionaries, Cross-Covariances, and Regularized DMD/EDMD -/

section CrossCovarianceDMD

section SampleCov

variable {M ι : Type*} [Fintype ι] {d : ℕ}

/-- Weighted sample cross-covariance matrix `∑ i, w i • vecMulVec (Φ (x i)) (Ψ (y i))`. -/
def crossCovMat (w : ι → ℝ) (Φ Ψ : M → (Fin d → ℝ)) (x y : ι → M) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, w i • Matrix.vecMulVec (Φ (x i)) (Ψ (y i))

/-- Definitional unfolding of `crossCovMat`. -/
lemma crossCovMat_def (w : ι → ℝ) (Φ Ψ : M → (Fin d → ℝ)) (x y : ι → M) :
    crossCovMat w Φ Ψ x y = ∑ i, w i • Matrix.vecMulVec (Φ (x i)) (Ψ (y i)) := rfl

/-- Entrywise formula `(crossCovMat w Φ Ψ x y) j k = ∑ i, w i * Φ (x i) j * Ψ (y i) k`. -/
@[simp, grind =]
lemma crossCovMat_apply (w : ι → ℝ) (Φ Ψ : M → (Fin d → ℝ)) (x y : ι → M) (j k : Fin d) :
    crossCovMat w Φ Ψ x y j k = ∑ i, w i * Φ (x i) j * Ψ (y i) k := by
  simp [crossCovMat_def, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- Transposing `crossCovMat w Φ Ψ x y` swaps `(Φ, x)` and `(Ψ, y)`. -/
theorem crossCovMat_transpose (w : ι → ℝ) (Φ Ψ : M → (Fin d → ℝ)) (x y : ι → M) :
    (crossCovMat w Φ Ψ x y)ᵀ = crossCovMat w Ψ Φ y x := by
  ext j k; simp [mul_left_comm, mul_comm]

/-- The auto-covariance Gramian `C_XX := crossCovMat w Φ Φ x x` is symmetric. -/
theorem crossCovMat_self_isSymm (w : ι → ℝ) (Φ : M → (Fin d → ℝ)) (x : ι → M) :
    (crossCovMat w Φ Φ x x).IsSymm :=
  crossCovMat_transpose w Φ Φ x x

/-- Quadratic form identity `v ⬝ᵥ (crossCovMat w Φ Φ x x *ᵥ v) = ∑ i, w i * (Φ (x i) ⬝ᵥ v) ^ 2`. -/
theorem dotProduct_mulVec_crossCovMat_self (w : ι → ℝ) (Φ : M → (Fin d → ℝ)) (x : ι → M)
    (v : Fin d → ℝ) :
    v ⬝ᵥ (crossCovMat w Φ Φ x x *ᵥ v) = ∑ i, w i * (Φ (x i) ⬝ᵥ v) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, crossCovMat_apply, Finset.mul_sum, Finset.sum_mul, sq]
  conv_lhs => enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 :
      (∑ j : Fin d, ∑ k : Fin d, v j * (w i * Φ (x i) j * Φ (x i) k * v k)) =
        ∑ j : Fin d, (w i * (Φ (x i) j * v j)) * ∑ k : Fin d, Φ (x i) k * v k := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 :
      (∑ j : Fin d, w i * (Φ (x i) j * v j)) = w i * ∑ j : Fin d, Φ (x i) j * v j :=
    (Finset.mul_sum (Finset.univ : Finset (Fin d)) (fun j ↦ Φ (x i) j * v j) (w i)).symm
  rw [h1, ← Finset.sum_mul, h2]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- For nonnegative weights `w i ≥ 0`, `crossCovMat w Φ Φ x x` is positive semidefinite. -/
theorem crossCovMat_self_posSemidef {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (Φ : M → (Fin d → ℝ))
    (x : ι → M) :
    (crossCovMat w Φ Φ x x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨crossCovMat_self_isSymm w Φ x, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_crossCovMat_self]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- When `Φ (F z) = K *ᵥ Φ z`, `crossCovMat w Φ Φ (F ∘ x) x = K * crossCovMat w Φ Φ x x`. -/
theorem crossCovMat_future_past_eq_mul (w : ι → ℝ) (Φ : M → (Fin d → ℝ)) (x : ι → M) {F : M → M}
    {K : Matrix (Fin d) (Fin d) ℝ} (hlin : ∀ z, Φ (F z) = K *ᵥ Φ z) :
    crossCovMat w Φ Φ (fun i ↦ F (x i)) x = K * crossCovMat w Φ Φ x x := by
  ext j k
  simp only [crossCovMat_apply, hlin, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- When `Φ (F z) = K *ᵥ Φ z`, `crossCovMat w Φ Φ x (F ∘ x) = crossCovMat w Φ Φ x x * Kᵀ`. -/
theorem crossCovMat_past_future_eq_mul_transpose (w : ι → ℝ) (Φ : M → (Fin d → ℝ)) (x : ι → M)
    {F : M → M} {K : Matrix (Fin d) (Fin d) ℝ} (hlin : ∀ z, Φ (F z) = K *ᵥ Φ z) :
    crossCovMat w Φ Φ x (fun i ↦ F (x i)) = crossCovMat w Φ Φ x x * Kᵀ := by
  rw [← crossCovMat_transpose w Φ Φ (fun i ↦ F (x i)) x,
    crossCovMat_future_past_eq_mul w Φ x hlin, Matrix.transpose_mul, crossCovMat_self_isSymm]

end SampleCov

/-- Empirical cross-covariance matrix with uniform snapshot weights `1 / N` on `Fin N`. -/
noncomputable def empiricalCrossCovMat {M : Type*} {N d : ℕ}
    (Φ Ψ : M → (Fin d → ℝ)) (x y : Fin N → M) : Matrix (Fin d) (Fin d) ℝ :=
  crossCovMat (fun _ ↦ (N : ℝ)⁻¹) Φ Ψ x y

/-- Definitional unfolding of `empiricalCrossCovMat`. -/
lemma empiricalCrossCovMat_def {M : Type*} {N d : ℕ}
    (Φ Ψ : M → (Fin d → ℝ)) (x y : Fin N → M) :
    empiricalCrossCovMat Φ Ψ x y = crossCovMat (fun _ ↦ (N : ℝ)⁻¹) Φ Ψ x y := rfl

/-- The empirical auto-covariance matrix `empiricalCrossCovMat Φ Φ x x` is positive
semidefinite. -/
theorem empiricalCrossCovMat_self_posSemidef {M : Type*} {N d : ℕ}
    (Φ : M → (Fin d → ℝ)) (x : Fin N → M) :
    (empiricalCrossCovMat Φ Φ x x).PosSemidef :=
  crossCovMat_self_posSemidef (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg N)) Φ x

section RegularizedEst

variable {d : ℕ}

/-- Tikhonov regularization `C + ε • 1` of any positive semidefinite `C` is positive definite
for `ε > 0`. -/
theorem posDef_add_smul_one_of_posSemidef {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (C + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hC (Matrix.PosDef.one.smul hε)

/-- Tikhonov regularization `C + ε • 1` of any positive semidefinite `C` is invertible (`IsUnit`)
for `ε > 0`. -/
theorem isUnit_add_smul_one_of_posSemidef {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (C + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  (posDef_add_smul_one_of_posSemidef hC hε).isUnit

/-- Regularized DMD/EDMD finite-dimensional Koopman matrix estimator `C_XY * (C_XX + ε • 1)⁻¹`. -/
noncomputable def dmdKoopmanEst (C_XY C_XX : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  C_XY * (C_XX + ε • 1)⁻¹

/-- Definitional unfolding of `dmdKoopmanEst`. -/
lemma dmdKoopmanEst_def (C_XY C_XX : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    dmdKoopmanEst C_XY C_XX ε = C_XY * (C_XX + ε • 1)⁻¹ := rfl

/-- Regularized DMD/EDMD Perron–Frobenius matrix estimator `C_YX * (C_XX + ε • 1)⁻¹`. -/
noncomputable def dmdPerronFrobeniusEst (C_YX C_XX : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  C_YX * (C_XX + ε • 1)⁻¹

/-- Definitional unfolding of `dmdPerronFrobeniusEst`. -/
lemma dmdPerronFrobeniusEst_def (C_YX C_XX : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    dmdPerronFrobeniusEst C_YX C_XX ε = C_YX * (C_XX + ε • 1)⁻¹ := rfl

/-- Exact ridge-regularized identity `dmdKoopmanEst C_XY C_XX ε = K - ε • (K * (C_XX + ε • 1)⁻¹)`
whenever `C_XY = K * C_XX` and `IsUnit (C_XX + ε • 1)`. -/
theorem dmdKoopmanEst_eq_of_eq_mul {C_XY C_XX K : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hXY : C_XY = K * C_XX) (hunit : IsUnit (C_XX + ε • 1)) :
    dmdKoopmanEst C_XY C_XX ε = K - ε • (K * (C_XX + ε • 1)⁻¹) := by
  have hdet : IsUnit (C_XX + ε • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsplit : C_XX = (C_XX + ε • 1) - ε • 1 := by abel
  calc
    dmdKoopmanEst C_XY C_XX ε = (K * C_XX) * (C_XX + ε • 1)⁻¹ := by rw [dmdKoopmanEst_def, hXY]
    _ = K * (((C_XX + ε • 1) - ε • 1) * (C_XX + ε • 1)⁻¹) := by
      rw [Matrix.mul_assoc]; nth_rw 1 [hsplit]
    _ = K * ((C_XX + ε • 1) * (C_XX + ε • 1)⁻¹ - (ε • 1) * (C_XX + ε • 1)⁻¹) := by
      rw [Matrix.sub_mul]
    _ = K * (1 - ε • (C_XX + ε • 1)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.smul_mul, Matrix.one_mul]
    _ = K - ε • (K * (C_XX + ε • 1)⁻¹) := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]

/-- Exact unregularized recovery `dmdKoopmanEst C_XY C_XX 0 = K` when `C_XY = K * C_XX` and
`IsUnit C_XX`. -/
theorem dmdKoopmanEst_zero_eq_of_eq_mul {C_XY C_XX K : Matrix (Fin d) (Fin d) ℝ}
    (hXY : C_XY = K * C_XX) (hunit : IsUnit C_XX) :
    dmdKoopmanEst C_XY C_XX 0 = K := by
  have h := dmdKoopmanEst_eq_of_eq_mul (ε := 0) hXY (by simpa using hunit)
  simpa using h

end RegularizedEst

/-- Exact ridge-regularized estimator formula on linear-invariant observables
`Φ (F x) = K *ᵥ Φ x` with nonnegative weights `w` and `ε > 0`. -/
theorem dmdKoopmanEst_eq_of_linear_observable {M ι : Type*} [Fintype ι] {d : ℕ}
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (Φ : M → (Fin d → ℝ)) (x : ι → M) {F : M → M}
    {K : Matrix (Fin d) (Fin d) ℝ} (hlin : ∀ z, Φ (F z) = K *ᵥ Φ z) {ε : ℝ} (hε : 0 < ε) :
    let C_XX := crossCovMat w Φ Φ x x
    let C_YX := crossCovMat w Φ Φ (fun i ↦ F (x i)) x
    dmdKoopmanEst C_YX C_XX ε = K - ε • (K * (C_XX + ε • 1)⁻¹) :=
  dmdKoopmanEst_eq_of_eq_mul (crossCovMat_future_past_eq_mul w Φ x hlin)
    (isUnit_add_smul_one_of_posSemidef (crossCovMat_self_posSemidef hw Φ x) hε)

/-- Exact unregularized Koopman recovery `dmdKoopmanEst C_YX C_XX 0 = K` on linear-invariant
observables `Φ (F x) = K *ᵥ Φ x` when `IsUnit C_XX`. -/
theorem dmdKoopmanEst_zero_eq_of_linear_observable {M ι : Type*} [Fintype ι] {d : ℕ}
    (w : ι → ℝ) (Φ : M → (Fin d → ℝ)) (x : ι → M) {F : M → M}
    {K : Matrix (Fin d) (Fin d) ℝ} (hlin : ∀ z, Φ (F z) = K *ᵥ Φ z)
    (hunit : IsUnit (crossCovMat w Φ Φ x x)) :
    dmdKoopmanEst (crossCovMat w Φ Φ (fun i ↦ F (x i)) x) (crossCovMat w Φ Φ x x) 0 = K :=
  dmdKoopmanEst_zero_eq_of_eq_mul (crossCovMat_future_past_eq_mul w Φ x hlin) hunit

/-- Concrete non-diagonal `2 × 2` linear dynamics matrix `[[2, 1], [0, 3]]` on `Fin 2 → ℝ`. -/
noncomputable def finTwoShearMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (2 : ℝ) else 1) else (if j = 0 then 0 else 3)

/-- Standard basis snapshot pair `x 0 = (1, 0)`, `x 1 = (0, 1)` in `Fin 2 → ℝ`. -/
def finTwoBasisSnapshots : Fin 2 → (Fin 2 → ℝ)
  | 0 => ![1, 0]
  | 1 => ![0, 1]

/-- Concrete `Fin 2` witness demonstrating positive definiteness of `C_XX` and `C_XX + ε • 1`,
and exact recovery `dmdKoopmanEst C_YX C_XX 0 = finTwoShearMat` on `finTwoBasisSnapshots`. -/
theorem finTwoDmd_witness :
    let Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := id
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦ finTwoShearMat *ᵥ v
    let C_XX := empiricalCrossCovMat Φ Φ finTwoBasisSnapshots finTwoBasisSnapshots
    let C_YX := empiricalCrossCovMat Φ Φ (fun i ↦ F (finTwoBasisSnapshots i)) finTwoBasisSnapshots
    C_XX = ((2 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      C_XX.PosDef ∧
      IsUnit (C_XX + (1 / 2 : ℝ) • 1) ∧
      dmdKoopmanEst C_YX C_XX 0 = finTwoShearMat := by
  intro Φ F C_XX C_YX
  have hCXX : C_XX = ((2 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C_XX, empiricalCrossCovMat_def, crossCovMat_apply, finTwoBasisSnapshots,
        Fin.sum_univ_two, Φ]
  have hPosDef : C_XX.PosDef := by
    rw [hCXX]; exact Matrix.PosDef.one.smul (by norm_num)
  have hUnitReg : IsUnit (C_XX + (1 / 2 : ℝ) • 1) :=
    isUnit_add_smul_one_of_posSemidef hPosDef.posSemidef (by norm_num)
  have hRec : dmdKoopmanEst C_YX C_XX 0 = finTwoShearMat :=
    dmdKoopmanEst_zero_eq_of_linear_observable _ Φ finTwoBasisSnapshots (fun _ ↦ rfl) hPosDef.isUnit
  exact ⟨hCXX, hPosDef, hUnitReg, hRec⟩

end CrossCovarianceDMD

/-! ### 4. Frobenius Trace Kernel and Perron–Frobenius Binet–Cauchy Kernel -/

section DynamicalKernels

section TraceKernel

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Baseline Frobenius trace inner product `traceKernel A B = (Aᵀ * B).trace`. -/
def traceKernel (A B : Matrix m n ℝ) : ℝ := (Aᵀ * B).trace

/-- Definitional unfolding of `traceKernel`. -/
lemma traceKernel_def (A B : Matrix m n ℝ) : traceKernel A B = (Aᵀ * B).trace := rfl

/-- Double-sum entry expansion `traceKernel A B = ∑ i, ∑ j, A i j * B i j`. -/
theorem traceKernel_eq_sum (A B : Matrix m n ℝ) :
    traceKernel A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [traceKernel_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Symmetry `traceKernel A B = traceKernel B A`. -/
theorem traceKernel_symm (A B : Matrix m n ℝ) : traceKernel A B = traceKernel B A := by
  simp only [traceKernel_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Left additivity of `traceKernel`. -/
theorem traceKernel_add_left (A₁ A₂ B : Matrix m n ℝ) :
    traceKernel (A₁ + A₂) B = traceKernel A₁ B + traceKernel A₂ B := by
  simp [traceKernel_def, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

/-- Right additivity of `traceKernel`. -/
theorem traceKernel_add_right (A B₁ B₂ : Matrix m n ℝ) :
    traceKernel A (B₁ + B₂) = traceKernel A B₁ + traceKernel A B₂ := by
  simp [traceKernel_def, Matrix.mul_add, Matrix.trace_add]

/-- Left scalar homogeneity of `traceKernel`. -/
theorem traceKernel_smul_left (c : ℝ) (A B : Matrix m n ℝ) :
    traceKernel (c • A) B = c * traceKernel A B := by
  simp [traceKernel_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul]

/-- Right scalar homogeneity of `traceKernel`. -/
theorem traceKernel_smul_right (c : ℝ) (A B : Matrix m n ℝ) :
    traceKernel A (c • B) = c * traceKernel A B := by
  simp [traceKernel_def, Matrix.mul_smul, Matrix.trace_smul]

/-- Nonnegativity of `traceKernel A A`. -/
theorem traceKernel_self_nonneg (A : Matrix m n ℝ) : 0 ≤ traceKernel A A := by
  rw [traceKernel_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

/-- Positive definiteness characterization: `traceKernel A A = 0 ↔ A = 0`. -/
theorem traceKernel_self_eq_zero_iff (A : Matrix m n ℝ) : traceKernel A A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, traceKernel_def]⟩
  rw [traceKernel_eq_sum] at h
  have hrow : ∀ i ∈ (Finset.univ : Finset m), (∑ j : n, A i j * A i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _).mp h
  ext i j
  have hentry : A i j * A i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg _).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hentry

/-- Strict positivity `0 < traceKernel A A ↔ A ≠ 0`. -/
theorem traceKernel_self_pos_iff (A : Matrix m n ℝ) : 0 < traceKernel A A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [traceKernel_self_nonneg, traceKernel_self_eq_zero_iff]

/-- Cauchy–Schwarz inequality `(traceKernel A B) ^ 2 ≤ traceKernel A A * traceKernel B B`. -/
theorem traceKernel_sq_le (A B : Matrix m n ℝ) :
    (traceKernel A B) ^ 2 ≤ traceKernel A A * traceKernel B B := by
  have h1 : traceKernel A B = ∑ p : m × n, A p.1 p.2 * B p.1 p.2 := by
    rw [traceKernel_eq_sum, Fintype.sum_prod_type]
  have h2 : traceKernel A A = ∑ p : m × n, A p.1 p.2 ^ 2 := by
    simp only [traceKernel_eq_sum, sq, Fintype.sum_prod_type]
  have h3 : traceKernel B B = ∑ p : m × n, B p.1 p.2 ^ 2 := by
    simp only [traceKernel_eq_sum, sq, Fintype.sum_prod_type]
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : m × n ↦ A p.1 p.2)
    (fun p : m × n ↦ B p.1 p.2)

end TraceKernel

/-- Horizon-`T` trajectory cross-Gram matrix
`∑ t ∈ Finset.range T, (L₁ * P₁ ^ t * I₁)ᵀ * (L₂ * P₂ ^ t * I₂)` appearing inside the
Ishikawa–Fujii–Hashimoto–Kawahara Perron–Frobenius Binet–Cauchy kernel. -/
def pfCrossGram (T : ℕ) {n d₁ d₂ p : ℕ}
    (L₁ : Matrix (Fin p) (Fin d₁) ℝ) (P₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (I₁ : Matrix (Fin d₁) (Fin n) ℝ) (L₂ : Matrix (Fin p) (Fin d₂) ℝ)
    (P₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (I₂ : Matrix (Fin d₂) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ t ∈ Finset.range T, (L₁ * P₁ ^ t * I₁)ᵀ * (L₂ * P₂ ^ t * I₂)

/-- Definitional unfolding of `pfCrossGram`. -/
lemma pfCrossGram_def (T : ℕ) {n d₁ d₂ p : ℕ}
    (L₁ : Matrix (Fin p) (Fin d₁) ℝ) (P₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (I₁ : Matrix (Fin d₁) (Fin n) ℝ) (L₂ : Matrix (Fin p) (Fin d₂) ℝ)
    (P₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (I₂ : Matrix (Fin d₂) (Fin n) ℝ) :
    pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂ =
      ∑ t ∈ Finset.range T, (L₁ * P₁ ^ t * I₁)ᵀ * (L₂ * P₂ ^ t * I₂) := rfl

/-- Finite-dimensional Perron–Frobenius Binet–Cauchy kernel of exterior order `m` and horizon `T`:
`Tr(⋀^m ∑_{t=0}^{T-1} (L₁ P₁^t I₁)ᵀ (L₂ P₂^t I₂))`, formalized via `Matrix.compound m`. -/
noncomputable def pfBinetCauchyKernel (m T : ℕ) {n d₁ d₂ p : ℕ}
    (L₁ : Matrix (Fin p) (Fin d₁) ℝ) (P₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (I₁ : Matrix (Fin d₁) (Fin n) ℝ) (L₂ : Matrix (Fin p) (Fin d₂) ℝ)
    (P₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (I₂ : Matrix (Fin d₂) (Fin n) ℝ) : ℝ :=
  (Matrix.compound m (pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂)).trace

/-- Definitional unfolding of `pfBinetCauchyKernel`. -/
lemma pfBinetCauchyKernel_def (m T : ℕ) {n d₁ d₂ p : ℕ}
    (L₁ : Matrix (Fin p) (Fin d₁) ℝ) (P₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
    (I₁ : Matrix (Fin d₁) (Fin n) ℝ) (L₂ : Matrix (Fin p) (Fin d₂) ℝ)
    (P₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (I₂ : Matrix (Fin d₂) (Fin n) ℝ) :
    pfBinetCauchyKernel m T L₁ P₁ I₁ L₂ P₂ I₂ =
      (Matrix.compound m (pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂)).trace := rfl

section BinetCauchy

variable {n d₁ d₂ p : ℕ}
  (L₁ : Matrix (Fin p) (Fin d₁) ℝ) (P₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
  (I₁ : Matrix (Fin d₁) (Fin n) ℝ) (L₂ : Matrix (Fin p) (Fin d₂) ℝ)
  (P₂ : Matrix (Fin d₂) (Fin d₂) ℝ) (I₂ : Matrix (Fin d₂) (Fin n) ℝ)

/-- Transposing `pfCrossGram` swaps `(L₁, P₁, I₁)` and `(L₂, P₂, I₂)`. -/
theorem pfCrossGram_transpose (T : ℕ) :
    (pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂)ᵀ = pfCrossGram T L₂ P₂ I₂ L₁ P₁ I₁ := by
  simp only [pfCrossGram_def, Matrix.transpose_sum, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Principal-minor expansion of `pfBinetCauchyKernel` as the sum of all `m × m` principal minors
of `pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂`. -/
theorem pfBinetCauchyKernel_eq_sum_principalMinor (m T : ℕ) :
    pfBinetCauchyKernel m T L₁ P₁ I₁ L₂ P₂ I₂ =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂).principalMinor s :=
  Matrix.trace_compound_eq_sum_principalMinor m _

/-- Symmetry of `pfBinetCauchyKernel` under swapping `(L₁, P₁, I₁)` and `(L₂, P₂, I₂)`. -/
theorem pfBinetCauchyKernel_symm (m T : ℕ) :
    pfBinetCauchyKernel m T L₁ P₁ I₁ L₂ P₂ I₂ =
      pfBinetCauchyKernel m T L₂ P₂ I₂ L₁ P₁ I₁ := by
  rw [pfBinetCauchyKernel_def, pfBinetCauchyKernel_def, ← pfCrossGram_transpose,
    Matrix.compound_transpose, Matrix.trace_transpose]

/-- Order-`0` normalization `pfBinetCauchyKernel 0 T L₁ P₁ I₁ L₂ P₂ I₂ = 1`. -/
theorem pfBinetCauchyKernel_zero_order (T : ℕ) :
    pfBinetCauchyKernel 0 T L₁ P₁ I₁ L₂ P₂ I₂ = 1 := by
  rw [pfBinetCauchyKernel_eq_sum_principalMinor, Finset.powersetCard_zero, Finset.sum_singleton]
  simp [Matrix.principalMinor_def]

/-- Order-`1` reduction of `pfBinetCauchyKernel` to the cumulative Frobenius trace kernel. -/
theorem pfBinetCauchyKernel_one_order (T : ℕ) :
    pfBinetCauchyKernel 1 T L₁ P₁ I₁ L₂ P₂ I₂ =
      ∑ t ∈ Finset.range T, traceKernel (L₁ * P₁ ^ t * I₁) (L₂ * P₂ ^ t * I₂) := by
  have hsing : ∀ x : Fin n,
      (pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂).principalMinor ({x} : Finset (Fin n)) =
        pfCrossGram T L₁ P₁ I₁ L₂ P₂ I₂ x x := fun x ↦ by
    rw [Matrix.principalMinor_def, Matrix.det_unique]
    have hdef : (default : ({x} : Finset (Fin n))) = ⟨x, Finset.mem_singleton_self x⟩ :=
      Subsingleton.elim _ _
    simp [hdef]
  rw [pfBinetCauchyKernel_eq_sum_principalMinor, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, hsing]
  simp only [pfCrossGram_def, traceKernel_def, Matrix.trace, Matrix.diag, Matrix.sum_apply]
  rw [Finset.sum_comm]

end BinetCauchy

/-- Nonnegativity of the diagonal self-kernel `pfBinetCauchyKernel m T L P I L P I ≥ 0`. -/
theorem pfBinetCauchyKernel_self_nonneg (m T : ℕ) {n d p : ℕ}
    (L : Matrix (Fin p) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ)
    (I : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ pfBinetCauchyKernel m T L P I L P I := by
  rw [pfBinetCauchyKernel_eq_sum_principalMinor]
  have hpsd : (pfCrossGram T L P I L P I).PosSemidef := by
    rw [pfCrossGram_def]
    refine Matrix.posSemidef_sum (Finset.range T) fun t _ ↦ ?_
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (L * P ^ t * I)
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [Matrix.principalMinor_def]
  exact (hpsd.submatrix (Subtype.val : s → Fin n)).det_nonneg

/-- Concrete `Fin 2` witness evaluating `pfBinetCauchyKernel` at order `m = 2`, horizon `T = 2`
for `P = finTwoShearMat` with identity embeddings `L = 1`, `I = 1`, yielding `51`. -/
theorem finTwoBinetCauchy_witness :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    pfBinetCauchyKernel 2 2 I₂ finTwoShearMat I₂ I₂ finTwoShearMat I₂ = 51 := by
  intro I₂
  rw [pfBinetCauchyKernel_eq_sum_principalMinor]
  have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
    simpa using (Finset.powersetCard_self (Finset.univ : Finset (Fin 2)))
  let e : (Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [hpow, Finset.sum_singleton, Matrix.principalMinor_def]
  change ((pfCrossGram 2 I₂ finTwoShearMat I₂ I₂ finTwoShearMat I₂).submatrix e e).det = 51
  rw [Matrix.det_submatrix_equiv_self e]
  have hgram : pfCrossGram 2 I₂ finTwoShearMat I₂ I₂ finTwoShearMat I₂ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (5 : ℝ) else 2) else (if j = 0 then 2 else 11) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pfCrossGram_def, Finset.sum_range_succ, finTwoShearMat, I₂, Matrix.mul_apply,
        Function.swap, Fin.sum_univ_two] <;> norm_num
  rw [hgram, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  norm_num

end DynamicalKernels

end Papers.arxiv_2006_03795
