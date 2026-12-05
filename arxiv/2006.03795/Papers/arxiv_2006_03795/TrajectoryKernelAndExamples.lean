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

public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2006_03795.KernelPseudoMetric
public import Papers.arxiv_2006_03795.TransferOperators

import PaperLib.LinearAlgebra.Determinant.Compound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trajectory Kernels (Formulation 2) and Dynamical System Numerical Examples

This module formalizes Section IV.F Formulation 2 and Section V of Srinivasan and Takeishi
(*An MCMC Method for Uncertainty Set Generation via Operator-Theoretic Metrics*,
`arXiv:2006.03795v1`) under standard Lean axioms:

1. **Trajectory kernel Formulation 2 (`paperTrajKernel2` counterexample & `bcTrajKernel`)**:
   - The literal $m = 2$ trajectory kernel `paperTrajKernel2` summing $2 \times 2$ determinants
     $\det \begin{bmatrix} k(x_i, x_j) & k(x_i, x_{0,j}) \\
     k(x_{0,i}, x_j) & k(x_{0,i}, x_{0,j}) \end{bmatrix}$
     over all ordered pairs $(i, j) \in \{1, \dots, T\}^2$ (`paperTrajKernel2_eq_sum_det`), its
     symmetry `paperTrajKernel2_symm`, its identical vanishing on the diagonal
     `paperTrajKernel2_self_eq_zero`, and the concrete $T = 1, d = 2$ counterexample
     `paperTrajKernel2_counterexample` showing violation of Cauchy–Schwarz and vanishing
     cosine-similarity denominator.
   - The repaired discounted Binet–Cauchy trajectory kernel `bcTrajKernel` built as the compound
     trace of the discounted trajectory Gram matrix `bcTrajGram`, its principal-minor expansion
     `bcTrajKernel_eq_sum_principalMinor`, its $m = 2, \lambda = 0$ expansion over unordered pairs
     `bcTrajKernel_two_zero_eq_sum_det`, symmetry `bcTrajKernel_symm`, self-nonnegativity
     `bcTrajKernel_self_nonneg`, and Cauchy–Schwarz inequality `bcTrajKernel_sq_le` for feature-map
     kernels.
2. **Two-dimensional LTI systems**:
   - Exact matrix-exponential discretization `ltiDiscretize`, trace–determinant regime predicates
     (`IsCenter2D`, `IsSpiralSink2D`, `IsSpiralSource2D`, `IsSaddle2D`), the center oscillator
     `centerMat2D` and damped perturbation `spiralMat2D`, closed-form exponential discretization
     `ltiDiscretize_centerMat2D_eq_rot` and `ltiDiscretize_spiralMat2D_eq_exp_smul_center`, and
     convergence `tendsto_kernelPseudoMetric_traceKernel_spiralMat2D` showing that the baseline
     Frobenius trace kernel fails to separate structurally unstable centers from spiral sinks and
     sources.
3. **Unforced Duffing oscillator**:
   - The damped double-well vector field `duffingField` and mechanical energy `duffingEnergy`,
     equilibrium classification `duffingField_eq_zero_iff`, global energy lower bound
     `neg_quarter_le_duffingEnergy` attained precisely at the two stable wells $(\pm 1, 0)$
     (`duffingEnergy_eq_neg_quarter_iff`), and exact Lyapunov energy dissipation
     `hasDerivAt_duffingEnergy` along trajectories.

## Main declarations

* Trajectory kernels: `paperTrajKernel2`, `paperTrajKernel2_eq_sum_det`, `paperTrajKernel2_symm`,
  `paperTrajKernel2_self_eq_zero`, `paperTrajKernel2_counterexample`, `bcTrajGram`, `bcTrajKernel`,
  `bcTrajKernel_eq_sum_principalMinor`, `bcTrajKernel_two_zero_eq_sum_det`, `bcTrajKernel_symm`,
  `bcTrajKernel_self_nonneg`, `bcTrajKernel_sq_le`.
* 2D LTI systems: `ltiDiscretize`, `IsCenter2D`, `IsSpiralSink2D`, `IsSpiralSource2D`,
  `IsSaddle2D`, `centerMat2D`, `spiralMat2D`, `isCenter2D_centerMat2D`,
  `isSpiralSink2D_spiralMat2D`, `isSpiralSource2D_spiralMat2D`,
  `ltiDiscretize_spiralMat2D_eq_exp_smul_center`, `ltiDiscretize_centerMat2D_eq_rot`,
  `tendsto_kernelPseudoMetric_traceKernel_spiralMat2D`.
* Duffing oscillator: `duffingField`, `duffingEnergy`, `duffingField_eq_zero_iff`,
  `duffingEnergy_add_quarter_eq`, `neg_quarter_le_duffingEnergy`,
  `duffingEnergy_eq_neg_quarter_iff`, `hasDerivAt_duffingEnergy`.

## Source correspondence

* `root.tex` (`arXiv:2006.03795v1`):
  - Section IV.F Formulation 2 (lines 363–379): `paperTrajKernel2` through `bcTrajKernel_sq_le`.
  - Section V.A (Eq. (11), lines 457–480): `ltiDiscretize` through
    `tendsto_kernelPseudoMetric_traceKernel_spiralMat2D`.
  - Section V.B (Eq. (12), lines 482–528): `duffingField` through `hasDerivAt_duffingEnergy`.

## Formalization notes

* Section IV.F Formulation 2 (`arXiv:2006.03795v1`, `root.tex` lines 371–374): the displayed
  $m = 2$ trajectory kernel formula sums $\det \begin{bmatrix} k(x_i, x_j) & k(x_i, x_{0,j}) \\
  k(x_{0,i}, x_j) & k(x_{0,i}, x_{0,j}) \end{bmatrix}$ over all $i, j \in [1, T]$, which vanishes
  identically whenever $X = X_0$ (`paperTrajKernel2_self_eq_zero`) and fails Cauchy–Schwarz
  (`paperTrajKernel2_counterexample`). The Binet–Cauchy trajectory kernel `bcTrajKernel` provides
  the corresponding order-$m$ compound trace of the cross-time Gram matrix `bcTrajGram`. See
  `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2006_03795

/-! ### 1. Trajectory Kernel Formulation 2 and Binet–Cauchy Repair -/

section TrajectoryKernel

/-- Literal $m = 2$ trajectory kernel summing $k(x_i, x_j) k(x_{0,i}, x_{0,j}) -
k(x_i, x_{0,j}) k(x_{0,i}, x_j)$ over all ordered pairs $(i, j)$ of time indices. -/
def paperTrajKernel2 {T d : ℕ} (k : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (X X₀ : Fin T → (Fin d → ℝ)) : ℝ :=
  ∑ i : Fin T, ∑ j : Fin T,
    (k (X i) (X j) * k (X₀ i) (X₀ j) - k (X i) (X₀ j) * k (X₀ i) (X j))

/-- Definitional unfolding of `paperTrajKernel2`. -/
theorem paperTrajKernel2_def {T d : ℕ} (k : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (X X₀ : Fin T → (Fin d → ℝ)) :
    paperTrajKernel2 k X X₀ =
      ∑ i : Fin T, ∑ j : Fin T,
        (k (X i) (X j) * k (X₀ i) (X₀ j) - k (X i) (X₀ j) * k (X₀ i) (X j)) :=
  rfl

/-- Each summand of `paperTrajKernel2` is the $2 \times 2$ determinant
$\det \begin{bmatrix} k(x_i, x_j) & k(x_i, x_{0,j}) \\
k(x_{0,i}, x_j) & k(x_{0,i}, x_{0,j}) \end{bmatrix}$. -/
theorem paperTrajKernel2_eq_sum_det {T d : ℕ} (k : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (X X₀ : Fin T → (Fin d → ℝ)) :
    paperTrajKernel2 k X X₀ =
      ∑ i : Fin T, ∑ j : Fin T,
        (Matrix.of fun r c : Fin 2 ↦
          if r = 0 then (if c = 0 then k (X i) (X j) else k (X i) (X₀ j))
          else (if c = 0 then k (X₀ i) (X j) else k (X₀ i) (X₀ j))).det := by
  rw [paperTrajKernel2_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.det_fin_two]
  simp

/-- Symmetry of `paperTrajKernel2` when the state kernel `k` is symmetric. -/
theorem paperTrajKernel2_symm {T d : ℕ} {k : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hk : ∀ x y, k x y = k y x) (X X₀ : Fin T → (Fin d → ℝ)) :
    paperTrajKernel2 k X X₀ = paperTrajKernel2 k X₀ X := by
  rw [paperTrajKernel2_def, paperTrajKernel2_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hk (X₀ j) (X₀ i), hk (X j) (X i), hk (X₀ j) (X i), hk (X j) (X₀ i)]
  ring

/-- Identical self-vanishing `paperTrajKernel2 k X X = 0` for every trajectory `X`. -/
theorem paperTrajKernel2_self_eq_zero {T d : ℕ} (k : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (X : Fin T → (Fin d → ℝ)) :
    paperTrajKernel2 k X X = 0 := by
  simp [paperTrajKernel2_def]

/-- Concrete $T = 1, d = 2$ counterexample with the Euclidean dot product and orthogonal states
`X 0 = ![1, 0]`, `X₀ 0 = ![0, 1]`: `paperTrajKernel2 k X X₀ = 1` while both self-kernels vanish,
violating Cauchy–Schwarz and producing a vanishing cosine-similarity denominator `0 * 0 = 0`. -/
theorem paperTrajKernel2_counterexample :
    let k : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x y ↦ ∑ r : Fin 2, x r * y r
    let X : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
    let X₀ : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![0, 1]
    paperTrajKernel2 k X X₀ = 1 ∧
      paperTrajKernel2 k X X = 0 ∧
      paperTrajKernel2 k X₀ X₀ = 0 ∧
      paperTrajKernel2 k X X * paperTrajKernel2 k X₀ X₀ < (paperTrajKernel2 k X X₀) ^ 2 ∧
      kernelPseudoMetric (paperTrajKernel2 k) X X₀ = 1 := by
  intro k X X₀
  have hXX₀ : paperTrajKernel2 k X X₀ = 1 := by
    simp [paperTrajKernel2_def, k, X, X₀]
  have hXX : paperTrajKernel2 k X X = 0 := paperTrajKernel2_self_eq_zero k X
  have hX₀X₀ : paperTrajKernel2 k X₀ X₀ = 0 := paperTrajKernel2_self_eq_zero k X₀
  refine ⟨hXX₀, hXX, hX₀X₀, ?_, ?_⟩
  · rw [hXX, hX₀X₀, hXX₀]
    norm_num
  · rw [kernelPseudoMetric_def, hXX, hX₀X₀, hXX₀]
    norm_num

/-- Discounted cross-time trajectory Gram matrix
$G^{T, \lambda}_{ij}(X, X_0) = e^{-\lambda (i + j) / 2} k(X_i, X_{0,j})$. -/
noncomputable def bcTrajGram {α : Type*} (T : ℕ) (lambda : ℝ) (k : α → α → ℝ)
    (X X₀ : Fin T → α) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j : Fin T ↦ Real.exp (-lambda * ((i : ℝ) + (j : ℝ)) / 2) * k (X i) (X₀ j)

/-- Definitional unfolding of `bcTrajGram`. -/
theorem bcTrajGram_def {α : Type*} (T : ℕ) (lambda : ℝ) (k : α → α → ℝ)
    (X X₀ : Fin T → α) :
    bcTrajGram T lambda k X X₀ =
      Matrix.of fun i j : Fin T ↦ Real.exp (-lambda * ((i : ℝ) + (j : ℝ)) / 2) * k (X i) (X₀ j) :=
  rfl

/-- Entrywise evaluation of `bcTrajGram`. -/
@[simp, grind =]
theorem bcTrajGram_apply {α : Type*} (T : ℕ) (lambda : ℝ) (k : α → α → ℝ)
    (X X₀ : Fin T → α) (i j : Fin T) :
    bcTrajGram T lambda k X X₀ i j =
      Real.exp (-lambda * ((i : ℝ) + (j : ℝ)) / 2) * k (X i) (X₀ j) :=
  rfl

/-- Repaired order-$m$ discounted Binet–Cauchy trajectory kernel
$\mathrm{Tr}(\bigwedge^m G^{T, \lambda}(X, X_0))$. -/
noncomputable def bcTrajKernel {α : Type*} (m : ℕ) {T : ℕ} (lambda : ℝ) (k : α → α → ℝ)
    (X X₀ : Fin T → α) : ℝ :=
  (Matrix.compound m (bcTrajGram T lambda k X X₀)).trace

/-- Definitional unfolding of `bcTrajKernel`. -/
theorem bcTrajKernel_def {α : Type*} (m : ℕ) {T : ℕ} (lambda : ℝ) (k : α → α → ℝ)
    (X X₀ : Fin T → α) :
    bcTrajKernel m lambda k X X₀ = (Matrix.compound m (bcTrajGram T lambda k X X₀)).trace :=
  rfl

/-- Principal-minor expansion of `bcTrajKernel` as the sum of all $m \times m$ principal minors
of the trajectory Gram matrix `bcTrajGram`. -/
theorem bcTrajKernel_eq_sum_principalMinor {α : Type*} (m : ℕ) {T : ℕ} (lambda : ℝ)
    (k : α → α → ℝ) (X X₀ : Fin T → α) :
    bcTrajKernel m lambda k X X₀ =
      ∑ I ∈ (Finset.univ : Finset (Fin T)).powersetCard m,
        (bcTrajGram T lambda k X X₀).principalMinor I :=
  Matrix.trace_compound_eq_sum_principalMinor m (bcTrajGram T lambda k X X₀)

private lemma principalMinor_pair_of_lt {R : Type*} [CommRing R] {T : ℕ}
    (A : Matrix (Fin T) (Fin T) R) {i j : Fin T} (hij : i < j) :
    A.principalMinor ({i, j} : Finset (Fin T)) = A i i * A j j - A i j * A j i := by
  let s : Finset (Fin T) := {i, j}
  let e : Fin 2 ≃ s :=
    { toFun := fun a ↦
        if a = 0 then ⟨i, Finset.mem_insert_self i {j}⟩
        else ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
      invFun := fun x ↦ if (x : Fin T) = i then 0 else 1
      left_inv := fun a ↦ by
        fin_cases a
        · simp
        · simp [hij.ne']
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp
        · rcases Finset.mem_singleton.mp hx' with rfl
          simp [hij.ne'] }
  rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e]
  change (A.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)).det = A i i * A j j - A i j * A j i
  rw [Matrix.det_fin_two]
  simp [e]

/-- For $m = 2$ and $\lambda = 0$, `bcTrajKernel` equals the sum of $2 \times 2$ principal minors
$k(x_i, x_{0,i}) k(x_j, x_{0,j}) - k(x_i, x_{0,j}) k(x_j, x_{0,i})$ over all size-$2$ subsets
$\{i, j\}$ (indexed by increasing pairs $i < j$). -/
theorem bcTrajKernel_two_zero_eq_sum_det {α : Type*} {T : ℕ} (k : α → α → ℝ)
    (X X₀ : Fin T → α) :
    bcTrajKernel 2 0 k X X₀ =
      ∑ p ∈ (Finset.univ : Finset (Fin T × Fin T)).filter (fun p ↦ p.1 < p.2),
        (k (X p.1) (X₀ p.1) * k (X p.2) (X₀ p.2) - k (X p.1) (X₀ p.2) * k (X p.2) (X₀ p.1)) := by
  rw [bcTrajKernel_eq_sum_principalMinor]
  symm
  refine Finset.sum_bij
    (fun (p : Fin T × Fin T) _ ↦ ({p.1, p.2} : Finset (Fin T)))
    (fun p hp ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩)
    (fun p hp q hq hpq ↦ ?_)
    (fun I hI ↦ ?_)
    (fun p hp ↦ ?_)
  · have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin T)) := hpq ▸ Finset.mem_insert_self p.1 {p.2}
    have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin T)) :=
      hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
    · exact False.elim (hp_lt.ne (h1.trans h2.symm))
    · exact Prod.ext h1 h2
    · exact False.elim (lt_asymm hp_lt (h1 ▸ h2 ▸ hq_lt))
    · exact False.elim (hp_lt.ne (h1.trans h2.symm))
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hI).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  · rw [principalMinor_pair_of_lt _ (Finset.mem_filter.mp hp).2]
    simp [bcTrajGram_apply]

/-- Symmetry of `bcTrajKernel` when the state kernel `k` is symmetric. -/
theorem bcTrajKernel_symm {α : Type*} (m : ℕ) {T : ℕ} (lambda : ℝ) {k : α → α → ℝ}
    (hk : ∀ a b, k a b = k b a) (X X₀ : Fin T → α) :
    bcTrajKernel m lambda k X X₀ = bcTrajKernel m lambda k X₀ X := by
  have htr : (bcTrajGram T lambda k X X₀)ᵀ = bcTrajGram T lambda k X₀ X := by
    ext i j
    simp only [Matrix.transpose_apply, bcTrajGram_apply, hk (X j) (X₀ i), add_comm]
  rw [bcTrajKernel_def, bcTrajKernel_def, ← Matrix.trace_transpose, ← Matrix.compound_transpose,
    htr]

private noncomputable def trajFeatureMat {α ι : Type*} [Fintype ι] (T : ℕ) (lambda : ℝ)
    (Φ : α → ι → ℝ) (X : Fin T → α) : Matrix (Fin T) (Fin (Fintype.card ι)) ℝ :=
  Matrix.of fun (i : Fin T) (c : Fin (Fintype.card ι)) ↦
    Real.exp (-lambda * (i : ℝ) / 2) * Φ (X i) ((Fintype.equivFin ι).symm c)

private lemma bcTrajGram_featureKernel_eq_mul_transpose {α ι : Type*} [Fintype ι]
    (T : ℕ) (lambda : ℝ) (Φ : α → ι → ℝ) (X X₀ : Fin T → α) :
    bcTrajGram T lambda (featureKernel Φ) X X₀ =
      trajFeatureMat T lambda Φ X * (trajFeatureMat T lambda Φ X₀)ᵀ := by
  ext i j
  rw [bcTrajGram_apply, featureKernel_apply, Matrix.mul_apply, Finset.mul_sum,
    ← (Fintype.equivFin ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [trajFeatureMat, Matrix.of_apply, Matrix.transpose_apply]
  have hexp : Real.exp (-lambda * ((i : ℝ) + (j : ℝ)) / 2) =
      Real.exp (-lambda * (i : ℝ) / 2) * Real.exp (-lambda * (j : ℝ) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private lemma bcTrajKernel_featureKernel_eq_sum_compound_mul {α ι : Type*} [Fintype ι]
    (m : ℕ) {T : ℕ} (lambda : ℝ) (Φ : α → ι → ℝ) (X X₀ : Fin T → α) :
    bcTrajKernel m lambda (featureKernel Φ) X X₀ =
      ∑ r : Fin (T.choose m), ∑ c : Fin ((Fintype.card ι).choose m),
        Matrix.compound m (trajFeatureMat T lambda Φ X) r c *
          Matrix.compound m (trajFeatureMat T lambda Φ X₀) r c := by
  rw [bcTrajKernel_def, bcTrajGram_featureKernel_eq_mul_transpose, Matrix.compound_mul,
    Matrix.compound_transpose, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Nonnegativity $0 \le k^{m, T, \lambda}(X, X)$ of the Binet–Cauchy trajectory self-kernel for any
finite-dimensional feature-map kernel $k_\Phi$. -/
theorem bcTrajKernel_self_nonneg {α ι : Type*} [Fintype ι]
    (m : ℕ) {T : ℕ} (lambda : ℝ) (Φ : α → ι → ℝ) (X : Fin T → α) :
    0 ≤ bcTrajKernel m lambda (featureKernel Φ) X X := by
  rw [bcTrajKernel_featureKernel_eq_sum_compound_mul]
  exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦ mul_self_nonneg _

private lemma sum_compound_mul_eq_prod {m T d : ℕ} (A B : Matrix (Fin T) (Fin d) ℝ) :
    (∑ r : Fin (T.choose m), ∑ c : Fin (d.choose m),
      Matrix.compound m A r c * Matrix.compound m B r c) =
    ∑ p : Fin (T.choose m) × Fin (d.choose m),
      Matrix.compound m A p.1 p.2 * Matrix.compound m B p.1 p.2 :=
  (Fintype.sum_prod_type fun p : Fin (T.choose m) × Fin (d.choose m) ↦
    Matrix.compound m A p.1 p.2 * Matrix.compound m B p.1 p.2).symm

/-- Cauchy–Schwarz inequality
$k^{m, T, \lambda}(X, X_0)^2 \le k^{m, T, \lambda}(X, X)\,k^{m, T, \lambda}(X_0, X_0)$
for the Binet–Cauchy trajectory kernel induced by any finite-dimensional feature map $\Phi$. -/
theorem bcTrajKernel_sq_le {α ι : Type*} [Fintype ι]
    (m : ℕ) {T : ℕ} (lambda : ℝ) (Φ : α → ι → ℝ) (X X₀ : Fin T → α) :
    bcTrajKernel m lambda (featureKernel Φ) X X₀ ^ 2 ≤
      bcTrajKernel m lambda (featureKernel Φ) X X *
        bcTrajKernel m lambda (featureKernel Φ) X₀ X₀ := by
  rw [bcTrajKernel_featureKernel_eq_sum_compound_mul,
    bcTrajKernel_featureKernel_eq_sum_compound_mul,
    bcTrajKernel_featureKernel_eq_sum_compound_mul,
    sum_compound_mul_eq_prod, sum_compound_mul_eq_prod, sum_compound_mul_eq_prod]
  simp_rw [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin (T.choose m) × Fin ((Fintype.card ι).choose m) ↦
      Matrix.compound m (trajFeatureMat T lambda Φ X) p.1 p.2)
    (fun p : Fin (T.choose m) × Fin ((Fintype.card ι).choose m) ↦
      Matrix.compound m (trajFeatureMat T lambda Φ X₀) p.1 p.2)

end TrajectoryKernel

/-! ### 2. Two-Dimensional LTI Systems and Structural Instability -/

section LTI2D

/-- Trace–determinant classification predicate for a $2 \times 2$ center ($\mathrm{tr}\,A = 0$
and $\det A > 0$). -/
def IsCenter2D (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A.trace = 0 ∧ 0 < A.det

/-- Trace–determinant classification predicate for a $2 \times 2$ spiral sink
($\mathrm{tr}\,A < 0$ and $(\mathrm{tr}\,A)^2 - 4 \det A < 0$). -/
def IsSpiralSink2D (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A.trace < 0 ∧ A.trace ^ 2 - 4 * A.det < 0

/-- Trace–determinant classification predicate for a $2 \times 2$ spiral source
($\mathrm{tr}\,A > 0$ and $(\mathrm{tr}\,A)^2 - 4 \det A < 0$). -/
def IsSpiralSource2D (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < A.trace ∧ A.trace ^ 2 - 4 * A.det < 0

/-- Trace–determinant classification predicate for a $2 \times 2$ saddle ($\det A < 0$). -/
def IsSaddle2D (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A.det < 0

/-- Undamped harmonic oscillator matrix $\begin{pmatrix} 0 & -\omega \\ \omega & 0 \end{pmatrix}$
with angular frequency $\omega$. -/
def centerMat2D (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, -ω], ![ω, 0]]

/-- Damped/undamped spiral perturbation matrix
$\begin{pmatrix} -\varepsilon & -\omega \\ \omega & -\varepsilon \end{pmatrix}$. -/
def spiralMat2D (ε ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-ε, -ω], ![ω, -ε]]

private lemma trace_spiralMat2D (ε ω : ℝ) : (spiralMat2D ε ω).trace = -2 * ε := by
  simp only [spiralMat2D, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma det_spiralMat2D (ε ω : ℝ) : (spiralMat2D ε ω).det = ε ^ 2 + ω ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [spiralMat2D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- `centerMat2D ω` is a center for every nonzero frequency $\omega \ne 0$. -/
theorem isCenter2D_centerMat2D {ω : ℝ} (hω : ω ≠ 0) : IsCenter2D (centerMat2D ω) := by
  refine ⟨?_, ?_⟩
  · simp [centerMat2D, Matrix.trace, Matrix.diag]
  · rw [Matrix.det_fin_two]
    simp only [centerMat2D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hpos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    linarith

/-- `spiralMat2D ε ω` is a spiral sink whenever $0 < \varepsilon$ and $\omega \ne 0$. -/
theorem isSpiralSink2D_spiralMat2D {ε ω : ℝ} (hε : 0 < ε) (hω : ω ≠ 0) :
    IsSpiralSink2D (spiralMat2D ε ω) := by
  refine ⟨by rw [trace_spiralMat2D]; linarith, ?_⟩
  rw [trace_spiralMat2D, det_spiralMat2D]
  have hpos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  nlinarith

/-- `spiralMat2D ε ω` is a spiral source whenever $\varepsilon < 0$ and $\omega \ne 0$. -/
theorem isSpiralSource2D_spiralMat2D {ε ω : ℝ} (hε : ε < 0) (hω : ω ≠ 0) :
    IsSpiralSource2D (spiralMat2D ε ω) := by
  refine ⟨by rw [trace_spiralMat2D]; linarith, ?_⟩
  rw [trace_spiralMat2D, det_spiralMat2D]
  have hpos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  nlinarith

private noncomputable def rotMat2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

private lemma spiralMat2D_eq_neg_smul_one_add_center (ε ω : ℝ) :
    spiralMat2D ε ω = (-ε) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + centerMat2D ω := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [spiralMat2D, centerMat2D]

private lemma dt_smul_centerMat2D (dt ω : ℝ) :
    dt • centerMat2D ω = (ω * dt) • centerMat2D 1 := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [centerMat2D] <;> ring

private lemma hasDerivAt_rotMat2D_entry (i j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rotMat2D s i j) ((centerMat2D 1 * rotMat2D t) i j) t := by
  have hentry : (centerMat2D 1 * rotMat2D t) i j =
      ![![-Real.sin t, -Real.cos t], ![Real.cos t, -Real.sin t]] i j := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [centerMat2D, rotMat2D, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
  rw [hentry]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact Real.hasDerivAt_cos t
  · convert (Real.hasDerivAt_sin t).neg using 1
    ext s
    simp [rotMat2D]
  · exact Real.hasDerivAt_sin t
  · exact Real.hasDerivAt_cos t

private lemma exp_entry_deriv_cancel (E : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (i j : Fin 2) :
    ((E * (-centerMat2D 1)) i 0 * rotMat2D t 0 j +
      E i 0 * (centerMat2D 1 * rotMat2D t) 0 j) +
    ((E * (-centerMat2D 1)) i 1 * rotMat2D t 1 j +
      E i 1 * (centerMat2D 1 * rotMat2D t) 1 j) = 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;>
    simp [centerMat2D, rotMat2D, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]

section LTI2DExp

attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
open scoped Matrix.Norms.Frobenius

/-- Exact matrix-exponential time discretization $A_d = e^{A \Delta t}$ of a $2 \times 2$ linear
time-invariant system $\dot{x} = A x$. -/
noncomputable def ltiDiscretize (dt : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (dt • A)

/-- Definitional unfolding of `ltiDiscretize`. -/
theorem ltiDiscretize_def (dt : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ltiDiscretize dt A = NormedSpace.exp (dt • A) :=
  rfl

/-- Discretization of `spiralMat2D ε ω` factors as $e^{-\varepsilon \Delta t}$ times the
discretization of `centerMat2D ω`. -/
theorem ltiDiscretize_spiralMat2D_eq_exp_smul_center (dt ε ω : ℝ) :
    ltiDiscretize dt (spiralMat2D ε ω) = Real.exp (-ε * dt) • ltiDiscretize dt (centerMat2D ω) := by
  have hsmul : dt • spiralMat2D ε ω =
      (-ε * dt) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + dt • centerMat2D ω := by
    rw [spiralMat2D_eq_neg_smul_one_add_center, smul_add, smul_smul]
    congr 2
    ring
  have hcomm :
      Commute ((-ε * dt) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (dt • centerMat2D ω) :=
    (Commute.one_left _).smul_left _
  have hexp_add :
      NormedSpace.exp ((-ε * dt) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + dt • centerMat2D ω) =
        NormedSpace.exp ((-ε * dt) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          NormedSpace.exp (dt • centerMat2D ω) :=
    NormedSpace.exp_add_of_commute hcomm
  have hexp_alg :
      NormedSpace.exp (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (-ε * dt)) =
        algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (NormedSpace.exp (-ε * dt)) :=
    (NormedSpace.algebraMap_exp_comm (-ε * dt)).symm
  have hexp_scalar :
      NormedSpace.exp ((-ε * dt) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        Real.exp (-ε * dt) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have halg : (-ε * dt) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (-ε * dt) := by
      rw [Algebra.algebraMap_eq_smul_one]
    rw [halg, hexp_alg, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
  rw [ltiDiscretize_def, ltiDiscretize_def, hsmul, hexp_add, hexp_scalar, smul_mul_assoc, one_mul]

private noncomputable def frobEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i j)

private lemma exp_smul_centerMat2D_one_eq_rotMat2D (θ : ℝ) :
    NormedSpace.exp (θ • centerMat2D 1) = rotMat2D θ := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := centerMat2D 1
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ NormedSpace.exp (t • (-J)) * rotMat2D t
  have hentry_exp : ∀ (i j : Fin 2) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-J)) i j)
        ((NormedSpace.exp (t • (-J)) * (-J)) i j) t := fun i j t ↦
    (frobEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (-J) t)
  have hderiv : ∀ (i j : Fin 2) (t : ℝ), HasDerivAt (fun s : ℝ ↦ g s i j) 0 t := by
    intro i j t
    have h0 := (hentry_exp i 0 t).mul (hasDerivAt_rotMat2D_entry 0 j t)
    have h1 := (hentry_exp i 1 t).mul (hasDerivAt_rotMat2D_entry 1 j t)
    convert h0.add h1 using 1
    · ext s
      simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    · exact (exp_entry_deriv_cancel (NormedSpace.exp (t • (-J))) t i j).symm
  have hconst : g θ = g 0 := by
    ext i j
    exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv i j t).differentiableAt)
      (fun t ↦ (hderiv i j t).deriv) θ 0
  have hg0 : g 0 = 1 := by
    have hrot0 : rotMat2D 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotMat2D]
    simp [g, hrot0]
  have hgθ : NormedSpace.exp (θ • (-J)) * rotMat2D θ = 1 := hconst.trans hg0
  have hcomm : Commute (θ • J) (θ • (-J)) :=
    ((Commute.refl J).neg_right.smul_left θ).smul_right θ
  have hexp_add : NormedSpace.exp (θ • J + θ • (-J)) =
      NormedSpace.exp (θ • J) * NormedSpace.exp (θ • (-J)) :=
    NormedSpace.exp_add_of_commute hcomm
  have hexp0 : NormedSpace.exp (θ • J + θ • (-J)) = 1 := by
    rw [← smul_add, add_neg_cancel, smul_zero, NormedSpace.exp_zero]
  have hinv : NormedSpace.exp (θ • J) * NormedSpace.exp (θ • (-J)) = 1 :=
    hexp_add.symm.trans hexp0
  calc
    NormedSpace.exp (θ • J) = NormedSpace.exp (θ • J) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (θ • J) * (NormedSpace.exp (θ • (-J)) * rotMat2D θ) := by rw [hgθ]
    _ = (NormedSpace.exp (θ • J) * NormedSpace.exp (θ • (-J))) * rotMat2D θ := by
          rw [mul_assoc]
    _ = rotMat2D θ := by rw [hinv, one_mul]

/-- Closed-form matrix-exponential discretization of the harmonic center:
$e^{\Delta t \begin{pmatrix} 0 & -\omega \\ \omega & 0 \end{pmatrix}} =
\begin{pmatrix} \cos(\omega \Delta t) & -\sin(\omega \Delta t) \\
\sin(\omega \Delta t) & \cos(\omega \Delta t) \end{pmatrix}$. -/
theorem ltiDiscretize_centerMat2D_eq_rot (dt ω : ℝ) :
    ltiDiscretize dt (centerMat2D ω) =
      ![![Real.cos (ω * dt), -Real.sin (ω * dt)], ![Real.sin (ω * dt), Real.cos (ω * dt)]] := by
  rw [ltiDiscretize_def, dt_smul_centerMat2D, exp_smul_centerMat2D_one_eq_rotMat2D]
  rfl

end LTI2DExp

/-- As $\varepsilon \to 0$, the baseline Frobenius trace-kernel pseudo-metric distance between
`spiralMat2D ε ω` and `centerMat2D ω` tends to $0$ (for every $\omega \ne 0$), even though
`spiralMat2D ε ω` leaves `IsCenter2D` for every $\varepsilon \ne 0$. -/
theorem tendsto_kernelPseudoMetric_traceKernel_spiralMat2D {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun ε : ℝ ↦ kernelPseudoMetric traceKernel (spiralMat2D ε ω) (centerMat2D ω))
      (𝓝 0) (𝓝 0) := by
  have hformula : ∀ ε : ℝ,
      kernelPseudoMetric traceKernel (spiralMat2D ε ω) (centerMat2D ω) =
        Real.sqrt (ε ^ 2 / (ε ^ 2 + ω ^ 2)) := by
    intro ε
    have h12 : traceKernel (spiralMat2D ε ω) (centerMat2D ω) = 2 * ω ^ 2 := by
      rw [traceKernel_eq_sum]
      simp only [Fin.sum_univ_two, spiralMat2D, centerMat2D, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have h11 : traceKernel (spiralMat2D ε ω) (spiralMat2D ε ω) = 2 * (ε ^ 2 + ω ^ 2) := by
      rw [traceKernel_eq_sum]
      simp only [Fin.sum_univ_two, spiralMat2D, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have h22 : traceKernel (centerMat2D ω) (centerMat2D ω) = 2 * ω ^ 2 := by
      rw [traceKernel_eq_sum]
      simp only [Fin.sum_univ_two, centerMat2D, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
    have hden : ε ^ 2 + ω ^ 2 ≠ 0 := by
      have hpos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
      nlinarith [sq_nonneg ε]
    rw [kernelPseudoMetric_def, h12, h11, h22]
    congr 1
    field_simp [hω2, hden]
    ring
  simp_rw [hformula]
  have hω2 : (0 : ℝ) ^ 2 + ω ^ 2 ≠ 0 := by
    have hpos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    linarith
  have hrat : Tendsto (fun ε : ℝ ↦ ε ^ 2 / (ε ^ 2 + ω ^ 2)) (𝓝 0)
      (𝓝 ((0 : ℝ) ^ 2 / ((0 : ℝ) ^ 2 + ω ^ 2))) :=
    (tendsto_id.pow 2).div ((tendsto_id.pow 2).add tendsto_const_nhds) hω2
  rw [zero_pow (by norm_num : 2 ≠ 0), zero_div] at hrat
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hrat

end LTI2D

/-! ### 3. Unforced Duffing Oscillator and Energy Dissipation -/

section Duffing

/-- Vector field $(y, -0.3 y + x - x^3)$ of the unforced damped Duffing oscillator. -/
noncomputable def duffingField (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -(3 / 10 : ℝ) * p.2 + p.1 - p.1 ^ 3)

/-- Definitional unfolding of `duffingField`. -/
theorem duffingField_def (p : ℝ × ℝ) :
    duffingField p = (p.2, -(3 / 10 : ℝ) * p.2 + p.1 - p.1 ^ 3) :=
  rfl

/-- Mechanical energy $E(x, y) = \frac{1}{2} y^2 - \frac{1}{2} x^2 + \frac{1}{4} x^4$ of the
unforced Duffing oscillator. -/
noncomputable def duffingEnergy (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * p.2 ^ 2 - (1 / 2 : ℝ) * p.1 ^ 2 + (1 / 4 : ℝ) * p.1 ^ 4

/-- Definitional unfolding of `duffingEnergy`. -/
theorem duffingEnergy_def (p : ℝ × ℝ) :
    duffingEnergy p = (1 / 2 : ℝ) * p.2 ^ 2 - (1 / 2 : ℝ) * p.1 ^ 2 + (1 / 4 : ℝ) * p.1 ^ 4 :=
  rfl

/-- Equilibria of `duffingField` are precisely the unstable saddle $(0, 0)$ and the two stable
potential-well centers $(\pm 1, 0)$. -/
theorem duffingField_eq_zero_iff (p : ℝ × ℝ) :
    duffingField p = 0 ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (-1, 0) := by
  rcases p with ⟨x, y⟩
  simp only [duffingField_def, Prod.mk_eq_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h2⟩
    have hid : x * (1 - x) * (1 + x) = -(3 / 10 : ℝ) * 0 + x - x ^ 3 := by ring
    have hfac : x * (1 - x) * (1 + x) = 0 := hid.trans h2
    rcases mul_eq_zero.mp hfac with h01 | h2'
    · rcases mul_eq_zero.mp h01 with rfl | h1
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
    · exact Or.inr (Or.inr ⟨by linarith, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Completed-square identity
$E(x, y) + \frac{1}{4} = \frac{1}{2} y^2 + \frac{1}{4} (x^2 - 1)^2$. -/
theorem duffingEnergy_add_quarter_eq (x y : ℝ) :
    duffingEnergy (x, y) + 1 / 4 = (1 / 2 : ℝ) * y ^ 2 + (1 / 4 : ℝ) * (x ^ 2 - 1) ^ 2 := by
  simp only [duffingEnergy_def]
  ring

/-- Global lower bound $-\frac{1}{4} \le E(p)$ on the Duffing mechanical energy. -/
theorem neg_quarter_le_duffingEnergy (p : ℝ × ℝ) :
    -(1 / 4 : ℝ) ≤ duffingEnergy p := by
  have h := duffingEnergy_add_quarter_eq p.1 p.2
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * p.2 ^ 2 + (1 / 4 : ℝ) * (p.1 ^ 2 - 1) ^ 2 := by positivity
  linarith

/-- The minimum energy $-\frac{1}{4}$ is attained if and only if $p = (1, 0)$ or $p = (-1, 0)$. -/
theorem duffingEnergy_eq_neg_quarter_iff (p : ℝ × ℝ) :
    duffingEnergy p = -(1 / 4 : ℝ) ↔ p = (1, 0) ∨ p = (-1, 0) := by
  rcases p with ⟨x, y⟩
  simp only [Prod.mk.injEq]
  constructor
  · intro heq
    have hsum : (1 / 2 : ℝ) * y ^ 2 + (1 / 4 : ℝ) * (x ^ 2 - 1) ^ 2 = 0 := by
      linarith [duffingEnergy_add_quarter_eq x y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg (x ^ 2 - 1)]
    have hxsq : x ^ 2 - 1 = 0 := by nlinarith [sq_nonneg y, sq_nonneg (x ^ 2 - 1)]
    have hid : (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
    have hfac : (x - 1) * (x + 1) = 0 := hid.trans hxsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl ⟨by linarith, hy0⟩
    · exact Or.inr ⟨by linarith, hy0⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [duffingEnergy_def] <;> norm_num

/-- Along any differentiable trajectory $\gamma$ of `duffingField`, the mechanical energy dissipates
at the exact rate $\frac{d}{dt} E(\gamma(t)) = -\frac{3}{10} y(t)^2 \le 0$. -/
theorem hasDerivAt_duffingEnergy {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (duffingField (γ t)) t) :
    HasDerivAt (fun s ↦ duffingEnergy (γ s)) (-(3 / 10 : ℝ) * (γ t).2 ^ 2) t ∧
      -(3 / 10 : ℝ) * (γ t).2 ^ 2 ≤ 0 := by
  have hx : HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := hγ.fst
  have hy : HasDerivAt (fun s ↦ (γ s).2)
      (-(3 / 10 : ℝ) * (γ t).2 + (γ t).1 - (γ t).1 ^ 3) t := hγ.snd
  have hy2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (γ s).2 ^ 2)
      ((1 / 2 : ℝ) * ((2 : ℝ) * (γ t).2 ^ (2 - 1) *
        (-(3 / 10 : ℝ) * (γ t).2 + (γ t).1 - (γ t).1 ^ 3))) t :=
    (hy.pow 2).const_mul (1 / 2 : ℝ)
  have hx2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (γ s).1 ^ 2)
      ((1 / 2 : ℝ) * ((2 : ℝ) * (γ t).1 ^ (2 - 1) * (γ t).2)) t :=
    (hx.pow 2).const_mul (1 / 2 : ℝ)
  have hx4 : HasDerivAt (fun s ↦ (1 / 4 : ℝ) * (γ s).1 ^ 4)
      ((1 / 4 : ℝ) * ((4 : ℝ) * (γ t).1 ^ (4 - 1) * (γ t).2)) t :=
    (hx.pow 4).const_mul (1 / 4 : ℝ)
  refine ⟨?_, by nlinarith [sq_nonneg (γ t).2]⟩
  convert (hy2.sub hx2).add hx4 using 1
  · ext s
    simp only [duffingEnergy_def, Pi.sub_apply, Pi.add_apply]
  · simp only [Nat.reduceSub, pow_one]
    ring

end Duffing

end Papers.arxiv_2006_03795
