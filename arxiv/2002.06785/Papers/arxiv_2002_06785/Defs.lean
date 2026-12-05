module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amna Ajaib, Amjad Hussain, "Weighted CBMO
   estimates for the commutators of matrix Hausdorff operator on Heisenberg group",
   arXiv:2002.06785v1 (https://arxiv.org/abs/2002.06785v1). Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Stability
public import PaperLib.Analysis.HeisenbergHeat.Group
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions for Matrix Hausdorff Operators, Commutators, Weighted Herz, and Weighted CBMO Spaces

This module defines the core objects studied in Amna Ajaib and Amjad Hussain, *Weighted CBMO
estimates for the commutators of matrix Hausdorff operator on Heisenberg group*
(`arXiv:2002.06785v1`, 2020), built on the canonical $n$-dimensional Heisenberg group carrier
`HeisenbergGroupN n` and Muckenhoupt/reverse-Hölder weight classes
`MeasureTheory.IsMuckenhouptOne`, `MeasureTheory.IsMuckenhouptWeight`, and
`MeasureTheory.IsReverseHolder`:

1. Linear action `matrixAct` of $(2n + 1) \times (2n + 1)$ real matrices on `HeisenbergGroupN n`,
   the Korányi-adapted matrix norm `matrixKoranyiNorm`, finiteness predicate
   `HasFiniteMatrixKoranyiNorm`, and the piecewise exponent function `matrixBoundG`.
2. Scalar and matrix Hausdorff operators `scalarHausdorffOp`, `matrixHausdorffOp`, and the
   commutator `matrixHausdorffCommutator` with symbol $b$.
3. Dyadic balls `dyadicBall`, dyadic annuli `dyadicAnnulus`, weighted set measures
   `weightedSetMeasure`, weighted $L^q$ norms `weightedLpENNReal`, homogeneous weighted Herz
   norms `weightedHerzENNReal`, ball averages `ballAverage`, weighted central BMO norms
   `weightedCBMOENNReal`, and the reverse Hölder critical index `criticalReverseHolderIndex`.
4. The kernel integrands `kernelT1Case1`, `kernelT1Case2`, `thetaT2`, and `kernelT2` appearing in
   Theorems 3.1 and 3.2.

## Main declarations

- `Papers.arxiv_2002_06785.homDim`: homogeneous dimension $Q = 2n + 2$ as a real number.
- `Papers.arxiv_2002_06785.matrixAct`, `Papers.arxiv_2002_06785.matrixKoranyiNorm`,
  `Papers.arxiv_2002_06785.HasFiniteMatrixKoranyiNorm`, `Papers.arxiv_2002_06785.matrixBoundG`.
- `Papers.arxiv_2002_06785.scalarHausdorffOp`, `Papers.arxiv_2002_06785.matrixHausdorffOp`,
  `Papers.arxiv_2002_06785.matrixHausdorffCommutator`.
- `Papers.arxiv_2002_06785.dyadicBall`, `Papers.arxiv_2002_06785.dyadicAnnulus`,
  `Papers.arxiv_2002_06785.weightedSetMeasure`, `Papers.arxiv_2002_06785.weightedLpENNReal`,
  `Papers.arxiv_2002_06785.MemWeightedLocLp`, `Papers.arxiv_2002_06785.weightedHerzENNReal`,
  `Papers.arxiv_2002_06785.MemWeightedHerz`, `Papers.arxiv_2002_06785.weightedHerzSpace`,
  `Papers.arxiv_2002_06785.ballAverage`, `Papers.arxiv_2002_06785.weightedCBMOENNReal`,
  `Papers.arxiv_2002_06785.criticalReverseHolderIndex`.
- `Papers.arxiv_2002_06785.kernelT1Case1`, `Papers.arxiv_2002_06785.kernelT1Case2`,
  `Papers.arxiv_2002_06785.thetaT2`, `Papers.arxiv_2002_06785.kernelT2`.

## Source correspondence

- `main.tex` (`arXiv:2002.06785v1`):
  - Section 1 (`main.tex:74`–`145`): `homDim`, `scalarHausdorffOp`, `matrixHausdorffOp`,
    `matrixHausdorffCommutator`.
  - Section 2, Definition 2.1 (`main.tex:153`–`160`) and Definition 2.2 (`main.tex:164`–`171`):
    `criticalReverseHolderIndex`.
  - Section 2, Definition 2.5 (`main.tex:196`–`202`): `dyadicBall`, `dyadicAnnulus`,
    `weightedSetMeasure`, `weightedLpENNReal`, `MemWeightedLocLp`, `weightedHerzENNReal`,
    `MemWeightedHerz`, `weightedHerzSpace`.
  - Section 2, Definition 2.6 (`main.tex:204`–`213`), Lemma 2.7 (`main.tex:218`–`221`), Eq. (2.5)
    (`main.tex:234`–`236`): `ballAverage`, `weightedCBMOENNReal`, `matrixAct`,
    `matrixKoranyiNorm`, `HasFiniteMatrixKoranyiNorm`, `matrixBoundG`.
  - Section 3, Theorems 3.1–3.2 (`main.tex:251`–`299`): `kernelT1Case1`, `kernelT1Case2`,
    `thetaT2`, `kernelT2`.
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Metric Set Topology HeisenbergGroupN
open scoped ENNReal NNReal

noncomputable section

namespace Papers.arxiv_2002_06785

/-! ### 1. Homogeneous Dimension and Matrix Action on $\mathbb{H}^n$ -/

section MatrixAction

/-- The homogeneous dimension $Q = 2n + 2$ of the $n$-dimensional Heisenberg group $\mathbb{H}^n$
as a real number. -/
def homDim (n : ℕ) : ℝ := (HeisenbergGroupN.homDimNat n : ℝ)

/-- Definitional unfolding of `homDim`. -/
theorem homDim_def (n : ℕ) : homDim n = (HeisenbergGroupN.homDimNat n : ℝ) := rfl

@[simp, grind =]
theorem homDim_eq (n : ℕ) : homDim n = 2 * (n : ℝ) + 2 := by
  have h : HeisenbergGroupN.homDimNat n = 2 * n + 2 := rfl
  rw [homDim_def, h]
  push_cast
  ring

theorem homDim_pos (n : ℕ) : 0 < homDim n := by
  rw [homDim_eq]
  positivity

/-- Linear action of a $(2n + 1) \times (2n + 1)$ real matrix $M$ on $\mathbb{H}^n$ via global
Euclidean coordinates `HeisenbergGroupN.coords`. -/
def matrixAct {n : ℕ} (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (x : HeisenbergGroupN n) : HeisenbergGroupN n :=
  HeisenbergGroupN.coords.symm (M.mulVec (HeisenbergGroupN.coords x))

/-- Definitional unfolding of `matrixAct`. -/
theorem matrixAct_def {n : ℕ} (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (x : HeisenbergGroupN n) :
    matrixAct M x = HeisenbergGroupN.coords.symm (M.mulVec (HeisenbergGroupN.coords x)) := rfl

@[simp]
theorem matrixAct_one_matrix {n : ℕ} (x : HeisenbergGroupN n) :
    matrixAct (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) x = x := by
  simp [matrixAct_def]

@[simp]
theorem matrixAct_apply_one {n : ℕ} (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) :
    matrixAct M (1 : HeisenbergGroupN n) = 1 := by
  have hc : HeisenbergGroupN.coords (1 : HeisenbergGroupN n) = 0 := by
    ext i
    change (if h1 : i.val < n then (1 : HeisenbergGroupN n).x ⟨i.val, h1⟩
      else if h2 : i.val < 2 * n then (1 : HeisenbergGroupN n).y ⟨i.val - n, by omega⟩
      else (1 : HeisenbergGroupN n).τ) = 0
    split_ifs
    · simp
    · simp
    · simp
  have h1 : HeisenbergGroupN.coords.symm (0 : Fin (2 * n + 1) → ℝ) = (1 : HeisenbergGroupN n) := by
    apply HeisenbergGroupN.coords.injective
    simp [hc]
  simp [matrixAct_def, hc, h1]

theorem matrixAct_mul_matrix {n : ℕ}
    (M N : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) (x : HeisenbergGroupN n) :
    matrixAct (M * N) x = matrixAct M (matrixAct N x) := by
  simp [matrixAct_def, Matrix.mulVec_mulVec]

theorem matrixAct_inv_mul {n : ℕ} {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hM : M.det ≠ 0) (x : HeisenbergGroupN n) :
    matrixAct M⁻¹ (matrixAct M x) = x := by
  rw [← matrixAct_mul_matrix, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),
    matrixAct_one_matrix]

theorem matrixAct_mul_inv {n : ℕ} {M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ}
    (hM : M.det ≠ 0) (x : HeisenbergGroupN n) :
    matrixAct M (matrixAct M⁻¹ x) = x := by
  rw [← matrixAct_mul_matrix, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM),
    matrixAct_one_matrix]

@[continuity, fun_prop]
theorem continuous_matrixAct {n : ℕ} (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) :
    Continuous (matrixAct M) := by
  unfold matrixAct
  have hlin : Continuous (fun u : Fin (2 * n + 1) → ℝ ↦ M.mulVec u) :=
    (Matrix.toLin' M).continuous_of_finiteDimensional
  exact HeisenbergGroupN.coords.symm.continuous.comp
    (hlin.comp HeisenbergGroupN.coords.continuous)

@[fun_prop]
theorem measurable_matrixAct {n : ℕ} (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) :
    Measurable (matrixAct M) :=
  (continuous_matrixAct M).measurable

/-- The Korányi-adapted matrix norm $\|M\| = \sup_{x \in \mathbb{H}^n, x \neq 0} |Mx|_h / |x|_h$.
-/
def matrixKoranyiNorm {n : ℕ} (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) : ℝ :=
  sSup ((fun x : HeisenbergGroupN n ↦ koranyiNorm (matrixAct M x) / koranyiNorm x) ''
    {x : HeisenbergGroupN n | x ≠ 1})

/-- Definitional unfolding of `matrixKoranyiNorm`. -/
theorem matrixKoranyiNorm_def {n : ℕ} (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) :
    matrixKoranyiNorm M =
      sSup ((fun x : HeisenbergGroupN n ↦ koranyiNorm (matrixAct M x) / koranyiNorm x) ''
        {x : HeisenbergGroupN n | x ≠ 1}) := rfl

/-- Finiteness condition stating that the Korányi-adapted ratios $|Mx|_h / |x|_h$ ($x \neq 0$)
are bounded above (automatic for dilation-compatible matrices, while general linear maps on
$\mathbb{R}^{2n+1}$ need not preserve parabolic homogeneity). -/
def HasFiniteMatrixKoranyiNorm {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) : Prop :=
  BddAbove ((fun x : HeisenbergGroupN n ↦ koranyiNorm (matrixAct M x) / koranyiNorm x) ''
    {x : HeisenbergGroupN n | x ≠ 1})

/-- Definitional unfolding of `HasFiniteMatrixKoranyiNorm`. -/
theorem hasFiniteMatrixKoranyiNorm_def {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) :
    HasFiniteMatrixKoranyiNorm M =
      BddAbove ((fun x : HeisenbergGroupN n ↦ koranyiNorm (matrixAct M x) / koranyiNorm x) ''
        {x : HeisenbergGroupN n | x ≠ 1}) := rfl

/-- The piecewise matrix bound function $G(M, \gamma)$ from Section 2:
$G(M, \gamma) = \|M\|^\gamma$ if $\gamma > 0$, and $G(M, \gamma) = \|M^{-1}\|^{-\gamma}$ if
$\gamma \le 0$. -/
def matrixBoundG {n : ℕ} (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) (γ : ℝ) : ℝ :=
  if 0 < γ then matrixKoranyiNorm M ^ γ else matrixKoranyiNorm M⁻¹ ^ (-γ)

/-- Definitional unfolding of `matrixBoundG`. -/
theorem matrixBoundG_def {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) (γ : ℝ) :
    matrixBoundG M γ =
      if 0 < γ then matrixKoranyiNorm M ^ γ else matrixKoranyiNorm M⁻¹ ^ (-γ) := rfl

theorem matrixBoundG_of_pos {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    matrixBoundG M γ = matrixKoranyiNorm M ^ γ := by
  unfold matrixBoundG
  split_ifs
  rfl

theorem matrixBoundG_of_nonpos {n : ℕ}
    (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    matrixBoundG M γ = matrixKoranyiNorm M⁻¹ ^ (-γ) := by
  unfold matrixBoundG
  split_ifs with h
  · exact absurd h (not_lt.mpr hγ)
  · rfl

end MatrixAction

/-! ### 2. Hausdorff Operators and Commutators on $\mathbb{H}^n$ -/

section HausdorffOperators

/-- The scalar Hausdorff operator $T_\Phi f(x) = \int_{\mathbb{H}^n} \frac{\Phi(y)}{|y|_h^Q}
f(\delta_{|y|_h^{-1}} x)\,dy$ on $\mathbb{H}^n$. -/
def scalarHausdorffOp {n : ℕ} (Φ f : HeisenbergGroupN n → ℝ)
    (x : HeisenbergGroupN n) : ℝ :=
  ∫ y : HeisenbergGroupN n,
    (Φ y / koranyiNorm y ^ homDim n) * f (dilation (koranyiNorm y)⁻¹ x)

/-- Definitional unfolding of `scalarHausdorffOp`. -/
theorem scalarHausdorffOp_def {n : ℕ} (Φ f : HeisenbergGroupN n → ℝ)
    (x : HeisenbergGroupN n) :
    scalarHausdorffOp Φ f x =
      ∫ y : HeisenbergGroupN n,
        (Φ y / koranyiNorm y ^ homDim n) * f (dilation (koranyiNorm y)⁻¹ x) := rfl

/-- The matrix Hausdorff operator $T_{\Phi, A} f(x) = \int_{\mathbb{H}^n} \frac{\Phi(y)}{|y|_h^Q}
f(A(y) x)\,dy$ on $\mathbb{H}^n$. -/
def matrixHausdorffOp {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (f : HeisenbergGroupN n → ℝ) (x : HeisenbergGroupN n) : ℝ :=
  ∫ y : HeisenbergGroupN n, (Φ y / koranyiNorm y ^ homDim n) * f (matrixAct (A y) x)

/-- Definitional unfolding of `matrixHausdorffOp`. -/
theorem matrixHausdorffOp_def {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (f : HeisenbergGroupN n → ℝ) (x : HeisenbergGroupN n) :
    matrixHausdorffOp Φ A f x =
      ∫ y : HeisenbergGroupN n,
        (Φ y / koranyiNorm y ^ homDim n) * f (matrixAct (A y) x) := rfl

/-- The commutator $T^b_{\Phi, A} f(x) = \int_{\mathbb{H}^n} \frac{\Phi(y)}{|y|_h^Q}
(b(x) - b(A(y)x)) f(A(y)x)\,dy$ of the matrix Hausdorff operator with symbol $b$. -/
def matrixHausdorffCommutator {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (b f : HeisenbergGroupN n → ℝ) (x : HeisenbergGroupN n) : ℝ :=
  ∫ y : HeisenbergGroupN n,
    (Φ y / koranyiNorm y ^ homDim n) * (b x - b (matrixAct (A y) x)) * f (matrixAct (A y) x)

/-- Definitional unfolding of `matrixHausdorffCommutator`. -/
theorem matrixHausdorffCommutator_def {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (b f : HeisenbergGroupN n → ℝ) (x : HeisenbergGroupN n) :
    matrixHausdorffCommutator Φ A b f x =
      ∫ y : HeisenbergGroupN n,
        (Φ y / koranyiNorm y ^ homDim n) * (b x - b (matrixAct (A y) x)) *
          f (matrixAct (A y) x) := rfl

end HausdorffOperators

/-! ### 3. Dyadic Balls, Weighted Herz Spaces, Weighted CBMO, and Critical $RH_r$ Index -/

section FunctionSpaces

/-- The centered Korányi ball $B_k = \{x \in \mathbb{H}^n : |x|_h < 2^k\}$ for $k \in \mathbb{Z}$.
-/
def dyadicBall (n : ℕ) (k : ℤ) : Set (HeisenbergGroupN n) :=
  Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k)

/-- Definitional unfolding of `dyadicBall`. -/
theorem dyadicBall_def (n : ℕ) (k : ℤ) :
    dyadicBall n k = Metric.ball (1 : HeisenbergGroupN n) ((2 : ℝ) ^ k) := rfl

@[simp]
theorem mem_dyadicBall_iff {n : ℕ} {k : ℤ} {x : HeisenbergGroupN n} :
    x ∈ dyadicBall n k ↔ koranyiNorm x < (2 : ℝ) ^ k := by
  simp [dyadicBall_def]

theorem measurableSet_dyadicBall (n : ℕ) (k : ℤ) : MeasurableSet (dyadicBall n k) :=
  measurableSet_ball

/-- The dyadic Korányi annulus $E_k = B_k \setminus B_{k-1}$ for $k \in \mathbb{Z}$. -/
def dyadicAnnulus (n : ℕ) (k : ℤ) : Set (HeisenbergGroupN n) :=
  dyadicBall n k \ dyadicBall n (k - 1)

/-- Definitional unfolding of `dyadicAnnulus`. -/
theorem dyadicAnnulus_def (n : ℕ) (k : ℤ) :
    dyadicAnnulus n k = dyadicBall n k \ dyadicBall n (k - 1) := rfl

@[simp]
theorem mem_dyadicAnnulus_iff {n : ℕ} {k : ℤ} {x : HeisenbergGroupN n} :
    x ∈ dyadicAnnulus n k ↔ (2 : ℝ) ^ (k - 1) ≤ koranyiNorm x ∧ koranyiNorm x < (2 : ℝ) ^ k := by
  simp [dyadicAnnulus_def, and_comm]

theorem measurableSet_dyadicAnnulus (n : ℕ) (k : ℤ) : MeasurableSet (dyadicAnnulus n k) :=
  (measurableSet_dyadicBall n k).diff (measurableSet_dyadicBall n (k - 1))

theorem dyadicAnnulus_subset_dyadicBall (n : ℕ) (k : ℤ) :
    dyadicAnnulus n k ⊆ dyadicBall n k :=
  Set.sdiff_subset

/-- The weighted measure $w(E) = \int_E w(x)\,dx$ of a set $E \subseteq \mathbb{H}^n$. -/
def weightedSetMeasure {n : ℕ} (w : HeisenbergGroupN n → ℝ≥0∞)
    (E : Set (HeisenbergGroupN n)) : ℝ≥0∞ :=
  ∫⁻ x in E, w x

/-- Definitional unfolding of `weightedSetMeasure`. -/
theorem weightedSetMeasure_def {n : ℕ} (w : HeisenbergGroupN n → ℝ≥0∞)
    (E : Set (HeisenbergGroupN n)) :
    weightedSetMeasure w E = ∫⁻ x in E, w x := rfl

theorem weightedSetMeasure_eq_withDensity {n : ℕ} (w : HeisenbergGroupN n → ℝ≥0∞)
    {E : Set (HeisenbergGroupN n)} (hE : MeasurableSet E) :
    weightedSetMeasure w E = (volume.withDensity w) E := by
  rw [weightedSetMeasure_def, withDensity_apply w hE]

/-- The weighted $L^q(E; w)$ norm $\left(\int_E |f(x)|^q w(x)\,dx\right)^{1/q}$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
def weightedLpENNReal {n : ℕ} (q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞)
    (E : Set (HeisenbergGroupN n)) (f : HeisenbergGroupN n → ℝ) : ℝ≥0∞ :=
  (∫⁻ x in E, ENNReal.ofReal |f x| ^ q * w x) ^ (1 / q)

/-- Definitional unfolding of `weightedLpENNReal`. -/
theorem weightedLpENNReal_def {n : ℕ} (q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞)
    (E : Set (HeisenbergGroupN n)) (f : HeisenbergGroupN n → ℝ) :
    weightedLpENNReal q w E f = (∫⁻ x in E, ENNReal.ofReal |f x| ^ q * w x) ^ (1 / q) := rfl

/-- Local weighted $L^q_{\mathrm{loc}}(U; w)$ membership on a region $U \subseteq \mathbb{H}^n$
(**Definition 2.5**, `main.tex:198`): `f` is Borel measurable and satisfies
$\|f\|_{L^q(K; w)} < \infty$ on every compact subset $K \subseteq U$. -/
def MemWeightedLocLp {n : ℕ} (q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞)
    (U : Set (HeisenbergGroupN n)) (f : HeisenbergGroupN n → ℝ) : Prop :=
  Measurable f ∧
    ∀ ⦃K : Set (HeisenbergGroupN n)⦄, K ⊆ U → IsCompact K → weightedLpENNReal q w K f < ⊤

/-- Definitional unfolding of `MemWeightedLocLp`. -/
theorem memWeightedLocLp_def {n : ℕ} (q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞)
    (U : Set (HeisenbergGroupN n)) (f : HeisenbergGroupN n → ℝ) :
    MemWeightedLocLp q w U f =
      (Measurable f ∧
        ∀ ⦃K : Set (HeisenbergGroupN n)⦄, K ⊆ U → IsCompact K →
          weightedLpENNReal q w K f < ⊤) := rfl

/-- **Definition 2.5** (`main.tex:196`–`202`): The homogeneous weighted Herz space quasi-norm
$\|f\|_{\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w)} =
\left(\sum_{k \in \mathbb{Z}} w(B_k)^{\alpha p / Q} \|f\|_{L^q(E_k; w)}^p\right)^{1/p}$. -/
def weightedHerzENNReal {n : ℕ} (α p q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞)
    (f : HeisenbergGroupN n → ℝ) : ℝ≥0∞ :=
  (∑' k : ℤ,
    weightedSetMeasure w (dyadicBall n k) ^ (α * p / homDim n) *
      weightedLpENNReal q w (dyadicAnnulus n k) f ^ p) ^ (1 / p)

/-- Definitional unfolding of `weightedHerzENNReal`. -/
theorem weightedHerzENNReal_def {n : ℕ} (α p q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞)
    (f : HeisenbergGroupN n → ℝ) :
    weightedHerzENNReal α p q w f =
      (∑' k : ℤ,
        weightedSetMeasure w (dyadicBall n k) ^ (α * p / homDim n) *
          weightedLpENNReal q w (dyadicAnnulus n k) f ^ p) ^ (1 / p) := rfl

/-- **Definition 2.5** (`main.tex:196`–`202`): Membership in the homogeneous weighted Herz
space $\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w) = \{f \in L^q_{\mathrm{loc}}(\mathbb{H}^n \setminus
\{1\}; w) : \|f\|_{\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w)} < \infty\}$ for $\alpha \in \mathbb{R}$
and $0 < p, q < \infty$. -/
def MemWeightedHerz {n : ℕ} (α p q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞)
    (f : HeisenbergGroupN n → ℝ) : Prop :=
  MemWeightedLocLp q w {(1 : HeisenbergGroupN n)}ᶜ f ∧
    weightedHerzENNReal α p q w f < ⊤

/-- Definitional unfolding of `MemWeightedHerz`. -/
theorem memWeightedHerz_def {n : ℕ} (α p q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞)
    (f : HeisenbergGroupN n → ℝ) :
    MemWeightedHerz α p q w f =
      (MemWeightedLocLp q w {(1 : HeisenbergGroupN n)}ᶜ f ∧
        weightedHerzENNReal α p q w f < ⊤) := rfl

/-- **Definition 2.5** (`main.tex:196`–`202`): The homogeneous weighted Herz space
$\dot{K}^{\alpha, p}_q(\mathbb{H}^n; w)$ as a subset of $\mathbb{H}^n \to \mathbb{R}$. -/
def weightedHerzSpace {n : ℕ} (α p q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞) :
    Set (HeisenbergGroupN n → ℝ) :=
  {f | MemWeightedHerz α p q w f}

/-- Definitional unfolding of `weightedHerzSpace`. -/
theorem weightedHerzSpace_def {n : ℕ} (α p q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞) :
    weightedHerzSpace α p q w = {f | MemWeightedHerz α p q w f} := rfl

@[simp]
theorem mem_weightedHerzSpace_iff {n : ℕ} {α p q : ℝ} {w : HeisenbergGroupN n → ℝ≥0∞}
    {f : HeisenbergGroupN n → ℝ} :
    f ∈ weightedHerzSpace α p q w ↔ MemWeightedHerz α p q w f := Iff.rfl

/-- The unweighted centered ball average
$f_{B(0, R)} = \frac{1}{|B(0, R)|} \int_{B(0, R)} f(x)\,dx$. -/
def ballAverage {n : ℕ} (f : HeisenbergGroupN n → ℝ) (R : ℝ) : ℝ :=
  ⨍ x in Metric.ball (1 : HeisenbergGroupN n) R, f x

/-- Definitional unfolding of `ballAverage`. -/
theorem ballAverage_def {n : ℕ} (f : HeisenbergGroupN n → ℝ) (R : ℝ) :
    ballAverage f R = ⨍ x in Metric.ball (1 : HeisenbergGroupN n) R, f x := rfl

/-- The weighted central BMO seminorm $\|b\|_{C\dot{M}O^q(\mathbb{H}^n; w)} =
\sup_{R > 0} \left(\frac{1}{w(B(0, R))}
\int_{B(0, R)} |b(x) - b_{B(0, R)}|^q w(x)\,dx\right)^{1/q}$. -/
def weightedCBMOENNReal {n : ℕ} (q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞)
    (b : HeisenbergGroupN n → ℝ) : ℝ≥0∞ :=
  ⨆ (R : ℝ) (_ : 0 < R),
    ((weightedSetMeasure w (Metric.ball (1 : HeisenbergGroupN n) R))⁻¹ *
      ∫⁻ x in Metric.ball (1 : HeisenbergGroupN n) R,
        ENNReal.ofReal |b x - ballAverage b R| ^ q * w x) ^ (1 / q)

/-- Definitional unfolding of `weightedCBMOENNReal`. -/
theorem weightedCBMOENNReal_def {n : ℕ} (q : ℝ) (w : HeisenbergGroupN n → ℝ≥0∞)
    (b : HeisenbergGroupN n → ℝ) :
    weightedCBMOENNReal q w b =
      ⨆ (R : ℝ) (_ : 0 < R),
        ((weightedSetMeasure w (Metric.ball (1 : HeisenbergGroupN n) R))⁻¹ *
          ∫⁻ x in Metric.ball (1 : HeisenbergGroupN n) R,
            ENNReal.ofReal |b x - ballAverage b R| ^ q * w x) ^ (1 / q) := rfl

/-- The critical reverse Hölder index $r_w = \sup \{r > 1 : w \in RH_r(\mathbb{H}^n)\}$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
def criticalReverseHolderIndex {n : ℕ} (w : HeisenbergGroupN n → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ (r₀ : ℝ), 1 < r₀ ∧ r = ENNReal.ofReal r₀ ∧
    IsReverseHolder (volume : Measure (HeisenbergGroupN n)) r₀ w}

/-- Definitional unfolding of `criticalReverseHolderIndex`. -/
theorem criticalReverseHolderIndex_def {n : ℕ} (w : HeisenbergGroupN n → ℝ≥0∞) :
    criticalReverseHolderIndex w =
      sSup {r : ℝ≥0∞ | ∃ (r₀ : ℝ), 1 < r₀ ∧ r = ENNReal.ofReal r₀ ∧
        IsReverseHolder (volume : Measure (HeisenbergGroupN n)) r₀ w} := rfl

end FunctionSpaces

/-! ### 4. Kernel Integrands for Theorems 3.1 and 3.2 -/

section KernelIntegrands

/-- Integrand of $K_1$ in Theorem 3.1(i) ($1/q_1 + \alpha_1/Q \ge 0$). -/
def kernelT1Case1 {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (q q₁ α₁ δ : ℝ) (y : HeisenbergGroupN n) : ℝ :=
  let Q := homDim n
  let nA := matrixKoranyiNorm (A y)
  let detInv := |(A y)⁻¹.det|
  let common := (|Φ y| / koranyiNorm y ^ Q) *
    (1 + detInv ^ (1 / q) * nA ^ (Q / q)) * detInv ^ (1 / q₁)
  if nA < 1 then
    common * nA ^ (-α₁) * Real.log (2 / nA)
  else
    common * nA ^ (Q / q₁ - (α₁ + Q / q₁) * (δ - 1) / δ) * Real.log (2 * nA)

/-- Definitional unfolding of `kernelT1Case1`. -/
theorem kernelT1Case1_def {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (q q₁ α₁ δ : ℝ) (y : HeisenbergGroupN n) :
    kernelT1Case1 Φ A q q₁ α₁ δ y =
      let Q := homDim n
      let nA := matrixKoranyiNorm (A y)
      let detInv := |(A y)⁻¹.det|
      let common := (|Φ y| / koranyiNorm y ^ Q) *
        (1 + detInv ^ (1 / q) * nA ^ (Q / q)) * detInv ^ (1 / q₁)
      if nA < 1 then
        common * nA ^ (-α₁) * Real.log (2 / nA)
      else
        common * nA ^ (Q / q₁ - (α₁ + Q / q₁) * (δ - 1) / δ) * Real.log (2 * nA) := rfl

/-- Integrand of $K_2$ in Theorem 3.1(ii) ($1/q_1 + \alpha_1/Q < 0$). -/
def kernelT1Case2 {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (q q₁ α₁ δ : ℝ) (y : HeisenbergGroupN n) : ℝ :=
  let Q := homDim n
  let nA := matrixKoranyiNorm (A y)
  let detInv := |(A y)⁻¹.det|
  let common := (|Φ y| / koranyiNorm y ^ Q) *
    (1 + detInv ^ (1 / q) * nA ^ (Q / q)) * detInv ^ (1 / q₁)
  if nA < 1 then
    common * nA ^ (Q / q₁ - (α₁ + Q / q₁) * (δ - 1) / δ) * Real.log (2 / nA)
  else
    common * nA ^ (-α₁) * Real.log (2 * nA)

/-- Definitional unfolding of `kernelT1Case2`. -/
theorem kernelT1Case2_def {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (q q₁ α₁ δ : ℝ) (y : HeisenbergGroupN n) :
    kernelT1Case2 Φ A q q₁ α₁ δ y =
      let Q := homDim n
      let nA := matrixKoranyiNorm (A y)
      let detInv := |(A y)⁻¹.det|
      let common := (|Φ y| / koranyiNorm y ^ Q) *
        (1 + detInv ^ (1 / q) * nA ^ (Q / q)) * detInv ^ (1 / q₁)
      if nA < 1 then
        common * nA ^ (Q / q₁ - (α₁ + Q / q₁) * (δ - 1) / δ) * Real.log (2 / nA)
      else
        common * nA ^ (-α₁) * Real.log (2 * nA) := rfl

/-- Auxiliary weight factor $\Theta(y)$ appearing in Theorem 3.2. -/
def thetaT2 {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (q q₁ β : ℝ) (y : HeisenbergGroupN n) : ℝ :=
  let Q := homDim n
  let nA := matrixKoranyiNorm (A y)
  let detInv := |(A y)⁻¹.det|
  let logFactor := if nA < 1 then Real.log (2 / nA) else Real.log (2 * nA)
  (|Φ y| / koranyiNorm y ^ Q) * detInv ^ (1 / q₁) * logFactor *
    matrixBoundG (A y)⁻¹ (β / q₁) *
    (1 + detInv ^ (1 / q) * matrixBoundG (A y)⁻¹ (β / q) * nA ^ ((Q + β) / q))

/-- Definitional unfolding of `thetaT2`. -/
theorem thetaT2_def {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (q q₁ β : ℝ) (y : HeisenbergGroupN n) :
    thetaT2 Φ A q q₁ β y =
      let Q := homDim n
      let nA := matrixKoranyiNorm (A y)
      let detInv := |(A y)⁻¹.det|
      let logFactor := if nA < 1 then Real.log (2 / nA) else Real.log (2 * nA)
      (|Φ y| / koranyiNorm y ^ Q) * detInv ^ (1 / q₁) * logFactor *
        matrixBoundG (A y)⁻¹ (β / q₁) *
        (1 + detInv ^ (1 / q) * matrixBoundG (A y)⁻¹ (β / q) * nA ^ ((Q + β) / q)) := rfl

/-- Integrand of $K_3$ in Theorem 3.2, splitting into $\alpha_1 = 0$ and $\alpha_1 \neq 0$. -/
def kernelT2 {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (q q₁ α₁ β : ℝ) (y : HeisenbergGroupN n) : ℝ :=
  let Q := homDim n
  thetaT2 Φ A q q₁ β y *
    if α₁ = 0 then
      1 + Real.logb 2 (matrixKoranyiNorm (A y)⁻¹ * matrixKoranyiNorm (A y))
    else
      matrixBoundG (A y)⁻¹ (α₁ * (Q + β) / Q)

/-- Definitional unfolding of `kernelT2`. -/
theorem kernelT2_def {n : ℕ} (Φ : HeisenbergGroupN n → ℝ)
    (A : HeisenbergGroupN n → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ)
    (q q₁ α₁ β : ℝ) (y : HeisenbergGroupN n) :
    kernelT2 Φ A q q₁ α₁ β y =
      let Q := homDim n
      thetaT2 Φ A q q₁ β y *
        if α₁ = 0 then
          1 + Real.logb 2 (matrixKoranyiNorm (A y)⁻¹ * matrixKoranyiNorm (A y))
        else
          matrixBoundG (A y)⁻¹ (α₁ * (Q + β) / Q) := rfl

end KernelIntegrands

end Papers.arxiv_2002_06785
