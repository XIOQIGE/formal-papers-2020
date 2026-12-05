module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqiang Zhang, Liming Ling, Zhenya Yan,
   Vladimir V. Konotop, "Parity-time-symmetric vector rational rogue wave solutions in any
   n-component nonlinear Schr\"odinger models", arXiv:2012.15538 (v1),
   https://arxiv.org/abs/2012.15538, DOI: https://doi.org/10.1063/5.0048922. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Parity-Time-Symmetric Vector Rational Rogue Waves in $n$-NLS

Defines the $n$-component focusing nonlinear Schr\"odinger ($n$-NLS) PDE, continuous-wave (CW)
backgrounds, the gauge-transformed Zakharov-Shabat Lax pair, the Darboux transformation, the
characteristic rational function $P(\chi)$ and its derivatives $P^{(s)}(\chi)$, the
maximal-multiplicity background parameters, the nilpotent spectral matrix $\mathbf{B}$, the
polynomial propagator $\mathbf{A}(x,t)$, generalized eigenvectors $\mathbf{s}_\ell$, the general
vector rational rogue wave family, and parity-time ($\mathcal{PT}$) symmetry operators.

## Main declarations

- `Papers.arxiv_2012_15538.isNLSSolution`: classical solution predicate for the $n$-NLS PDE.
- `Papers.arxiv_2012_15538.cwBackground`: continuous-wave plane-wave background solution.
- `Papers.arxiv_2012_15538.laxH`, `Papers.arxiv_2012_15538.isLaxFundamentalSolution`,
  `Papers.arxiv_2012_15538.darbouxTransform`: gauge-transformed Lax pair and Darboux formula.
- `Papers.arxiv_2012_15538.charRational`, `Papers.arxiv_2012_15538.charRationalDeriv`:
  characteristic rational function $P(\chi)$ and derivatives $P^{(s)}(\chi)$.
- `Papers.arxiv_2012_15538.thetaParam`, `Papers.arxiv_2012_15538.ampParam`,
  `Papers.arxiv_2012_15538.waveNumParam`, `Papers.arxiv_2012_15538.spectralParam`:
  maximal-multiplicity CW background parameters.
- `Papers.arxiv_2012_15538.matrixB`, `Papers.arxiv_2012_15538.matrixA`,
  `Papers.arxiv_2012_15538.genEigenvector`, `Papers.arxiv_2012_15538.ptCoeff`,
  `Papers.arxiv_2012_15538.vectorRationalRW`: vector rational rogue wave construction.
- `Papers.arxiv_2012_15538.parityOp`, `Papers.arxiv_2012_15538.extParityOp`,
  `Papers.arxiv_2012_15538.ptOp`, `Papers.arxiv_2012_15538.IsPTSymmetric`:
  parity-time symmetry operators and invariance predicate.

## Source correspondence

- Source: `v48.tex` (`arXiv:2012.15538v1`).
- Eq. (1): `isNLSSolution`, `cwPhase`, `cwFrequency`, `cwBackground`.
- Eqs. (2), (3): `laxH`, `charRational`, `charRationalDeriv`.
- Eq. (4): `thetaParam`, `ampParam`, `waveNumParam`, `spectralParam`.
- Eqs. (5), (6): `matrixB`, `matrixA`, `vectorRationalRW`.
- $\mathcal{PT}$-symmetry & generalized eigenvectors (`v48.tex`, lines 177-194): `parityOp`,
  `extParityOp`, `ptOp`, `IsPTSymmetric`, `genEigenvector`, `ptCoeff`.

See `Papers/arxiv_2012_15538/README.md#formalization-notes` for Eq. (8).
-/

namespace Papers.arxiv_2012_15538

open Complex Matrix Finset

noncomputable section

@[expose] public section

/-- Squared Euclidean norm $\sum_{j=0}^{n-1} |v_j|^2$ of a complex $n$-vector. -/
def vecNormSq {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, Complex.normSq (v j)

lemma vecNormSq_def {n : ℕ} (v : Fin n → ℂ) :
    vecNormSq v = ∑ j : Fin n, Complex.normSq (v j) := rfl

@[simp]
lemma vecNormSq_zero (n : ℕ) : vecNormSq (fun _ : Fin n ↦ (0 : ℂ)) = 0 := by
  simp [vecNormSq]

/-- Classical solution predicate for the $n$-component focusing nonlinear Schr\"odinger
($n$-NLS) system $\mathrm{i}\,\partial_t q_j + \frac{1}{2}\partial_x^2 q_j + |\mathbf{q}|^2 q_j = 0$
on $\mathbb{R} \times \mathbb{R}$. -/
def isNLSSolution (n : ℕ) (q : Fin n → ℝ → ℝ → ℂ) : Prop :=
  (∀ j x t, DifferentiableAt ℝ (fun τ ↦ q j x τ) t) ∧
  (∀ j x t, DifferentiableAt ℝ (fun ξ ↦ q j ξ t) x) ∧
  (∀ j x t, DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) x) ∧
  (∀ j x t,
    Complex.I * deriv (fun τ ↦ q j x τ) t +
      (1 / 2 : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) x +
      ((vecNormSq (fun m ↦ q m x t) : ℝ) : ℂ) * q j x t = 0)

lemma isNLSSolution_def (n : ℕ) (q : Fin n → ℝ → ℝ → ℂ) :
    isNLSSolution n q ↔
      (∀ j x t, DifferentiableAt ℝ (fun τ ↦ q j x τ) t) ∧
      (∀ j x t, DifferentiableAt ℝ (fun ξ ↦ q j ξ t) x) ∧
      (∀ j x t, DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) x) ∧
      (∀ j x t,
        Complex.I * deriv (fun τ ↦ q j x τ) t +
          (1 / 2 : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) x +
          ((vecNormSq (fun m ↦ q m x t) : ℝ) : ℂ) * q j x t = 0) :=
  Iff.rfl

/-- Real phase $\varphi_j(x,t) = k_j x - \omega_j t$ of a continuous-wave background. -/
def cwPhase (k ω x t : ℝ) : ℝ :=
  k * x - ω * t

lemma cwPhase_def (k ω x t : ℝ) : cwPhase k ω x t = k * x - ω * t := rfl

@[simp]
lemma cwPhase_zero (k ω : ℝ) : cwPhase k ω 0 0 = 0 := by
  simp [cwPhase]

/-- Dispersion frequency $\omega_j = \frac{1}{2} k_j^2 - |\mathbf{a}|^2$ for the $n$-NLS
continuous-wave background. -/
def cwFrequency {n : ℕ} (a k : Fin n → ℝ) (j : Fin n) : ℝ :=
  (k j) ^ 2 / 2 - ∑ m : Fin n, (a m) ^ 2

lemma cwFrequency_def {n : ℕ} (a k : Fin n → ℝ) (j : Fin n) :
    cwFrequency a k j = (k j) ^ 2 / 2 - ∑ m : Fin n, (a m) ^ 2 := rfl

/-- Constant-amplitude continuous-wave (CW) background $q_{0j}(x,t) = a_j \mathrm{e}^{\mathrm{i}
(k_j x - \omega_j t)}$ with $\omega_j = k_j^2 / 2 - |\mathbf{a}|^2$. -/
def cwBackground {n : ℕ} (a k : Fin n → ℝ) (j : Fin n) (x t : ℝ) : ℂ :=
  (a j : ℂ) * Complex.exp (Complex.I * (cwPhase (k j) (cwFrequency a k j) x t : ℂ))

lemma cwBackground_def {n : ℕ} (a k : Fin n → ℝ) (j : Fin n) (x t : ℝ) :
    cwBackground a k j x t =
      (a j : ℂ) * Complex.exp (Complex.I * (cwPhase (k j) (cwFrequency a k j) x t : ℂ)) :=
  rfl

@[simp]
lemma cwBackground_zero {n : ℕ} (a k : Fin n → ℝ) (j : Fin n) :
    cwBackground a k j 0 0 = (a j : ℂ) := by
  simp [cwBackground]

/-- Diagonal phase gauge matrix
$\mathbf{G}(x,t) = \mathrm{diag}(1, \mathrm{e}^{\mathrm{i}\varphi_1},
\ldots, \mathrm{e}^{\mathrm{i}\varphi_n})$ of order $n + 1$. -/
def gaugeMatrix {n : ℕ} (a k : Fin n → ℝ) (x t : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (Fin.cases (1 : ℂ) fun j ↦
    Complex.exp (Complex.I * (cwPhase (k j) (cwFrequency a k j) x t : ℂ)))

lemma gaugeMatrix_def {n : ℕ} (a k : Fin n → ℝ) (x t : ℝ) :
    gaugeMatrix a k x t =
      Matrix.diagonal (Fin.cases (1 : ℂ) fun j ↦
        Complex.exp (Complex.I * (cwPhase (k j) (cwFrequency a k j) x t : ℂ))) :=
  rfl

@[simp]
lemma gaugeMatrix_zero {n : ℕ} (a k : Fin n → ℝ) :
    gaugeMatrix a k 0 0 = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;> simp [gaugeMatrix]
  · simp [gaugeMatrix, hij]

/-- Constant-coefficient Lax spectral matrix $\mathbf{H} = \lambda_0 \sigma_3 +
\begin{pmatrix} 0 & \mathbf{a}^{\mathrm{T}} \\ \mathbf{a} & -\mathbf{K} \end{pmatrix}$ of order
$n + 1$. -/
def laxH {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases lam0 (fun j' ↦ (a j' : ℂ)) j)
      (fun i' ↦ Fin.cases (a i' : ℂ)
        (fun j' ↦ if i' = j' then -lam0 - (k i' : ℂ) else 0) j)
      i

lemma laxH_def {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ) :
    laxH a k lam0 =
      Matrix.of fun i j ↦
        Fin.cases
          (Fin.cases lam0 (fun j' ↦ (a j' : ℂ)) j)
          (fun i' ↦ Fin.cases (a i' : ℂ)
            (fun j' ↦ if i' = j' then -lam0 - (k i' : ℂ) else 0) j)
          i :=
  rfl

@[simp]
lemma laxH_zero_zero {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ) :
    laxH a k lam0 0 0 = lam0 := rfl

@[simp]
lemma laxH_zero_succ {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ) (j : Fin n) :
    laxH a k lam0 0 j.succ = (a j : ℂ) := rfl

@[simp]
lemma laxH_succ_zero {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ) (i : Fin n) :
    laxH a k lam0 i.succ 0 = (a i : ℂ) := rfl

@[simp]
lemma laxH_succ_succ {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ) (i j : Fin n) :
    laxH a k lam0 i.succ j.succ = if i = j then -lam0 - (k i : ℂ) else 0 := rfl

/-- Temporal coefficient matrix $\mathbf{T}_{\mathrm{Lax}} = \mathrm{i}\left[\frac{1}{2}
\mathbf{H}^2 + \lambda_0 \mathbf{H} - \left(|\mathbf{a}|^2 + \frac{1}{2}\lambda_0^2\right)
\mathbb{I}_{n+1}\right]$ of the gauge-transformed Lax pair. -/
def laxTimeMatrix {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Complex.I • ((1 / 2 : ℂ) • (laxH a k lam0 * laxH a k lam0) + lam0 • laxH a k lam0 -
    (((∑ m : Fin n, (a m) ^ 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * lam0 ^ 2) • (1 : Matrix _ _ ℂ))

lemma laxTimeMatrix_def {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ) :
    laxTimeMatrix a k lam0 =
      Complex.I • ((1 / 2 : ℂ) • (laxH a k lam0 * laxH a k lam0) + lam0 • laxH a k lam0 -
        (((∑ m : Fin n, (a m) ^ 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * lam0 ^ 2) •
          (1 : Matrix _ _ ℂ)) :=
  rfl

/-- Predicate asserting that $\Phi(x,t)$ is the fundamental matrix solution of the
gauge-transformed Lax pair with $\Phi(0,0) = \mathbb{I}_{n+1}$, $\partial_x \Phi = \mathrm{i}
\mathbf{H}\Phi$, and $\partial_t \Phi = \mathbf{T}_{\mathrm{Lax}}\Phi$. -/
def isLaxFundamentalSolution {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ)
    (Phi : ℝ → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  Phi 0 0 = 1 ∧
  (∀ i j x t, HasDerivAt (fun ξ ↦ Phi ξ t i j)
    ((Complex.I • laxH a k lam0 * Phi x t) i j) x) ∧
  (∀ i j x t, HasDerivAt (fun τ ↦ Phi x τ i j)
    ((laxTimeMatrix a k lam0 * Phi x t) i j) t)

lemma isLaxFundamentalSolution_def {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ)
    (Phi : ℝ → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    isLaxFundamentalSolution a k lam0 Phi ↔
      Phi 0 0 = 1 ∧
      (∀ i j x t, HasDerivAt (fun ξ ↦ Phi ξ t i j)
        ((Complex.I • laxH a k lam0 * Phi x t) i j) x) ∧
      (∀ i j x t, HasDerivAt (fun τ ↦ Phi x τ i j)
        ((laxTimeMatrix a k lam0 * Phi x t) i j) t) :=
  Iff.rfl

/-- Single-fold Darboux transformation $q_j(x,t) = q_{0j}(x,t) - 4\mathrm{i}\,\mathrm{Im}(\lambda_0)
\frac{\Psi_{j+1} \Psi_1^*}{\Psi^\dag \Psi}$ generated by $\Psi(x,t) = \mathbf{G}(x,t)\Phi(x,t)
\mathbf{c}$. -/
def darbouxTransform {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ)
    (Phi : ℝ → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (c : Fin (n + 1) → ℂ) (j : Fin n) (x t : ℝ) : ℂ :=
  let psi := (gaugeMatrix a k x t * Phi x t).mulVec c
  cwBackground a k j x t -
    4 * Complex.I * (lam0.im : ℂ) *
      (psi j.succ * star (psi 0)) / ((vecNormSq psi : ℝ) : ℂ)

lemma darbouxTransform_def {n : ℕ} (a k : Fin n → ℝ) (lam0 : ℂ)
    (Phi : ℝ → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (c : Fin (n + 1) → ℂ) (j : Fin n) (x t : ℝ) :
    darbouxTransform a k lam0 Phi c j x t =
      let psi := (gaugeMatrix a k x t * Phi x t).mulVec c
      cwBackground a k j x t -
        4 * Complex.I * (lam0.im : ℂ) *
          (psi j.succ * star (psi 0)) / ((vecNormSq psi : ℝ) : ℂ) :=
  rfl

/-- Characteristic rational function $P(\chi) = 2\lambda_0 - \mathrm{i}\chi + \sum_{j=1}^n
\frac{a_j^2}{\mathrm{i}\chi + k_j}$ governing eigenvalues $\mathrm{i}\chi - \lambda_0$ of
$\mathbf{H}$. -/
def charRational {n : ℕ} (a k : Fin n → ℝ) (lam0 χ : ℂ) : ℂ :=
  2 * lam0 - Complex.I * χ +
    ∑ j : Fin n, ((a j : ℂ) ^ 2) / (Complex.I * χ + (k j : ℂ))

lemma charRational_def {n : ℕ} (a k : Fin n → ℝ) (lam0 χ : ℂ) :
    charRational a k lam0 χ =
      2 * lam0 - Complex.I * χ +
        ∑ j : Fin n, ((a j : ℂ) ^ 2) / (Complex.I * χ + (k j : ℂ)) :=
  rfl

/-- Normalized $s$-th derivative expression $P^{(s)}(\chi) = \delta_{s,1} + \sum_{j=1}^n
\frac{a_j^2}{(\mathrm{i}\chi + k_j)^{s+1}}$ ($s \ge 1$) for maximal root multiplicity. -/
def charRationalDeriv {n : ℕ} (a k : Fin n → ℝ) (s : ℕ) (χ : ℂ) : ℂ :=
  (if s = 1 then (1 : ℂ) else 0) +
    ∑ j : Fin n, ((a j : ℂ) ^ 2) / ((Complex.I * χ + (k j : ℂ)) ^ (s + 1))

lemma charRationalDeriv_def {n : ℕ} (a k : Fin n → ℝ) (s : ℕ) (χ : ℂ) :
    charRationalDeriv a k s χ =
      (if s = 1 then (1 : ℂ) else 0) +
        ∑ j : Fin n, ((a j : ℂ) ^ 2) / ((Complex.I * χ + (k j : ℂ)) ^ (s + 1)) :=
  rfl

/-- Maximal-multiplicity phase angle $\theta_j = \frac{\pi (j + 1)}{n + 1}$ for $j \in
\{0, \ldots, n - 1\}$ (1-indexed $j \in \{1, \ldots, n\}$). -/
def thetaParam (n : ℕ) (j : Fin n) : ℝ :=
  Real.pi * ((j.val : ℝ) + 1) / ((n : ℝ) + 1)

lemma thetaParam_def (n : ℕ) (j : Fin n) :
    thetaParam n j = Real.pi * ((j.val : ℝ) + 1) / ((n : ℝ) + 1) := rfl

/-- Maximal-multiplicity CW background amplitude $a_j = \csc \theta_j = (\sin \theta_j)^{-1}$. -/
def ampParam (n : ℕ) (j : Fin n) : ℝ :=
  1 / Real.sin (thetaParam n j)

lemma ampParam_def (n : ℕ) (j : Fin n) :
    ampParam n j = 1 / Real.sin (thetaParam n j) := rfl

/-- Maximal-multiplicity CW background wavenumber $k_j = \cot \theta_j = \cos\theta_j /
\sin\theta_j$. -/
def waveNumParam (n : ℕ) (j : Fin n) : ℝ :=
  Real.cos (thetaParam n j) / Real.sin (thetaParam n j)

lemma waveNumParam_def (n : ℕ) (j : Fin n) :
    waveNumParam n j = Real.cos (thetaParam n j) / Real.sin (thetaParam n j) := rfl

/-- Spectral parameter $\lambda_0 = \frac{\mathrm{i}}{2}(n + 1)$ yielding an $(n+1)$-fold root at
$\chi_0 = 1$. -/
def spectralParam (n : ℕ) : ℂ :=
  Complex.I * ((n : ℂ) + 1) / 2

lemma spectralParam_def (n : ℕ) :
    spectralParam n = Complex.I * ((n : ℂ) + 1) / 2 := rfl

/-- Maximal-multiplicity CW background $q_{0j}(x,t)$ with $a_j = \csc\theta_j$ and
$k_j = \cot\theta_j$. -/
def bgBackground (n : ℕ) : Fin n → ℝ → ℝ → ℂ :=
  cwBackground (ampParam n) (waveNumParam n)

lemma bgBackground_def (n : ℕ) :
    bgBackground n = cwBackground (ampParam n) (waveNumParam n) := rfl

/-- Nilpotent spectral shift matrix
$\mathbf{B} = \begin{pmatrix} \mathrm{i}n & \mathbf{a}^{\mathrm{T}} \\
\mathbf{a} & -\mathrm{i}\mathbb{I}_n - \mathbf{K} \end{pmatrix}$ of order $n + 1$. -/
def matrixB (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.cases
      (Fin.cases (Complex.I * (n : ℂ)) (fun j' ↦ (ampParam n j' : ℂ)) j)
      (fun i' ↦ Fin.cases (ampParam n i' : ℂ)
        (fun j' ↦ if i' = j' then -Complex.I - (waveNumParam n i' : ℂ) else 0) j)
      i

lemma matrixB_def (n : ℕ) :
    matrixB n =
      Matrix.of fun i j ↦
        Fin.cases
          (Fin.cases (Complex.I * (n : ℂ)) (fun j' ↦ (ampParam n j' : ℂ)) j)
          (fun i' ↦ Fin.cases (ampParam n i' : ℂ)
            (fun j' ↦ if i' = j' then -Complex.I - (waveNumParam n i' : ℂ) else 0) j)
          i :=
  rfl

@[simp]
lemma matrixB_zero_zero (n : ℕ) :
    matrixB n 0 0 = Complex.I * (n : ℂ) := rfl

@[simp]
lemma matrixB_zero_succ (n : ℕ) (j : Fin n) :
    matrixB n 0 j.succ = (ampParam n j : ℂ) := rfl

@[simp]
lemma matrixB_succ_zero (n : ℕ) (i : Fin n) :
    matrixB n i.succ 0 = (ampParam n i : ℂ) := rfl

@[simp]
lemma matrixB_succ_succ (n : ℕ) (i j : Fin n) :
    matrixB n i.succ j.succ =
      if i = j then -Complex.I - (waveNumParam n i : ℂ) else 0 := rfl

/-- Matrix polynomial propagator $\mathbf{A}(x,t) = \sum_{s=0}^n \sum_{m=0}^{\lfloor n/2 \rfloor}
\frac{(\mathrm{i}x - t)^s (\mathrm{i}t)^m}{2^m s!\, m!} \mathbf{B}^{s + 2m}$. -/
def matrixA (n : ℕ) (x t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n / 2 + 1),
    (((Complex.I * (x : ℂ) - (t : ℂ)) ^ s * (Complex.I * (t : ℂ)) ^ m) /
      ((2 : ℂ) ^ m * (Nat.factorial s : ℂ) * (Nat.factorial m : ℂ))) •
      (matrixB n ^ (s + 2 * m))

lemma matrixA_def (n : ℕ) (x t : ℝ) :
    matrixA n x t =
      ∑ s ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n / 2 + 1),
        (((Complex.I * (x : ℂ) - (t : ℂ)) ^ s * (Complex.I * (t : ℂ)) ^ m) /
          ((2 : ℂ) ^ m * (Nat.factorial s : ℂ) * (Nat.factorial m : ℂ))) •
          (matrixB n ^ (s + 2 * m)) :=
  rfl

/-- Generalized eigenvector $\mathbf{s}_\ell = (\delta_{\ell,0}, a_1 / (\mathrm{i}+k_1)^{\ell+1},
\ldots, a_n / (\mathrm{i}+k_n)^{\ell+1})^{\mathrm{T}}$ of $\mathbf{B}$ for $\ell \in
\{0, \ldots, n\}$. -/
def genEigenvector (n : ℕ) (ell : Fin (n + 1)) : Fin (n + 1) → ℂ :=
  Fin.cases (if ell.val = 0 then (1 : ℂ) else 0) fun j ↦
    (ampParam n j : ℂ) / ((Complex.I + (waveNumParam n j : ℂ)) ^ (ell.val + 1))

lemma genEigenvector_def (n : ℕ) (ell : Fin (n + 1)) :
    genEigenvector n ell =
      Fin.cases (if ell.val = 0 then (1 : ℂ) else 0) fun j ↦
        (ampParam n j : ℂ) / ((Complex.I + (waveNumParam n j : ℂ)) ^ (ell.val + 1)) :=
  rfl

@[simp]
lemma genEigenvector_zero (n : ℕ) (ell : Fin (n + 1)) :
    genEigenvector n ell 0 = if ell.val = 0 then 1 else 0 := rfl

@[simp]
lemma genEigenvector_succ (n : ℕ) (ell : Fin (n + 1)) (j : Fin n) :
    genEigenvector n ell j.succ =
      (ampParam n j : ℂ) / ((Complex.I + (waveNumParam n j : ℂ)) ^ (ell.val + 1)) := rfl

/-- Phase factor $\varepsilon_\ell \in \{1, \mathrm{i}\}$ equal to $1$ for even $\ell$ and
$\mathrm{i}$ for odd $\ell$. -/
def ptPhaseFactor (ell : ℕ) : ℂ :=
  if Even ell then 1 else Complex.I

lemma ptPhaseFactor_def (ell : ℕ) :
    ptPhaseFactor ell = if Even ell then 1 else Complex.I := rfl

@[simp]
lemma ptPhaseFactor_even {ell : ℕ} (h : Even ell) : ptPhaseFactor ell = 1 := by
  simp [ptPhaseFactor, h]

@[simp]
lemma ptPhaseFactor_odd {ell : ℕ} (h : Odd ell) : ptPhaseFactor ell = Complex.I := by
  simp [ptPhaseFactor, Nat.not_even_iff_odd.mpr h]

/-- $\mathcal{PT}$-symmetric parameter vector $\mathbf{c} = \sum_{\ell=0}^n \varepsilon_\ell
\alpha_\ell \mathbf{s}_\ell$ parameterized by real coefficients $\alpha_\ell \in \mathbb{R}$. -/
def ptCoeff (n : ℕ) (alpha : Fin (n + 1) → ℝ) : Fin (n + 1) → ℂ :=
  fun i ↦ ∑ ell : Fin (n + 1),
    ptPhaseFactor ell.val * (alpha ell : ℂ) * genEigenvector n ell i

lemma ptCoeff_def (n : ℕ) (alpha : Fin (n + 1) → ℝ) :
    ptCoeff n alpha =
      fun i ↦ ∑ ell : Fin (n + 1),
        ptPhaseFactor ell.val * (alpha ell : ℂ) * genEigenvector n ell i :=
  rfl

/-- General $n$-component rational rogue wave solution $q_j(x,t) = q_{0j}(x,t)\left[1 -
\frac{2\mathrm{i}(n+1)}{a_j}\frac{(\mathbf{A}\mathbf{c})_{j+1} (\mathbf{A}\mathbf{c})_1^*}
{(\mathbf{A}\mathbf{c})^\dag (\mathbf{A}\mathbf{c})}\right]$. -/
def vectorRationalRW (n : ℕ) (c : Fin (n + 1) → ℂ) (j : Fin n) (x t : ℝ) : ℂ :=
  let ac := (matrixA n x t).mulVec c
  bgBackground n j x t *
    (1 - (2 * Complex.I * ((n : ℂ) + 1) / (ampParam n j : ℂ)) *
      (ac j.succ * star (ac 0)) / ((vecNormSq ac : ℝ) : ℂ))

lemma vectorRationalRW_def (n : ℕ) (c : Fin (n + 1) → ℂ) (j : Fin n) (x t : ℝ) :
    vectorRationalRW n c j x t =
      let ac := (matrixA n x t).mulVec c
      bgBackground n j x t *
        (1 - (2 * Complex.I * ((n : ℂ) + 1) / (ampParam n j : ℂ)) *
          (ac j.succ * star (ac 0)) / ((vecNormSq ac : ℝ) : ℂ)) :=
  rfl

/-- Component-reversal parity operator $(\mathcal{P}\mathbf{v})_j = v_{n - 1 - j}$ on
$\mathbb{C}^n$. -/
def parityOp (n : ℕ) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ v j.rev

lemma parityOp_def (n : ℕ) (v : Fin n → ℂ) :
    parityOp n v = fun j ↦ v j.rev := rfl

@[simp]
lemma parityOp_apply (n : ℕ) (v : Fin n → ℂ) (j : Fin n) :
    parityOp n v j = v j.rev := rfl

/-- Extended parity operator $\widehat{\mathcal{P}} = \begin{pmatrix} 1 & 0 \\ 0 & -\mathcal{P}
\end{pmatrix}$ on $\mathbb{C}^{n+1}$. -/
def extParityOp (n : ℕ) (c : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  Fin.cases (c 0) fun j ↦ -c j.rev.succ

lemma extParityOp_def (n : ℕ) (c : Fin (n + 1) → ℂ) :
    extParityOp n c = Fin.cases (c 0) fun j ↦ -c j.rev.succ := rfl

@[simp]
lemma extParityOp_zero (n : ℕ) (c : Fin (n + 1) → ℂ) :
    extParityOp n c 0 = c 0 := rfl

@[simp]
lemma extParityOp_succ (n : ℕ) (c : Fin (n + 1) → ℂ) (j : Fin n) :
    extParityOp n c j.succ = -c j.rev.succ := rfl

/-- Parity-time ($\mathcal{PT}$) operator $(\mathcal{PT}\mathbf{q})_j(x,t) =
q_{n - 1 - j}(x, -t)^*$. -/
def ptOp (n : ℕ) (q : Fin n → ℝ → ℝ → ℂ) (j : Fin n) (x t : ℝ) : ℂ :=
  star (q j.rev x (-t))

lemma ptOp_def (n : ℕ) (q : Fin n → ℝ → ℝ → ℂ) (j : Fin n) (x t : ℝ) :
    ptOp n q j x t = star (q j.rev x (-t)) := rfl

@[simp]
lemma ptOp_apply (n : ℕ) (q : Fin n → ℝ → ℝ → ℂ) (j : Fin n) (x t : ℝ) :
    ptOp n q j x t = star (q j.rev x (-t)) := rfl

/-- Predicate asserting that an $n$-component field $\mathbf{q}(x,t)$ is $\mathcal{PT}$-symmetric:
$\mathcal{PT}\mathbf{q} = \mathbf{q}$. -/
def IsPTSymmetric (n : ℕ) (q : Fin n → ℝ → ℝ → ℂ) : Prop :=
  ∀ j x t, ptOp n q j x t = q j x t

lemma isPTSymmetric_def (n : ℕ) (q : Fin n → ℝ → ℝ → ℂ) :
    IsPTSymmetric n q ↔ ∀ j x t, ptOp n q j x t = q j x t :=
  Iff.rfl

end

end

end Papers.arxiv_2012_15538
