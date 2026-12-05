module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek M. Vyas, Dibyendu Roy, "Topological
   aspects of periodically driven non-Hermitian Su-Schrieffer-Heeger model", arXiv:2011.06947
   (v3), https://arxiv.org/abs/2011.06947, DOI: https://doi.org/10.1103/PhysRevB.103.075441.
   Original paper copyright (c) 2020-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for the Periodically Driven Non-Hermitian SSH Model

Core matrix Hamiltonians, chiral and translation operators, $k$-space Bloch eigenstates,
bi-orthonormal Pancharatnam–Zak geometric phases, and Sambe–Floquet operators for the
periodically driven non-Hermitian Su–Schrieffer–Heeger (SSH) model.

## Main declarations

- `Papers.arxiv_2011_06947.sshHamiltonianGen`: General real-space non-Hermitian SSH Hamiltonian
  with hoppings $v_1, v_2, w_1, w_2$ and boundary parameter $l$.
- `Papers.arxiv_2011_06947.sshHamiltonian`: Specialized non-Hermitian SSH Hamiltonian with
  $v_1 = v_2 = v$, $w_1 = w$, and $w_2 = w e^\theta$.
- `Papers.arxiv_2011_06947.chiralOp`: Sublattice chiral symmetry operator $\Sigma$.
- `Papers.arxiv_2011_06947.cellShiftOp`: Periodic unit-cell translation operator $T(a)$.
- `Papers.arxiv_2011_06947.blochHamiltonian`: Two-band $k$-space Bloch Hamiltonian $H(k)$.
- `Papers.arxiv_2011_06947.bandEnergy`, `Papers.arxiv_2011_06947.leftBlochVec`,
  `Papers.arxiv_2011_06947.rightBlochVec`: Complex energy eigenvalues and bi-orthonormal
  left/right eigenvectors.
- `Papers.arxiv_2011_06947.zakPhase2Pi`, `Papers.arxiv_2011_06947.zakPhase4Pi`: Gauge-invariant
  bi-orthonormal Pancharatnam–Zak geometric phases over $2\pi$ and $4\pi$ loops.
- `Papers.arxiv_2011_06947.drivenSSHHamiltonian`, `Papers.arxiv_2011_06947.sambeInner`,
  `Papers.arxiv_2011_06947.floquetBlochBlock`, `Papers.arxiv_2011_06947.effFloquetHamiltonian`:
  Time-periodic driven Hamiltonian, Sambe inner product, Floquet–Bloch Fourier blocks, and
  high-frequency effective Hamiltonian.

## Source correspondence

- `DrivenNonHerSSH7.tex` (`arXiv:2011.06947v3`) Section 2, Eqs. (1)–(2) (lines 47–59):
  real-space Hamiltonian, chiral operator $\Sigma$, translation operator $T(a)$, and
  non-Hermitian parametrization.
- `DrivenNonHerSSH7.tex` Section 2.1, Eqs. (3)–(11) (lines 60–152): $k$-space Hamiltonian,
  bi-orthonormal eigenstates, and Pancharatnam–Zak geometric phases.
- `DrivenNonHerSSH7.tex` Section 2.2, Eqs. (15)–(23) (lines 193–256) and Appendix,
  Eqs. (39)–(41) (lines 434–453): determinant ratio $r$ and topological phase classification.
- `DrivenNonHerSSH7.tex` Section 3, Eqs. (24)–(38) (lines 262–393): periodically driven
  Hamiltonian, Sambe inner product, Floquet–Bloch Fourier blocks, high-frequency effective
  Hamiltonian, and instantaneous adiabatic Hamiltonian.

## Formalization notes

In `DrivenNonHerSSH7.tex` Section 3, Eq. (30) (lines 304–310), the off-diagonal entries of
$[\mathcal{H}_{m',m}(k)]$ omit the Kronecker delta $\delta_{m',m}$ multiplying the
time-independent intracell hopping $v$. Both the exact Sambe integral (`floquetBlochBlock`) and
the unguarded source expression (`floquetBlochBlockSource`) are defined here to formalize the
exact identity and record the discrepancy.
-/

namespace Papers.arxiv_2011_06947

open Complex Matrix
open scoped Real

public section

/-- Topological phase labels of the non-Hermitian SSH model. -/
inductive TopologicalPhase : Type
  | trivialInsulator
  | nontrivialInsulator
  | mobiusMetal
  deriving DecidableEq, Repr

/-- Classifies the topological phase of the non-Hermitian SSH model in terms of the hopping
ratio `κ` and non-Hermiticity parameter `θ`. -/
noncomputable def classifyPhase (κ θ : ℝ) : TopologicalPhase :=
  if |κ| < Real.exp (-θ) then .trivialInsulator
  else if 1 < |κ| then .nontrivialInsulator
  else .mobiusMetal

/-- The `N × N` block encoding `B`-to-`A` hoppings (`v₂` intracell, `w₁` intercell, `l * w₁`
boundary wrap-around) in the real-space SSH Hamiltonian. -/
def sshBlockAB (N : ℕ) (v₂ w₁ l : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    (if i = j then v₂ else 0) +
    (if i.1 = j.1 + 1 then w₁ else 0) +
    (if i.1 = 0 ∧ j.1 + 1 = N then l * w₁ else 0)

/-- The `N × N` block encoding `A`-to-`B` hoppings (`v₁` intracell, `w₂` intercell, `l * w₂`
boundary wrap-around) in the real-space SSH Hamiltonian. -/
def sshBlockBA (N : ℕ) (v₁ w₂ l : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    (if i = j then v₁ else 0) +
    (if j.1 = i.1 + 1 then w₂ else 0) +
    (if i.1 + 1 = N ∧ j.1 = 0 then l * w₂ else 0)

/-- General real-space non-Hermitian Su–Schrieffer–Heeger Hamiltonian `H` on `N` unit cells
(`Sum.inl n` = `|n, A⟩`, `Sum.inr n` = `|n, B⟩`) with complex hoppings `v₁, v₂, w₁, w₂` and
boundary interpolation parameter `l`. -/
def sshHamiltonianGen (N : ℕ) (v₁ v₂ w₁ w₂ l : ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks 0 (sshBlockAB N v₂ w₁ l) (sshBlockBA N v₁ w₂ l) 0

/-- Specialized real-space non-Hermitian SSH Hamiltonian with `v₁ = v₂ = v`, `w₁ = w`, and
`w₂ = w * exp θ` for real parameters `v, w, θ, l`. -/
noncomputable def sshHamiltonian (N : ℕ) (v w θ l : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  sshHamiltonianGen N (v : ℂ) (v : ℂ) (w : ℂ) ((w : ℂ) * Complex.exp (θ : ℂ)) (l : ℂ)

/-- Sublattice chiral symmetry operator `Σ = ∑_n (|n, A⟩⟨n, A| - |n, B⟩⟨n, B|)`. -/
def chiralOp (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0 0 (-1 : Matrix (Fin N) (Fin N) ℂ)

/-- Discrete unit-cell translation operator `T(a)` sending `|n, s⟩ ↦ |n + 1 mod N, s⟩`. -/
def cellShiftOp (N : ℕ) [NeZero N] : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  let shift : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ if i = j + 1 then 1 else 0
  Matrix.fromBlocks shift 0 0 shift

/-- Exact determinant ratio `Det H|_{OBC, N+1} / Det H|_{PBC, N}` for general parameters. -/
noncomputable def detRatioGen (N : ℕ) (v₁ v₂ w₁ w₂ : ℂ) : ℂ :=
  (sshHamiltonianGen (N + 1) v₁ v₂ w₁ w₂ 0).det / (sshHamiltonianGen N v₁ v₂ w₁ w₂ 1).det

/-- Large-`N` generalized open-boundary determinant ratio with boundary coupling `l = 1 / N`
on `N + 1` dimers versus periodic `N` dimers. -/
noncomputable def detRatioLargeNGen (N : ℕ) (v₁ v₂ w₁ w₂ : ℂ) : ℂ :=
  (sshHamiltonianGen (N + 1) v₁ v₂ w₁ w₂ (1 / (N : ℂ))).det /
    (sshHamiltonianGen N v₁ v₂ w₁ w₂ 1).det

/-- Rational scaling expression `R_N(ρ₁, φ₁, ρ₂, φ₂)` appearing in the large-`N` zero-mode
analysis. -/
noncomputable def largeNRatioModel (N : ℕ) (ρ₁ φ₁ ρ₂ φ₂ : ℝ) : ℂ :=
  -((1 - (1 / (N : ℂ)) * (ρ₁ : ℂ) ^ N * Complex.exp (Complex.I * N * φ₁)) *
      (1 - (1 / (N : ℂ)) * (ρ₂ : ℂ) ^ N * Complex.exp (Complex.I * N * φ₂))) /
    ((1 + (ρ₁ : ℂ) ^ N * Complex.exp (Complex.I * N * φ₁)) *
      (1 + (ρ₂ : ℂ) ^ N * Complex.exp (Complex.I * N * φ₂)))

/-- Upper-right entry `w * exp (i * k) + v` of the `k`-space Bloch Hamiltonian. -/
noncomputable def blochUpper (v w k : ℝ) : ℂ :=
  (w : ℂ) * Complex.exp (Complex.I * (k : ℂ)) + (v : ℂ)

/-- Lower-left entry `w * exp (θ - i * k) + v` of the `k`-space Bloch Hamiltonian. -/
noncomputable def blochLower (v w θ k : ℝ) : ℂ :=
  (w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) + (v : ℂ)

/-- Two-band `k`-space Bloch Hamiltonian `H(k)` of the non-Hermitian SSH model. -/
noncomputable def blochHamiltonian (v w θ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => blochUpper v w k
    | 1, 0 => blochLower v w θ k
    | _, _ => 0

/-- Principal complex band energy `E(k) = sqrt((w * exp(i * k) + v) * (w * exp(θ - i * k) + v))`. -/
noncomputable def bandEnergy (v w θ k : ℝ) : ℂ :=
  Complex.sqrt (blochUpper v w k * blochLower v w θ k)

/-- Upper (`s = true`, `+E(k)`) and lower (`s = false`, `-E(k)`) complex energy bands. -/
noncomputable def bandEnergyPM (s : Bool) (v w θ k : ℝ) : ℂ :=
  if s then bandEnergy v w θ k else -bandEnergy v w θ k

/-- Left Bloch eigenvector `Φ_±(k)` (row vector in `Fin 2 → ℂ`) with gauge phase `λ(k)`. -/
noncomputable def leftBlochVec (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) : Fin 2 → ℂ :=
  let pref := Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
  let sign : ℂ := if s then 1 else -1
  fun j ↦ match j with
    | 0 => pref
    | 1 => pref * (sign * bandEnergy v w θ k / blochLower v w θ k)

/-- Right Bloch eigenvector `Ψ_±(k)` (column vector in `Fin 2 → ℂ`) with gauge phase `λ(k)`. -/
noncomputable def rightBlochVec (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) : Fin 2 → ℂ :=
  let pref := Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)
  let sign : ℂ := if s then 1 else -1
  fun j ↦ match j with
    | 0 => pref
    | 1 => pref * (sign * bandEnergy v w θ k / blochUpper v w k)

/-- Bi-orthonormal pairing `Φ · Ψ = ∑_{j : Fin 2} Φ j * Ψ j` (without complex conjugation). -/
def biorthDot (Φ Ψ : Fin 2 → ℂ) : ℂ :=
  Φ 0 * Ψ 0 + Φ 1 * Ψ 1

/-- Discrete Pancharatnam–Zak cyclic overlap product along a grid `k_0, ..., k_M`. -/
def discretePancharatnamOverlap (M : ℕ) (uLeft uRight : ℕ → Fin 2 → ℂ) : ℂ :=
  biorthDot (uLeft 0) (uRight M) *
    ∏ j ∈ Finset.range M, biorthDot (uLeft (j + 1)) (uRight j)

/-- Continuum bi-orthonormal Pancharatnam–Zak geometric phase `γ_±(2π)` over one Brillouin
zone circuit `[0, 2π]`. -/
noncomputable def zakPhase2Pi (uLeft uRight : ℝ → Fin 2 → ℂ) : ℂ :=
  (Complex.arg (biorthDot (uLeft 0) (uRight (2 * Real.pi))) : ℂ) +
    Complex.I * ∫ k in (0 : ℝ)..(2 * Real.pi), biorthDot (uLeft k) (deriv uRight k)

/-- Continuum bi-orthonormal Pancharatnam–Zak geometric phase `γ(4π)` over a double Brillouin
zone circuit `[0, 4π]` (used in the Möbius metallic phase). -/
noncomputable def zakPhase4Pi (uLeft uRight : ℝ → Fin 2 → ℂ) : ℂ :=
  (Complex.arg (biorthDot (uLeft 0) (uRight (4 * Real.pi))) : ℂ) +
    Complex.I * ∫ k in (0 : ℝ)..(4 * Real.pi), biorthDot (uLeft k) (deriv uRight k)

/-- Sinusoidal external vector potential `A(t) = A₀ * sin (Ω * t)`. -/
noncomputable def vectorPotential (A₀ Ω t : ℝ) : ℝ :=
  A₀ * Real.sin (Ω * t)

/-- Periodically driven non-Hermitian SSH Hamiltonian `H_D(t)` minimally coupled to `A(t)`. -/
noncomputable def drivenSSHHamiltonian (N : ℕ) (v w θ l A₀ Ω t : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  let a := vectorPotential A₀ Ω t
  sshHamiltonianGen N (v : ℂ) (v : ℂ)
    ((w : ℂ) * Complex.exp (Complex.I * (a : ℂ)))
    ((w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (a : ℂ)))
    (l : ℂ)

/-- Sambe inner product `⟨⟨φ, ψ⟩⟩ = (1 / T) ∫_0^T ⟨φ(t), ψ(t)⟩ dt` with `T = 2π / Ω`. -/
noncomputable def sambeInner (Ω : ℝ) (φ ψ : ℝ → Fin 2 → ℂ) : ℂ :=
  (Ω / (2 * Real.pi) : ℂ) *
    ∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
      (star (φ t 0) * ψ t 0 + star (φ t 1) * ψ t 1)

/-- Exact `(m', m)` Floquet–Bloch Fourier block `⟨⟨m' | H_k(t) | m⟩⟩` expressed via Bessel
functions `J_{m - m'}(A₀)` and `J_{m' - m}(A₀)`. -/
noncomputable def floquetBlochBlock (v w θ A₀ Ω k : ℝ) (m' m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let δ : ℂ := if m' = m then 1 else 0
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(m' : ℂ) * (Ω : ℂ) * δ
    | 0, 1 => (v : ℂ) * δ + (w : ℂ) * Complex.exp (Complex.I * (k : ℂ)) *
        Complex.besselJ (m - m') (A₀ : ℂ)
    | 1, 0 => (v : ℂ) * δ + (w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) *
        Complex.besselJ (m' - m) (A₀ : ℂ)
    | 1, 1 => -(m' : ℂ) * (Ω : ℂ) * δ

/-- Off-diagonal expression from Eq. (30) of `DrivenNonHerSSH7.tex`, where `δ_{m',m}` on `v` is
omitted. -/
noncomputable def floquetBlochBlockSource (v w θ A₀ Ω k : ℝ) (m' m : ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let δ : ℂ := if m' = m then 1 else 0
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(m' : ℂ) * (Ω : ℂ) * δ
    | 0, 1 => (v : ℂ) + (w : ℂ) * Complex.exp (Complex.I * (k : ℂ)) *
        Complex.besselJ (m - m') (A₀ : ℂ)
    | 1, 0 => (v : ℂ) + (w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) *
        Complex.besselJ (m' - m) (A₀ : ℂ)
    | 1, 1 => -(m' : ℂ) * (Ω : ℂ) * δ

/-- High-frequency effective Floquet Hamiltonian `H_0(k) = H(k)|_{w ↦ w * J_0(A₀)}`. -/
noncomputable def effFloquetHamiltonian (v w θ A₀ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  blochHamiltonian v (w * Real.besselJ 0 A₀) θ k

/-- Instantaneous adiabatic Bloch Hamiltonian `H(k + A(φ))` at dimensionless phase `φ`. -/
noncomputable def instantaneousBlochHamiltonian (v w θ A₀ φ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  blochHamiltonian v w θ (k + A₀ * Real.sin φ)

lemma classifyPhase_def (κ θ : ℝ) :
    classifyPhase κ θ =
      if |κ| < Real.exp (-θ) then .trivialInsulator
      else if 1 < |κ| then .nontrivialInsulator
      else .mobiusMetal := by
  unfold classifyPhase; rfl

@[simp]
lemma sshBlockAB_apply (N : ℕ) (v₂ w₁ l : ℂ) (i j : Fin N) :
    sshBlockAB N v₂ w₁ l i j =
      (if i = j then v₂ else 0) +
      (if i.1 = j.1 + 1 then w₁ else 0) +
      (if i.1 = 0 ∧ j.1 + 1 = N then l * w₁ else 0) := by
  unfold sshBlockAB; rfl

@[simp]
lemma sshBlockBA_apply (N : ℕ) (v₁ w₂ l : ℂ) (i j : Fin N) :
    sshBlockBA N v₁ w₂ l i j =
      (if i = j then v₁ else 0) +
      (if j.1 = i.1 + 1 then w₂ else 0) +
      (if i.1 + 1 = N ∧ j.1 = 0 then l * w₂ else 0) := by
  unfold sshBlockBA; rfl

lemma sshHamiltonianGen_def (N : ℕ) (v₁ v₂ w₁ w₂ l : ℂ) :
    sshHamiltonianGen N v₁ v₂ w₁ w₂ l =
      Matrix.fromBlocks 0 (sshBlockAB N v₂ w₁ l) (sshBlockBA N v₁ w₂ l) 0 := by
  unfold sshHamiltonianGen; rfl

lemma sshHamiltonian_def (N : ℕ) (v w θ l : ℝ) :
    sshHamiltonian N v w θ l =
      sshHamiltonianGen N (v : ℂ) (v : ℂ) (w : ℂ) ((w : ℂ) * Complex.exp (θ : ℂ)) (l : ℂ) := by
  unfold sshHamiltonian; rfl

lemma chiralOp_def (N : ℕ) :
    chiralOp N =
      Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℂ) 0 0 (-1 : Matrix (Fin N) (Fin N) ℂ) := by
  unfold chiralOp; rfl

lemma cellShiftOp_def (N : ℕ) [NeZero N] :
    cellShiftOp N =
      let shift : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ if i = j + 1 then 1 else 0
      Matrix.fromBlocks shift 0 0 shift := by
  unfold cellShiftOp; rfl

lemma detRatioGen_def (N : ℕ) (v₁ v₂ w₁ w₂ : ℂ) :
    detRatioGen N v₁ v₂ w₁ w₂ =
      (sshHamiltonianGen (N + 1) v₁ v₂ w₁ w₂ 0).det /
        (sshHamiltonianGen N v₁ v₂ w₁ w₂ 1).det := by
  unfold detRatioGen; rfl

lemma detRatioLargeNGen_def (N : ℕ) (v₁ v₂ w₁ w₂ : ℂ) :
    detRatioLargeNGen N v₁ v₂ w₁ w₂ =
      (sshHamiltonianGen (N + 1) v₁ v₂ w₁ w₂ (1 / (N : ℂ))).det /
        (sshHamiltonianGen N v₁ v₂ w₁ w₂ 1).det := by
  unfold detRatioLargeNGen; rfl

lemma largeNRatioModel_def (N : ℕ) (ρ₁ φ₁ ρ₂ φ₂ : ℝ) :
    largeNRatioModel N ρ₁ φ₁ ρ₂ φ₂ =
      -((1 - (1 / (N : ℂ)) * (ρ₁ : ℂ) ^ N * Complex.exp (Complex.I * N * φ₁)) *
          (1 - (1 / (N : ℂ)) * (ρ₂ : ℂ) ^ N * Complex.exp (Complex.I * N * φ₂))) /
        ((1 + (ρ₁ : ℂ) ^ N * Complex.exp (Complex.I * N * φ₁)) *
          (1 + (ρ₂ : ℂ) ^ N * Complex.exp (Complex.I * N * φ₂))) := by
  unfold largeNRatioModel; rfl

lemma blochUpper_def (v w k : ℝ) :
    blochUpper v w k = (w : ℂ) * Complex.exp (Complex.I * (k : ℂ)) + (v : ℂ) := by
  unfold blochUpper; rfl

lemma blochLower_def (v w θ k : ℝ) :
    blochLower v w θ k =
      (w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) + (v : ℂ) := by
  unfold blochLower; rfl

lemma bandEnergy_def (v w θ k : ℝ) :
    bandEnergy v w θ k = Complex.sqrt (blochUpper v w k * blochLower v w θ k) := by
  unfold bandEnergy; rfl

lemma bandEnergyPM_def (s : Bool) (v w θ k : ℝ) :
    bandEnergyPM s v w θ k = if s then bandEnergy v w θ k else -bandEnergy v w θ k := by
  unfold bandEnergyPM; rfl

@[simp]
lemma biorthDot_apply (Φ Ψ : Fin 2 → ℂ) :
    biorthDot Φ Ψ = Φ 0 * Ψ 0 + Φ 1 * Ψ 1 := by
  unfold biorthDot; rfl

lemma discretePancharatnamOverlap_def (M : ℕ) (uLeft uRight : ℕ → Fin 2 → ℂ) :
    discretePancharatnamOverlap M uLeft uRight =
      biorthDot (uLeft 0) (uRight M) *
        ∏ j ∈ Finset.range M, biorthDot (uLeft (j + 1)) (uRight j) := by
  unfold discretePancharatnamOverlap; rfl

lemma zakPhase2Pi_def (uLeft uRight : ℝ → Fin 2 → ℂ) :
    zakPhase2Pi uLeft uRight =
      (Complex.arg (biorthDot (uLeft 0) (uRight (2 * Real.pi))) : ℂ) +
        Complex.I * ∫ k in (0 : ℝ)..(2 * Real.pi), biorthDot (uLeft k) (deriv uRight k) := by
  unfold zakPhase2Pi; rfl

lemma zakPhase4Pi_def (uLeft uRight : ℝ → Fin 2 → ℂ) :
    zakPhase4Pi uLeft uRight =
      (Complex.arg (biorthDot (uLeft 0) (uRight (4 * Real.pi))) : ℂ) +
        Complex.I * ∫ k in (0 : ℝ)..(4 * Real.pi), biorthDot (uLeft k) (deriv uRight k) := by
  unfold zakPhase4Pi; rfl

lemma vectorPotential_def (A₀ Ω t : ℝ) :
    vectorPotential A₀ Ω t = A₀ * Real.sin (Ω * t) := by
  unfold vectorPotential; rfl

lemma drivenSSHHamiltonian_def (N : ℕ) (v w θ l A₀ Ω t : ℝ) :
    drivenSSHHamiltonian N v w θ l A₀ Ω t =
      let a := vectorPotential A₀ Ω t
      sshHamiltonianGen N (v : ℂ) (v : ℂ)
        ((w : ℂ) * Complex.exp (Complex.I * (a : ℂ)))
        ((w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (a : ℂ)))
        (l : ℂ) := by
  unfold drivenSSHHamiltonian; rfl

lemma sambeInner_def (Ω : ℝ) (φ ψ : ℝ → Fin 2 → ℂ) :
    sambeInner Ω φ ψ =
      (Ω / (2 * Real.pi) : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi / Ω),
          (star (φ t 0) * ψ t 0 + star (φ t 1) * ψ t 1) := by
  unfold sambeInner; rfl

@[simp]
lemma floquetBlochBlock_zero_zero (v w θ A₀ Ω k : ℝ) (m' m : ℤ) :
    floquetBlochBlock v w θ A₀ Ω k m' m 0 0 =
      -(m' : ℂ) * (Ω : ℂ) * (if m' = m then 1 else 0) := by
  unfold floquetBlochBlock; rfl

@[simp]
lemma floquetBlochBlock_zero_one (v w θ A₀ Ω k : ℝ) (m' m : ℤ) :
    floquetBlochBlock v w θ A₀ Ω k m' m 0 1 =
      (v : ℂ) * (if m' = m then 1 else 0) +
        (w : ℂ) * Complex.exp (Complex.I * (k : ℂ)) * Complex.besselJ (m - m') (A₀ : ℂ) := by
  unfold floquetBlochBlock; rfl

@[simp]
lemma floquetBlochBlock_one_zero (v w θ A₀ Ω k : ℝ) (m' m : ℤ) :
    floquetBlochBlock v w θ A₀ Ω k m' m 1 0 =
      (v : ℂ) * (if m' = m then 1 else 0) +
        (w : ℂ) * Complex.exp ((θ : ℂ) - Complex.I * (k : ℂ)) *
          Complex.besselJ (m' - m) (A₀ : ℂ) := by
  unfold floquetBlochBlock; rfl

@[simp]
lemma floquetBlochBlock_one_one (v w θ A₀ Ω k : ℝ) (m' m : ℤ) :
    floquetBlochBlock v w θ A₀ Ω k m' m 1 1 =
      -(m' : ℂ) * (Ω : ℂ) * (if m' = m then 1 else 0) := by
  unfold floquetBlochBlock; rfl

@[simp]
lemma floquetBlochBlockSource_zero_one (v w θ A₀ Ω k : ℝ) (m' m : ℤ) :
    floquetBlochBlockSource v w θ A₀ Ω k m' m 0 1 =
      (v : ℂ) + (w : ℂ) * Complex.exp (Complex.I * (k : ℂ)) *
        Complex.besselJ (m - m') (A₀ : ℂ) := by
  unfold floquetBlochBlockSource; rfl

lemma effFloquetHamiltonian_def (v w θ A₀ k : ℝ) :
    effFloquetHamiltonian v w θ A₀ k = blochHamiltonian v (w * Real.besselJ 0 A₀) θ k := by
  unfold effFloquetHamiltonian; rfl

lemma instantaneousBlochHamiltonian_def (v w θ A₀ φ k : ℝ) :
    instantaneousBlochHamiltonian v w θ A₀ φ k = blochHamiltonian v w θ (k + A₀ * Real.sin φ) := by
  unfold instantaneousBlochHamiltonian; rfl

@[simp]
lemma sshHamiltonianGen_zero_zero (N : ℕ) (v₁ v₂ w₁ w₂ l : ℂ) (i j : Fin N) :
    sshHamiltonianGen N v₁ v₂ w₁ w₂ l (Sum.inl i) (Sum.inl j) = 0 := by
  unfold sshHamiltonianGen; simp

@[simp]
lemma sshHamiltonianGen_zero_one (N : ℕ) (v₁ v₂ w₁ w₂ l : ℂ) (i j : Fin N) :
    sshHamiltonianGen N v₁ v₂ w₁ w₂ l (Sum.inl i) (Sum.inr j) = sshBlockAB N v₂ w₁ l i j := by
  unfold sshHamiltonianGen; simp

@[simp]
lemma sshHamiltonianGen_one_zero (N : ℕ) (v₁ v₂ w₁ w₂ l : ℂ) (i j : Fin N) :
    sshHamiltonianGen N v₁ v₂ w₁ w₂ l (Sum.inr i) (Sum.inl j) = sshBlockBA N v₁ w₂ l i j := by
  unfold sshHamiltonianGen; simp

@[simp]
lemma sshHamiltonianGen_one_one (N : ℕ) (v₁ v₂ w₁ w₂ l : ℂ) (i j : Fin N) :
    sshHamiltonianGen N v₁ v₂ w₁ w₂ l (Sum.inr i) (Sum.inr j) = 0 := by
  unfold sshHamiltonianGen; simp

@[simp]
lemma blochHamiltonian_zero_zero (v w θ k : ℝ) : blochHamiltonian v w θ k 0 0 = 0 := by
  unfold blochHamiltonian; rfl

@[simp]
lemma blochHamiltonian_zero_one (v w θ k : ℝ) :
    blochHamiltonian v w θ k 0 1 = blochUpper v w k := by
  unfold blochHamiltonian; rfl

@[simp]
lemma blochHamiltonian_one_zero (v w θ k : ℝ) :
    blochHamiltonian v w θ k 1 0 = blochLower v w θ k := by
  unfold blochHamiltonian; rfl

@[simp]
lemma blochHamiltonian_one_one (v w θ k : ℝ) : blochHamiltonian v w θ k 1 1 = 0 := by
  unfold blochHamiltonian; rfl

@[simp]
lemma leftBlochVec_zero (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) :
    leftBlochVec s v w θ lam k 0 = Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ) := by
  unfold leftBlochVec; rfl

@[simp]
lemma leftBlochVec_one (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) :
    leftBlochVec s v w θ lam k 1 =
      (Complex.exp (Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
        ((if s then (1 : ℂ) else -1) * bandEnergy v w θ k / blochLower v w θ k) := by
  unfold leftBlochVec; rfl

@[simp]
lemma rightBlochVec_zero (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) :
    rightBlochVec s v w θ lam k 0 =
      Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ) := by
  unfold rightBlochVec; rfl

@[simp]
lemma rightBlochVec_one (s : Bool) (v w θ : ℝ) (lam : ℝ → ℝ) (k : ℝ) :
    rightBlochVec s v w θ lam k 1 =
      (Complex.exp (-Complex.I * (lam k : ℂ)) / (Real.sqrt 2 : ℂ)) *
        ((if s then (1 : ℂ) else -1) * bandEnergy v w θ k / blochUpper v w k) := by
  unfold rightBlochVec; rfl

end

end Papers.arxiv_2011_06947
