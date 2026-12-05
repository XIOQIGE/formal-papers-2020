module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ikram Ullah, Umar Hayat, Miguel D.
   Bustamante, "Image Encryption Using Elliptic Curves and Rossby/Drift Wave Triads",
   arXiv:2003.03394 (v1), https://arxiv.org/abs/2003.03394v1, DOI:
   https://doi.org/10.3390/e22040454. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

/-!
# Core Definitions for Rossby/Drift Wave Triads and Mordell Elliptic Curve Image Encryption

Shared mathematical carriers, differential operators, triad parameterizations, Mordell elliptic
curve models, encryption/decryption transformations, and security metrics for `arXiv:2003.03394v1`
(*Image Encryption Using Elliptic Curves and Rossby/Drift Wave Triads* by Ikram Ullah,
Umar Hayat, and Miguel D. Bustamante).

## Main declarations

- `Papers.arxiv_2003_03394.spatialLaplacian`, `linearizedCHMOp`, `jacobianVorticity`,
  `chmEquationOp`, `rossbyDispersion`, `rossbyWave`: barotropic vorticity /
  Charney–Hasegawa–Mima PDE operators and Rossby harmonic wave fields.
- `Papers.arxiv_2003_03394.WaveTriad`, `waveRatiosOfXYD`, `xydOfWaveVectors`,
  `xydOfWaveVectorsPrinted`, `koppRatios`, `hayatRatios`, `hayatRatiosPrinted`: resonant and
  quasi-resonant Rossby wave triads and rational elliptic-surface parameterizations.
- `Papers.arxiv_2003_03394.ParameterizedTriad`, `triadLe`: auxiliary-parameterized wave
  triads and their lexicographic ordering relation.
- `Papers.arxiv_2003_03394.ellipticCurveMod`, `mordellCurve`, `naturallyOrderedMordellPoints`,
  `naturalSBoxBytes`: Mordell elliptic curves over `ZMod p` and naturally ordered S-box bytes.
- `Papers.arxiv_2003_03394.prngSequence`, `encryptImage`, `decryptImage`,
  `shannonEntropyBits`, `imageNPCR`, `imageUACI`: pseudo-random byte generation, image
  encryption/decryption, and statistical/differential security metrics.

## Source correspondence

- Barotropic vorticity PDE and Rossby waves (`entropy-750414-english.tex:179-183`).
- Resonant/quasi-resonant triads (, `entropy-750414-english.tex:184-194`).
- Rational transformation (, , `entropy-750414-english.tex:196-208`).
- Kopp and Hayat et al. parameterizations (–,
  `entropy-750414-english.tex:210-224`).
- Elliptic and Mordell curves and natural ordering (, ,
  `entropy-750414-english.tex:226-246`).
- Ordering on quasi-resonant triads (`entropy-750414-english.tex:252-262`).
- Pseudo-random sequence, diffusion, confusion,
  and decryption (`entropy-750414-english.tex:398-556`).
- Security metrics: Shannon entropy, NPCR, and UACI (,
  `entropy-750414-english.tex:711-805`).

## Formalization Notes

Both as-printed and repaired variants are defined here for Equation, Equation, and Algorithm 3;
see `README.md#formalization-notes` for
full details and counterexamples.
-/

public section

namespace Papers.arxiv_2003_03394

open scoped BigOperators

/-! ### Barotropic Vorticity Equation and Rossby Harmonic Waves -/

/-- Two-dimensional spatial Laplacian $\partial_x^2 \psi + \partial_y^2 \psi$ of a time-dependent
scalar field $\psi(x, y, t)$. -/
noncomputable def spatialLaplacian (ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun x' ↦ deriv (fun x'' ↦ ψ x'' y t) x') x +
    deriv (fun y' ↦ deriv (fun y'' ↦ ψ x y'' t) y') y

lemma spatialLaplacian_def (ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    spatialLaplacian ψ x y t =
      deriv (fun x' ↦ deriv (fun x'' ↦ ψ x'' y t) x') x +
        deriv (fun y' ↦ deriv (fun y'' ↦ ψ x y'' t) y') y := by rfl

/-- Linearized Charney–Hasegawa–Mima operator
$\partial_t (\nabla^2 \psi - F \psi) + \gamma \partial_x \psi$. -/
noncomputable def linearizedCHMOp (F γ : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun t' ↦ spatialLaplacian ψ x y t' - F * ψ x y t') t +
    γ * deriv (fun x' ↦ ψ x' y t) x

lemma linearizedCHMOp_def (F γ : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    linearizedCHMOp F γ ψ x y t =
      deriv (fun t' ↦ spatialLaplacian ψ x y t' - F * ψ x y t') t +
        γ * deriv (fun x' ↦ ψ x' y t) x := by rfl

/-- Advective Jacobian nonlinearity
$(\partial_x \psi)(\partial_y \nabla^2 \psi) - (\partial_y \psi)(\partial_x \nabla^2 \psi)$. -/
noncomputable def jacobianVorticity (ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  deriv (fun x' ↦ ψ x' y t) x * deriv (fun y' ↦ spatialLaplacian ψ x y' t) y -
    deriv (fun y' ↦ ψ x y' t) y * deriv (fun x' ↦ spatialLaplacian ψ x' y t) x

lemma jacobianVorticity_def (ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    jacobianVorticity ψ x y t =
      deriv (fun x' ↦ ψ x' y t) x * deriv (fun y' ↦ spatialLaplacian ψ x y' t) y -
        deriv (fun y' ↦ ψ x y' t) y * deriv (fun x' ↦ spatialLaplacian ψ x' y t) x := by rfl

/-- Full nonlinear barotropic vorticity / Charney–Hasegawa–Mima differential operator. -/
noncomputable def chmEquationOp (F γ : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  linearizedCHMOp F γ ψ x y t + jacobianVorticity ψ x y t

lemma chmEquationOp_def (F γ : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    chmEquationOp F γ ψ x y t = linearizedCHMOp F γ ψ x y t + jacobianVorticity ψ x y t := by rfl

/-- Double $2\pi$-periodicity in the spatial coordinates $(x, y)$ at all times $t$. -/
def IsTwoPiDoublyPeriodic (ψ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, ψ (x + 2 * Real.pi) y t = ψ x y t ∧ ψ x (y + 2 * Real.pi) t = ψ x y t

@[simp]
lemma isTwoPiDoublyPeriodic_iff (ψ : ℝ → ℝ → ℝ → ℝ) :
    IsTwoPiDoublyPeriodic ψ ↔
      ∀ x y t : ℝ, ψ (x + 2 * Real.pi) y t = ψ x y t ∧ ψ x (y + 2 * Real.pi) t = ψ x y t := by
  rfl

/-- Rossby wave dispersion relation $\omega(k, l) = -\gamma k / (k^2 + l^2 + F)$. -/
noncomputable def rossbyDispersion (F γ : ℝ) (k l : ℤ) : ℝ :=
  -γ * (k : ℝ) / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2 + F)

lemma rossbyDispersion_def (F γ : ℝ) (k l : ℤ) :
    rossbyDispersion F γ k l = -γ * (k : ℝ) / ((k : ℝ) ^ 2 + (l : ℝ) ^ 2 + F) := by rfl

/-- Rational dispersion frequency $\omega(k, l) = k / (k^2 + l^2)$ for $\gamma = -1$ and $F = 0$. -/
def triadDispersionRat (k l : ℤ) : ℚ :=
  (k : ℚ) / ((k : ℚ) ^ 2 + (l : ℚ) ^ 2)

lemma triadDispersionRat_def (k l : ℤ) :
    triadDispersionRat k l = (k : ℚ) / ((k : ℚ) ^ 2 + (l : ℚ) ^ 2) := by rfl

/-- Parameterized Rossby harmonic wave $\psi_{(k,l)}(x, y, t) = \Re(A e^{i(kx + ly - \omega t)})$.
-/
noncomputable def rossbyWave (F γ : ℝ) (A : ℂ) (k l : ℤ) (x y t : ℝ) : ℝ :=
  (A * Complex.exp
    (Complex.I * (((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t : ℝ) : ℂ))).re

lemma rossbyWave_def (F γ : ℝ) (A : ℂ) (k l : ℤ) (x y t : ℝ) :
    rossbyWave F γ A k l x y t =
      (A * Complex.exp
        (Complex.I * (((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t : ℝ) : ℂ))).re :=
  by rfl

/-! ### Resonant Triads, Rational Transformations, and Elliptic-Surface Parameterizations -/

/-- A triad of two-dimensional integer wavevectors $((k_1, l_1), (k_2, l_2), (k_3, l_3))$. -/
@[ext]
structure WaveTriad where
  /-- Zonal wavenumber of the first mode. -/
  k₁ : ℤ
  /-- Meridional wavenumber of the first mode. -/
  l₁ : ℤ
  /-- Zonal wavenumber of the second mode. -/
  k₂ : ℤ
  /-- Meridional wavenumber of the second mode. -/
  l₂ : ℤ
  /-- Zonal wavenumber of the third mode. -/
  k₃ : ℤ
  /-- Meridional wavenumber of the third mode. -/
  l₃ : ℤ
  deriving DecidableEq, Repr

/-- Non-vanishing of all three wavevectors $(k_i, l_i) \neq (0, 0)$ so $k_i^2 + l_i^2 > 0$. -/
def WaveTriad.IsNonzeroModes (Δ : WaveTriad) : Prop :=
  (Δ.k₁, Δ.l₁) ≠ (0, 0) ∧ (Δ.k₂, Δ.l₂) ≠ (0, 0) ∧ (Δ.k₃, Δ.l₃) ≠ (0, 0)

@[simp]
lemma WaveTriad.isNonzeroModes_iff (Δ : WaveTriad) :
    Δ.IsNonzeroModes ↔
      (Δ.k₁, Δ.l₁) ≠ (0, 0) ∧ (Δ.k₂, Δ.l₂) ≠ (0, 0) ∧ (Δ.k₃, Δ.l₃) ≠ (0, 0) := by rfl

/-- Linear wavevector resonance condition $k_1 + k_2 = k_3$ and $l_1 + l_2 = l_3$. -/
def WaveTriad.IsWavevectorSum (Δ : WaveTriad) : Prop :=
  Δ.k₁ + Δ.k₂ = Δ.k₃ ∧ Δ.l₁ + Δ.l₂ = Δ.l₃

@[simp]
lemma WaveTriad.isWavevectorSum_iff (Δ : WaveTriad) :
    Δ.IsWavevectorSum ↔ Δ.k₁ + Δ.k₂ = Δ.k₃ ∧ Δ.l₁ + Δ.l₂ = Δ.l₃ := by rfl

/-- Rational frequency mismatch $\omega_1 + \omega_2 - \omega_3$ for $\gamma = -1, F = 0$. -/
def WaveTriad.detuningMismatch (Δ : WaveTriad) : ℚ :=
  triadDispersionRat Δ.k₁ Δ.l₁ + triadDispersionRat Δ.k₂ Δ.l₂ - triadDispersionRat Δ.k₃ Δ.l₃

lemma WaveTriad.detuningMismatch_def (Δ : WaveTriad) :
    Δ.detuningMismatch =
      triadDispersionRat Δ.k₁ Δ.l₁ + triadDispersionRat Δ.k₂ Δ.l₂ -
        triadDispersionRat Δ.k₃ Δ.l₃ := by rfl

/-- Exact resonant Rossby wave triad with $k_3 > 0$ and $\omega_1 + \omega_2 = \omega_3$. -/
def WaveTriad.IsResonant (Δ : WaveTriad) : Prop :=
  Δ.IsNonzeroModes ∧ Δ.IsWavevectorSum ∧ Δ.detuningMismatch = 0 ∧ 0 < Δ.k₃

@[simp]
lemma WaveTriad.isResonant_iff (Δ : WaveTriad) :
    Δ.IsResonant ↔ Δ.IsNonzeroModes ∧ Δ.IsWavevectorSum ∧ Δ.detuningMismatch = 0 ∧ 0 < Δ.k₃ :=
  by rfl

/-- Quasi-resonant Rossby wave triad with $|\omega_1 + \omega_2 - \omega_3| \le \delta^{-1}$ and
$k_3 > 0$. -/
def WaveTriad.IsQuasiResonant (δ : ℚ) (Δ : WaveTriad) : Prop :=
  Δ.IsNonzeroModes ∧ Δ.IsWavevectorSum ∧ |Δ.detuningMismatch| ≤ δ⁻¹ ∧ 0 < Δ.k₃

@[simp]
lemma WaveTriad.isQuasiResonant_iff (δ : ℚ) (Δ : WaveTriad) :
    Δ.IsQuasiResonant δ ↔
      Δ.IsNonzeroModes ∧ Δ.IsWavevectorSum ∧ |Δ.detuningMismatch| ≤ δ⁻¹ ∧ 0 < Δ.k₃ := by rfl

/-- Closed box bound $|k_i| \le L$ and $|l_i| \le L$ for $i = 1, 2, 3$. -/
def WaveTriad.InClosedBox (L : ℤ) (Δ : WaveTriad) : Prop :=
  |Δ.k₁| ≤ L ∧ |Δ.l₁| ≤ L ∧ |Δ.k₂| ≤ L ∧ |Δ.l₂| ≤ L ∧ |Δ.k₃| ≤ L ∧ |Δ.l₃| ≤ L

@[simp]
lemma WaveTriad.inClosedBox_iff (L : ℤ) (Δ : WaveTriad) :
    Δ.InClosedBox L ↔
      |Δ.k₁| ≤ L ∧ |Δ.l₁| ≤ L ∧ |Δ.k₂| ≤ L ∧ |Δ.l₂| ≤ L ∧ |Δ.k₃| ≤ L ∧ |Δ.l₃| ≤ L := by rfl

/-- Strict non-zero box bound $0 < |k_i| < L$ and $0 < |l_i| < L$ for $i = 1, 2, 3$. -/
def WaveTriad.InStrictBox (L : ℤ) (Δ : WaveTriad) : Prop :=
  (0 < |Δ.k₁| ∧ |Δ.k₁| < L) ∧ (0 < |Δ.l₁| ∧ |Δ.l₁| < L) ∧
    (0 < |Δ.k₂| ∧ |Δ.k₂| < L) ∧ (0 < |Δ.l₂| ∧ |Δ.l₂| < L) ∧
    (0 < |Δ.k₃| ∧ |Δ.k₃| < L) ∧ (0 < |Δ.l₃| ∧ |Δ.l₃| < L)

@[simp]
lemma WaveTriad.inStrictBox_iff (L : ℤ) (Δ : WaveTriad) :
    Δ.InStrictBox L ↔
      (0 < |Δ.k₁| ∧ |Δ.k₁| < L) ∧ (0 < |Δ.l₁| ∧ |Δ.l₁| < L) ∧
        (0 < |Δ.k₂| ∧ |Δ.k₂| < L) ∧ (0 < |Δ.l₂| ∧ |Δ.l₂| < L) ∧
        (0 < |Δ.k₃| ∧ |Δ.k₃| < L) ∧ (0 < |Δ.l₃| ∧ |Δ.l₃| < L) := by rfl

/-- Computable decidability of `WaveTriad.InStrictBox`. -/
instance instDecidableInStrictBox (L : ℤ) (Δ : WaveTriad) : Decidable (Δ.InStrictBox L) :=
  decidable_of_iff _ (WaveTriad.inStrictBox_iff L Δ).symm

/-- Rational map $(X, Y, D) \mapsto (k_1 / k_3, l_1 / k_3, l_3 / k_3)$. -/
def waveRatiosOfXYD {K : Type*} [Field K] (X Y D : K) : K × K × K :=
  (X / (Y ^ 2 + D ^ 2), (X / Y) * (1 - D / (Y ^ 2 + D ^ 2)), (D - 1) / Y)

lemma waveRatiosOfXYD_def {K : Type*} [Field K] (X Y D : K) :
    waveRatiosOfXYD X Y D =
      (X / (Y ^ 2 + D ^ 2), (X / Y) * (1 - D / (Y ^ 2 + D ^ 2)), (D - 1) / Y) := by rfl

/-- Inverse rational transformation $(k_1, l_1, k_3, l_3) \mapsto (X, Y, D)$ with the repaired
numerator $k_3 (k_3 k_1 + l_1 l_3)$ in $D$. -/
def xydOfWaveVectors {K : Type*} [Field K] (k₁ l₁ k₃ l₃ : K) : K × K × K :=
  (k₃ * (k₁ ^ 2 + l₁ ^ 2) / (k₁ * (k₃ ^ 2 + l₃ ^ 2)),
    k₃ * (k₃ * l₁ - k₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2)),
    k₃ * (k₃ * k₁ + l₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2)))

lemma xydOfWaveVectors_def {K : Type*} [Field K] (k₁ l₁ k₃ l₃ : K) :
    xydOfWaveVectors k₁ l₁ k₃ l₃ =
      (k₃ * (k₁ ^ 2 + l₁ ^ 2) / (k₁ * (k₃ ^ 2 + l₃ ^ 2)),
        k₃ * (k₃ * l₁ - k₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2)),
        k₃ * (k₃ * k₁ + l₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2))) := by rfl

/-- As-printed rational expression $(k_1, l_1, k_3, l_3) \mapsto (X, Y, D)$ with minus sign
$k_3 (k_3 k_1 - l_1 l_3)$ in $D$. -/
def xydOfWaveVectorsPrinted {K : Type*} [Field K] (k₁ l₁ k₃ l₃ : K) : K × K × K :=
  (k₃ * (k₁ ^ 2 + l₁ ^ 2) / (k₁ * (k₃ ^ 2 + l₃ ^ 2)),
    k₃ * (k₃ * l₁ - k₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2)),
    k₃ * (k₃ * k₁ - l₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2)))

lemma xydOfWaveVectorsPrinted_def {K : Type*} [Field K] (k₁ l₁ k₃ l₃ : K) :
    xydOfWaveVectorsPrinted k₁ l₁ k₃ l₃ =
      (k₃ * (k₁ ^ 2 + l₁ ^ 2) / (k₁ * (k₃ ^ 2 + l₃ ^ 2)),
        k₃ * (k₃ * l₁ - k₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2)),
        k₃ * (k₃ * k₁ - l₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2))) := by rfl

/-- Kopp's two-parameter rational map $(t, u) \mapsto (k_1 / k_3, l_3 / k_3, l_1 / k_3)$. -/
def koppRatios {K : Type*} [Field K] (t u : K) : K × K × K :=
  let q := (t ^ 2 + u ^ 2) * (t ^ 2 - 2 * u + u ^ 2)
  (q / (1 - 2 * u),
    (u * (2 * u - 1) + q) / (t * (1 - 2 * u)),
    (t ^ 2 + u ^ 2) * ((2 * u - 1) + u * (t ^ 2 - 2 * u + u ^ 2)) / (t * (1 - 2 * u)))

lemma koppRatios_def {K : Type*} [Field K] (t u : K) :
    koppRatios t u =
      ((t ^ 2 + u ^ 2) * (t ^ 2 - 2 * u + u ^ 2) / (1 - 2 * u),
        (u * (2 * u - 1) + (t ^ 2 + u ^ 2) * (t ^ 2 - 2 * u + u ^ 2)) / (t * (1 - 2 * u)),
        (t ^ 2 + u ^ 2) * ((2 * u - 1) + u * (t ^ 2 - 2 * u + u ^ 2)) / (t * (1 - 2 * u))) :=
  by rfl

/-- Quadratic factor $a^2 + b(2 - 3b) + 1$ in the auxiliary $(a, b)$ triad parameterization. -/
def hayatBaseQuad {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 + b * (2 - 3 * b) + 1

@[simp]
lemma hayatBaseQuad_apply {R : Type*} [CommRing R] (a b : R) :
    hayatBaseQuad a b = a ^ 2 + b * (2 - 3 * b) + 1 := by rfl

/-- First denominator factor $a^2 - 3b^2 - 1$ in the $(a, b)$ triad parameterization. -/
def hayatDen₁ {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 - 3 * b ^ 2 - 1

@[simp]
lemma hayatDen₁_apply {R : Type*} [CommRing R] (a b : R) :
    hayatDen₁ a b = a ^ 2 - 3 * b ^ 2 - 1 := by rfl

/-- Second denominator factor $a^2 - 3b^2 - 2b + 1$ in the $(a, b)$ triad parameterization. -/
def hayatDen₂ {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 - 3 * b ^ 2 - 2 * b + 1

@[simp]
lemma hayatDen₂_apply {R : Type*} [CommRing R] (a b : R) :
    hayatDen₂ a b = a ^ 2 - 3 * b ^ 2 - 2 * b + 1 := by rfl

/-- Quartic denominator factor $2(11 - 3a^2)b^2 + (a^2 + 1)^2 - 16ab + 9b^4$. -/
def hayatDen₃ {R : Type*} [CommRing R] (a b : R) : R :=
  2 * (11 - 3 * a ^ 2) * b ^ 2 + (a ^ 2 + 1) ^ 2 - 16 * a * b + 9 * b ^ 4

@[simp]
lemma hayatDen₃_apply {R : Type*} [CommRing R] (a b : R) :
    hayatDen₃ a b = 2 * (11 - 3 * a ^ 2) * b ^ 2 + (a ^ 2 + 1) ^ 2 - 16 * a * b + 9 * b ^ 4 :=
  by rfl

/-- Quartic numerator $6(a^2 + a - 1)b^2 - (a + 1)^2(a^2 + 1) + 4ab - 9b^4$ for $l_3 / k_3$. -/
def hayatNumL₃ {R : Type*} [CommRing R] (a b : R) : R :=
  6 * (a ^ 2 + a - 1) * b ^ 2 - (a + 1) ^ 2 * (a ^ 2 + 1) + 4 * a * b - 9 * b ^ 4

@[simp]
lemma hayatNumL₃_apply {R : Type*} [CommRing R] (a b : R) :
    hayatNumL₃ a b =
      6 * (a ^ 2 + a - 1) * b ^ 2 - (a + 1) ^ 2 * (a ^ 2 + 1) + 4 * a * b - 9 * b ^ 4 := by rfl

/-- Sextic polynomial factor in $(a, b)$ appearing in $l_1 / k_3$. -/
def hayatSextic {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 6 + 2 * a ^ 5 + a ^ 4 * (-9 * b ^ 2 - 6 * b + 3) -
    4 * a ^ 3 * (3 * b ^ 2 + 2 * b - 1) +
    3 * a ^ 2 * (3 * b ^ 2 + 2 * b - 1) ^ 2 +
    2 * a * (9 * b ^ 4 + 12 * b ^ 3 + 14 * b ^ 2 - 4 * b + 1) -
    (3 * b ^ 2 + 1) ^ 2 * (3 * b ^ 2 + 6 * b - 1)

@[simp]
lemma hayatSextic_apply {R : Type*} [CommRing R] (a b : R) :
    hayatSextic a b =
      a ^ 6 + 2 * a ^ 5 + a ^ 4 * (-9 * b ^ 2 - 6 * b + 3) -
        4 * a ^ 3 * (3 * b ^ 2 + 2 * b - 1) +
        3 * a ^ 2 * (3 * b ^ 2 + 2 * b - 1) ^ 2 +
        2 * a * (9 * b ^ 4 + 12 * b ^ 3 + 14 * b ^ 2 - 4 * b + 1) -
        (3 * b ^ 2 + 1) ^ 2 * (3 * b ^ 2 + 6 * b - 1) := by rfl

/-- Repaired auxiliary-parameter map $(a, b) \mapsto (k_1 / k_3, l_3 / k_3, l_1 / k_3)$ of Hayat
et al. with `hayatSextic` in the numerator of $l_1 / k_3$ and `hayatDen₃` in the denominator. -/
def hayatRatios {K : Type*} [Field K] (a b : K) : K × K × K :=
  (hayatBaseQuad a b ^ 3 / (hayatDen₂ a b * hayatDen₃ a b),
    hayatNumL₃ a b / (hayatDen₁ a b * hayatDen₂ a b),
    (hayatBaseQuad a b * hayatSextic a b) / (hayatDen₁ a b * hayatDen₂ a b * hayatDen₃ a b))

lemma hayatRatios_def {K : Type*} [Field K] (a b : K) :
    hayatRatios a b =
      (hayatBaseQuad a b ^ 3 / (hayatDen₂ a b * hayatDen₃ a b),
        hayatNumL₃ a b / (hayatDen₁ a b * hayatDen₂ a b),
        (hayatBaseQuad a b * hayatSextic a b) /
          (hayatDen₁ a b * hayatDen₂ a b * hayatDen₃ a b)) := by rfl

/-- As-printed auxiliary-parameter expression $(a, b) \mapsto (k_1 / k_3, l_3 / k_3, l_1 / k_3)$
placing `hayatSextic` and $2(11 - 2a^2)b^2$ in the denominator of $l_1 / k_3$. -/
def hayatRatiosPrinted {K : Type*} [Field K] (a b : K) : K × K × K :=
  let den₃' := 2 * (11 - 2 * a ^ 2) * b ^ 2 + (a ^ 2 + 1) ^ 2 - 16 * a * b + 9 * b ^ 4
  (hayatBaseQuad a b ^ 3 / (hayatDen₂ a b * hayatDen₃ a b),
    hayatNumL₃ a b / (hayatDen₁ a b * hayatDen₂ a b),
    hayatBaseQuad a b / (hayatDen₁ a b * hayatDen₂ a b * den₃' * hayatSextic a b))

lemma hayatRatiosPrinted_def {K : Type*} [Field K] (a b : K) :
    hayatRatiosPrinted a b =
      (hayatBaseQuad a b ^ 3 / (hayatDen₂ a b * hayatDen₃ a b),
        hayatNumL₃ a b / (hayatDen₁ a b * hayatDen₂ a b),
        hayatBaseQuad a b /
          (hayatDen₁ a b * hayatDen₂ a b *
            (2 * (11 - 2 * a ^ 2) * b ^ 2 + (a ^ 2 + 1) ^ 2 - 16 * a * b + 9 * b ^ 4) *
            hayatSextic a b)) := by rfl

/-! ### Nearest-Integer Rounding, Parameterized Triads, and Total Ordering -/

/-- Nearest-integer rounding $\lfloor q \rceil$ (rounding half-integers away from zero). -/
def roundNearestRat (q : ℚ) : ℤ :=
  if 0 ≤ q then ⌊q + 1 / 2⌋ else -⌊-q + 1 / 2⌋

lemma roundNearestRat_def (q : ℚ) :
    roundNearestRat q = if 0 ≤ q then ⌊q + 1 / 2⌋ else -⌊-q + 1 / 2⌋ := by rfl

/-- Construct the rounded integer wave triad associated with auxiliary parameters $(a, b)$ and
zonal wavenumber $k_3$. -/
def waveTriadOfParams (a b : ℚ) (k₃ : ℤ) : WaveTriad :=
  let ratios := hayatRatios a b
  let k₁ := roundNearestRat (ratios.1 * k₃)
  let l₃ := roundNearestRat (ratios.2.1 * k₃)
  let l₁ := roundNearestRat (ratios.2.2 * k₃)
  { k₁ := k₁, l₁ := l₁, k₂ := k₃ - k₁, l₂ := l₃ - l₁, k₃ := k₃, l₃ := l₃ }

lemma waveTriadOfParams_def (a b : ℚ) (k₃ : ℤ) :
    waveTriadOfParams a b k₃ =
      { k₁ := roundNearestRat ((hayatRatios a b).1 * k₃)
        l₁ := roundNearestRat ((hayatRatios a b).2.2 * k₃)
        k₂ := k₃ - roundNearestRat ((hayatRatios a b).1 * k₃)
        l₂ := roundNearestRat ((hayatRatios a b).2.1 * k₃) -
          roundNearestRat ((hayatRatios a b).2.2 * k₃)
        k₃ := k₃
        l₃ := roundNearestRat ((hayatRatios a b).2.1 * k₃) } := by rfl

@[simp]
lemma waveTriadOfParams_k₃ (a b : ℚ) (k₃ : ℤ) : (waveTriadOfParams a b k₃).k₃ = k₃ := by rfl

/-- Consistency of an integer wave triad with auxiliary parameters $(a, b)$ via nearest-integer
parameterization of $(k_1, l_3, l_1)$ and wavevector sum $(k_2, l_2)$. -/
def WaveTriad.MatchesParams (a b : ℚ) (Δ : WaveTriad) : Prop :=
  Δ.k₁ = roundNearestRat ((hayatRatios a b).1 * Δ.k₃) ∧
    Δ.l₃ = roundNearestRat ((hayatRatios a b).2.1 * Δ.k₃) ∧
    Δ.l₁ = roundNearestRat ((hayatRatios a b).2.2 * Δ.k₃) ∧
    Δ.k₂ = Δ.k₃ - Δ.k₁ ∧
    Δ.l₂ = Δ.l₃ - Δ.l₁

lemma WaveTriad.matchesParams_iff (a b : ℚ) (Δ : WaveTriad) :
    Δ.MatchesParams a b ↔
      Δ.k₁ = roundNearestRat ((hayatRatios a b).1 * Δ.k₃) ∧
        Δ.l₃ = roundNearestRat ((hayatRatios a b).2.1 * Δ.k₃) ∧
        Δ.l₁ = roundNearestRat ((hayatRatios a b).2.2 * Δ.k₃) ∧
        Δ.k₂ = Δ.k₃ - Δ.k₁ ∧
        Δ.l₂ = Δ.l₃ - Δ.l₁ := by rfl

lemma WaveTriad.matchesParams_waveTriadOfParams (a b : ℚ) (k₃ : ℤ) :
    (waveTriadOfParams a b k₃).MatchesParams a b := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A quasi-resonant triad equipped with its generating auxiliary parameters
$(a, b) \in \mathbb{Q}^2$ and satisfying the parameterization and wavevector-sum equations from
$(a, b, k_3)$. -/
@[ext]
structure ParameterizedTriad where
  /-- First rational elliptic-surface auxiliary parameter. -/
  a : ℚ
  /-- Second rational elliptic-surface auxiliary parameter. -/
  b : ℚ
  /-- Underlying integer wavevector triad. -/
  triad : WaveTriad
  /-- Consistency of the triad components with $(a, b, k_3)$. -/
  matchesParams : triad.MatchesParams a b
  deriving DecidableEq

/-- Construct a `ParameterizedTriad` from auxiliary parameters $(a, b)$ and wavenumber $k_3$. -/
def mkParameterizedTriad (a b : ℚ) (k₃ : ℤ) : ParameterizedTriad where
  a := a
  b := b
  triad := waveTriadOfParams a b k₃
  matchesParams := WaveTriad.matchesParams_waveTriadOfParams a b k₃

@[simp]
lemma mkParameterizedTriad_a (a b : ℚ) (k₃ : ℤ) :
    (mkParameterizedTriad a b k₃).a = a := by rfl

@[simp]
lemma mkParameterizedTriad_b (a b : ℚ) (k₃ : ℤ) :
    (mkParameterizedTriad a b k₃).b = b := by rfl

@[simp]
lemma mkParameterizedTriad_triad (a b : ℚ) (k₃ : ℤ) :
    (mkParameterizedTriad a b k₃).triad = waveTriadOfParams a b k₃ := by rfl

/-- Lexicographic binary relation $\Delta \lesssim \Delta'$ on parameterized triads comparing
$(a, b, k_3)$. -/
def triadLe (Δ Δ' : ParameterizedTriad) : Prop :=
  Δ.a < Δ'.a ∨ (Δ.a = Δ'.a ∧ Δ.b < Δ'.b) ∨ (Δ.a = Δ'.a ∧ Δ.b = Δ'.b ∧ Δ.triad.k₃ ≤ Δ'.triad.k₃)

@[simp]
lemma triadLe_iff (Δ Δ' : ParameterizedTriad) :
    triadLe Δ Δ' ↔
      Δ.a < Δ'.a ∨ (Δ.a = Δ'.a ∧ Δ.b < Δ'.b) ∨
        (Δ.a = Δ'.a ∧ Δ.b = Δ'.b ∧ Δ.triad.k₃ ≤ Δ'.triad.k₃) := by rfl

/-- Computable decidability of `triadLe`. -/
instance instDecidableRelTriadLe : DecidableRel triadLe := fun Δ Δ' ↦
  decidable_of_iff _ (triadLe_iff Δ Δ').symm

/-! ### Mordell Elliptic Curves over $\mathbb{F}_p$ and Natural Ordering -/

/-- Short Weierstrass curve $E_p : y^2 = x^3 + bx + c$ over $\mathrm{ZMod}\ p$. -/
def ellipticCurveMod (p : ℕ) (b c : ZMod p) : WeierstrassCurve (ZMod p) :=
  WeierstrassCurve.shortCurve b c

lemma ellipticCurveMod_def (p : ℕ) (b c : ZMod p) :
    ellipticCurveMod p b c = WeierstrassCurve.shortCurve b c := by rfl

/-- Mordell elliptic curve $E_p : y^2 = x^3 + c$ ($b = 0$) over $\mathrm{ZMod}\ p$. -/
def mordellCurve (p : ℕ) (c : ZMod p) : WeierstrassCurve (ZMod p) :=
  WeierstrassCurve.shortCurve 0 c

lemma mordellCurve_def (p : ℕ) (c : ZMod p) :
    mordellCurve p c = WeierstrassCurve.shortCurve 0 c := by rfl

/-- Finite set of affine pairs $(x, y) \in (\mathrm{ZMod}\ p)^2$ satisfying $W$'s affine equation.
-/
noncomputable def affineCurveFinset (p : ℕ) [NeZero p] (W : WeierstrassCurve (ZMod p)) :
    Finset (ZMod p × ZMod p) := by
  classical
  exact Finset.univ.filter fun xy ↦ W.toAffine.Equation xy.1 xy.2

@[simp]
lemma mem_affineCurveFinset_iff {p : ℕ} [NeZero p] {W : WeierstrassCurve (ZMod p)}
    {xy : ZMod p × ZMod p} :
    xy ∈ affineCurveFinset p W ↔ W.toAffine.Equation xy.1 xy.2 := by
  classical
  simp [affineCurveFinset]

/-- Strict natural lexicographic ordering $(x_1, y_1) \prec (x_2, y_2)$ on $(\mathrm{ZMod}\ p)^2$
via canonical representatives in $\{0, \dots, p - 1\}$. -/
def mordellPointLexLt {p : ℕ} (P Q : ZMod p × ZMod p) : Prop :=
  P.1.val < Q.1.val ∨ (P.1 = Q.1 ∧ P.2.val < Q.2.val)

@[simp]
lemma mordellPointLexLt_iff {p : ℕ} (P Q : ZMod p × ZMod p) :
    mordellPointLexLt P Q ↔ P.1.val < Q.1.val ∨ (P.1 = Q.1 ∧ P.2.val < Q.2.val) := by rfl

/-- List of all affine points $(x, y) \in (\mathrm{ZMod}\ p)^2$ on $y^2 = x^3 + c$ enumerated in
natural lexicographic order of $(x.\mathrm{val}, y.\mathrm{val}) \in \{0, \dots, p - 1\}^2$. -/
def naturallyOrderedMordellPoints (p : ℕ) (c : ZMod p) : List (ZMod p × ZMod p) :=
  (List.range p).flatMap fun x ↦
    ((List.range p).filter fun y ↦ decide (((y : ZMod p) ^ 2) = (x : ZMod p) ^ 3 + c)).map
      fun y ↦ ((x : ZMod p), (y : ZMod p))

lemma naturallyOrderedMordellPoints_def (p : ℕ) (c : ZMod p) :
    naturallyOrderedMordellPoints p c =
      (List.range p).flatMap fun x ↦
        ((List.range p).filter fun y ↦ decide (((y : ZMod p) ^ 2) = (x : ZMod p) ^ 3 + c)).map
          fun y ↦ ((x : ZMod p), (y : ZMod p)) := by rfl

/-- S-box byte list extracted directly from the naturally ordered affine Mordell curve points. -/
def naturalSBoxBytes (p : ℕ) (c : ZMod p) : List (ZMod 256) :=
  ((naturallyOrderedMordellPoints p c).filter fun xy ↦ decide (xy.2.val < 256)).map
    fun xy ↦ (xy.2.val : ZMod 256)

lemma naturalSBoxBytes_def (p : ℕ) (c : ZMod p) :
    naturalSBoxBytes p c =
      ((naturallyOrderedMordellPoints p c).filter fun xy ↦ decide (xy.2.val < 256)).map
        fun xy ↦ (xy.2.val : ZMod 256) := by rfl

/-! ### Arithmetic Grids, Pseudo-Random Sequence, Encryption, Decryption, and Metrics -/

/-- Rational arithmetic progression $A, A + \alpha, \dots, A + (n - 1)\alpha$ of length $n$. -/
def arithProgRat (A step : ℚ) (n : ℕ) : List ℚ :=
  (List.range n).map fun i ↦ A + (i : ℚ) * step

lemma arithProgRat_def (A step : ℚ) (n : ℕ) :
    arithProgRat A step n = (List.range n).map fun i ↦ A + (i : ℚ) * step := by rfl

/-- Integer arithmetic progression $A, A + s, \dots, A + (n - 1)s$ of length $n$. -/
def arithProgInt (A : ℤ) (step : ℕ) (n : ℕ) : List ℤ :=
  (List.range n).map fun i ↦ A + (i : ℤ) * (step : ℤ)

lemma arithProgInt_def (A : ℤ) (step : ℕ) (n : ℕ) :
    arithProgInt A step n = (List.range n).map fun i ↦ A + (i : ℤ) * (step : ℤ) := by rfl

/-- Boolean admissibility test $|\omega_3 - \omega_2 - \omega_1| < \delta^{-1}$ and
$0 < |k_i|, |l_i| < L$ for candidate quasi-resonant triads. -/
def isAdmissibleTriad (δ : ℕ) (L : ℤ) (Δ : WaveTriad) : Bool :=
  decide (Δ.InStrictBox L ∧ |Δ.detuningMismatch| < (δ : ℚ)⁻¹)

@[simp]
lemma isAdmissibleTriad_eq_true_iff (δ : ℕ) (L : ℤ) (Δ : WaveTriad) :
    isAdmissibleTriad δ L Δ = true ↔ Δ.InStrictBox L ∧ |Δ.detuningMismatch| < (δ : ℚ)⁻¹ := by
  simp [isAdmissibleTriad]

/-- As-printed triad trace $|r k_{j1}| + |l_{j1}| + |k_{j2}|$. -/
def triadTracePrinted (r : ℤ) (Δ : WaveTriad) : ℕ :=
  (r * Δ.k₁).natAbs + Δ.l₁.natAbs + Δ.k₂.natAbs

lemma triadTracePrinted_def (r : ℤ) (Δ : WaveTriad) :
    triadTracePrinted r Δ = (r * Δ.k₁).natAbs + Δ.l₁.natAbs + Δ.k₂.natAbs := by rfl

/-- Single-absolute-value triad trace $|r k_{j1} + l_{j1} + k_{j2}|$ summing the signed terms
before taking the absolute value. -/
def triadTraceSumAbs (r : ℤ) (Δ : WaveTriad) : ℕ :=
  (r * Δ.k₁ + Δ.l₁ + Δ.k₂).natAbs

lemma triadTraceSumAbs_def (r : ℤ) (Δ : WaveTriad) :
    triadTraceSumAbs r Δ = (r * Δ.k₁ + Δ.l₁ + Δ.k₂).natAbs := by rfl

/-- Pseudo-random byte sequence $\beta_{\stackrel{*}{T}}(t, S_P)$ generated from an ordered triad
list, integer key $t$, and plain-image pixel sum $S_P$. -/
def prngSequence (traceFn : ℤ → WaveTriad → ℕ) (T : List ParameterizedTriad) (t : ℤ)
    (S_P : ℕ) : List (ZMod 256) :=
  let r := roundNearestRat ((S_P : ℚ) / (t : ℚ))
  T.map fun Δ ↦ ((traceFn r Δ.triad + S_P : ℕ) : ZMod 256)

lemma prngSequence_def (traceFn : ℤ → WaveTriad → ℕ) (T : List ParameterizedTriad) (t : ℤ)
    (S_P : ℕ) :
    prngSequence traceFn T t S_P =
      T.map fun Δ ↦
        ((traceFn (roundNearestRat ((S_P : ℚ) / (t : ℚ))) Δ.triad + S_P : ℕ) : ZMod 256) :=
  by rfl

/-- Column-wise linear ordering equivalence between `Fin (m * n)` and `(row, col) : Fin m × Fin n`,
where column `c` and row `r` correspond to linear index `c * m + r`. -/
def colMajorEquiv (m n : ℕ) : Fin (m * n) ≃ Fin m × Fin n :=
  (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))).symm.trans
    (Equiv.prodComm (Fin n) (Fin m))

lemma colMajorEquiv_symm_val {m n : ℕ} (row : Fin m) (col : Fin n) :
    ((colMajorEquiv m n).symm (row, col)).val = col.val * m + row.val := by
  simp [colMajorEquiv, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Sum $S_P = \sum_{u, v} P(u, v)$ of all canonical pixel values in `{0, ..., 255}` of an
$m \times n$ 8-bit grayscale image. -/
def imagePixelSum {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 256)) : ℕ :=
  ∑ idx : Fin m × Fin n, (P idx.1 idx.2).val

lemma imagePixelSum_def {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 256)) :
    imagePixelSum P = ∑ idx : Fin m × Fin n, (P idx.1 idx.2).val := by rfl

/-- Pixelwise modular diffusion $M_P(i) \equiv \beta(i) + P(i) \pmod{256}$ in column-major order. -/
def diffuseImage {m n : ℕ} (β : Fin (m * n) → ZMod 256)
    (P : Matrix (Fin m) (Fin n) (ZMod 256)) : Matrix (Fin m) (Fin n) (ZMod 256) :=
  Matrix.of fun row col ↦ β ((colMajorEquiv m n).symm (row, col)) + P row col

@[simp]
lemma diffuseImage_apply {m n : ℕ} (β : Fin (m * n) → ZMod 256)
    (P : Matrix (Fin m) (Fin n) (ZMod 256)) (row : Fin m) (col : Fin n) :
    diffuseImage β P row col = β ((colMajorEquiv m n).symm (row, col)) + P row col := by rfl

/-- Pixelwise S-box confusion $C_P(i) = \zeta(M_P(i))$. -/
def confuseImage {m n : ℕ} (ζ : ZMod 256 → ZMod 256)
    (M : Matrix (Fin m) (Fin n) (ZMod 256)) : Matrix (Fin m) (Fin n) (ZMod 256) :=
  Matrix.of fun row col ↦ ζ (M row col)

@[simp]
lemma confuseImage_apply {m n : ℕ} (ζ : ZMod 256 → ZMod 256)
    (M : Matrix (Fin m) (Fin n) (ZMod 256)) (row : Fin m) (col : Fin n) :
    confuseImage ζ M row col = ζ (M row col) := by rfl

/-- Two-stage image encryption combining pseudo-random modular diffusion and S-box confusion. -/
def encryptImage {m n : ℕ} (β : Fin (m * n) → ZMod 256) (ζ : Equiv.Perm (ZMod 256))
    (P : Matrix (Fin m) (Fin n) (ZMod 256)) : Matrix (Fin m) (Fin n) (ZMod 256) :=
  confuseImage ζ (diffuseImage β P)

@[simp]
lemma encryptImage_apply {m n : ℕ} (β : Fin (m * n) → ZMod 256) (ζ : Equiv.Perm (ZMod 256))
    (P : Matrix (Fin m) (Fin n) (ZMod 256)) (row : Fin m) (col : Fin n) :
    encryptImage β ζ P row col = ζ (β ((colMajorEquiv m n).symm (row, col)) + P row col) := by rfl

/-- Two-stage image decryption applying the inverse S-box $\zeta^{-1}$ followed by modular
subtraction of the pseudo-random sequence $\beta$. -/
def decryptImage {m n : ℕ} (β : Fin (m * n) → ZMod 256) (ζ : Equiv.Perm (ZMod 256))
    (C : Matrix (Fin m) (Fin n) (ZMod 256)) : Matrix (Fin m) (Fin n) (ZMod 256) :=
  Matrix.of fun row col ↦ ζ.symm (C row col) - β ((colMajorEquiv m n).symm (row, col))

@[simp]
lemma decryptImage_apply {m n : ℕ} (β : Fin (m * n) → ZMod 256) (ζ : Equiv.Perm (ZMod 256))
    (C : Matrix (Fin m) (Fin n) (ZMod 256)) (row : Fin m) (col : Fin n) :
    decryptImage β ζ C row col = ζ.symm (C row col) - β ((colMajorEquiv m n).symm (row, col)) :=
  by rfl

/-- Base-2 Shannon entropy $H(I) = \sum_{x} p(x) \log_2 (1 / p(x))$ of a finite probability mass
function, expressed via `InformationTheory.pmfShannonEntropyReal`. -/
noncomputable def shannonEntropyBits {α : Type*} [Fintype α] (p : PMF α) : ℝ :=
  InformationTheory.pmfShannonEntropyReal p / Real.log 2

lemma shannonEntropyBits_def {α : Type*} [Fintype α] (p : PMF α) :
    shannonEntropyBits p = InformationTheory.pmfShannonEntropyReal p / Real.log 2 := by rfl

/-- Number of Pixels Change Rate (NPCR) between two $m \times n$ 8-bit images. -/
noncomputable def imageNPCR {m n : ℕ} (C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod 256)) : ℝ :=
  (∑ u : Fin m, ∑ v : Fin n, (if C₁ u v = C₂ u v then (0 : ℝ) else 1)) / ((m : ℝ) * (n : ℝ))

lemma imageNPCR_def {m n : ℕ} (C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod 256)) :
    imageNPCR C₁ C₂ =
      (∑ u : Fin m, ∑ v : Fin n, (if C₁ u v = C₂ u v then (0 : ℝ) else 1)) /
        ((m : ℝ) * (n : ℝ)) := by rfl

/-- Unified Average Changing Intensity (UACI) between two $m \times n$ 8-bit images. -/
noncomputable def imageUACI {m n : ℕ} (C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod 256)) : ℝ :=
  (∑ u : Fin m, ∑ v : Fin n, |((C₁ u v).val : ℝ) - ((C₂ u v).val : ℝ)|) /
    (255 * (m : ℝ) * (n : ℝ))

lemma imageUACI_def {m n : ℕ} (C₁ C₂ : Matrix (Fin m) (Fin n) (ZMod 256)) :
    imageUACI C₁ C₂ =
      (∑ u : Fin m, ∑ v : Fin n, |((C₁ u v).val : ℝ) - ((C₂ u v).val : ℝ)|) /
        (255 * (m : ℝ) * (n : ℝ)) := by rfl

end Papers.arxiv_2003_03394
