module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makrand A Khanwale, Kumar Saurabh, Milinda
   Fernando, Victor M. Calo, James A. Rossmanith, Hari Sundar, Baskar Ganapathysubramanian, "A
   fully-coupled framework for solving Cahn-Hilliard Navier-Stokes equations: Second-order,
   energy-stable numerical methods on adaptive octree based meshes", arXiv:2009.06628,
   https://arxiv.org/abs/2009.06628, DOI: https://doi.org/10.1016/j.cpc.2022.108501. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Crank--Nicolson Cahn--Hilliard Navier--Stokes Scheme

Defines the non-dimensional physical relations (density, viscosity, double-well free energy,
saturation pullback, thermodynamic consistency flux), the time-averaged quantities, the $L^2$ inner
product and norms, the total energy functional (`eqn:energy_functional`, both repaired and literal
forms), and the time-discrete continuous-space variational problem
(`defn:variational_form_sem_disc`) on canonical `TauCeti.W1p` and `TauCeti.PDE.SobolevH10Vec`
Sobolev spaces.

## Main declarations

* Physical laws: `alpha`, `beta`, `density`, `gamma`, `xi`, `viscosity`, `freeEnergy`,
  `freeEnergyDeriv`, `freeEnergyThirdDeriv`, `pullbackPhi`, `thermoCoeff`.
* Norms & functionals: `timeAvg`, `l2Inner`, `gravityVec`, `yCoord`, `velSqNorm`, `velDiffSqNorm`,
  `gradFrobSqNorm`, `phiGradSqNorm`, `viscousDissipation`, `chemPotDissipation`, `totalEnergy`,
  `totalEnergyLiteral`, `viscousDissipationLiteralSqrt`, `viscousDissipationNoGrad`, `thermoFlux`.
* Variational scheme: `IsBoundedW1p`, `IsBoundedGradW1p`, `IsSemiDiscreteCHNSSolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_06628

open Bornology MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace

/-! ### Physical constitutive laws (`equations.tex`, Section 2) -/

/-- Non-dimensional density slope `α = (ρ_+ - ρ_-) / (2 ρ_+)` (`equations.tex:9`). -/
def alpha (ρPos ρNeg : ℝ) : ℝ := (ρPos - ρNeg) / (2 * ρPos)

/-- Non-dimensional density offset `β = (ρ_+ + ρ_-) / (2 ρ_+)` (`equations.tex:9`). -/
def beta (ρPos ρNeg : ℝ) : ℝ := (ρPos + ρNeg) / (2 * ρPos)

/-- Affine non-dimensional mixture density `ρ(φ) = α φ + β` (`equations.tex:9`). -/
def density (ρPos ρNeg φ : ℝ) : ℝ := alpha ρPos ρNeg * φ + beta ρPos ρNeg

/-- Non-dimensional viscosity slope `γ = (η_+ - η_-) / (2 η_+)` (`equations.tex:14`). -/
def gamma (ηPos ηNeg : ℝ) : ℝ := (ηPos - ηNeg) / (2 * ηPos)

/-- Non-dimensional viscosity offset `ξ = (η_+ + η_-) / (2 η_+)` (`equations.tex:14`). -/
def xi (ηPos ηNeg : ℝ) : ℝ := (ηPos + ηNeg) / (2 * ηPos)

/-- Affine non-dimensional mixture viscosity `η(φ) = γ φ + ξ` (`equations.tex:14`). -/
def viscosity (ηPos ηNeg φ : ℝ) : ℝ := gamma ηPos ηNeg * φ + xi ηPos ηNeg

/-- Double-well polynomial free energy density `ψ(φ) = (1/4) (φ² - 1)²` (`equations.tex:96`). -/
def freeEnergy (φ : ℝ) : ℝ := (1 / 4 : ℝ) * (φ ^ 2 - 1) ^ 2

/-- First derivative of the double-well free energy `ψ'(φ) = φ³ - φ` (`equations.tex:97`). -/
def freeEnergyDeriv (φ : ℝ) : ℝ := φ ^ 3 - φ

/-- Third derivative of the double-well free energy `ψ'''(φ) = 6 φ`. -/
def freeEnergyThirdDeriv (φ : ℝ) : ℝ := 6 * φ

/-- Thermodynamic consistency flux prefactor `(ρ_- - ρ_+) / (2 ρ_+ Cn)`
(`numerical_method.tex:72`). -/
def thermoCoeff (ρPos ρNeg Cn : ℝ) : ℝ := (ρNeg - ρPos) / (2 * ρPos * Cn)

/-- Saturation pullback `φ*` clamping `φ` to `[-1, 1]` (`numerical_method.tex:103-109`). -/
def pullbackPhi (φ : ℝ) : ℝ :=
  if |φ| ≤ 1 then φ else if 0 < φ then 1 else -1

lemma alpha_def (ρPos ρNeg : ℝ) : alpha ρPos ρNeg = (ρPos - ρNeg) / (2 * ρPos) := by rfl

lemma beta_def (ρPos ρNeg : ℝ) : beta ρPos ρNeg = (ρPos + ρNeg) / (2 * ρPos) := by rfl

lemma density_def (ρPos ρNeg φ : ℝ) :
    density ρPos ρNeg φ = alpha ρPos ρNeg * φ + beta ρPos ρNeg := by rfl

lemma gamma_def (ηPos ηNeg : ℝ) : gamma ηPos ηNeg = (ηPos - ηNeg) / (2 * ηPos) := by rfl

lemma xi_def (ηPos ηNeg : ℝ) : xi ηPos ηNeg = (ηPos + ηNeg) / (2 * ηPos) := by rfl

lemma viscosity_def (ηPos ηNeg φ : ℝ) :
    viscosity ηPos ηNeg φ = gamma ηPos ηNeg * φ + xi ηPos ηNeg := by rfl

lemma freeEnergy_def (φ : ℝ) : freeEnergy φ = (1 / 4 : ℝ) * (φ ^ 2 - 1) ^ 2 := by rfl

lemma freeEnergyDeriv_def (φ : ℝ) : freeEnergyDeriv φ = φ ^ 3 - φ := by rfl

lemma freeEnergyThirdDeriv_def (φ : ℝ) : freeEnergyThirdDeriv φ = 6 * φ := by rfl

lemma thermoCoeff_def (ρPos ρNeg Cn : ℝ) :
    thermoCoeff ρPos ρNeg Cn = (ρNeg - ρPos) / (2 * ρPos * Cn) := by rfl

lemma pullbackPhi_def (φ : ℝ) :
    pullbackPhi φ = if |φ| ≤ 1 then φ else if 0 < φ then 1 else -1 := by rfl

@[simp]
lemma density_sub (ρPos ρNeg φ₁ φ₂ : ℝ) :
    density ρPos ρNeg φ₁ - density ρPos ρNeg φ₂ = alpha ρPos ρNeg * (φ₁ - φ₂) := by
  simp only [density]; ring

@[simp]
lemma density_midpoint (ρPos ρNeg φ₁ φ₂ : ℝ) :
    density ρPos ρNeg ((φ₁ + φ₂) / 2) = (density ρPos ρNeg φ₁ + density ρPos ρNeg φ₂) / 2 := by
  simp only [density]; ring

@[simp]
lemma viscosity_midpoint (ηPos ηNeg φ₁ φ₂ : ℝ) :
    viscosity ηPos ηNeg ((φ₁ + φ₂) / 2) =
      (viscosity ηPos ηNeg φ₁ + viscosity ηPos ηNeg φ₂) / 2 := by
  simp only [viscosity]; ring

lemma thermoCoeff_eq_neg_alpha_div (ρPos ρNeg Cn : ℝ) :
    thermoCoeff ρPos ρNeg Cn = -(alpha ρPos ρNeg) / Cn := by
  simp only [thermoCoeff, alpha]
  ring

@[simp]
lemma density_one {ρPos ρNeg : ℝ} (hρ : ρPos ≠ 0) : density ρPos ρNeg 1 = 1 := by
  simp only [density, alpha, beta]
  field_simp
  ring

@[simp]
lemma density_neg_one {ρPos ρNeg : ℝ} (hρ : ρPos ≠ 0) :
    density ρPos ρNeg (-1) = ρNeg / ρPos := by
  simp only [density, alpha, beta]
  field_simp
  ring

@[simp]
lemma viscosity_one {ηPos ηNeg : ℝ} (hη : ηPos ≠ 0) : viscosity ηPos ηNeg 1 = 1 := by
  simp only [viscosity, gamma, xi]
  field_simp
  ring

@[simp]
lemma viscosity_neg_one {ηPos ηNeg : ℝ} (hη : ηPos ≠ 0) :
    viscosity ηPos ηNeg (-1) = ηNeg / ηPos := by
  simp only [viscosity, gamma, xi]
  field_simp
  ring

lemma hasDerivAt_freeEnergy (φ : ℝ) : HasDerivAt freeEnergy (freeEnergyDeriv φ) φ := by
  unfold freeEnergy freeEnergyDeriv
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * φ) φ := by
    simpa using (hasDerivAt_pow 2 φ).sub_const (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) (2 * (φ ^ 2 - 1) ^ (2 - 1) * (2 * φ)) φ :=
    h1.pow 2
  have h3 := h2.const_mul (1 / 4 : ℝ)
  convert h3 using 1
  ring

lemma deriv_freeEnergy : deriv freeEnergy = freeEnergyDeriv := by
  ext φ
  exact (hasDerivAt_freeEnergy φ).deriv

lemma iteratedDeriv_three_freeEnergy (φ : ℝ) :
    iteratedDeriv 3 freeEnergy φ = freeEnergyThirdDeriv φ := by
  have h1 : deriv freeEnergy = fun x ↦ x ^ 3 - x := by
    ext x
    exact (hasDerivAt_freeEnergy x).deriv
  have h2 : deriv (fun x : ℝ ↦ x ^ 3 - x) = fun x ↦ 3 * x ^ 2 - 1 := by
    ext x
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3 - y) (3 * x ^ 2 - 1) x := by
      have hp := (hasDerivAt_pow 3 x).sub (hasDerivAt_id x)
      convert hp using 1
      ext y; rfl
    exact hd.deriv
  have h3 : deriv (fun x : ℝ ↦ 3 * x ^ 2 - 1) = fun x ↦ 6 * x := by
    ext x
    have hd : HasDerivAt (fun y : ℝ ↦ 3 * y ^ 2 - 1) (6 * x) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul 3).sub_const 1
      convert hp using 1
      ring
    exact hd.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h1, h2, h3, freeEnergyThirdDeriv_def]

lemma contDiff_freeEnergy {n : WithTop ℕ∞} : ContDiff ℝ n freeEnergy := by
  unfold freeEnergy
  exact contDiff_const.mul (((contDiff_id.pow 2).sub contDiff_const).pow 2)

lemma pullbackPhi_eq_clamp (φ : ℝ) : pullbackPhi φ = max (-1) (min 1 φ) := by
  unfold pullbackPhi
  by_cases h : |φ| ≤ 1
  · simp only [h, ↓reduceIte]
    have hlo : -1 ≤ φ := (abs_le.mp h).1
    have hhi : φ ≤ 1 := (abs_le.mp h).2
    rw [min_eq_right hhi, max_eq_right hlo]
  · simp only [h, ↓reduceIte]
    have hgt : 1 < |φ| := lt_of_not_ge h
    by_cases hpos : 0 < φ
    · simp only [hpos, ↓reduceIte]
      have h1 : 1 ≤ φ := le_of_lt (by rwa [abs_of_pos hpos] at hgt)
      rw [min_eq_left h1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    · simp only [hpos, ↓reduceIte]
      have hle : φ ≤ 0 := not_lt.mp hpos
      have hm1 : φ ≤ -1 := by
        have := abs_of_nonpos hle
        linarith
      rw [min_eq_right (le_trans hm1 (by norm_num : (-1 : ℝ) ≤ 1)), max_eq_left hm1]

/-! ### Time averages, $L^2$ inner products, norms, and energy functionals -/

/-- Crank--Nicolson midpoint time average `(a + b) / 2` (`numerical_method.tex:15-16`). -/
def timeAvg {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) : V :=
  (1 / 2 : ℝ) • (a + b)

lemma timeAvg_def {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) :
    timeAvg a b = (1 / 2 : ℝ) • (a + b) := by rfl

@[simp]
lemma timeAvg_real (a b : ℝ) : timeAvg a b = (a + b) / 2 := by
  simp only [timeAvg, smul_eq_mul]; ring

/-- Standard $L^2(\Omega)$ inner product `(f, g) = ∫_Ω f(x) g(x) dx`
(`numerical_method.tex:60`). -/
def l2Inner {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * g x

lemma l2Inner_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2Inner Ω f g = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), f x * g x := by rfl

lemma l2Inner_comm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2Inner Ω f g = l2Inner Ω g f := by
  simp only [l2Inner, mul_comm]

/-- Gravity unit direction vector `ĝ = (0, -1, 0)` in 3D / `(0, -1)` in 2D
(`equations.tex:89`, `numerical_method.tex:574`). -/
def gravityVec {d : ℕ} (hd : 1 < d) (i : Fin d) : ℝ :=
  if i = ⟨1, hd⟩ then -1 else 0

lemma gravityVec_def {d : ℕ} (hd : 1 < d) (i : Fin d) :
    gravityVec hd i = if i = ⟨1, hd⟩ then -1 else 0 := by rfl

/-- Vertical coordinate `y = x₂` (`numerical_method.tex:574`). -/
def yCoord {d : ℕ} (hd : 1 < d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  x ⟨1, hd⟩

lemma yCoord_def {d : ℕ} (hd : 1 < d) (x : EuclideanSpace ℝ (Fin d)) :
    yCoord hd x = x ⟨1, hd⟩ := by rfl

/-- Pointwise squared Euclidean norm `‖v(x)‖² = ∑ᵢ |vᵢ(x)|²` (`equations.tex:112`). -/
def velSqNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (W1p.value (v i : W1p volume Ω 2) x) ^ 2

lemma velSqNorm_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    velSqNorm v x = ∑ i : Fin d, (W1p.value (v i : W1p volume Ω 2) x) ^ 2 := by rfl

/-- Pointwise squared Euclidean norm of velocity increment `‖v^{k+1}(x) - v^k(x)‖²`. -/
def velDiffSqNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v_k v_k1 : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    (W1p.value (v_k1 i : W1p volume Ω 2) x - W1p.value (v_k i : W1p volume Ω 2) x) ^ 2

lemma velDiffSqNorm_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v_k v_k1 : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    velDiffSqNorm v_k v_k1 x =
      ∑ i : Fin d,
        (W1p.value (v_k1 i : W1p volume Ω 2) x -
          W1p.value (v_k i : W1p volume Ω 2) x) ^ 2 := by rfl

/-- Pointwise squared Frobenius norm `‖∇v(x)‖_F² = ∑ᵢ ∑ⱼ |∂ⱼ vᵢ(x)|²`
(`equations.tex:113`). -/
def gradFrobSqNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (w1pPartialDerivL j (v i : W1p volume Ω 2) x) ^ 2

lemma gradFrobSqNorm_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    gradFrobSqNorm v x =
      ∑ i : Fin d, ∑ j : Fin d,
        (w1pPartialDerivL j (v i : W1p volume Ω 2) x) ^ 2 := by rfl

/-- Pointwise squared gradient norm `‖∇φ(x)‖² = ∑ᵢ |∂ᵢ φ(x)|²`. -/
def phiGradSqNorm {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : W1p volume Ω 2) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, (w1pPartialDerivL i φ x) ^ 2

lemma phiGradSqNorm_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : W1p volume Ω 2) (x : EuclideanSpace ℝ (Fin d)) :
    phiGradSqNorm φ x = ∑ i : Fin d, (w1pPartialDerivL i φ x) ^ 2 := by rfl

/-- Weighted viscous dissipation `‖√(η̃^k) ∇ṽ^k‖_{L²}² = ∫_Ω η(φ̃^k) ‖∇ṽ^k‖_F² dx`
(repaired from `numerical_method.tex:457-458`, matching `numerical_method.tex:531`). -/
def viscousDissipation {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ηPos ηNeg : ℝ) (φTilde : W1p volume Ω 2) (vTilde : SobolevH10Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    viscosity ηPos ηNeg (W1p.value φTilde x) * gradFrobSqNorm vTilde x

lemma viscousDissipation_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ηPos ηNeg : ℝ) (φTilde : W1p volume Ω 2) (vTilde : SobolevH10Vec Ω) :
    viscousDissipation ηPos ηNeg φTilde vTilde =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        viscosity ηPos ηNeg (W1p.value φTilde x) * gradFrobSqNorm vTilde x := by rfl

/-- Literal display expression `∫_Ω √(η(φ̃^k)) ‖∇ṽ^k‖_F² dx` from `numerical_method.tex:457-458`
(recorded for the erratum counterexample). -/
def viscousDissipationLiteralSqrt {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ηPos ηNeg : ℝ) (φTilde : W1p volume Ω 2) (vTilde : SobolevH10Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    Real.sqrt (viscosity ηPos ηNeg (W1p.value φTilde x)) * gradFrobSqNorm vTilde x

lemma viscousDissipationLiteralSqrt_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ηPos ηNeg : ℝ) (φTilde : W1p volume Ω 2) (vTilde : SobolevH10Vec Ω) :
    viscousDissipationLiteralSqrt ηPos ηNeg φTilde vTilde =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.sqrt (viscosity ηPos ηNeg (W1p.value φTilde x)) *
          gradFrobSqNorm vTilde x := by rfl

/-- Literal expression `‖√(η̃^k) ṽ^k‖_{L²}²` (omitting `∇`) from `numerical_method.tex:716`
(recorded for the erratum counterexample). -/
def viscousDissipationNoGrad {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ηPos ηNeg : ℝ) (φTilde : W1p volume Ω 2) (vTilde : SobolevH10Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    viscosity ηPos ηNeg (W1p.value φTilde x) * velSqNorm vTilde x

lemma viscousDissipationNoGrad_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ηPos ηNeg : ℝ) (φTilde : W1p volume Ω 2) (vTilde : SobolevH10Vec Ω) :
    viscousDissipationNoGrad ηPos ηNeg φTilde vTilde =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        viscosity ηPos ηNeg (W1p.value φTilde x) * velSqNorm vTilde x := by rfl

/-- Chemical potential dissipation `‖∇μ̃^k‖_{L²}² = ∫_Ω ‖∇μ̃^k‖² dx`. -/
def chemPotDissipation {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (μTilde : W1p volume Ω 2) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), phiGradSqNorm μTilde x

lemma chemPotDissipation_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (μTilde : W1p volume Ω 2) :
    chemPotDissipation μTilde =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), phiGradSqNorm μTilde x := by rfl

/-- Total energy functional (repaired from `equations.tex:107`, matching
`numerical_method.tex:799`):
`E_tot(v, φ) = (1/2) ∫_Ω ρ(φ) ‖v‖² + (1 / (Cn We)) ∫_Ω (ψ(φ) + (Cn² / 2) ‖∇φ‖²)
  + (1 / Fr) ∫_Ω ρ(φ) y`. -/
def totalEnergy {d : ℕ} (hd : 1 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg We Cn Fr : ℝ) (v : SobolevH10Vec Ω) (φ : W1p volume Ω 2) : ℝ :=
  (1 / 2 : ℝ) *
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        density ρPos ρNeg (W1p.value φ x) * velSqNorm v x) +
    (1 / (Cn * We)) *
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        freeEnergy (W1p.value φ x) + (Cn ^ 2 / 2) * phiGradSqNorm φ x) +
    (1 / Fr) *
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        density ρPos ρNeg (W1p.value φ x) * yCoord hd x)

lemma totalEnergy_def {d : ℕ} (hd : 1 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg We Cn Fr : ℝ) (v : SobolevH10Vec Ω) (φ : W1p volume Ω 2) :
    totalEnergy hd ρPos ρNeg We Cn Fr v φ =
      (1 / 2 : ℝ) *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            density ρPos ρNeg (W1p.value φ x) * velSqNorm v x) +
        (1 / (Cn * We)) *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            freeEnergy (W1p.value φ x) + (Cn ^ 2 / 2) * phiGradSqNorm φ x) +
        (1 / Fr) *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            density ρPos ρNeg (W1p.value φ x) * yCoord hd x) := by rfl

/-- Literal parenthesization of `eqn:energy_functional` (`equations.tex:107`), placing
`(1 / Fr) ρ(φ) y` inside the `1 / (Cn We)` factor (recorded for the erratum counterexample). -/
def totalEnergyLiteral {d : ℕ} (hd : 1 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg We Cn Fr : ℝ) (v : SobolevH10Vec Ω) (φ : W1p volume Ω 2) : ℝ :=
  (1 / 2 : ℝ) *
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        density ρPos ρNeg (W1p.value φ x) * velSqNorm v x) +
    (1 / (Cn * We)) *
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        freeEnergy (W1p.value φ x) + (Cn ^ 2 / 2) * phiGradSqNorm φ x +
          (1 / Fr) * density ρPos ρNeg (W1p.value φ x) * yCoord hd x)

lemma totalEnergyLiteral_def {d : ℕ} (hd : 1 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg We Cn Fr : ℝ) (v : SobolevH10Vec Ω) (φ : W1p volume Ω 2) :
    totalEnergyLiteral hd ρPos ρNeg We Cn Fr v φ =
      (1 / 2 : ℝ) *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            density ρPos ρNeg (W1p.value φ x) * velSqNorm v x) +
        (1 / (Cn * We)) *
          (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            freeEnergy (W1p.value φ x) + (Cn ^ 2 / 2) * phiGradSqNorm φ x +
              (1 / Fr) * density ρPos ρNeg (W1p.value φ x) * yCoord hd x) := by rfl

/-- Thermodynamic consistency diffusive mass flux
`J̃_i^k = ((ρ_- - ρ_+) / (2 ρ_+ Cn)) ∂_i μ̃^k` (`numerical_method.tex:72`). -/
def thermoFlux {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg Cn : ℝ) (μTilde : W1p volume Ω 2) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  thermoCoeff ρPos ρNeg Cn * w1pPartialDerivL i μTilde x

lemma thermoFlux_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ρPos ρNeg Cn : ℝ) (μTilde : W1p volume Ω 2) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    thermoFlux ρPos ρNeg Cn μTilde i x =
      thermoCoeff ρPos ρNeg Cn * w1pPartialDerivL i μTilde x := by rfl

/-! ### Boundedness predicates & Definition 1 (`defn:variational_form_sem_disc`) -/

/-- Essential boundedness of a scalar `H¹(Ω)` function (`L^∞(Ω)`). -/
def IsBoundedW1p {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p volume Ω 2) : Prop :=
  MemLp (W1p.value u) ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- Essential boundedness of all weak first partial derivatives of an `H¹(Ω)` function. -/
def IsBoundedGradW1p {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p volume Ω 2) : Prop :=
  ∀ i : Fin d,
    MemLp (w1pPartialDerivL i u) ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

lemma isBoundedW1p_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p volume Ω 2) :
    IsBoundedW1p u ↔
      MemLp (W1p.value u) ∞ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

lemma isBoundedGradW1p_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p volume Ω 2) :
    IsBoundedGradW1p u ↔
      ∀ i : Fin d,
        MemLp (w1pPartialDerivL i u) ∞
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

/-- Time-discrete, continuous-space variational CHNS formulation
(`defn:variational_form_sem_disc`, `numerical_method.tex:59-92`).

Given `(v^k, φ^k, μ^k, p^k)` and `(v^{k+1}, φ^{k+1}, μ^{k+1}, p^{k+1})` in
`SobolevH10Vec Ω` and `W1p volume Ω 2`, this predicate asserts the momentum equation
(`eqn:nav_stokes_var_semi_disc`), weak solenoidality at steps `k` and `k+1`
(`eqn:cont_var_semi_disc`), chemical potential (`eqn:mu_eqn_var_semi_disc`), and
Cahn--Hilliard equation (`eqn:phi_eqn_var_semi_disc`), with `thermoFlux` enforcing
thermodynamic consistency (`eqn:thermo_consistency_semi_disc`). The continuity equation
(`eqn:cont_consv_var_semi_disc`) is derived in `Conservation.lean`. -/
structure IsSemiDiscreteCHNSSolution {d : ℕ} (hd : 1 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ρPos ρNeg ηPos ηNeg Pe Re We Cn Fr δt : ℝ)
    (v_k v_k1 : SobolevH10Vec Ω)
    (p_k p_k1 φ_k φ_k1 μ_k μ_k1 : W1p volume Ω 2) : Prop where
  /-- Weak momentum equation (`eqn:nav_stokes_var_semi_disc`). -/
  momentum :
    let vTilde := timeAvg v_k v_k1
    let pTilde := timeAvg p_k p_k1
    let φTilde := timeAvg φ_k φ_k1
    let μTilde := timeAvg μ_k μ_k1
    ∀ w : SobolevH10Vec Ω,
      (∑ i : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
            ((W1p.value (v_k1 i : W1p volume Ω 2) x -
              W1p.value (v_k i : W1p volume Ω 2) x) / δt))) +
      (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) *
            W1p.value (vTilde j : W1p volume Ω 2) x *
            w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)) +
      (1 / Pe) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ thermoFlux ρPos ρNeg Cn μTilde j x *
            w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)) -
      (Cn / We) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j (w i : W1p volume Ω 2))
          (fun x ↦ w1pPartialDerivL i φTilde x * w1pPartialDerivL j φTilde x)) -
      (1 / We) * (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i (w i : W1p volume Ω 2)) (W1p.value pTilde)) +
      (1 / Re) * (∑ i : Fin d, ∑ j : Fin d,
        l2Inner Ω (w1pPartialDerivL j (w i : W1p volume Ω 2))
          (fun x ↦ viscosity ηPos ηNeg (W1p.value φTilde x) *
            w1pPartialDerivL j (vTilde i : W1p volume Ω 2) x)) -
      (∑ i : Fin d,
        l2Inner Ω (W1p.value (w i : W1p volume Ω 2))
          (fun x ↦ density ρPos ρNeg (W1p.value φTilde x) * gravityVec hd i / Fr)) = 0
  /-- Weak solenoidality of `v^{k+1}` (`eqn:cont_var_semi_disc`). -/
  solenoidal_k1 :
    ∀ q : W1p volume Ω 2, l2Inner Ω (W1p.value q) (sobolevDivH10L v_k1) = 0
  /-- Weak solenoidality of `v^k` (inherited from step `k`). -/
  solenoidal_k :
    ∀ q : W1p volume Ω 2, l2Inner Ω (W1p.value q) (sobolevDivH10L v_k) = 0
  /-- Weak chemical potential equation (`eqn:mu_eqn_var_semi_disc`). -/
  chemPot :
    let φTilde := timeAvg φ_k φ_k1
    let μTilde := timeAvg μ_k μ_k1
    ∀ q : W1p volume Ω 2,
      -l2Inner Ω (W1p.value q) (W1p.value μTilde) +
      l2Inner Ω (W1p.value q) (fun x ↦ freeEnergyDeriv (W1p.value φTilde x)) +
      Cn ^ 2 * (∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i q) (w1pPartialDerivL i φTilde)) = 0
  /-- Weak Cahn--Hilliard equation (`eqn:phi_eqn_var_semi_disc`). -/
  cahnHilliard :
    let vTilde := timeAvg v_k v_k1
    let φTilde := timeAvg φ_k φ_k1
    let μTilde := timeAvg μ_k μ_k1
    ∀ q : W1p volume Ω 2,
      l2Inner Ω (W1p.value q)
        (fun x ↦ (W1p.value φ_k1 x - W1p.value φ_k x) / δt) -
      (∑ i : Fin d,
        l2Inner Ω (w1pPartialDerivL i q)
          (fun x ↦ W1p.value (vTilde i : W1p volume Ω 2) x * W1p.value φTilde x)) +
      (1 / (Pe * Cn)) *
        (∑ i : Fin d, l2Inner Ω (w1pPartialDerivL i q) (w1pPartialDerivL i μTilde)) = 0

end Papers.arxiv_2009_06628
