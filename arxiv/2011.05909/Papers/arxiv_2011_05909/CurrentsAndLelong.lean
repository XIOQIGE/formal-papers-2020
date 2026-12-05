module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05909.LinearLeafGeometry
public import PaperLib.Analysis.ExtensibleCurrent.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Complex.LeviForm

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Positive `(1,1)`-Currents, `dd^c`, and Riesz–Markov–Kakutani Kähler Measures

This module develops, completely under standard Lean axioms, the pluripotential-theoretic current
and Radon-measure foundations on `AmbientSpace = EuclideanSpace ℂ (Fin 2)` for `lelong.tex`
(Sections 1 and 2):

1. Complex `(1,1)`-covectors (`pos11Covector`), the standard Kähler form (`kahlerForm`), the
   unitary trace identity in `ℂ²`, the 6-element `ℂ`-basis of real `2`-covectors, completion of
   squares (`exists_eq_add_pos11Covector_of_nonneg`), and positive `(1,1)`-currents
   (`IsBidegree11`, `IsPositiveCurrent11`).
2. The `d^c` and `dd^c = i ∂∂̄` operators on test functions (`dcTestFormCLM`, `ddcTestFormCLM`) and
   currents (`ddcCurrent`, `IsDdcClosed`), their pointwise Hessian and `TauCeti.leviForm` formulas,
   and their holomorphic-curve pullback identity `(1 / 2) Δ(φ ∘ g)`.
3. Riesz–Markov–Kakutani measure representation of positive linear functionals on `𝓓(Ω, ℝ)`
   (`exists_measure_of_positive_testFun`, `measure_eq_of_eq_on_testFun`), and the Kähler trace
   measure and mass (`posCovectorMeasure`, `kahlerMeasure`, `kahlerMass`, `HasFiniteMass`,
   `NoSeparatrixMass`).

Companion module `Papers.arxiv_2011_05909.LelongAndSkoda` builds on this module to establish the
trivial extension across the origin, pointwise `(1,1)`-positivity, Lelong numbers, Skoda
finiteness, the smooth `d`-closed counterexample to literal bidisc monotonicity (Theorem 2.10),
directed harmonic currents, linear pushforwards, and periodic currents.
-/

public section

noncomputable section

open Complex Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions Topology ENNReal CompactlySupported BoundedContinuousFunction

namespace Papers.arxiv_2011_05909

/-! ### 1. Complex `(1,1)`-Covectors, Kähler Form `β`, and Positive `(1,1)`-Currents -/

/-- Auxiliary `ℝ`-bilinear wedge `(α ∧_ℝ β)(v) = α(v 0) * β(v 1) - α(v 1) * β(v 0)`. -/
def realWedge2 (α β : AmbientSpace →L[ℝ] ℂ) : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (((ContinuousLinearMap.lsmul ℝ ℂ).comp α).flip
    (ContinuousAlternatingMap.ofSubsingleton ℝ AmbientSpace ℂ (0 : Fin 1) β))

theorem realWedge2_apply (α β : AmbientSpace →L[ℝ] ℂ) (v : Fin 2 → AmbientSpace) :
    realWedge2 α β v = α (v 0) * β (v 1) - α (v 1) * β (v 0) := by
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv, realWedge2, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]; rfl

/-- Elementary positive `(1,1)`-covector `i ℓ ∧ ℓ̄` associated with `ℓ : AmbientSpace →L[ℂ] ℂ`. -/
def pos11Covector (ℓ : AmbientSpace →L[ℂ] ℂ) : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ :=
  Complex.I • realWedge2 (ℓ.restrictScalars ℝ)
    (Complex.conjCLE.toContinuousLinearMap.comp (ℓ.restrictScalars ℝ))
theorem pos11Covector_def (ℓ : AmbientSpace →L[ℂ] ℂ) : pos11Covector ℓ =
    Complex.I • realWedge2 (ℓ.restrictScalars ℝ)
      (Complex.conjCLE.toContinuousLinearMap.comp (ℓ.restrictScalars ℝ)) := by rfl
theorem pos11Covector_apply (ℓ : AmbientSpace →L[ℂ] ℂ)
    (v : Fin 2 → AmbientSpace) : pos11Covector ℓ v =
      Complex.I * (ℓ (v 0) * starRingEnd ℂ (ℓ (v 1)) - ℓ (v 1) * starRingEnd ℂ (ℓ (v 0))) := by
  simp [pos11Covector, realWedge2_apply]
@[simp, grind =] theorem pos11Covector_zero : pos11Covector (0 : AmbientSpace →L[ℂ] ℂ) = 0 := by
  ext v; simp [pos11Covector_apply]
@[simp, grind =] theorem pos11Covector_apply_complexLine (ℓ : AmbientSpace →L[ℂ] ℂ)
    (u : AmbientSpace) : pos11Covector ℓ ![u, Complex.I • u] = ((2 * ‖ℓ u‖ ^ 2 : ℝ) : ℂ) := by
  simp only [pos11Covector_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_smul,
    smul_eq_mul, map_mul, Complex.conj_I]
  have hnorm : ℓ u * (starRingEnd ℂ) (ℓ u) = ((‖ℓ u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc Complex.I * (ℓ u * (-Complex.I * (starRingEnd ℂ) (ℓ u)) -
        Complex.I * ℓ u * (starRingEnd ℂ) (ℓ u))
      = (-2 * (Complex.I * Complex.I)) * (ℓ u * (starRingEnd ℂ) (ℓ u)) := by ring
    _ = ((2 * ‖ℓ u‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I, hnorm]; push_cast; ring

/-- Standard Kähler `(1,1)`-covector `β = i dz ∧ dz̄ + i dw ∧ dw̄` on `AmbientSpace`. -/
def kahlerForm : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ :=
  pos11Covector zCoordCLM + pos11Covector wCoordCLM
theorem kahlerForm_def : kahlerForm = pos11Covector zCoordCLM + pos11Covector wCoordCLM := by rfl
@[simp, grind =] theorem kahlerForm_apply_complexLine (u : AmbientSpace) :
    kahlerForm ![u, Complex.I • u] = ((2 * ‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [kahlerForm_def, ContinuousAlternatingMap.add_apply, pos11Covector_apply_complexLine,
    pos11Covector_apply_complexLine, zCoordCLM_apply, wCoordCLM_apply]
  push_cast [norm_sq_ambientSpace u]; ring

/-- Unitary trace identity in `ℂ²`: pairing `ℓ = a dz + b dw` with `ℓ_⊥ = -b̄ dz + ā dw`
reconstructs `(|a|² + |b|²) β`. -/
theorem pos11Covector_add_orthog (a b : ℂ) :
    pos11Covector (a • zCoordCLM + b • wCoordCLM) +
      pos11Covector ((-star b) • zCoordCLM + (star a) • wCoordCLM) =
      ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) • kahlerForm := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    kahlerForm_def, pos11Covector_apply, add_apply, smul_apply, zCoordCLM_apply, wCoordCLM_apply,
    smul_eq_mul, starRingEnd_apply, star_add, star_mul', star_neg, star_star, Complex.ofReal_add]
  have ha : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  linear_combination
    Complex.I * (zCoord (v 0) * star (zCoord (v 1)) - zCoord (v 1) * star (zCoord (v 0)) +
      wCoord (v 0) * star (wCoord (v 1)) - wCoord (v 1) * star (wCoord (v 0))) * ha +
    Complex.I * (zCoord (v 0) * star (zCoord (v 1)) - zCoord (v 1) * star (zCoord (v 0)) +
      wCoord (v 0) * star (wCoord (v 1)) - wCoord (v 1) * star (wCoord (v 0))) * hb

/-- Holomorphic `(2,0)`-covector `dz ∧ dw` on `AmbientSpace`. -/
def hol20Covector : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ :=
  realWedge2 (zCoordCLM.restrictScalars ℝ) (wCoordCLM.restrictScalars ℝ)
theorem hol20Covector_def : hol20Covector =
    realWedge2 (zCoordCLM.restrictScalars ℝ) (wCoordCLM.restrictScalars ℝ) := by rfl
theorem hol20Covector_apply (v : Fin 2 → AmbientSpace) :
    hol20Covector v = zCoord (v 0) * wCoord (v 1) - zCoord (v 1) * wCoord (v 0) := by
  simp [hol20Covector, realWedge2_apply]
@[simp, grind =] theorem hol20Covector_apply_complexLine (u : AmbientSpace) :
    hol20Covector ![u, Complex.I • u] = 0 := by simp [hol20Covector_apply]; ring

/-- Antiholomorphic `(0,2)`-covector `dz̄ ∧ dw̄` on `AmbientSpace`. -/
def antihol02Covector : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ :=
  realWedge2 (Complex.conjCLE.toContinuousLinearMap.comp (zCoordCLM.restrictScalars ℝ))
    (Complex.conjCLE.toContinuousLinearMap.comp (wCoordCLM.restrictScalars ℝ))
theorem antihol02Covector_def : antihol02Covector =
    realWedge2 (Complex.conjCLE.toContinuousLinearMap.comp (zCoordCLM.restrictScalars ℝ))
      (Complex.conjCLE.toContinuousLinearMap.comp (wCoordCLM.restrictScalars ℝ)) := by rfl
theorem antihol02Covector_apply (v : Fin 2 → AmbientSpace) :
    antihol02Covector v = starRingEnd ℂ (zCoord (v 0)) * starRingEnd ℂ (wCoord (v 1)) -
      starRingEnd ℂ (zCoord (v 1)) * starRingEnd ℂ (wCoord (v 0)) := by
  simp [antihol02Covector, realWedge2_apply]
@[simp, grind =] theorem antihol02Covector_apply_complexLine (u : AmbientSpace) :
    antihol02Covector ![u, Complex.I • u] = 0 := by simp [antihol02Covector_apply]; ring

/-- Real basis vectors `e₁ = (1, 0), e₂ = (i, 0), e₃ = (0, 1), e₄ = (0, i)` of `AmbientSpace`. -/
def stdRealVec : Fin 4 → AmbientSpace
  | 0 => mkVec2 1 0 | 1 => mkVec2 Complex.I 0 | 2 => mkVec2 0 1 | 3 => mkVec2 0 Complex.I

private lemma i_smul_stdRealVec :
    Complex.I • stdRealVec 0 = stdRealVec 1 ∧ Complex.I • stdRealVec 1 = -stdRealVec 0 ∧
      Complex.I • stdRealVec 2 = stdRealVec 3 ∧ Complex.I • stdRealVec 3 = -stdRealVec 2 :=
  ⟨by apply ambientSpace_ext <;> simp [stdRealVec],
    by apply ambientSpace_ext <;> simp [stdRealVec],
    by apply ambientSpace_ext <;> simp [stdRealVec],
    by apply ambientSpace_ext <;> simp [stdRealVec]⟩

private lemma ambientSpace_eq_sum_stdRealVec (u : AmbientSpace) :
    u = (zCoord u).re • stdRealVec 0 + (zCoord u).im • stdRealVec 1 +
      (wCoord u).re • stdRealVec 2 + (wCoord u).im • stdRealVec 3 := by
  have hsmul : ∀ (r : ℝ) (p : AmbientSpace), r • p = (r : ℂ) • p := fun _ _ ↦ rfl
  rw [hsmul, hsmul, hsmul, hsmul]
  apply ambientSpace_ext <;> simp only [stdRealVec, zCoord_add, zCoord_smul, zCoord_mkVec2,
    wCoord_add, wCoord_smul, wCoord_mkVec2, mul_one, mul_zero, add_zero, zero_add]
  · exact (Complex.re_add_im (zCoord u)).symm
  · exact (Complex.re_add_im (wCoord u)).symm

/-- Continuous `ℂ`-linear evaluation of a `2`-covector at a fixed pair `![u, w]`. -/
def evalPairCLM (u w : AmbientSpace) : (AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun ω ↦ ω ![u, w], map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (‖u‖ * ‖w‖) (fun ω ↦ (ω.le_opNorm ![u, w]).trans_eq (by simp [Fin.prod_univ_two]; ring))

@[simp] theorem evalPairCLM_apply (u w : AmbientSpace) (ω : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :
    evalPairCLM u w ω = ω ![u, w] := by rfl

private theorem covector2_ext_six {ω₁ ω₂ : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ}
    (h01 : ω₁ ![stdRealVec 0, stdRealVec 1] = ω₂ ![stdRealVec 0, stdRealVec 1])
    (h23 : ω₁ ![stdRealVec 2, stdRealVec 3] = ω₂ ![stdRealVec 2, stdRealVec 3])
    (h02 : ω₁ ![stdRealVec 0, stdRealVec 2] = ω₂ ![stdRealVec 0, stdRealVec 2])
    (h03 : ω₁ ![stdRealVec 0, stdRealVec 3] = ω₂ ![stdRealVec 0, stdRealVec 3])
    (h12 : ω₁ ![stdRealVec 1, stdRealVec 2] = ω₂ ![stdRealVec 1, stdRealVec 2])
    (h13 : ω₁ ![stdRealVec 1, stdRealVec 3] = ω₂ ![stdRealVec 1, stdRealVec 3]) : ω₁ = ω₂ := by
  suffices hδ : ∀ δ : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ,
      δ ![stdRealVec 0, stdRealVec 1] = 0 → δ ![stdRealVec 2, stdRealVec 3] = 0 →
      δ ![stdRealVec 0, stdRealVec 2] = 0 → δ ![stdRealVec 0, stdRealVec 3] = 0 →
      δ ![stdRealVec 1, stdRealVec 2] = 0 → δ ![stdRealVec 1, stdRealVec 3] = 0 → δ = 0 by
    exact sub_eq_zero.mp (hδ (ω₁ - ω₂) (by simp [h01]) (by simp [h23]) (by simp [h02])
      (by simp [h03]) (by simp [h12]) (by simp [h13]))
  intro δ z01 z23 z02 z03 z12 z13
  have hswap : ∀ a b : AmbientSpace, δ ![b, a] = -δ ![a, b] := fun a b ↦ by
    have hp : (![b, a] : Fin 2 → AmbientSpace) = ![a, b] ∘ Equiv.swap 0 1 :=
      funext fun k ↦ by fin_cases k <;> rfl
    rw [hp]; exact δ.toAlternatingMap.map_swap (v := ![a, b]) (by decide : (0 : Fin 2) ≠ 1)
  have hdiag : ∀ a : AmbientSpace, δ ![a, a] = 0 := fun a ↦
    δ.map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (by decide)
  have hall : ∀ i j : Fin 4, δ ![stdRealVec i, stdRealVec j] = 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      (first
        | exact hdiag _ | exact z01 | exact z02 | exact z03 | exact z12 | exact z13 | exact z23
        | exact (hswap _ _).trans (by simp [z01, z02, z03, z12, z13, z23]))
  have hcurry : ∀ x y : AmbientSpace, δ ![x, y] = (δ.curryLeft x) ![y] := fun x y ↦
    (ContinuousAlternatingMap.curryLeft_apply_apply δ x ![y]).symm
  have hright : ∀ i : Fin 4, ∀ w : AmbientSpace, δ ![stdRealVec i, w] = 0 := fun i w ↦ by
    have h1 : ∀ y : AmbientSpace, (δ.curryLeft (stdRealVec i)) ![y] =
        ((δ.curryLeft (stdRealVec i)).curryLeft y) ![] := fun y ↦
      (ContinuousAlternatingMap.curryLeft_apply_apply (δ.curryLeft (stdRealVec i)) y ![]).symm
    rw [hcurry, h1, ambientSpace_eq_sum_stdRealVec w]
    simp only [map_add, map_smul, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ← h1, ← hcurry, hall i, smul_zero, add_zero]
  ext v; change δ v = 0
  rw [show v = ![v 0, v 1] from funext fun k ↦ by fin_cases k <;> rfl,
    hcurry, ambientSpace_eq_sum_stdRealVec (v 0)]
  simp only [map_add, map_smul, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ← hcurry, hright, smul_zero, add_zero]

/-- Four linear forms `dz, dw, dz + dw, dz + i dw` whose `pos11Covector`s span `(1,1)`-forms. -/
def pos11BasisLinForm : Fin 4 → (AmbientSpace →L[ℂ] ℂ)
  | 0 => zCoordCLM | 1 => wCoordCLM | 2 => zCoordCLM + wCoordCLM
  | 3 => zCoordCLM + Complex.I • wCoordCLM

/-- Continuous `ℂ`-linear coefficient functional for `hol20Covector` in the 6-covector basis. -/
def covectorCoeffHol20 : (AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) →L[ℂ] ℂ :=
  (1 / 4 : ℂ) • (evalPairCLM (stdRealVec 0) (stdRealVec 2) -
    evalPairCLM (stdRealVec 1) (stdRealVec 3) -
    Complex.I • (evalPairCLM (stdRealVec 0) (stdRealVec 3) +
      evalPairCLM (stdRealVec 1) (stdRealVec 2)))

/-- Continuous `ℂ`-linear coefficient functional for `antihol02Covector` in the 6-basis. -/
def covectorCoeffAntihol02 : (AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) →L[ℂ] ℂ :=
  (1 / 4 : ℂ) • (evalPairCLM (stdRealVec 0) (stdRealVec 2) -
    evalPairCLM (stdRealVec 1) (stdRealVec 3) +
    Complex.I • (evalPairCLM (stdRealVec 0) (stdRealVec 3) +
      evalPairCLM (stdRealVec 1) (stdRealVec 2)))

/-- Continuous `ℂ`-linear coefficient functionals for `pos11Covector (pos11BasisLinForm k)`. -/
def covectorCoeffPos : Fin 4 → ((AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) →L[ℂ] ℂ)
  | 2 => (1 / 4 : ℂ) • (evalPairCLM (stdRealVec 0) (stdRealVec 3) -
      evalPairCLM (stdRealVec 1) (stdRealVec 2))
  | 3 => (1 / 4 : ℂ) • (evalPairCLM (stdRealVec 0) (stdRealVec 2) +
      evalPairCLM (stdRealVec 1) (stdRealVec 3))
  | 0 => (1 / 2 : ℂ) • evalPairCLM (stdRealVec 0) (stdRealVec 1) -
      (1 / 4 : ℂ) • (evalPairCLM (stdRealVec 0) (stdRealVec 3) -
        evalPairCLM (stdRealVec 1) (stdRealVec 2)) -
      (1 / 4 : ℂ) • (evalPairCLM (stdRealVec 0) (stdRealVec 2) +
        evalPairCLM (stdRealVec 1) (stdRealVec 3))
  | 1 => (1 / 2 : ℂ) • evalPairCLM (stdRealVec 2) (stdRealVec 3) -
      (1 / 4 : ℂ) • (evalPairCLM (stdRealVec 0) (stdRealVec 3) -
        evalPairCLM (stdRealVec 1) (stdRealVec 2)) -
      (1 / 4 : ℂ) • (evalPairCLM (stdRealVec 0) (stdRealVec 2) +
        evalPairCLM (stdRealVec 1) (stdRealVec 3))

private lemma complex_I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring
private lemma complex_I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring

/-- Explicit 6-element `ℂ`-basis expansion of every real `2`-covector on `AmbientSpace`. -/
theorem covector2_eq_basis_sum (ω : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :
    ω = covectorCoeffHol20 ω • hol20Covector + covectorCoeffAntihol02 ω • antihol02Covector +
      ∑ k : Fin 4, covectorCoeffPos k ω • pos11Covector (pos11BasisLinForm k) := by
  refine covector2_ext_six ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · simp only [Fin.sum_univ_four, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, covectorCoeffHol20, covectorCoeffAntihol02,
      covectorCoeffPos, pos11BasisLinForm, add_apply, sub_apply, smul_apply, evalPairCLM_apply,
      hol20Covector_apply, antihol02Covector_apply, pos11Covector_apply, stdRealVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, zCoordCLM_apply, wCoordCLM_apply,
      zCoord_mkVec2, wCoord_mkVec2, smul_eq_mul, map_add, map_mul, map_zero, map_one,
      Complex.conj_I]
    ring_nf; simp only [Complex.I_sq, complex_I_pow_four]; ring

@[simp] theorem covectorCoeffPos_hol20Covector (k : Fin 4) :
    covectorCoeffPos k hol20Covector = 0 := by
  fin_cases k <;> simp only [covectorCoeffPos, add_apply, sub_apply, smul_apply, evalPairCLM_apply,
    hol20Covector_apply, stdRealVec, Matrix.cons_val_zero, Matrix.cons_val_one, zCoord_mkVec2,
    wCoord_mkVec2, smul_eq_mul]
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring_nf; rw [Complex.I_sq]; ring

@[simp] theorem covectorCoeffPos_antihol02Covector (k : Fin 4) :
    covectorCoeffPos k antihol02Covector = 0 := by
  fin_cases k <;> simp only [covectorCoeffPos, add_apply, sub_apply, smul_apply, evalPairCLM_apply,
    antihol02Covector_apply, stdRealVec, Matrix.cons_val_zero, Matrix.cons_val_one, zCoord_mkVec2,
    wCoord_mkVec2, smul_eq_mul, map_zero, map_one, Complex.conj_I]
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring_nf; rw [Complex.I_sq]; ring

@[simp] theorem covectorCoeffHol20_pos11Covector (ℓ : AmbientSpace →L[ℂ] ℂ) :
    covectorCoeffHol20 (pos11Covector ℓ) = 0 := by
  obtain ⟨he0, -, he2, -⟩ := i_smul_stdRealVec
  simp only [covectorCoeffHol20, smul_apply, sub_apply, add_apply, evalPairCLM_apply, ← he0, ← he2,
    pos11Covector_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, smul_eq_mul,
    map_mul, Complex.conj_I]
  ring_nf; simp only [complex_I_pow_three]; ring

@[simp] theorem covectorCoeffAntihol02_pos11Covector (ℓ : AmbientSpace →L[ℂ] ℂ) :
    covectorCoeffAntihol02 (pos11Covector ℓ) = 0 := by
  obtain ⟨he0, -, he2, -⟩ := i_smul_stdRealVec
  simp only [covectorCoeffAntihol02, smul_apply, sub_apply, add_apply, evalPairCLM_apply, ← he0,
    ← he2, pos11Covector_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, smul_eq_mul,
    map_mul, Complex.conj_I]
  ring_nf; simp only [complex_I_pow_three]; ring

@[simp] theorem covectorCoeffPos_kahlerForm_zero : covectorCoeffPos 0 kahlerForm = 1 := by
  simp only [covectorCoeffPos, kahlerForm_def, add_apply, sub_apply, smul_apply, evalPairCLM_apply,
    ContinuousAlternatingMap.add_apply, pos11Covector_apply, stdRealVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, zCoordCLM_apply, wCoordCLM_apply, zCoord_mkVec2, wCoord_mkVec2,
    smul_eq_mul, map_zero, map_one, Complex.conj_I]; ring_nf; simp only [Complex.I_sq]; norm_num

@[simp] theorem covectorCoeffPos_kahlerForm_one : covectorCoeffPos 1 kahlerForm = 1 := by
  simp only [covectorCoeffPos, kahlerForm_def, add_apply, sub_apply, smul_apply, evalPairCLM_apply,
    ContinuousAlternatingMap.add_apply, pos11Covector_apply, stdRealVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, zCoordCLM_apply, wCoordCLM_apply, zCoord_mkVec2, wCoord_mkVec2,
    smul_eq_mul, map_zero, map_one, Complex.conj_I]; ring_nf; simp only [Complex.I_sq]; norm_num

@[simp] theorem covectorCoeffPos_kahlerForm_two : covectorCoeffPos 2 kahlerForm = 0 := by
  simp only [covectorCoeffPos, kahlerForm_def, sub_apply, smul_apply, evalPairCLM_apply,
    ContinuousAlternatingMap.add_apply, pos11Covector_apply, stdRealVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, zCoordCLM_apply, wCoordCLM_apply, zCoord_mkVec2, wCoord_mkVec2,
    smul_eq_mul, map_zero, map_one, Complex.conj_I]; ring

@[simp] theorem covectorCoeffPos_kahlerForm_three : covectorCoeffPos 3 kahlerForm = 0 := by
  simp only [covectorCoeffPos, kahlerForm_def, add_apply, smul_apply, evalPairCLM_apply,
    ContinuousAlternatingMap.add_apply, pos11Covector_apply, stdRealVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, zCoordCLM_apply, wCoordCLM_apply, zCoord_mkVec2, wCoord_mkVec2,
    smul_eq_mul, map_zero, map_one, Complex.conj_I]; ring

private lemma basis_complexLine_norms :
    ‖(1 : ℂ) + 1‖ ^ 2 = 4 ∧ ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 ∧
      ‖(1 : ℂ) + -Complex.I‖ ^ 2 = 2 ∧ ‖(1 : ℂ) + Complex.I * -Complex.I‖ ^ 2 = 4 :=
  ⟨by norm_num, by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num,
    by rw [Complex.sq_norm, Complex.normSq_apply]; norm_num, by
      rw [show (1 : ℂ) + Complex.I * -Complex.I = 2 by rw [mul_neg, Complex.I_mul_I]; norm_num]
      norm_num⟩

/-- Two `(1,1)`-covectors coincide whenever they agree on all complex lines `![u, I • u]`. -/
theorem ext_bidegree11_of_apply_complexLine {η₁ η₂ : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ}
    (h1_hol : covectorCoeffHol20 η₁ = 0) (h1_anti : covectorCoeffAntihol02 η₁ = 0)
    (h2_hol : covectorCoeffHol20 η₂ = 0) (h2_anti : covectorCoeffAntihol02 η₂ = 0)
    (hline : ∀ u : AmbientSpace, η₁ ![u, Complex.I • u] = η₂ ![u, Complex.I • u]) : η₁ = η₂ := by
  suffices h0 : ∀ δ : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ,
      covectorCoeffHol20 δ = 0 → covectorCoeffAntihol02 δ = 0 →
      (∀ u : AmbientSpace, δ ![u, Complex.I • u] = 0) → δ = 0 by
    exact sub_eq_zero.mp (h0 (η₁ - η₂) (by simp [h1_hol, h2_hol]) (by simp [h1_anti, h2_anti])
      (fun u ↦ by simp [hline u]))
  intro δ hhol hanti hu
  have hsum : δ = ∑ k : Fin 4, covectorCoeffPos k δ • pos11Covector (pos11BasisLinForm k) := by
    have hb := covector2_eq_basis_sum δ; rw [hhol, hanti] at hb; ext v
    simpa [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply] using
      congrArg (fun A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ ↦ A v) hb
  have eval_at : ∀ z w : ℂ, (∑ k : Fin 4, covectorCoeffPos k δ *
      pos11Covector (pos11BasisLinForm k) ![mkVec2 z w, Complex.I • mkVec2 z w]) = 0 :=
    fun z w ↦ by
      have h := hu (mkVec2 z w); rw [hsum] at h
      simpa [Fin.sum_univ_four, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul] using h
  obtain ⟨hn11, hn1pI, hn1I, hn1II⟩ := basis_complexLine_norms
  have h10 := eval_at 1 0; have h01 := eval_at 0 1
  have h11 := eval_at 1 1; have h1mI := eval_at 1 (-Complex.I)
  simp only [Fin.sum_univ_four, pos11BasisLinForm, pos11Covector_apply_complexLine,
    add_apply, smul_apply, zCoordCLM_apply, wCoordCLM_apply, zCoord_mkVec2, wCoord_mkVec2,
    smul_eq_mul, add_zero, zero_add, mul_zero, mul_one, norm_one, norm_zero, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hn11, hn1pI, hn1I, hn1II, norm_neg,
    Complex.norm_I] at h10 h01 h11 h1mI
  push_cast at h10 h01 h11 h1mI
  have hc2 : covectorCoeffPos 2 δ = 0 := by linear_combination (h11 - h10 - h01) / 4
  have hc3 : covectorCoeffPos 3 δ = 0 := by linear_combination (h1mI - h10 - h01) / 4
  have hc0 : covectorCoeffPos 0 δ = 0 := by linear_combination h10 / 2 - hc2 - hc3
  have hc1 : covectorCoeffPos 1 δ = 0 := by linear_combination h01 / 2 - hc2 - hc3
  ext v; rw [hsum, Fin.sum_univ_four, hc0, hc1, hc2, hc3]; simp

/-- Elementary completion-of-squares decomposition in `ℂ²`: every `(1,1)`-covector `η` that is
real and nonnegative on all complex lines `![u, I • u]` is the sum of two `pos11Covector`s. -/
theorem exists_eq_add_pos11Covector_of_nonneg (η : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)
    (hhol : covectorCoeffHol20 η = 0) (hanti : covectorCoeffAntihol02 η = 0)
    (hpos : ∀ u : AmbientSpace,
      (η ![u, Complex.I • u]).im = 0 ∧ 0 ≤ (η ![u, Complex.I • u]).re) :
    ∃ ℓ₁ ℓ₂ : AmbientSpace →L[ℂ] ℂ, η = pos11Covector ℓ₁ + pos11Covector ℓ₂ := by
  have hsum : η = ∑ k : Fin 4, covectorCoeffPos k η • pos11Covector (pos11BasisLinForm k) := by
    have hb := covector2_eq_basis_sum η; rw [hhol, hanti] at hb; ext v
    simpa [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply] using
      congrArg (fun A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ ↦ A v) hb
  have him_eval : ∀ z w : ℂ, (∑ k : Fin 4, (covectorCoeffPos k η).im *
      (2 * ‖pos11BasisLinForm k (mkVec2 z w)‖ ^ 2)) = 0 := fun z w ↦ by
    have h := (hpos (mkVec2 z w)).1; rw [hsum] at h
    simpa only [Fin.sum_univ_four, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, pos11Covector_apply_complexLine, smul_eq_mul,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      using h
  obtain ⟨hn11, hn1pI, hn1I, hn1II⟩ := basis_complexLine_norms
  have hi10 := him_eval 1 0; have hi01 := him_eval 0 1
  have hi11 := him_eval 1 1; have hi1mI := him_eval 1 (-Complex.I)
  simp only [Fin.sum_univ_four, pos11BasisLinForm, add_apply, smul_apply, zCoordCLM_apply,
    wCoordCLM_apply, zCoord_mkVec2, wCoord_mkVec2, smul_eq_mul, add_zero, zero_add, mul_zero,
    mul_one, norm_one, norm_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, hn11, hn1pI, hn1I, hn1II, norm_neg, Complex.norm_I] at hi10 hi01 hi11 hi1mI
  have him2 : (covectorCoeffPos 2 η).im = 0 := by linarith
  have him3 : (covectorCoeffPos 3 η).im = 0 := by linarith
  have him0 : (covectorCoeffPos 0 η).im = 0 := by linarith
  have him1 : (covectorCoeffPos 1 η).im = 0 := by linarith
  let r0 := (covectorCoeffPos 0 η).re; let r1 := (covectorCoeffPos 1 η).re
  let r2 := (covectorCoeffPos 2 η).re; let r3 := (covectorCoeffPos 3 η).re
  let p := r0 + r2 + r3; let q := r1 + r2 + r3; let β : ℂ := (r2 : ℂ) - Complex.I * (r3 : ℂ)
  have hQ_eq : ∀ u : AmbientSpace, η ![u, Complex.I • u] =
      ((2 * (p * ‖zCoord u‖ ^ 2 + q * ‖wCoord u‖ ^ 2 +
        2 * (β * zCoord u * star (wCoord u)).re) : ℝ) : ℂ) := fun u ↦ by
    have hc_real : ∀ k : Fin 4, covectorCoeffPos k η = ((covectorCoeffPos k η).re : ℂ) :=
      fun k ↦ by apply Complex.ext <;> [simp; (fin_cases k <;> simp [him0, him1, him2, him3])]
    rw [hsum, Fin.sum_univ_four, hc_real 0, hc_real 1, hc_real 2, hc_real 3]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      pos11BasisLinForm, pos11Covector_apply_complexLine, add_apply, smul_apply,
      zCoordCLM_apply, wCoordCLM_apply, smul_eq_mul]; norm_cast
    have hzw1 : ‖zCoord u + wCoord u‖ ^ 2 =
        ‖zCoord u‖ ^ 2 + ‖wCoord u‖ ^ 2 + 2 * (zCoord u * star (wCoord u)).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hzw2 : ‖zCoord u + Complex.I * wCoord u‖ ^ 2 = ‖zCoord u‖ ^ 2 + ‖wCoord u‖ ^ 2 +
        2 * ((-Complex.I) * zCoord u * star (wCoord u)).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have hβre : (β * zCoord u * star (wCoord u)).re = r2 * (zCoord u * star (wCoord u)).re +
        r3 * ((-Complex.I) * zCoord u * star (wCoord u)).re := by
      simp only [β, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
        Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [hzw1, hzw2, hβre]; dsimp [p, q, r0, r1, r2, r3]; ring
  have hQ_nonneg : ∀ z w : ℂ, 0 ≤ p * ‖z‖ ^ 2 + q * ‖w‖ ^ 2 + 2 * (β * z * star w).re :=
    fun z w ↦ by
      have h := (hpos (mkVec2 z w)).2
      rw [hQ_eq, Complex.ofReal_re, zCoord_mkVec2, wCoord_mkVec2] at h; linarith
  have hp_nn : 0 ≤ p := by simpa using hQ_nonneg 1 0
  have hq_nn : 0 ≤ q := by simpa using hQ_nonneg 0 1
  have hb_mul : β * star β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  by_cases hp_pos : 0 < p
  · have hdisc : 0 ≤ q - ‖β‖ ^ 2 / p := by
      have htest := hQ_nonneg (-star β / (p : ℂ)) 1
      have h1 : ‖-star β / (p : ℂ)‖ ^ 2 = ‖β‖ ^ 2 / p ^ 2 := by
        rw [norm_div, norm_neg, norm_star, Complex.norm_of_nonneg hp_pos.le, div_pow]
      have hmul : β * (-star β / (p : ℂ)) * star (1 : ℂ) = -(((‖β‖ ^ 2 / p : ℝ) : ℂ)) := by
        rw [star_one, mul_one, neg_div, mul_neg, ← mul_div_assoc, hb_mul]; push_cast; rfl
      rw [h1, norm_one, one_pow, mul_one, hmul, Complex.neg_re, Complex.ofReal_re] at htest
      linarith [show p * (‖β‖ ^ 2 / p ^ 2) = ‖β‖ ^ 2 / p by field_simp [hp_pos.ne']]
    let s1 := Real.sqrt p; let s2 := Real.sqrt (q - ‖β‖ ^ 2 / p)
    have hs1_ne : (s1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp_pos).ne'
    let ℓ₁ : AmbientSpace →L[ℂ] ℂ := (s1 : ℂ) • zCoordCLM + (star β / (s1 : ℂ)) • wCoordCLM
    let ℓ₂ : AmbientSpace →L[ℂ] ℂ := (s2 : ℂ) • wCoordCLM
    refine ⟨ℓ₁, ℓ₂, ext_bidegree11_of_apply_complexLine hhol hanti (by simp) (by simp) fun u ↦ ?_⟩
    rw [hQ_eq u, ContinuousAlternatingMap.add_apply, pos11Covector_apply_complexLine,
      pos11Covector_apply_complexLine]; norm_cast
    have hs1_sq : s1 ^ 2 = p := Real.sq_sqrt hp_nn
    have hs2_sq : s2 ^ 2 = q - ‖β‖ ^ 2 / p := Real.sq_sqrt hdisc
    have hnorm2 : ‖ℓ₂ u‖ ^ 2 = (q - ‖β‖ ^ 2 / p) * ‖wCoord u‖ ^ 2 := by
      rw [show ℓ₂ u = (s2 : ℂ) * wCoord u by simp [ℓ₂], norm_mul,
        Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hs2_sq]
    have hnorm1 : ‖ℓ₁ u‖ ^ 2 = p * ‖zCoord u‖ ^ 2 + (‖β‖ ^ 2 / p) * ‖wCoord u‖ ^ 2 +
        2 * (β * zCoord u * star (wCoord u)).re := by
      rw [show ℓ₁ u = (s1 : ℂ) * zCoord u + (star β / (s1 : ℂ)) * wCoord u by simp [ℓ₁],
        Complex.sq_norm, Complex.normSq_add]
      have ht1 : Complex.normSq ((s1 : ℂ) * zCoord u) = p * ‖zCoord u‖ ^ 2 := by
        rw [map_mul, Complex.normSq_ofReal, ← sq, hs1_sq, Complex.normSq_eq_norm_sq]
      have ht2 : Complex.normSq (star β / (s1 : ℂ) * wCoord u) =
          (‖β‖ ^ 2 / p) * ‖wCoord u‖ ^ 2 := by
        rw [map_mul, map_div₀, ← starRingEnd_apply, Complex.normSq_conj, Complex.normSq_ofReal,
          ← sq, hs1_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hconj : (s1 : ℂ) * zCoord u * (starRingEnd ℂ) (star β / (s1 : ℂ) * wCoord u) =
          β * zCoord u * star (wCoord u) := by
        rw [map_mul, map_div₀, Complex.conj_ofReal, starRingEnd_apply, star_star,
          starRingEnd_apply]; field_simp [hs1_ne]
      rw [ht1, ht2, hconj]
    linarith
  · have hp0 : p = 0 := le_antisymm (not_lt.mp hp_pos) hp_nn
    have hβ0 : β = 0 := by
      by_contra hβ_ne
      have hbC : (‖β‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hβ_ne).ne'
      have htest := hQ_nonneg (-(((q + 1) / ‖β‖ ^ 2 : ℝ) : ℂ) * star β) 1
      have hmul : β * (-(((q + 1) / ‖β‖ ^ 2 : ℝ) : ℂ) * star β) * star (1 : ℂ) =
          -(((q + 1 : ℝ) : ℂ)) := by
        rw [star_one, mul_one, show β * (-(((q + 1) / ‖β‖ ^ 2 : ℝ) : ℂ) * star β) =
          -(((q + 1) / ‖β‖ ^ 2 : ℝ) : ℂ) * (β * star β) by ring, hb_mul]
        push_cast; field_simp [hbC]
      rw [hp0, zero_mul, zero_add, norm_one, one_pow, mul_one, hmul, Complex.neg_re,
        Complex.ofReal_re] at htest; linarith
    let ℓ₁ : AmbientSpace →L[ℂ] ℂ := (Real.sqrt q : ℂ) • wCoordCLM
    refine ⟨ℓ₁, 0, ext_bidegree11_of_apply_complexLine hhol hanti (by simp) (by simp) fun u ↦ ?_⟩
    rw [pos11Covector_zero, add_zero, hQ_eq u, hp0, hβ0, pos11Covector_apply_complexLine,
      show ℓ₁ u = (Real.sqrt q : ℂ) * wCoord u by simp [ℓ₁], norm_mul,
      Complex.norm_of_nonneg (Real.sqrt_nonneg q), mul_pow, Real.sq_sqrt hq_nn]; simp

/-- Continuous `ℂ`-linear operator `φ ↦ (p ↦ φ p • η)` on `𝓓(Ω, ℂ)` for a `2`-covector `η`. -/
def smulConstCovectorCLM (Ω : Opens AmbientSpace) (η : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :
    𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :=
  TestFunction.postcompCLMℂ (ContinuousLinearMap.toSpanSingleton ℂ η)
theorem smulConstCovectorCLM_def (Ω : Opens AmbientSpace) (η : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :
    smulConstCovectorCLM Ω η =
      TestFunction.postcompCLMℂ (ContinuousLinearMap.toSpanSingleton ℂ η) := by rfl
@[simp, grind =] theorem smulConstCovectorCLM_apply (Ω : Opens AmbientSpace)
    (η : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) (φ : 𝓓(Ω, ℂ)) (p : AmbientSpace) :
    smulConstCovectorCLM Ω η φ p = φ p • η := by simp [smulConstCovectorCLM_def]

/-- Decomposition of any test `2`-form `ω` in the 6-element constant covector basis. -/
theorem testForm2_eq_basis_sum {Ω : Opens AmbientSpace}
    (ω : 𝓓(Ω, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) :
    ω = smulConstCovectorCLM Ω hol20Covector (TestFunction.postcompCLMℂ covectorCoeffHol20 ω) +
      smulConstCovectorCLM Ω antihol02Covector
        (TestFunction.postcompCLMℂ covectorCoeffAntihol02 ω) +
      ∑ k : Fin 4, smulConstCovectorCLM Ω (pos11Covector (pos11BasisLinForm k))
        (TestFunction.postcompCLMℂ (covectorCoeffPos k) ω) := by
  ext p v; simpa [Fin.sum_univ_four] using
    congrArg (fun A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ ↦ A v) (covector2_eq_basis_sum (ω p))

/-- A dimension-`2` current `T` on `Ω` has bidegree `(1,1)` if it annihilates `(2,0)` and `(0,2)`
test forms. -/
def IsBidegree11 {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) : Prop :=
  ∀ φ : 𝓓(Ω, ℂ), T (smulConstCovectorCLM Ω hol20Covector φ) = 0 ∧
    T (smulConstCovectorCLM Ω antihol02Covector φ) = 0
theorem isBidegree11_def {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) :
    IsBidegree11 T = ∀ φ : 𝓓(Ω, ℂ), T (smulConstCovectorCLM Ω hol20Covector φ) = 0 ∧
      T (smulConstCovectorCLM Ω antihol02Covector φ) = 0 := by rfl
@[simp, grind =] theorem isBidegree11_iff {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} : IsBidegree11 T ↔ ∀ φ : 𝓓(Ω, ℂ),
      T (smulConstCovectorCLM Ω hol20Covector φ) = 0 ∧
        T (smulConstCovectorCLM Ω antihol02Covector φ) = 0 := Iff.rfl

/-- A dimension-`2` current `T` on `Ω` is a positive `(1,1)`-current if it has bidegree `(1,1)` and
evaluates to a nonnegative real number against `φ • i ℓ ∧ ℓ̄` for every `ℓ : AmbientSpace →L[ℂ] ℂ`
and nonnegative real-valued `φ ∈ 𝓓(Ω, ℂ)`. -/
def IsPositiveCurrent11 {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) : Prop :=
  IsBidegree11 T ∧ ∀ (ℓ : AmbientSpace →L[ℂ] ℂ) (φ : 𝓓(Ω, ℂ)),
    (∀ p, (φ p).im = 0 ∧ 0 ≤ (φ p).re) →
      (T (smulConstCovectorCLM Ω (pos11Covector ℓ) φ)).im = 0 ∧
        0 ≤ (T (smulConstCovectorCLM Ω (pos11Covector ℓ) φ)).re
theorem isPositiveCurrent11_def {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) :
    IsPositiveCurrent11 T = (IsBidegree11 T ∧ ∀ (ℓ : AmbientSpace →L[ℂ] ℂ) (φ : 𝓓(Ω, ℂ)),
      (∀ p, (φ p).im = 0 ∧ 0 ≤ (φ p).re) →
        (T (smulConstCovectorCLM Ω (pos11Covector ℓ) φ)).im = 0 ∧
          0 ≤ (T (smulConstCovectorCLM Ω (pos11Covector ℓ) φ)).re) := by rfl
@[simp, grind =] theorem isPositiveCurrent11_iff {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} : IsPositiveCurrent11 T ↔
      IsBidegree11 T ∧ ∀ (ℓ : AmbientSpace →L[ℂ] ℂ) (φ : 𝓓(Ω, ℂ)),
        (∀ p, (φ p).im = 0 ∧ 0 ≤ (φ p).re) →
          (T (smulConstCovectorCLM Ω (pos11Covector ℓ) φ)).im = 0 ∧
            0 ≤ (T (smulConstCovectorCLM Ω (pos11Covector ℓ) φ)).re := Iff.rfl

theorem isPositiveCurrent11_zero (Ω : Opens AmbientSpace) :
    IsPositiveCurrent11 (0 : Distribution.CurrentDim Ω 2) :=
  ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩

/-! ### 2. The `dd^c = i ∂∂̄` Operator on Test Functions and Currents -/

/-- Promotion of a real scalar test function `φ ∈ 𝓓(Ω, ℝ)` to `𝓓(Ω, ℂ)`. -/
def ofRealTestFun (Ω : Opens AmbientSpace) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM
theorem ofRealTestFun_def (Ω : Opens AmbientSpace) :
    ofRealTestFun Ω = TestFunction.postcompCLM Complex.ofRealCLM := by rfl
@[simp, grind =] theorem ofRealTestFun_apply (Ω : Opens AmbientSpace) (φ : 𝓓(Ω, ℝ))
    (p : AmbientSpace) : ofRealTestFun Ω φ p = (φ p : ℂ) := by rfl

/-- Real-linear operator `v ↦ I • v` on `AmbientSpace`. -/
def mulICLM : AmbientSpace →L[ℝ] AmbientSpace :=
  (Complex.I • ContinuousLinearMap.id ℂ AmbientSpace).restrictScalars ℝ
@[simp] theorem mulICLM_apply (v : AmbientSpace) : mulICLM v = Complex.I • v := by rfl

/-- Continuous `ℂ`-linear map sending `α : AmbientSpace →L[ℝ] ℂ` to `![v] ↦ -(1 / 2) α(I • v)`. -/
def dcCovectorCLM : (AmbientSpace →L[ℝ] ℂ) →L[ℂ] (AmbientSpace [⋀^Fin 1]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ -(1 / 2 : ℂ) •
        ContinuousAlternatingMap.ofSubsingleton ℝ AmbientSpace ℂ (0 : Fin 1) (α.comp mulICLM)
      map_add' := fun α₁ α₂ ↦ by
        ext v; change -(1 / 2 : ℂ) * (α₁ _ + α₂ _) = -(1 / 2 : ℂ) * α₁ _ + -(1 / 2 : ℂ) * α₂ _
        ring
      map_smul' := fun c α ↦ by
        ext v; change -(1 / 2 : ℂ) * (c * α _) = c * (-(1 / 2 : ℂ) * α _); ring }
    1 (fun α ↦ ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change ‖-(1 / 2 : ℂ) * α (Complex.I • v 0)‖ ≤ 1 * ‖α‖ * ∏ i : Fin 1, ‖v i‖
      rw [Fin.prod_univ_one, norm_mul, norm_neg, norm_div, norm_one, RCLike.norm_ofNat]
      calc (1 / 2 : ℝ) * ‖α (Complex.I • v 0)‖ ≤ ‖α (Complex.I • v 0)‖ :=
            by nlinarith [norm_nonneg (α (Complex.I • v 0))]
        _ ≤ ‖α‖ * ‖Complex.I • v 0‖ := α.le_opNorm _
        _ = 1 * ‖α‖ * ‖v 0‖ := by simp [norm_smul])
@[simp] theorem dcCovectorCLM_apply (α : AmbientSpace →L[ℝ] ℂ) (v : Fin 1 → AmbientSpace) :
    dcCovectorCLM α v = -(1 / 2 : ℂ) * α (Complex.I • v 0) := by rfl

/-- Twisted differential `d^c : 𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, ...)` normalized so `dd^c = i ∂∂̄`. -/
def dcTestFormCLM (Ω : Opens AmbientSpace) :
    𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, AmbientSpace [⋀^Fin 1]→L[ℝ] ℂ) :=
  (TestFunction.postcompCLMℂ dcCovectorCLM).comp (TestFunction.fderivCLM ℂ (⊤ : ℕ∞) (⊤ : ℕ∞))
theorem dcTestFormCLM_def (Ω : Opens AmbientSpace) : dcTestFormCLM Ω =
    (TestFunction.postcompCLMℂ dcCovectorCLM).comp
      (TestFunction.fderivCLM ℂ (⊤ : ℕ∞) (⊤ : ℕ∞)) := by rfl
@[simp, grind =] theorem dcTestFormCLM_apply (Ω : Opens AmbientSpace) (φ : 𝓓(Ω, ℂ))
    (p : AmbientSpace) (v : Fin 1 → AmbientSpace) : dcTestFormCLM Ω φ p v =
      -(1 / 2 : ℂ) * fderiv ℝ (φ : AmbientSpace → ℂ) p (Complex.I • v 0) := by
  have hf := TestFunction.fderivCLM_apply_of_le (𝕜 := ℂ) (k := (⊤ : ℕ∞)) φ le_top
  rw [dcTestFormCLM_def, ContinuousLinearMap.comp_apply, TestFunction.postcompCLMℂ_apply,
    congrFun hf p, dcCovectorCLM_apply]

/-- Complex `dd^c = d ∘ d^c = i ∂∂̄` operator on test functions `𝓓(Ω, ℂ)`. -/
def ddcTestFormCLM (Ω : Opens AmbientSpace) :
    𝓓(Ω, ℂ) →L[ℂ] 𝓓(Ω, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) :=
  TestFunction.extDerivCLMℂ.comp (dcTestFormCLM Ω)
theorem ddcTestFormCLM_def (Ω : Opens AmbientSpace) :
    ddcTestFormCLM Ω = TestFunction.extDerivCLMℂ.comp (dcTestFormCLM Ω) := by rfl

@[simp] theorem ddcTestFormCLM_monoCLMℂ {Ω Ω' : Opens AmbientSpace} (h : Ω' ≤ Ω) (φ : 𝓓(Ω', ℂ)) :
    ddcTestFormCLM Ω (TestFunction.monoCLMℂ φ) = TestFunction.monoCLMℂ (ddcTestFormCLM Ω' φ) := by
  have hdc : dcTestFormCLM Ω (TestFunction.monoCLMℂ φ) =
      TestFunction.monoCLMℂ (dcTestFormCLM Ω' φ) := by
    ext p v
    have hfun : ((TestFunction.monoCLMℂ φ : 𝓓(Ω, ℂ)) : AmbientSpace → ℂ) = φ :=
      funext fun q ↦ TestFunction.monoCLMℂ_apply h φ q
    simp [dcTestFormCLM_apply, h, hfun]
  rw [ddcTestFormCLM_def, ContinuousLinearMap.comp_apply, hdc, TestFunction.extDerivCLMℂ_monoCLMℂ,
    ddcTestFormCLM_def, ContinuousLinearMap.comp_apply]

theorem tsupport_ddcTestFormCLM_subset {Ω : Opens AmbientSpace} (φ : 𝓓(Ω, ℂ)) :
    tsupport (ddcTestFormCLM Ω φ : AmbientSpace → AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) ⊆ tsupport φ := by
  refine (TestFunction.tsupport_extDerivCLMℂ_subset _).trans
    (closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport _))
  by_contra hnot
  have hz : (φ : AmbientSpace → ℂ) =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  exact hp (by ext v; simp [dcTestFormCLM_apply, hz.fderiv_eq])

private lemma second_fderiv_symm_testFun {Ω : Opens AmbientSpace} (φ : 𝓓(Ω, ℝ))
    (p a b : AmbientSpace) : fderiv ℝ (fderiv ℝ (φ : AmbientSpace → ℝ)) p a b =
      fderiv ℝ (fderiv ℝ (φ : AmbientSpace → ℝ)) p b a :=
  second_derivative_symmetric (fun y ↦ (φ.contDiff.differentiable (by simp) y).hasFDerivAt)
    (((φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (x := p)).hasFDerivAt_fderiv
      le_rfl) a b

/-- Pointwise Hessian formula for `ddcTestFormCLM` on a real-valued test function `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem ddcTestFormCLM_ofReal_apply {Ω : Opens AmbientSpace} (φ : 𝓓(Ω, ℝ))
    (p u v : AmbientSpace) : (ddcTestFormCLM Ω (ofRealTestFun Ω φ) p) ![u, v] =
      (((1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ (φ : AmbientSpace → ℝ)) p (Complex.I • u) v -
        fderiv ℝ (fderiv ℝ (φ : AmbientSpace → ℝ)) p (Complex.I • v) u) : ℝ) : ℂ) := by
  rw [ddcTestFormCLM_def, ContinuousLinearMap.comp_apply, TestFunction.extDerivCLMℂ_apply,
    TauCeti.extDeriv_apply_pair_of_differentiableAt
      (((dcTestFormCLM Ω (ofRealTestFun Ω φ)).contDiff.differentiable (by simp)) p)]
  have hcoef : ∀ w : AmbientSpace,
      (fun y ↦ (dcTestFormCLM Ω (ofRealTestFun Ω φ)) y (fun _ ↦ w)) =
        fun y ↦ -(1 / 2 : ℂ) * ((fderiv ℝ (φ : AmbientSpace → ℝ) y (Complex.I • w) : ℝ) : ℂ) := by
    intro w; ext y
    have hcomp : ((ofRealTestFun Ω φ : 𝓓(Ω, ℂ)) : AmbientSpace → ℂ) =
        Complex.ofRealCLM ∘ (φ : AmbientSpace → ℝ) := by ext q; simp
    rw [dcTestFormCLM_apply, hcomp, (Complex.ofRealCLM.hasFDerivAt.comp y
      (φ.contDiff.differentiable (by simp) y).hasFDerivAt).fderiv]; rfl
  rw [hcoef v, hcoef u]
  have hd : ∀ w : AmbientSpace, HasFDerivAt
      (fun y ↦ -(1 / 2 : ℂ) * ((fderiv ℝ (φ : AmbientSpace → ℝ) y (Complex.I • w) : ℝ) : ℂ))
      (-(1 / 2 : ℂ) • (Complex.ofRealCLM.comp
        ((fderiv ℝ (fderiv ℝ (φ : AmbientSpace → ℝ)) p).flip (Complex.I • w)))) p := fun w ↦
    (Complex.ofRealCLM.hasFDerivAt.comp p
      (((φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        (x := p)).hasFDerivAt_fderiv_apply le_rfl (Complex.I • w))).const_mul (-(1 / 2 : ℂ))
  rw [(hd v).fderiv, (hd u).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, second_fderiv_symm_testFun φ p u (Complex.I • v),
    second_fderiv_symm_testFun φ p v (Complex.I • u)]; push_cast; ring

/-- `ddcTestFormCLM` of any real-valued test function is pointwise of bidegree `(1,1)`. -/
theorem covectorCoeff_hol_antihol_ddcTestFormCLM_ofReal {Ω : Opens AmbientSpace} (φ : 𝓓(Ω, ℝ))
    (p : AmbientSpace) : covectorCoeffHol20 (ddcTestFormCLM Ω (ofRealTestFun Ω φ) p) = 0 ∧
      covectorCoeffAntihol02 (ddcTestFormCLM Ω (ofRealTestFun Ω φ) p) = 0 := by
  obtain ⟨he0, he1, he2, he3⟩ := i_smul_stdRealVec
  have h02 : (ddcTestFormCLM Ω (ofRealTestFun Ω φ) p) ![stdRealVec 0, stdRealVec 2] =
      (ddcTestFormCLM Ω (ofRealTestFun Ω φ) p) ![stdRealVec 1, stdRealVec 3] := by
    rw [ddcTestFormCLM_ofReal_apply, ddcTestFormCLM_ofReal_apply, he0, he1, he2, he3]
    simp only [map_neg, neg_apply, second_fderiv_symm_testFun φ p (stdRealVec 2) (stdRealVec 1),
      second_fderiv_symm_testFun φ p (stdRealVec 3) (stdRealVec 0)]; push_cast; ring
  have h03 : (ddcTestFormCLM Ω (ofRealTestFun Ω φ) p) ![stdRealVec 0, stdRealVec 3] =
      -(ddcTestFormCLM Ω (ofRealTestFun Ω φ) p) ![stdRealVec 1, stdRealVec 2] := by
    rw [ddcTestFormCLM_ofReal_apply, ddcTestFormCLM_ofReal_apply, he0, he1, he2, he3]
    simp only [map_neg, neg_apply, second_fderiv_symm_testFun φ p (stdRealVec 3) (stdRealVec 1),
      second_fderiv_symm_testFun φ p (stdRealVec 2) (stdRealVec 0)]; push_cast; ring
  exact ⟨by simp [covectorCoeffHol20, h02, h03], by simp [covectorCoeffAntihol02, h02, h03]⟩

/-- On complex lines `![u, I • u]`, `ddcTestFormCLM` of `φ ∈ 𝓓(Ω, ℝ)` equals
`2 * (TauCeti.leviForm φ p u u).re`. -/
@[simp, grind =] theorem ddcTestFormCLM_ofReal_apply_complexLine {Ω : Opens AmbientSpace}
    (φ : 𝓓(Ω, ℝ)) (p u : AmbientSpace) :
    (ddcTestFormCLM Ω (ofRealTestFun Ω φ) p) ![u, Complex.I • u] =
      ((2 * (TauCeti.leviForm (φ : AmbientSpace → ℝ) p u u).re : ℝ) : ℂ) := by
  rw [ddcTestFormCLM_ofReal_apply, TauCeti.re_leviForm_apply,
    show Complex.I • (Complex.I • u) = -u by rw [smul_smul, Complex.I_mul_I, neg_one_smul],
    map_neg, neg_apply]; push_cast; ring

/-- Along a holomorphic curve `g : ℂ → AmbientSpace` (`ContDiffAt ℂ 2 g ζ`), pulling back
`ddcTestFormCLM Ω φ_ℂ` gives `(1 / 2) Δ(φ ∘ g)(ζ)`. -/
theorem ddcTestFormCLM_ofReal_comp_holomorphic {Ω : Opens AmbientSpace} (φ : 𝓓(Ω, ℝ))
    {g : ℂ → AmbientSpace} {ζ : ℂ} (hg : ContDiffAt ℂ 2 g ζ) :
    (ddcTestFormCLM Ω (ofRealTestFun Ω φ) (g ζ)) ![deriv g ζ, Complex.I • deriv g ζ] =
      (((1 / 2 : ℝ) * Δ ((φ : AmbientSpace → ℝ) ∘ g) ζ : ℝ) : ℂ) := by
  rw [ddcTestFormCLM_ofReal_apply_complexLine]
  have hφ2 : ContDiffAt ℝ 2 (φ : AmbientSpace → ℝ) (g ζ) :=
    (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hderiv : deriv g ζ = fderiv ℂ g ζ 1 := by
    rw [(hg.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.fderiv]; simp
  rw [hderiv, ← TauCeti.leviForm_comp_apply hφ2 hg 1 1, TauCeti.re_leviForm_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only; rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]; push_cast; ring

/-- The complex `dd^c` operator on dimension-`2` currents (`dd^c T = T ∘ dd^c`). -/
def ddcCurrent {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) : 𝓓(Ω, ℂ) →L[ℂ] ℂ :=
  T.comp (ddcTestFormCLM Ω)
theorem ddcCurrent_def {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) :
    ddcCurrent T = T.comp (ddcTestFormCLM Ω) := by rfl
@[simp, grind =] theorem ddcCurrent_apply {Ω : Opens AmbientSpace}
    (T : Distribution.CurrentDim Ω 2) (φ : 𝓓(Ω, ℂ)) : ddcCurrent T φ = T (ddcTestFormCLM Ω φ) := by
  rfl

/-- A dimension-`2` current `T` on `Ω` is `dd^c`-closed if `ddcCurrent T = 0`. -/
def IsDdcClosed {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) : Prop :=
  ddcCurrent T = 0
theorem isDdcClosed_def {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) :
    IsDdcClosed T = (ddcCurrent T = 0) := by rfl
@[simp, grind =] theorem isDdcClosed_iff {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} : IsDdcClosed T ↔ ddcCurrent T = 0 := Iff.rfl

/-- Every `d`-closed dimension-`2` current is `dd^c`-closed (`dd^c = d ∘ d^c`). -/
theorem IsClosedCurrentDim.isDdcClosed {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} (hT : Distribution.IsClosedCurrentDim T) :
    IsDdcClosed T := by
  rw [Distribution.isClosedCurrentDim_succ] at hT; rw [isDdcClosed_iff]; ext φ
  have h1 := congrArg (fun S : Distribution.CurrentDim Ω 1 ↦ S (dcTestFormCLM Ω φ)) hT
  simp only [Distribution.currentExtDerivCLM_apply, zero_apply,
    mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or] at h1
  simpa [ddcCurrent_apply, ddcTestFormCLM_def] using h1

/-! ### 3. Riesz–Markov–Kakutani Representation and Kähler Mass -/
private def zeroExtCc {Ω : Opens AmbientSpace} (f : C_c(Ω, ℝ)) : AmbientSpace → ℝ :=
  Function.extend Subtype.val f 0
private lemma zeroExtCc_of_mem {Ω : Opens AmbientSpace} (f : C_c(Ω, ℝ)) {p : AmbientSpace}
    (hp : p ∈ Ω) : zeroExtCc f p = f ⟨p, hp⟩ :=
  Subtype.val_injective.extend_apply _ _ (⟨p, hp⟩ : Ω)
private lemma zeroExtCc_of_notMem {Ω : Opens AmbientSpace} (f : C_c(Ω, ℝ)) {p : AmbientSpace}
    (hp : p ∉ Ω) : zeroExtCc f p = 0 :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hp (hy ▸ y.2)
private lemma zeroExtCc_add {Ω : Opens AmbientSpace} (f g : C_c(Ω, ℝ)) (p : AmbientSpace) :
    zeroExtCc (f + g) p = zeroExtCc f p + zeroExtCc g p := by
  by_cases hp : p ∈ Ω <;> simp [zeroExtCc_of_mem, zeroExtCc_of_notMem, hp]
private lemma zeroExtCc_smul {Ω : Opens AmbientSpace} (c : ℝ) (f : C_c(Ω, ℝ)) (p : AmbientSpace) :
    zeroExtCc (c • f) p = c * zeroExtCc f p := by
  by_cases hp : p ∈ Ω <;> simp [zeroExtCc_of_mem, zeroExtCc_of_notMem, hp]
private lemma zeroExtCc_toCompactlySupported {Ω : Opens AmbientSpace} (φ : 𝓓(Ω, ℝ))
    (p : AmbientSpace) : zeroExtCc φ.toCompactlySupportedContinuousMap p = φ p := by
  by_cases hp : p ∈ Ω
  · rw [zeroExtCc_of_mem _ hp]
    exact TestFunction.toCompactlySupportedContinuousMap_apply φ ⟨p, hp⟩
  · rw [zeroExtCc_of_notMem _ hp,
      image_eq_zero_of_notMem_tsupport (fun h ↦ hp (φ.tsupport_subset h))]
private lemma isCompact_preimage_coe_of_subset {Ω : Opens AmbientSpace} {K : Set AmbientSpace}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set AmbientSpace)) :
    IsCompact (((↑) : Ω → AmbientSpace) ⁻¹' K) := by
  have := isCompact_iff_compactSpace.mp hK
  have heq : (((↑) : Ω → AmbientSpace) ⁻¹' K) = (fun x : K ↦ (⟨x.1, hKΩ x.2⟩ : Ω)) '' univ := by
    ext ⟨y, hy⟩; simp only [mem_preimage, mem_image, mem_univ, true_and, Subtype.mk.injEq]
    exact ⟨fun hyK ↦ ⟨⟨y, hyK⟩, rfl⟩, by rintro ⟨⟨z, hz⟩, rfl⟩; exact hz⟩
  rw [heq]; exact isCompact_univ.image (continuous_subtype_val.subtype_mk fun x : K ↦ hKΩ x.2)
private lemma exists_abs_le_of_positive_testFun {Ω : Opens AmbientSpace} {Λ : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ}
    (hpos : ∀ φ : 𝓓(Ω, ℝ), (∀ p, 0 ≤ φ p) → 0 ≤ Λ φ) {K : Set AmbientSpace} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set AmbientSpace)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ K → ∀ M : ℝ, (∀ p, |φ p| ≤ M) →
      |Λ φ| ≤ C * M := by
  obtain ⟨χ, hχ1, hχ01⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞)) hK hKΩ
  refine ⟨Λ χ, hpos χ (fun p ↦ (hχ01 p).1), fun φ hφK M hM ↦ ?_⟩
  have hle : ∀ p, |φ p| ≤ M * χ p := fun p ↦ by
    by_cases hp : p ∈ K
    · rw [hχ1.self_of_nhdsSet p hp, mul_one]; exact hM p
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hφK h)), abs_zero]
      exact mul_nonneg ((abs_nonneg (φ 0)).trans (hM 0)) (hχ01 p).1
  have h1 : 0 ≤ Λ (M • χ - φ) := hpos _ fun p ↦ by
    change 0 ≤ M * χ p - φ p; linarith [(abs_le.mp (hle p)).2]
  have h2 : 0 ≤ Λ (M • χ + φ) := hpos _ fun p ↦ by
    change 0 ≤ M * χ p + φ p; linarith [(abs_le.mp (hle p)).1]
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private def IsApproxCc {Ω : Opens AmbientSpace} (f : C_c(Ω, ℝ)) (φ : ℕ → 𝓓(Ω, ℝ))
    (ε : ℕ → ℝ) : Prop :=
  (∃ K, IsCompact K ∧ K ⊆ (Ω : Set AmbientSpace) ∧ ∀ n, tsupport (φ n) ⊆ K) ∧
    ∀ n p, |φ n p - zeroExtCc f p| ≤ ε n

private lemma exists_isApproxCc {Ω : Opens AmbientSpace} (f : C_c(Ω, ℝ)) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), IsApproxCc f φ fun n ↦ 1 / ((n : ℝ) + 1) := by
  have hKf : IsCompact (((↑) : Ω → AmbientSpace) '' tsupport f) :=
    f.hasCompactSupport.isCompact.image continuous_subtype_val
  obtain ⟨δ, hδ, hδΩ⟩ := hKf.exists_cthickening_subset_open Ω.isOpen (Subtype.coe_image_subset _ _)
  have h (n : ℕ) := (f.hasCompactSupport.continuous_extend_zero Ω.isOpen
    f.continuous).exists_testFunction_dist_le hKf
    (f.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val) hδ hδΩ
    (Nat.one_div_pos_of_nat (n := n))
  choose φ hφK hφ using h
  exact ⟨φ, ⟨cthickening δ (((↑) : Ω → AmbientSpace) '' tsupport f), hKf.cthickening, hδΩ, hφK⟩,
    fun n p ↦ by rw [← Real.dist_eq, zeroExtCc]; exact hφ n p⟩

private lemma tendsto_positive_approx {Ω : Opens AmbientSpace} {Λ : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ}
    (hpos : ∀ φ : 𝓓(Ω, ℝ), (∀ p, 0 ≤ φ p) → 0 ≤ Λ φ) {f : C_c(Ω, ℝ)} {φ : ℕ → 𝓓(Ω, ℝ)}
    {ε : ℕ → ℝ} (hφ : IsApproxCc f φ ε) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ Λ (φ n)) atTop
      (𝓝 (limUnder atTop fun n ↦ Λ ((exists_isApproxCc f).choose n))) := by
  set a := (exists_isApproxCc f).choose
  have ha : IsApproxCc f a fun n ↦ 1 / ((n : ℝ) + 1) := (exists_isApproxCc f).choose_spec
  have hbound : ∀ {ψ₁ ψ₂ : ℕ → 𝓓(Ω, ℝ)} {ε₁ ε₂ : ℕ → ℝ},
      IsApproxCc f ψ₁ ε₁ → IsApproxCc f ψ₂ ε₂ →
        ∃ C, 0 ≤ C ∧ ∀ m n, |Λ (ψ₁ m) - Λ (ψ₂ n)| ≤ C * (ε₁ m + ε₂ n) := by
    intro ψ₁ ψ₂ ε₁ ε₂ ⟨⟨K₁, hK₁, hK₁Ω, h1⟩, he1⟩ ⟨⟨K₂, hK₂, hK₂Ω, h2⟩, he2⟩
    obtain ⟨C, hC0, hC⟩ :=
      exists_abs_le_of_positive_testFun hpos (hK₁.union hK₂) (union_subset hK₁Ω hK₂Ω)
    refine ⟨C, hC0, fun m n ↦ ?_⟩; rw [← map_sub]; refine hC _ ?_ _ fun p ↦ ?_
    · refine closure_minimal ?_ (hK₁.union hK₂).isClosed
      simpa using (Function.support_sub (ψ₁ m) (ψ₂ n)).trans
        (union_subset_union ((subset_tsupport _).trans (h1 m)) ((subset_tsupport _).trans (h2 n)))
    · simpa using (abs_sub_le (ψ₁ m p) (zeroExtCc f p) (ψ₂ n p)).trans
        (add_le_add (he1 m p) ((abs_sub_comm _ _).trans_le (he2 n p)))
  have hlim : Tendsto (fun n ↦ Λ (a n)) atTop (𝓝 (limUnder atTop fun n ↦ Λ (a n))) := by
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
    obtain ⟨C, hC0, hC⟩ := hbound ha ha
    refine cauchySeq_of_le_tendsto_0 (fun N ↦ C * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)))
      (fun m n N hm hn ↦ ?_) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.add
        tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C)
    rw [Real.dist_eq]
    exact (hC m n).trans (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.one_div_le_one_div hm) (Nat.one_div_le_one_div hn)) hC0)
  obtain ⟨C, -, hC⟩ := hbound hφ ha
  simpa using (squeeze_zero_norm (fun n ↦ hC n n)
    (by simpa using (hε.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C)).add hlim

/-- Riesz–Markov–Kakutani measure representation for positive linear functionals on `𝓓(Ω, ℝ)`. -/
theorem exists_measure_of_positive_testFun {Ω : Opens AmbientSpace} (Λ : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ φ : 𝓓(Ω, ℝ), (∀ p, 0 ≤ φ p) → 0 ≤ Λ φ) :
    ∃ μ : Measure AmbientSpace, μ (Ω : Set AmbientSpace)ᶜ = 0 ∧
      (∀ K, IsCompact K → K ⊆ (Ω : Set AmbientSpace) → μ K < ⊤) ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ p, φ p ∂μ = Λ φ := by
  have := Ω.isOpen.locallyCompactSpace
  let extFun (f : C_c(Ω, ℝ)) : ℝ := limUnder atTop fun n ↦ Λ ((exists_isApproxCc f).choose n)
  have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let extLM : C_c(Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := extFun
      map_add' := fun f g ↦ by
        obtain ⟨⟨K₁, hK₁, hK₁Ω, h1⟩, he1⟩ := (exists_isApproxCc f).choose_spec
        obtain ⟨⟨K₂, hK₂, hK₂Ω, h2⟩, he2⟩ := (exists_isApproxCc g).choose_spec
        have hfg : IsApproxCc (f + g) ((exists_isApproxCc f).choose + (exists_isApproxCc g).choose)
            (fun n ↦ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)) :=
          ⟨⟨K₁ ∪ K₂, hK₁.union hK₂, union_subset hK₁Ω hK₂Ω,
            fun n ↦ (tsupport_add _ _).trans (union_subset_union (h1 n) (h2 n))⟩, fun n p ↦ by
              calc |((exists_isApproxCc f).choose n p + (exists_isApproxCc g).choose n p) -
                    zeroExtCc (f + g) p|
                  = |((exists_isApproxCc f).choose n p - zeroExtCc f p) +
                      ((exists_isApproxCc g).choose n p - zeroExtCc g p)| := by
                    rw [zeroExtCc_add]; ring_nf
                _ ≤ _ := (abs_add_le _ _).trans (add_le_add (he1 n p) (he2 n p))⟩
        exact tendsto_nhds_unique (tendsto_positive_approx hpos hfg (by simpa using h₀.add h₀))
          (((tendsto_positive_approx hpos (exists_isApproxCc f).choose_spec h₀).add
            (tendsto_positive_approx hpos (exists_isApproxCc g).choose_spec h₀)).congr
            fun n ↦ (map_add Λ _ _).symm)
      map_smul' := fun c f ↦ by
        obtain ⟨⟨K₁, hK₁, hK₁Ω, h1⟩, he1⟩ := (exists_isApproxCc f).choose_spec
        have hcf : IsApproxCc (c • f) (c • (exists_isApproxCc f).choose)
            (fun n ↦ |c| * (1 / ((n : ℝ) + 1))) :=
          ⟨⟨K₁, hK₁, hK₁Ω, fun n ↦ (closure_mono (Function.support_const_smul_subset c _)).trans
            (h1 n)⟩, fun n p ↦ by
              change |c * (exists_isApproxCc f).choose n p - zeroExtCc (c • f) p| ≤ _
              rw [zeroExtCc_smul, ← mul_sub, abs_mul]
              exact mul_le_mul_of_nonneg_left (he1 n p) (abs_nonneg c)⟩
        exact tendsto_nhds_unique
          (tendsto_positive_approx hpos hcf (by simpa using h₀.const_mul |c|))
          (((tendsto_positive_approx hpos (exists_isApproxCc f).choose_spec h₀).const_mul c).congr
            fun n ↦ by rw [Pi.smul_apply, map_smul, smul_eq_mul]) }
  have hext_nonneg : ∀ f : C_c(Ω, ℝ), 0 ≤ f → 0 ≤ extLM f := fun f hf ↦ by
    obtain ⟨⟨K, hK, hKΩ, hφK⟩, hφε⟩ := (exists_isApproxCc f).choose_spec
    obtain ⟨χ, hχ1, hχ01⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞)) hK hKΩ
    have hf0 : ∀ p, 0 ≤ zeroExtCc f p := fun p ↦ by
      by_cases hp : p ∈ Ω
      · rw [zeroExtCc_of_mem _ hp]; exact hf ⟨p, hp⟩
      · rw [zeroExtCc_of_notMem _ hp]
    have hstep : ∀ n : ℕ, 0 ≤ Λ ((exists_isApproxCc f).choose n) +
        (1 / ((n : ℝ) + 1)) * Λ χ := fun n ↦ by
      have hnn := hpos ((exists_isApproxCc f).choose n + (1 / ((n : ℝ) + 1)) • χ) fun p ↦ by
        change 0 ≤ (exists_isApproxCc f).choose n p + (1 / ((n : ℝ) + 1)) * χ p
        by_cases hp : p ∈ K
        · have h1 := (abs_le.mp (hφε n p)).1; dsimp only at h1
          rw [hχ1.self_of_nhdsSet p hp, mul_one]; linarith [hf0 p]
        · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hp (hφK n h)), zero_add]
          exact mul_nonneg (by positivity) (hχ01 p).1
      simpa [map_add, map_smul, smul_eq_mul] using hnn
    have hlim := (tendsto_positive_approx hpos (exists_isApproxCc f).choose_spec h₀).add
      (h₀.mul_const (Λ χ))
    rw [zero_mul, add_zero] at hlim; exact ge_of_tendsto' hlim hstep
  let Λc : C_c(Ω, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ extLM hext_nonneg
  let ν : Measure Ω := RealRMK.rieszMeasure Λc
  refine ⟨ν.map Subtype.val, ?_, ?_, ?_⟩
  · rw [Measure.map_apply continuous_subtype_val.measurable Ω.isOpen.measurableSet.compl]
    simp [show ((↑) : Ω → AmbientSpace) ⁻¹' (Ω : Set AmbientSpace)ᶜ = ∅ by ext ⟨x, hx⟩; simp [hx]]
  · intro K hK hKΩ
    exact lt_of_eq_of_lt (Ω.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.map_apply ν K)
      (isCompact_preimage_coe_of_subset hK hKΩ).measure_lt_top
  · intro φ
    rw [integral_map continuous_subtype_val.aemeasurable φ.continuous.aestronglyMeasurable]
    have hexact : IsApproxCc φ.toCompactlySupportedContinuousMap (fun _ ↦ φ) 0 :=
      ⟨⟨tsupport φ, φ.hasCompactSupport.isCompact, φ.tsupport_subset, fun _ ↦ subset_rfl⟩,
        fun _ p ↦ by simp [zeroExtCc_toCompactlySupported]⟩
    have hval : Λc φ.toCompactlySupportedContinuousMap = Λ φ :=
      tendsto_nhds_unique (tendsto_positive_approx hpos hexact tendsto_const_nhds)
        tendsto_const_nhds
    rw [show (fun x : Ω ↦ φ (x : AmbientSpace)) = φ.toCompactlySupportedContinuousMap from
      funext fun x ↦ (TestFunction.toCompactlySupportedContinuousMap_apply φ x).symm]
    exact (RealRMK.integral_rieszMeasure Λc φ.toCompactlySupportedContinuousMap).trans hval

/-- Uniqueness of locally finite Borel measures concentrated on `Ω` agreeing on `𝓓(Ω, ℝ)`. -/
theorem measure_eq_of_eq_on_testFun {Ω : Opens AmbientSpace} {μ₁ μ₂ : Measure AmbientSpace}
    (h1c : μ₁ (Ω : Set AmbientSpace)ᶜ = 0) (h2c : μ₂ (Ω : Set AmbientSpace)ᶜ = 0)
    (h1K : ∀ K, IsCompact K → K ⊆ (Ω : Set AmbientSpace) → μ₁ K < ⊤)
    (h2K : ∀ K, IsCompact K → K ⊆ (Ω : Set AmbientSpace) → μ₂ K < ⊤)
    (heq : ∀ φ : 𝓓(Ω, ℝ), ∫ p, φ p ∂μ₁ = ∫ p, φ p ∂μ₂) : μ₁ = μ₂ := by
  have := Ω.isOpen.locallyCompactSpace
  have hemb := Ω.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hmap : ∀ {μ : Measure AmbientSpace}, μ (Ω : Set AmbientSpace)ᶜ = 0 →
      (μ.comap (Subtype.val : Ω → AmbientSpace)).map Subtype.val = μ := fun {μ} hμc ↦ by
    ext s hs
    have h1 := Measure.map_apply (f := (Subtype.val : Ω → AmbientSpace))
      continuous_subtype_val.measurable hs (μ := μ.comap Subtype.val)
    have h2 := hemb.comap_apply μ (Subtype.val ⁻¹' s)
    have himg : ((↑) : Ω → AmbientSpace) '' (((↑) : Ω → AmbientSpace) ⁻¹' s) = s ∩ Ω := by
      ext p; exact ⟨by rintro ⟨⟨q, hq⟩, hqs, rfl⟩; exact ⟨hqs, hq⟩,
        fun ⟨hps, hpΩ⟩ ↦ ⟨⟨p, hpΩ⟩, hps, rfl⟩⟩
    have h3 : μ (s ∩ Ω) = μ s := by
      have hnull : μ (s \ Ω) = 0 := measure_mono_null (sdiff_subset_compl s Ω) hμc
      conv_rhs => rw [← inter_union_sdiff s Ω,
        measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
          (hs.diff Ω.isOpen.measurableSet), hnull, add_zero]
    exact h1.trans (h2.trans ((congrArg μ himg).trans h3))
  let ν₁ : Measure Ω := μ₁.comap Subtype.val; let ν₂ : Measure Ω := μ₂.comap Subtype.val
  have hfmc₁ : IsFiniteMeasureOnCompacts ν₁ := ⟨fun K hK ↦ lt_of_eq_of_lt (hemb.comap_apply μ₁ K)
    (h1K _ (hK.image continuous_subtype_val) (Subtype.coe_image_subset _ _))⟩
  have hfmc₂ : IsFiniteMeasureOnCompacts ν₂ := ⟨fun K hK ↦ lt_of_eq_of_lt (hemb.comap_apply μ₂ K)
    (h2K _ (hK.image continuous_subtype_val) (Subtype.coe_image_subset _ _))⟩
  have : ν₁.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν₁
  have : ν₂.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν₂
  have hν_test : ∀ φ : 𝓓(Ω, ℝ), ∫ x : Ω, φ x ∂ν₁ = ∫ x : Ω, φ x ∂ν₂ := fun φ ↦ by
    have hi₁ := integral_map continuous_subtype_val.aemeasurable
      φ.continuous.aestronglyMeasurable (μ := ν₁)
    have hi₂ := integral_map continuous_subtype_val.aemeasurable
      φ.continuous.aestronglyMeasurable (μ := ν₂)
    dsimp [ν₁, ν₂] at hi₁ hi₂; rw [hmap h1c] at hi₁; rw [hmap h2c] at hi₂
    exact hi₁.symm.trans ((heq φ).trans hi₂)
  have hν_cc : ∀ f : C_c(Ω, ℝ), ∫ x : Ω, f x ∂ν₁ = ∫ x : Ω, f x ∂ν₂ := fun f ↦ by
    obtain ⟨φ, ⟨K, hK, hKΩ, hφK⟩, hφε⟩ := exists_isApproxCc f
    let KΩ : Set Ω := ((↑) : Ω → AmbientSpace) ⁻¹' K
    have hKΩ_comp : IsCompact KΩ := isCompact_preimage_coe_of_subset hK hKΩ
    have hconv : ∀ (ν : Measure Ω) [IsFiniteMeasureOnCompacts ν],
        Tendsto (fun n ↦ ∫ x : Ω, φ n x ∂ν) atTop (𝓝 (∫ x : Ω, f x ∂ν)) := fun ν _ ↦ by
      refine tendsto_integral_of_dominated_convergence
        (fun x : Ω ↦ ‖f x‖ + KΩ.indicator (fun _ ↦ (1 : ℝ)) x)
        (fun n ↦ ((φ n).continuous.comp continuous_subtype_val).aestronglyMeasurable)
        (f.integrable.norm.add
          ((integrableOn_const (hs := hKΩ_comp.measure_lt_top.ne)).integrable_indicator
            hKΩ_comp.measurableSet)) (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · by_cases hx : x ∈ KΩ
        · have hd : |φ n x - f x| ≤ 1 / ((n : ℝ) + 1) := by
            simpa [zeroExtCc_of_mem _ x.2] using hφε n x.1
          have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          simp only [Real.norm_eq_abs, Set.indicator_of_mem hx]
          linarith [abs_sub_abs_le_abs_sub (φ n x) (f x)]
        · simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hφK n h)), hx]
      · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
        exact (by simpa [zeroExtCc_of_mem _ x.2] using hφε n x.1 : |φ n x - f x| ≤ _).trans_lt
          ((Nat.one_div_le_one_div hn).trans_lt hN)
    exact tendsto_nhds_unique (hconv ν₁) ((hconv ν₂).congr fun n ↦ (hν_test (φ n)).symm)
  exact (hmap h1c).symm.trans ((congrArg (Measure.map Subtype.val)
    (Measure.ext_of_integral_eq_on_compactlySupported hν_cc)).trans (hmap h2c))

/-- Every test function `ψ ∈ 𝓓(Ω, F)` is integrable against any Borel measure finite on compact
subsets of `Ω`. -/
theorem integrable_testFun_of_compact_lt_top {Ω : Opens AmbientSpace}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure AmbientSpace}
    (hμK : ∀ K, IsCompact K → K ⊆ (Ω : Set AmbientSpace) → μ K < ⊤) (ψ : 𝓓(Ω, F)) :
    Integrable (ψ : AmbientSpace → F) μ := by
  let K : Set AmbientSpace := tsupport ψ; have hK : IsCompact K := ψ.hasCompactSupport.isCompact
  have : IsFiniteMeasure (μ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμK K hK ψ.tsupport_subset⟩
  have hOn : IntegrableOn (ψ : AmbientSpace → F) K μ :=
    Integrable.of_bound ψ.continuous.aestronglyMeasurable ‖(ψ : AmbientSpace →ᵇ F)‖
      (.of_forall fun p ↦ BoundedContinuousFunction.norm_coe_le_norm (ψ : AmbientSpace →ᵇ F) p)
  have hind : K.indicator (ψ : AmbientSpace → F) = ψ := by
    ext p; by_cases hp : p ∈ K
    · exact Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport hp]
  rw [← hind]; exact hOn.integrable_indicator hK.measurableSet

/-- Chosen Radon measure on `AmbientSpace` representing a positive functional on `𝓓(Ω, ℝ)`. -/
def positiveTestFunMeasure {Ω : Opens AmbientSpace} (Λ : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ φ : 𝓓(Ω, ℝ), (∀ p, 0 ≤ φ p) → 0 ≤ Λ φ) : Measure AmbientSpace :=
  (exists_measure_of_positive_testFun Λ hpos).choose

/-- Real-part pairing `φ ↦ (T (φ • η)).re` on `𝓓(Ω, ℝ)` for a constant `2`-covector `η`. -/
def realPairingLM {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2)
    (η : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ :=
  (Complex.reCLM.comp
    (((T.comp (smulConstCovectorCLM Ω η)).restrictScalars ℝ).comp (ofRealTestFun Ω))).toLinearMap

@[simp] theorem realPairingLM_apply {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2)
    (η : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ) (φ : 𝓓(Ω, ℝ)) :
    realPairingLM T η φ = (T (smulConstCovectorCLM Ω η (ofRealTestFun Ω φ))).re := by rfl

private lemma realPairingLM_pos11Covector_nonneg {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} (hT : IsPositiveCurrent11 T) (ℓ : AmbientSpace →L[ℂ] ℂ) :
    ∀ φ : 𝓓(Ω, ℝ), (∀ p, 0 ≤ φ p) → 0 ≤ realPairingLM T (pos11Covector ℓ) φ := fun φ hφ ↦
  (hT.2 ℓ (ofRealTestFun Ω φ) fun p ↦ ⟨Complex.ofReal_im _, by simpa using hφ p⟩).2

private lemma realPairingLM_kahlerForm_nonneg {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} (hT : IsPositiveCurrent11 T) :
    ∀ φ : 𝓓(Ω, ℝ), (∀ p, 0 ≤ φ p) → 0 ≤ realPairingLM T kahlerForm φ := fun φ hφ ↦ by
  have hz := realPairingLM_pos11Covector_nonneg hT zCoordCLM φ hφ
  have hw := realPairingLM_pos11Covector_nonneg hT wCoordCLM φ hφ
  have hadd : smulConstCovectorCLM Ω kahlerForm (ofRealTestFun Ω φ) =
      smulConstCovectorCLM Ω (pos11Covector zCoordCLM) (ofRealTestFun Ω φ) +
        smulConstCovectorCLM Ω (pos11Covector wCoordCLM) (ofRealTestFun Ω φ) := by
    ext p v; simp [kahlerForm_def]
  simp only [realPairingLM_apply, hadd, map_add, Complex.add_re] at hz hw ⊢; linarith

/-- Positive Borel measure on `AmbientSpace` representing `φ ↦ T (φ • i ℓ ∧ ℓ̄)` when `T` is a
positive `(1,1)`-current (`0` otherwise). -/
def posCovectorMeasure {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2)
    (ℓ : AmbientSpace →L[ℂ] ℂ) : Measure AmbientSpace := by
  classical exact if h : IsPositiveCurrent11 T then
    (positiveTestFunMeasure (realPairingLM T (pos11Covector ℓ))
      (realPairingLM_pos11Covector_nonneg h ℓ)) else 0

/-- Kähler trace measure `σ_T = T ∧ β` on `AmbientSpace` (`0` if `T` is not positive `(1,1)`). -/
def kahlerMeasure {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) :
    Measure AmbientSpace := by
  classical exact if h : IsPositiveCurrent11 T then
    positiveTestFunMeasure (realPairingLM T kahlerForm) (realPairingLM_kahlerForm_nonneg h) else 0

/-- Kähler mass `‖T‖_U = σ_T(U)` of a current `T` on a subset `U ⊆ AmbientSpace`. -/
def kahlerMass {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2)
    (U : Set AmbientSpace) : ℝ≥0∞ := kahlerMeasure T U
theorem kahlerMass_def {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2)
    (U : Set AmbientSpace) : kahlerMass T U = kahlerMeasure T U := by rfl

/-- A current `T` on `Ω` has finite Kähler mass if `kahlerMass T Ω < ⊤`. -/
def HasFiniteMass {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) : Prop :=
  kahlerMass T Ω < ⊤
theorem hasFiniteMass_def {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) :
    HasFiniteMass T = (kahlerMass T Ω < ⊤) := by rfl
@[simp, grind =] theorem hasFiniteMass_iff {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} : HasFiniteMass T ↔ kahlerMass T Ω < ⊤ := Iff.rfl

/-- A current `T` on `𝔻² \ {0}` puts zero Kähler mass on `{z = 0}` and `{w = 0}`. -/
def NoSeparatrixMass (T : Distribution.CurrentDim puncturedBidiscOpens 2) : Prop :=
  kahlerMass T zSeparatrix = 0 ∧ kahlerMass T wSeparatrix = 0
theorem noSeparatrixMass_def (T : Distribution.CurrentDim puncturedBidiscOpens 2) :
    NoSeparatrixMass T = (kahlerMass T zSeparatrix = 0 ∧ kahlerMass T wSeparatrix = 0) := by rfl
@[simp, grind =] theorem noSeparatrixMass_iff
    {T : Distribution.CurrentDim puncturedBidiscOpens 2} :
    NoSeparatrixMass T ↔ kahlerMass T zSeparatrix = 0 ∧ kahlerMass T wSeparatrix = 0 := Iff.rfl

theorem posCovectorMeasure_compl {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2)
    (ℓ : AmbientSpace →L[ℂ] ℂ) : posCovectorMeasure T ℓ (Ω : Set AmbientSpace)ᶜ = 0 := by
  classical dsimp only [posCovectorMeasure]; split_ifs with h
  · exact (exists_measure_of_positive_testFun _
      (realPairingLM_pos11Covector_nonneg h ℓ)).choose_spec.1
  · simp
theorem posCovectorMeasure_compact_lt_top {Ω : Opens AmbientSpace}
    (T : Distribution.CurrentDim Ω 2) (ℓ : AmbientSpace →L[ℂ] ℂ) {K : Set AmbientSpace}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set AmbientSpace)) : posCovectorMeasure T ℓ K < ⊤ := by
  classical dsimp only [posCovectorMeasure]; split_ifs with h
  · exact (exists_measure_of_positive_testFun _
      (realPairingLM_pos11Covector_nonneg h ℓ)).choose_spec.2.1 K hK hKΩ
  · simp
theorem integral_posCovectorMeasure_ofReal {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} (hT : IsPositiveCurrent11 T) (ℓ : AmbientSpace →L[ℂ] ℂ)
    (φ : 𝓓(Ω, ℝ)) : ∫ p, φ p ∂(posCovectorMeasure T ℓ) =
      (T (smulConstCovectorCLM Ω (pos11Covector ℓ) (ofRealTestFun Ω φ))).re := by
  classical dsimp only [posCovectorMeasure]; split_ifs
  exact (exists_measure_of_positive_testFun _
    (realPairingLM_pos11Covector_nonneg hT ℓ)).choose_spec.2.2 φ
theorem kahlerMeasure_compl {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2) :
    kahlerMeasure T (Ω : Set AmbientSpace)ᶜ = 0 := by
  classical dsimp only [kahlerMeasure]; split_ifs with h
  · exact (exists_measure_of_positive_testFun _ (realPairingLM_kahlerForm_nonneg h)).choose_spec.1
  · simp
theorem kahlerMeasure_compact_lt_top {Ω : Opens AmbientSpace} (T : Distribution.CurrentDim Ω 2)
    {K : Set AmbientSpace} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set AmbientSpace)) :
    kahlerMeasure T K < ⊤ := by
  classical dsimp only [kahlerMeasure]; split_ifs with h
  · exact (exists_measure_of_positive_testFun _
      (realPairingLM_kahlerForm_nonneg h)).choose_spec.2.1 K hK hKΩ
  · simp
theorem integral_kahlerMeasure_ofReal {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} (hT : IsPositiveCurrent11 T) (φ : 𝓓(Ω, ℝ)) :
    ∫ p, φ p ∂(kahlerMeasure T) =
      (T (smulConstCovectorCLM Ω kahlerForm (ofRealTestFun Ω φ))).re := by
  classical dsimp only [kahlerMeasure]; split_ifs
  exact (exists_measure_of_positive_testFun _
    (realPairingLM_kahlerForm_nonneg hT)).choose_spec.2.2 φ

theorem apply_smulConstCovector_pos11Covector_eq_integral {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} (hT : IsPositiveCurrent11 T) (ℓ : AmbientSpace →L[ℂ] ℂ)
    (ψ : 𝓓(Ω, ℂ)) :
    T (smulConstCovectorCLM Ω (pos11Covector ℓ) ψ) = ∫ p, ψ p ∂(posCovectorMeasure T ℓ) := by
  have him_real : ∀ φ : 𝓓(Ω, ℝ),
      (T (smulConstCovectorCLM Ω (pos11Covector ℓ) (ofRealTestFun Ω φ))).im = 0 := fun φ ↦ by
    obtain ⟨χ, hχ1, hχ01⟩ := TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞))
      φ.hasCompactSupport.isCompact φ.tsupport_subset
    let M : ℝ := ‖(φ : AmbientSpace →ᵇ ℝ)‖
    have h1 : ∀ p, 0 ≤ (M • χ + φ) p := fun p ↦ by
      change 0 ≤ M * χ p + φ p
      by_cases hp : p ∈ tsupport φ
      · rw [hχ1.self_of_nhdsSet p hp, mul_one]
        have hb := BoundedContinuousFunction.norm_coe_le_norm (φ : AmbientSpace →ᵇ ℝ) p
        rw [congrFun (TestFunction.coe_toBoundedContinuousFunction φ) p, Real.norm_eq_abs] at hb
        linarith [(abs_le.mp hb).1]
      · rw [image_eq_zero_of_notMem_tsupport hp, add_zero]
        exact mul_nonneg (norm_nonneg _) (hχ01 p).1
    have hi1 := (hT.2 ℓ (ofRealTestFun Ω (M • χ + φ)) fun p ↦
      ⟨Complex.ofReal_im _, by simpa using h1 p⟩).1
    have hi2 := (hT.2 ℓ (ofRealTestFun Ω (M • χ)) fun p ↦
      ⟨Complex.ofReal_im _, by simpa using mul_nonneg (norm_nonneg _) (hχ01 p).1⟩).1
    rw [show φ = (M • χ + φ) - M • χ by ext p; simp, map_sub, map_sub, map_sub,
      Complex.sub_im, hi1, hi2, sub_zero]
  have hreal : ∀ φ : 𝓓(Ω, ℝ), T (smulConstCovectorCLM Ω (pos11Covector ℓ) (ofRealTestFun Ω φ)) =
      ((∫ p, φ p ∂(posCovectorMeasure T ℓ) : ℝ) : ℂ) := fun φ ↦
    Complex.ext (by simp [integral_posCovectorMeasure_ofReal hT ℓ φ]) (by simp [him_real φ])
  let ψre : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.reCLM ψ
  let ψim : 𝓓(Ω, ℝ) := TestFunction.postcompCLM Complex.imCLM ψ
  have hsplit : ψ = ofRealTestFun Ω ψre + Complex.I • ofRealTestFun Ω ψim := by
    ext p; change ψ p = ((ψ p).re : ℂ) + Complex.I * ((ψ p).im : ℂ)
    simpa [mul_comm] using (Complex.re_add_im (ψ p)).symm
  have hint_re : Integrable (fun p ↦ (ψre p : ℂ)) (posCovectorMeasure T ℓ) :=
    integrable_testFun_of_compact_lt_top
      (fun _ hK hKΩ ↦ posCovectorMeasure_compact_lt_top T ℓ hK hKΩ) (ofRealTestFun Ω ψre)
  have hint_im : Integrable (fun p ↦ (ψim p : ℂ)) (posCovectorMeasure T ℓ) :=
    integrable_testFun_of_compact_lt_top
      (fun _ hK hKΩ ↦ posCovectorMeasure_compact_lt_top T ℓ hK hKΩ) (ofRealTestFun Ω ψim)
  simp_rw [show ∀ p, ψ p = (ψre p : ℂ) + Complex.I * (ψim p : ℂ) from fun p ↦
    congrArg (fun f : 𝓓(Ω, ℂ) ↦ f p) hsplit]
  rw [hsplit, map_add, map_smul, map_add, map_smul, hreal ψre, hreal ψim, smul_eq_mul,
    integral_add hint_re (hint_im.const_mul Complex.I), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal]

/-- Representation of `T ω` for any positive `(1,1)`-current `T` against the 4 basis measures. -/
theorem apply_eq_sum_integral_posCovectorMeasure {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} (hT : IsPositiveCurrent11 T)
    (ω : 𝓓(Ω, AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ)) : T ω = ∑ k : Fin 4,
      ∫ p, covectorCoeffPos k (ω p) ∂(posCovectorMeasure T (pos11BasisLinForm k)) := by
  conv_lhs => rw [testForm2_eq_basis_sum ω]
  rw [map_add, map_add, (hT.1 _).1, (hT.1 _).2, add_zero, zero_add, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [apply_smulConstCovector_pos11Covector_eq_integral hT]
  congr 1; ext p; exact TestFunction.postcompCLMℂ_apply _ _ p

theorem kahlerMeasure_eq_add_posCovectorMeasure {Ω : Opens AmbientSpace}
    (T : Distribution.CurrentDim Ω 2) :
    kahlerMeasure T = posCovectorMeasure T zCoordCLM + posCovectorMeasure T wCoordCLM := by
  by_cases hT : IsPositiveCurrent11 T
  · refine measure_eq_of_eq_on_testFun (kahlerMeasure_compl T) (by simp [posCovectorMeasure_compl])
      (fun K hK hKΩ ↦ kahlerMeasure_compact_lt_top T hK hKΩ)
      (fun K hK hKΩ ↦ by simp [ENNReal.add_lt_top, posCovectorMeasure_compact_lt_top T _ hK hKΩ])
      fun φ ↦ ?_
    rw [integral_kahlerMeasure_ofReal hT φ,
      integral_add_measure
        (integrable_testFun_of_compact_lt_top
          (fun K hK hKΩ ↦ posCovectorMeasure_compact_lt_top T zCoordCLM hK hKΩ) φ)
        (integrable_testFun_of_compact_lt_top
          (fun K hK hKΩ ↦ posCovectorMeasure_compact_lt_top T wCoordCLM hK hKΩ) φ),
      integral_posCovectorMeasure_ofReal hT zCoordCLM φ,
      integral_posCovectorMeasure_ofReal hT wCoordCLM φ]
    simp [show smulConstCovectorCLM Ω kahlerForm (ofRealTestFun Ω φ) =
      smulConstCovectorCLM Ω (pos11Covector zCoordCLM) (ofRealTestFun Ω φ) +
        smulConstCovectorCLM Ω (pos11Covector wCoordCLM) (ofRealTestFun Ω φ) by
      ext p v; simp [kahlerForm_def]]
  · classical dsimp only [kahlerMeasure, posCovectorMeasure]; split_ifs; simp

theorem posCovectorMeasure_le_smul_kahlerMeasure {Ω : Opens AmbientSpace}
    (T : Distribution.CurrentDim Ω 2) (ℓ : AmbientSpace →L[ℂ] ℂ) : posCovectorMeasure T ℓ ≤
      ENNReal.ofReal (‖ℓ (mkVec2 1 0)‖ ^ 2 + ‖ℓ (mkVec2 0 1)‖ ^ 2) • kahlerMeasure T := by
  by_cases hT : IsPositiveCurrent11 T
  · set a := ℓ (mkVec2 1 0); set b := ℓ (mkVec2 0 1)
    have hℓ_eq : ℓ = a • zCoordCLM + b • wCoordCLM := by
      ext p; conv_lhs => rw [show p = zCoord p • mkVec2 1 0 + wCoord p • mkVec2 0 1 by
        apply ambientSpace_ext <;> simp]
      simp [a, b, mul_comm]
    let ℓ_orth : AmbientSpace →L[ℂ] ℂ := (-star b) • zCoordCLM + (star a) • wCoordCLM
    have hsum_eq : posCovectorMeasure T ℓ + posCovectorMeasure T ℓ_orth =
        ENNReal.ofReal (‖a‖ ^ 2 + ‖b‖ ^ 2) • kahlerMeasure T := by
      refine measure_eq_of_eq_on_testFun (Ω := Ω) (by simp [posCovectorMeasure_compl])
        (by simp [kahlerMeasure_compl])
        (fun K hK hKΩ ↦ by simp [ENNReal.add_lt_top, posCovectorMeasure_compact_lt_top T _ hK hKΩ])
        (fun K hK hKΩ ↦ by simp [ENNReal.mul_lt_top, kahlerMeasure_compact_lt_top T hK hKΩ])
        fun φ ↦ ?_
      rw [integral_add_measure
          (integrable_testFun_of_compact_lt_top
            (fun K hK hKΩ ↦ posCovectorMeasure_compact_lt_top T ℓ hK hKΩ) φ)
          (integrable_testFun_of_compact_lt_top
            (fun K hK hKΩ ↦ posCovectorMeasure_compact_lt_top T ℓ_orth hK hKΩ) φ),
        integral_posCovectorMeasure_ofReal hT ℓ φ, integral_posCovectorMeasure_ofReal hT ℓ_orth φ,
        integral_smul_measure, integral_kahlerMeasure_ofReal hT φ,
        ENNReal.toReal_ofReal (by positivity)]
      have hcov : smulConstCovectorCLM Ω (pos11Covector ℓ) (ofRealTestFun Ω φ) +
          smulConstCovectorCLM Ω (pos11Covector ℓ_orth) (ofRealTestFun Ω φ) =
          ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) •
            smulConstCovectorCLM Ω kahlerForm (ofRealTestFun Ω φ) := by
        ext p v
        have htr := congrArg (fun A : AmbientSpace [⋀^Fin 2]→L[ℝ] ℂ ↦ A v)
          (pos11Covector_add_orthog a b)
        rw [← hℓ_eq] at htr
        simp only [ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply] at htr
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          smulConstCovectorCLM_apply, ofRealTestFun_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        calc (φ p : ℂ) * (pos11Covector ℓ) v + (φ p : ℂ) * (pos11Covector ℓ_orth) v
            = (φ p : ℂ) * ((pos11Covector ℓ) v + (pos11Covector ℓ_orth) v) := by ring
          _ = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * ((φ p : ℂ) * kahlerForm v) := by
              rw [htr, smul_eq_mul]; ring
      have hre := congrArg Complex.re (congrArg T hcov)
      simp only [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre; exact hre
    exact (Measure.le_add_right le_rfl).trans_eq hsum_eq
  · classical dsimp only [posCovectorMeasure, kahlerMeasure]; split_ifs; simp

theorem isFiniteMeasure_kahlerMeasure_of_hasFiniteMass {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} (h : HasFiniteMass T) :
    IsFiniteMeasure (kahlerMeasure T) := by
  refine ⟨?_⟩; rw [← union_compl_self (Ω : Set AmbientSpace),
    measure_union disjoint_compl_right Ω.isOpen.measurableSet.compl, kahlerMeasure_compl T,
    add_zero]; exact h

theorem isFiniteMeasure_posCovectorMeasure_of_hasFiniteMass {Ω : Opens AmbientSpace}
    {T : Distribution.CurrentDim Ω 2} (h : HasFiniteMass T) (ℓ : AmbientSpace →L[ℂ] ℂ) :
    IsFiniteMeasure (posCovectorMeasure T ℓ) := by
  have := isFiniteMeasure_kahlerMeasure_of_hasFiniteMass h
  refine ⟨lt_of_le_of_lt (posCovectorMeasure_le_smul_kahlerMeasure T ℓ univ) ?_⟩
  simp [ENNReal.mul_lt_top, measure_lt_top (kahlerMeasure T) univ]

end Papers.arxiv_2011_05909
