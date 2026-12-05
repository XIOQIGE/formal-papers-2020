module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovanni Samaey,
   "A micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals I: direct reconstruction", arXiv:2002.09324 (v1), https://arxiv.org/abs/2002.09324.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Compact

/-!
# Molecular Potentials: Three-Atom Molecule and United-Atom Butane

Formalization of the microscopic potential energies, reaction coordinates, exact and approximate
free energies, angle-gradient calculus, and conformational minima for the three-atom molecule and
united-atom butane under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2002.09324».threeAtomBondLength`, `Papers.«arxiv-2002.09324».threeAtomAngle`,
  `Papers.«arxiv-2002.09324».threeAtomAngleRC`, `Papers.«arxiv-2002.09324».threeAtomWellParam`,
  `Papers.«arxiv-2002.09324».threeAtomFreeEnergy`,
  `Papers.«arxiv-2002.09324».threeAtomApproxFreeEnergy2`,
  `Papers.«arxiv-2002.09324».threeAtomApproxFreeEnergy3`,
  `Papers.«arxiv-2002.09324».threeAtomPotential`, `Papers.«arxiv-2002.09324».threeAtomRegularSet`,
  `Papers.«arxiv-2002.09324».threeAtomFreeEnergy_eq_zero_iff`,
  `Papers.«arxiv-2002.09324».isOpen_threeAtomRegularSet`,
  `Papers.«arxiv-2002.09324».volume_threeAtomRegularSet_compl`,
  `Papers.«arxiv-2002.09324».gradient_threeAtomAngle`,
  `Papers.«arxiv-2002.09324».norm_gradient_threeAtomAngle`,
  `Papers.«arxiv-2002.09324».threeAtomAngle_gradient_norm_counterexample`.
* `Papers.«arxiv-2002.09324».butaneBondTerm`, `Papers.«arxiv-2002.09324».butaneAngleTerm`,
  `Papers.«arxiv-2002.09324».butaneTorsionPotential`,
  `Papers.«arxiv-2002.09324».butaneInternalPotential`,
  `Papers.«arxiv-2002.09324».butaneTorsionPotential_eq_zero_iff_of_mem_Ioc`,
  `Papers.«arxiv-2002.09324».exists_gauche_isLocalMin_butaneTorsionPotential`.

## Source correspondence

* `main.tex` (`\label{sec:results}`):
  * `\label{subsec:threeatom}`, `\label{eq:trheeatompotential}`,
    `\label{eq:threeatommacroinvariant}`, `\label{eq:freeenergies}` (lines 476–585).
  * `\label{subsec:butane}`, Table 5 (lines 705–755).

## Formalization notes

* Line 527 (`\label{sec:direct_reconstruction_illustration}`): asserts `‖∇θ(x)‖ = 1` for all
  `x ∈ ℝ³`; in fact `‖∇θ(x)‖ = r_c(x)⁻¹` on the open full-measure slit domain `r_c > 0`
  (away from the negative `x_c`-half-line), which fails e.g. at `(1, 2, 0)` where `‖∇θ‖ = 1/2`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Real Topology

namespace Papers.arxiv_2002_09324

/-! ### 1. Three-Atom Molecule Potential, Free Energies, and Angle Gradient -/

section ThreeAtomMolecule

/-- Bond length `r_c(x) = √(x_c^2 + y_c^2)` between atoms `B` and `C` in the three-atom model. -/
def threeAtomBondLength (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((x 1) ^ 2 + (x 2) ^ 2)

theorem threeAtomBondLength_def (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomBondLength x = Real.sqrt ((x 1) ^ 2 + (x 2) ^ 2) := by rfl

@[simp, grind =] theorem threeAtomBondLength_apply (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomBondLength x = Real.sqrt ((x 1) ^ 2 + (x 2) ^ 2) := by rfl

theorem threeAtomBondLength_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ threeAtomBondLength x :=
  Real.sqrt_nonneg _

theorem threeAtomBondLength_sq (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomBondLength x ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

@[fun_prop] theorem continuous_threeAtomBondLength : Continuous threeAtomBondLength := by
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2
  have heq : threeAtomBondLength = fun x ↦ Real.sqrt ((x 1) ^ 2 + (x 2) ^ 2) :=
    funext threeAtomBondLength_apply
  rw [heq]; exact ((h1.pow 2).add (h2.pow 2)).sqrt

@[fun_prop] theorem measurable_threeAtomBondLength : Measurable threeAtomBondLength :=
  continuous_threeAtomBondLength.measurable

/-- Angle `θ(x) = arctan2(y_c, x_c) ∈ (-π, π]` via `Complex.arg`. -/
def threeAtomAngle (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I)

theorem threeAtomAngle_def (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomAngle x = Complex.arg ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I) := by rfl

@[simp, grind =] theorem threeAtomAngle_apply (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomAngle x = Complex.arg ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I) := by rfl

theorem threeAtomAngle_mem_Ioc (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomAngle x ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc _

@[fun_prop] theorem measurable_threeAtomAngle : Measurable threeAtomAngle := by
  have h1 : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 1 : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable
  have h2 : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 2 : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).measurable
  have heq : threeAtomAngle = fun x ↦ Complex.arg ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I) :=
    funext threeAtomAngle_apply
  rw [heq]; exact Complex.measurable_arg.comp (h1.add (h2.mul measurable_const))

/-- Reaction coordinate `ξ(x) = θ(x)` taking values in `EuclideanSpace ℝ (Fin 1)`. -/
def threeAtomAngleRC (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ threeAtomAngle x)

theorem threeAtomAngleRC_def (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomAngleRC x = WithLp.toLp 2 (fun _ ↦ threeAtomAngle x) := by rfl

@[simp, grind =] theorem threeAtomAngleRC_apply (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomAngleRC x = WithLp.toLp 2 (fun _ ↦ threeAtomAngle x) := by rfl

@[fun_prop] theorem measurable_threeAtomAngleRC : Measurable threeAtomAngleRC := by
  have heq : threeAtomAngleRC = fun x ↦ WithLp.toLp 2 (fun _ ↦ threeAtomAngle x) :=
    funext threeAtomAngleRC_apply
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_threeAtomAngle)

/-- Half-separation parameter `0.3838` between the two wells of the three-atom free energy. -/
def threeAtomWellParam : ℝ := 3838 / 10000
theorem threeAtomWellParam_def : threeAtomWellParam = 3838 / 10000 := by rfl
@[simp, grind =] theorem threeAtomWellParam_eq : threeAtomWellParam = 3838 / 10000 := by rfl

/-- Exact free energy `A(θ) = (208 / 2) * ((θ - π / 2)^2 - 0.3838^2)^2` of the three-atom model. -/
def threeAtomFreeEnergy (θ : ℝ) : ℝ :=
  (208 / 2) * ((θ - Real.pi / 2) ^ 2 - threeAtomWellParam ^ 2) ^ 2

theorem threeAtomFreeEnergy_def (θ : ℝ) :
    threeAtomFreeEnergy θ =
      (208 / 2) * ((θ - Real.pi / 2) ^ 2 - threeAtomWellParam ^ 2) ^ 2 := by rfl

@[simp, grind =] theorem threeAtomFreeEnergy_apply (θ : ℝ) :
    threeAtomFreeEnergy θ =
      (208 / 2) * ((θ - Real.pi / 2) ^ 2 - threeAtomWellParam ^ 2) ^ 2 := by rfl

/-- Shifted approximate free energy with well parameter `0.4838`. -/
def threeAtomApproxFreeEnergy2 (θ : ℝ) : ℝ :=
  (208 / 2) * ((θ - Real.pi / 2) ^ 2 - (4838 / 10000 : ℝ) ^ 2) ^ 2

theorem threeAtomApproxFreeEnergy2_def (θ : ℝ) :
    threeAtomApproxFreeEnergy2 θ =
      (208 / 2) * ((θ - Real.pi / 2) ^ 2 - (4838 / 10000 : ℝ) ^ 2) ^ 2 := by rfl

@[simp, grind =] theorem threeAtomApproxFreeEnergy2_apply (θ : ℝ) :
    threeAtomApproxFreeEnergy2 θ =
      (208 / 2) * ((θ - Real.pi / 2) ^ 2 - (4838 / 10000 : ℝ) ^ 2) ^ 2 := by rfl

/-- Cosine-perturbed approximate free energy `threeAtomFreeEnergy θ + Real.cos θ`. -/
def threeAtomApproxFreeEnergy3 (θ : ℝ) : ℝ := threeAtomFreeEnergy θ + Real.cos θ

theorem threeAtomApproxFreeEnergy3_def (θ : ℝ) :
    threeAtomApproxFreeEnergy3 θ = threeAtomFreeEnergy θ + Real.cos θ := by rfl

@[simp, grind =] theorem threeAtomApproxFreeEnergy3_apply (θ : ℝ) :
    threeAtomApproxFreeEnergy3 θ = threeAtomFreeEnergy θ + Real.cos θ := by rfl

/-- Full microscopic potential energy `V(x_a, x_c, y_c)` of the three-atom molecule. -/
def threeAtomPotential (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (2 * ε)) * (x 0 - 1) ^ 2 + (1 / (2 * ε)) * (threeAtomBondLength x - 1) ^ 2 +
    threeAtomFreeEnergy (threeAtomAngle x)

theorem threeAtomPotential_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomPotential ε x =
      (1 / (2 * ε)) * (x 0 - 1) ^ 2 + (1 / (2 * ε)) * (threeAtomBondLength x - 1) ^ 2 +
        threeAtomFreeEnergy (threeAtomAngle x) := by rfl

@[simp, grind =] theorem threeAtomPotential_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomPotential ε x =
      (1 / (2 * ε)) * (x 0 - 1) ^ 2 + (1 / (2 * ε)) * (threeAtomBondLength x - 1) ^ 2 +
        threeAtomFreeEnergy (threeAtomAngle x) := by rfl

@[fun_prop] theorem measurable_threeAtomPotential (ε : ℝ) : Measurable (threeAtomPotential ε) := by
  have h0 : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
  have hm1 : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / (2 * ε)) * (x 0 - 1) ^ 2 :=
    measurable_const.mul ((h0.sub measurable_const).pow_const 2)
  have hm2 : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 / (2 * ε)) * (threeAtomBondLength x - 1) ^ 2 :=
    measurable_const.mul ((measurable_threeAtomBondLength.sub measurable_const).pow_const 2)
  have hm3 : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
      threeAtomFreeEnergy (threeAtomAngle x) :=
    measurable_const.mul ((((measurable_threeAtomAngle.sub measurable_const).pow_const 2).sub
      measurable_const).pow_const 2)
  have heq : threeAtomPotential ε = fun x ↦
      (1 / (2 * ε)) * (x 0 - 1) ^ 2 + (1 / (2 * ε)) * (threeAtomBondLength x - 1) ^ 2 +
        threeAtomFreeEnergy (threeAtomAngle x) := funext (threeAtomPotential_apply ε)
  rw [heq]; exact (hm1.add hm2).add hm3

theorem threeAtomFreeEnergy_nonneg (θ : ℝ) : 0 ≤ threeAtomFreeEnergy θ := by
  rw [threeAtomFreeEnergy_apply]; positivity

/-- Exact classification of the two global minima of `threeAtomFreeEnergy` at `π / 2 ± 0.3838`. -/
theorem threeAtomFreeEnergy_eq_zero_iff (θ : ℝ) :
    threeAtomFreeEnergy θ = 0 ↔
      θ = Real.pi / 2 - threeAtomWellParam ∨ θ = Real.pi / 2 + threeAtomWellParam := by
  rw [threeAtomFreeEnergy_apply, mul_eq_zero, or_iff_right (by norm_num : (208 / 2 : ℝ) ≠ 0),
    sq_eq_zero_iff, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; linarith
    · left; linarith

/-- Both global minima `π / 2 ± 0.3838` lie strictly inside `(-π, π)`. -/
theorem threeAtomWellMin_mem_Ioo :
    Real.pi / 2 - threeAtomWellParam ∈ Set.Ioo (-Real.pi) Real.pi ∧
      Real.pi / 2 + threeAtomWellParam ∈ Set.Ioo (-Real.pi) Real.pi := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  rw [threeAtomWellParam_eq]
  constructor <;> constructor <;> linarith

/-- Strict positivity of the double-well barrier `threeAtomFreeEnergy (π / 2)`. -/
theorem threeAtomFreeEnergy_barrier_pos : 0 < threeAtomFreeEnergy (Real.pi / 2) := by
  rw [threeAtomFreeEnergy_apply, threeAtomWellParam_eq]; norm_num

/-- Angle of the initial configuration `(1, 0, 1)` equals `π / 2`. -/
theorem threeAtomAngle_init : threeAtomAngle (WithLp.toLp 2 ![1, 0, 1]) = Real.pi / 2 := by
  rw [threeAtomAngle_apply]; simp

/-- Open slit domain `{x | 0 < x 1 ∨ x 2 ≠ 0}` away from the branch cut of `Complex.arg`. -/
def threeAtomRegularSet : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < x 1 ∨ x 2 ≠ 0}

theorem threeAtomRegularSet_def :
    threeAtomRegularSet = {x : EuclideanSpace ℝ (Fin 3) | 0 < x 1 ∨ x 2 ≠ 0} := by rfl

@[simp, grind =] theorem mem_threeAtomRegularSet_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ threeAtomRegularSet ↔ 0 < x 1 ∨ x 2 ≠ 0 := by rfl

theorem isOpen_threeAtomRegularSet : IsOpen threeAtomRegularSet := by
  have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | 0 < x 1} :=
    isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)
  have h2 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 2 ≠ 0} :=
    isOpen_ne.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2)
  simpa only [threeAtomRegularSet_def, Set.ofPred_or] using h1.union h2

theorem measurableSet_threeAtomRegularSet : MeasurableSet threeAtomRegularSet :=
  isOpen_threeAtomRegularSet.measurableSet

/-- The complement of `threeAtomRegularSet` has Lebesgue measure zero. -/
theorem volume_threeAtomRegularSet_compl : volume threeAtomRegularSetᶜ = 0 := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    { carrier := {x | x 2 = 0}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢; linarith
      zero_mem' := by simp
      smul_mem' := fun c {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at ha ⊢; simp [ha] }
  have hH_ne : H ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ H := htop ▸ Submodule.mem_top
    have hz : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 0 := hmem
    simp at hz
  have hsub : threeAtomRegularSetᶜ ⊆ (H : Set (EuclideanSpace ℝ (Fin 3))) := fun x hx ↦ by
    rw [Set.mem_compl_iff, mem_threeAtomRegularSet_iff, not_or, not_not] at hx; exact hx.2
  have hvolH : volume (H : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]
    exact Measure.addHaar_submodule _ H hH_ne
  exact measure_mono_null hsub hvolH

theorem threeAtomBondLength_pos_of_mem {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomRegularSet) : 0 < threeAtomBondLength x := by
  rw [threeAtomBondLength_apply, Real.sqrt_pos]; rw [mem_threeAtomRegularSet_iff] at hx
  rcases hx with hx1 | hx2
  · positivity
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx2)

private lemma complex_norm_eq_threeAtomBondLength (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(x 1 : ℂ) + (x 2 : ℂ) * Complex.I‖ = threeAtomBondLength x := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [threeAtomBondLength_apply, pow_two]

/-- Polar reconstruction of the `x_c` coordinate. -/
theorem threeAtom_coord_one_eq_polar (x : EuclideanSpace ℝ (Fin 3)) :
    x 1 = threeAtomBondLength x * Real.cos (threeAtomAngle x) := by
  have h := Complex.norm_mul_cos_arg ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I)
  rw [complex_norm_eq_threeAtomBondLength, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h
  simpa [threeAtomAngle_apply] using h.symm

/-- Polar reconstruction of the `y_c` coordinate. -/
theorem threeAtom_coord_two_eq_polar (x : EuclideanSpace ℝ (Fin 3)) :
    x 2 = threeAtomBondLength x * Real.sin (threeAtomAngle x) := by
  have h := Complex.norm_mul_sin_arg ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I)
  rw [complex_norm_eq_threeAtomBondLength, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h
  simpa [threeAtomAngle_apply] using h.symm

private lemma threeAtomAngle_eq_arctan_of_re_pos {y : EuclideanSpace ℝ (Fin 3)} (hy : 0 < y 1) :
    threeAtomAngle y = Real.arctan (y 2 / y 1) := by
  let z : ℂ := (y 1 : ℂ) + (y 2 : ℂ) * Complex.I
  have habs : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [z, hy]))
  have htan := Complex.tan_arg z
  have hzre_eq : z.re = y 1 := by simp [z]
  have hzim_eq : z.im = y 2 := by simp [z]
  rw [hzre_eq, hzim_eq] at htan
  rw [threeAtomAngle_apply, ← htan, Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2]

private lemma threeAtomAngle_eq_pi_div_two_sub_arctan_of_im_pos {y : EuclideanSpace ℝ (Fin 3)}
    (hy : 0 < y 2) : threeAtomAngle y = Real.pi / 2 - Real.arctan (y 1 / y 2) := by
  let z : ℂ := (y 1 : ℂ) + (y 2 : ℂ) * Complex.I
  have hzim : 0 < z.im := by simp [z, hy]
  have harg_pos : 0 < Complex.arg z :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hzim.le) fun h0 ↦ by
      have him0 : z.im = 0 := (Complex.arg_eq_zero_iff.mp h0.symm).2; linarith
  have harg_lt : Complex.arg z < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hzim.ne')
  have htan : Real.tan (Real.pi / 2 - Complex.arg z) = y 1 / y 2 := by
    rw [Real.tan_pi_div_two_sub, Complex.tan_arg z]
    have hzre_eq : z.re = y 1 := by simp [z]
    have hzim_eq : z.im = y 2 := by simp [z]
    rw [hzre_eq, hzim_eq, inv_div]
  rw [threeAtomAngle_apply, ← htan, Real.arctan_tan (by linarith) (by linarith)]; ring

private lemma threeAtomAngle_eq_neg_pi_div_two_sub_arctan_of_im_neg {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y 2 < 0) : threeAtomAngle y = -(Real.pi / 2) - Real.arctan (y 1 / y 2) := by
  let z : ℂ := (y 1 : ℂ) + (y 2 : ℂ) * Complex.I
  have hzim : z.im < 0 := by simp [z, hy]
  have harg_gt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  have harg_lt : Complex.arg z < 0 := Complex.arg_neg_iff.mpr hzim
  have htan : Real.tan (-(Real.pi / 2) - Complex.arg z) = y 1 / y 2 := by
    have h1 : -(Real.pi / 2) - Complex.arg z = -(Real.pi / 2 + Complex.arg z) := by ring
    have h2 : Real.pi / 2 + Complex.arg z = Real.pi / 2 - (-Complex.arg z) := by ring
    rw [h1, Real.tan_neg, h2, Real.tan_pi_div_two_sub, Real.tan_neg, inv_neg, neg_neg,
      Complex.tan_arg z]
    have hzre_eq : z.re = y 1 := by simp [z]
    have hzim_eq : z.im = y 2 := by simp [z]
    rw [hzre_eq, hzim_eq, inv_div]
  rw [threeAtomAngle_apply, ← htan, Real.arctan_tan (by linarith) (by linarith)]; ring

private lemma hasFDerivAt_coord (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single i 1)) x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single i 1)) := by
    funext y; rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]; simp
  rw [hfun]; exact ContinuousLinearMap.hasFDerivAt _

private lemma hasFDerivAt_div_real {u w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u' w' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hu : HasFDerivAt u u' x) (hw : HasFDerivAt w w' x) (hw0 : w x ≠ 0) :
    HasFDerivAt (fun y ↦ u y / w y) ((w x)⁻¹ • u' - (u x / (w x) ^ 2) • w') x := by
  have hinv : HasFDerivAt (fun y ↦ (w y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((w x) ^ 2)⁻¹)).comp w') x :=
    (hasFDerivAt_inv hw0).comp x hw
  have hfun : (fun y ↦ u y / w y) = fun y ↦ u y * (w y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [hfun]
  refine (hu.mul hinv).congr_fderiv ?_
  ext v; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring

/-- Exact gradient of `threeAtomAngle` on the open regular slit domain `threeAtomRegularSet`. -/
theorem hasGradientAt_threeAtomAngle {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomRegularSet) :
    HasGradientAt threeAtomAngle
      (WithLp.toLp 2 ![0, -(x 2) / ((x 1) ^ 2 + (x 2) ^ 2),
        (x 1) / ((x 1) ^ 2 + (x 2) ^ 2)]) x := by
  let g : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![0, -(x 2) / ((x 1) ^ 2 + (x 2) ^ 2), (x 1) / ((x 1) ^ 2 + (x 2) ^ 2)]
  have hd1 := hasFDerivAt_coord 1 x
  have hd2 := hasFDerivAt_coord 2 x
  have hr2 : (x 1) ^ 2 + (x 2) ^ 2 ≠ 0 :=
    (Real.sqrt_pos.mp (threeAtomBondLength_pos_of_mem hx)).ne'
  have hdual_match : ∀ f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      (∀ v, f' v = (-(x 2) * v 1 + x 1 * v 2) / ((x 1) ^ 2 + (x 2) ^ 2)) →
      f' = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) g := by
    intro f' hf'; ext v
    rw [hf' v, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, RCLike.inner_apply, conj_trivial]
    ring
  have hsingle1 (v : EuclideanSpace ℝ (Fin 3)) :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.single (1 : Fin 3) 1) v = v 1 := by
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]; simp
  have hsingle2 (v : EuclideanSpace ℝ (Fin 3)) :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.single (2 : Fin 3) 1) v = v 2 := by
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]; simp
  rw [hasGradientAt_iff_hasFDerivAt]
  have hx_cases : 0 < x 1 ∨ 0 < x 2 ∨ x 2 < 0 := by
    rw [mem_threeAtomRegularSet_iff] at hx
    rcases hx with h1 | h2
    · exact Or.inl h1
    · rcases lt_or_gt_of_ne h2 with h2lt | h2gt
      · exact Or.inr (Or.inr h2lt)
      · exact Or.inr (Or.inl h2gt)
  rcases hx_cases with hx1 | hx2 | hx2
  · have hlocal : threeAtomAngle =ᶠ[𝓝 x] fun y ↦ Real.arctan (y 2 / y 1) := by
      filter_upwards [(isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).mem_nhds hx1]
        with y hy
      exact threeAtomAngle_eq_arctan_of_re_pos hy
    refine (((hasFDerivAt_div_real hd2 hd1 hx1.ne').arctan).congr_of_eventuallyEq
      hlocal).congr_fderiv (hdual_match _ fun v ↦ ?_)
    simp only [smul_apply, sub_apply, smul_eq_mul, hsingle1 v, hsingle2 v]
    field_simp [hx1.ne', hr2]; ring
  · have hlocal : threeAtomAngle =ᶠ[𝓝 x] fun y ↦ Real.pi / 2 - Real.arctan (y 1 / y 2) := by
      filter_upwards [(isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2)).mem_nhds hx2]
        with y hy
      exact threeAtomAngle_eq_pi_div_two_sub_arctan_of_im_pos hy
    have hdiv := (hasFDerivAt_const (Real.pi / 2) x).sub
      (hasFDerivAt_div_real hd1 hd2 hx2.ne').arctan
    refine (hdiv.congr_of_eventuallyEq hlocal).congr_fderiv (hdual_match _ fun v ↦ ?_)
    simp only [sub_apply, zero_sub, neg_apply, smul_apply, smul_eq_mul, hsingle1 v, hsingle2 v]
    have hr2' : (x 2) ^ 2 + (x 1) ^ 2 ≠ 0 := by rw [add_comm]; exact hr2
    field_simp [hx2.ne', hr2, hr2']; ring
  · have hlocal :
        threeAtomAngle =ᶠ[𝓝 x] fun y ↦ -(Real.pi / 2) - Real.arctan (y 1 / y 2) := by
      filter_upwards [(isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2)).mem_nhds hx2]
        with y hy
      exact threeAtomAngle_eq_neg_pi_div_two_sub_arctan_of_im_neg hy
    have hdiv := (hasFDerivAt_const (-(Real.pi / 2)) x).sub
      (hasFDerivAt_div_real hd1 hd2 hx2.ne).arctan
    refine (hdiv.congr_of_eventuallyEq hlocal).congr_fderiv (hdual_match _ fun v ↦ ?_)
    simp only [sub_apply, zero_sub, neg_apply, smul_apply, smul_eq_mul, hsingle1 v, hsingle2 v]
    have hr2' : (x 2) ^ 2 + (x 1) ^ 2 ≠ 0 := by rw [add_comm]; exact hr2
    field_simp [hx2.ne, hr2, hr2']; ring

theorem differentiableAt_threeAtomAngle {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomRegularSet) : DifferentiableAt ℝ threeAtomAngle x :=
  (hasGradientAt_threeAtomAngle hx).differentiableAt

theorem gradient_threeAtomAngle {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomRegularSet) :
    gradient threeAtomAngle x =
      WithLp.toLp 2 ![0, -(x 2) / ((x 1) ^ 2 + (x 2) ^ 2),
        (x 1) / ((x 1) ^ 2 + (x 2) ^ 2)] :=
  (hasGradientAt_threeAtomAngle hx).gradient

theorem gradient_threeAtomAngle_zero {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomRegularSet) : (gradient threeAtomAngle x) 0 = 0 := by
  simp [gradient_threeAtomAngle hx]

theorem gradient_threeAtomAngle_one {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomRegularSet) :
    (gradient threeAtomAngle x) 1 = -(x 2) / ((x 1) ^ 2 + (x 2) ^ 2) := by
  simp [gradient_threeAtomAngle hx]

theorem gradient_threeAtomAngle_two {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomRegularSet) :
    (gradient threeAtomAngle x) 2 = (x 1) / ((x 1) ^ 2 + (x 2) ^ 2) := by
  simp [gradient_threeAtomAngle hx]

/-- Gradient norm identity `‖gradient threeAtomAngle x‖ = (threeAtomBondLength x)⁻¹` on
`threeAtomRegularSet`. -/
theorem norm_gradient_threeAtomAngle {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomRegularSet) :
    ‖gradient threeAtomAngle x‖ = (threeAtomBondLength x)⁻¹ := by
  have hr_pos : 0 < threeAtomBondLength x := threeAtomBondLength_pos_of_mem hx
  have hr2 : (x 1) ^ 2 + (x 2) ^ 2 = threeAtomBondLength x ^ 2 := (threeAtomBondLength_sq x).symm
  rw [gradient_threeAtomAngle hx, PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add]
  have hsum :
      (-(x 2) / ((x 1) ^ 2 + (x 2) ^ 2)) ^ 2 + ((x 1) / ((x 1) ^ 2 + (x 2) ^ 2)) ^ 2 =
        (threeAtomBondLength x)⁻¹ ^ 2 := by
    have hnum : (x 2) ^ 2 + (x 1) ^ 2 = threeAtomBondLength x ^ 2 := by linarith [hr2]
    rw [hr2, div_pow, div_pow, ← add_div, neg_sq, hnum]; field_simp [hr_pos.ne']
  rw [hsum, Real.sqrt_sq (inv_nonneg.mpr hr_pos.le)]

theorem norm_gradient_threeAtomAngle_eq_one_iff {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomRegularSet) :
    ‖gradient threeAtomAngle x‖ = 1 ↔ threeAtomBondLength x = 1 := by
  rw [norm_gradient_threeAtomAngle hx, ← one_mul (threeAtomBondLength x)⁻¹,
    mul_inv_eq_one₀ (threeAtomBondLength_pos_of_mem hx).ne', eq_comm]

/-- Explicit counterexample showing `‖gradient threeAtomAngle x‖ ≠ 1` on `threeAtomRegularSet`
outside the unit cylinder `r_c = 1`. -/
theorem threeAtomAngle_gradient_norm_counterexample :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 0]
    x ∈ threeAtomRegularSet ∧ threeAtomBondLength x = 2 ∧
      ‖gradient threeAtomAngle x‖ = 1 / 2 ∧ ‖gradient threeAtomAngle x‖ ≠ 1 := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 0]
  have hx : x ∈ threeAtomRegularSet := by rw [mem_threeAtomRegularSet_iff]; left; simp [x]
  have hr : threeAtomBondLength x = 2 := by rw [threeAtomBondLength_apply]; simp [x]
  have hnorm : ‖gradient threeAtomAngle x‖ = 1 / 2 := by
    rw [norm_gradient_threeAtomAngle hx, hr]
    norm_num
  have hne : ‖gradient threeAtomAngle x‖ ≠ 1 := by rw [hnorm]; norm_num
  exact ⟨hx, hr, hnorm, hne⟩

end ThreeAtomMolecule

/-! ### 2. United-Atom Butane Potential and Conformational Minima -/

section Butane

/-- Harmonic `C-C` bond stiffness constant `k_b = 1.17 × 10^6`. -/
def butaneBondStiffness : ℝ := 1170000
theorem butaneBondStiffness_def : butaneBondStiffness = 1170000 := by rfl
@[simp, grind =] theorem butaneBondStiffness_eq : butaneBondStiffness = 1170000 := by rfl
/-- Equilibrium `C-C` bond length `r_0 = 1.53`. -/
def butaneEqBondLength : ℝ := 153 / 100
theorem butaneEqBondLength_def : butaneEqBondLength = 153 / 100 := by rfl
@[simp, grind =] theorem butaneEqBondLength_eq : butaneEqBondLength = 153 / 100 := by rfl
/-- Harmonic `C-C-C` bond-angle stiffness constant `k_a = 62500`. -/
def butaneAngleStiffness : ℝ := 62500
theorem butaneAngleStiffness_def : butaneAngleStiffness = 62500 := by rfl
@[simp, grind =] theorem butaneAngleStiffness_eq : butaneAngleStiffness = 62500 := by rfl
/-- Equilibrium `C-C-C` bond angle `θ_0 = 112° = 112 π / 180`. -/
def butaneEqAngle : ℝ := 112 * Real.pi / 180
theorem butaneEqAngle_def : butaneEqAngle = 112 * Real.pi / 180 := by rfl
@[simp, grind =] theorem butaneEqAngle_eq : butaneEqAngle = 112 * Real.pi / 180 := by rfl
/-- Constant torsion coefficient `c_0 = 1031.36` for united-atom butane. -/
def butaneC0 : ℝ := 103136 / 100
theorem butaneC0_def : butaneC0 = 103136 / 100 := by rfl
@[simp, grind =] theorem butaneC0_eq : butaneC0 = 103136 / 100 := by rfl
/-- Linear cosine torsion coefficient `c_1 = 2037.82` for united-atom butane. -/
def butaneC1 : ℝ := 203782 / 100
theorem butaneC1_def : butaneC1 = 203782 / 100 := by rfl
@[simp, grind =] theorem butaneC1_eq : butaneC1 = 203782 / 100 := by rfl
/-- Quadratic cosine torsion coefficient `c_2 = 158.52` for united-atom butane. -/
def butaneC2 : ℝ := 15852 / 100
theorem butaneC2_def : butaneC2 = 15852 / 100 := by rfl
@[simp, grind =] theorem butaneC2_eq : butaneC2 = 15852 / 100 := by rfl
/-- Cubic cosine torsion coefficient `c_3 = -3227.7` for united-atom butane. -/
def butaneC3 : ℝ := -32277 / 10
theorem butaneC3_def : butaneC3 = -32277 / 10 := by rfl
@[simp, grind =] theorem butaneC3_eq : butaneC3 = -32277 / 10 := by rfl

/-- Single `C-C` harmonic bond energy `(1 / 2) * k_b * (r - r_0) ^ 2`. -/
def butaneBondTerm (r : ℝ) : ℝ :=
  (1 / 2) * butaneBondStiffness * (r - butaneEqBondLength) ^ 2
theorem butaneBondTerm_def (r : ℝ) :
    butaneBondTerm r = (1 / 2) * butaneBondStiffness * (r - butaneEqBondLength) ^ 2 := by rfl
@[simp, grind =] theorem butaneBondTerm_apply (r : ℝ) :
    butaneBondTerm r = (1 / 2) * butaneBondStiffness * (r - butaneEqBondLength) ^ 2 := by rfl

/-- Single `C-C-C` harmonic angle bending energy `(1 / 2) * k_a * (θ - θ_0) ^ 2`. -/
def butaneAngleTerm (θ : ℝ) : ℝ :=
  (1 / 2) * butaneAngleStiffness * (θ - butaneEqAngle) ^ 2

theorem butaneAngleTerm_def (θ : ℝ) :
    butaneAngleTerm θ = (1 / 2) * butaneAngleStiffness * (θ - butaneEqAngle) ^ 2 := by rfl

@[simp, grind =] theorem butaneAngleTerm_apply (θ : ℝ) :
    butaneAngleTerm θ = (1 / 2) * butaneAngleStiffness * (θ - butaneEqAngle) ^ 2 := by rfl

/-- Cubic cosine torsion potential `c_0 + c_1 cos ϕ + c_2 cos^2 ϕ + c_3 cos^3 ϕ`. -/
def butaneTorsionPotential (ϕ : ℝ) : ℝ :=
  butaneC0 + butaneC1 * Real.cos ϕ + butaneC2 * (Real.cos ϕ) ^ 2 + butaneC3 * (Real.cos ϕ) ^ 3

theorem butaneTorsionPotential_def (ϕ : ℝ) :
    butaneTorsionPotential ϕ =
      butaneC0 + butaneC1 * Real.cos ϕ + butaneC2 * (Real.cos ϕ) ^ 2 +
        butaneC3 * (Real.cos ϕ) ^ 3 := by rfl

@[simp, grind =] theorem butaneTorsionPotential_apply (ϕ : ℝ) :
    butaneTorsionPotential ϕ =
      butaneC0 + butaneC1 * Real.cos ϕ + butaneC2 * (Real.cos ϕ) ^ 2 +
        butaneC3 * (Real.cos ϕ) ^ 3 := by rfl

/-- Full internal-coordinate united-atom butane potential on `(r_1, r_2, r_3, θ_1, θ_2, ϕ)`. -/
def butaneInternalPotential (q : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  butaneBondTerm (q 0) + butaneBondTerm (q 1) + butaneBondTerm (q 2) +
    butaneAngleTerm (q 3) + butaneAngleTerm (q 4) + butaneTorsionPotential (q 5)

theorem butaneInternalPotential_def (q : EuclideanSpace ℝ (Fin 6)) :
    butaneInternalPotential q =
      butaneBondTerm (q 0) + butaneBondTerm (q 1) + butaneBondTerm (q 2) +
        butaneAngleTerm (q 3) + butaneAngleTerm (q 4) + butaneTorsionPotential (q 5) := by rfl

@[simp, grind =] theorem butaneInternalPotential_apply (q : EuclideanSpace ℝ (Fin 6)) :
    butaneInternalPotential q =
      butaneBondTerm (q 0) + butaneBondTerm (q 1) + butaneBondTerm (q 2) +
        butaneAngleTerm (q 3) + butaneAngleTerm (q 4) + butaneTorsionPotential (q 5) := by rfl

@[fun_prop] theorem continuous_butaneTorsionPotential : Continuous butaneTorsionPotential := by
  have heq : butaneTorsionPotential = fun ϕ ↦
      butaneC0 + butaneC1 * Real.cos ϕ + butaneC2 * (Real.cos ϕ) ^ 2 +
        butaneC3 * (Real.cos ϕ) ^ 3 := funext butaneTorsionPotential_apply
  rw [heq]
  exact ((continuous_const.add (continuous_const.mul Real.continuous_cos)).add
    (continuous_const.mul (Real.continuous_cos.pow 2))).add
      (continuous_const.mul (Real.continuous_cos.pow 3))

@[fun_prop] theorem measurable_butaneTorsionPotential : Measurable butaneTorsionPotential :=
  continuous_butaneTorsionPotential.measurable

@[fun_prop] theorem continuous_butaneInternalPotential : Continuous butaneInternalPotential := by
  have hc (i : Fin 6) : Continuous fun q : EuclideanSpace ℝ (Fin 6) ↦ q i :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) i
  have hb (i : Fin 6) : Continuous fun q : EuclideanSpace ℝ (Fin 6) ↦ butaneBondTerm (q i) := by
    have : (fun q : EuclideanSpace ℝ (Fin 6) ↦ butaneBondTerm (q i)) = fun q ↦
        (1 / 2) * butaneBondStiffness * (q i - butaneEqBondLength) ^ 2 :=
      funext fun q ↦ butaneBondTerm_apply (q i)
    rw [this]; exact continuous_const.mul (((hc i).sub continuous_const).pow 2)
  have ha (i : Fin 6) : Continuous fun q : EuclideanSpace ℝ (Fin 6) ↦ butaneAngleTerm (q i) := by
    have : (fun q : EuclideanSpace ℝ (Fin 6) ↦ butaneAngleTerm (q i)) = fun q ↦
        (1 / 2) * butaneAngleStiffness * (q i - butaneEqAngle) ^ 2 :=
      funext fun q ↦ butaneAngleTerm_apply (q i)
    rw [this]; exact continuous_const.mul (((hc i).sub continuous_const).pow 2)
  have ht : Continuous fun q : EuclideanSpace ℝ (Fin 6) ↦ butaneTorsionPotential (q 5) :=
    continuous_butaneTorsionPotential.comp (hc 5)
  have heq : butaneInternalPotential = fun q ↦
      butaneBondTerm (q 0) + butaneBondTerm (q 1) + butaneBondTerm (q 2) +
        butaneAngleTerm (q 3) + butaneAngleTerm (q 4) + butaneTorsionPotential (q 5) :=
    funext butaneInternalPotential_apply
  rw [heq]; exact (((((hb 0).add (hb 1)).add (hb 2)).add (ha 3)).add (ha 4)).add ht

@[fun_prop] theorem measurable_butaneInternalPotential : Measurable butaneInternalPotential :=
  continuous_butaneInternalPotential.measurable

theorem butaneTorsionPotential_neg (ϕ : ℝ) :
    butaneTorsionPotential (-ϕ) = butaneTorsionPotential ϕ := by
  rw [butaneTorsionPotential_apply, butaneTorsionPotential_apply, Real.cos_neg]

theorem butaneTorsionPotential_zero : butaneTorsionPotential 0 = 0 := by
  simp only [butaneTorsionPotential_apply, butaneC0_eq, butaneC1_eq, butaneC2_eq, butaneC3_eq,
    Real.cos_zero]
  norm_num

theorem butaneTorsionPotential_factorization (ϕ : ℝ) :
    butaneTorsionPotential ϕ =
      (1 - Real.cos ϕ) *
        (103136 / 100 + (306918 / 100) * Real.cos ϕ + (32277 / 10) * (Real.cos ϕ) ^ 2) := by
  simp only [butaneTorsionPotential_apply, butaneC0_eq, butaneC1_eq, butaneC2_eq, butaneC3_eq]; ring

theorem butaneTorsionQuad_pos (u : ℝ) :
    0 < 103136 / 100 + (306918 / 100) * u + (32277 / 10) * u ^ 2 := by
  have hsq :
      103136 / 100 + (306918 / 100) * u + (32277 / 10) * u ^ 2 =
        (32277 / 10) * (u + 306918 / 645540) ^ 2 +
          (103136 / 100 - (306918 / 100) ^ 2 / (4 * (32277 / 10))) := by ring
  rw [hsq]
  have hc : (0 : ℝ) < 103136 / 100 - (306918 / 100) ^ 2 / (4 * (32277 / 10)) := by norm_num
  have ha : (0 : ℝ) ≤ (32277 / 10) * (u + 306918 / 645540) ^ 2 := by positivity
  linarith

theorem butaneTorsionPotential_nonneg (ϕ : ℝ) : 0 ≤ butaneTorsionPotential ϕ := by
  rw [butaneTorsionPotential_factorization]
  exact mul_nonneg (sub_nonneg.mpr (Real.cos_le_one ϕ)) (butaneTorsionQuad_pos (Real.cos ϕ)).le

theorem butaneTorsionPotential_eq_zero_iff (ϕ : ℝ) :
    butaneTorsionPotential ϕ = 0 ↔ Real.cos ϕ = 1 := by
  rw [butaneTorsionPotential_factorization, mul_eq_zero,
    or_iff_left (butaneTorsionQuad_pos (Real.cos ϕ)).ne', sub_eq_zero, eq_comm]

/-- On `Set.Ioc (-π) π`, `ϕ = 0` is the unique global minimum of `butaneTorsionPotential`. -/
theorem butaneTorsionPotential_eq_zero_iff_of_mem_Ioc {ϕ : ℝ}
    (hϕ : ϕ ∈ Set.Ioc (-Real.pi) Real.pi) :
    butaneTorsionPotential ϕ = 0 ↔ ϕ = 0 := by
  rw [butaneTorsionPotential_eq_zero_iff]
  refine ⟨fun hcos ↦ ?_, fun h0 ↦ by rw [h0, Real.cos_zero]⟩
  rcases lt_trichotomy ϕ 0 with hneg | rfl | hpos
  · have hlt : Real.cos (-ϕ) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith [hϕ.1]⟩
        (by linarith)
    rw [Real.cos_neg, Real.cos_zero, hcos] at hlt
    exact False.elim (lt_irrefl 1 hlt)
  · rfl
  · have hlt : Real.cos ϕ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hϕ.2⟩ hpos
    rw [Real.cos_zero, hcos] at hlt
    exact False.elim (lt_irrefl 1 hlt)

theorem isLocalMin_butaneTorsionPotential_zero : IsLocalMin butaneTorsionPotential 0 := by
  refine Filter.Eventually.of_forall fun ϕ ↦ ?_
  rw [butaneTorsionPotential_zero]; exact butaneTorsionPotential_nonneg ϕ

/-- Existence of the two symmetric *gauche* local minima in `(-π, 0)` and `(0, π)` for the
butane torsion potential. -/
theorem exists_gauche_isLocalMin_butaneTorsionPotential :
    ∃ ϕg ∈ Set.Ioo 0 Real.pi,
      IsLocalMin butaneTorsionPotential ϕg ∧ IsLocalMin butaneTorsionPotential (-ϕg) := by
  have hcomp : IsCompact (Set.Icc (Real.pi / 2) Real.pi) := isCompact_Icc
  have hne : (Set.Icc (Real.pi / 2) Real.pi).Nonempty :=
    ⟨Real.pi, by linarith [Real.pi_pos], le_rfl⟩
  obtain ⟨ϕg, hmem, hmin⟩ := hcomp.exists_isMinOn hne continuous_butaneTorsionPotential.continuousOn
  have hmid_mem : 2 * Real.pi / 3 ∈ Set.Icc (Real.pi / 2) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have hle_mid : butaneTorsionPotential ϕg ≤ butaneTorsionPotential (2 * Real.pi / 3) :=
    hmin hmid_mem
  have hval_mid : butaneTorsionPotential (2 * Real.pi / 3) = 4555425 / 10000 := by
    have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have hsub : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [butaneTorsionPotential_apply, hcos_2pi3, butaneC0_eq, butaneC1_eq, butaneC2_eq,
      butaneC3_eq]; norm_num
  have hval_half : butaneTorsionPotential (Real.pi / 2) = 103136 / 100 := by
    rw [butaneTorsionPotential_apply, Real.cos_pi_div_two, butaneC0_eq]; norm_num
  have hval_pi : butaneTorsionPotential Real.pi = 237976 / 100 := by
    rw [butaneTorsionPotential_apply, Real.cos_pi, butaneC0_eq, butaneC1_eq, butaneC2_eq,
      butaneC3_eq]; norm_num
  have hne_half : ϕg ≠ Real.pi / 2 := fun h ↦ by
    rw [h, hval_half, hval_mid] at hle_mid; norm_num at hle_mid
  have hne_pi : ϕg ≠ Real.pi := fun h ↦ by
    rw [h, hval_pi, hval_mid] at hle_mid; norm_num at hle_mid
  have hIoo_half : ϕg ∈ Set.Ioo (Real.pi / 2) Real.pi :=
    ⟨lt_of_le_of_ne hmem.1 hne_half.symm, lt_of_le_of_ne hmem.2 hne_pi⟩
  have hloc : IsLocalMin butaneTorsionPotential ϕg :=
    hmin.isLocalMin (Icc_mem_nhds hIoo_half.1 hIoo_half.2)
  have hloc_neg : IsLocalMin butaneTorsionPotential (-ϕg) := by
    have hcont : Tendsto (fun ψ : ℝ ↦ -ψ) (𝓝 (-ϕg)) (𝓝 ϕg) := by
      simpa only [neg_neg] using (continuous_neg.continuousAt (x := -ϕg)).tendsto
    exact (hcont.eventually hloc).mono fun ψ hψ ↦ by
      rw [butaneTorsionPotential_neg, ← butaneTorsionPotential_neg ψ]; exact hψ
  exact ⟨ϕg, ⟨by linarith [Real.pi_pos, hIoo_half.1], hIoo_half.2⟩, hloc, hloc_neg⟩

theorem butaneInternalPotential_nonneg (q : EuclideanSpace ℝ (Fin 6)) :
    0 ≤ butaneInternalPotential q := by
  rw [butaneInternalPotential_apply]
  have hb (r : ℝ) : 0 ≤ butaneBondTerm r := by
    rw [butaneBondTerm_apply, butaneBondStiffness_eq]; positivity
  have ha (θ : ℝ) : 0 ≤ butaneAngleTerm θ := by
    rw [butaneAngleTerm_apply, butaneAngleStiffness_eq]; positivity
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hb _) (hb _)) (hb _))
    (ha _)) (ha _)) (butaneTorsionPotential_nonneg _)

theorem butaneInternalPotential_eq_zero_iff (q : EuclideanSpace ℝ (Fin 6)) :
    butaneInternalPotential q = 0 ↔
      q 0 = butaneEqBondLength ∧ q 1 = butaneEqBondLength ∧ q 2 = butaneEqBondLength ∧
        q 3 = butaneEqAngle ∧ q 4 = butaneEqAngle ∧ Real.cos (q 5) = 1 := by
  have hb_nonneg (r : ℝ) : 0 ≤ butaneBondTerm r := by
    rw [butaneBondTerm_apply, butaneBondStiffness_eq]; positivity
  have ha_nonneg (θ : ℝ) : 0 ≤ butaneAngleTerm θ := by
    rw [butaneAngleTerm_apply, butaneAngleStiffness_eq]; positivity
  have hb_zero (r : ℝ) : butaneBondTerm r = 0 ↔ r = butaneEqBondLength := by
    rw [butaneBondTerm_apply, butaneBondStiffness_eq, mul_eq_zero,
      or_iff_right (by norm_num : (1 / 2 * 1170000 : ℝ) ≠ 0), sq_eq_zero_iff, sub_eq_zero]
  have ha_zero (θ : ℝ) : butaneAngleTerm θ = 0 ↔ θ = butaneEqAngle := by
    rw [butaneAngleTerm_apply, butaneAngleStiffness_eq, mul_eq_zero,
      or_iff_right (by norm_num : (1 / 2 * 62500 : ℝ) ≠ 0), sq_eq_zero_iff, sub_eq_zero]
  rw [butaneInternalPotential_apply]
  have htor := butaneTorsionPotential_nonneg (q 5)
  constructor
  · intro hz
    have hb0 : butaneBondTerm (q 0) = 0 := by
      linarith [hb_nonneg (q 0), hb_nonneg (q 1), hb_nonneg (q 2), ha_nonneg (q 3), ha_nonneg (q 4)]
    have hb1 : butaneBondTerm (q 1) = 0 := by
      linarith [hb_nonneg (q 0), hb_nonneg (q 1), hb_nonneg (q 2), ha_nonneg (q 3), ha_nonneg (q 4)]
    have hb2 : butaneBondTerm (q 2) = 0 := by
      linarith [hb_nonneg (q 0), hb_nonneg (q 1), hb_nonneg (q 2), ha_nonneg (q 3), ha_nonneg (q 4)]
    have ha3 : butaneAngleTerm (q 3) = 0 := by
      linarith [hb_nonneg (q 0), hb_nonneg (q 1), hb_nonneg (q 2), ha_nonneg (q 3), ha_nonneg (q 4)]
    have ha4 : butaneAngleTerm (q 4) = 0 := by
      linarith [hb_nonneg (q 0), hb_nonneg (q 1), hb_nonneg (q 2), ha_nonneg (q 3), ha_nonneg (q 4)]
    have ht5 : butaneTorsionPotential (q 5) = 0 := by linarith
    exact ⟨(hb_zero _).mp hb0, (hb_zero _).mp hb1, (hb_zero _).mp hb2,
      (ha_zero _).mp ha3, (ha_zero _).mp ha4, (butaneTorsionPotential_eq_zero_iff _).mp ht5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    rw [(hb_zero _).mpr h0, (hb_zero _).mpr h1, (hb_zero _).mpr h2,
      (ha_zero _).mpr h3, (ha_zero _).mpr h4, (butaneTorsionPotential_eq_zero_iff _).mpr h5]
    ring

/-- The *trans* configuration minimizes `butaneInternalPotential` at `0` uniquely among states
with torsion angle in `Set.Ioc (-π) π`. -/
theorem butaneInternalPotential_trans_eq_zero_iff {q : EuclideanSpace ℝ (Fin 6)}
    (hq : q 5 ∈ Set.Ioc (-Real.pi) Real.pi) :
    butaneInternalPotential q = 0 ↔
      q = WithLp.toLp 2 ![butaneEqBondLength, butaneEqBondLength, butaneEqBondLength,
        butaneEqAngle, butaneEqAngle, 0] := by
  rw [butaneInternalPotential_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    have hq5 : q 5 = 0 :=
      (butaneTorsionPotential_eq_zero_iff_of_mem_Ioc hq).mp
        ((butaneTorsionPotential_eq_zero_iff _).mpr h5)
    ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, hq5]
  · intro heq; subst heq; simp

end Butane

end Papers.arxiv_2002_09324
