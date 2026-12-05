module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Extremal Reissner–Nordström Spacetime and Curvature Invariants

Reissner–Nordström and extremal Reissner–Nordström (`Q = M`) spacetime metrics, explicit
Lorentzian orthonormal frame, coordinate-derivative Christoffel, Riemann, and Kretschmann
curvature invariants bridged to `TauCeti.Manifold.christoffelOfJet` and `riemannOfJet`, and
curvature singularity analysis under standard Lean axioms.

## Main declarations
`mkSpacetimePt`, `rnLapse`, `rnRegularDomain`, `rnMetric`, `rnInvMetric`, `ernMetric`,
`ernInvMetric`, `det_rnMetric`, `rnMetric_mul_rnInvMetric`, `ernLorentzFrame`,
`ernLorentzFrame_mul_ernMetric_mul_transpose`, `coordPartial`, `coordPartial_const`,
`coordPartial_eventuallyEq`, `metricChristoffel`, `metricChristoffel_eq_christoffelOfJet`,
`metricRiemann`, `metricRiemannLower`, `metricKretschmann`, `rnKretschmann_eq`,
`ernKretschmann_eq`, `rnKretschmann_ne_xxK_witness`, `tendsto_ernKretschmann_atTop`.

## Source correspondence & errata
`black-hole-ym.tex` (`arXiv:2012.12452`): `\label{2.1}`,
`\label{2.2}`, `\label{2.3}`, `\label{xxK}` (`(2.1)`–`(2.3)`, `(xxK)`).
Source discrepancies: `(xxK)` (`black-hole-ym.tex`, lines 170–173) references `\eq{2.1}` rather than
`\eq{2.3}`; `(xxK)` is the extremal `Q = M` specialization (`ernKretschmann_eq`) of the general
Reissner–Nordström Kretschmann scalar (`rnKretschmann_eq`, `rnKretschmann_ne_xxK_witness`).
-/

public section
namespace Papers.arxiv_2012_12452

open scoped BigOperators Matrix Topology

/-! ### Private matrix helpers -/
private theorem diag4_isSymm (d : Fin 4 → ℝ) : (Matrix.diagonal d).IsSymm :=
  Matrix.diagonal_transpose d

private theorem diag4_mul_inv (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) :
    Matrix.diagonal ![-a, b, c, d] * Matrix.diagonal ![-(a⁻¹), b⁻¹, c⁻¹, d⁻¹] = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr; ext i
  fin_cases i <;> simp [ha, hb, hc, hd]

private theorem diag4_inv_comm {A B : Matrix (Fin 4) (Fin 4) ℝ} (hAB : A * B = 1)
    (hA : A.IsSymm) (hB : B.IsSymm) : B * A = 1 := by
  have h := congrArg Matrix.transpose hAB
  rwa [Matrix.transpose_mul, Matrix.transpose_one, hA.eq, hB.eq] at h

private theorem diag4_conj_eq {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : ℝ}
    (h0 : a0 * b0 * a0 = c0) (h1 : a1 * b1 * a1 = c1)
    (h2 : a2 * b2 * a2 = c2) (h3 : a3 * b3 * a3 = c3) :
    (Matrix.diagonal ![a0, a1, a2, a3]).transpose * Matrix.diagonal ![b0, b1, b2, b3] *
      Matrix.diagonal ![a0, a1, a2, a3] = Matrix.diagonal ![c0, c1, c2, c3] := by
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr; ext i; fin_cases i <;> simp [h0, h1, h2, h3]

/-! ### 1. Spacetime Coordinates, Reissner–Nordström & Extremal RN Metrics -/
section RNMetric
/-- Construct a spacetime coordinate point `(t, r, θ, φ)` in `Fin 4 → ℝ`. -/
def mkSpacetimePt (t r θ φ : ℝ) : Fin 4 → ℝ := ![t, r, θ, φ]
theorem mkSpacetimePt_def (t r θ φ : ℝ) : mkSpacetimePt t r θ φ = ![t, r, θ, φ] := by rfl
@[simp, grind =] theorem mkSpacetimePt_zero (t r θ φ : ℝ) : mkSpacetimePt t r θ φ 0 = t := by rfl
@[simp, grind =] theorem mkSpacetimePt_one (t r θ φ : ℝ) : mkSpacetimePt t r θ φ 1 = r := by rfl
@[simp, grind =] theorem mkSpacetimePt_two (t r θ φ : ℝ) : mkSpacetimePt t r θ φ 2 = θ := by rfl
@[simp, grind =] theorem mkSpacetimePt_three (t r θ φ : ℝ) :
    mkSpacetimePt t r θ φ 3 = φ := by rfl
@[simp] theorem mkSpacetimePt_eta (x : Fin 4 → ℝ) :
    mkSpacetimePt (x 0) (x 1) (x 2) (x 3) = x := by
  ext i; fin_cases i <;> rfl

/-- Reissner–Nordström lapse function `1 - 2M/r + Q²/r²`. -/
noncomputable def rnLapse (M Q r : ℝ) : ℝ := 1 - 2 * M / r + Q ^ 2 / r ^ 2
theorem rnLapse_def (M Q r : ℝ) : rnLapse M Q r = 1 - 2 * M / r + Q ^ 2 / r ^ 2 := by rfl

/-- Factorization of the extremal (`Q = M`) Reissner–Nordström lapse function for `r ≠ 0`. -/
theorem rnLapse_extremal {M r : ℝ} (hr : r ≠ 0) : rnLapse M M r = (r - M) ^ 2 / r ^ 2 := by
  rw [rnLapse_def]; field_simp [hr]; ring

/-- Strict positivity of the extremal lapse function away from `r = 0` and `r = M`. -/
theorem rnLapse_extremal_pos {M r : ℝ} (hr0 : r ≠ 0) (hrM : r ≠ M) : 0 < rnLapse M M r := by
  rw [rnLapse_extremal hr0]; positivity

/-- Vanishing characterization of the extremal lapse function for `r ≠ 0`. -/
theorem rnLapse_extremal_eq_zero_iff {M r : ℝ} (hr0 : r ≠ 0) : rnLapse M M r = 0 ↔ r = M := by
  rw [rnLapse_extremal hr0, div_eq_zero_iff, sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]
  simp [hr0]

/-- Regular coordinate domain `{x | x 1 ≠ 0 ∧ rnLapse M Q (x 1) ≠ 0 ∧ sin (x 2) ≠ 0}`. -/
def rnRegularDomain (M Q : ℝ) : Set (Fin 4 → ℝ) :=
  {x | x 1 ≠ 0 ∧ rnLapse M Q (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}
theorem rnRegularDomain_def (M Q : ℝ) :
    rnRegularDomain M Q = {x | x 1 ≠ 0 ∧ rnLapse M Q (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0} := by rfl
@[simp, grind =] theorem mem_rnRegularDomain_iff {M Q x} :
    x ∈ rnRegularDomain M Q ↔ x 1 ≠ 0 ∧ rnLapse M Q (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0 := by rfl

/-- Openness of `rnRegularDomain M Q` in `Fin 4 → ℝ`. -/
theorem isOpen_rnRegularDomain (M Q : ℝ) : IsOpen (rnRegularDomain M Q) := by
  rw [isOpen_iff_mem_nhds]; intro x hx
  have hL : ContinuousAt (fun y : Fin 4 → ℝ ↦ rnLapse M Q (y 1)) x := by
    simp only [rnLapse_def]
    exact (continuousAt_const.sub
      (continuousAt_const.div (continuous_apply 1).continuousAt hx.1)).add
      (continuousAt_const.div ((continuous_apply 1).continuousAt.pow 2) (pow_ne_zero 2 hx.1))
  exact Filter.Eventually.and ((isOpen_ne.preimage (continuous_apply 1)).mem_nhds hx.1)
    ((hL.eventually_ne hx.2.1).and
      ((isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 2))).mem_nhds hx.2.2))

/-- Witness showing `(0, 2, π / 2, 0)` belongs to `rnRegularDomain 1 1`. -/
theorem mem_rnRegularDomain_witness :
    mkSpacetimePt 0 2 (Real.pi / 2) 0 ∈ rnRegularDomain 1 1 := by
  simp [rnLapse_def, Real.sin_pi_div_two]

/-- Reissner–Nordström covariant metric `g_{μν}`. -/
noncomputable def rnMetric (M Q : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-rnLapse M Q (x 1), (rnLapse M Q (x 1))⁻¹, (x 1) ^ 2,
    (x 1) ^ 2 * Real.sin (x 2) ^ 2]
theorem rnMetric_def (M Q : ℝ) (x : Fin 4 → ℝ) : rnMetric M Q x = Matrix.diagonal
    ![-rnLapse M Q (x 1), (rnLapse M Q (x 1))⁻¹, (x 1) ^ 2,
      (x 1) ^ 2 * Real.sin (x 2) ^ 2] := by rfl
@[simp, grind =] theorem rnMetric_00 {M Q x} : rnMetric M Q x 0 0 = -rnLapse M Q (x 1) := by rfl
@[simp, grind =] theorem rnMetric_11 {M Q x} :
    rnMetric M Q x 1 1 = (rnLapse M Q (x 1))⁻¹ := by rfl
@[simp, grind =] theorem rnMetric_22 {M Q x} : rnMetric M Q x 2 2 = (x 1) ^ 2 := by rfl
@[simp, grind =] theorem rnMetric_33 {M Q x} :
    rnMetric M Q x 3 3 = (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by rfl
@[simp, grind =] theorem rnMetric_apply_of_ne {M Q x} {i j : Fin 4} (h : i ≠ j) :
    rnMetric M Q x i j = 0 := Matrix.diagonal_apply_ne _ h

/-- Symmetry of the Reissner–Nordström covariant metric matrix. -/
theorem isSymm_rnMetric (M Q : ℝ) (x : Fin 4 → ℝ) : (rnMetric M Q x).IsSymm := diag4_isSymm _

/-- Reissner–Nordström inverse metric `g^{μν}`. -/
noncomputable def rnInvMetric (M Q : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(rnLapse M Q (x 1))⁻¹, rnLapse M Q (x 1), ((x 1) ^ 2)⁻¹,
    ((x 1) ^ 2 * Real.sin (x 2) ^ 2)⁻¹]
theorem rnInvMetric_def (M Q : ℝ) (x : Fin 4 → ℝ) : rnInvMetric M Q x = Matrix.diagonal
    ![-(rnLapse M Q (x 1))⁻¹, rnLapse M Q (x 1), ((x 1) ^ 2)⁻¹,
      ((x 1) ^ 2 * Real.sin (x 2) ^ 2)⁻¹] := by rfl
@[simp, grind =] theorem rnInvMetric_00 {M Q x} :
    rnInvMetric M Q x 0 0 = -(rnLapse M Q (x 1))⁻¹ := by rfl
@[simp, grind =] theorem rnInvMetric_11 {M Q x} :
    rnInvMetric M Q x 1 1 = rnLapse M Q (x 1) := by rfl
@[simp, grind =] theorem rnInvMetric_22 {M Q x} :
    rnInvMetric M Q x 2 2 = ((x 1) ^ 2)⁻¹ := by rfl
@[simp, grind =] theorem rnInvMetric_33 {M Q x} :
    rnInvMetric M Q x 3 3 = ((x 1) ^ 2 * Real.sin (x 2) ^ 2)⁻¹ := by rfl
@[simp, grind =] theorem rnInvMetric_apply_of_ne {M Q x} {i j : Fin 4} (h : i ≠ j) :
    rnInvMetric M Q x i j = 0 := Matrix.diagonal_apply_ne _ h

/-- Symmetry of the Reissner–Nordström inverse metric matrix. -/
theorem isSymm_rnInvMetric (M Q : ℝ) (x : Fin 4 → ℝ) :
    (rnInvMetric M Q x).IsSymm := diag4_isSymm _

/-- Extremal Reissner–Nordström metric (`Q = M`). -/
noncomputable def ernMetric (M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  rnMetric M M x
theorem ernMetric_def (M : ℝ) (x : Fin 4 → ℝ) : ernMetric M x = rnMetric M M x := by rfl
@[simp, grind =] theorem ernMetric_00 {M x} : ernMetric M x 0 0 = -rnLapse M M (x 1) := by rfl
@[simp, grind =] theorem ernMetric_11 {M x} : ernMetric M x 1 1 = (rnLapse M M (x 1))⁻¹ := by rfl
@[simp, grind =] theorem ernMetric_22 {M x} : ernMetric M x 2 2 = (x 1) ^ 2 := by rfl
@[simp, grind =] theorem ernMetric_33 {M x} :
    ernMetric M x 3 3 = (x 1) ^ 2 * Real.sin (x 2) ^ 2 := by rfl
@[simp, grind =] theorem ernMetric_apply_of_ne {M x} {i j : Fin 4} (h : i ≠ j) :
    ernMetric M x i j = 0 := rnMetric_apply_of_ne h

/-- Inverse extremal Reissner–Nordström metric (`Q = M`). -/
noncomputable def ernInvMetric (M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  rnInvMetric M M x
theorem ernInvMetric_def (M : ℝ) (x : Fin 4 → ℝ) : ernInvMetric M x = rnInvMetric M M x := by rfl
@[simp, grind =] theorem ernInvMetric_00 {M x} :
    ernInvMetric M x 0 0 = -(rnLapse M M (x 1))⁻¹ := by rfl
@[simp, grind =] theorem ernInvMetric_11 {M x} :
    ernInvMetric M x 1 1 = rnLapse M M (x 1) := by rfl
@[simp, grind =] theorem ernInvMetric_22 {M x} : ernInvMetric M x 2 2 = ((x 1) ^ 2)⁻¹ := by rfl
@[simp, grind =] theorem ernInvMetric_33 {M x} :
    ernInvMetric M x 3 3 = ((x 1) ^ 2 * Real.sin (x 2) ^ 2)⁻¹ := by rfl
@[simp, grind =] theorem ernInvMetric_apply_of_ne {M x} {i j : Fin 4} (h : i ≠ j) :
    ernInvMetric M x i j = 0 := rnInvMetric_apply_of_ne h

/-- Determinant of the Reissner–Nordström metric on `rnRegularDomain M Q`. -/
theorem det_rnMetric {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ rnRegularDomain M Q) :
    (rnMetric M Q x).det = -((x 1) ^ 4 * Real.sin (x 2) ^ 2) := by
  rw [rnMetric_def, Matrix.det_diagonal]; simp [Fin.prod_univ_four]; field_simp [hx.2.1]

/-- Right-inverse identity `rnMetric M Q x * rnInvMetric M Q x = 1` on `rnRegularDomain`. -/
theorem rnMetric_mul_rnInvMetric {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ rnRegularDomain M Q) :
    rnMetric M Q x * rnInvMetric M Q x = 1 := by
  rw [rnMetric_def, rnInvMetric_def]; simpa [inv_inv] using diag4_mul_inv (rnLapse M Q (x 1))
    (rnLapse M Q (x 1))⁻¹ ((x 1) ^ 2) ((x 1) ^ 2 * Real.sin (x 2) ^ 2) hx.2.1
    (inv_ne_zero hx.2.1) (pow_ne_zero 2 hx.1)
    (mul_ne_zero (pow_ne_zero 2 hx.1) (pow_ne_zero 2 hx.2.2))

/-- Left-inverse identity `rnInvMetric M Q x * rnMetric M Q x = 1` on `rnRegularDomain`. -/
theorem rnInvMetric_mul_rnMetric {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ rnRegularDomain M Q) :
    rnInvMetric M Q x * rnMetric M Q x = 1 :=
  diag4_inv_comm (rnMetric_mul_rnInvMetric hx)
    (isSymm_rnMetric M Q x) (isSymm_rnInvMetric M Q x)

/-- Explicit inverse equality `(rnMetric M Q x)⁻¹ = rnInvMetric M Q x` on `rnRegularDomain`. -/
theorem inv_rnMetric {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ rnRegularDomain M Q) :
    (rnMetric M Q x)⁻¹ = rnInvMetric M Q x :=
  Matrix.inv_eq_right_inv (rnMetric_mul_rnInvMetric hx)

/-- Explicit orthonormal frame for `ernMetric`, valid on both `r > M` and `0 < r < M`. -/
noncomputable def ernLorentzFrame (M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![x 1 / |x 1 - M|, |x 1 - M| / x 1, (x 1)⁻¹, (x 1 * Real.sin (x 2))⁻¹]
theorem ernLorentzFrame_def (M : ℝ) (x : Fin 4 → ℝ) : ernLorentzFrame M x =
    Matrix.diagonal
      ![x 1 / |x 1 - M|, |x 1 - M| / x 1, (x 1)⁻¹, (x 1 * Real.sin (x 2))⁻¹] := by rfl

/-- Lorentzian signature `(-, +, +, +)` of `ernMetric` on both exterior and interior regions. -/
theorem ernLorentzFrame_mul_ernMetric_mul_transpose {M : ℝ} {x : Fin 4 → ℝ} (hr : 0 < x 1)
    (hrM : x 1 ≠ M) (hθ : 0 < Real.sin (x 2)) :
    ernLorentzFrame M x * ernMetric M x * (ernLorentzFrame M x).transpose =
      Matrix.diagonal ![-1, 1, 1, 1] := by
  have hr0 := hr.ne'; have hs0 := hθ.ne'; have hsub := sub_ne_zero.mpr hrM
  have habs := abs_ne_zero.mpr hsub; have hsq : |x 1 - M| ^ 2 = (x 1 - M) ^ 2 := sq_abs _
  rw [ernLorentzFrame_def, ernMetric_def, rnMetric_def, rnLapse_extremal hr0,
    ← Matrix.diagonal_transpose]
  exact diag4_conj_eq (by field_simp [hr0, habs]; rw [hsq])
    (by field_simp [hr0, hsub]; exact hsq) (by field_simp [hr0]) (by field_simp [hr0, hs0])
end RNMetric

/-! ### 2. Coordinate Derivatives, Christoffel, Riemann & Kretschmann Invariant -/
section Curvature
/-- Coordinate partial derivative `∂_μ f(x)` via 1D `deriv` along `μ`. -/
noncomputable def coordPartial (f : (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun s ↦ f (Function.update x μ s)) (x μ)
theorem coordPartial_def (f : (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    coordPartial f μ x = deriv (fun s ↦ f (Function.update x μ s)) (x μ) := by rfl

/-- Evaluates `coordPartial f μ x` from a one-dimensional `HasDerivAt` along coordinate `μ`. -/
theorem HasDerivAt.coordPartial_eq {f : (Fin 4 → ℝ) → ℝ} {μ : Fin 4} {x : Fin 4 → ℝ} {d : ℝ}
    (h : HasDerivAt (fun s ↦ f (Function.update x μ s)) d (x μ)) :
    coordPartial f μ x = d := h.deriv

/-- Coordinate partial derivative of a constant function vanishes. -/
@[simp] theorem coordPartial_const (c : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    coordPartial (fun _ ↦ c) μ x = 0 := by
  rw [coordPartial_def, deriv_const']

/-- Equality of coordinate partial derivatives for functions agreeing near `x`. -/
theorem coordPartial_eventuallyEq {F G : (Fin 4 → ℝ) → ℝ} {μ : Fin 4} {x : Fin 4 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, F y = G y) : coordPartial F μ x = coordPartial G μ x := by
  rw [coordPartial_def, coordPartial_def]
  have hc : ContinuousAt (Function.update x μ) (x μ) := continuousAt_pi.mpr fun i ↦ by
    by_cases hi : i = μ
    · subst hi; simp only [Function.update_self]; exact continuousAt_id
    · simp [Function.update_of_ne hi, continuousAt_const]
  exact Filter.EventuallyEq.deriv_eq
    ((by simpa [Function.update_eq_self] using hc.tendsto :
      Filter.Tendsto (Function.update x μ) (𝓝 (x μ)) (𝓝 x)).eventually h)

/-- Levi-Civita Christoffel symbol `Γ^λ_{μν}` from `g`, `gInv`, and `coordPartial`. -/
noncomputable def metricChristoffel (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (lam μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ sig : Fin 4, gInv x lam sig *
    (coordPartial (fun y ↦ g y sig μ) ν x + coordPartial (fun y ↦ g y sig ν) μ x -
      coordPartial (fun y ↦ g y μ ν) sig x)
theorem metricChristoffel_def (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (lam μ ν : Fin 4) : metricChristoffel g gInv x lam μ ν =
    (1 / 2 : ℝ) * ∑ sig : Fin 4, gInv x lam sig *
      (coordPartial (fun y ↦ g y sig μ) ν x + coordPartial (fun y ↦ g y sig ν) μ x -
        coordPartial (fun y ↦ g y μ ν) sig x) := by rfl

/-- Bridge identifying `metricChristoffel` with `TauCeti.Manifold.christoffelOfJet` whenever
`g x` is symmetric and `gInv x = (g x)⁻¹`. -/
theorem metricChristoffel_eq_christoffelOfJet
    {g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {x : Fin 4 → ℝ}
    (hsym : ∀ y, (g y).IsSymm) (hinv : gInv x = (g x)⁻¹) (lam μ ν : Fin 4) :
    metricChristoffel g gInv x lam μ ν =
      TauCeti.Manifold.christoffelOfJet (g x)
        (fun i j k ↦ coordPartial (fun y ↦ g y j k) i x) μ ν lam := by
  rw [metricChristoffel_def, TauCeti.Manifold.christoffelOfJet_def, hinv]
  have hs : ∀ i j k : Fin 4,
      coordPartial (fun y ↦ g y i j) k x = coordPartial (fun y ↦ g y j i) k x :=
    fun i j k ↦ congrArg (fun F ↦ coordPartial F k x)
      (funext fun y ↦ (Matrix.IsSymm.apply (hsym y) i j).symm)
  rw [one_div]; refine congrArg ((2 : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun sig _ ↦ ?_)
  rw [hs sig μ ν, hs sig ν μ]; ring

/-- Riemann `(1, 3)` curvature tensor `R^ρ_{σμν}`. -/
noncomputable def metricRiemann (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (rho sig μ ν : Fin 4) : ℝ :=
  coordPartial (fun y ↦ metricChristoffel g gInv y rho ν sig) μ x -
    coordPartial (fun y ↦ metricChristoffel g gInv y rho μ sig) ν x + ∑ lam : Fin 4,
    (metricChristoffel g gInv x rho μ lam * metricChristoffel g gInv x lam ν sig -
      metricChristoffel g gInv x rho ν lam * metricChristoffel g gInv x lam μ sig)
theorem metricRiemann_def (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ)
    (rho sig μ ν : Fin 4) : metricRiemann g gInv x rho sig μ ν =
    coordPartial (fun y ↦ metricChristoffel g gInv y rho ν sig) μ x -
      coordPartial (fun y ↦ metricChristoffel g gInv y rho μ sig) ν x + ∑ lam : Fin 4,
      (metricChristoffel g gInv x rho μ lam * metricChristoffel g gInv x lam ν sig -
        metricChristoffel g gInv x rho ν lam * metricChristoffel g gInv x lam μ sig) := by rfl

/-- Covariant Riemann `(0, 4)` tensor `R_{αβμν}`. -/
noncomputable def metricRiemannLower (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (α β μ ν : Fin 4) : ℝ :=
  ∑ rho : Fin 4, g x α rho * metricRiemann g gInv x rho β μ ν
theorem metricRiemannLower_def (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (α β μ ν : Fin 4) : metricRiemannLower g gInv x α β μ ν =
    ∑ rho : Fin 4, g x α rho * metricRiemann g gInv x rho β μ ν := by rfl

/-- Kretschmann curvature scalar `K = R_{αβμν} R^{αβμν}` via full `Fin 4` contraction. -/
noncomputable def metricKretschmann (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  ∑ α, ∑ β, ∑ μ, ∑ ν, ∑ α', ∑ β', ∑ μ', ∑ ν', gInv x α α' *
    gInv x β β' * gInv x μ μ' * gInv x ν ν' * metricRiemannLower g gInv x α β μ ν *
    metricRiemannLower g gInv x α' β' μ' ν'
theorem metricKretschmann_def (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : metricKretschmann g gInv x =
    ∑ α, ∑ β, ∑ μ, ∑ ν, ∑ α', ∑ β', ∑ μ', ∑ ν', gInv x α α' *
      gInv x β β' * gInv x μ μ' * gInv x ν ν' * metricRiemannLower g gInv x α β μ ν *
      metricRiemannLower g gInv x α' β' μ' ν' := by rfl

private noncomputable def sphMetric (f : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-f (x 1), (f (x 1))⁻¹, (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2]
private noncomputable def sphInvMetric (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(f (x 1))⁻¹, f (x 1), ((x 1) ^ 2)⁻¹,
    ((x 1) ^ 2 * Real.sin (x 2) ^ 2)⁻¹]
private theorem sphMetric_ne {f : ℝ → ℝ} {x : Fin 4 → ℝ} {i j : Fin 4} (h : i ≠ j) :
    sphMetric f x i j = 0 := Matrix.diagonal_apply_ne _ h
private theorem sphInvMetric_ne {f : ℝ → ℝ} {x : Fin 4 → ℝ} {i j : Fin 4} (h : i ≠ j) :
    sphInvMetric f x i j = 0 := Matrix.diagonal_apply_ne _ h
private noncomputable def sphMetricDeriv (f f' : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![0, ![![-f' (x 1), 0, 0, 0], ![0, -(f' (x 1) / f (x 1) ^ 2), 0, 0], ![0, 0, 2 * x 1, 0],
    ![0, 0, 0, 2 * x 1 * Real.sin (x 2) ^ 2]], ![0, 0, 0,
    ![0, 0, 0, 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2)]], 0]
private theorem coordPartial_sphMetric {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f (x 1)) (hf0 : f (x 1) ≠ 0) (ν a b : Fin 4) :
    coordPartial (fun y ↦ sphMetric f y a b) ν x = sphMetricDeriv f (deriv f) x ν a b := by
  by_cases hab : a = b
  · subst hab; fin_cases ν <;> fin_cases a <;> simp only [coordPartial_def, sphMetric,
      sphMetricDeriv, Matrix.diagonal, Matrix.of_apply, Matrix.cons_val, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply, Function.update_self,
      Function.update_of_ne, ne_eq, one_ne_zero, Fin.reduceEq, not_false_eq_true, ↓reduceIte,
      deriv_const'] <;>
      first | exact hf.hasDerivAt.neg.deriv |
        exact (hf.hasDerivAt.fun_inv hf0).deriv.trans (by simp [div_eq_mul_inv]) |
        exact (hasDerivAt_pow 2 (x 1)).deriv.trans (by simp) |
        exact ((hasDerivAt_pow 2 (x 1)).mul_const (Real.sin (x 2) ^ 2)).deriv.trans (by simp) |
        exact (((Real.hasDerivAt_sin (x 2)).fun_pow 2).const_mul ((x 1) ^ 2)).deriv.trans
          (by ring)
  · fin_cases ν <;> fin_cases a <;> fin_cases b <;>
      simp_all [coordPartial_def, sphMetric_ne, sphMetricDeriv, deriv_const']

private noncomputable def sphChristoffel (f f' : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, f' (x 1) / (2 * f (x 1)), 0, 0], ![f' (x 1) / (2 * f (x 1)), 0, 0, 0], 0, 0],
    ![![f (x 1) * f' (x 1) / 2, 0, 0, 0], ![0, -f' (x 1) / (2 * f (x 1)), 0, 0],
      ![0, 0, -x 1 * f (x 1), 0], ![0, 0, 0, -x 1 * f (x 1) * Real.sin (x 2) ^ 2]],
    ![0, ![0, 0, (x 1)⁻¹, 0], ![0, (x 1)⁻¹, 0, 0],
      ![0, 0, 0, -(Real.sin (x 2) * Real.cos (x 2))]],
    ![0, ![0, 0, 0, (x 1)⁻¹], ![0, 0, 0, Real.cos (x 2) / Real.sin (x 2)],
      ![0, (x 1)⁻¹, Real.cos (x 2) / Real.sin (x 2), 0]]]

private theorem metricChristoffel_sphMetric_eq {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f (x 1)) (hf0 : f (x 1) ≠ 0) (hr0 : x 1 ≠ 0)
    (hs0 : Real.sin (x 2) ≠ 0) (lam μ ν : Fin 4) :
    metricChristoffel (sphMetric f) (sphInvMetric f) x lam μ ν =
      sphChristoffel f (deriv f) x lam μ ν := by
  rw [metricChristoffel_def, Finset.sum_eq_single lam
    (fun s _ hs ↦ by simp [sphInvMetric_ne hs.symm]) (fun h ↦ by simp at h),
    coordPartial_sphMetric hf hf0 ν lam μ, coordPartial_sphMetric hf hf0 μ lam ν,
    coordPartial_sphMetric hf hf0 lam μ ν]
  fin_cases lam <;> fin_cases μ <;> fin_cases ν <;>
    simp [sphInvMetric, sphMetricDeriv, sphChristoffel]; all_goals field_simp [hf0, hr0, hs0]

private noncomputable def sphChristoffelDeriv (f f' f'' : ℝ → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  let q := (f'' (x 1) * f (x 1) - f' (x 1) ^ 2) / (2 * f (x 1) ^ 2)
  ![0, ![![![0, q, 0, 0], ![q, 0, 0, 0], 0, 0],
    ![![(f' (x 1) ^ 2 + f (x 1) * f'' (x 1)) / 2, 0, 0, 0], ![0, -q, 0, 0],
      ![0, 0, -(f (x 1) + x 1 * f' (x 1)), 0],
      ![0, 0, 0, -(f (x 1) + x 1 * f' (x 1)) * Real.sin (x 2) ^ 2]],
    ![0, ![0, 0, -((x 1) ^ 2)⁻¹, 0], ![0, -((x 1) ^ 2)⁻¹, 0, 0], 0],
    ![0, ![0, 0, 0, -((x 1) ^ 2)⁻¹], 0, ![0, -((x 1) ^ 2)⁻¹, 0, 0]]],
  ![0, ![0, 0, 0, ![0, 0, 0, -2 * x 1 * f (x 1) * Real.sin (x 2) * Real.cos (x 2)]],
    ![0, 0, 0, ![0, 0, 0, Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2]],
    ![0, 0, ![0, 0, 0, -(Real.sin (x 2) ^ 2)⁻¹],
      ![0, 0, -(Real.sin (x 2) ^ 2)⁻¹, 0]]], 0]

private theorem coordPartial_sphChristoffel {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f (x 1)) (hf' : DifferentiableAt ℝ (deriv f) (x 1))
    (hf0 : f (x 1) ≠ 0) (hr0 : x 1 ≠ 0) (hs0 : Real.sin (x 2) ≠ 0) (ρ lam μ ν : Fin 4) :
    coordPartial (fun y ↦ sphChristoffel f (deriv f) y lam μ ν) ρ x =
      sphChristoffelDeriv f (deriv f) (deriv (deriv f)) x ρ lam μ ν := by
  have hd01 : HasDerivAt (fun s ↦ deriv f s / (2 * f s)) ((deriv (deriv f) (x 1) * f (x 1) -
      deriv f (x 1) ^ 2) / (2 * f (x 1) ^ 2)) (x 1) := by
    convert hf'.hasDerivAt.fun_div
      (hf.hasDerivAt.const_mul 2) (mul_ne_zero two_ne_zero hf0) using 1
    field_simp [hf0]
  have hd01' := hd01.fun_neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ neg_div _ _)
  have hd100 : HasDerivAt (fun s ↦ f s * deriv f s / 2) ((deriv f (x 1) ^ 2 +
      f (x 1) * deriv (deriv f) (x 1)) / 2) (x 1) := by
    convert (hf.hasDerivAt.fun_mul hf'.hasDerivAt).div_const 2 using 1; ring
  have hd122 : HasDerivAt (fun s ↦ -s * f s) (-(f (x 1) + x 1 * deriv f (x 1))) (x 1) :=
    ((hasDerivAt_id' (x 1)).neg.fun_mul hf.hasDerivAt).congr_deriv (by dsimp; ring)
  have hd233 : HasDerivAt (fun s ↦ -(Real.sin s * Real.cos s))
      (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
    convert ((Real.hasDerivAt_sin (x 2)).fun_mul
      (Real.hasDerivAt_cos (x 2))).fun_neg using 1
    ring
  have hd2133 : HasDerivAt (fun s ↦ -x 1 * f (x 1) * Real.sin s ^ 2)
      (-2 * x 1 * f (x 1) * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    convert ((Real.hasDerivAt_sin (x 2)).fun_pow 2).const_mul (-x 1 * f (x 1)) using 1; ring
  have hdcot : HasDerivAt (fun s ↦ Real.cos s / Real.sin s)
      (-(Real.sin (x 2) ^ 2)⁻¹) (x 2) := by
    convert (Real.hasDerivAt_cos (x 2)).fun_div (Real.hasDerivAt_sin (x 2)) hs0 using 1
    rw [eq_div_iff (pow_ne_zero 2 hs0)]; field_simp [hs0]
    linear_combination Real.sin_sq_add_cos_sq (x 2)
  fin_cases ρ <;> fin_cases lam <;> fin_cases μ <;> fin_cases ν <;>
    simp only [coordPartial_def, sphChristoffel, sphChristoffelDeriv, Matrix.cons_val,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply,
      Function.update_self, Function.update_of_ne, ne_eq, one_ne_zero, Fin.reduceEq,
      not_false_eq_true, deriv_const'] <;>
    first | exact hd01.deriv | exact hd01'.deriv | exact hd100.deriv | exact hd122.deriv |
      exact (hd122.mul_const (Real.sin (x 2) ^ 2)).deriv |
      exact (hasDerivAt_inv hr0).deriv | exact hd233.deriv | exact hd2133.deriv |
      exact hdcot.deriv

private theorem metricRiemann_self (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (rho sig μ : Fin 4) : metricRiemann g gInv x rho sig μ μ = 0 := by
  rw [metricRiemann_def, sub_self, zero_add]; exact Finset.sum_eq_zero fun _ _ ↦ sub_self _

private theorem metricRiemann_swap (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (rho sig μ ν : Fin 4) :
    metricRiemann g gInv x rho sig ν μ = -metricRiemann g gInv x rho sig μ ν := by
  rw [metricRiemann_def, metricRiemann_def, neg_add, ← Finset.sum_neg_distrib]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private noncomputable def sphRiemannUpper (f f' f'' : ℝ → ℝ) (x : Fin 4 → ℝ)
    (rho sig μ ν : Fin 4) : ℝ :=
  if (rho, sig, μ, ν) = (0, 1, 0, 1) then -(f'' (x 1) / (2 * f (x 1)))
  else if (rho, sig, μ, ν) = (1, 0, 0, 1) then -(f (x 1) * f'' (x 1) / 2)
  else if (rho, sig, μ, ν) = (0, 2, 0, 2) ∨ (rho, sig, μ, ν) = (1, 2, 1, 2) then
    -(x 1 * f' (x 1) / 2)
  else if (rho, sig, μ, ν) = (2, 0, 0, 2) ∨ (rho, sig, μ, ν) = (3, 0, 0, 3) then
    -(f (x 1) * f' (x 1) / (2 * x 1))
  else if (rho, sig, μ, ν) = (0, 3, 0, 3) ∨ (rho, sig, μ, ν) = (1, 3, 1, 3) then
    -(x 1 * f' (x 1) * Real.sin (x 2) ^ 2 / 2)
  else if (rho, sig, μ, ν) = (2, 1, 1, 2) ∨ (rho, sig, μ, ν) = (3, 1, 1, 3) then
    f' (x 1) / (2 * x 1 * f (x 1))
  else if (rho, sig, μ, ν) = (2, 3, 2, 3) then (1 - f (x 1)) * Real.sin (x 2) ^ 2
  else if (rho, sig, μ, ν) = (3, 2, 2, 3) then -(1 - f (x 1)) else 0

private theorem metricRiemann_sphMetric_lt {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf2 : ContDiffAt ℝ 2 f (x 1)) (hf0 : f (x 1) ≠ 0) (hr0 : x 1 ≠ 0)
    (hs0 : Real.sin (x 2) ≠ 0) {rho sig μ ν : Fin 4} (hμν : μ < ν) :
    metricRiemann (sphMetric f) (sphInvMetric f) x rho sig μ ν =
      sphRiemannUpper f (deriv f) (deriv (deriv f)) x rho sig μ ν := by
  have hev : ∀ᶠ y : Fin 4 → ℝ in 𝓝 x, DifferentiableAt ℝ f (y 1) ∧ f (y 1) ≠ 0 ∧ y 1 ≠ 0 ∧
      Real.sin (y 2) ≠ 0 :=
    ((((continuous_apply 1).continuousAt (x := x)).tendsto.eventually
      (hf2.eventually (by decide))).mono
      fun _ hy ↦ hy.differentiableAt (by decide)).and
      (((hf2.continuousAt.comp
        (x := x) (continuous_apply 1).continuousAt).eventually_ne hf0).and
        (Filter.Eventually.and ((isOpen_ne.preimage (continuous_apply 1)).mem_nhds hr0)
          ((isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 2))).mem_nhds hs0)))
  have hf1 := hf2.differentiableAt (by decide)
  have hf'1 := (hf2.derivWithin (m := 1) (by norm_num)).differentiableAt (by decide)
  have hcp : ∀ a b c d, coordPartial (fun y ↦ metricChristoffel (sphMetric f)
      (sphInvMetric f) y a b c) d x =
      sphChristoffelDeriv f (deriv f) (deriv (deriv f)) x d a b c := fun a b c d ↦ by
    rw [coordPartial_eventuallyEq (hev.mono fun y ⟨h1, h2, h3, h4⟩ ↦
      metricChristoffel_sphMetric_eq h1 h2 h3 h4 a b c)]
    exact coordPartial_sphChristoffel hf1 hf'1 hf0 hr0 hs0 d a b c
  rw [metricRiemann_def, hcp rho ν sig μ, hcp rho μ sig ν]
  simp_rw [metricChristoffel_sphMetric_eq hf1 hf0 hr0 hs0]
  have hcs : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 :=
    eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq (x 2))
  fin_cases μ <;> fin_cases ν <;> (try contradiction) <;>
    (fin_cases rho <;> fin_cases sig <;>
      simp [sphChristoffel, sphChristoffelDeriv, sphRiemannUpper, Fin.sum_univ_four])
  all_goals field_simp [hf0, hr0, hs0]
  all_goals try rw [hcs]
  all_goals ring

private theorem sum4_diag_fin4 {M : Fin 4 → Fin 4 → ℝ} (hM : ∀ i j, i ≠ j → M i j = 0)
    (α β μ ν : Fin 4) (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ α', ∑ β', ∑ μ', ∑ ν', M α α' * M β β' * M μ μ' * M ν ν' * f α' β' μ' ν') =
      M α α * M β β * M μ μ * M ν ν * f α β μ ν := by
  rw [Finset.sum_eq_single α (fun a _ ha ↦ by simp [hM α a ha.symm]) (fun h ↦ by simp at h),
    Finset.sum_eq_single β (fun b _ hb ↦ by simp [hM β b hb.symm]) (fun h ↦ by simp at h),
    Finset.sum_eq_single μ (fun c _ hc ↦ by simp [hM μ c hc.symm]) (fun h ↦ by simp at h),
    Finset.sum_eq_single ν (fun d _ hd ↦ by simp [hM ν d hd.symm]) (fun h ↦ by simp at h)]

private theorem metricKretschmann_sphMetric_eq {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hf2 : ContDiffAt ℝ 2 f (x 1)) (hf0 : f (x 1) ≠ 0) (hr0 : x 1 ≠ 0)
    (hs0 : Real.sin (x 2) ≠ 0) :
    metricKretschmann (sphMetric f) (sphInvMetric f) x = (deriv (deriv f) (x 1)) ^ 2 +
      4 * (deriv f (x 1)) ^ 2 / (x 1) ^ 2 + 4 * (1 - f (x 1)) ^ 2 / (x 1) ^ 4 := by
  have hcoll : ∀ α β : Fin 4, (∑ μ, ∑ ν, ∑ α', ∑ β', ∑ μ', ∑ ν', sphInvMetric f x α α' *
        sphInvMetric f x β β' * sphInvMetric f x μ μ' * sphInvMetric f x ν ν' *
        metricRiemannLower (sphMetric f) (sphInvMetric f) x α β μ ν *
        metricRiemannLower (sphMetric f) (sphInvMetric f) x α' β' μ' ν') =
      sphInvMetric f x α α * sphInvMetric f x β β * ∑ μ, ∑ ν, sphInvMetric f x μ μ *
        sphInvMetric f x ν ν * (sphMetric f x α α *
          metricRiemann (sphMetric f) (sphInvMetric f) x α β μ ν) ^ 2 := fun α β ↦ by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    have h4 := sum4_diag_fin4 (M := sphInvMetric f x) (fun a b h ↦ sphInvMetric_ne h) α β μ ν
      (fun a b c d ↦ metricRiemannLower (sphMetric f) (sphInvMetric f) x α β μ ν *
        metricRiemannLower (sphMetric f) (sphInvMetric f) x a b c d)
    simp only [mul_assoc] at h4 ⊢
    rw [h4, metricRiemannLower_def,
      Finset.sum_eq_single α (fun r _ hr ↦ by simp [sphMetric_ne hr.symm])
        (fun h ↦ by simp at h)]
    ring
  have hlt : ∀ {α β μ ν : Fin 4}, μ < ν →
      metricRiemann (sphMetric f) (sphInvMetric f) x α β μ ν =
        sphRiemannUpper f (deriv f) (deriv (deriv f)) x α β μ ν :=
    fun h ↦ metricRiemann_sphMetric_lt hf2 hf0 hr0 hs0 h
  have hinner : ∀ α β : Fin 4, (∑ μ, ∑ ν, sphInvMetric f x μ μ * sphInvMetric f x ν ν *
        (sphMetric f x α α * metricRiemann (sphMetric f) (sphInvMetric f) x α β μ ν) ^ 2) =
      let T := fun μ ν ↦ sphInvMetric f x μ μ * sphInvMetric f x ν ν *
        (sphMetric f x α α * sphRiemannUpper f (deriv f) (deriv (deriv f)) x α β μ ν) ^ 2
      2 * (T 0 1 + T 0 2 + T 0 3 + T 1 2 + T 1 3 + T 2 3) := fun α β ↦ by
    simp only [Fin.sum_univ_four, metricRiemann_self, mul_zero, zero_pow two_ne_zero]
    rw [metricRiemann_swap (μ := 0) (ν := 1), metricRiemann_swap (μ := 0) (ν := 2),
      metricRiemann_swap (μ := 0) (ν := 3), metricRiemann_swap (μ := 1) (ν := 2),
      metricRiemann_swap (μ := 1) (ν := 3), metricRiemann_swap (μ := 2) (ν := 3),
      hlt (by decide : (0 : Fin 4) < 1), hlt (by decide : (0 : Fin 4) < 2),
      hlt (by decide : (0 : Fin 4) < 3), hlt (by decide : (1 : Fin 4) < 2),
      hlt (by decide : (1 : Fin 4) < 3), hlt (by decide : (2 : Fin 4) < 3)]; ring
  rw [metricKretschmann_def]; simp_rw [hcoll, hinner, Fin.sum_univ_four, sphMetric, sphInvMetric,
    sphRiemannUpper, Matrix.diagonal_apply_eq, Matrix.cons_val]
  simp only [Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self, and_true, ↓reduceIte,
    and_false, or_self, or_true, true_or]; field_simp [hf0, hr0, hs0]; ring

private theorem contDiffAt_rnLapse {M Q r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (rnLapse M Q) r :=
  (((contDiffAt_const (c := (1 : ℝ))).sub ((contDiffAt_const (c := 2 * M)).mul
    (contDiffAt_id.inv hr))).add ((contDiffAt_const (c := Q ^ 2)).mul
    ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 hr)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [rnLapse_def, div_eq_mul_inv])

/-- Exact Kretschmann curvature scalar of the Reissner–Nordström metric on `rnRegularDomain`. -/
theorem rnKretschmann_eq {M Q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ rnRegularDomain M Q) :
    metricKretschmann (rnMetric M Q) (rnInvMetric M Q) x =
      8 / (x 1) ^ 8 * (6 * M ^ 2 * (x 1) ^ 2 - 12 * M * Q ^ 2 * (x 1) + 7 * Q ^ 4) := by
  have hr := hx.1
  have hMeq : rnMetric M Q = sphMetric (rnLapse M Q) := funext fun y ↦ by rw [rnMetric_def]; rfl
  have hIeq : rnInvMetric M Q = sphInvMetric (rnLapse M Q) := funext fun y ↦ by
    rw [rnInvMetric_def]; rfl
  rw [hMeq, hIeq, metricKretschmann_sphMetric_eq (contDiffAt_rnLapse hr) hx.2.1 hr hx.2.2]
  have hd1 : deriv (rnLapse M Q) =ᶠ[𝓝 (x 1)] fun t ↦ 2 * M / t ^ 2 - 2 * Q ^ 2 / t ^ 3 := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht
    have h0 := (((hasDerivAt_const t (1 : ℝ)).add
      ((hasDerivAt_inv ht).const_mul (-(2 * M)))).add
      (((hasDerivAt_pow 2 t).fun_inv (pow_ne_zero 2 ht)).const_mul (Q ^ 2)))
    exact ((h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp [rnLapse_def, div_eq_mul_inv]; ring)).congr_deriv (by field_simp [ht]; ring)).deriv
  have hd2_val : deriv (deriv (rnLapse M Q)) (x 1) =
      -(4 * M / (x 1) ^ 3) + 6 * Q ^ 2 / (x 1) ^ 4 := by
    rw [hd1.deriv_eq]
    have h0 := (((hasDerivAt_pow 2 (x 1)).fun_inv (pow_ne_zero 2 hr)).const_mul (2 * M)).sub
      (((hasDerivAt_pow 3 (x 1)).fun_inv (pow_ne_zero 3 hr)).const_mul (2 * Q ^ 2))
    exact ((h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp [div_eq_mul_inv])).congr_deriv (by field_simp [hr]; ring)).deriv
  rw [hd1.eq_of_nhds, hd2_val, rnLapse_def]; field_simp [hr]; ring

/-- Exact Kretschmann curvature scalar of the extremal Reissner–Nordström metric (`Q = M`). -/
theorem ernKretschmann_eq {M : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ rnRegularDomain M M) :
    metricKretschmann (ernMetric M) (ernInvMetric M) x =
      8 * M ^ 2 / (x 1) ^ 8 * (7 * M ^ 2 - 12 * M * (x 1) + 6 * (x 1) ^ 2) := by
  have hMeq : ernMetric M = rnMetric M M := funext fun y ↦ ernMetric_def M y
  have hIeq : ernInvMetric M = rnInvMetric M M := funext fun y ↦ ernInvMetric_def M y
  rw [hMeq, hIeq, rnKretschmann_eq hx]; ring

/-- Counterexample showing the extremal Kretschmann formula fails for `M = 1, Q = 0`. -/
theorem rnKretschmann_ne_xxK_witness :
    let x := mkSpacetimePt 0 3 (Real.pi / 2) 0
    metricKretschmann (rnMetric 1 0) (rnInvMetric 1 0) x ≠
      8 * 1 ^ 2 / (x 1) ^ 8 * (7 * 1 ^ 2 - 12 * 1 * (x 1) + 6 * (x 1) ^ 2) := by
  intro x
  have hx : x ∈ rnRegularDomain 1 0 := by simp [x, rnLapse_def, Real.sin_pi_div_two]; norm_num
  rw [rnKretschmann_eq hx]; simp only [x, mkSpacetimePt_one]; norm_num

/-- Curvature singularity at `r = 0`: `ernKretschmann` diverges to `+∞` as `r → 0⁺`. -/
theorem tendsto_ernKretschmann_atTop {M : ℝ} (hM : M ≠ 0) (t : ℝ) {θ : ℝ}
    (hθ : Real.sin θ ≠ 0) (φ : ℝ) : Filter.Tendsto
      (fun r ↦ metricKretschmann (ernMetric M) (ernInvMetric M) (mkSpacetimePt t r θ φ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hev :
      (fun r ↦ metricKretschmann (ernMetric M) (ernInvMetric M) (mkSpacetimePt t r θ φ))
        =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun r ↦ 8 * M ^ 2 / r ^ 8 * (7 * M ^ 2 - 12 * M * r + 6 * r ^ 2) := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.mpr hM))] with r (hr0 : 0 < r) hrM
    have hrM' : r ≠ M := fun h ↦ by
      subst h; rw [abs_of_pos hr0] at hrM; exact lt_irrefl _ hrM
    exact ernKretschmann_eq (by simp [mkSpacetimePt_one, mkSpacetimePt_two, hr0.ne', hθ,
      (rnLapse_extremal_pos hr0.ne' hrM').ne'])
  have h0 : ContinuousAt (fun r : ℝ ↦ 7 * M ^ 2 - 12 * M * r + 6 * r ^ 2) 0 :=
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add
      (continuousAt_const.mul (continuousAt_id.pow 2))
  have hpoly : Filter.Tendsto (fun r : ℝ ↦ 7 * M ^ 2 - 12 * M * r + 6 * r ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (7 * M ^ 2)) := by
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hpow : Filter.Tendsto (fun r : ℝ ↦ r ^ 8) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := tendsto_nhdsWithin_iff.mpr
    ⟨((continuousAt_id.pow 8 : ContinuousAt (fun r : ℝ ↦ r ^ 8) 0).tendsto.mono_left
      nhdsWithin_le_nhds).mono_right (by simp),
      eventually_mem_nhdsWithin.mono fun _ hr ↦ pow_pos hr 8⟩
  have hquot : Filter.Tendsto (fun r : ℝ ↦ 8 * M ^ 2 / r ^ 8)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.comp hpow).const_mul_atTop (by positivity : 0 < 8 * M ^ 2)
  rw [Filter.tendsto_congr' hev]
  exact hquot.atTop_mul_pos (by positivity : 0 < 7 * M ^ 2) hpoly
end Curvature

end Papers.arxiv_2012_12452
