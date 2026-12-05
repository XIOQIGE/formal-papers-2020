module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "An Accurate Numerical Method and Algorithm for Constructing Solutions
of Chaotic Systems", arXiv:2011.10664 (v1), https://arxiv.org/abs/2011.10664 (DOI:
10.5890/JAND.2020.06.004; Journal of Applied Nonlinear Dynamics 9(2) (2020) 207-221). Original
paper copyright (c) 2020 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benettin's Gram–Schmidt Orthonormalization, Liouville's Formula, and Kaplan–Yorke Dimension

Formalization of the 3-dimensional Euclidean Gram–Schmidt orthonormalization procedure (Section 5,
Steps 6–10), QR volume and Hadamard log-norm identities, Liouville's Wronskian determinant-trace
formula for linear variational ODEs, the four initial perturbation frames of Table 4, and the
3-dimensional Kaplan–Yorke Lyapunov dimension (Tables 5–6) from Pchelintsev's paper
`arXiv:2011.10664v1`.

## Main declarations

- `Papers.«arxiv-2011.10664».vec3`, `Papers.«arxiv-2011.10664».frameMatrix`: 3D Euclidean vector
  constructor and
  column-frame matrix helper `frameMatrix`.
- `Papers.«arxiv-2011.10664».gsOrth1`, `Papers.«arxiv-2011.10664».gsUnit1`,
  `Papers.«arxiv-2011.10664».gsCoeffA`,
  `Papers.«arxiv-2011.10664».gsOrth2`, `Papers.«arxiv-2011.10664».gsUnit2`,
  `Papers.«arxiv-2011.10664».gsCoeffB`,
  `Papers.«arxiv-2011.10664».gsCoeffC`, `Papers.«arxiv-2011.10664».gsOrth3`,
  `Papers.«arxiv-2011.10664».gsUnit3`,
  `Papers.«arxiv-2011.10664».gsOrthFrame`, `Papers.«arxiv-2011.10664».gsUnitFrame`,
  `Papers.«arxiv-2011.10664».gsOrthLogStretch`, `Papers.«arxiv-2011.10664».rawLogStretch`,
  `Papers.«arxiv-2011.10664».gsUpperTri`: explicit 3D Benettin Gram–Schmidt steps, upper-triangular
  QR
  factor, and log-stretching accumulators.
- `Papers.«arxiv-2011.10664».gsOrthFrame_eq_gramSchmidt`,
  `Papers.«arxiv-2011.10664».gsUnitFrame_eq_gramSchmidtNormed`,
  `Papers.«arxiv-2011.10664».frameMatrix_eq_gsUnitFrame_mul_gsUpperTri`,
  `Papers.«arxiv-2011.10664».abs_det_frameMatrix_eq_prod_norm_gsOrth`,
  `Papers.«arxiv-2011.10664».sum_gsOrthLogStretch_eq_log_abs_det`,
  `Papers.«arxiv-2011.10664».sum_log_norm_gsOrth_eq_log_abs_det`,
  `Papers.«arxiv-2011.10664».abs_det_frameMatrix_lt_prod_norm_iff`,
  `Papers.«arxiv-2011.10664».sum_gsOrthLogStretch_lt_sum_rawLogStretch_iff`: equivalence with
  Mathlib's
  Gram–Schmidt process, QR determinant/log-volume identities, and the strict Hadamard gap.
- `Papers.«arxiv-2011.10664».hasDerivWithinAt_det_of_linearODE`,
  `Papers.«arxiv-2011.10664».hasDerivAt_det_of_linearODE`,
  `Papers.«arxiv-2011.10664».det_eq_exp_integral_trace_mul_det`,
  `Papers.«arxiv-2011.10664».det_eq_exp_integral_trace_mul_det_of_hasDerivAt`,
  `Papers.«arxiv-2011.10664».det_ne_zero_of_linearODE`,
  `Papers.«arxiv-2011.10664».linearIndependent_of_linearODE`,
  `Papers.«arxiv-2011.10664».linearIndependent_of_euclideanLinODE`,
  `Papers.«arxiv-2011.10664».abs_det_eq_exp_integral_trace_mul_abs_det_of_linearODE`,
  `Papers.«arxiv-2011.10664».log_abs_det_eq_integral_trace_add_of_linearODE`,
  `Papers.«arxiv-2011.10664».log_abs_det_eq_integral_trace_of_abs_det_one`: Jacobi's determinant
  derivative identity and Liouville's integral formula for linear variational systems.
- `Papers.«arxiv-2011.10664».table4GroupI`, `Papers.«arxiv-2011.10664».table4GroupII`,
  `Papers.«arxiv-2011.10664».table4GroupIII`, `Papers.«arxiv-2011.10664».table4GroupIV`: the four
  Table 4 initial
  perturbation frames, their exact frame determinants, linear independence, and strict Hadamard
  log-stretching gap for Group I.
- `Papers.«arxiv-2011.10664».kaplanYorkeDim3`,
  `Papers.«arxiv-2011.10664».kaplanYorkeDim3_table5_groupI`,
  `Papers.«arxiv-2011.10664».kaplanYorkeDim3_table6_groupI`: 3D Kaplan–Yorke dimension formula and
  numerical consistency checks.

## Source correspondence

- Section 5, Steps 5–10 & 14 (Step 5): `gsOrth1`–`gsUnit3`, `gsOrthFrame`,
  `gsUnitFrame`, `gsOrthLogStretch`, `rawLogStretch`, and the strict Hadamard log-stretch gap.
- Table 4: `table4GroupI`–`table4GroupIV`.
- Tables 5–6: `kaplanYorkeDim3`, `kaplanYorkeDim3_table5_groupI`,
  `kaplanYorkeDim3_table6_groupI`.

## Formalization notes

- In Section 5, Step 5, the displayed update accumulates raw logarithms
  `\ln \lvert Z^{(k)}_{(m)} \rvert` before orthogonalization rather than the post-projection
  norms `\ln \lVert \mathrm{gsOrth}_m(Z^{(k)}) \rVert`, creating a strict Hadamard overestimate
  whenever the frame is non-orthogonal (`sum_gsOrthLogStretch_lt_sum_rawLogStretch_iff`,
  witnessed on `table4GroupI`). See `README.md ## Formalization Notes`.
-/

@[expose] public section

namespace Papers.arxiv_2011_10664

open Matrix Finset

section EuclideanHelpers

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from its three Cartesian coordinates. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Unfolding identity for `vec3`. -/
theorem vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] :=
  rfl

@[simp, grind =]
theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x :=
  rfl

@[simp, grind =]
theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y :=
  rfl

@[simp, grind =]
theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z :=
  rfl

/-- Explicit Euclidean inner product of two `vec3` vectors. -/
theorem inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

/-- Explicit squared Euclidean norm of a `vec3` vector. -/
theorem norm_sq_vec3 (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, vec3_apply_zero,
    vec3_apply_one, vec3_apply_two]

/-- Explicit Euclidean norm of a `vec3` vector. -/
theorem norm_vec3 (x y z : ℝ) : ‖vec3 x y z‖ = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two]

/-- Every vector in `EuclideanSpace ℝ (Fin 3)` equals `vec3 (v 0) (v 1) (v 2)`. -/
theorem eq_vec3 (v : EuclideanSpace ℝ (Fin 3)) : v = vec3 (v 0) (v 1) (v 2) := by
  ext i
  fin_cases i <;> rfl

/-- Column matrix whose `m`-th column is the `m`-th vector `Z m` of a `d`-frame in
`EuclideanSpace ℝ (Fin d)`. -/
def frameMatrix {d : ℕ} (Z : Fin d → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i m ↦ (Z m).ofLp i

/-- Unfolding identity for `frameMatrix`. -/
theorem frameMatrix_def {d : ℕ} (Z : Fin d → EuclideanSpace ℝ (Fin d)) :
    frameMatrix Z = Matrix.of fun i m ↦ (Z m).ofLp i :=
  rfl

@[simp, grind =]
theorem frameMatrix_apply {d : ℕ} (Z : Fin d → EuclideanSpace ℝ (Fin d)) (i m : Fin d) :
    frameMatrix Z i m = Z m i :=
  rfl

/-- Entries of `(frameMatrix Z)ᵀ * frameMatrix Z` are the pairwise inner products of the frame
vectors. -/
theorem transpose_frameMatrix_mul_frameMatrix {d : ℕ}
    (Z : Fin d → EuclideanSpace ℝ (Fin d)) (m k : Fin d) :
    ((frameMatrix Z)ᵀ * frameMatrix Z) m k = inner ℝ (Z m) (Z k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, frameMatrix_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mul_comm _ _

/-- A frame `Z` in `EuclideanSpace ℝ (Fin d)` is linearly independent if and only if the
determinant of `frameMatrix Z` is nonzero. -/
theorem det_frameMatrix_ne_zero_iff_linearIndependent {d : ℕ}
    (Z : Fin d → EuclideanSpace ℝ (Fin d)) :
    (frameMatrix Z).det ≠ 0 ↔ LinearIndependent ℝ Z := by
  have hcol : (frameMatrix Z).col = (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) ∘ Z := rfl
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit (A := frameMatrix Z), hcol]
  exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.linearIndependent_iff
    (LinearEquiv.ker (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)))

/-- Explicit determinant expansion of `frameMatrix Z` for 3-dimensional frames. -/
theorem det_frameMatrix_fin_three (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (frameMatrix Z).det =
      Z 0 0 * Z 1 1 * Z 2 2 - Z 0 0 * Z 2 1 * Z 1 2
      - Z 1 0 * Z 0 1 * Z 2 2 + Z 1 0 * Z 2 1 * Z 0 2
      + Z 2 0 * Z 0 1 * Z 1 2 - Z 2 0 * Z 1 1 * Z 0 2 := by
  rw [Matrix.det_fin_three]
  simp only [frameMatrix_apply]

end EuclideanHelpers

section GramSchmidt3D

/-- First orthogonalized Benettin vector (Step 6 before normalization): `Z 0`. -/
noncomputable def gsOrth1 (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Z 0

/-- Unfolding identity for `gsOrth1`. -/
theorem gsOrth1_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : gsOrth1 Z = Z 0 :=
  rfl

/-- First unit Benettin vector (Step 6): `Z 0 / ‖Z 0‖`. -/
noncomputable def gsUnit1 (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖gsOrth1 Z‖⁻¹ • gsOrth1 Z

/-- Unfolding identity for `gsUnit1`. -/
theorem gsUnit1_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUnit1 Z = ‖gsOrth1 Z‖⁻¹ • gsOrth1 Z :=
  rfl

/-- Projection coefficient `a` of `Z 1` onto `gsUnit1 Z` (Step 7). -/
noncomputable def gsCoeffA (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ (Z 1) (gsUnit1 Z)

/-- Unfolding identity for `gsCoeffA`. -/
theorem gsCoeffA_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsCoeffA Z = inner ℝ (Z 1) (gsUnit1 Z) :=
  rfl

/-- Second orthogonalized Benettin vector (Step 7): `Z 1 - gsCoeffA Z • gsUnit1 Z`. -/
noncomputable def gsOrth2 (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Z 1 - gsCoeffA Z • gsUnit1 Z

/-- Unfolding identity for `gsOrth2`. -/
theorem gsOrth2_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsOrth2 Z = Z 1 - gsCoeffA Z • gsUnit1 Z :=
  rfl

/-- Second unit Benettin vector (Step 8): `gsOrth2 Z / ‖gsOrth2 Z‖`. -/
noncomputable def gsUnit2 (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖gsOrth2 Z‖⁻¹ • gsOrth2 Z

/-- Unfolding identity for `gsUnit2`. -/
theorem gsUnit2_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUnit2 Z = ‖gsOrth2 Z‖⁻¹ • gsOrth2 Z :=
  rfl

/-- Projection coefficient `b` of `Z 2` onto `gsUnit1 Z` (Step 9). -/
noncomputable def gsCoeffB (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ (Z 2) (gsUnit1 Z)

/-- Unfolding identity for `gsCoeffB`. -/
theorem gsCoeffB_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsCoeffB Z = inner ℝ (Z 2) (gsUnit1 Z) :=
  rfl

/-- Projection coefficient `c` of `Z 2` onto `gsUnit2 Z` (Step 9). -/
noncomputable def gsCoeffC (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ (Z 2) (gsUnit2 Z)

/-- Unfolding identity for `gsCoeffC`. -/
theorem gsCoeffC_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsCoeffC Z = inner ℝ (Z 2) (gsUnit2 Z) :=
  rfl

/-- Third orthogonalized Benettin vector (Step 9):
`Z 2 - gsCoeffB Z • gsUnit1 Z - gsCoeffC Z • gsUnit2 Z`. -/
noncomputable def gsOrth3 (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Z 2 - gsCoeffB Z • gsUnit1 Z - gsCoeffC Z • gsUnit2 Z

/-- Unfolding identity for `gsOrth3`. -/
theorem gsOrth3_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsOrth3 Z = Z 2 - gsCoeffB Z • gsUnit1 Z - gsCoeffC Z • gsUnit2 Z :=
  rfl

/-- Third unit Benettin vector (Step 10): `gsOrth3 Z / ‖gsOrth3 Z‖`. -/
noncomputable def gsUnit3 (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖gsOrth3 Z‖⁻¹ • gsOrth3 Z

/-- Unfolding identity for `gsUnit3`. -/
theorem gsUnit3_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUnit3 Z = ‖gsOrth3 Z‖⁻¹ • gsOrth3 Z :=
  rfl

/-- The orthogonalized (unnormalized) 3-frame `![gsOrth1 Z, gsOrth2 Z, gsOrth3 Z]`. -/
noncomputable def gsOrthFrame (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![gsOrth1 Z, gsOrth2 Z, gsOrth3 Z]

/-- Unfolding identity for `gsOrthFrame`. -/
theorem gsOrthFrame_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsOrthFrame Z = ![gsOrth1 Z, gsOrth2 Z, gsOrth3 Z] :=
  rfl

@[simp, grind =]
theorem gsOrthFrame_zero (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsOrthFrame Z 0 = gsOrth1 Z :=
  rfl

@[simp, grind =]
theorem gsOrthFrame_one (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsOrthFrame Z 1 = gsOrth2 Z :=
  rfl

@[simp, grind =]
theorem gsOrthFrame_two (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsOrthFrame Z 2 = gsOrth3 Z :=
  rfl

/-- The orthonormalized 3-frame `![gsUnit1 Z, gsUnit2 Z, gsUnit3 Z]`. -/
noncomputable def gsUnitFrame (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![gsUnit1 Z, gsUnit2 Z, gsUnit3 Z]

/-- Unfolding identity for `gsUnitFrame`. -/
theorem gsUnitFrame_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUnitFrame Z = ![gsUnit1 Z, gsUnit2 Z, gsUnit3 Z] :=
  rfl

@[simp, grind =]
theorem gsUnitFrame_zero (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUnitFrame Z 0 = gsUnit1 Z :=
  rfl

@[simp, grind =]
theorem gsUnitFrame_one (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUnitFrame Z 1 = gsUnit2 Z :=
  rfl

@[simp, grind =]
theorem gsUnitFrame_two (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUnitFrame Z 2 = gsUnit3 Z :=
  rfl

/-- Logarithmic stretching of the orthogonalized Gram–Schmidt vectors. -/
noncomputable def gsOrthLogStretch (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  fun m ↦ Real.log ‖gsOrthFrame Z m‖

/-- Unfolding identity for `gsOrthLogStretch`. -/
theorem gsOrthLogStretch_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsOrthLogStretch Z = fun m ↦ Real.log ‖gsOrthFrame Z m‖ :=
  rfl

@[simp, grind =]
theorem gsOrthLogStretch_apply (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) (m : Fin 3) :
    gsOrthLogStretch Z m = Real.log ‖gsOrthFrame Z m‖ :=
  rfl

/-- Logarithmic stretching of the raw (pre-Gram–Schmidt) frame vectors. -/
noncomputable def rawLogStretch (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  fun m ↦ Real.log ‖Z m‖

/-- Unfolding identity for `rawLogStretch`. -/
theorem rawLogStretch_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    rawLogStretch Z = fun m ↦ Real.log ‖Z m‖ :=
  rfl

@[simp, grind =]
theorem rawLogStretch_apply (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) (m : Fin 3) :
    rawLogStretch Z m = Real.log ‖Z m‖ :=
  rfl

/-- Upper-triangular QR factor `R` satisfying `frameMatrix Z = frameMatrix (gsUnitFrame Z) * R`. -/
noncomputable def gsUpperTri (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ‖gsOrth1 Z‖
    | 0, 1 => gsCoeffA Z
    | 0, 2 => gsCoeffB Z
    | 1, 1 => ‖gsOrth2 Z‖
    | 1, 2 => gsCoeffC Z
    | 2, 2 => ‖gsOrth3 Z‖
    | _, _ => 0

/-- Unfolding identity for `gsUpperTri`. -/
theorem gsUpperTri_def (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUpperTri Z = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => ‖gsOrth1 Z‖
      | 0, 1 => gsCoeffA Z
      | 0, 2 => gsCoeffB Z
      | 1, 1 => ‖gsOrth2 Z‖
      | 1, 2 => gsCoeffC Z
      | 2, 2 => ‖gsOrth3 Z‖
      | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem gsUpperTri_zero_one (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUpperTri Z 0 1 = gsCoeffA Z :=
  rfl

@[simp, grind =]
theorem gsUpperTri_zero_two (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUpperTri Z 0 2 = gsCoeffB Z :=
  rfl

@[simp, grind =]
theorem gsUpperTri_one_two (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUpperTri Z 1 2 = gsCoeffC Z :=
  rfl

private lemma smul_inv_norm_eq_starProjection (v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ w (‖v‖⁻¹ • v) • (‖v‖⁻¹ • v) = (ℝ ∙ v).starProjection w := by
  rw [Submodule.starProjection_singleton, real_inner_comm w v, inner_smul_right, smul_smul]
  congr 1
  simp only [RCLike.ofReal_real_eq_id, id_eq, div_eq_mul_inv, sq, mul_inv]
  ring

/-- The explicit 3-step orthogonalization `gsOrthFrame Z` agrees with Mathlib's
`InnerProductSpace.gramSchmidt ℝ Z`. -/
theorem gsOrthFrame_eq_gramSchmidt (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsOrthFrame Z = InnerProductSpace.gramSchmidt ℝ Z := by
  have h0 : gsOrth1 Z = InnerProductSpace.gramSchmidt ℝ Z 0 := by
    change Z 0 = InnerProductSpace.gramSchmidt ℝ Z (⊥ : Fin 3)
    rw [InnerProductSpace.gramSchmidt_bot]
    rfl
  have h1 : gsOrth2 Z = InnerProductSpace.gramSchmidt ℝ Z 1 := by
    have hIio1 : Finset.Iio (1 : Fin 3) = {0} := by decide
    rw [InnerProductSpace.gramSchmidt_def, hIio1, Finset.sum_singleton, ← h0]
    simp only [gsOrth2, gsCoeffA, gsUnit1, smul_inv_norm_eq_starProjection]
  have h2 : gsOrth3 Z = InnerProductSpace.gramSchmidt ℝ Z 2 := by
    have hIio2 : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    rw [InnerProductSpace.gramSchmidt_def, hIio2, Finset.sum_pair h01, ← h0, ← h1]
    simp only [gsOrth3, gsCoeffB, gsCoeffC, gsUnit1, gsUnit2, smul_inv_norm_eq_starProjection,
      sub_sub]
  funext m
  fin_cases m
  · exact h0
  · exact h1
  · exact h2

/-- The explicit 3-step orthonormalization `gsUnitFrame Z` agrees with Mathlib's
`InnerProductSpace.gramSchmidtNormed ℝ Z`. -/
theorem gsUnitFrame_eq_gramSchmidtNormed (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    gsUnitFrame Z = InnerProductSpace.gramSchmidtNormed ℝ Z := by
  have hgs := gsOrthFrame_eq_gramSchmidt Z
  funext m
  rw [InnerProductSpace.gramSchmidtNormed]
  fin_cases m
  · dsimp [gsUnitFrame, gsUnit1]; rw [← gsOrthFrame_zero Z, hgs]
  · dsimp [gsUnitFrame, gsUnit2]; rw [← gsOrthFrame_one Z, hgs]
  · dsimp [gsUnitFrame, gsUnit3]; rw [← gsOrthFrame_two Z, hgs]

/-- For a linearly independent 3-frame, every orthogonalized vector `gsOrthFrame Z m` has strictly
positive Euclidean norm. -/
theorem norm_gsOrth_pos {Z : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hZ : LinearIndependent ℝ Z) (m : Fin 3) : 0 < ‖gsOrthFrame Z m‖ := by
  rw [gsOrthFrame_eq_gramSchmidt]
  exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero m hZ)

/-- For a linearly independent 3-frame, `gsUnitFrame Z` is an orthonormal family. -/
theorem orthonormal_gsUnitFrame {Z : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hZ : LinearIndependent ℝ Z) : Orthonormal ℝ (gsUnitFrame Z) := by
  rw [gsUnitFrame_eq_gramSchmidtNormed]
  exact InnerProductSpace.gramSchmidtNormed_orthonormal hZ

private lemma orthonormal_gsUnitFrame_of_ne_zero (Z : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (h1 : gsOrth1 Z ≠ 0) (h2 : gsOrth2 Z ≠ 0) (h3 : gsOrth3 Z ≠ 0) :
    Orthonormal ℝ (gsUnitFrame Z) := by
  have hne : ∀ m : Fin 3, gsOrthFrame Z m ≠ 0 := fun m ↦ by
    fin_cases m <;> assumption
  have horth : Pairwise fun a b : Fin 3 ↦ inner ℝ (gsOrthFrame Z a) (gsOrthFrame Z b) = 0 := by
    rw [gsOrthFrame_eq_gramSchmidt]
    exact InnerProductSpace.gramSchmidt_pairwise_orthogonal ℝ Z
  refine ⟨fun m ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have hm : gsUnitFrame Z m = ‖gsOrthFrame Z m‖⁻¹ • gsOrthFrame Z m := by
      fin_cases m <;> rfl
    rw [hm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne m))]
  · have ha : gsUnitFrame Z a = ‖gsOrthFrame Z a‖⁻¹ • gsOrthFrame Z a := by
      fin_cases a <;> rfl
    have hb : gsUnitFrame Z b = ‖gsOrthFrame Z b‖⁻¹ • gsOrthFrame Z b := by
      fin_cases b <;> rfl
    dsimp only
    rw [ha, hb, inner_smul_left, inner_smul_right, horth hab, mul_zero, mul_zero]

private lemma abs_det_frameMatrix_of_orthonormal {U : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hU : Orthonormal ℝ U) : |(frameMatrix U).det| = 1 := by
  have hmul : (frameMatrix U)ᵀ * frameMatrix U = 1 := by
    ext m k
    rw [transpose_frameMatrix_mul_frameMatrix, orthonormal_iff_ite.mp hU m k, Matrix.one_apply]
  have hdet_sq : (frameMatrix U).det ^ 2 = 1 := by
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
    exact hdet
  rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]

/-- The column matrix of the orthonormalized frame `gsUnitFrame Z` has determinant `±1` when `Z`
is linearly independent. -/
theorem abs_det_frameMatrix_gsUnitFrame {Z : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hZ : LinearIndependent ℝ Z) : |(frameMatrix (gsUnitFrame Z)).det| = 1 :=
  abs_det_frameMatrix_of_orthonormal (orthonormal_gsUnitFrame hZ)

/-- `gsUpperTri Z` is upper triangular. -/
theorem gsUpperTri_isUpperTriangular (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (gsUpperTri Z).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [gsUpperTri]

/-- The diagonal entries of `gsUpperTri Z` are the norms `‖gsOrthFrame Z m‖`. -/
@[simp, grind =]
theorem gsUpperTri_diag (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) (m : Fin 3) :
    gsUpperTri Z m m = ‖gsOrthFrame Z m‖ := by
  fin_cases m <;> rfl

/-- Exact determinant of `gsUpperTri Z`. -/
theorem det_gsUpperTri (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (gsUpperTri Z).det = ‖gsOrth1 Z‖ * ‖gsOrth2 Z‖ * ‖gsOrth3 Z‖ := by
  rw [Matrix.det_of_isUpperTriangular (gsUpperTri_isUpperTriangular Z)]
  simp [Fin.prod_univ_three, gsUpperTri, mul_assoc]

private lemma norm_smul_inv_smul_self (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ • (‖v‖⁻¹ • v) = v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- Upper-triangular QR decomposition:
`frameMatrix Z = frameMatrix (gsUnitFrame Z) * gsUpperTri Z`. -/
theorem frameMatrix_eq_gsUnitFrame_mul_gsUpperTri (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    frameMatrix Z = frameMatrix (gsUnitFrame Z) * gsUpperTri Z := by
  ext i m
  have h0 : Z 0 = ‖gsOrth1 Z‖ • gsUnit1 Z := (norm_smul_inv_smul_self (gsOrth1 Z)).symm
  have h1 : Z 1 = gsCoeffA Z • gsUnit1 Z + ‖gsOrth2 Z‖ • gsUnit2 Z := by
    rw [gsUnit2, norm_smul_inv_smul_self, gsOrth2, add_sub_cancel]
  have h2 : Z 2 = gsCoeffB Z • gsUnit1 Z + gsCoeffC Z • gsUnit2 Z + ‖gsOrth3 Z‖ • gsUnit3 Z := by
    rw [gsUnit3, norm_smul_inv_smul_self, gsOrth3]
    abel
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases m
  · have h0i := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h0
    simpa [frameMatrix_apply, gsUpperTri, gsUnitFrame_zero, gsUnitFrame_one, gsUnitFrame_two,
      mul_comm] using h0i
  · have h1i := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h1
    simpa [frameMatrix_apply, gsUpperTri, gsUnitFrame_zero, gsUnitFrame_one, gsUnitFrame_two,
      mul_comm] using h1i
  · have h2i := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h2
    simpa [frameMatrix_apply, gsUpperTri, gsUnitFrame_zero, gsUnitFrame_one, gsUnitFrame_two,
      mul_comm] using h2i

/-- Exact QR volume / determinant identity: the absolute frame determinant equals the product of
the orthogonalized Benettin vector norms. -/
theorem abs_det_frameMatrix_eq_prod_norm_gsOrth (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    |(frameMatrix Z).det| = ‖gsOrth1 Z‖ * ‖gsOrth2 Z‖ * ‖gsOrth3 Z‖ := by
  by_cases hZ : LinearIndependent ℝ Z
  · rw [frameMatrix_eq_gsUnitFrame_mul_gsUpperTri, Matrix.det_mul, abs_mul,
      abs_det_frameMatrix_gsUnitFrame hZ, one_mul, det_gsUpperTri,
      abs_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
  · have hdet : (frameMatrix Z).det = 0 := by
      by_contra hne
      exact hZ ((det_frameMatrix_ne_zero_iff_linearIndependent Z).mp hne)
    rw [hdet, abs_zero]
    symm
    by_contra hprod
    have h1 : gsOrth1 Z ≠ 0 := fun h ↦ hprod (by simp [h])
    have h2 : gsOrth2 Z ≠ 0 := fun h ↦ hprod (by simp [h])
    have h3 : gsOrth3 Z ≠ 0 := fun h ↦ hprod (by simp [h])
    have horth := orthonormal_gsUnitFrame_of_ne_zero Z h1 h2 h3
    have hqr := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ |M.det|)
      (frameMatrix_eq_gsUnitFrame_mul_gsUpperTri Z)
    rw [Matrix.det_mul, abs_mul, abs_det_frameMatrix_of_orthonormal horth, one_mul,
      det_gsUpperTri,
      abs_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)),
      hdet, abs_zero] at hqr
    exact hprod hqr.symm

/-- Log-volume sum identity: for a nonsingular 3-frame (`(frameMatrix Z).det ≠ 0`), the sum of
the orthogonalized Gram–Schmidt log-stretches equals `Real.log |(frameMatrix Z).det|`. -/
theorem sum_gsOrthLogStretch_eq_log_abs_det {Z : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hZ : (frameMatrix Z).det ≠ 0) :
    ∑ m : Fin 3, gsOrthLogStretch Z m = Real.log |(frameMatrix Z).det| := by
  have hli : LinearIndependent ℝ Z :=
    (det_frameMatrix_ne_zero_iff_linearIndependent Z).mp hZ
  have h1 : ‖gsOrth1 Z‖ ≠ 0 := (norm_gsOrth_pos hli 0).ne'
  have h2 : ‖gsOrth2 Z‖ ≠ 0 := (norm_gsOrth_pos hli 1).ne'
  have h3 : ‖gsOrth3 Z‖ ≠ 0 := (norm_gsOrth_pos hli 2).ne'
  rw [Fin.sum_univ_three, gsOrthLogStretch_apply, gsOrthLogStretch_apply, gsOrthLogStretch_apply,
    gsOrthFrame_zero, gsOrthFrame_one, gsOrthFrame_two,
    abs_det_frameMatrix_eq_prod_norm_gsOrth,
    Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2]

/-- Expanded log-volume sum identity in terms of `Real.log ‖gsOrthFrame Z m‖`. -/
theorem sum_log_norm_gsOrth_eq_log_abs_det {Z : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hZ : (frameMatrix Z).det ≠ 0) :
    ∑ m : Fin 3, Real.log ‖gsOrthFrame Z m‖ = Real.log |(frameMatrix Z).det| :=
  sum_gsOrthLogStretch_eq_log_abs_det hZ

private lemma inner_gsOrth_eq_zero (Z : Fin 3 → EuclideanSpace ℝ (Fin 3))
    {a b : Fin 3} (hab : a ≠ b) :
    inner ℝ (gsOrthFrame Z a) (gsOrthFrame Z b) = 0 := by
  rw [gsOrthFrame_eq_gramSchmidt]
  exact InnerProductSpace.gramSchmidt_orthogonal ℝ Z hab

private lemma gsUnit_norm_sq_or_zero (v : EuclideanSpace ℝ (Fin 3)) :
    (v = 0 ∧ ‖v‖⁻¹ • v = 0) ∨ ‖‖v‖⁻¹ • v‖ ^ 2 = 1 := by
  by_cases hv : v = 0
  · exact Or.inl ⟨hv, by simp [hv]⟩
  · right
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_pow]

/-- Pythagorean identity for the second Benettin Gram–Schmidt step:
`‖gsOrth2 Z‖ ^ 2 + (gsCoeffA Z) ^ 2 = ‖Z 1‖ ^ 2`. -/
theorem gsOrth2_norm_sq_add_gsCoeffA_sq (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    ‖gsOrth2 Z‖ ^ 2 + (gsCoeffA Z) ^ 2 = ‖Z 1‖ ^ 2 := by
  rcases gsUnit_norm_sq_or_zero (gsOrth1 Z) with ⟨h0, hu⟩ | hu
  · simp [gsOrth2, gsCoeffA, gsUnit1, hu]
  · have ha1 : inner ℝ (gsUnit1 Z) (Z 1) = gsCoeffA Z := real_inner_comm _ _
    have ha2 : inner ℝ (Z 1) (gsUnit1 Z) = gsCoeffA Z := rfl
    have hu1 : inner ℝ (gsUnit1 Z) (gsUnit1 Z) = 1 := by
      rw [gsUnit1, real_inner_self_eq_norm_sq]
      exact hu
    simp only [← real_inner_self_eq_norm_sq]
    rw [gsOrth2]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [ha1, ha2, hu1]
    ring

/-- Pythagorean identity for the third Benettin Gram–Schmidt step:
`‖gsOrth3 Z‖ ^ 2 + (gsCoeffB Z) ^ 2 + (gsCoeffC Z) ^ 2 = ‖Z 2‖ ^ 2`. -/
theorem gsOrth3_norm_sq_add_gsCoeffB_sq_add_gsCoeffC_sq (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    ‖gsOrth3 Z‖ ^ 2 + (gsCoeffB Z) ^ 2 + (gsCoeffC Z) ^ 2 = ‖Z 2‖ ^ 2 := by
  have hu12 : inner ℝ (gsUnit1 Z) (gsUnit2 Z) = 0 := by
    have h12 : inner ℝ (gsOrthFrame Z 0) (gsOrthFrame Z 1) = 0 :=
      inner_gsOrth_eq_zero Z (by decide)
    rw [gsOrthFrame_zero, gsOrthFrame_one] at h12
    rw [gsUnit1, gsUnit2, inner_smul_left, inner_smul_right, h12, mul_zero, mul_zero]
  have hu21 : inner ℝ (gsUnit2 Z) (gsUnit1 Z) = 0 := by
    rw [real_inner_comm]
    exact hu12
  have hb1 : inner ℝ (gsUnit1 Z) (Z 2) = gsCoeffB Z := real_inner_comm _ _
  have hb2 : inner ℝ (Z 2) (gsUnit1 Z) = gsCoeffB Z := rfl
  have hc1 : inner ℝ (gsUnit2 Z) (Z 2) = gsCoeffC Z := real_inner_comm _ _
  have hc2 : inner ℝ (Z 2) (gsUnit2 Z) = gsCoeffC Z := rfl
  simp only [← real_inner_self_eq_norm_sq]
  rw [gsOrth3]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
  rw [hb1, hb2, hc1, hc2, hu12, hu21]
  rcases gsUnit_norm_sq_or_zero (gsOrth1 Z) with ⟨_, hu1⟩ | hu1
  · change gsUnit1 Z = 0 at hu1
    have hb0 : gsCoeffB Z = 0 := by simp [gsCoeffB, hu1]
    rcases gsUnit_norm_sq_or_zero (gsOrth2 Z) with ⟨_, hu2⟩ | hu2
    · change gsUnit2 Z = 0 at hu2
      have hc0 : gsCoeffC Z = 0 := by simp [gsCoeffC, hu2]
      simp [hu1, hu2, hb0, hc0]
    · have hu2' : inner ℝ (gsUnit2 Z) (gsUnit2 Z) = 1 := by
        rw [gsUnit2, real_inner_self_eq_norm_sq]
        exact hu2
      rw [hu1, hb0, hu2']
      simp only [inner_zero_right]
      ring
  · have hu1' : inner ℝ (gsUnit1 Z) (gsUnit1 Z) = 1 := by
      rw [gsUnit1, real_inner_self_eq_norm_sq]
      exact hu1
    rcases gsUnit_norm_sq_or_zero (gsOrth2 Z) with ⟨_, hu2⟩ | hu2
    · change gsUnit2 Z = 0 at hu2
      have hc0 : gsCoeffC Z = 0 := by simp [gsCoeffC, hu2]
      rw [hu1', hu2, hc0]
      simp only [inner_zero_right]
      ring
    · have hu2' : inner ℝ (gsUnit2 Z) (gsUnit2 Z) = 1 := by
        rw [gsUnit2, real_inner_self_eq_norm_sq]
        exact hu2
      rw [hu1', hu2']
      ring

private lemma norm_gsOrth2_le (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    ‖gsOrth2 Z‖ ≤ ‖Z 1‖ := by
  have hsq : ‖gsOrth2 Z‖ ^ 2 ≤ ‖Z 1‖ ^ 2 := by
    linarith [gsOrth2_norm_sq_add_gsCoeffA_sq Z, sq_nonneg (gsCoeffA Z)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_gsOrth3_le (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    ‖gsOrth3 Z‖ ≤ ‖Z 2‖ := by
  have hsq : ‖gsOrth3 Z‖ ^ 2 ≤ ‖Z 2‖ ^ 2 := by
    linarith [gsOrth3_norm_sq_add_gsCoeffB_sq_add_gsCoeffC_sq Z,
      sq_nonneg (gsCoeffB Z), sq_nonneg (gsCoeffC Z)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Hadamard inequality for 3-frames: `|(frameMatrix Z).det| ≤ ‖Z 0‖ * ‖Z 1‖ * ‖Z 2‖`. -/
theorem abs_det_frameMatrix_le_prod_norm (Z : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    |(frameMatrix Z).det| ≤ ‖Z 0‖ * ‖Z 1‖ * ‖Z 2‖ := by
  rw [abs_det_frameMatrix_eq_prod_norm_gsOrth]
  have h1 : ‖gsOrth1 Z‖ = ‖Z 0‖ := rfl
  rw [h1]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_gsOrth2_le Z) (norm_nonneg _))
    (norm_gsOrth3_le Z) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma gsCoeffs_ne_zero_iff_inner_ne_zero {Z : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hZ : LinearIndependent ℝ Z) :
    (gsCoeffA Z ≠ 0 ∨ gsCoeffB Z ≠ 0 ∨ gsCoeffC Z ≠ 0) ↔
      (inner ℝ (Z 0) (Z 1) ≠ 0 ∨ inner ℝ (Z 0) (Z 2) ≠ 0 ∨ inner ℝ (Z 1) (Z 2) ≠ 0) := by
  have hz0 : ‖Z 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ.ne_zero 0)
  have hz1 : ‖Z 1‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ.ne_zero 1)
  have hA : gsCoeffA Z = 0 ↔ inner ℝ (Z 0) (Z 1) = 0 := by
    rw [gsCoeffA, gsUnit1, gsOrth1, inner_smul_right, real_inner_comm (Z 1) (Z 0)]
    simp [inv_eq_zero, hz0]
  have hB : gsCoeffB Z = 0 ↔ inner ℝ (Z 0) (Z 2) = 0 := by
    rw [gsCoeffB, gsUnit1, gsOrth1, inner_smul_right, real_inner_comm (Z 2) (Z 0)]
    simp [inv_eq_zero, hz0]
  have hC_of_A : gsCoeffA Z = 0 → (gsCoeffC Z = 0 ↔ inner ℝ (Z 1) (Z 2) = 0) := by
    intro hA0
    have h2 : gsOrth2 Z = Z 1 := by simp [gsOrth2, hA0]
    rw [gsCoeffC, gsUnit2, h2, inner_smul_right, real_inner_comm (Z 2) (Z 1)]
    simp [inv_eq_zero, hz1]
  constructor
  · intro h
    by_contra hall
    push Not at hall
    rcases hall with ⟨h01, h02, h12⟩
    have hA0 : gsCoeffA Z = 0 := hA.mpr h01
    have hB0 : gsCoeffB Z = 0 := hB.mpr h02
    have hC0 : gsCoeffC Z = 0 := (hC_of_A hA0).mpr h12
    rcases h with h1 | h2 | h3 <;> contradiction
  · intro h
    by_contra hall
    push Not at hall
    rcases hall with ⟨hA0, hB0, hC0⟩
    have h01 : inner ℝ (Z 0) (Z 1) = 0 := hA.mp hA0
    have h02 : inner ℝ (Z 0) (Z 2) = 0 := hB.mp hB0
    have h12 : inner ℝ (Z 1) (Z 2) = 0 := (hC_of_A hA0).mp hC0
    rcases h with h1 | h2 | h3 <;> contradiction

private lemma prod_norm_gsOrth_lt_iff {Z : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hZ : LinearIndependent ℝ Z) :
    ‖gsOrth1 Z‖ * ‖gsOrth2 Z‖ * ‖gsOrth3 Z‖ < ‖Z 0‖ * ‖Z 1‖ * ‖Z 2‖ ↔
      (inner ℝ (Z 0) (Z 1) ≠ 0 ∨ inner ℝ (Z 0) (Z 2) ≠ 0 ∨ inner ℝ (Z 1) (Z 2) ≠ 0) := by
  have hp0 : 0 < ‖Z 0‖ := norm_pos_iff.mpr (hZ.ne_zero 0)
  have hp1 : 0 < ‖Z 1‖ := norm_pos_iff.mpr (hZ.ne_zero 1)
  have hp2 : 0 < ‖Z 2‖ := norm_pos_iff.mpr (hZ.ne_zero 2)
  have hg1 : 0 < ‖gsOrth1 Z‖ := norm_gsOrth_pos hZ 0
  have hg2 : 0 < ‖gsOrth2 Z‖ := norm_gsOrth_pos hZ 1
  have hg3 : 0 < ‖gsOrth3 Z‖ := norm_gsOrth_pos hZ 2
  have hle2 : ‖gsOrth2 Z‖ ≤ ‖Z 1‖ := norm_gsOrth2_le Z
  have hle3 : ‖gsOrth3 Z‖ ≤ ‖Z 2‖ := norm_gsOrth3_le Z
  have heq2 : ‖gsOrth2 Z‖ = ‖Z 1‖ ↔ gsCoeffA Z = 0 := by
    rw [← sq_eq_sq₀ hg2.le hp1.le]
    have hpy := gsOrth2_norm_sq_add_gsCoeffA_sq Z
    constructor
    · intro h; exact sq_eq_zero_iff.mp (by linarith)
    · intro h; rw [h] at hpy; linarith
  have heq3 : ‖gsOrth3 Z‖ = ‖Z 2‖ ↔ gsCoeffB Z = 0 ∧ gsCoeffC Z = 0 := by
    rw [← sq_eq_sq₀ hg3.le hp2.le]
    have hpy := gsOrth3_norm_sq_add_gsCoeffB_sq_add_gsCoeffC_sq Z
    constructor
    · intro h
      have hsum : gsCoeffB Z ^ 2 + gsCoeffC Z ^ 2 = 0 := by linarith
      have hb0 : gsCoeffB Z ^ 2 = 0 := by nlinarith [sq_nonneg (gsCoeffC Z)]
      have hc0 : gsCoeffC Z ^ 2 = 0 := by nlinarith [sq_nonneg (gsCoeffB Z)]
      exact ⟨sq_eq_zero_iff.mp hb0, sq_eq_zero_iff.mp hc0⟩
    · rintro ⟨hb, hc⟩
      rw [hb, hc] at hpy
      linarith
  rw [← gsCoeffs_ne_zero_iff_inner_ne_zero hZ]
  have h1eq : ‖gsOrth1 Z‖ = ‖Z 0‖ := rfl
  constructor
  · intro hlt
    by_contra hcoeffs
    push Not at hcoeffs
    rcases hcoeffs with ⟨hA0, hB0, hC0⟩
    have h2eq : ‖gsOrth2 Z‖ = ‖Z 1‖ := heq2.mpr hA0
    have h3eq : ‖gsOrth3 Z‖ = ‖Z 2‖ := heq3.mpr ⟨hB0, hC0⟩
    rw [h1eq, h2eq, h3eq] at hlt
    exact lt_irrefl _ hlt
  · intro hcoeffs
    have hle_prod : ‖gsOrth1 Z‖ * ‖gsOrth2 Z‖ * ‖gsOrth3 Z‖ ≤ ‖Z 0‖ * ‖Z 1‖ * ‖Z 2‖ := by
      rw [h1eq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hle2 hp0.le) hle3 hg3.le
        (mul_nonneg hp0.le hp1.le)
    refine lt_of_le_of_ne hle_prod ?_
    intro heq_prod
    have h2eq : ‖gsOrth2 Z‖ = ‖Z 1‖ := by
      by_contra hne2
      have hlt2 : ‖gsOrth2 Z‖ < ‖Z 1‖ := lt_of_le_of_ne hle2 hne2
      have hlt_prod : ‖gsOrth1 Z‖ * ‖gsOrth2 Z‖ * ‖gsOrth3 Z‖ < ‖Z 0‖ * ‖Z 1‖ * ‖Z 2‖ := by
        rw [h1eq]
        have h12 : ‖Z 0‖ * ‖gsOrth2 Z‖ < ‖Z 0‖ * ‖Z 1‖ := mul_lt_mul_of_pos_left hlt2 hp0
        calc
          ‖Z 0‖ * ‖gsOrth2 Z‖ * ‖gsOrth3 Z‖ ≤ ‖Z 0‖ * ‖gsOrth2 Z‖ * ‖Z 2‖ :=
            mul_le_mul_of_nonneg_left hle3 (mul_nonneg hp0.le hg2.le)
          _ < ‖Z 0‖ * ‖Z 1‖ * ‖Z 2‖ := mul_lt_mul_of_pos_right h12 hp2
      exact hlt_prod.ne heq_prod
    have h3eq : ‖gsOrth3 Z‖ = ‖Z 2‖ := by
      rw [h1eq, h2eq] at heq_prod
      exact mul_left_cancel₀ (mul_ne_zero hp0.ne' hp1.ne') heq_prod
    have hA0 : gsCoeffA Z = 0 := heq2.mp h2eq
    have hBC0 : gsCoeffB Z = 0 ∧ gsCoeffC Z = 0 := heq3.mp h3eq
    rcases hcoeffs with hA | hB | hC
    · exact hA hA0
    · exact hB hBC0.1
    · exact hC hBC0.2

/-- Strict Hadamard inequality for linearly independent 3-frames:
`|(frameMatrix Z).det| < ‖Z 0‖ * ‖Z 1‖ * ‖Z 2‖` holds if and only if the frame vectors are not
pairwise orthogonal. -/
theorem abs_det_frameMatrix_lt_prod_norm_iff {Z : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hZ : LinearIndependent ℝ Z) :
    |(frameMatrix Z).det| < ‖Z 0‖ * ‖Z 1‖ * ‖Z 2‖ ↔
      (inner ℝ (Z 0) (Z 1) ≠ 0 ∨ inner ℝ (Z 0) (Z 2) ≠ 0 ∨ inner ℝ (Z 1) (Z 2) ≠ 0) := by
  rw [abs_det_frameMatrix_eq_prod_norm_gsOrth]
  exact prod_norm_gsOrth_lt_iff hZ

/-- Strict Hadamard log-stretching gap for linearly independent 3-frames: the orthogonalized
Benettin log-stretch sum is strictly less than the raw (pre-orthogonalization) log-stretch sum if
and only if the frame vectors are not pairwise orthogonal. -/
theorem sum_gsOrthLogStretch_lt_sum_rawLogStretch_iff {Z : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hZ : LinearIndependent ℝ Z) :
    ∑ m : Fin 3, gsOrthLogStretch Z m < ∑ m : Fin 3, rawLogStretch Z m ↔
      (inner ℝ (Z 0) (Z 1) ≠ 0 ∨ inner ℝ (Z 0) (Z 2) ≠ 0 ∨ inner ℝ (Z 1) (Z 2) ≠ 0) := by
  have hz0 : ‖Z 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ.ne_zero 0)
  have hz1 : ‖Z 1‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ.ne_zero 1)
  have hz2 : ‖Z 2‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ.ne_zero 2)
  have hg1 : 0 < ‖gsOrth1 Z‖ := norm_gsOrth_pos hZ 0
  have hg2 : 0 < ‖gsOrth2 Z‖ := norm_gsOrth_pos hZ 1
  have hg3 : 0 < ‖gsOrth3 Z‖ := norm_gsOrth_pos hZ 2
  have hdet : (frameMatrix Z).det ≠ 0 :=
    (det_frameMatrix_ne_zero_iff_linearIndependent Z).mpr hZ
  have hsum_gs : ∑ m : Fin 3, gsOrthLogStretch Z m =
      Real.log (‖gsOrth1 Z‖ * ‖gsOrth2 Z‖ * ‖gsOrth3 Z‖) := by
    rw [sum_gsOrthLogStretch_eq_log_abs_det hdet, abs_det_frameMatrix_eq_prod_norm_gsOrth]
  have hsum_raw : ∑ m : Fin 3, rawLogStretch Z m = Real.log (‖Z 0‖ * ‖Z 1‖ * ‖Z 2‖) := by
    rw [Fin.sum_univ_three, rawLogStretch_apply, rawLogStretch_apply, rawLogStretch_apply,
      ← Real.log_mul hz0 hz1, ← Real.log_mul (mul_ne_zero hz0 hz1) hz2]
  have hpos_gs : 0 < ‖gsOrth1 Z‖ * ‖gsOrth2 Z‖ * ‖gsOrth3 Z‖ :=
    mul_pos (mul_pos hg1 hg2) hg3
  have hpos_raw : 0 < ‖Z 0‖ * ‖Z 1‖ * ‖Z 2‖ :=
    mul_pos (mul_pos (norm_pos_iff.mpr (hZ.ne_zero 0)) (norm_pos_iff.mpr (hZ.ne_zero 1)))
      (norm_pos_iff.mpr (hZ.ne_zero 2))
  rw [hsum_gs, hsum_raw, Real.log_lt_log_iff hpos_gs hpos_raw]
  exact prod_norm_gsOrth_lt_iff hZ

/-- Weak Hadamard log-stretching inequality for linearly independent 3-frames. -/
theorem sum_gsOrthLogStretch_le_sum_rawLogStretch {Z : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hZ : LinearIndependent ℝ Z) :
    ∑ m : Fin 3, gsOrthLogStretch Z m ≤ ∑ m : Fin 3, rawLogStretch Z m := by
  have hdet : (frameMatrix Z).det ≠ 0 :=
    (det_frameMatrix_ne_zero_iff_linearIndependent Z).mpr hZ
  have hz0 : ‖Z 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ.ne_zero 0)
  have hz1 : ‖Z 1‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ.ne_zero 1)
  have hz2 : ‖Z 2‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ.ne_zero 2)
  rw [sum_gsOrthLogStretch_eq_log_abs_det hdet, Fin.sum_univ_three, rawLogStretch_apply,
    rawLogStretch_apply, rawLogStretch_apply, ← Real.log_mul hz0 hz1,
    ← Real.log_mul (mul_ne_zero hz0 hz1) hz2]
  exact Real.log_le_log (abs_pos.mpr hdet) (abs_det_frameMatrix_le_prod_norm Z)

end GramSchmidt3D

section LiouvilleFormula

private lemma hasDerivWithinAt_det_general {d : ℕ}
    {Φ : ℝ → Matrix (Fin d) (Fin d) ℝ} {Φ' : Matrix (Fin d) (Fin d) ℝ}
    {s : Set ℝ} {t : ℝ}
    (hΦ : ∀ i m : Fin d, HasDerivWithinAt (fun u ↦ Φ u i m) (Φ' i m) s t) :
    HasDerivWithinAt (fun u ↦ (Φ u).det)
      (∑ r : Fin d, (Matrix.updateRow (Φ t) r (Φ' r)).det) s t := by
  have hdet_eq : (fun u ↦ (Φ u).det) =
      fun u ↦ ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin d, Φ u r (σ r) := by
    funext u
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Matrix.transpose_apply]
  have hderiv_term : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))),
      HasDerivWithinAt
        (fun u ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin d, Φ u r (σ r))
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ r : Fin d, (∏ j ∈ Finset.univ.erase r, Φ t j (σ j)) * Φ' r (σ r)) s t := by
    intro σ _
    have hprod := HasDerivWithinAt.fun_finsetProd (u := (Finset.univ : Finset (Fin d)))
      (fun r _ ↦ hΦ r (σ r))
    simpa only [smul_eq_mul] using hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hsum := HasDerivWithinAt.sum hderiv_term
  have hderiv_eq : (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ r : Fin d, (∏ j ∈ Finset.univ.erase r, Φ t j (σ j)) * Φ' r (σ r)) =
      ∑ r : Fin d, (Matrix.updateRow (Φ t) r (Φ' r)).det := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    have hprod : ∏ j : Fin d, (Matrix.updateRow (Φ t) r (Φ' r))ᵀ (σ j) j =
        Φ' r (σ r) * ∏ j ∈ Finset.univ.erase r, Φ t j (σ j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      congr 1
      · simp [Matrix.transpose_apply]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
        simp [Matrix.transpose_apply, hjr]
    rw [hprod, mul_comm]
  rw [hderiv_eq] at hsum
  have hfn : (fun u ↦ (Φ u).det) = ∑ σ : Equiv.Perm (Fin d),
      fun u ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin d, Φ u r (σ r) := by
    funext u
    rw [congr_fun hdet_eq u, Finset.sum_apply]
  rwa [← hfn] at hsum

/-- Jacobi's determinant derivative identity within a set `s` along a linear variational ODE
`Φ'(t) = J(t) * Φ(t)`. -/
theorem hasDerivWithinAt_det_of_linearODE {d : ℕ}
    {J Φ : ℝ → Matrix (Fin d) (Fin d) ℝ} {s : Set ℝ} {t : ℝ}
    (hΦ : ∀ i m : Fin d, HasDerivWithinAt (fun u ↦ Φ u i m) ((J t * Φ t) i m) s t) :
    HasDerivWithinAt (fun u ↦ (Φ u).det) ((J t).trace * (Φ t).det) s t := by
  have h := hasDerivWithinAt_det_general hΦ
  have hsum : (∑ r : Fin d, (Matrix.updateRow (Φ t) r ((J t * Φ t) r)).det) =
      (J t).trace * (Φ t).det := by
    have hrow : ∀ r : Fin d, (J t * Φ t) r = ∑ k : Fin d, J t r k • Φ t k := by
      intro r
      funext j
      simp [Matrix.mul_apply]
    simp_rw [hrow, Matrix.det_updateRow_sum, smul_eq_mul, ← Finset.sum_mul, Matrix.trace,
      Matrix.diag]
  rwa [hsum] at h

/-- Jacobi's determinant derivative identity at `t` along a linear variational ODE
`Φ'(t) = J(t) * Φ(t)`. -/
theorem hasDerivAt_det_of_linearODE {d : ℕ}
    {J Φ : ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hΦ : ∀ i m : Fin d, HasDerivAt (fun u ↦ Φ u i m) ((J t * Φ t) i m) t) :
    HasDerivAt (fun u ↦ (Φ u).det) ((J t).trace * (Φ t).det) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_det_of_linearODE fun i m ↦ (hΦ i m).hasDerivWithinAt

/-- Liouville's integral formula on `[a, b]` for linear variational systems `Φ'(t) = J(t) * Φ(t)`:
`(Φ b).det = Real.exp (∫ s in a..b, (J s).trace) * (Φ a).det`. -/
theorem det_eq_exp_integral_trace_mul_det {d : ℕ}
    {J Φ : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ : ContinuousOn (fun s ↦ (J s).trace) (Set.Icc a b))
    (hΦ : ∀ t ∈ Set.Icc a b, ∀ i m : Fin d,
      HasDerivWithinAt (fun u ↦ Φ u i m) ((J t * Φ t) i m) (Set.Icc a b) t) :
    (Φ b).det = Real.exp (∫ s in a..b, (J s).trace) * (Φ a).det := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in a..t, (J s).trace
  let g : ℝ → ℝ := fun t ↦ (Φ t).det * Real.exp (-F t)
  have hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g 0 (Set.Icc a b) t := by
    intro t ht
    have h_int : IntervalIntegrable (fun s ↦ (J s).trace) MeasureTheory.volume a t :=
      (hJ.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hfact : Fact (t ∈ Set.Icc a b) := ⟨ht⟩
    have hF : HasDerivWithinAt F ((J t).trace) (Set.Icc a b) t :=
      intervalIntegral.integral_hasDerivWithinAt_right h_int
        (hJ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hJ t ht)
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-F u))
        (Real.exp (-F t) * (-(J t).trace)) (Set.Icc a b) t :=
      hF.neg.exp
    have hdet : HasDerivWithinAt (fun u ↦ (Φ u).det) ((J t).trace * (Φ t).det)
        (Set.Icc a b) t :=
      hasDerivWithinAt_det_of_linearODE (hΦ t ht)
    have hmul := hdet.mul hexp
    have hzero : (J t).trace * (Φ t).det * Real.exp (-F t) +
        (Φ t).det * (Real.exp (-F t) * -(J t).trace) = 0 := by
      ring
    rwa [hzero] at hmul
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht ↦ (hg_deriv t ht).continuousWithinAt
  have hg_right : ∀ t ∈ Set.Ico a b, HasDerivWithinAt g 0 (Set.Ici t) t := fun t ht ↦
    (hg_deriv t (Set.mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hconst := constant_of_has_deriv_right_zero hg_cont hg_right b (Set.right_mem_Icc.mpr hab)
  have ha_eq : g a = (Φ a).det := by
    simp [g, F, intervalIntegral.integral_same]
  rw [ha_eq] at hconst
  calc
    (Φ b).det = g b * Real.exp (F b) := by
      simp [g, mul_assoc, ← Real.exp_add]
    _ = Real.exp (F b) * (Φ a).det := by rw [hconst, mul_comm]

/-- Global `HasDerivAt` and `Continuous` version of Liouville's integral formula, valid for both
forward and backward time intervals. -/
theorem det_eq_exp_integral_trace_mul_det_of_hasDerivAt {d : ℕ}
    {J Φ : ℝ → Matrix (Fin d) (Fin d) ℝ} (a b : ℝ)
    (hJ : Continuous (fun s ↦ (J s).trace))
    (hΦ : ∀ t : ℝ, ∀ i m : Fin d, HasDerivAt (fun u ↦ Φ u i m) ((J t * Φ t) i m) t) :
    (Φ b).det = Real.exp (∫ s in a..b, (J s).trace) * (Φ a).det := by
  rcases le_total a b with hab | hba
  · exact det_eq_exp_integral_trace_mul_det hab hJ.continuousOn
      fun t _ i m ↦ (hΦ t i m).hasDerivWithinAt
  · have h := det_eq_exp_integral_trace_mul_det hba hJ.continuousOn
      fun t _ i m ↦ (hΦ t i m).hasDerivWithinAt
    rw [intervalIntegral.integral_symm b a]
    rw [h, ← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]

/-- If the initial frame determinant `(Φ a).det` is nonzero along a linear variational ODE on
`[a, b]`, then `(Φ b).det ≠ 0`. -/
theorem det_ne_zero_of_linearODE {d : ℕ}
    {J Φ : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ : ContinuousOn (fun s ↦ (J s).trace) (Set.Icc a b))
    (hΦ : ∀ t ∈ Set.Icc a b, ∀ i m : Fin d,
      HasDerivWithinAt (fun u ↦ Φ u i m) ((J t * Φ t) i m) (Set.Icc a b) t)
    (hΦa : (Φ a).det ≠ 0) :
    (Φ b).det ≠ 0 := by
  rw [det_eq_exp_integral_trace_mul_det hab hJ hΦ]
  exact mul_ne_zero (Real.exp_ne_zero _) hΦa

/-- Linear independence of a moving Euclidean frame `Z t` is preserved forward along any linear
variational ODE `Z'(t) = J(t) * Z(t)` on `[a, b]`. -/
theorem linearIndependent_of_linearODE {d : ℕ}
    {J : ℝ → Matrix (Fin d) (Fin d) ℝ} {Z : ℝ → Fin d → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hab : a ≤ b)
    (hJ : ContinuousOn (fun s ↦ (J s).trace) (Set.Icc a b))
    (hZ : ∀ t ∈ Set.Icc a b, ∀ i m : Fin d,
      HasDerivWithinAt (fun u ↦ (Z u m).ofLp i)
        ((J t * frameMatrix (Z t)) i m) (Set.Icc a b) t)
    (hZa : LinearIndependent ℝ (Z a)) :
    LinearIndependent ℝ (Z b) := by
  rw [← det_frameMatrix_ne_zero_iff_linearIndependent] at hZa ⊢
  exact det_ne_zero_of_linearODE hab hJ hZ hZa

/-- Linear independence of a moving Euclidean frame `Z t` is preserved forward along a linear
variational ODE expressed via `Matrix.toEuclideanLin (J t)`. -/
theorem linearIndependent_of_euclideanLinODE {d : ℕ}
    {J : ℝ → Matrix (Fin d) (Fin d) ℝ} {Z : ℝ → Fin d → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hab : a ≤ b)
    (hJ : ContinuousOn (fun s ↦ (J s).trace) (Set.Icc a b))
    (hZ : ∀ t ∈ Set.Icc a b, ∀ m : Fin d,
      HasDerivWithinAt (fun u ↦ Z u m)
        (Matrix.toEuclideanLin (J t) (Z t m)) (Set.Icc a b) t)
    (hZa : LinearIndependent ℝ (Z a)) :
    LinearIndependent ℝ (Z b) := by
  refine linearIndependent_of_linearODE hab hJ (fun t ht i m ↦ ?_) hZa
  have hcoord : HasDerivWithinAt (fun u ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (Z u m))
      ((EuclideanSpace.proj (𝕜 := ℝ) i) (Matrix.toEuclideanLin (J t) (Z t m)))
      (Set.Icc a b) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hZ t ht m)
  have hrhs : (EuclideanSpace.proj (𝕜 := ℝ) i) (Matrix.toEuclideanLin (J t) (Z t m)) =
      (J t * frameMatrix (Z t)) i m := by
    simp only [EuclideanSpace.coe_proj, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, frameMatrix_apply]
  rw [hrhs] at hcoord
  exact hcoord

/-- Absolute determinant evolution along a linear variational ODE on `[a, b]`. -/
theorem abs_det_eq_exp_integral_trace_mul_abs_det_of_linearODE {d : ℕ}
    {J Φ : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ : ContinuousOn (fun s ↦ (J s).trace) (Set.Icc a b))
    (hΦ : ∀ t ∈ Set.Icc a b, ∀ i m : Fin d,
      HasDerivWithinAt (fun u ↦ Φ u i m) ((J t * Φ t) i m) (Set.Icc a b) t) :
    |(Φ b).det| = Real.exp (∫ s in a..b, (J s).trace) * |(Φ a).det| := by
  rw [det_eq_exp_integral_trace_mul_det hab hJ hΦ, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Logarithmic determinant evolution along a linear variational ODE on `[a, b]` when
`(Φ a).det ≠ 0`. -/
theorem log_abs_det_eq_integral_trace_add_of_linearODE {d : ℕ}
    {J Φ : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ : ContinuousOn (fun s ↦ (J s).trace) (Set.Icc a b))
    (hΦ : ∀ t ∈ Set.Icc a b, ∀ i m : Fin d,
      HasDerivWithinAt (fun u ↦ Φ u i m) ((J t * Φ t) i m) (Set.Icc a b) t)
    (hΦa : (Φ a).det ≠ 0) :
    Real.log |(Φ b).det| = (∫ s in a..b, (J s).trace) + Real.log |(Φ a).det| := by
  rw [abs_det_eq_exp_integral_trace_mul_abs_det_of_linearODE hab hJ hΦ,
    Real.log_mul (Real.exp_ne_zero _) (abs_ne_zero.mpr hΦa), Real.log_exp]

/-- Specialization of Liouville's logarithmic identity when the initial frame has unit volume
`|(Φ a).det| = 1` (such as an orthonormal Benettin frame `gsUnitFrame`). -/
theorem log_abs_det_eq_integral_trace_of_abs_det_one {d : ℕ}
    {J Φ : ℝ → Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ : ContinuousOn (fun s ↦ (J s).trace) (Set.Icc a b))
    (hΦ : ∀ t ∈ Set.Icc a b, ∀ i m : Fin d,
      HasDerivWithinAt (fun u ↦ Φ u i m) ((J t * Φ t) i m) (Set.Icc a b) t)
    (hΦa : |(Φ a).det| = 1) :
    Real.log |(Φ b).det| = ∫ s in a..b, (J s).trace := by
  have hne : (Φ a).det ≠ 0 := by
    intro h0
    simp [h0] at hΦa
  rw [log_abs_det_eq_integral_trace_add_of_linearODE hab hJ hΦ hne, hΦa, Real.log_one, add_zero]

end LiouvilleFormula

section Table4AndKaplanYorke

/-- Table 4, Group I initial perturbation frame (Section 5). -/
def table4GroupI : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 5 7 13, vec3 10 (-1) 11, vec3 8 6 9]

/-- Unfolding identity for `table4GroupI`. -/
theorem table4GroupI_def :
    table4GroupI = ![vec3 5 7 13, vec3 10 (-1) 11, vec3 8 6 9] :=
  rfl

/-- Table 4, Group II initial perturbation frame (Section 5). -/
def table4GroupII : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 (-6) 13 5, vec3 63 1 (-17), vec3 31 (-7) 19]

/-- Unfolding identity for `table4GroupII`. -/
theorem table4GroupII_def :
    table4GroupII = ![vec3 (-6) 13 5, vec3 63 1 (-17), vec3 31 (-7) 19] :=
  rfl

/-- Table 4, Group III initial perturbation frame (Section 5). -/
def table4GroupIII : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 1 (-4) 75, vec3 7 (-13) 11, vec3 (-40) 51 39]

/-- Unfolding identity for `table4GroupIII`. -/
theorem table4GroupIII_def :
    table4GroupIII = ![vec3 1 (-4) 75, vec3 7 (-13) 11, vec3 (-40) 51 39] :=
  rfl

/-- Table 4, Group IV initial perturbation frame (Section 5). -/
def table4GroupIV : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 1 1 2, vec3 1 (-37) 11, vec3 29 (-3) 5]

/-- Unfolding identity for `table4GroupIV`. -/
theorem table4GroupIV_def :
    table4GroupIV = ![vec3 1 1 2, vec3 1 (-37) 11, vec3 29 (-3) 5] :=
  rfl

/-- Exact determinant of the Table 4 Group I frame matrix (`495`). -/
theorem det_frameMatrix_table4GroupI : (frameMatrix table4GroupI).det = 495 := by
  rw [det_frameMatrix_fin_three]
  simp only [table4GroupI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  norm_num

/-- Exact determinant of the Table 4 Group II frame matrix (`-24172`). -/
theorem det_frameMatrix_table4GroupII : (frameMatrix table4GroupII).det = -24172 := by
  rw [det_frameMatrix_fin_three]
  simp only [table4GroupII, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  norm_num

/-- Exact determinant of the Table 4 Group III frame matrix (`-10441`). -/
theorem det_frameMatrix_table4GroupIII : (frameMatrix table4GroupIII).det = -10441 := by
  rw [det_frameMatrix_fin_three]
  simp only [table4GroupIII, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  norm_num

/-- Exact determinant of the Table 4 Group IV frame matrix (`2302`). -/
theorem det_frameMatrix_table4GroupIV : (frameMatrix table4GroupIV).det = 2302 := by
  rw [det_frameMatrix_fin_three]
  simp only [table4GroupIV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  norm_num

/-- The Table 4 Group I initial perturbation frame is linearly independent. -/
theorem linearIndependent_table4GroupI : LinearIndependent ℝ table4GroupI := by
  rw [← det_frameMatrix_ne_zero_iff_linearIndependent, det_frameMatrix_table4GroupI]
  norm_num

/-- The Table 4 Group II initial perturbation frame is linearly independent. -/
theorem linearIndependent_table4GroupII : LinearIndependent ℝ table4GroupII := by
  rw [← det_frameMatrix_ne_zero_iff_linearIndependent, det_frameMatrix_table4GroupII]
  norm_num

/-- The Table 4 Group III initial perturbation frame is linearly independent. -/
theorem linearIndependent_table4GroupIII : LinearIndependent ℝ table4GroupIII := by
  rw [← det_frameMatrix_ne_zero_iff_linearIndependent, det_frameMatrix_table4GroupIII]
  norm_num

/-- The Table 4 Group IV initial perturbation frame is linearly independent. -/
theorem linearIndependent_table4GroupIV : LinearIndependent ℝ table4GroupIV := by
  rw [← det_frameMatrix_ne_zero_iff_linearIndependent, det_frameMatrix_table4GroupIV]
  norm_num

/-- Inner product of the first two vectors of Table 4 Group I (`186 ≠ 0`), showing
non-orthogonality. -/
theorem inner_table4GroupI_zero_one : inner ℝ (table4GroupI 0) (table4GroupI 1) = 186 := by
  simp only [table4GroupI, Matrix.cons_val_zero, Matrix.cons_val_one, inner_vec3]
  norm_num

/-- Strict Hadamard log-stretching gap on Table 4 Group I. -/
theorem sum_gsOrthLogStretch_lt_raw_table4GroupI :
    ∑ m : Fin 3, gsOrthLogStretch table4GroupI m < ∑ m : Fin 3, rawLogStretch table4GroupI m := by
  rw [sum_gsOrthLogStretch_lt_sum_rawLogStretch_iff linearIndependent_table4GroupI]
  left
  rw [inner_table4GroupI_zero_one]
  norm_num

/-- The 3-dimensional Kaplan–Yorke Lyapunov dimension for ordered Lyapunov exponents
`lam1 ≥ lam2 ≥ lam3`:
- `0` if `lam1 < 0`,
- `1 + lam1 / |lam2|` if `lam1 ≥ 0` and `lam1 + lam2 < 0`,
- `2 + (lam1 + lam2) / |lam3|` if `lam1 ≥ 0`, `lam1 + lam2 ≥ 0`, and `lam1 + lam2 + lam3 < 0`,
- `3` if `lam1 ≥ 0`, `lam1 + lam2 ≥ 0`, and `lam1 + lam2 + lam3 ≥ 0`. -/
noncomputable def kaplanYorkeDim3 (lam1 lam2 lam3 : ℝ) : ℝ :=
  if lam1 < 0 then 0
  else if lam1 + lam2 < 0 then 1 + lam1 / |lam2|
  else if lam1 + lam2 + lam3 < 0 then 2 + (lam1 + lam2) / |lam3|
  else 3

/-- Unfolding identity for `kaplanYorkeDim3`. -/
theorem kaplanYorkeDim3_def (lam1 lam2 lam3 : ℝ) :
    kaplanYorkeDim3 lam1 lam2 lam3 =
      if lam1 < 0 then 0
      else if lam1 + lam2 < 0 then 1 + lam1 / |lam2|
      else if lam1 + lam2 + lam3 < 0 then 2 + (lam1 + lam2) / |lam3|
      else 3 :=
  rfl

/-- Regime `j = 0` of `kaplanYorkeDim3`: when `lam1 < 0`, the Kaplan–Yorke dimension is `0`. -/
theorem kaplanYorkeDim3_eq_zero_of_neg {lam1 lam2 lam3 : ℝ} (h1 : lam1 < 0) :
    kaplanYorkeDim3 lam1 lam2 lam3 = 0 := by
  rw [kaplanYorkeDim3_def]
  split_ifs
  rfl

/-- Regime `j = 1` of `kaplanYorkeDim3`: when `0 ≤ lam1` and `lam1 + lam2 < 0`, the Kaplan–Yorke
dimension is `1 + lam1 / |lam2|`. -/
theorem kaplanYorkeDim3_eq_one_add {lam1 lam2 lam3 : ℝ} (h1 : 0 ≤ lam1) (h12 : lam1 + lam2 < 0) :
    kaplanYorkeDim3 lam1 lam2 lam3 = 1 + lam1 / |lam2| := by
  have h1' : ¬lam1 < 0 := not_lt_of_ge h1
  rw [kaplanYorkeDim3_def]
  split_ifs
  rfl

/-- Regime `j = 2` of `kaplanYorkeDim3`: for `lam2 ≤ lam1` with `0 ≤ lam1 + lam2` and
`lam1 + lam2 + lam3 < 0`, the Kaplan–Yorke dimension is `2 + (lam1 + lam2) / |lam3|`. -/
theorem kaplanYorkeDim3_eq_two_add {lam1 lam2 lam3 : ℝ}
    (h12_ord : lam2 ≤ lam1) (h12 : 0 ≤ lam1 + lam2) (h123 : lam1 + lam2 + lam3 < 0) :
    kaplanYorkeDim3 lam1 lam2 lam3 = 2 + (lam1 + lam2) / |lam3| := by
  have h1' : ¬lam1 < 0 := not_lt_of_ge (by linarith)
  have h12' : ¬lam1 + lam2 < 0 := not_lt_of_ge h12
  rw [kaplanYorkeDim3_def]
  split_ifs
  rfl

/-- Regime `j = 3` of `kaplanYorkeDim3`: for ordered exponents `lam3 ≤ lam2 ≤ lam1` with
`0 ≤ lam1 + lam2 + lam3`, the Kaplan–Yorke dimension is `3`. -/
theorem kaplanYorkeDim3_eq_three {lam1 lam2 lam3 : ℝ}
    (h12_ord : lam2 ≤ lam1) (h23_ord : lam3 ≤ lam2) (h123 : 0 ≤ lam1 + lam2 + lam3) :
    kaplanYorkeDim3 lam1 lam2 lam3 = 3 := by
  have h1' : ¬lam1 < 0 := not_lt_of_ge (by linarith)
  have h12' : ¬lam1 + lam2 < 0 := not_lt_of_ge (by linarith)
  have h123' : ¬lam1 + lam2 + lam3 < 0 := not_lt_of_ge h123
  rw [kaplanYorkeDim3_def]
  split_ifs
  rfl

/-- Dimension range: for any real exponents (in particular for ordered exponents
`lam1 ≥ lam2 ≥ lam3`), `0 ≤ kaplanYorkeDim3 lam1 lam2 lam3 ≤ 3`. -/
theorem kaplanYorkeDim3_nonneg_and_le_three (lam1 lam2 lam3 : ℝ) :
    0 ≤ kaplanYorkeDim3 lam1 lam2 lam3 ∧ kaplanYorkeDim3 lam1 lam2 lam3 ≤ 3 := by
  rw [kaplanYorkeDim3_def]
  split_ifs with h1 h12 h123
  · exact ⟨le_rfl, by norm_num⟩
  · have h1' : 0 ≤ lam1 := le_of_not_gt h1
    have h2_neg : lam2 < 0 := by linarith
    have hpos : 0 < |lam2| := abs_pos.mpr h2_neg.ne
    have hlt : lam1 < |lam2| := by rw [abs_of_neg h2_neg]; linarith
    have hdiv_nonneg : 0 ≤ lam1 / |lam2| := div_nonneg h1' hpos.le
    have hdiv_le : lam1 / |lam2| ≤ 1 := (div_le_one hpos).mpr hlt.le
    exact ⟨by linarith, by linarith⟩
  · have h12' : 0 ≤ lam1 + lam2 := le_of_not_gt h12
    have h3_neg : lam3 < 0 := by linarith
    have hpos : 0 < |lam3| := abs_pos.mpr h3_neg.ne
    have hlt : lam1 + lam2 < |lam3| := by rw [abs_of_neg h3_neg]; linarith
    have hdiv_nonneg : 0 ≤ (lam1 + lam2) / |lam3| := div_nonneg h12' hpos.le
    have hdiv_le : (lam1 + lam2) / |lam3| ≤ 1 := (div_le_one hpos).mpr hlt.le
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by norm_num, le_rfl⟩

/-- Numerical consistency check for Table 5, Group I (`D_{KY} ≈ 2.0188` within `10⁻⁴`). -/
theorem kaplanYorkeDim3_table5_groupI :
    |kaplanYorkeDim3 0.0233993 0.0172255 (-2.15924) - 2.0188| < 1e-4 := by
  rw [kaplanYorkeDim3_eq_two_add (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Numerical consistency check for Table 6, Group I (`D_{KY} ≈ 1.1567` within `10⁻⁴`). -/
theorem kaplanYorkeDim3_table6_groupI :
    |kaplanYorkeDim3 0.113902 (-0.726796) (-1.82634) - 1.1567| < 1e-4 := by
  rw [kaplanYorkeDim3_eq_one_add (by norm_num) (by norm_num)]
  norm_num

end Table4AndKaplanYorke

end Papers.arxiv_2011_10664
