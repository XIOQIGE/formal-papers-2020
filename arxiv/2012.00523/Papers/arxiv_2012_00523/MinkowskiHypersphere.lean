module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, Veselina Tavkova,
   "Hyperspheres in Euclidean and Minkowski 4-spaces as almost paracontact almost paracomplex
   Riemannian manifolds", arXiv:2012.00523, https://arxiv.org/abs/2012.00523v1, DOI:
   https://doi.org/10.30755/NSJOM.12136. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00523.FrameStructure
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Time-Like Hypersphere in Minkowski 4-Space as an Almost Paracontact Riemannian Manifold

Formalizes the geometry of the time-like hyperbolic hypersphere $S_2 \subset \mathbb{E}^4_1$ of
radius $r > 0$ equipped with its canonical almost paracontact almost paracomplex Riemannian
structure, under standard Lean axioms.

## Main declarations

- `minkowskiPermEquiv`, `minkowskiInner31`, `s2Domain`, `s2BasePoint`, `s2Param`,
  `s2Param_minkowskiInner31_self`, `s2Param_mem_pseudoHyperbolicHypersphere`,
  `fderiv_s2Param_minkowskiInner31`, `s2Param_fderiv_injective`.
- `s2Scale`, `s2FrameBasis`, `s2Frame`, `s2Structure`, `s2Structure_metric_eq_pullback`,
  `s2Structure_isPhiBasis3`, `s2Structure_halfDim`.
- `s2_bracket_zero_one`, `s2_bracket_zero_two`, `s2_bracket_one_two`, `s2_cov_frame`, `s2_cov_all`,
  `s2_tensorF_frame`, `s2_nijenhuisTensor_frame`, `s2_assocNijenhuisTensor_frame`,
  `s2_component_four_frame`, `s2_component_eight_frame`, `s2_tensorF_eq_F5_add_F9`,
  `s2_class_F5_F9_strict`, `s2_isClosedEta`, `s2_isGeodesicReeb`.
- `s2_curvatureTensor`, `s2_curvatureTensor_kulkarniNomizu`, `s2_curvature_components`,
  `s2_ricciTensor`, `s2_starRicciTensor`, `s2_scalarCurvature`, `s2_isStarScalarFlat`,
  `s2_sectionalCurvature`, `s2_main_theorem`, `s2_witness`.

## Source correspondence & conventions

- Matches `main.tex`: `\eqref{inprod3-1}`,
  parametrization, Proposition, `\eqref{S2-com}`–`\eqref{S2-d-eta}`, `\eqref{S2-Rijkl}`–
  `\eqref{Rpi2}`, and Main Theorem.
- Radius positivity: we record `0 < r` explicitly (the source states "real radius $r$" while
  dividing by $r$ and setting $\sqrt{\langle\partial_1,\partial_1\rangle} = r$).
- Kulkarni–Nomizu sign: `LinearMap.BilinForm.kulkarniNomizu g g` has opposite sign to the source's
  `g ⊙ g`, so the curvature prefactor is `-(1 / (2 * r ^ 2))` rather than `+(1 / (2 * r ^ 2))`.

## Formalization Notes

- Frame sign on $u^1 < 0$: $|\langle\partial_2,\partial_2\rangle|^{-1/2}\partial_2 =
  (r|\sinh u^1|)^{-1}\partial_2$, whereas the displayed formula omits $\mathrm{sgn}(\sinh u^1)$
  and sets $e_1 = (r\sinh u^1)^{-1}\partial_2$; the displayed frame is smooth and unit-length on
  all $u^1 \neq 0$ with identical metric, brackets, connection, tensors, and main theorem.
-/

public section

open Bundle FiberBundle Manifold PseudoEuclidean TauCeti.Manifold TauCeti.ParacontactStructure
open VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2012_00523

private abbrev proj3 (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
private theorem fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
private theorem fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

/-! ### 1. Minkowski 4-Space and Time-Like Hypersphere Parametrization -/

/-- Cyclic coordinate isometry `(x⁰, x¹, x², x³) ↦ (x³, x⁰, x¹, x²)` intertwining the
`(+, +, +, -)` Lorentzian inner product with `PseudoEuclidean.minkowskiInner`. -/
def minkowskiPermEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![x 3, x 0, x 1, x 2]
  invFun y := ![y 1, y 2, y 3, y 0]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv y := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem minkowskiPermEquiv_apply (x : Fin 4 → ℝ) :
    minkowskiPermEquiv x = ![x 3, x 0, x 1, x 2] := by rfl
@[simp, grind =] theorem minkowskiPermEquiv_symm_apply (y : Fin 4 → ℝ) :
    minkowskiPermEquiv.symm y = ![y 1, y 2, y 3, y 0] := by rfl

/-- Lorentzian inner product of signature `(+, +, +, -)` on `Fin 4 → ℝ`, bridged to
`PseudoEuclidean.minkowskiInner` via `minkowskiPermEquiv`. -/
def minkowskiInner31 (x y : Fin 4 → ℝ) : ℝ :=
  minkowskiInner (minkowskiPermEquiv x) (minkowskiPermEquiv y)

theorem minkowskiInner31_def (x y : Fin 4 → ℝ) :
    minkowskiInner31 x y = minkowskiInner (minkowskiPermEquiv x) (minkowskiPermEquiv y) := by rfl

@[simp, grind =] theorem minkowskiInner31_apply (x y : Fin 4 → ℝ) :
    minkowskiInner31 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 - x 3 * y 3 := by
  rw [minkowskiInner31_def, minkowskiInner_apply]
  change -(x 3) * y 3 + x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = _; ring

/-- Symmetry of the `(+, +, +, -)` Lorentzian inner product `minkowskiInner31`. -/
theorem minkowskiInner31_comm (x y : Fin 4 → ℝ) : minkowskiInner31 x y = minkowskiInner31 y x := by
  simp only [minkowskiInner31_apply]; ring

/-- Open coordinate domain `{u : E3 | u 0 ≠ 0}` for the time-like hypersphere parametrization. -/
def s2Domain : TopologicalSpace.Opens E3 :=
  ⟨{u : E3 | u 0 ≠ 0}, isOpen_ne.preimage (proj3 0).continuous⟩

@[simp, grind =] theorem mem_s2Domain_iff (u : E3) : u ∈ s2Domain ↔ u 0 ≠ 0 := Iff.rfl

/-- Concrete base point `(1, 0, 0)` in `s2Domain`. -/
def s2BasePoint : s2Domain := ⟨stdBasis3 0, by simp⟩
/-- The coordinate chart `s2Domain` is nonempty. -/
theorem s2Domain_nonempty : Nonempty s2Domain := ⟨s2BasePoint⟩

/-- Parametrization of the time-like hypersphere `S₂` of radius `r` in Minkowski 4-space:
`(r sinh u⁰ cos u¹, r sinh u⁰ sin u¹, r cosh u⁰ sinh u², r cosh u⁰ cosh u²)`. -/
def s2Param (r : ℝ) (u : E3) : Fin 4 → ℝ :=
  ![r * Real.sinh (u 0) * Real.cos (u 1), r * Real.sinh (u 0) * Real.sin (u 1),
    r * Real.cosh (u 0) * Real.sinh (u 2), r * Real.cosh (u 0) * Real.cosh (u 2)]

theorem s2Param_def (r : ℝ) (u : E3) :
    s2Param r u =
      ![r * Real.sinh (u 0) * Real.cos (u 1), r * Real.sinh (u 0) * Real.sin (u 1),
        r * Real.cosh (u 0) * Real.sinh (u 2), r * Real.cosh (u 0) * Real.cosh (u 2)] := by rfl

/-- The parametrized surface satisfies the Lorentzian hypersphere equation `⟨z, z⟩ = -r²`. -/
theorem s2Param_minkowskiInner31_self (r : ℝ) (u : E3) :
    minkowskiInner31 (s2Param r u) (s2Param r u) = -(r ^ 2) := by
  rw [minkowskiInner31_apply, s2Param_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination
    r ^ 2 * Real.sinh (u 0) ^ 2 * Real.cos_sq_add_sin_sq (u 1) -
    r ^ 2 * Real.cosh (u 0) ^ 2 * Real.cosh_sq_sub_sinh_sq (u 2) -
    r ^ 2 * Real.cosh_sq_sub_sinh_sq (u 0)

/-- Bridge to `PseudoEuclidean.pseudoHyperbolicHypersphere`: under `minkowskiPermEquiv`, every
point `s2Param r u` lies on the centered pseudo-hyperbolic hypersphere of radius `r`. -/
theorem s2Param_mem_pseudoHyperbolicHypersphere (r : ℝ) (u : E3) :
    minkowskiPermEquiv (s2Param r u) ∈ pseudoHyperbolicHypersphere 0 r := by
  rw [mem_pseudoHyperbolicHypersphere_iff, sub_zero]; exact s2Param_minkowskiInner31_self r u

private def s2DerivCLM (r : ℝ) (u : E3) : E3 →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![
    (r * Real.cosh (u 0) * Real.cos (u 1)) • proj3 0 +
      (-(r * Real.sinh (u 0) * Real.sin (u 1))) • proj3 1,
    (r * Real.cosh (u 0) * Real.sin (u 1)) • proj3 0 +
      (r * Real.sinh (u 0) * Real.cos (u 1)) • proj3 1,
    (r * Real.sinh (u 0) * Real.sinh (u 2)) • proj3 0 +
      (r * Real.cosh (u 0) * Real.cosh (u 2)) • proj3 2,
    (r * Real.sinh (u 0) * Real.cosh (u 2)) • proj3 0 +
      (r * Real.cosh (u 0) * Real.sinh (u 2)) • proj3 2]

private theorem hasFDerivAt_s2Param (r : ℝ) (u : E3) :
    HasFDerivAt (s2Param r) (s2DerivCLM r u) u := by
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hsh0 := (Real.hasDerivAt_sinh (u 0)).comp_hasFDerivAt u (proj3 0).hasFDerivAt
  have hch0 := (Real.hasDerivAt_cosh (u 0)).comp_hasFDerivAt u (proj3 0).hasFDerivAt
  have hcos1 := (Real.hasDerivAt_cos (u 1)).comp_hasFDerivAt u (proj3 1).hasFDerivAt
  have hsin1 := (Real.hasDerivAt_sin (u 1)).comp_hasFDerivAt u (proj3 1).hasFDerivAt
  have hsh2 := (Real.hasDerivAt_sinh (u 2)).comp_hasFDerivAt u (proj3 2).hasFDerivAt
  have hch2 := (Real.hasDerivAt_cosh (u 2)).comp_hasFDerivAt u (proj3 2).hasFDerivAt
  rcases fin4_eq i with rfl | rfl | rfl | rfl
  · exact ((hsh0.const_mul r).mul hcos1).congr_fderiv (by ext v; simp; ring)
  · exact ((hsh0.const_mul r).mul hsin1).congr_fderiv (by ext v; simp; ring)
  · exact ((hch0.const_mul r).mul hsh2).congr_fderiv (by ext v; simp; ring)
  · exact ((hch0.const_mul r).mul hch2).congr_fderiv (by ext v; simp; ring)

/-- Explicit Fréchet derivative of `s2Param r` on `E3`. -/
theorem fderiv_s2Param_apply (r : ℝ) (u v : E3) :
    fderiv ℝ (s2Param r) u v =
      ![r * Real.cosh (u 0) * Real.cos (u 1) * v 0 - r * Real.sinh (u 0) * Real.sin (u 1) * v 1,
        r * Real.cosh (u 0) * Real.sin (u 1) * v 0 + r * Real.sinh (u 0) * Real.cos (u 1) * v 1,
        r * Real.sinh (u 0) * Real.sinh (u 2) * v 0 + r * Real.cosh (u 0) * Real.cosh (u 2) * v 2,
        r * Real.sinh (u 0) * Real.cosh (u 2) * v 0 +
          r * Real.cosh (u 0) * Real.sinh (u 2) * v 2] := by
  rw [(hasFDerivAt_s2Param r u).fderiv]
  ext i; rcases fin4_eq i with rfl | rfl | rfl | rfl <;> simp [s2DerivCLM]; ring

/-- Coordinate partial derivative `∂₀ z = fderiv ℝ (s2Param r) u (stdBasis3 0)`. -/
theorem fderiv_s2Param_stdBasis3_zero (r : ℝ) (u : E3) :
    fderiv ℝ (s2Param r) u (stdBasis3 0) =
      ![r * Real.cosh (u 0) * Real.cos (u 1), r * Real.cosh (u 0) * Real.sin (u 1),
        r * Real.sinh (u 0) * Real.sinh (u 2), r * Real.sinh (u 0) * Real.cosh (u 2)] := by
  rw [fderiv_s2Param_apply]; ext i; rcases fin4_eq i with rfl | rfl | rfl | rfl <;> simp

/-- Coordinate partial derivative `∂₁ z = fderiv ℝ (s2Param r) u (stdBasis3 1)`. -/
theorem fderiv_s2Param_stdBasis3_one (r : ℝ) (u : E3) :
    fderiv ℝ (s2Param r) u (stdBasis3 1) =
      ![-(r * Real.sinh (u 0) * Real.sin (u 1)), r * Real.sinh (u 0) * Real.cos (u 1), 0, 0] := by
  rw [fderiv_s2Param_apply]; ext i; rcases fin4_eq i with rfl | rfl | rfl | rfl <;> simp

/-- Coordinate partial derivative `∂₂ z = fderiv ℝ (s2Param r) u (stdBasis3 2)`. -/
theorem fderiv_s2Param_stdBasis3_two (r : ℝ) (u : E3) :
    fderiv ℝ (s2Param r) u (stdBasis3 2) =
      ![0, 0, r * Real.cosh (u 0) * Real.cosh (u 2), r * Real.cosh (u 0) * Real.sinh (u 2)] := by
  rw [fderiv_s2Param_apply]; ext i; rcases fin4_eq i with rfl | rfl | rfl | rfl <;> simp

/-- Pullback of the ambient Lorentzian inner product `minkowskiInner31` along `s2Param r`. -/
theorem fderiv_s2Param_minkowskiInner31 (r : ℝ) (u v w : E3) :
    minkowskiInner31 (fderiv ℝ (s2Param r) u v) (fderiv ℝ (s2Param r) u w) =
      r ^ 2 * (v 0 * w 0) + (r * Real.sinh (u 0)) ^ 2 * (v 1 * w 1) +
        (r * Real.cosh (u 0)) ^ 2 * (v 2 * w 2) := by
  rw [minkowskiInner31_apply, fderiv_s2Param_apply, fderiv_s2Param_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination
    (r ^ 2 * Real.cosh (u 0) ^ 2 * v 0 * w 0 + r ^ 2 * Real.sinh (u 0) ^ 2 * v 1 * w 1) *
      Real.cos_sq_add_sin_sq (u 1) +
    (r ^ 2 * Real.cosh (u 0) ^ 2 * v 2 * w 2 - r ^ 2 * Real.sinh (u 0) ^ 2 * v 0 * w 0) *
      Real.cosh_sq_sub_sinh_sq (u 2) +
    (r ^ 2 * v 0 * w 0) * Real.cosh_sq_sub_sinh_sq (u 0)

/-- Lorentzian inner products of the coordinate basis vectors `∂₀, ∂₁, ∂₂`. -/
theorem fderiv_s2Param_minkowskiInner31_stdBasis3 (r : ℝ) (u : E3) :
    minkowskiInner31 (fderiv ℝ (s2Param r) u (stdBasis3 0))
        (fderiv ℝ (s2Param r) u (stdBasis3 0)) = r ^ 2 ∧
    minkowskiInner31 (fderiv ℝ (s2Param r) u (stdBasis3 1))
        (fderiv ℝ (s2Param r) u (stdBasis3 1)) = r ^ 2 * Real.sinh (u 0) ^ 2 ∧
    minkowskiInner31 (fderiv ℝ (s2Param r) u (stdBasis3 2))
        (fderiv ℝ (s2Param r) u (stdBasis3 2)) = r ^ 2 * Real.cosh (u 0) ^ 2 ∧
    ∀ i j : Fin 3, i ≠ j →
      minkowskiInner31 (fderiv ℝ (s2Param r) u (stdBasis3 i))
        (fderiv ℝ (s2Param r) u (stdBasis3 j)) = 0 := by
  refine ⟨by rw [fderiv_s2Param_minkowskiInner31]; simp,
    by rw [fderiv_s2Param_minkowskiInner31]; simp; ring,
    by rw [fderiv_s2Param_minkowskiInner31]; simp; ring, fun i j hij ↦ ?_⟩
  rw [fderiv_s2Param_minkowskiInner31]
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;> simp_all

/-! ### 2. Orthonormal Frame and Almost Paracontact Structure -/

/-- Diagonal metric scale functions `![r, r sinh u⁰, r cosh u⁰]` on `s2Domain`. On `u⁰ < 0`,
`1 / √|⟨∂₁, ∂₁⟩| = 1 / (r |sinh u⁰|)` differs by `-1` from `1 / (r sinh u⁰)`; the signed scale
`r * Real.sinh (u 0)` is smooth and unit-length on all `u⁰ ≠ 0` with identical metric, brackets,
connection, tensors, and curvature. -/
def s2Scale (r : ℝ) : Fin 3 → E3 → ℝ :=
  ![fun _ ↦ r, fun u ↦ r * Real.sinh (u 0), fun u ↦ r * Real.cosh (u 0)]

@[simp] theorem s2Scale_zero (r : ℝ) (u : E3) : s2Scale r 0 u = r := by rfl
@[simp] theorem s2Scale_one (r : ℝ) (u : E3) : s2Scale r 1 u = r * Real.sinh (u 0) := by rfl
@[simp] theorem s2Scale_two (r : ℝ) (u : E3) : s2Scale r 2 u = r * Real.cosh (u 0) := by rfl

/-- Smoothness of the metric scale functions `s2Scale r i` on `s2Domain`. -/
theorem contDiffOn_s2Scale (r : ℝ) (i : Fin 3) : ContDiffOn ℝ ∞ (s2Scale r i) s2Domain := by
  rcases fin3_eq i with rfl | rfl | rfl
  · exact contDiffOn_const
  · exact (contDiff_const.mul (Real.contDiff_sinh.comp (proj3 0).contDiff)).contDiffOn
  · exact (contDiff_const.mul (Real.contDiff_cosh.comp (proj3 0).contDiff)).contDiffOn

/-- Nonvanishing of `s2Scale r i` on `s2Domain` when `0 < r`. -/
theorem s2Scale_ne_zero {r : ℝ} (hr : 0 < r) (i : Fin 3) (x : s2Domain) :
    s2Scale r i x.1 ≠ 0 := by
  rcases fin3_eq i with rfl | rfl | rfl
  · exact hr.ne'
  · exact mul_ne_zero hr.ne' (Real.sinh_ne_zero.mpr x.2)
  · exact mul_ne_zero hr.ne' (Real.cosh_pos _).ne'

/-- Pointwise orthonormal `φ`-basis `{e₀, e₁, e₂}` on `s2Domain`. -/
def s2FrameBasis (r : ℝ) (hr : 0 < r) (x : s2Domain) :
    Module.Basis (Fin 3) ℝ (TangentSpace I3 x) :=
  frameBasis (s2Scale r) (s2Scale_ne_zero hr) x

/-- Orthonormal frame vector fields `e₀ = (1/r) ∂₀`, `e₁ = (1/(r sinh u⁰)) ∂₁`,
`e₂ = (1/(r cosh u⁰)) ∂₂` on `s2Domain`. -/
def s2Frame (r : ℝ) (hr : 0 < r) (i : Fin 3) (x : s2Domain) : TangentSpace I3 x :=
  s2FrameBasis r hr x i

private theorem s2FrameBasis_apply (r : ℝ) (hr : 0 < r) (x : s2Domain) (i : Fin 3) :
    s2FrameBasis r hr x i = s2Frame r hr i x := rfl

/-- Identification of `s2Frame` with `frameVec (s2Scale r)`. -/
theorem s2Frame_eq_frameVec (r : ℝ) (hr : 0 < r) (i : Fin 3) (x : s2Domain) :
    s2Frame r hr i x = frameVec (s2Scale r) i x :=
  frameBasis_apply (s2Scale r) (s2Scale_ne_zero hr) x i

/-- Pointwise equality of the vector field `s2Frame r hr i` with `frameVec (s2Scale r) i`. -/
theorem s2Frame_fun_eq (r : ℝ) (hr : 0 < r) (i : Fin 3) :
    s2Frame r hr i = frameVec (s2Scale r) i :=
  funext (s2Frame_eq_frameVec r hr i)

/-- The 3-dimensional almost paracontact almost paracomplex Riemannian manifold structure on
the time-like hypersphere `S₂` of radius `r > 0`. -/
def s2Structure (r : ℝ) (hr : 0 < r) : AlmostParacontactRiemannianStructure I3 s2Domain :=
  diagParacontactStructure (s2Scale r) (contDiffOn_s2Scale r) (s2Scale_ne_zero hr)

section S2Geometry
variable (r : ℝ) (hr : 0 < r)

private theorem s2Structure_def :
    s2Structure r hr = diagParacontactStructure (s2Scale r) (contDiffOn_s2Scale r)
      (s2Scale_ne_zero hr) := by rfl

/-- `{e₀, e₁, e₂}` is an orthonormal `φ`-basis for `s2Structure r hr` at every `x : s2Domain`. -/
theorem s2Structure_isPhiBasis3 (x : s2Domain) :
    ((s2Structure r hr).toParacontact x).IsPhiBasis3
      ((s2Structure r hr).metric x).toBilinForm (s2FrameBasis r hr x) :=
  diagParacontactStructure_isPhiBasis3 (s2Scale r) (contDiffOn_s2Scale r) (s2Scale_ne_zero hr) x

/-- Half-dimension `n = 1` (`2n + 1 = 3`) for `s2Structure r hr`. -/
theorem s2Structure_halfDim : (s2Structure r hr).halfDim = 1 :=
  diagParacontactStructure_halfDim (s2Scale r) (contDiffOn_s2Scale r) (s2Scale_ne_zero hr)

/-- Orthonormality `g(e_i, e_j) = δ_{ij}` of `s2Frame r hr`. -/
theorem s2Structure_metric_frame (x : s2Domain) (i j : Fin 3) :
    (s2Structure r hr).metric x (s2Frame r hr i x) (s2Frame r hr j x) =
      if i = j then 1 else 0 :=
  ((isPhiBasis3_iff _ _ _).mp (s2Structure_isPhiBasis3 r hr x)).2.2.2.2.2.2.2 i j

/-- The Riemannian metric of `s2Structure r hr` coincides with the pullback of the ambient
Minkowski inner product `minkowskiInner31` along `s2Param r`. -/
theorem s2Structure_metric_eq_pullback (x : s2Domain) (v w : TangentSpace I3 x) :
    (s2Structure r hr).metric x v w =
      minkowskiInner31 (fderiv ℝ (s2Param r) x.1 v) (fderiv ℝ (s2Param r) x.1 w) := by
  have hexp (z : E3) :
      (z : TangentSpace I3 x) =
        (z 0 * s2Scale r 0 x.1) • s2Frame r hr 0 x +
        (z 1 * s2Scale r 1 x.1) • s2Frame r hr 1 x +
        (z 2 * s2Scale r 2 x.1) • s2Frame r hr 2 x := by
    have hsi (i : Fin 3) :
        s2Scale r i x.1 • s2Frame r hr i x = (stdBasis3 i : TangentSpace I3 x) := by
      rw [s2Frame_eq_frameVec, frameVec_def]
      change s2Scale r i x.1 • ((s2Scale r i x.1)⁻¹ • stdBasis3 i) = stdBasis3 i
      rw [smul_smul, mul_inv_cancel₀ (s2Scale_ne_zero hr i x), one_smul]
    simp only [mul_smul, hsi]
    change z = z 0 • stdBasis3 0 + z 1 • stdBasis3 1 + z 2 • stdBasis3 2
    ext k; rcases fin3_eq k with rfl | rfl | rfl <;> simp
  let v0 : E3 := v; let w0 : E3 := w
  have hv : v = (v0 : TangentSpace I3 x) := rfl
  have hw : w = (w0 : TangentSpace I3 x) := rfl
  conv_lhs => rw [hv, hw, hexp v0, hexp w0]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, s2Structure_metric_frame,
    ↓reduceIte, Fin.reduceEq]
  change _ = minkowskiInner31 (fderiv ℝ (s2Param r) x.1 v0) (fderiv ℝ (s2Param r) x.1 w0)
  rw [fderiv_s2Param_minkowskiInner31, s2Scale_zero, s2Scale_one, s2Scale_two]; ring

include hr in
/-- The parametrization `s2Param r` is an immersion on `s2Domain` for every `r > 0`. -/
theorem s2Param_fderiv_injective {u : E3} (hu : u ∈ s2Domain) :
    Function.Injective (fderiv ℝ (s2Param r) u) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  let x : s2Domain := ⟨u, hu⟩
  let v' : TangentSpace I3 x := v
  have hpos : 0 < (s2Structure r hr).metric x v' v' := (s2Structure r hr).metric_pos x v' hv0
  rw [s2Structure_metric_eq_pullback] at hpos
  change 0 < minkowskiInner31 (fderiv ℝ (s2Param r) u v) (fderiv ℝ (s2Param r) u v) at hpos
  rw [hv, minkowskiInner31_apply] at hpos; norm_num at hpos

@[simp] theorem s2Structure_ξ (x : s2Domain) : (s2Structure r hr).ξ x = s2Frame r hr 0 x := by
  rw [s2Frame_eq_frameVec]; exact diagParacontactStructure_ξ ..
@[simp] theorem s2Structure_φ_zero (x : s2Domain) :
    (s2Structure r hr).φ x (s2Frame r hr 0 x) = 0 := by
  rw [s2Frame_eq_frameVec]; exact diagParacontactStructure_φ_zero ..
@[simp] theorem s2Structure_φ_one (x : s2Domain) :
    (s2Structure r hr).φ x (s2Frame r hr 1 x) = s2Frame r hr 2 x := by
  rw [s2Frame_eq_frameVec, s2Frame_eq_frameVec]; exact diagParacontactStructure_φ_one ..
@[simp] theorem s2Structure_φ_two (x : s2Domain) :
    (s2Structure r hr).φ x (s2Frame r hr 2 x) = s2Frame r hr 1 x := by
  rw [s2Frame_eq_frameVec, s2Frame_eq_frameVec]; exact diagParacontactStructure_φ_two ..
@[simp] theorem s2Structure_η_frame (x : s2Domain) (i : Fin 3) :
    (s2Structure r hr).η x (s2Frame r hr i x) = if i = 0 then 1 else 0 := by
  rw [s2Frame_eq_frameVec]; exact diagParacontactStructure_η_frameVec ..

private theorem contMDiff_s2Frame (i : Fin 3) :
    ContMDiff I3 (I3.prod 𝓘(ℝ, E3)) ∞
      (fun x : s2Domain ↦ TotalSpace.mk' E3 (E := TangentSpace I3) x (s2Frame r hr i x)) := by
  simp_rw [s2Frame_eq_frameVec]
  exact contMDiff_frameVec (s2Scale r) (contDiffOn_s2Scale r) (s2Scale_ne_zero hr) i

/-! ### 3. Commutators and Levi-Civita Connection -/

include hr in
private theorem hasFDerivAt_inv_s2Scale_one (x : s2Domain) :
    HasFDerivAt (fun u : E3 ↦ (r * Real.sinh (u 0))⁻¹)
      ((-(r * Real.cosh (x.1 0)) / (r * Real.sinh (x.1 0)) ^ 2) • proj3 0) x.1 := by
  have h1 := ((Real.hasDerivAt_sinh (x.1 0)).const_mul r).inv (s2Scale_ne_zero hr 1 x)
  simpa [Function.comp_def] using h1.comp_hasFDerivAt x.1 (proj3 0).hasFDerivAt

include hr in
private theorem hasFDerivAt_inv_s2Scale_two (x : s2Domain) :
    HasFDerivAt (fun u : E3 ↦ (r * Real.cosh (u 0))⁻¹)
      ((-(r * Real.sinh (x.1 0)) / (r * Real.cosh (x.1 0)) ^ 2) • proj3 0) x.1 := by
  have h1 := ((Real.hasDerivAt_cosh (x.1 0)).const_mul r).inv (s2Scale_ne_zero hr 2 x)
  simpa [Function.comp_def] using h1.comp_hasFDerivAt x.1 (proj3 0).hasFDerivAt

private theorem s2Frame_zero_eq : s2Frame r hr 0 = fun _ : s2Domain ↦ r⁻¹ • stdBasis3 0 :=
  funext fun y ↦ by rw [s2Frame_eq_frameVec, frameVec_def, s2Scale_zero]
private theorem s2Frame_one_eq :
    s2Frame r hr 1 = fun y : s2Domain ↦ (r * Real.sinh (y.1 0))⁻¹ • stdBasis3 1 :=
  funext fun y ↦ by rw [s2Frame_eq_frameVec, frameVec_def, s2Scale_one]
private theorem s2Frame_two_eq :
    s2Frame r hr 2 = fun y : s2Domain ↦ (r * Real.cosh (y.1 0))⁻¹ • stdBasis3 2 :=
  funext fun y ↦ by rw [s2Frame_eq_frameVec, frameVec_def, s2Scale_two]

/-- Frame commutator `[e₀, e₁] = -((1 / r) coth u⁰) e₁`. -/
theorem s2_bracket_zero_one (x : s2Domain) :
    mlieBracket I3 (s2Frame r hr 0) (s2Frame r hr 1) x =
      -((1 / r) * Real.coth (x.1 0)) • s2Frame r hr 1 x := by
  have ha := hasFDerivAt_const (𝕜 := ℝ) r⁻¹ x.1
  have hb := hasFDerivAt_inv_s2Scale_one r hr x
  rw [s2Frame_zero_eq, s2Frame_one_eq,
    mlieBracket_scaled_stdBasis3 ha.differentiableAt hb.differentiableAt 0 1, ha.fderiv, hb.fderiv]
  simp only [zero_apply, mul_zero, zero_smul, sub_zero, smul_apply, smul_eq_mul]
  change (r⁻¹ * (-(r * Real.cosh (x.1 0)) / (r * Real.sinh (x.1 0)) ^ 2 * stdBasis3 0 0)) •
      stdBasis3 1 =
    (-((1 / r) * Real.coth (x.1 0))) • ((r * Real.sinh (x.1 0))⁻¹ • stdBasis3 1)
  simp only [stdBasis3_apply, ↓reduceIte, mul_one]
  rw [smul_smul]; congr 1
  rw [Real.coth_def]; field_simp [hr.ne', Real.sinh_ne_zero.mpr x.2]

/-- Frame commutator `[e₀, e₂] = -((1 / r) tanh u⁰) e₂`. -/
theorem s2_bracket_zero_two (x : s2Domain) :
    mlieBracket I3 (s2Frame r hr 0) (s2Frame r hr 2) x =
      -((1 / r) * Real.tanh (x.1 0)) • s2Frame r hr 2 x := by
  have ha := hasFDerivAt_const (𝕜 := ℝ) r⁻¹ x.1
  have hb := hasFDerivAt_inv_s2Scale_two r hr x
  rw [s2Frame_zero_eq, s2Frame_two_eq,
    mlieBracket_scaled_stdBasis3 ha.differentiableAt hb.differentiableAt 0 2, ha.fderiv, hb.fderiv]
  simp only [zero_apply, mul_zero, zero_smul, sub_zero, smul_apply, smul_eq_mul]
  change (r⁻¹ * (-(r * Real.sinh (x.1 0)) / (r * Real.cosh (x.1 0)) ^ 2 * stdBasis3 0 0)) •
      stdBasis3 2 =
    (-((1 / r) * Real.tanh (x.1 0))) • ((r * Real.cosh (x.1 0))⁻¹ • stdBasis3 2)
  simp only [stdBasis3_apply, ↓reduceIte, mul_one]
  rw [smul_smul]; congr 1
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hr.ne', (Real.cosh_pos _).ne']

/-- Frame commutator `[e₁, e₂] = 0`. -/
theorem s2_bracket_one_two (x : s2Domain) :
    mlieBracket I3 (s2Frame r hr 1) (s2Frame r hr 2) x = 0 := by
  have ha := hasFDerivAt_inv_s2Scale_one r hr x
  have hb := hasFDerivAt_inv_s2Scale_two r hr x
  rw [s2Frame_one_eq, s2Frame_two_eq,
    mlieBracket_scaled_stdBasis3 ha.differentiableAt hb.differentiableAt 1 2, ha.fderiv, hb.fderiv]
  simp; rfl

private theorem s2_bracket_table (x : s2Domain) (i j : Fin 3) :
    mlieBracket I3 (s2Frame r hr i) (s2Frame r hr j) x =
      if i = 0 ∧ j = 1 then -((1 / r) * Real.coth (x.1 0)) • s2Frame r hr 1 x
      else if i = 1 ∧ j = 0 then ((1 / r) * Real.coth (x.1 0)) • s2Frame r hr 1 x
      else if i = 0 ∧ j = 2 then -((1 / r) * Real.tanh (x.1 0)) • s2Frame r hr 2 x
      else if i = 2 ∧ j = 0 then ((1 / r) * Real.tanh (x.1 0)) • s2Frame r hr 2 x
      else 0 := by
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
  · simp [mlieBracket_self]
  · simpa using s2_bracket_zero_one r hr x
  · simpa using s2_bracket_zero_two r hr x
  · rw [mlieBracket_swap_apply, s2_bracket_zero_one]; simp
  · simp [mlieBracket_self]
  · simpa using s2_bracket_one_two r hr x
  · rw [mlieBracket_swap_apply, s2_bracket_zero_two]; simp
  · rw [mlieBracket_swap_apply, s2_bracket_one_two]; simp
  · simp [mlieBracket_self]

/-- All nine Levi-Civita covariant derivatives `∇_{e_i} e_j` along the orthonormal `φ`-frame on
`S₂`. -/
theorem s2_cov_frame (x : s2Domain) (i j : Fin 3) :
    (s2Structure r hr).cov (s2Frame r hr j) x (s2Frame r hr i x) =
      if i = 1 ∧ j = 0 then ((1 / r) * Real.coth (x.1 0)) • s2Frame r hr 1 x
      else if i = 2 ∧ j = 0 then ((1 / r) * Real.tanh (x.1 0)) • s2Frame r hr 2 x
      else if i = 1 ∧ j = 1 then -((1 / r) * Real.coth (x.1 0)) • s2Frame r hr 0 x
      else if i = 2 ∧ j = 2 then -((1 / r) * Real.tanh (x.1 0)) • s2Frame r hr 0 x
      else 0 := by
  rw [cov_orthonormalFrame_eq_koszul (s2Structure r hr) (s2Frame r hr)
      (contMDiff_s2Frame r hr) (s2Structure_metric_frame r hr) x i j, Fin.sum_univ_three]
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    simp [s2_bracket_table, s2Structure_metric_frame] <;> module

/-- Explicit table of all nine Levi-Civita covariant derivatives `∇_{e_i} e_j`. -/
theorem s2_cov_all (x : s2Domain) :
    (s2Structure r hr).cov (s2Frame r hr 0) x (s2Frame r hr 1 x) =
      ((1 / r) * Real.coth (x.1 0)) • s2Frame r hr 1 x ∧
    (s2Structure r hr).cov (s2Frame r hr 0) x (s2Frame r hr 2 x) =
      ((1 / r) * Real.tanh (x.1 0)) • s2Frame r hr 2 x ∧
    (s2Structure r hr).cov (s2Frame r hr 1) x (s2Frame r hr 1 x) =
      -((1 / r) * Real.coth (x.1 0)) • s2Frame r hr 0 x ∧
    (s2Structure r hr).cov (s2Frame r hr 2) x (s2Frame r hr 2 x) =
      -((1 / r) * Real.tanh (x.1 0)) • s2Frame r hr 0 x ∧
    (s2Structure r hr).cov (s2Frame r hr 0) x (s2Frame r hr 0 x) = 0 ∧
    (s2Structure r hr).cov (s2Frame r hr 1) x (s2Frame r hr 0 x) = 0 ∧
    (s2Structure r hr).cov (s2Frame r hr 2) x (s2Frame r hr 0 x) = 0 ∧
    (s2Structure r hr).cov (s2Frame r hr 2) x (s2Frame r hr 1 x) = 0 ∧
    (s2Structure r hr).cov (s2Frame r hr 1) x (s2Frame r hr 2 x) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s2_cov_frame]

/-! ### 4. Fundamental Tensor `F`, Nijenhuis Tensors, Class `𝓕₅ ⊕ 𝓕₉`, `dη = 0`, `∇_ξ ξ = 0` -/

/-- All 27 frame components `F(e_i, e_j, e_k)` of the fundamental tensor `F` on `S₂`. -/
theorem s2_tensorF_frame (x : s2Domain) (i j k : Fin 3) :
    (s2Structure r hr).tensorF x (s2Frame r hr i x) (s2Frame r hr j x) (s2Frame r hr k x) =
      if i = 1 ∧ ((j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0)) then -((1 / r) * Real.coth (x.1 0))
      else if i = 2 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0)) then -((1 / r) * Real.tanh (x.1 0))
      else 0 := by
  have hs : diagParacontactStructure (s2Scale r) (contDiffOn_s2Scale r)
      (s2Scale_ne_zero hr) = s2Structure r hr := rfl
  rcases fin3_eq j with rfl | rfl | rfl
  · rw [s2Structure_def, s2Frame_eq_frameVec r hr 0 x,
      diagParacontactStructure_tensorF_zero (s2Scale r) (contDiffOn_s2Scale r)
        (s2Scale_ne_zero hr), hs, ← s2Frame_fun_eq r hr 0]
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq k with rfl | rfl | rfl <;>
      simp [s2_cov_frame, s2Structure_metric_frame]
  · rw [s2Structure_def, s2Frame_eq_frameVec r hr 1 x,
      diagParacontactStructure_tensorF_one (s2Scale r) (contDiffOn_s2Scale r)
        (s2Scale_ne_zero hr), hs, ← s2Frame_fun_eq r hr 1, ← s2Frame_fun_eq r hr 2]
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq k with rfl | rfl | rfl <;>
      simp [s2_cov_frame, s2Structure_metric_frame]
  · rw [s2Structure_def, s2Frame_eq_frameVec r hr 2 x,
      diagParacontactStructure_tensorF_two (s2Scale r) (contDiffOn_s2Scale r)
        (s2Scale_ne_zero hr), hs, ← s2Frame_fun_eq r hr 1, ← s2Frame_fun_eq r hr 2]
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq k with rfl | rfl | rfl <;>
      simp [s2_cov_frame, s2Structure_metric_frame]

private theorem coth_sub_tanh_eq {t : ℝ} (ht : t ≠ 0) :
    Real.coth t - Real.tanh t = 2 / Real.sinh (2 * t) := by
  rw [Real.coth_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]
  field_simp [Real.sinh_ne_zero.mpr ht, (Real.cosh_pos t).ne']
  linarith [Real.cosh_sq_sub_sinh_sq t]

private theorem coth_add_tanh_ne_zero {t : ℝ} (ht : t ≠ 0) :
    Real.coth t + Real.tanh t ≠ 0 := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · exact ne_of_lt (add_neg (Real.coth_neg_of_neg hneg) (Real.tanh_neg_iff.mpr hneg))
  · have htpos : 0 < Real.tanh t := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hpos) (Real.cosh_pos t)
    exact ne_of_gt (add_pos (Real.coth_pos_of_pos hpos) htpos)

/-- All 27 frame components `N(e_i, e_j, e_k)` of the Nijenhuis tensor `N` on `S₂`. -/
theorem s2_nijenhuisTensor_frame (x : s2Domain) (i j k : Fin 3) :
    (s2Structure r hr).nijenhuisTensor x
        (s2Frame r hr i x) (s2Frame r hr j x) (s2Frame r hr k x) =
      if (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 2 ∧ k = 2) then
        2 / (r * Real.sinh (2 * x.1 0))
      else if (i = 0 ∧ j = 1 ∧ k = 1) ∨ (i = 2 ∧ j = 0 ∧ k = 2) then
        -(2 / (r * Real.sinh (2 * x.1 0)))
      else 0 := by
  have hct : r⁻¹ * Real.coth (x.1 0) - r⁻¹ * Real.tanh (x.1 0) =
      2 / (r * Real.sinh (2 * x.1 0)) := by
    rw [← mul_sub, coth_sub_tanh_eq x.2]; ring
  rw [AlmostParacontactRiemannianStructure.nijenhuisTensor_def]
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    rcases fin3_eq k with rfl | rfl | rfl <;> simp [s2_tensorF_frame] <;> linarith

/-- All 27 frame components `N̂(e_i, e_j, e_k)` of the associated Nijenhuis tensor `N̂` on `S₂`. -/
theorem s2_assocNijenhuisTensor_frame (x : s2Domain) (i j k : Fin 3) :
    (s2Structure r hr).assocNijenhuisTensor x
        (s2Frame r hr i x) (s2Frame r hr j x) (s2Frame r hr k x) =
      if (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 1) then
        2 / (r * Real.sinh (2 * x.1 0))
      else if (i = 2 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 2) then
        -(2 / (r * Real.sinh (2 * x.1 0)))
      else if (i = 1 ∧ j = 1 ∧ k = 0) ∨ (i = 2 ∧ j = 2 ∧ k = 0) then
        -(2 / r) * (Real.coth (x.1 0) + Real.tanh (x.1 0))
      else 0 := by
  have hct : r⁻¹ * Real.coth (x.1 0) - r⁻¹ * Real.tanh (x.1 0) =
      2 / (r * Real.sinh (2 * x.1 0)) := by
    rw [← mul_sub, coth_sub_tanh_eq x.2]; ring
  have h2r : -(2 / r) * (Real.coth (x.1 0) + Real.tanh (x.1 0)) =
      -(2 * (r⁻¹ * Real.coth (x.1 0))) - 2 * (r⁻¹ * Real.tanh (x.1 0)) := by ring
  rw [AlmostParacontactRiemannianStructure.assocNijenhuisTensor_def]
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    rcases fin3_eq k with rfl | rfl | rfl <;> simp [s2_tensorF_frame] <;> linarith

/-- Evaluation of the associated Lee form `θ*(e₀)` on `S₂`. -/
theorem s2_leeFormThetaStar_zero (x : s2Domain) :
    (s2Structure r hr).leeFormThetaStar x (s2Frame r hr 0 x) =
      -((1 / r) * (Real.coth (x.1 0) + Real.tanh (x.1 0))) := by
  have h := ((s2Structure r hr).leeForms_of_isPhiBasis3
      (s2Structure_isPhiBasis3 r hr x)).2.2.2.2.2.2.2.1
  simp only [s2FrameBasis_apply, s2_tensorF_frame] at h
  rw [h]; norm_num; ring

/-- Frame components of the Manev–Staikova `F⁵` component (`component 4`) on `S₂`. -/
theorem s2_component_four_frame (x : s2Domain) (i j k : Fin 3) :
    (s2Structure r hr).component 4 x (s2Frame r hr i x) (s2Frame r hr j x) (s2Frame r hr k x) =
      if (i = 1 ∧ ((j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0))) ∨
          (i = 2 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0))) then
        -(1 / (2 * r)) * (Real.coth (x.1 0) + Real.tanh (x.1 0))
      else 0 := by
  rw [(s2Structure r hr).component_four_of_isPhiBasis3 (s2Structure_isPhiBasis3 r hr x)]
  simp only [s2FrameBasis_apply, s2_tensorF_frame]
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    rcases fin3_eq k with rfl | rfl | rfl <;>
    simp [s2Frame, Module.Basis.repr_self] <;> ring

/-- Equality `F⁵₁₀₂ = (1 / 2) θ*(e₀) ≠ 0` at every point of `S₂`. -/
theorem s2_component_four_eq_half_thetaStar_ne_zero (x : s2Domain) :
    (s2Structure r hr).component 4 x (s2Frame r hr 1 x) (s2Frame r hr 0 x) (s2Frame r hr 2 x) =
      (1 / 2) * (s2Structure r hr).leeFormThetaStar x (s2Frame r hr 0 x) ∧
    (s2Structure r hr).component 4 x
      (s2Frame r hr 1 x) (s2Frame r hr 0 x) (s2Frame r hr 2 x) ≠ 0 := by
  rw [s2_component_four_frame, s2_leeFormThetaStar_zero]; simp only [true_and, true_or, ↓reduceIte]
  refine ⟨by ring, mul_ne_zero ?_ (coth_add_tanh_ne_zero x.2)⟩
  exact neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero hr.ne'))

/-- Frame components of the Manev–Staikova `F⁹` component (`component 8`) on `S₂`. -/
theorem s2_component_eight_frame (x : s2Domain) (i j k : Fin 3) :
    (s2Structure r hr).component 8 x (s2Frame r hr i x) (s2Frame r hr j x) (s2Frame r hr k x) =
      if i = 1 ∧ ((j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0)) then
        (1 / (2 * r)) * (Real.tanh (x.1 0) - Real.coth (x.1 0))
      else if i = 2 ∧ ((j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0)) then
        -((1 / (2 * r)) * (Real.tanh (x.1 0) - Real.coth (x.1 0)))
      else 0 := by
  rw [(s2Structure r hr).component_eight_of_isPhiBasis3 (s2Structure_isPhiBasis3 r hr x)]
  simp only [s2FrameBasis_apply, s2_tensorF_frame]
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    rcases fin3_eq k with rfl | rfl | rfl <;>
    simp [s2Frame, Module.Basis.repr_self] <;> ring

/-- Nonvanishing of `F⁹₁₀₂` at every point of `S₂`. -/
theorem s2_component_eight_ne_zero (x : s2Domain) :
    (s2Structure r hr).component 8 x
      (s2Frame r hr 1 x) (s2Frame r hr 0 x) (s2Frame r hr 2 x) ≠ 0 := by
  rw [s2_component_eight_frame]; simp only [true_and, true_or, ↓reduceIte]
  have hsub : Real.tanh (x.1 0) - Real.coth (x.1 0) = -(2 / Real.sinh (2 * x.1 0)) := by
    linarith [coth_sub_tanh_eq x.2]
  rw [hsub]
  refine mul_ne_zero (one_div_ne_zero (mul_ne_zero two_ne_zero hr.ne')) (neg_ne_zero.mpr ?_)
  exact div_ne_zero two_ne_zero (Real.sinh_ne_zero.mpr (mul_ne_zero two_ne_zero x.2))

/-- The time-like hypersphere `S₂` lies in the Manev–Staikova class `𝓕₅ ⊕ 𝓕₉`. -/
theorem s2_isInClassSet_F5_F9 : (s2Structure r hr).IsInClassSet {4, 8} := by
  rw [(s2Structure r hr).isInClassSet_iff]
  intro k hk x u v w
  have hb := s2Structure_isPhiBasis3 r hr x
  fin_cases k
  · change (s2Structure r hr).component 0 x u v w = 0
    rw [(s2Structure r hr).component_zero_of_isPhiBasis3 hb]
    simp [s2FrameBasis_apply, s2_tensorF_frame]
  · exact (s2Structure r hr).component_one_eq_zero_of_isPhiBasis3 hb u v w
  · exact (s2Structure r hr).component_two_eq_zero_of_isPhiBasis3 hb u v w
  · change (s2Structure r hr).component 3 x u v w = 0
    rw [(s2Structure r hr).component_three_of_isPhiBasis3 hb]
    simp [s2FrameBasis_apply, s2_tensorF_frame]
  · exact absurd (by decide : (4 : Fin 11) ∈ ({4, 8} : Finset (Fin 11))) hk
  · exact (s2Structure r hr).component_five_eq_zero_of_isPhiBasis3 hb u v w
  · exact (s2Structure r hr).component_six_eq_zero_of_isPhiBasis3 hb u v w
  · change (s2Structure r hr).component 7 x u v w = 0
    rw [(s2Structure r hr).component_seven_of_isPhiBasis3 hb]
    simp [s2FrameBasis_apply, s2_tensorF_frame]
  · exact absurd (by decide : (8 : Fin 11) ∈ ({4, 8} : Finset (Fin 11))) hk
  · change (s2Structure r hr).component 9 x u v w = 0
    rw [(s2Structure r hr).component_nine_of_isPhiBasis3 hb]
    simp [s2FrameBasis_apply, s2_tensorF_frame]
  · change (s2Structure r hr).component 10 x u v w = 0
    rw [(s2Structure r hr).component_ten_of_isPhiBasis3 hb]
    simp [s2FrameBasis_apply, s2_tensorF_frame]

/-- Exact component decomposition `F = F⁵ + F⁹` on `S₂`. -/
theorem s2_tensorF_eq_F5_add_F9 (x : s2Domain) (u v w : TangentSpace I3 x) :
    (s2Structure r hr).tensorF x u v w =
      (s2Structure r hr).component 4 x u v w + (s2Structure r hr).component 8 x u v w := by
  rw [(s2_isInClassSet_F5_F9 r hr).tensorF_eq_sum x u v w,
    Finset.sum_pair (by decide : (4 : Fin 11) ≠ 8)]

/-- Strict membership in `𝓕₅ ⊕ 𝓕₉`: `S₂` belongs to `𝓕₅ ⊕ 𝓕₉` and to neither `𝓕₅` nor `𝓕₉`. -/
theorem s2_class_F5_F9_strict :
    (s2Structure r hr).IsInClassSet {4, 8} ∧
      ¬ (s2Structure r hr).IsBasicClass 4 ∧
      ¬ (s2Structure r hr).IsBasicClass 8 := by
  refine ⟨s2_isInClassSet_F5_F9 r hr, fun h4 ↦ ?_, fun h8 ↦ ?_⟩
  · rw [(s2Structure r hr).isBasicClass_iff] at h4
    exact s2_component_eight_ne_zero r hr s2BasePoint
      (h4 8 (by decide) s2BasePoint (s2Frame r hr 1 s2BasePoint)
        (s2Frame r hr 0 s2BasePoint) (s2Frame r hr 2 s2BasePoint))
  · rw [(s2Structure r hr).isBasicClass_iff] at h8
    exact (s2_component_four_eq_half_thetaStar_ne_zero r hr s2BasePoint).2
      (h8 4 (by decide) s2BasePoint (s2Frame r hr 1 s2BasePoint)
        (s2Frame r hr 0 s2BasePoint) (s2Frame r hr 2 s2BasePoint))

/-- The contact `1`-form `η` on `S₂` is closed (`dη = 0`). -/
theorem s2_isClosedEta : (s2Structure r hr).IsClosedEta := by
  rw [(s2Structure r hr).isClosedEta_iff]
  intro x u v
  rw [(s2Structure r hr).extDerivEta_eq_tensorF]
  let b := s2FrameBasis r hr x
  have hbasis (i j : Fin 3) :
      (s2Structure r hr).tensorF x (b j) ((s2Structure r hr).φ x (b i)) ((s2Structure r hr).ξ x) =
        (s2Structure r hr).tensorF x (b i) ((s2Structure r hr).φ x (b j))
          ((s2Structure r hr).ξ x) := by
    simp only [b, s2FrameBasis_apply]
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp [s2_tensorF_frame]
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hbasis]
  ring

/-- The Reeb vector field `ξ = e₀` on `S₂` is geodesic (`∇_ξ ξ = 0`). -/
theorem s2_isGeodesicReeb : (s2Structure r hr).IsGeodesicReeb := by
  rw [(s2Structure r hr).isGeodesicReeb_iff]
  intro x
  have hξ : (s2Structure r hr).ξ = s2Frame r hr 0 := funext (s2Structure_ξ r hr)
  rw [hξ]; exact (s2_cov_all r hr x).2.2.2.2.1

/-! ### 5. Curvature Tensor, Ricci and `*`-Ricci Tensors, Scalar and Sectional Curvatures -/

private def s2Gamma (j k m : Fin 3) (x : s2Domain) : ℝ :=
  if j = 1 ∧ k = 0 ∧ m = 1 then (1 / r) * Real.coth (x.1 0)
  else if j = 2 ∧ k = 0 ∧ m = 2 then (1 / r) * Real.tanh (x.1 0)
  else if j = 1 ∧ k = 1 ∧ m = 0 then -((1 / r) * Real.coth (x.1 0))
  else if j = 2 ∧ k = 2 ∧ m = 0 then -((1 / r) * Real.tanh (x.1 0))
  else 0

private theorem contMDiff_s2Coth :
    ContMDiff I3 𝓘(ℝ) ∞ (fun x : s2Domain ↦ (1 / r) * Real.coth (x.1 0)) := by
  have hproj : ContMDiff I3 𝓘(ℝ) ∞ (fun x : s2Domain ↦ x.1 0) :=
    (proj3 0).contDiff.contMDiff.comp contMDiff_subtype_val
  have hfun : (fun x : s2Domain ↦ (1 / r) * Real.coth (x.1 0)) =
      fun x : s2Domain ↦ (1 / r) * (Real.cosh (x.1 0) * (Real.sinh (x.1 0))⁻¹) :=
    funext fun x ↦ by rw [Real.coth_def, div_eq_mul_inv (Real.cosh _)]
  rw [hfun]
  exact contMDiff_const.mul ((Real.contDiff_cosh.contMDiff.comp hproj).mul
    ((Real.contDiff_sinh.contMDiff.comp hproj).inv₀ fun x ↦ Real.sinh_ne_zero.mpr x.2))

private theorem contMDiff_s2Tanh :
    ContMDiff I3 𝓘(ℝ) ∞ (fun x : s2Domain ↦ (1 / r) * Real.tanh (x.1 0)) :=
  contMDiff_const.mul (Real.contDiff_tanh.contMDiff.comp
    ((proj3 0).contDiff.contMDiff.comp contMDiff_subtype_val))

private theorem contMDiff_s2Gamma (j k m : Fin 3) :
    ContMDiff I3 𝓘(ℝ) ∞ (s2Gamma r j k m) := by
  rcases fin3_eq j with rfl | rfl | rfl <;> rcases fin3_eq k with rfl | rfl | rfl <;>
    rcases fin3_eq m with rfl | rfl | rfl
  all_goals first
    | exact contMDiff_const | exact contMDiff_s2Coth r | exact (contMDiff_s2Coth r).neg
    | exact contMDiff_s2Tanh r | exact (contMDiff_s2Tanh r).neg

private theorem s2_cov_eq_sum_s2Gamma (j k : Fin 3) (x : s2Domain) :
    (s2Structure r hr).cov (s2Frame r hr k) x (s2Frame r hr j x) =
      ∑ m : Fin 3, s2Gamma r j k m x • s2Frame r hr m x := by
  rw [s2_cov_frame, Fin.sum_univ_three]
  rcases fin3_eq j with rfl | rfl | rfl <;> rcases fin3_eq k with rfl | rfl | rfl <;>
    simp [s2Gamma]

private theorem mvfderiv_s2Coth_frame (x : s2Domain) (i : Fin 3) :
    mvfderiv I3 (fun y : s2Domain ↦ (1 / r) * Real.coth (y.1 0)) x (s2Frame r hr i x) =
      if i = 0 then -(1 / r ^ 2) * (1 / Real.sinh (x.1 0) ^ 2) else 0 := by
  have h1 := (Real.hasDerivAt_coth x.2).const_mul (1 / r)
  have hfd : HasFDerivAt (fun u : E3 ↦ (1 / r) * Real.coth (u 0))
      (((1 / r) * (-1 / Real.sinh (x.1 0) ^ 2)) • proj3 0) x.1 := by
    simpa [Function.comp_def] using h1.comp_hasFDerivAt x.1 (proj3 0).hasFDerivAt
  rw [mvfderiv_open_eq_fderiv hfd.differentiableAt, hfd.fderiv, s2Frame_eq_frameVec, frameVec_def]
  rcases fin3_eq i with rfl | rfl | rfl <;> simp [s2Scale]; ring

private theorem mvfderiv_s2Tanh_frame (x : s2Domain) (i : Fin 3) :
    mvfderiv I3 (fun y : s2Domain ↦ (1 / r) * Real.tanh (y.1 0)) x (s2Frame r hr i x) =
      if i = 0 then (1 / r ^ 2) * (1 / Real.cosh (x.1 0) ^ 2) else 0 := by
  have h1 := (Real.hasDerivAt_tanh (x.1 0)).const_mul (1 / r)
  have hfd : HasFDerivAt (fun u : E3 ↦ (1 / r) * Real.tanh (u 0))
      (((1 / r) * (1 / Real.cosh (x.1 0) ^ 2)) • proj3 0) x.1 := by
    simpa [Function.comp_def] using h1.comp_hasFDerivAt x.1 (proj3 0).hasFDerivAt
  rw [mvfderiv_open_eq_fderiv hfd.differentiableAt, hfd.fderiv, s2Frame_eq_frameVec, frameVec_def]
  rcases fin3_eq i with rfl | rfl | rfl <;> simp [s2Scale]; ring

private theorem mvfderiv_s2Gamma_frame (x : s2Domain) (j k m i : Fin 3) :
    mvfderiv I3 (s2Gamma r j k m) x (s2Frame r hr i x) =
      if j = 1 ∧ k = 0 ∧ m = 1 ∧ i = 0 then -(1 / r ^ 2) * (1 / Real.sinh (x.1 0) ^ 2)
      else if j = 1 ∧ k = 1 ∧ m = 0 ∧ i = 0 then (1 / r ^ 2) * (1 / Real.sinh (x.1 0) ^ 2)
      else if j = 2 ∧ k = 0 ∧ m = 2 ∧ i = 0 then (1 / r ^ 2) * (1 / Real.cosh (x.1 0) ^ 2)
      else if j = 2 ∧ k = 2 ∧ m = 0 ∧ i = 0 then -(1 / r ^ 2) * (1 / Real.cosh (x.1 0) ^ 2)
      else 0 := by
  rcases fin3_eq j with rfl | rfl | rfl <;> rcases fin3_eq k with rfl | rfl | rfl <;>
    rcases fin3_eq m with rfl | rfl | rfl
  all_goals first
    | (change mvfderiv I3 (fun _ : s2Domain ↦ (0 : ℝ)) x _ = _; rw [mvfderiv_const, zero_apply];
        rcases fin3_eq i with rfl | rfl | rfl <;> simp)
    | (change mvfderiv I3 (fun y : s2Domain ↦ (1 / r) * Real.coth (y.1 0)) x _ = _;
        rw [mvfderiv_s2Coth_frame]; rcases fin3_eq i with rfl | rfl | rfl <;> simp)
    | (change mvfderiv I3 (fun y : s2Domain ↦ -((1 / r) * Real.coth (y.1 0))) x _ = _;
        rw [mvfderiv_fun_neg, neg_apply, mvfderiv_s2Coth_frame];
        rcases fin3_eq i with rfl | rfl | rfl <;> simp)
    | (change mvfderiv I3 (fun y : s2Domain ↦ (1 / r) * Real.tanh (y.1 0)) x _ = _;
        rw [mvfderiv_s2Tanh_frame]; rcases fin3_eq i with rfl | rfl | rfl <;> simp)
    | (change mvfderiv I3 (fun y : s2Domain ↦ -((1 / r) * Real.tanh (y.1 0))) x _ = _;
        rw [mvfderiv_fun_neg, neg_apply, mvfderiv_s2Tanh_frame];
        rcases fin3_eq i with rfl | rfl | rfl <;> simp)

private theorem s2_curv_lt (x : s2Domain) {i j : Fin 3} (hij : i < j) (k : Fin 3) :
    (s2Structure r hr).cov.curvatureTensor x
        (s2Frame r hr i x) (s2Frame r hr j x) (s2Frame r hr k x) =
      (-1 / r ^ 2) •
        ((s2Structure r hr).metric x (s2Frame r hr j x) (s2Frame r hr k x) • s2Frame r hr i x -
          (s2Structure r hr).metric x (s2Frame r hr i x) (s2Frame r hr k x) •
            s2Frame r hr j x) := by
  have hcoth : (r⁻¹ ^ 2) * (Real.coth (x.1 0) ^ 2 - (Real.sinh (x.1 0))⁻¹ ^ 2) = r⁻¹ ^ 2 := by
    linear_combination (1 / r ^ 2) * Real.coth_sq_sub_one x.2
  have htanh : (r⁻¹ ^ 2) * ((Real.cosh (x.1 0))⁻¹ ^ 2 + Real.tanh (x.1 0) ^ 2) = r⁻¹ ^ 2 := by
    linear_combination -(1 / r ^ 2) * Real.one_sub_tanh_sq (x.1 0)
  have hprod : (r⁻¹ ^ 2) * (Real.coth (x.1 0) * Real.tanh (x.1 0)) = r⁻¹ ^ 2 := by
    have hct : (1 / r * Real.coth (x.1 0)) * (1 / r * Real.tanh (x.1 0)) = 1 / r ^ 2 := by
      rw [Real.coth_def, Real.tanh_eq_sinh_div_cosh]
      field_simp [hr.ne', Real.sinh_ne_zero.mpr x.2, (Real.cosh_pos _).ne']
    linear_combination hct
  ring_nf at hcoth htanh hprod
  rw [curvatureTensor_frame_eq (s2Structure r hr) (s2Frame r hr) (contMDiff_s2Frame r hr)
      (s2Gamma r) (contMDiff_s2Gamma r) (s2_cov_eq_sum_s2Gamma r hr) x i j k,
    Fin.sum_univ_three, Fin.sum_univ_three]
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
  all_goals first
    | exact absurd hij (by decide)
    | (rcases fin3_eq k with rfl | rfl | rfl <;>
        simp only [mvfderiv_s2Gamma_frame, s2Gamma, s2_bracket_table, map_zero, map_smul,
          s2_cov_frame, s2Structure_metric_frame, ↓reduceIte, Fin.reduceEq, and_false, and_true,
          zero_mul, zero_smul, smul_zero, add_zero, zero_add, sub_zero, zero_sub,
          sub_self, one_smul, smul_smul, smul_neg, ← neg_smul, ← sub_smul])
  all_goals (congr 1; ring_nf; linarith [hcoth, htanh, hprod])

private theorem s2_curvatureTensor_frame (x : s2Domain) (i j k : Fin 3) :
    (s2Structure r hr).cov.curvatureTensor x
        (s2Frame r hr i x) (s2Frame r hr j x) (s2Frame r hr k x) =
      (-1 / r ^ 2) •
        ((s2Structure r hr).metric x (s2Frame r hr j x) (s2Frame r hr k x) • s2Frame r hr i x -
          (s2Structure r hr).metric x (s2Frame r hr i x) (s2Frame r hr k x) •
            s2Frame r hr j x) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact s2_curv_lt r hr x hij k
  · rw [CovariantDerivative.curvatureTensor_self, LinearMap.zero_apply, sub_self, smul_zero]
  · rw [CovariantDerivative.curvatureTensor_antisymm, LinearMap.neg_apply,
      s2_curv_lt r hr x hji k]; module

/-- **Constant negative curvature tensor of `S₂`**:
`R(u, v) w = (-1 / r²) (g(v, w) u - g(u, w) v)`. -/
theorem s2_curvatureTensor (x : s2Domain) (u v w : TangentSpace I3 x) :
    (s2Structure r hr).cov.curvatureTensor x u v w =
      (-1 / r ^ 2) •
        ((s2Structure r hr).metric x v w • u - (s2Structure r hr).metric x u w • v) :=
  curvatureTensor_eq_const_of_basis3 (s2Structure r hr) x (s2FrameBasis r hr x) (-1 / r ^ 2)
    (s2_curvatureTensor_frame r hr x) u v w

/-- **Kulkarni–Nomizu curvature identity on `S₂`**:
`g(R(u, v) w, z) = -(1 / (2 r²)) (g ⊙ g)(u, v, w, z)` in `TauCeti`'s Kulkarni–Nomizu convention
(`(g ⊙ g)(u, v, w, z) = 2 (g(u, z) g(v, w) - g(u, w) g(v, z))`, opposite in sign to the paper's
convention where the prefactor is `+1 / (2 r²)`). -/
theorem s2_curvatureTensor_kulkarniNomizu (x : s2Domain) (u v w z : TangentSpace I3 x) :
    (s2Structure r hr).metric x ((s2Structure r hr).cov.curvatureTensor x u v w) z =
      -(1 / (2 * r ^ 2)) *
        LinearMap.BilinForm.kulkarniNomizu ((s2Structure r hr).metric x).toBilinForm
          ((s2Structure r hr).metric x).toBilinForm u v w z := by
  rw [((s2Structure r hr).curvatureTensor_eq_const_iff_kulkarniNomizu x (-1 / r ^ 2)).mp
    (s2_curvatureTensor r hr x) u v w z]; ring

/-- Basic curvature components `R₀₁₀₁ = R₀₂₀₂ = R₁₂₁₂ = 1 / r²`. -/
theorem s2_curvature_components (x : s2Domain) :
    (s2Structure r hr).metric x ((s2Structure r hr).cov.curvatureTensor x
        (s2Frame r hr 0 x) (s2Frame r hr 1 x) (s2Frame r hr 0 x)) (s2Frame r hr 1 x) = 1 / r ^ 2 ∧
    (s2Structure r hr).metric x ((s2Structure r hr).cov.curvatureTensor x
        (s2Frame r hr 0 x) (s2Frame r hr 2 x) (s2Frame r hr 0 x)) (s2Frame r hr 2 x) = 1 / r ^ 2 ∧
    (s2Structure r hr).metric x ((s2Structure r hr).cov.curvatureTensor x
        (s2Frame r hr 1 x) (s2Frame r hr 2 x) (s2Frame r hr 1 x)) (s2Frame r hr 2 x) =
      1 / r ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [s2_curvatureTensor, map_smul, map_sub, smul_apply, sub_apply, map_smul, map_smul,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        s2Structure_metric_frame, s2Structure_metric_frame, s2Structure_metric_frame,
        s2Structure_metric_frame]; norm_num; ring

/-- Ricci tensor `Ric(u, v) = (-2 / r²) g(u, v)` on `S₂`. -/
theorem s2_ricciTensor (x : s2Domain) (u v : TangentSpace I3 x) :
    (s2Structure r hr).cov.ricciTensor x u v = (-2 / r ^ 2) * (s2Structure r hr).metric x u v := by
  rw [(s2Structure r hr).ricciTensor_eq_of_const_curv x (s2_curvatureTensor r hr x) u v]
  have hdim : (Module.finrank ℝ E3 : ℝ) = 3 := by
    exact_mod_cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  rw [hdim]; ring

/-- Frame components `ρ_{ij}` of the Ricci tensor: `ρ₀₀ = ρ₁₁ = ρ₂₂ = -2 / r²`, others `0`. -/
theorem s2_ricciTensor_frame (x : s2Domain) (i j : Fin 3) :
    (s2Structure r hr).cov.ricciTensor x (s2Frame r hr i x) (s2Frame r hr j x) =
      if i = j then -2 / r ^ 2 else 0 := by
  rw [s2_ricciTensor, s2Structure_metric_frame]; split_ifs <;> ring

/-- `*`-Ricci tensor `Ric*(u, v) = (1 / r²) g(φ u, v)` on `S₂`. -/
theorem s2_starRicciTensor (x : s2Domain) (u v : TangentSpace I3 x) :
    (s2Structure r hr).starRicciTensor x u v =
      (1 / r ^ 2) * (s2Structure r hr).metric x ((s2Structure r hr).φ x u) v := by
  rw [(s2Structure r hr).starRicciTensor_eq_of_const_curv x (s2_curvatureTensor r hr x) u v]; ring

/-- Frame components `ρ*_{ij}` of the `*`-Ricci tensor: `ρ*₁₂ = ρ*₂₁ = 1 / r²`, others `0`. -/
theorem s2_starRicciTensor_frame (x : s2Domain) (i j : Fin 3) :
    (s2Structure r hr).starRicciTensor x (s2Frame r hr i x) (s2Frame r hr j x) =
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 / r ^ 2 else 0 := by
  rw [s2_starRicciTensor]
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    simp [s2Structure_metric_frame]

/-- Scalar curvature `τ = -6 / r²` on `S₂`. -/
theorem s2_scalarCurvature (x : s2Domain) :
    (s2Structure r hr).metric.scalarCurvature (s2Structure r hr).cov x = -6 / r ^ 2 := by
  rw [(s2Structure r hr).scalarCurvature_eq_of_const_curv x (s2_curvatureTensor r hr x)]
  have hdim : (Module.finrank ℝ E3 : ℝ) = 3 := by
    exact_mod_cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  rw [hdim]; ring

/-- The scalar curvature of `S₂` is strictly negative at every point. -/
theorem s2_scalarCurvature_neg (x : s2Domain) :
    (s2Structure r hr).metric.scalarCurvature (s2Structure r hr).cov x < 0 := by
  rw [s2_scalarCurvature]; exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hr)

/-- The `*`-scalar curvature of `S₂` vanishes identically (`τ* = 0`). -/
theorem s2_starScalarCurvature (x : s2Domain) : (s2Structure r hr).starScalarCurvature x = 0 :=
  (s2Structure r hr).starScalarCurvature_eq_zero_of_const_curv x (s2_curvatureTensor r hr x)

/-- The time-like hypersphere `S₂` is `*`-scalar-flat. -/
theorem s2_isStarScalarFlat : (s2Structure r hr).IsStarScalarFlat :=
  (s2Structure r hr).isStarScalarFlat_iff.mpr (s2_starScalarCurvature r hr)

/-- Every non-degenerate tangent 2-plane of `S₂` has constant negative sectional curvature
`k = -1 / r²`. -/
theorem s2_sectionalCurvature (x : s2Domain) {u v : TangentSpace I3 x}
    (hnd : (s2Structure r hr).metric.IsNonDegeneratePlane x u v) :
    (s2Structure r hr).metric.sectionalCurvature (s2Structure r hr).cov x u v = -1 / r ^ 2 :=
  (s2Structure r hr).sectionalCurvature_eq_of_const_curv x (s2_curvatureTensor r hr x) hnd

/-- Basic sectional curvatures `k₀₁ = k₀₂ = k₁₂ = -1 / r²` along the orthonormal frame. -/
theorem s2_sectionalCurvature_frame (x : s2Domain) {i j : Fin 3} (hij : i ≠ j) :
    (s2Structure r hr).metric.sectionalCurvature (s2Structure r hr).cov x
      (s2Frame r hr i x) (s2Frame r hr j x) = -1 / r ^ 2 := by
  refine s2_sectionalCurvature r hr x ?_
  rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff,
    ContMDiffNondegenerateMetric.planeDisc_def,
    s2Structure_metric_frame, s2Structure_metric_frame, s2Structure_metric_frame]
  simp [hij]

/-! ### 6. Proposition, Main Characterization Theorem, and Non-Vacuity Witness -/

/-- **Proposition (Section 4)**: `(S₂, φ, ξ, η, g)` is a 3-dimensional almost paracontact almost
paracomplex Riemannian manifold equipped with the pullback Lorentzian metric and orthonormal
`φ`-frame `{e₀, e₁, e₂}`. -/
theorem s2_proposition :
    Module.finrank ℝ E3 = 3 ∧
    2 * (s2Structure r hr).halfDim + 1 = 3 ∧
    (∀ x : s2Domain, ((s2Structure r hr).toParacontact x).IsPhiBasis3
      ((s2Structure r hr).metric x).toBilinForm (s2FrameBasis r hr x)) ∧
    (∀ (x : s2Domain) (v w : TangentSpace I3 x), (s2Structure r hr).metric x v w =
      minkowskiInner31 (fderiv ℝ (s2Param r) x.1 v) (fderiv ℝ (s2Param r) x.1 w)) :=
  ⟨finrank_euclideanSpace_fin, by rw [s2Structure_halfDim],
    s2Structure_isPhiBasis3 r hr, s2Structure_metric_eq_pullback r hr⟩

/-- **Main characterization theorem for the time-like hypersphere `S₂` in Minkowski 4-space**:
for every radius `r > 0`, `(S₂, φ, ξ, η, g)` belongs strictly to `𝓕₅ ⊕ 𝓕₉`, has closed `η` and
geodesic `ξ`, has negative scalar curvature, is `*`-scalar-flat, and is a space-form of constant
negative sectional curvature `-1 / r² < 0`. -/
theorem s2_main_theorem :
    ((s2Structure r hr).IsInClassSet {4, 8} ∧
      ¬ (s2Structure r hr).IsBasicClass 4 ∧
      ¬ (s2Structure r hr).IsBasicClass 8) ∧
    ((s2Structure r hr).IsClosedEta ∧ (s2Structure r hr).IsGeodesicReeb) ∧
    (∀ x : s2Domain, (s2Structure r hr).metric.scalarCurvature (s2Structure r hr).cov x < 0) ∧
    (s2Structure r hr).IsStarScalarFlat ∧
    (-1 / r ^ 2 < 0 ∧ ∀ (x : s2Domain) (u v : TangentSpace I3 x),
      (s2Structure r hr).metric.IsNonDegeneratePlane x u v →
        (s2Structure r hr).metric.sectionalCurvature (s2Structure r hr).cov x u v =
          -1 / r ^ 2) :=
  ⟨s2_class_F5_F9_strict r hr,
   ⟨s2_isClosedEta r hr, s2_isGeodesicReeb r hr⟩,
   s2_scalarCurvature_neg r hr,
   s2_isStarScalarFlat r hr,
   ⟨div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hr),
    fun x _ _ hnd ↦ s2_sectionalCurvature r hr x hnd⟩⟩

end S2Geometry

/-- Counterexample to the sign omission in the displayed frame normalization of Section 4: at
`r = 1` and `u = (-1, 0, 0) ∈ s2Domain`, the positive-root normalization `(|⟨∂₁, ∂₁⟩|)^(-1/2) ∂₁`
is not equal to `(r sinh u⁰)⁻¹ ∂₁`. -/
theorem s2_frame_sign_counterexample :
    let u : E3 := -stdBasis3 0
    let d1 := fderiv ℝ (s2Param 1) u (stdBasis3 1)
    u ∈ s2Domain ∧
    (Real.sqrt |minkowskiInner31 d1 d1|)⁻¹ • d1 ≠ (1 * Real.sinh (u 0))⁻¹ • d1 := by
  intro u d1
  have hu0 : u 0 = -1 := by simp [u, stdBasis3_apply]
  refine ⟨by simp [mem_s2Domain_iff, hu0], fun heq ↦ ?_⟩
  have hinner : minkowskiInner31 d1 d1 = Real.sinh (-1) ^ 2 := by
    dsimp only [d1]; rw [(fderiv_s2Param_minkowskiInner31_stdBasis3 1 u).2.1, hu0]; ring
  have hsqrt : Real.sqrt |minkowskiInner31 d1 d1| = -Real.sinh (-1) := by
    have hneg : Real.sinh (-1) < 0 := by
      rw [Real.sinh_neg]; exact neg_lt_zero.mpr (Real.sinh_pos_iff.mpr one_pos)
    rw [hinner, abs_sq, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
  have hd1 : d1 1 = Real.sinh (-1) := by
    dsimp only [d1]; rw [fderiv_s2Param_stdBasis3_one]
    have hu1 : u 1 = 0 := by simp [u, stdBasis3_apply]
    simp [hu0, hu1]
  have h1 := congrArg (fun v : Fin 4 → ℝ ↦ v 1) heq
  simp only [Pi.smul_apply, smul_eq_mul, hsqrt, hu0, hd1, one_mul] at h1
  norm_num at h1

/-- Sharp sign correction for `e₁` on `S₂`: on `u⁰ > 0` the positive-root normalization coincides
with `(r sinh u⁰)⁻¹ ∂₁`, while on `u⁰ < 0` it equals `-((r sinh u⁰)⁻¹ ∂₁)`. -/
theorem s2_unsigned_frame_sign {r : ℝ} (hr : 0 < r) (x : s2Domain) :
    let d1 := fderiv ℝ (s2Param r) x.1 (stdBasis3 1)
    (Real.sqrt |minkowskiInner31 d1 d1|)⁻¹ • d1 =
      if 0 < x.1 0 then (r * Real.sinh (x.1 0))⁻¹ • d1
      else -((r * Real.sinh (x.1 0))⁻¹ • d1) := by
  intro d1
  have hinner : minkowskiInner31 d1 d1 = (r * Real.sinh (x.1 0)) ^ 2 := by
    dsimp only [d1]; rw [(fderiv_s2Param_minkowskiInner31_stdBasis3 r x.1).2.1]; ring
  have hsqrt : Real.sqrt |minkowskiInner31 d1 d1| = |r * Real.sinh (x.1 0)| := by
    rw [hinner, abs_sq, Real.sqrt_sq_eq_abs]
  rw [hsqrt]
  rcases lt_or_gt_of_ne x.2 with hneg | hpos
  · have hsh : Real.sinh (x.1 0) < 0 := by
      have hp : 0 < Real.sinh (-(x.1 0)) := Real.sinh_pos_iff.mpr (neg_pos.mpr hneg)
      rw [Real.sinh_neg] at hp; exact neg_pos.mp hp
    have hlt : r * Real.sinh (x.1 0) < 0 := mul_neg_of_pos_of_neg hr hsh
    simp only [not_lt.mpr hneg.le, ↓reduceIte, abs_of_neg hlt, inv_neg, neg_smul]
  · have hgt : 0 < r * Real.sinh (x.1 0) := mul_pos hr (Real.sinh_pos_iff.mpr hpos)
    simp only [hpos, ↓reduceIte, abs_of_pos hgt]

/-- Joint intended-domain non-vacuity witness at radius `r = 1` and base point `(1, 0, 0) ∈ S₂`. -/
theorem s2_witness :
    minkowskiPermEquiv (s2Param 1 s2BasePoint.1) ∈ pseudoHyperbolicHypersphere 0 1 ∧
    (s2Structure 1 zero_lt_one).component 4 s2BasePoint
        (s2Frame 1 zero_lt_one 1 s2BasePoint) (s2Frame 1 zero_lt_one 0 s2BasePoint)
        (s2Frame 1 zero_lt_one 2 s2BasePoint) ≠ 0 ∧
    (s2Structure 1 zero_lt_one).component 8 s2BasePoint
        (s2Frame 1 zero_lt_one 1 s2BasePoint) (s2Frame 1 zero_lt_one 0 s2BasePoint)
        (s2Frame 1 zero_lt_one 2 s2BasePoint) ≠ 0 ∧
    (s2Structure 1 zero_lt_one).metric.scalarCurvature (s2Structure 1 zero_lt_one).cov
        s2BasePoint = -6 ∧
    (s2Structure 1 zero_lt_one).starScalarCurvature s2BasePoint = 0 ∧
    (s2Structure 1 zero_lt_one).metric.sectionalCurvature (s2Structure 1 zero_lt_one).cov
        s2BasePoint (s2Frame 1 zero_lt_one 0 s2BasePoint)
        (s2Frame 1 zero_lt_one 1 s2BasePoint) = -1 :=
  ⟨s2Param_mem_pseudoHyperbolicHypersphere 1 s2BasePoint.1,
   (s2_component_four_eq_half_thetaStar_ne_zero 1 zero_lt_one s2BasePoint).2,
   s2_component_eight_ne_zero 1 zero_lt_one s2BasePoint,
   by rw [s2_scalarCurvature]; norm_num,
   s2_starScalarCurvature 1 zero_lt_one s2BasePoint,
   by rw [s2_sectionalCurvature_frame 1 zero_lt_one s2BasePoint (by decide)]; norm_num⟩

end Papers.arxiv_2012_00523
