module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achilles D. Speliotopoulos, "Constrained
   Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian
   Mechanics", arXiv:2006.02614 (v1), https://arxiv.org/abs/2006.02614, DOI:
   https://doi.org/10.1088/2399-6528/ab923c. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Radial Unit Vectors, Angular Projectors, and Conformal Tensors

This module develops the coordinate-free algebra, geometry, Fréchet differential calculus, and
Euclidean dimensional witnesses for the radial unit vector $\widehat{q} = \|q\|^{-1} q$, the
orthogonal angular projector $\Pi(q) = I - \widehat{q} \otimes \widehat{q}$, and the conformal
tensor $\tau(q) = I + \widehat{q} \otimes \widehat{q}$ on a real inner product space `E`, under
standard Lean axioms.

## Main declarations

- `radialUnit`: unit radial vector `‖q‖⁻¹ • q`, with homogeneity (`radialUnit_smul_pos`), unit norm
  (`norm_radialUnit`), self-pairing (`inner_radialUnit_self`), and reconstruction
  (`norm_smul_radialUnit`).
- `angularProj`: orthogonal projector `ContinuousLinearMap.id ℝ E -
  (innerSL ℝ (radialUnit q)).smulRight (radialUnit q)` onto `(ℝ ∙ q)ᗮ`, together with
  self-adjointness (`inner_angularProj_left`), idempotence (`angularProj_comp_angularProj`,
  `angularProj_angularProj`), scale invariance (`angularProj_smul_ne_zero`), kernel/range and
  `IsCompl` decompositions (`mem_ker_angularProj_iff`, `isCompl_ker_range_angularProj`),
  `Module.finrank` formulas (`finrank_ker_angularProj`, `finrank_range_angularProj`), and
  two-vector Cauchy–Schwarz / non-collinearity identities (`inner_radialUnit_sq_le_one`,
  `norm_angularProj_radialUnit_sq`, `one_sub_inner_radialUnit_sq_pos_iff`).
- `conformalTensor`: operator `ContinuousLinearMap.id ℝ E +
  (innerSL ℝ (radialUnit q)).smulRight (radialUnit q)`, with radial eigenvalue `2`
  (`conformalTensor_radialUnit`), angular fixed-point absorption (`conformalTensor_angularProj`,
  `angularProj_conformalTensor`), scale invariance (`conformalTensor_smul_ne_zero`),
  self-adjointness (`inner_conformalTensor_left`), and the skew two-particle conformal coupling
  rewrite (`conformalCoupling_skew_eq`).
- Punctured-space smoothness and exact Fréchet derivatives on `{q : E | q ≠ 0}` (`isOpen_ne_zero`,
  `hasFDerivAt_norm_of_ne_zero`, `fderiv_norm_of_ne_zero`, `contDiffOn_norm_ne_zero`,
  `hasFDerivAt_inv_norm`, `hasFDerivAt_inv_norm_sq`, `hasFDerivAt_radialUnit`, `fderiv_radialUnit`,
  `contDiffOn_radialUnit`, `hasDerivAt_radialUnit`, `norm_sq_deriv_radialUnit`,
  `hasFDerivAt_inner_radialUnit`, `fderiv_inner_radialUnit`, `hasFDerivAt_angularProj_apply`,
  `hasFDerivAt_conformalTensor_apply`, `contDiffOn_angularProj`, `contDiffOn_conformalTensor`,
  `hasFDerivAt_inner_angularProj`, `hasFDerivAt_conformalKinetic`, `fderiv_conformalKinetic`,
  `hasFDerivAt_conformalTensor_div_norm`, `fderiv_conformalTensor_div_norm`,
  `isOpen_conformalReparamCone`, `hasFDerivAt_sqrt_angularProj_div_norm`,
  `fderiv_sqrt_angularProj_div_norm`, `contDiffOn_sqrt_angularProj_div_norm`).
- Concrete `EuclideanSpace ℝ (Fin D)` dimensional witnesses (`exists_orthogonal_ne_zero` for
  `2 ≤ D` and `exists_two_orthogonal_ne_zero` for `3 ≤ D`).

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`, `\label{Exam}`,
lines 2394–2986):
- Radial unit vector $\widehat{q}$ and angular projector $\Pi_{ab}(q) = \delta_{ab} -
  \widehat{q}_a \widehat{q}_b$ (lines 2408, 2419, `\label{energy1}`, `\label{energy2}`):
  `radialUnit`, `angularProj`, `norm_sq_deriv_radialUnit`, `hasFDerivAt_conformalKinetic`.
- Two-particle non-collinearity factor $1 - (\widehat{q}_1 \cdot \widehat{q}_2)^2$ and conformal
  tensor $\tau_{ab}(q) = \delta_{ab} + \widehat{q}_a \widehat{q}_b$ (`\label{u2}`, `\label{mom}`,
  lines 2636, 2786, 2809, 2816–2830): `conformalTensor`, `conformalCoupling_skew_eq`,
  `one_sub_inner_radialUnit_sq_pos_iff`, `hasFDerivAt_conformalTensor_div_norm`.
- Conformal and time-reparametrization invariant square-root density
  $\sqrt{s\, v \cdot \Pi(q) \cdot v} / |q|$ (lines 2910–2931):
  `hasFDerivAt_sqrt_angularProj_div_norm`, `contDiffOn_sqrt_angularProj_div_norm`.

## Formalization notes

None for the algebraic and calculus lemmas in this module. Note a typographical omission of the
exponent `2` in the denominator of Eq. (140) (line 2786 writes $1 - (\widehat{q}_1 \cdot
\widehat{q}_2)$, whereas lines 2809 and 2900 write $1 - (\widehat{q}_1 \cdot \widehat{q}_2)^2$,
whose positivity is characterized by `one_sub_inner_radialUnit_sq_pos_iff`).
-/

public section

namespace Papers.arxiv_2006_02614

open ContinuousLinearMap
open scoped InnerProductSpace ContDiff

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Unit radial vector -/

/-- The unit radial vector `‖q‖⁻¹ • q` associated to `q : E` (equal to `0` at `q = 0`). -/
noncomputable def radialUnit (q : E) : E :=
  ‖q‖⁻¹ • q

/-- Explicit formula for `radialUnit`. -/
theorem radialUnit_def (q : E) : radialUnit q = ‖q‖⁻¹ • q := by
  rfl

@[simp]
theorem radialUnit_zero : radialUnit (0 : E) = 0 := by
  simp [radialUnit]

@[simp]
theorem radialUnit_eq_zero_iff {q : E} : radialUnit q = 0 ↔ q = 0 := by
  simp [radialUnit]

theorem radialUnit_ne_zero {q : E} (hq : q ≠ 0) : radialUnit q ≠ 0 :=
  radialUnit_eq_zero_iff.not.mpr hq

@[simp]
theorem radialUnit_neg (q : E) : radialUnit (-q) = -radialUnit q := by
  simp [radialUnit]

/-- Scaling law for `radialUnit` under an arbitrary real scalar `c`. -/
theorem radialUnit_smul (c : ℝ) (q : E) :
    radialUnit (c • q) = (|c|⁻¹ * c) • radialUnit q := by
  rw [radialUnit, radialUnit, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul, smul_smul]
  ring_nf

/-- Positive scalar homogeneity of `radialUnit`. -/
@[simp]
theorem radialUnit_smul_pos {c : ℝ} (hc : 0 < c) (q : E) :
    radialUnit (c • q) = radialUnit q := by
  rw [radialUnit_smul, abs_of_pos hc, inv_mul_cancel₀ hc.ne', one_smul]

/-- Negative scalar anti-homogeneity of `radialUnit`. -/
theorem radialUnit_smul_neg {c : ℝ} (hc : c < 0) (q : E) :
    radialUnit (c • q) = -radialUnit q := by
  rw [radialUnit_smul, abs_of_neg hc]
  have hval : (-c)⁻¹ * c = -1 := by
    rw [inv_neg, neg_mul, inv_mul_cancel₀ hc.ne]
  rw [hval, neg_one_smul]

/-- For `q ≠ 0`, `radialUnit q` has unit norm. -/
@[simp]
theorem norm_radialUnit {q : E} (hq : q ≠ 0) : ‖radialUnit q‖ = 1 := by
  rw [radialUnit, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

/-- For every `q : E`, `‖radialUnit q‖ ≤ 1`. -/
theorem norm_radialUnit_le_one (q : E) : ‖radialUnit q‖ ≤ 1 := by
  by_cases hq : q = 0 <;> simp [hq]

/-- For `q ≠ 0`, `radialUnit q` has unit inner product with itself. -/
theorem inner_radialUnit_self {q : E} (hq : q ≠ 0) :
    ⟪radialUnit q, radialUnit q⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_radialUnit hq, one_pow]

/-- Left inner product with `radialUnit q`. -/
theorem inner_radialUnit_left (q v : E) :
    ⟪radialUnit q, v⟫_ℝ = ‖q‖⁻¹ * ⟪q, v⟫_ℝ := by
  rw [radialUnit, real_inner_smul_left]

/-- Right inner product with `radialUnit q`. -/
theorem inner_radialUnit_right (u q : E) :
    ⟪u, radialUnit q⟫_ℝ = ‖q‖⁻¹ * ⟪u, q⟫_ℝ := by
  rw [radialUnit, real_inner_smul_right]

@[simp]
theorem inner_radialUnit_self_right (q : E) : ⟪radialUnit q, q⟫_ℝ = ‖q‖ := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [inner_radialUnit_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq), one_mul]

@[simp]
theorem inner_self_radialUnit (q : E) : ⟪q, radialUnit q⟫_ℝ = ‖q‖ := by
  rw [real_inner_comm, inner_radialUnit_self_right]

/-- Reconstructing `q` as `‖q‖ • radialUnit q` (valid for all `q : E`, including `q = 0`). -/
@[simp]
theorem norm_smul_radialUnit (q : E) : ‖q‖ • radialUnit q = q := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [radialUnit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_smul]

@[simp]
theorem radialUnit_radialUnit (q : E) : radialUnit (radialUnit q) = radialUnit q := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [radialUnit_def, norm_radialUnit hq, inv_one, one_smul]

/-! ### Orthogonal angular projector -/

/-- The angular projector `Π(q) = I - q̂ ⊗ q̂` onto the orthogonal complement of `q`
(equal to `ContinuousLinearMap.id ℝ E` at `q = 0`). -/
noncomputable def angularProj (q : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ (radialUnit q)).smulRight (radialUnit q)

/-- Explicit operator formula for `angularProj`. -/
theorem angularProj_def (q : E) :
    angularProj q =
      ContinuousLinearMap.id ℝ E - (innerSL ℝ (radialUnit q)).smulRight (radialUnit q) := by
  rfl

/-- Evaluation of `angularProj q` on a vector `v`. -/
theorem angularProj_apply (q v : E) :
    angularProj q v = v - ⟪radialUnit q, v⟫_ℝ • radialUnit q := by
  rfl

@[simp]
theorem angularProj_zero : angularProj (0 : E) = ContinuousLinearMap.id ℝ E := by
  ext v
  simp [angularProj_apply]

/-- `angularProj q` is symmetric (self-adjoint) with respect to the real inner product. -/
theorem inner_angularProj_left (q u v : E) :
    ⟪angularProj q u, v⟫_ℝ = ⟪u, angularProj q v⟫_ℝ := by
  simp only [angularProj_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm u (radialUnit q), mul_comm]

/-- Annihilation of `radialUnit q` by `angularProj q`. -/
@[simp]
theorem angularProj_radialUnit (q : E) : angularProj q (radialUnit q) = 0 := by
  by_cases hq : q = 0 <;> simp [angularProj_apply, hq]

/-- Annihilation of `q` by `angularProj q`. -/
@[simp]
theorem angularProj_self (q : E) : angularProj q q = 0 := by
  rw [angularProj_apply, inner_radialUnit_self_right, norm_smul_radialUnit, sub_self]

@[simp]
theorem inner_radialUnit_angularProj (q v : E) : ⟪radialUnit q, angularProj q v⟫_ℝ = 0 := by
  rw [← inner_angularProj_left, angularProj_radialUnit, inner_zero_left]

@[simp]
theorem inner_angularProj_radialUnit (q v : E) : ⟪angularProj q v, radialUnit q⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_radialUnit_angularProj]

@[simp]
theorem inner_self_angularProj (q v : E) : ⟪q, angularProj q v⟫_ℝ = 0 := by
  rw [← inner_angularProj_left, angularProj_self, inner_zero_left]

@[simp]
theorem inner_angularProj_self_right (q v : E) : ⟪angularProj q v, q⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_angularProj]

/-- Idempotence of `angularProj q` evaluated on vectors. -/
@[simp]
theorem angularProj_angularProj (q v : E) :
    angularProj q (angularProj q v) = angularProj q v := by
  rw [angularProj_apply, inner_radialUnit_angularProj, zero_smul, sub_zero]

/-- Operator idempotence of `angularProj q`. -/
@[simp]
theorem angularProj_comp_angularProj (q : E) :
    (angularProj q).comp (angularProj q) = angularProj q := by
  ext v
  exact angularProj_angularProj q v

/-- Quadratic-form idempotence of `angularProj q`. -/
theorem inner_angularProj_self (q v : E) :
    ⟪angularProj q v, angularProj q v⟫_ℝ = ⟪v, angularProj q v⟫_ℝ := by
  rw [inner_angularProj_left, angularProj_angularProj]

/-- `‖angularProj q v‖ ^ 2` equals the quadratic form `⟪v, angularProj q v⟫_ℝ`. -/
theorem norm_angularProj_sq (q v : E) :
    ‖angularProj q v‖ ^ 2 = ⟪v, angularProj q v⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_angularProj_self]

/-- Nonnegativity of the quadratic form `⟪v, angularProj q v⟫_ℝ`. -/
theorem inner_angularProj_nonneg (q v : E) : 0 ≤ ⟪v, angularProj q v⟫_ℝ := by
  rw [← norm_angularProj_sq]
  exact sq_nonneg _

/-- Pythagorean expansion `⟪v, angularProj q v⟫_ℝ = ‖v‖ ^ 2 - ⟪radialUnit q, v⟫_ℝ ^ 2`. -/
theorem inner_angularProj_eq_norm_sq_sub (q v : E) :
    ⟪v, angularProj q v⟫_ℝ = ‖v‖ ^ 2 - ⟪radialUnit q, v⟫_ℝ ^ 2 := by
  rw [angularProj_apply, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
    real_inner_comm v (radialUnit q)]
  ring

/-- Scale invariance of `angularProj` under any nonzero real scalar `c ≠ 0`. -/
@[simp]
theorem angularProj_smul_ne_zero {c : ℝ} (hc : c ≠ 0) (q : E) :
    angularProj (c • q) = angularProj q := by
  ext v
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · simp [angularProj_apply, radialUnit_smul_neg hlt]
  · simp [angularProj_apply, radialUnit_smul_pos hgt]

@[simp]
theorem angularProj_neg (q : E) : angularProj (-q) = angularProj q := by
  simpa using angularProj_smul_ne_zero (c := -1) (by norm_num) q

/-- Characterization of vectors annihilated by `angularProj q`. -/
theorem angularProj_eq_zero_iff (q v : E) :
    angularProj q v = 0 ↔ ∃ c : ℝ, v = c • radialUnit q := by
  refine ⟨fun hv ↦ ⟨⟪radialUnit q, v⟫_ℝ, sub_eq_zero.mp hv⟩, ?_⟩
  rintro ⟨c, rfl⟩
  rw [map_smul, angularProj_radialUnit, smul_zero]

/-- Exact characterization of the kernel of `angularProj q` as the radial line
`ℝ ∙ radialUnit q`. -/
theorem mem_ker_angularProj_iff (q v : E) :
    v ∈ LinearMap.ker (angularProj q).toLinearMap ↔ ∃ c : ℝ, v = c • radialUnit q := by
  simpa [LinearMap.mem_ker] using angularProj_eq_zero_iff q v

/-- Submodule equality `ker (angularProj q) = ℝ ∙ radialUnit q`. -/
theorem ker_angularProj (q : E) :
    LinearMap.ker (angularProj q).toLinearMap = ℝ ∙ radialUnit q := by
  ext v
  rw [mem_ker_angularProj_iff, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- Characterization of fixed points of `angularProj q` via orthogonality to `radialUnit q`. -/
theorem angularProj_eq_self_iff (q v : E) :
    angularProj q v = v ↔ ⟪radialUnit q, v⟫_ℝ = 0 := by
  refine ⟨fun hv ↦ by rw [← hv, inner_radialUnit_angularProj], fun hv ↦ ?_⟩
  rw [angularProj_apply, hv, zero_smul, sub_zero]

/-- Exact characterization of the range of `angularProj q`. -/
theorem mem_range_angularProj_iff (q v : E) :
    v ∈ LinearMap.range (angularProj q).toLinearMap ↔ ⟪radialUnit q, v⟫_ℝ = 0 := by
  rw [← angularProj_eq_self_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ angularProj_angularProj q u, fun hv ↦ ⟨v, hv⟩⟩

/-- Direct-sum complement decomposition `E = ker (angularProj q) ⊕ range (angularProj q)`. -/
theorem isCompl_ker_range_angularProj (q : E) :
    IsCompl (LinearMap.ker (angularProj q).toLinearMap)
      (LinearMap.range (angularProj q).toLinearMap) := by
  refine IsCompl.of_eq ?_ ?_
  · ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      LinearMap.mem_range, Submodule.mem_bot]
    refine ⟨?_, fun hv ↦ ⟨by simp [hv], 0, by simp [hv]⟩⟩
    rintro ⟨hker, u, rfl⟩
    rwa [angularProj_angularProj] at hker
  · ext v
    simp only [Submodule.mem_top, iff_true]
    have hmem : v - angularProj q v ∈ LinearMap.ker (angularProj q).toLinearMap := by
      simp [LinearMap.mem_ker]
    have hrng : angularProj q v ∈ LinearMap.range (angularProj q).toLinearMap := ⟨v, rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hmem hrng

/-- For `q ≠ 0`, the kernel of `angularProj q` is `1`-dimensional. -/
theorem finrank_ker_angularProj {q : E} (hq : q ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (angularProj q).toLinearMap) = 1 := by
  rw [ker_angularProj]
  exact finrank_span_singleton (radialUnit_ne_zero hq)

/-- On a finite-dimensional real inner product space, `range (angularProj q)` has dimension
`Module.finrank ℝ E - 1` for `q ≠ 0`. -/
theorem finrank_range_angularProj [FiniteDimensional ℝ E] {q : E} (hq : q ≠ 0) :
    Module.finrank ℝ (LinearMap.range (angularProj q).toLinearMap) =
      Module.finrank ℝ E - 1 := by
  have hsum := Submodule.finrank_add_eq_of_isCompl (isCompl_ker_range_angularProj q)
  rw [finrank_ker_angularProj hq] at hsum
  omega

/-! ### Conformal tensor -/

/-- The conformal tensor `τ(q) = I + q̂ ⊗ q̂` on a real inner product space `E`
(equal to `ContinuousLinearMap.id ℝ E` at `q = 0`). -/
noncomputable def conformalTensor (q : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (innerSL ℝ (radialUnit q)).smulRight (radialUnit q)

/-- Explicit operator formula for `conformalTensor`. -/
theorem conformalTensor_def (q : E) :
    conformalTensor q =
      ContinuousLinearMap.id ℝ E + (innerSL ℝ (radialUnit q)).smulRight (radialUnit q) := by
  rfl

/-- Evaluation of `conformalTensor q` on a vector `v`. -/
theorem conformalTensor_apply (q v : E) :
    conformalTensor q v = v + ⟪radialUnit q, v⟫_ℝ • radialUnit q := by
  rfl

@[simp]
theorem conformalTensor_zero : conformalTensor (0 : E) = ContinuousLinearMap.id ℝ E := by
  ext v
  simp [conformalTensor_apply]

/-- Operator sum `angularProj q + conformalTensor q = 2 • id`. -/
theorem angularProj_add_conformalTensor (q : E) :
    angularProj q + conformalTensor q = (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
  ext v
  simp only [add_apply, ContinuousLinearMap.id_apply, angularProj_apply, conformalTensor_apply,
    two_smul]
  abel

/-- Decomposition
`conformalTensor q v = angularProj q v + (2 * ⟪radialUnit q, v⟫_ℝ) • radialUnit q`. -/
theorem conformalTensor_eq_angularProj_add (q v : E) :
    conformalTensor q v = angularProj q v + (2 * ⟪radialUnit q, v⟫_ℝ) • radialUnit q := by
  rw [conformalTensor_apply, angularProj_apply]
  module

/-- `radialUnit q` is an eigenvector of `conformalTensor q` with eigenvalue `2`. -/
@[simp]
theorem conformalTensor_radialUnit (q : E) :
    conformalTensor q (radialUnit q) = (2 : ℝ) • radialUnit q := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [conformalTensor_apply, inner_radialUnit_self hq, one_smul, two_smul]

@[simp]
theorem conformalTensor_self (q : E) : conformalTensor q q = (2 : ℝ) • q := by
  rw [conformalTensor_apply, inner_radialUnit_self_right, norm_smul_radialUnit, two_smul]

/-- `conformalTensor q` acts as the identity on `range (angularProj q)`. -/
@[simp]
theorem conformalTensor_angularProj (q v : E) :
    conformalTensor q (angularProj q v) = angularProj q v := by
  rw [conformalTensor_apply, inner_radialUnit_angularProj, zero_smul, add_zero]

/-- `angularProj q` absorbs `conformalTensor q` on the right. -/
@[simp]
theorem angularProj_conformalTensor (q v : E) :
    angularProj q (conformalTensor q v) = angularProj q v := by
  rw [conformalTensor_apply, map_add, map_smul, angularProj_radialUnit, smul_zero, add_zero]

@[simp]
theorem conformalTensor_comp_angularProj (q : E) :
    (conformalTensor q).comp (angularProj q) = angularProj q := by
  ext v
  exact conformalTensor_angularProj q v

@[simp]
theorem angularProj_comp_conformalTensor (q : E) :
    (angularProj q).comp (conformalTensor q) = angularProj q := by
  ext v
  exact angularProj_conformalTensor q v

/-- Scale invariance of `conformalTensor` under any nonzero real scalar `c ≠ 0`. -/
@[simp]
theorem conformalTensor_smul_ne_zero {c : ℝ} (hc : c ≠ 0) (q : E) :
    conformalTensor (c • q) = conformalTensor q := by
  ext v
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · simp [conformalTensor_apply, radialUnit_smul_neg hlt]
  · simp [conformalTensor_apply, radialUnit_smul_pos hgt]

@[simp]
theorem conformalTensor_neg (q : E) : conformalTensor (-q) = conformalTensor q := by
  simpa using conformalTensor_smul_ne_zero (c := -1) (by norm_num) q

/-- Self-adjointness of `conformalTensor q` with respect to the real inner product. -/
theorem inner_conformalTensor_left (q u v : E) :
    ⟪conformalTensor q u, v⟫_ℝ = ⟪u, conformalTensor q v⟫_ℝ := by
  simp only [conformalTensor_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm u (radialUnit q), mul_comm]

@[simp]
theorem inner_radialUnit_conformalTensor (q v : E) :
    ⟪radialUnit q, conformalTensor q v⟫_ℝ = 2 * ⟪radialUnit q, v⟫_ℝ := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [← inner_conformalTensor_left, conformalTensor_radialUnit, real_inner_smul_left]

@[simp]
theorem inner_conformalTensor_radialUnit (q v : E) :
    ⟪conformalTensor q v, radialUnit q⟫_ℝ = 2 * ⟪radialUnit q, v⟫_ℝ := by
  rw [real_inner_comm, inner_radialUnit_conformalTensor]

/-- Algebraic rewrite of the skew two-particle conformal interaction term in terms of
`conformalTensor` for `q₁ ≠ 0` and `q₂ ≠ 0`. -/
theorem conformalCoupling_skew_eq {q₁ q₂ : E} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (v₁ v₂ : E) :
    ⟪‖q₂‖⁻¹ • q₁, ‖q₁‖⁻¹ • v₂ - ((‖q₁‖ ^ 2)⁻¹ * ⟪radialUnit q₁, v₁⟫_ℝ) • q₂⟫_ℝ -
        ⟪‖q₁‖⁻¹ • q₂, ‖q₂‖⁻¹ • v₁ - ((‖q₂‖ ^ 2)⁻¹ * ⟪radialUnit q₂, v₂⟫_ℝ) • q₁⟫_ℝ =
      ⟪radialUnit q₁, conformalTensor q₂ v₂⟫_ℝ / ‖q₂‖ -
        ⟪radialUnit q₂, conformalTensor q₁ v₁⟫_ℝ / ‖q₁‖ := by
  have hnq₁ : ‖q₁‖ ≠ 0 := norm_ne_zero_iff.mpr hq₁
  have hnq₂ : ‖q₂‖ ≠ 0 := norm_ne_zero_iff.mpr hq₂
  simp only [conformalTensor_apply, inner_sub_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_radialUnit_left, inner_radialUnit_right]
  rw [real_inner_comm q₂ q₁]
  field_simp [hnq₁, hnq₂]
  ring

/-! ### Two-vector Cauchy–Schwarz and non-collinearity identities -/

/-- Cauchy–Schwarz bound `⟪radialUnit q₁, radialUnit q₂⟫_ℝ ^ 2 ≤ 1`. -/
theorem inner_radialUnit_sq_le_one (q₁ q₂ : E) :
    ⟪radialUnit q₁, radialUnit q₂⟫_ℝ ^ 2 ≤ 1 := by
  have hle : |⟪radialUnit q₁, radialUnit q₂⟫_ℝ| ≤ 1 := by
    refine (abs_real_inner_le_norm (radialUnit q₁) (radialUnit q₂)).trans ?_
    simpa using mul_le_mul (norm_radialUnit_le_one q₁) (norm_radialUnit_le_one q₂)
      (norm_nonneg _) zero_le_one
  calc ⟪radialUnit q₁, radialUnit q₂⟫_ℝ ^ 2
      = |⟪radialUnit q₁, radialUnit q₂⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = 1 := one_pow 2

/-- Squared norm of `angularProj q₁ (radialUnit q₂)` for `q₂ ≠ 0`. -/
theorem norm_angularProj_radialUnit_sq (q₁ : E) {q₂ : E} (hq₂ : q₂ ≠ 0) :
    ‖angularProj q₁ (radialUnit q₂)‖ ^ 2 = 1 - ⟪radialUnit q₁, radialUnit q₂⟫_ℝ ^ 2 := by
  rw [norm_angularProj_sq, inner_angularProj_eq_norm_sq_sub, norm_radialUnit hq₂, one_pow]

/-- Positivity of `1 - ⟪radialUnit q₁, radialUnit q₂⟫_ℝ ^ 2` is equivalent to non-collinearity
`angularProj q₁ q₂ ≠ 0` when `q₂ ≠ 0`. -/
theorem one_sub_inner_radialUnit_sq_pos_iff (q₁ : E) {q₂ : E} (hq₂ : q₂ ≠ 0) :
    0 < 1 - ⟪radialUnit q₁, radialUnit q₂⟫_ℝ ^ 2 ↔ angularProj q₁ q₂ ≠ 0 := by
  rw [← norm_angularProj_radialUnit_sq q₁ hq₂, sq_pos_iff, norm_ne_zero_iff, radialUnit_def,
    map_smul, smul_ne_zero_iff]
  simp [hq₂]

end Algebra

section OpenPunctured

variable {E : Type*} [NormedAddCommGroup E]

/-- The punctured space `{q : E | q ≠ 0}` is open. -/
theorem isOpen_ne_zero : IsOpen {q : E | q ≠ 0} :=
  isOpen_ne

end OpenPunctured

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fréchet derivative of the norm at `q ≠ 0`: `d‖·‖_q = innerSL ℝ (radialUnit q)`. -/
theorem hasFDerivAt_norm_of_ne_zero {q : E} (hq : q ≠ 0) :
    HasFDerivAt (fun x : E ↦ ‖x‖) (innerSL ℝ (radialUnit q)) q := by
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hraw := ((hasStrictFDerivAt_norm_sq q).hasFDerivAt).sqrt (pow_ne_zero 2 hnq)
  have hfun : (fun y : E ↦ √(‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq (norm_nonneg q)] at hraw
  refine hraw.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, radialUnit_def, real_inner_smul_left, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hnq]

/-- `fderiv` of the norm at `q ≠ 0`. -/
theorem fderiv_norm_of_ne_zero {q : E} (hq : q ≠ 0) :
    fderiv ℝ (fun x : E ↦ ‖x‖) q = innerSL ℝ (radialUnit q) :=
  (hasFDerivAt_norm_of_ne_zero hq).fderiv

/-- Smoothness (`C^∞`) of the norm on `{q : E | q ≠ 0}`. -/
theorem contDiffOn_norm_ne_zero : ContDiffOn ℝ ∞ (fun x : E ↦ ‖x‖) {q : E | q ≠ 0} :=
  contDiffOn_id.norm ℝ fun _ hx ↦ hx

/-- Fréchet derivative of `x ↦ ‖x‖⁻¹` at `q ≠ 0`. -/
theorem hasFDerivAt_inv_norm {q : E} (hq : q ≠ 0) :
    HasFDerivAt (fun x : E ↦ ‖x‖⁻¹) (-(‖q‖ ^ 2)⁻¹ • innerSL ℝ (radialUnit q)) q :=
  (hasDerivAt_inv (norm_ne_zero_iff.mpr hq)).comp_hasFDerivAt q (hasFDerivAt_norm_of_ne_zero hq)

/-- Fréchet derivative of `x ↦ (‖x‖ ^ 2)⁻¹` at `q ≠ 0`. -/
theorem hasFDerivAt_inv_norm_sq {q : E} (hq : q ≠ 0) :
    HasFDerivAt (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (-((2 : ℝ) / ‖q‖ ^ 3) • innerSL ℝ (radialUnit q)) q := by
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hraw :=
    (hasDerivAt_inv (pow_ne_zero 2 hnq)).comp_hasFDerivAt q
      (hasStrictFDerivAt_norm_sq q).hasFDerivAt
  refine hraw.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, inner_radialUnit_left, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp [hnq]

/-- Fréchet derivative of `radialUnit` at `q ≠ 0`: `d(radialUnit)_q = ‖q‖⁻¹ • angularProj q`. -/
theorem hasFDerivAt_radialUnit {q : E} (hq : q ≠ 0) :
    HasFDerivAt radialUnit (‖q‖⁻¹ • angularProj q) q := by
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hraw : HasFDerivAt (fun x : E ↦ ‖x‖⁻¹ • x)
      (‖q‖⁻¹ • ContinuousLinearMap.id ℝ E +
        (-(‖q‖ ^ 2)⁻¹ • innerSL ℝ (radialUnit q)).smulRight q) q :=
    (hasFDerivAt_inv_norm hq).smul (hasFDerivAt_id q)
  refine hraw.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, angularProj_apply, smul_sub,
    smul_eq_mul]
  have hq_eq : (-(‖q‖ ^ 2)⁻¹ * ⟪radialUnit q, v⟫_ℝ) • q =
      -((‖q‖⁻¹ * ⟪radialUnit q, v⟫_ℝ) • radialUnit q) := by
    calc (-(‖q‖ ^ 2)⁻¹ * ⟪radialUnit q, v⟫_ℝ) • q
        = (-(‖q‖ ^ 2)⁻¹ * ⟪radialUnit q, v⟫_ℝ) • (‖q‖ • radialUnit q) := by
          rw [norm_smul_radialUnit]
      _ = ((-(‖q‖ ^ 2)⁻¹ * ⟪radialUnit q, v⟫_ℝ) * ‖q‖) • radialUnit q := by rw [smul_smul]
      _ = (-(‖q‖⁻¹ * ⟪radialUnit q, v⟫_ℝ)) • radialUnit q := by congr 1; field_simp [hnq]
      _ = -((‖q‖⁻¹ * ⟪radialUnit q, v⟫_ℝ) • radialUnit q) := neg_smul _ _
  rw [hq_eq, smul_smul, sub_eq_add_neg]

/-- `fderiv` of `radialUnit` at `q ≠ 0`. -/
theorem fderiv_radialUnit {q : E} (hq : q ≠ 0) :
    fderiv ℝ radialUnit q = ‖q‖⁻¹ • angularProj q :=
  (hasFDerivAt_radialUnit hq).fderiv

/-- Smoothness (`C^∞`) of `radialUnit` on `{q : E | q ≠ 0}`. -/
theorem contDiffOn_radialUnit : ContDiffOn ℝ ∞ radialUnit {q : E | q ≠ 0} :=
  (contDiffOn_norm_ne_zero.inv fun _ hx ↦ norm_ne_zero_iff.mpr hx).smul contDiffOn_id

/-- Time-derivative chain rule for `t ↦ radialUnit (γ t)` at a nonvanishing point `γ t ≠ 0`. -/
theorem hasDerivAt_radialUnit {γ : ℝ → E} {v : E} {t : ℝ} (hγ : HasDerivAt γ v t)
    (hne : γ t ≠ 0) :
    HasDerivAt (fun s ↦ radialUnit (γ s)) (‖γ t‖⁻¹ • angularProj (γ t) v) t :=
  (hasFDerivAt_radialUnit hne).comp_hasDerivAt t hγ

/-- Squared norm of the radial-unit velocity `‖q‖⁻¹ • angularProj q v` equals the conformal
kinetic density `⟪v, angularProj q v⟫_ℝ / ‖q‖ ^ 2`. -/
theorem norm_sq_deriv_radialUnit (q v : E) :
    ‖‖q‖⁻¹ • angularProj q v‖ ^ 2 = ⟪v, angularProj q v⟫_ℝ / ‖q‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← norm_angularProj_sq,
    div_eq_inv_mul]

/-- Fréchet derivative of `x ↦ ⟪radialUnit x, w⟫_ℝ` at `q ≠ 0`. -/
theorem hasFDerivAt_inner_radialUnit {q : E} (hq : q ≠ 0) (w : E) :
    HasFDerivAt (fun x : E ↦ ⟪radialUnit x, w⟫_ℝ)
      (‖q‖⁻¹ • innerSL ℝ (angularProj q w)) q := by
  have hfun : (fun x : E ↦ ⟪radialUnit x, w⟫_ℝ) = fun x : E ↦ innerSL ℝ w (radialUnit x) :=
    funext fun x ↦ real_inner_comm w (radialUnit x)
  rw [hfun]
  refine ((innerSL ℝ w).hasFDerivAt.comp q (hasFDerivAt_radialUnit hq)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    real_inner_smul_right, inner_angularProj_left, smul_eq_mul]

/-- `fderiv` of `x ↦ ⟪radialUnit x, w⟫_ℝ` at `q ≠ 0`. -/
theorem fderiv_inner_radialUnit {q : E} (hq : q ≠ 0) (w : E) :
    fderiv ℝ (fun x : E ↦ ⟪radialUnit x, w⟫_ℝ) q = ‖q‖⁻¹ • innerSL ℝ (angularProj q w) :=
  (hasFDerivAt_inner_radialUnit hq w).fderiv

/-- Fréchet derivative of `x ↦ angularProj x v` at `q ≠ 0`. -/
theorem hasFDerivAt_angularProj_apply {q : E} (hq : q ≠ 0) (v : E) :
    HasFDerivAt (fun x : E ↦ angularProj x v)
      (-‖q‖⁻¹ • ((innerSL ℝ (angularProj q v)).smulRight (radialUnit q) +
        ⟪radialUnit q, v⟫_ℝ • angularProj q)) q := by
  have hsub :=
    (hasFDerivAt_const v q).sub
      ((hasFDerivAt_inner_radialUnit hq v).smul (hasFDerivAt_radialUnit hq))
  refine hsub.congr_fderiv ?_
  ext h
  simp only [zero_sub, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    innerSL_apply_apply]
  module

/-- Fréchet derivative of `x ↦ conformalTensor x v` at `q ≠ 0`. -/
theorem hasFDerivAt_conformalTensor_apply {q : E} (hq : q ≠ 0) (v : E) :
    HasFDerivAt (fun x : E ↦ conformalTensor x v)
      (‖q‖⁻¹ • ((innerSL ℝ (angularProj q v)).smulRight (radialUnit q) +
        ⟪radialUnit q, v⟫_ℝ • angularProj q)) q := by
  have hadd :=
    (hasFDerivAt_const v q).add
      ((hasFDerivAt_inner_radialUnit hq v).smul (hasFDerivAt_radialUnit hq))
  refine hadd.congr_fderiv ?_
  ext h
  simp only [zero_add, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  module

/-- Smoothness (`C^∞`) of the operator-valued map `angularProj` on `{q : E | q ≠ 0}`. -/
theorem contDiffOn_angularProj : ContDiffOn ℝ ∞ angularProj {q : E | q ≠ 0} := by
  let B : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.smulRightL ℝ E E).comp (innerSL ℝ)
  exact contDiffOn_const.sub
    (B.isBoundedBilinearMap.contDiff.comp_contDiffOn
      (contDiffOn_radialUnit.prodMk contDiffOn_radialUnit))

/-- Smoothness (`C^∞`) of the operator-valued map `conformalTensor` on `{q : E | q ≠ 0}`. -/
theorem contDiffOn_conformalTensor : ContDiffOn ℝ ∞ conformalTensor {q : E | q ≠ 0} := by
  let B : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.smulRightL ℝ E E).comp (innerSL ℝ)
  exact contDiffOn_const.add
    (B.isBoundedBilinearMap.contDiff.comp_contDiffOn
      (contDiffOn_radialUnit.prodMk contDiffOn_radialUnit))

/-- Fréchet derivative of the bilinear pairing `x ↦ ⟪v, angularProj x w⟫_ℝ` at `q ≠ 0`. -/
theorem hasFDerivAt_inner_angularProj {q : E} (hq : q ≠ 0) (v w : E) :
    HasFDerivAt (fun x : E ↦ ⟪v, angularProj x w⟫_ℝ)
      (-‖q‖⁻¹ • (⟪radialUnit q, v⟫_ℝ • innerSL ℝ (angularProj q w) +
        ⟪radialUnit q, w⟫_ℝ • innerSL ℝ (angularProj q v))) q := by
  have hraw := (innerSL ℝ v).hasFDerivAt.comp q (hasFDerivAt_angularProj_apply hq w)
  refine hraw.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_right,
    real_inner_smul_right, inner_angularProj_left, smul_eq_mul]
  rw [real_inner_comm v (radialUnit q)]
  ring

/-- Fréchet derivative of the conformal kinetic term `x ↦ ⟪v, angularProj x v⟫_ℝ / ‖x‖ ^ 2`
at `q ≠ 0`. -/
theorem hasFDerivAt_conformalKinetic {q : E} (hq : q ≠ 0) (v : E) :
    HasFDerivAt (fun x : E ↦ ⟪v, angularProj x v⟫_ℝ / ‖x‖ ^ 2)
      (-((2 : ℝ) / ‖q‖ ^ 3) •
        (⟪v, angularProj q v⟫_ℝ • innerSL ℝ (radialUnit q) +
          ⟪radialUnit q, v⟫_ℝ • innerSL ℝ (angularProj q v))) q := by
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hfun :
      (fun x : E ↦ ⟪v, angularProj x v⟫_ℝ / ‖x‖ ^ 2) =
        fun x : E ↦ ⟪v, angularProj x v⟫_ℝ * (‖x‖ ^ 2)⁻¹ :=
    funext fun _ ↦ div_eq_mul_inv _ _
  rw [hfun]
  refine ((hasFDerivAt_inner_angularProj hq v v).mul (hasFDerivAt_inv_norm_sq hq)).congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hnq]
  ring

/-- `fderiv` of `x ↦ ⟪v, angularProj x v⟫_ℝ / ‖x‖ ^ 2` at `q ≠ 0`. -/
theorem fderiv_conformalKinetic {q : E} (hq : q ≠ 0) (v : E) :
    fderiv ℝ (fun x : E ↦ ⟪v, angularProj x v⟫_ℝ / ‖x‖ ^ 2) q =
      -((2 : ℝ) / ‖q‖ ^ 3) •
        (⟪v, angularProj q v⟫_ℝ • innerSL ℝ (radialUnit q) +
          ⟪radialUnit q, v⟫_ℝ • innerSL ℝ (angularProj q v)) :=
  (hasFDerivAt_conformalKinetic hq v).fderiv

/-- Fréchet derivative of `x ↦ ⟪w, conformalTensor x v⟫_ℝ` at `q ≠ 0`. -/
theorem hasFDerivAt_inner_conformalTensor {q : E} (hq : q ≠ 0) (w v : E) :
    HasFDerivAt (fun x : E ↦ ⟪w, conformalTensor x v⟫_ℝ)
      (‖q‖⁻¹ • (⟪radialUnit q, w⟫_ℝ • innerSL ℝ (angularProj q v) +
        ⟪radialUnit q, v⟫_ℝ • innerSL ℝ (angularProj q w))) q := by
  have hfun :
      (fun x : E ↦ ⟪w, conformalTensor x v⟫_ℝ) =
        fun x : E ↦ 2 * ⟪w, v⟫_ℝ - ⟪w, angularProj x v⟫_ℝ := by
    ext x
    have hsum := congr_arg (fun T : E →L[ℝ] E ↦ ⟪w, T v⟫_ℝ) (angularProj_add_conformalTensor x)
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      real_inner_smul_right] at hsum
    linarith
  rw [hfun]
  refine ((hasFDerivAt_const (2 * ⟪w, v⟫_ℝ) q).sub
    (hasFDerivAt_inner_angularProj hq w v)).congr_fderiv ?_
  simp only [zero_sub, neg_smul, neg_neg]

/-- Fréchet derivative of the conformal cross-coupling term
`x ↦ ⟪w, conformalTensor x v⟫_ℝ / ‖x‖` at `q ≠ 0`. -/
theorem hasFDerivAt_conformalTensor_div_norm {q : E} (hq : q ≠ 0) (w v : E) :
    HasFDerivAt (fun x : E ↦ ⟪w, conformalTensor x v⟫_ℝ / ‖x‖)
      ((‖q‖ ^ 2)⁻¹ •
        (⟪radialUnit q, w⟫_ℝ • innerSL ℝ (angularProj q v) +
          ⟪radialUnit q, v⟫_ℝ • innerSL ℝ (angularProj q w) -
          ⟪w, conformalTensor q v⟫_ℝ • innerSL ℝ (radialUnit q))) q := by
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hfun :
      (fun x : E ↦ ⟪w, conformalTensor x v⟫_ℝ / ‖x‖) =
        fun x : E ↦ ⟪w, conformalTensor x v⟫_ℝ * ‖x‖⁻¹ :=
    funext fun _ ↦ div_eq_mul_inv _ _
  rw [hfun]
  refine ((hasFDerivAt_inner_conformalTensor hq w v).mul (hasFDerivAt_inv_norm hq)).congr_fderiv ?_
  ext h
  simp only [add_apply, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hnq]
  ring

/-- `fderiv` of `x ↦ ⟪w, conformalTensor x v⟫_ℝ / ‖x‖` at `q ≠ 0`. -/
theorem fderiv_conformalTensor_div_norm {q : E} (hq : q ≠ 0) (w v : E) :
    fderiv ℝ (fun x : E ↦ ⟪w, conformalTensor x v⟫_ℝ / ‖x‖) q =
      (‖q‖ ^ 2)⁻¹ •
        (⟪radialUnit q, w⟫_ℝ • innerSL ℝ (angularProj q v) +
          ⟪radialUnit q, v⟫_ℝ • innerSL ℝ (angularProj q w) -
          ⟪w, conformalTensor q v⟫_ℝ • innerSL ℝ (radialUnit q)) :=
  (hasFDerivAt_conformalTensor_div_norm hq w v).fderiv

/-- Joint Fréchet derivative in `(q, v) : E × E` of `u ↦ ⟪u.2, angularProj u.1 u.2⟫_ℝ`
at `q ≠ 0`. -/
theorem hasFDerivAt_inner_angularProj_prod {q v : E} (hq : q ≠ 0) :
    HasFDerivAt (fun u : E × E ↦ ⟪u.2, angularProj u.1 u.2⟫_ℝ)
      ((-((2 : ℝ) * ‖q‖⁻¹ * ⟪radialUnit q, v⟫_ℝ) • innerSL ℝ (angularProj q v)).comp
          (ContinuousLinearMap.fst ℝ E E) +
        ((2 : ℝ) • innerSL ℝ (angularProj q v)).comp (ContinuousLinearMap.snd ℝ E E))
      (q, v) := by
  have hfun :
      (fun u : E × E ↦ ⟪u.2, angularProj u.1 u.2⟫_ℝ) =
        fun u : E × E ↦ ‖u.2‖ ^ 2 - ⟪radialUnit u.1, u.2⟫_ℝ * ⟪radialUnit u.1, u.2⟫_ℝ := by
    ext u
    rw [inner_angularProj_eq_norm_sq_sub]
    ring
  rw [hfun]
  have hfst : HasFDerivAt (fun u : E × E ↦ radialUnit u.1)
      ((‖q‖⁻¹ • angularProj q).comp (ContinuousLinearMap.fst ℝ E E)) (q, v) := by
    exact (hasFDerivAt_radialUnit hq).comp (q, v) (hasFDerivAt_fst (𝕜 := ℝ))
  have hsnd : HasFDerivAt (fun u : E × E ↦ u.2) (ContinuousLinearMap.snd ℝ E E) (q, v) :=
    hasFDerivAt_snd (𝕜 := ℝ)
  have hinner := hfst.inner ℝ hsnd
  refine (hsnd.norm_sq.sub (hinner.mul hinner)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dq, dv⟩
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    fderivInnerCLM_apply, innerSL_apply_apply, angularProj_apply, inner_sub_left,
    real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [real_inner_comm dq v, real_inner_comm v (radialUnit q)]
  ring

/-- Smoothness (`C^∞`) of `u ↦ ⟪u.2, angularProj u.1 u.2⟫_ℝ` on `{u : E × E | u.1 ≠ 0}`. -/
theorem contDiffOn_inner_angularProj_prod :
    ContDiffOn ℝ ∞ (fun u : E × E ↦ ⟪u.2, angularProj u.1 u.2⟫_ℝ) {u : E × E | u.1 ≠ 0} := by
  have hfun :
      (fun u : E × E ↦ ⟪u.2, angularProj u.1 u.2⟫_ℝ) =
        fun u : E × E ↦ ‖u.2‖ ^ 2 - ⟪radialUnit u.1, u.2⟫_ℝ ^ 2 :=
    funext fun u ↦ inner_angularProj_eq_norm_sq_sub u.1 u.2
  rw [hfun]
  have hrad : ContDiffOn ℝ ∞ (fun u : E × E ↦ radialUnit u.1) {u : E × E | u.1 ≠ 0} :=
    contDiffOn_radialUnit.comp contDiff_fst.contDiffOn fun _ hu ↦ hu
  exact (contDiff_snd.contDiffOn.norm_sq ℝ).sub
    ((hrad.inner ℝ contDiff_snd.contDiffOn).pow 2)

/-- Openness of the conformal-reparametrization velocity cone
`{u : E × E | u.1 ≠ 0 ∧ 0 < s * ⟪u.2, angularProj u.1 u.2⟫_ℝ}`. -/
theorem isOpen_conformalReparamCone (s : ℝ) :
    IsOpen {u : E × E | u.1 ≠ 0 ∧ 0 < s * ⟪u.2, angularProj u.1 u.2⟫_ℝ} :=
  (continuousOn_const.mul contDiffOn_inner_angularProj_prod.continuousOn).isOpen_inter_preimage
    (isOpen_ne_zero.preimage continuous_fst) isOpen_Ioi

/-- Joint Fréchet derivative in `(q, v) : E × E` of the conformal-reparametrization density
`u ↦ Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖` on the open cone
`q ≠ 0` and `0 < s * ⟪v, angularProj q v⟫_ℝ`. -/
theorem hasFDerivAt_sqrt_angularProj_div_norm (s : ℝ) {q v : E} (hq : q ≠ 0)
    (hpos : 0 < s * ⟪v, angularProj q v⟫_ℝ) :
    HasFDerivAt (fun u : E × E ↦ Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖)
      ((-(‖q‖ ^ 2)⁻¹ •
          (Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ) • innerSL ℝ (radialUnit q) +
            (s * ⟪radialUnit q, v⟫_ℝ / Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ)) •
              innerSL ℝ (angularProj q v))).comp (ContinuousLinearMap.fst ℝ E E) +
        ((s / (‖q‖ * Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ))) •
          innerSL ℝ (angularProj q v)).comp (ContinuousLinearMap.snd ℝ E E))
      (q, v) := by
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hsig : Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hfun :
      (fun u : E × E ↦ Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖) =
        fun u : E × E ↦ Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) * ‖u.1‖⁻¹ :=
    funext fun _ ↦ div_eq_mul_inv _ _
  rw [hfun]
  have hsqrt := ((hasFDerivAt_inner_angularProj_prod hq).const_mul s).sqrt hpos.ne'
  have hinv : HasFDerivAt (fun u : E × E ↦ ‖u.1‖⁻¹)
      ((-(‖q‖ ^ 2)⁻¹ • innerSL ℝ (radialUnit q)).comp (ContinuousLinearMap.fst ℝ E E)) (q, v) := by
    exact (hasFDerivAt_inv_norm hq).comp (q, v) (hasFDerivAt_fst (𝕜 := ℝ))
  refine (hsqrt.mul hinv).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dq, dv⟩
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
  field_simp [hnq, hsig]
  ring

/-- `fderiv` of `u ↦ Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖` on the open cone. -/
theorem fderiv_sqrt_angularProj_div_norm (s : ℝ) {q v : E} (hq : q ≠ 0)
    (hpos : 0 < s * ⟪v, angularProj q v⟫_ℝ) :
    fderiv ℝ (fun u : E × E ↦ Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖) (q, v) =
      (-(‖q‖ ^ 2)⁻¹ •
          (Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ) • innerSL ℝ (radialUnit q) +
            (s * ⟪radialUnit q, v⟫_ℝ / Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ)) •
              innerSL ℝ (angularProj q v))).comp (ContinuousLinearMap.fst ℝ E E) +
        ((s / (‖q‖ * Real.sqrt (s * ⟪v, angularProj q v⟫_ℝ))) •
          innerSL ℝ (angularProj q v)).comp (ContinuousLinearMap.snd ℝ E E) :=
  (hasFDerivAt_sqrt_angularProj_div_norm s hq hpos).fderiv

/-- Smoothness (`C^∞`) of `u ↦ Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖` on the open
cone `{u : E × E | u.1 ≠ 0 ∧ 0 < s * ⟪u.2, angularProj u.1 u.2⟫_ℝ}`. -/
theorem contDiffOn_sqrt_angularProj_div_norm (s : ℝ) :
    ContDiffOn ℝ ∞ (fun u : E × E ↦ Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) / ‖u.1‖)
      {u : E × E | u.1 ≠ 0 ∧ 0 < s * ⟪u.2, angularProj u.1 u.2⟫_ℝ} := by
  let U : Set (E × E) := {u : E × E | u.1 ≠ 0 ∧ 0 < s * ⟪u.2, angularProj u.1 u.2⟫_ℝ}
  have hquad : ContDiffOn ℝ ∞ (fun u : E × E ↦ s * ⟪u.2, angularProj u.1 u.2⟫_ℝ) U :=
    contDiffOn_const.mul (contDiffOn_inner_angularProj_prod.mono fun _ hu ↦ hu.1)
  have hsqrt : ContDiffOn ℝ ∞ (fun u : E × E ↦ Real.sqrt (s * ⟪u.2, angularProj u.1 u.2⟫_ℝ)) U :=
    hquad.sqrt fun _ hu ↦ hu.2.ne'
  have hnorm : ContDiffOn ℝ ∞ (fun u : E × E ↦ ‖u.1‖) U :=
    contDiffOn_norm_ne_zero.comp contDiff_fst.contDiffOn fun _ hu ↦ hu.1
  exact hsqrt.div hnorm fun _ hu ↦ norm_ne_zero_iff.mpr hu.1

end Calculus

section EuclideanWitnesses

/-- In `EuclideanSpace ℝ (Fin D)`, `range (angularProj q)` has dimension `D - 1` for `q ≠ 0`. -/
theorem finrank_range_angularProj_euclidean {D : ℕ} {q : EuclideanSpace ℝ (Fin D)} (hq : q ≠ 0) :
    Module.finrank ℝ (LinearMap.range (angularProj q).toLinearMap) = D - 1 := by
  rw [finrank_range_angularProj hq, finrank_euclideanSpace_fin]

/-- In `EuclideanSpace ℝ (Fin D)` with `2 ≤ D` and `q ≠ 0`, there exists a unit vector `v`
fixed by `angularProj q` (hence orthogonal to `q` with `0 < ⟪v, angularProj q v⟫_ℝ`). -/
theorem exists_orthogonal_ne_zero {D : ℕ} (hD : 2 ≤ D) {q : EuclideanSpace ℝ (Fin D)}
    (hq : q ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin D),
      angularProj q v = v ∧ ‖v‖ = 1 ∧ 0 < ⟪v, angularProj q v⟫_ℝ := by
  let W := LinearMap.range (angularProj q).toLinearMap
  have hm : 0 < Module.finrank ℝ W := by
    rw [finrank_range_angularProj_euclidean hq]
    omega
  let b := stdOrthonormalBasis ℝ W
  let e : W := b ⟨0, hm⟩
  have hfix : angularProj q (e : EuclideanSpace ℝ (Fin D)) = e :=
    (angularProj_eq_self_iff q e).mpr ((mem_range_angularProj_iff q e).mp e.prop)
  have hnorm : ‖(e : EuclideanSpace ℝ (Fin D))‖ = 1 := by
    rw [Submodule.norm_coe]
    exact b.orthonormal.1 ⟨0, hm⟩
  refine ⟨e, hfix, hnorm, ?_⟩
  rw [hfix, real_inner_self_eq_norm_sq, hnorm]
  positivity

/-- In `EuclideanSpace ℝ (Fin D)` with `3 ≤ D` and `q ≠ 0`, there exist two orthogonal unit
vectors in `range (angularProj q)`. -/
theorem exists_two_orthogonal_ne_zero {D : ℕ} (hD : 3 ≤ D) {q : EuclideanSpace ℝ (Fin D)}
    (hq : q ≠ 0) :
    ∃ v₁ v₂ : EuclideanSpace ℝ (Fin D),
      angularProj q v₁ = v₁ ∧ angularProj q v₂ = v₂ ∧
        ‖v₁‖ = 1 ∧ ‖v₂‖ = 1 ∧ ⟪v₁, v₂⟫_ℝ = 0 := by
  let W := LinearMap.range (angularProj q).toLinearMap
  have hm1 : 1 < Module.finrank ℝ W := by
    rw [finrank_range_angularProj_euclidean hq]
    omega
  have hm0 : 0 < Module.finrank ℝ W := by omega
  let b := stdOrthonormalBasis ℝ W
  let e₀ : W := b ⟨0, hm0⟩
  let e₁ : W := b ⟨1, hm1⟩
  have hfix₀ : angularProj q (e₀ : EuclideanSpace ℝ (Fin D)) = e₀ :=
    (angularProj_eq_self_iff q e₀).mpr ((mem_range_angularProj_iff q e₀).mp e₀.prop)
  have hfix₁ : angularProj q (e₁ : EuclideanSpace ℝ (Fin D)) = e₁ :=
    (angularProj_eq_self_iff q e₁).mpr ((mem_range_angularProj_iff q e₁).mp e₁.prop)
  have hnorm₀ : ‖(e₀ : EuclideanSpace ℝ (Fin D))‖ = 1 := by
    rw [Submodule.norm_coe]
    exact b.orthonormal.1 ⟨0, hm0⟩
  have hnorm₁ : ‖(e₁ : EuclideanSpace ℝ (Fin D))‖ = 1 := by
    rw [Submodule.norm_coe]
    exact b.orthonormal.1 ⟨1, hm1⟩
  have horth : ⟪(e₀ : EuclideanSpace ℝ (Fin D)), (e₁ : EuclideanSpace ℝ (Fin D))⟫_ℝ = 0 := by
    have hne : (⟨0, hm0⟩ : Fin (Module.finrank ℝ W)) ≠ ⟨1, hm1⟩ := by simp
    change ⟪e₀, e₁⟫_ℝ = 0
    exact b.orthonormal.2 hne
  exact ⟨e₀, e₁, hfix₀, hfix₁, hnorm₀, hnorm₁, horth⟩

end EuclideanWitnesses

end Papers.arxiv_2006_02614
