module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Øystein S. Klemetsdal, Atgeirr F.
   Rasmussen, Olav Møyner, Knut-Andreas Lie, "Efficient Reordered Nonlinear Gauss--Seidel Solvers
   With Higher Order For Black-Oil Models", arXiv:2001.01630, https://arxiv.org/abs/2001.01630v1,
   DOI: https://doi.org/10.1007/s10596-019-09844-5. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_01630.Defs
import Papers.arxiv_2001_01630.BlackOilSplitting

/-!
# Discontinuous Galerkin Discretization, Legendre Basis, Cubature & Order Reduction

Formalization of Section 4 (*Discontinuous Galerkin discretization*) and Section 7.3 water-cut
properties for Øystein S. Klemetsdal, Atgeirr F. Rasmussen, Olav Møyner, and Knut-Andreas Lie,
*"Efficient Reordered Nonlinear Gauss--Seidel Solvers With Higher Order For Black-Oil Models"*,
*Computational Geosciences* (`arXiv:2001.01630v1`):

1. **Single-point upwind flux, test-function linearity, and discrete conservation**:
   consistency (`upwindScalar_self`), intercell skew-symmetry (`upwindScalar_skew`), co-current
   fractional-flow scaling (`upwindScalar_mul_left_of_nonneg`), linearity of `dgCellResidual` in
   test functions (`dgCellResidual_linear_test`), equivalence between variational and matrix
   discrete weak formulations (`dgCellResidual_eq_zero_of_basis`), and global discrete mass
   conservation (`sum_dgFluxFunctional_one_eq_zero`, `sum_dgCellResidual_one_eq_zero`).
2. **Tensor-product Legendre basis on polyhedral bounding boxes**:
   Bonnet's three-term recurrence (`legendre_bonnet_recurrence`), exact degree-of-freedom count
   $n_{\mathrm{dof}} = \binom{k+d}{d}$ (`card_degreeLeIndex`), polynomial evaluation
   (`eval_scaledLegendreMvPoly`), and exact $L^2$-orthogonality on cuboid cells
   (`scaledLegendrePoly_eq_tensorProbLegendreFun`, `integral_scaledLegendrePoly_mul_box`).
3. **Moment-fitting cubature rules**:
   linear-system characterization (`momentMatrix_mulVec_eq_momentRHS_iff`), unique solvability for
   nonsingular $\Psi$ (`exists_unique_momentFitting_weights`), and exact integration across the
   entire dG trial/test span (`momentFitting_exact_on_span`).
4. **Mimetic constant cell-velocity reconstruction**:
   linearity in interface fluxes (`mimeticCellVelocity_linear_flux`) and exact reproduction of any
   constant velocity field (`mimeticCellVelocity_exact_of_const`).
5. **Local order reduction to $\mathrm{dG}(0)$ and two-phase water cut**:
   threshold characterization (`shouldReduceOrder_eq_false_iff`), exact cell-mass conservation
   (`integral_orderReducedCellField`), physical-bounds preservation (`cellAverage_mem_Icc`),
   and water-cut monotonicity (`waterCut_mono_of_corey`).

## Main declarations

* `Papers.arxiv_2001_01630.upwindScalar_self`,
  `Papers.arxiv_2001_01630.upwindScalar_skew`,
  `upwindScalar_mul_left_of_nonneg`, `dgCellResidual_linear_test`,
  `dgCellResidual_eq_zero_of_basis`, `sum_dgFluxFunctional_one_eq_zero`,
  `sum_dgCellResidual_one_eq_zero`.
* `legendre_bonnet_recurrence`, `card_degreeLeIndex`, `eval_scaledLegendreMvPoly`,
  `integral_scaledLegendrePoly_mul_box`.
* `momentMatrix_mulVec_eq_momentRHS_iff`, `exists_unique_momentFitting_weights`,
  `momentFitting_exact_on_span`.
* `mimeticCellVelocity_exact_of_const`, `shouldReduceOrder_eq_false_iff`,
  `integral_orderReducedCellField`, `cellAverage_mem_Icc`, `waterCut`, `waterCut_mono_of_corey`.

## Source correspondence

* `paper.tex` (`arXiv:2001.01630v1`):
  - Section 4 intro (, ,
    , , ,
    line 209): `upwindScalar_self`, `upwindScalar_skew`, `upwindScalar_mul_left_of_nonneg`,
    `dgAccumulation_linear_test`, `dgFluxFunctional_linear_test`, `dgSourceFunctional_linear_test`,
    `dgCellResidual_linear_test`, `dgCellResidual_eq_zero_of_basis`, `dgFluxFunctional_one`,
    `sum_dgFluxFunctional_one_eq_zero`, `sum_dgCellResidual_one_eq_zero`.
  - Section 4.1 (, , lines 253–274):
    `legendre_bonnet_recurrence`, `card_degreeLeIndex`, `card_degreeLeIndex_zero`,
    `card_degreeLeIndex_one`, `eval_scaledLegendreMvPoly`, `legendreNormScale`,
    `scaledLegendrePoly_eq_tensorProbLegendreFun`, `integral_scaledLegendrePoly_mul_box`.
  - Section 4.2 (lines 285–306): `momentMatrix_mulVec_eq_momentRHS_iff`,
    `exists_unique_momentFitting_weights`, `momentFitting_exact_on_span`.
  - Section 4.3 (lines 310–314): `mimeticCellVelocity_linear_flux`,
    `mimeticCellVelocity_exact_of_const`.
  - Section 4.4 (lines 316–318): `shouldReduceOrder_eq_false_iff`,
    `orderReducedCellField_of_false`, `orderReducedCellField_of_true`,
    `integral_orderReducedCellField`, `cellAverage_mem_Icc`.
  - Section 7.3 (, line 468): `waterCut`, `waterCut_nonneg`,
    `waterCut_le_one`, `waterCut_mono_of_corey`, `exists_threeDim_dg_cell_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open PaperLib

namespace Papers.arxiv_2001_01630

/-! ### 1. Upwind Flux Properties, Weak-Form Linearity & Discrete Conservation -/

section WeakFormAndConservation

/-- When interior and exterior interface traces match (`y_ij = y_ji = y`), `upwindScalar` reduces
to the continuous normal flux `y * vn`. -/
@[simp]
theorem upwindScalar_self (y vn : ℝ) : upwindScalar y y vn = y * vn := by
  rw [upwindScalar_def]
  split_ifs <;> rfl

/-- Conservation skew-symmetry of `upwindScalar` across an oriented interface: reversing the
normal velocity (`vn ↦ -vn`) and swapping interior/exterior traces (`(y_ij, y_ji) ↦ (y_ji, y_ij)`)
produces the exact opposite upwind flux. -/
theorem upwindScalar_skew (y_ij y_ji vn : ℝ) :
    upwindScalar y_ij y_ji vn + upwindScalar y_ji y_ij (-vn) = 0 := by
  rcases lt_trichotomy vn 0 with hneg | rfl | hpos
  · rw [upwindScalar_of_nonpos hneg.le, upwindScalar_of_pos (neg_pos.mpr hneg)]
    ring
  · simp
  · rw [upwindScalar_of_pos hpos, upwindScalar_of_nonpos (neg_nonpos.mpr hpos.le)]
    ring

/-- Co-current upwind commutativity: for any nonnegative fractional flow `0 ≤ f`, scaling the
normal velocity by `f` commutes with the single-point upwind operator. -/
theorem upwindScalar_mul_left_of_nonneg {f : ℝ} (hf : 0 ≤ f) (y_ij y_ji vn : ℝ) :
    upwindScalar y_ij y_ji (f * vn) = f * upwindScalar y_ij y_ji vn := by
  rcases eq_or_lt_of_le hf with rfl | hpos
  · simp
  · rcases lt_trichotomy vn 0 with hneg | rfl | hpos_vn
    · rw [upwindScalar_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le hneg.le),
        upwindScalar_of_nonpos hneg.le]
      ring
    · simp
    · rw [upwindScalar_of_pos (mul_pos hpos hpos_vn), upwindScalar_of_pos hpos_vn]
      ring

private lemma continuous_upwindScalar_mul {d : ℕ} {y_ij y_ji vn ψ : (Fin d → ℝ) → ℝ}
    (hy_ij : Continuous y_ij) (hy_ji : Continuous y_ji) (hvn : Continuous vn)
    (hψ : Continuous ψ) :
    Continuous (fun x ↦ upwindScalar (y_ij x) (y_ji x) (vn x) * ψ x) := by
  have heq : (fun x ↦ upwindScalar (y_ij x) (y_ji x) (vn x) * ψ x) =
      fun x ↦ if 0 < vn x then y_ij x * (vn x * ψ x) else y_ji x * (vn x * ψ x) := by
    ext x
    rw [upwindScalar_def]
    split_ifs <;> ring
  rw [heq]
  refine Continuous.if ?_ (hy_ij.mul (hvn.mul hψ)) (hy_ji.mul (hvn.mul hψ))
  intro x hx
  have hvn0 : vn x = 0 := by
    have hcl : x ∈ closure {z : Fin d → ℝ | 0 < vn z} := hx.1
    have hsub : closure {z : Fin d → ℝ | 0 < vn z} ⊆ {z : Fin d → ℝ | 0 ≤ vn z} :=
      (isClosed_le continuous_const hvn).closure_subset_iff.mpr fun _ hz ↦ le_of_lt hz
    have hge : 0 ≤ vn x := hsub hcl
    have hle : vn x ≤ 0 := by
      by_contra hgt
      push Not at hgt
      exact hx.2 (mem_interior_iff_mem_nhds.mpr ((isOpen_lt continuous_const hvn).mem_nhds hgt))
    exact le_antisymm hle hge
  simp [hvn0]

/-- Linearity of `dgAccumulation` in the test function `ψ`. -/
theorem dgAccumulation_linear_test {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsCompact Ω)
    {u uOld ψ₁ ψ₂ : (Fin d → ℝ) → ℝ} (hu : IntegrableOn (fun x ↦ u x - uOld x) Ω)
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) (c₁ c₂ : ℝ) :
    dgAccumulation Ω u uOld (fun x ↦ c₁ * ψ₁ x + c₂ * ψ₂ x) =
      c₁ * dgAccumulation Ω u uOld ψ₁ + c₂ * dgAccumulation Ω u uOld ψ₂ := by
  simp only [dgAccumulation_def]
  have h1 : IntegrableOn (fun x ↦ (u x - uOld x) * (c₁ * ψ₁ x)) Ω := by
    have heq : (fun x ↦ (u x - uOld x) * (c₁ * ψ₁ x)) =
        fun x ↦ (c₁ * ψ₁ x) * (u x - uOld x) := by ext x; ring
    rw [heq]
    exact hu.continuousOn_mul (continuous_const.mul hψ₁).continuousOn hΩ
  have h2 : IntegrableOn (fun x ↦ (u x - uOld x) * (c₂ * ψ₂ x)) Ω := by
    have heq : (fun x ↦ (u x - uOld x) * (c₂ * ψ₂ x)) =
        fun x ↦ (c₂ * ψ₂ x) * (u x - uOld x) := by ext x; ring
    rw [heq]
    exact hu.continuousOn_mul (continuous_const.mul hψ₂).continuousOn hΩ
  have hsplit : (fun x ↦ (u x - uOld x) * (c₁ * ψ₁ x + c₂ * ψ₂ x)) =
      fun x ↦ (u x - uOld x) * (c₁ * ψ₁ x) + (u x - uOld x) * (c₂ * ψ₂ x) := by ext x; ring
  rw [hsplit, integral_add h1 h2]
  have hs1 : (fun x ↦ (u x - uOld x) * (c₁ * ψ₁ x)) =
      fun x ↦ c₁ • ((u x - uOld x) * ψ₁ x) := by ext x; simp [smul_eq_mul]; ring
  have hs2 : (fun x ↦ (u x - uOld x) * (c₂ * ψ₂ x)) =
      fun x ↦ c₂ • ((u x - uOld x) * ψ₂ x) := by ext x; simp [smul_eq_mul]; ring
  rw [hs1, hs2, integral_smul, integral_smul, smul_eq_mul, smul_eq_mul]

/-- Linearity of `dgSourceFunctional` in the test function `ψ`. -/
theorem dgSourceFunctional_linear_test {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsCompact Ω)
    {bq ψ₁ ψ₂ : (Fin d → ℝ) → ℝ} (hbq : IntegrableOn bq Ω)
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) (c₁ c₂ : ℝ) :
    dgSourceFunctional Ω bq (fun x ↦ c₁ * ψ₁ x + c₂ * ψ₂ x) =
      c₁ * dgSourceFunctional Ω bq ψ₁ + c₂ * dgSourceFunctional Ω bq ψ₂ := by
  simp only [dgSourceFunctional_def]
  have h1 : IntegrableOn (fun x ↦ bq x * (c₁ * ψ₁ x)) Ω := by
    have heq : (fun x ↦ bq x * (c₁ * ψ₁ x)) = fun x ↦ (c₁ * ψ₁ x) * bq x := by ext x; ring
    rw [heq]
    exact hbq.continuousOn_mul (continuous_const.mul hψ₁).continuousOn hΩ
  have h2 : IntegrableOn (fun x ↦ bq x * (c₂ * ψ₂ x)) Ω := by
    have heq : (fun x ↦ bq x * (c₂ * ψ₂ x)) = fun x ↦ (c₂ * ψ₂ x) * bq x := by ext x; ring
    rw [heq]
    exact hbq.continuousOn_mul (continuous_const.mul hψ₂).continuousOn hΩ
  have hsplit : (fun x ↦ bq x * (c₁ * ψ₁ x + c₂ * ψ₂ x)) =
      fun x ↦ bq x * (c₁ * ψ₁ x) + bq x * (c₂ * ψ₂ x) := by ext x; ring
  rw [hsplit, integral_add h1 h2]
  have hs1 : (fun x ↦ bq x * (c₁ * ψ₁ x)) = fun x ↦ c₁ • (bq x * ψ₁ x) := by
    ext x; simp [smul_eq_mul]; ring
  have hs2 : (fun x ↦ bq x * (c₂ * ψ₂ x)) = fun x ↦ c₂ • (bq x * ψ₂ x) := by
    ext x; simp [smul_eq_mul]; ring
  rw [hs1, hs2, integral_smul, integral_smul, smul_eq_mul, smul_eq_mul]

/-- Linearity of `dgFluxFunctional` in $C^1$ test functions `ψ`. -/
theorem dgFluxFunctional_linear_test {d : ℕ} {Cell BndFace : Type*} [Fintype Cell]
    [Fintype BndFace] (G : PolyhedralGrid d Cell BndFace) (i : Cell)
    {bf : Cell → (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    {ψ₁ ψ₂ : (Fin d → ℝ) → ℝ} (hbf : ∀ c, Continuous (bf c)) (hv : Continuous v)
    (hψ₁ : ContDiff ℝ 1 ψ₁) (hψ₂ : ContDiff ℝ 1 ψ₂) (c₁ c₂ : ℝ) :
    dgFluxFunctional G i bf v (fun x ↦ c₁ * ψ₁ x + c₂ * ψ₂ x) =
      c₁ * dgFluxFunctional G i bf v ψ₁ + c₂ * dgFluxFunctional G i bf v ψ₂ := by
  simp only [dgFluxFunctional_def]
  have hsurf :
      (∑ j ∈ G.neighbors i, G.interfaceInt i j (fun x ↦
        upwindScalar (bf i x) (bf j x) (∑ m : Fin d, v x m * G.interfaceNormal i j m) *
          (c₁ * ψ₁ x + c₂ * ψ₂ x))) =
      c₁ * (∑ j ∈ G.neighbors i, G.interfaceInt i j (fun x ↦
        upwindScalar (bf i x) (bf j x) (∑ m : Fin d, v x m * G.interfaceNormal i j m) * ψ₁ x)) +
      c₂ * (∑ j ∈ G.neighbors i, G.interfaceInt i j (fun x ↦
        upwindScalar (bf i x) (bf j x) (∑ m : Fin d, v x m * G.interfaceNormal i j m) * ψ₂ x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvn : Continuous (fun x ↦ ∑ m : Fin d, v x m * G.interfaceNormal i j m) := by fun_prop
    have hg₁ := continuous_upwindScalar_mul (hbf i) (hbf j) hvn hψ₁.continuous
    have hg₂ := continuous_upwindScalar_mul (hbf i) (hbf j) hvn hψ₂.continuous
    have hlin : (fun x ↦
        upwindScalar (bf i x) (bf j x) (∑ m : Fin d, v x m * G.interfaceNormal i j m) *
          (c₁ * ψ₁ x + c₂ * ψ₂ x)) =
        fun x ↦
          c₁ * (upwindScalar (bf i x) (bf j x)
            (∑ m : Fin d, v x m * G.interfaceNormal i j m) * ψ₁ x) +
          c₂ * (upwindScalar (bf i x) (bf j x)
            (∑ m : Fin d, v x m * G.interfaceNormal i j m) * ψ₂ x) := by ext x; ring
    rw [hlin, G.interfaceInt_linear i j c₁ c₂ hg₁ hg₂]
  have hvol :
      (∫ x in G.cellDomain i, bf i x * ∑ m : Fin d,
        v x m * spatialGrad (fun y ↦ c₁ * ψ₁ y + c₂ * ψ₂ y) x m) =
      c₁ * (∫ x in G.cellDomain i, bf i x * ∑ m : Fin d, v x m * spatialGrad ψ₁ x m) +
      c₂ * (∫ x in G.cellDomain i, bf i x * ∑ m : Fin d, v x m * spatialGrad ψ₂ x m) := by
    have hgrad : ∀ x, spatialGrad (fun y ↦ c₁ * ψ₁ y + c₂ * ψ₂ y) x =
        c₁ • spatialGrad ψ₁ x + c₂ • spatialGrad ψ₂ x := fun x ↦ by
      rw [spatialGrad_add ((hψ₁.differentiable (by simp) x).const_mul c₁)
        ((hψ₂.differentiable (by simp) x).const_mul c₂)]
      congr 1
      · exact spatialGrad_smul c₁ (hψ₁.differentiable (by simp) x)
      · exact spatialGrad_smul c₂ (hψ₂.differentiable (by simp) x)
    have hintegrand :
        (fun x ↦ bf i x * ∑ m : Fin d, v x m * spatialGrad (fun y ↦ c₁ * ψ₁ y + c₂ * ψ₂ y) x m) =
        fun x ↦ c₁ * (bf i x * ∑ m : Fin d, v x m * spatialGrad ψ₁ x m) +
          c₂ * (bf i x * ∑ m : Fin d, v x m * spatialGrad ψ₂ x m) := by
      ext x
      simp only [hgrad x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
        Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hc₁_cont :
        Continuous (fun x ↦ c₁ * (bf i x * ∑ m : Fin d, v x m * spatialGrad ψ₁ x m)) := by
      have hg₁ : Continuous (fun x ↦ spatialGrad ψ₁ x) := by
        rw [continuous_pi_iff]
        intro m
        exact ((hψ₁.continuous_fderiv (by simp)).clm_apply continuous_const)
      fun_prop
    have hc₂_cont :
        Continuous (fun x ↦ c₂ * (bf i x * ∑ m : Fin d, v x m * spatialGrad ψ₂ x m)) := by
      have hg₂ : Continuous (fun x ↦ spatialGrad ψ₂ x) := by
        rw [continuous_pi_iff]
        intro m
        exact ((hψ₂.continuous_fderiv (by simp)).clm_apply continuous_const)
      fun_prop
    rw [hintegrand,
      integral_add (hc₁_cont.continuousOn.integrableOn_compact (G.isCompact_cell i))
        (hc₂_cont.continuousOn.integrableOn_compact (G.isCompact_cell i))]
    have hs1 : (fun x ↦ c₁ * (bf i x * ∑ m : Fin d, v x m * spatialGrad ψ₁ x m)) =
        fun x ↦ c₁ • (bf i x * ∑ m : Fin d, v x m * spatialGrad ψ₁ x m) := by
      ext x; simp [smul_eq_mul]
    have hs2 : (fun x ↦ c₂ * (bf i x * ∑ m : Fin d, v x m * spatialGrad ψ₂ x m)) =
        fun x ↦ c₂ • (bf i x * ∑ m : Fin d, v x m * spatialGrad ψ₂ x m) := by
      ext x; simp [smul_eq_mul]
    rw [hs1, hs2, integral_smul, integral_smul, smul_eq_mul, smul_eq_mul]
  rw [hsurf, hvol]
  ring

/-- Linearity of the weak-form dG cell residual `dgCellResidual` in $C^1$ test functions `ψ`. -/
theorem dgCellResidual_linear_test {d : ℕ} {Cell BndFace : Type*} [Fintype Cell]
    [Fintype BndFace] (G : PolyhedralGrid d Cell BndFace) (Δt : ℝ) (i : Cell)
    {u uOld bq : (Fin d → ℝ) → ℝ} {bf : Cell → (Fin d → ℝ) → ℝ}
    {v : (Fin d → ℝ) → (Fin d → ℝ)} {ψ₁ ψ₂ : (Fin d → ℝ) → ℝ}
    (hu : IntegrableOn (fun x ↦ u x - uOld x) (G.cellDomain i))
    (hbf : ∀ c, Continuous (bf c)) (hv : Continuous v) (hbq : IntegrableOn bq (G.cellDomain i))
    (hψ₁ : ContDiff ℝ 1 ψ₁) (hψ₂ : ContDiff ℝ 1 ψ₂) (c₁ c₂ : ℝ) :
    dgCellResidual G Δt i u uOld bf v bq (fun x ↦ c₁ * ψ₁ x + c₂ * ψ₂ x) =
      c₁ * dgCellResidual G Δt i u uOld bf v bq ψ₁ +
        c₂ * dgCellResidual G Δt i u uOld bf v bq ψ₂ := by
  rw [dgCellResidual_def, dgCellResidual_def, dgCellResidual_def,
    dgAccumulation_linear_test (G.isCompact_cell i) hu hψ₁.continuous hψ₂.continuous c₁ c₂,
    dgFluxFunctional_linear_test G i hbf hv hψ₁ hψ₂ c₁ c₂,
    dgSourceFunctional_linear_test (G.isCompact_cell i) hbq hψ₁.continuous hψ₂.continuous c₁ c₂]
  ring

/-- **Equivalence of variational and matrix discrete weak forms**: if `dgCellResidual` vanishes
against every basis function `ψ ℓ` (`ℓ ∈ s`), then it vanishes against every linear combination
`∑ ℓ ∈ s, c ℓ * ψ ℓ x` in the discrete dG test space $V_h$. -/
theorem dgCellResidual_eq_zero_of_basis {d : ℕ} {Cell BndFace ι : Type*} [Fintype Cell]
    [Fintype BndFace] (G : PolyhedralGrid d Cell BndFace) (Δt : ℝ) (i : Cell)
    {u uOld bq : (Fin d → ℝ) → ℝ} {bf : Cell → (Fin d → ℝ) → ℝ}
    {v : (Fin d → ℝ) → (Fin d → ℝ)} {ψ : ι → (Fin d → ℝ) → ℝ}
    (hu : IntegrableOn (fun x ↦ u x - uOld x) (G.cellDomain i))
    (hbf : ∀ c, Continuous (bf c)) (hv : Continuous v) (hbq : IntegrableOn bq (G.cellDomain i))
    (hψ : ∀ ℓ : ι, ContDiff ℝ 1 (ψ ℓ)) (s : Finset ι)
    (hbasis : ∀ ℓ ∈ s, dgCellResidual G Δt i u uOld bf v bq (ψ ℓ) = 0) (c : ι → ℝ) :
    dgCellResidual G Δt i u uOld bf v bq (fun x ↦ ∑ ℓ ∈ s, c ℓ * ψ ℓ x) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero := dgCellResidual_linear_test G Δt i hu hbf hv hbq
      (contDiff_const (c := (0 : ℝ))) (contDiff_const (c := (0 : ℝ))) 0 0
    simpa using hzero
  | insert a s ha ih =>
    have hrem : ∀ ℓ ∈ s, dgCellResidual G Δt i u uOld bf v bq (ψ ℓ) = 0 :=
      fun ℓ hℓ ↦ hbasis ℓ (Finset.mem_insert_of_mem hℓ)
    have hsum_cd : ContDiff ℝ 1 (fun x ↦ ∑ ℓ ∈ s, c ℓ * ψ ℓ x) :=
      ContDiff.sum fun ℓ _ ↦ contDiff_const.mul (hψ ℓ)
    have hsplit : (fun x ↦ ∑ ℓ ∈ insert a s, c ℓ * ψ ℓ x) =
        fun x ↦ c a * ψ a x + 1 * ∑ ℓ ∈ s, c ℓ * ψ ℓ x := by
      ext x
      rw [Finset.sum_insert ha, one_mul]
    rw [hsplit, dgCellResidual_linear_test G Δt i hu hbf hv hbq (hψ a) hsum_cd (c a) 1,
      hbasis a (Finset.mem_insert_self a s), ih hrem]
    ring

/-- Testing `dgFluxFunctional` against the constant function `1` eliminates the volume integral
and retains only the sum of intercell upwind surface fluxes. -/
theorem dgFluxFunctional_one {d : ℕ} {Cell BndFace : Type*} [Fintype Cell] [Fintype BndFace]
    (G : PolyhedralGrid d Cell BndFace) (i : Cell)
    (bf : Cell → (Fin d → ℝ) → ℝ) (v : (Fin d → ℝ) → (Fin d → ℝ)) :
    dgFluxFunctional G i bf v (fun _ ↦ 1) =
      ∑ j ∈ G.neighbors i, G.interfaceInt i j (fun x ↦
        upwindScalar (bf i x) (bf j x) (∑ m : Fin d, v x m * G.interfaceNormal i j m)) := by
  simp [dgFluxFunctional_def]

/-- **Global discrete conservation of the upwind dG flux**: summed over all grid cells
`i : Cell`, all interior intercell upwind fluxes cancel pairwise, yielding
$\sum_i \mathcal{F}_i(\mathrm{bf}, \vec{v}, 1) = 0$. -/
theorem sum_dgFluxFunctional_one_eq_zero {d : ℕ} {Cell BndFace : Type*} [Fintype Cell]
    [Fintype BndFace] (G : PolyhedralGrid d Cell BndFace)
    {bf : Cell → (Fin d → ℝ) → ℝ} {v : (Fin d → ℝ) → (Fin d → ℝ)}
    (hbf : ∀ c, Continuous (bf c)) (hv : Continuous v) :
    ∑ i : Cell, dgFluxFunctional G i bf v (fun _ ↦ 1) = 0 := by
  classical
  let term : Cell → Cell → ℝ := fun i j ↦
    G.interfaceInt i j (fun x ↦
      upwindScalar (bf i x) (bf j x) (∑ m : Fin d, v x m * G.interfaceNormal i j m))
  have hcell : ∀ i : Cell, dgFluxFunctional G i bf v (fun _ ↦ 1) = ∑ j : Cell, term i j := by
    intro i
    rw [dgFluxFunctional_one]
    refine Finset.sum_subset (Finset.subset_univ (G.neighbors i)) fun j _ hj ↦ ?_
    exact G.interfaceInt_eq_zero_of_notMem i j _ hj
  simp_rw [hcell]
  have hpair : ∀ i j : Cell, term i j + term j i = 0 := by
    intro i j
    by_cases hj : j ∈ G.neighbors i
    · have hvn : Continuous (fun x ↦ ∑ m : Fin d, v x m * G.interfaceNormal i j m) := by fun_prop
      have hvn' : Continuous (fun x ↦ ∑ m : Fin d, v x m * G.interfaceNormal j i m) := by fun_prop
      have hg₁ : Continuous fun x ↦
          upwindScalar (bf i x) (bf j x) (∑ m : Fin d, v x m * G.interfaceNormal i j m) := by
        simpa using continuous_upwindScalar_mul (hbf i) (hbf j) hvn
          (continuous_const (y := (1 : ℝ)))
      have hg₂ : Continuous fun x ↦
          upwindScalar (bf j x) (bf i x) (∑ m : Fin d, v x m * G.interfaceNormal j i m) := by
        simpa using continuous_upwindScalar_mul (hbf j) (hbf i) hvn'
          (continuous_const (y := (1 : ℝ)))
      have hskew_fn : (fun x ↦
          (1 : ℝ) * upwindScalar (bf i x) (bf j x)
            (∑ m : Fin d, v x m * G.interfaceNormal i j m) +
          (1 : ℝ) * upwindScalar (bf j x) (bf i x)
            (∑ m : Fin d, v x m * G.interfaceNormal j i m)) = fun _ ↦ 0 := by
        ext x
        rw [G.interfaceNormal_symm hj]
        have hdot : (∑ m : Fin d, v x m * (-G.interfaceNormal i j) m) =
            -(∑ m : Fin d, v x m * G.interfaceNormal i j m) := by
          simp [← Finset.sum_neg_distrib]
        rw [one_mul, one_mul, hdot, upwindScalar_skew]
      have hzero : G.interfaceInt i j (fun _ ↦ 0) = 0 := by
        simpa using G.interfaceInt_linear i j 0 0 (ψ₁ := fun _ ↦ 0) (ψ₂ := fun _ ↦ 0)
          continuous_const continuous_const
      dsimp only [term]
      rw [← G.interfaceInt_symm i j]
      have hlin := G.interfaceInt_linear i j 1 1 hg₁ hg₂
      rw [hskew_fn, hzero, one_mul, one_mul] at hlin
      exact hlin.symm
    · have hi : i ∉ G.neighbors j := mt (G.mem_neighbors_symm i j).mpr hj
      simp [term, G.interfaceInt_eq_zero_of_notMem i j _ hj,
        G.interfaceInt_eq_zero_of_notMem j i _ hi]
  have hdouble : (∑ i : Cell, ∑ j : Cell, term i j) + (∑ i : Cell, ∑ j : Cell, term i j) = 0 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ hpair i j
  linarith

/-- **Global discrete mass balance of the upwind dG scheme**: summing the cell residuals tested
against `1` across all grid cells yields exact global accumulation-source balance
$\sum_i \mathcal{R}_i(\dots, 1) = \frac{1}{\Delta t}\sum_i \int_{\Omega_i}(u_i - u_i^n)\,\mathrm{d}V
- \sum_i \int_{\Omega_i} b q_i\,\mathrm{d}V$. -/
theorem sum_dgCellResidual_one_eq_zero {d : ℕ} {Cell BndFace : Type*} [Fintype Cell]
    [Fintype BndFace] (G : PolyhedralGrid d Cell BndFace) (Δt : ℝ)
    {u uOld bq : Cell → (Fin d → ℝ) → ℝ} {bf : Cell → (Fin d → ℝ) → ℝ}
    {v : (Fin d → ℝ) → (Fin d → ℝ)} (hbf : ∀ c, Continuous (bf c)) (hv : Continuous v) :
    ∑ i : Cell, dgCellResidual G Δt i (u i) (uOld i) bf v (bq i) (fun _ ↦ 1) =
      (1 / Δt) * ∑ i : Cell, dgAccumulation (G.cellDomain i) (u i) (uOld i) (fun _ ↦ 1) -
        ∑ i : Cell, dgSourceFunctional (G.cellDomain i) (bq i) (fun _ ↦ 1) := by
  simp only [dgCellResidual_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_dgFluxFunctional_one_eq_zero G hbf hv, add_zero]

end WeakFormAndConservation

/-! ### 2. Tensor-Product Legendre Basis Functions & Cuboid $L^2$-Orthogonality -/

section TensorLegendreBasis

/-- Bonnet's three-term recurrence for standard Legendre polynomials:
$(k+2)\ell_{k+2}(x) - (2k+3)x\ell_{k+1}(x) + (k+1)\ell_k(x) = 0$. -/
theorem legendre_bonnet_recurrence (k : ℕ) (x : ℝ) :
    ((k : ℝ) + 2) * Polynomial.aeval x (Polynomial.legendre (k + 2)) -
      (2 * (k : ℝ) + 3) * x * Polynomial.aeval x (Polynomial.legendre (k + 1)) +
      ((k : ℝ) + 1) * Polynomial.aeval x (Polynomial.legendre k) = 0 := by
  linarith [Polynomial.aeval_legendre_mul_add_two (R := ℝ) k x]

/-- Exact degree-of-freedom count for $\mathrm{dG}(k)$ in $d$ spatial dimensions:
$n_{\mathrm{dof}} = \binom{k + d}{d}$. -/
theorem card_degreeLeIndex (d k : ℕ) :
    Fintype.card (MultiIndex.DegreeLeIndex d k) = Nat.choose (k + d) d :=
  (Fintype.card_congr (MultiIndex.colexRankEquiv d k)).trans (Fintype.card_fin _)

/-- Piecewise-constant $\mathrm{dG}(0)$ has $1$ degree of freedom per cell in any dimension. -/
theorem card_degreeLeIndex_zero (d : ℕ) :
    Fintype.card (MultiIndex.DegreeLeIndex d 0) = 1 := by
  rw [card_degreeLeIndex, zero_add, Nat.choose_self]

/-- Linear $\mathrm{dG}(1)$ has $d + 1$ degrees of freedom per cell ($3$ in 2D, $4$ in 3D). -/
theorem card_degreeLeIndex_one (d : ℕ) :
    Fintype.card (MultiIndex.DegreeLeIndex d 1) = d + 1 := by
  rw [card_degreeLeIndex, Nat.add_comm 1 d, Nat.choose_succ_self_right]

/-- Pointwise polynomial evaluation of `scaledLegendreMvPoly` coincides with
`scaledLegendrePoly`. -/
theorem eval_scaledLegendreMvPoly {d : ℕ} (center boxSize : Fin d → ℝ)
    (α : MultiIndex d) (x : Fin d → ℝ) :
    MvPolynomial.eval x (scaledLegendreMvPoly center boxSize α) =
      scaledLegendrePoly center boxSize α x := by
  rw [scaledLegendreMvPoly_def, scaledLegendrePoly_def, map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Polynomial.aeval_def,
    Polynomial.hom_eval₂ (Polynomial.legendre (α m))
      (algebraMap ℚ (MvPolynomial (Fin d) ℝ)) (MvPolynomial.eval x)
      (MvPolynomial.C (boxSize m / 2)⁻¹ * (MvPolynomial.X m - MvPolynomial.C (center m))),
    Subsingleton.elim ((MvPolynomial.eval x).comp (algebraMap ℚ (MvPolynomial (Fin d) ℝ)))
      (algebraMap ℚ ℝ), Polynomial.aeval_def]
  congr 1
  simp [div_eq_mul_inv, mul_comm]

/-- Normalization factor $\prod_{m=1}^d \sqrt{2\alpha_m + 1}$ relating `scaledLegendrePoly` to
orthonormalized `Polynomial.tensorProbLegendreFun`. -/
def legendreNormScale {d : ℕ} (α : MultiIndex d) : ℝ :=
  ∏ m : Fin d, Real.sqrt (2 * (α m : ℝ) + 1)

theorem legendreNormScale_def {d : ℕ} (α : MultiIndex d) :
    legendreNormScale α = ∏ m : Fin d, Real.sqrt (2 * (α m : ℝ) + 1) := rfl

/-- The Legendre normalization scale is strictly positive for every multi-index `α`. -/
theorem legendreNormScale_pos {d : ℕ} (α : MultiIndex d) : 0 < legendreNormScale α := by
  rw [legendreNormScale_def]
  exact Finset.prod_pos fun m _ ↦ Real.sqrt_pos.mpr (by positivity)

/-- Relation between `Polynomial.tensorProbLegendreFun` on the bounding box
$\prod_m [c_m - \Delta x_m/2, c_m + \Delta x_m/2]$ and `scaledLegendrePoly`. -/
theorem tensorProbLegendreFun_boundingBox_eq {d : ℕ} (center boxSize : Fin d → ℝ)
    (hbox : ∀ m : Fin d, boxSize m ≠ 0) (α : MultiIndex d) (x : Fin d → ℝ) :
    Polynomial.tensorProbLegendreFun (fun m ↦ center m - boxSize m / 2)
        (fun m ↦ center m + boxSize m / 2) α x =
      legendreNormScale α * scaledLegendrePoly center boxSize α x := by
  rw [Polynomial.tensorProbLegendreFun_def, legendreNormScale_def, scaledLegendrePoly_def,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Polynomial.probLegendreFun_def]
  congr 2
  have hm : boxSize m ≠ 0 := hbox m
  congr 1
  field_simp [hm]
  ring

private lemma integral_Icc_probLegendreFun_mul {a b : ℝ} (hab : a < b) (m n : ℕ) :
    (∫ t in Set.Icc a b,
      Polynomial.probLegendreFun a b m t * Polynomial.probLegendreFun a b n t) =
      (b - a) * (if m = n then 1 else 0) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hunif := Polynomial.integral_probLegendreFun_mul_uniformMeasure hab m n
  rw [TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul] at hunif
  have hmul :
      (∫ t in a..b, Polynomial.probLegendreFun a b m t * Polynomial.probLegendreFun a b n t) =
      (b - a) * ((b - a)⁻¹ *
        ∫ t in a..b, Polynomial.probLegendreFun a b m t * Polynomial.probLegendreFun a b n t) := by
    rw [← mul_assoc, mul_inv_cancel₀ hba.ne', one_mul]
  rw [hmul, hunif]

/-- **Exact $L^2$-orthogonality of tensor-product Legendre basis functions on cuboid cells**:
on any axis-aligned cuboid $\prod_{m=1}^d [c_m - \Delta x_m/2, c_m + \Delta x_m/2]$ with
$\Delta x_m > 0$, distinct multi-indices $\alpha \ne \beta$ are $L^2$-orthogonal, and diagonal
inner products equal $\prod_{m=1}^d \frac{\Delta x_m}{2\alpha_m + 1}$. -/
theorem integral_scaledLegendrePoly_mul_box {d : ℕ} (center boxSize : Fin d → ℝ)
    (hbox : ∀ m : Fin d, 0 < boxSize m) (α β : MultiIndex d) :
    (∫ x in Set.univ.pi (fun m : Fin d ↦
        Set.Icc (center m - boxSize m / 2) (center m + boxSize m / 2)),
      scaledLegendrePoly center boxSize α x * scaledLegendrePoly center boxSize β x) =
      if α = β then ∏ m : Fin d, boxSize m / (2 * (α m : ℝ) + 1) else 0 := by
  let a : Fin d → ℝ := fun m ↦ center m - boxSize m / 2
  let b : Fin d → ℝ := fun m ↦ center m + boxSize m / 2
  have hab : ∀ m : Fin d, a m < b m := fun m ↦ by dsimp [a, b]; linarith [hbox m]
  have hba : ∀ m : Fin d, b m - a m = boxSize m := fun m ↦ by dsimp [a, b]; ring
  have hscale_ne : legendreNormScale α * legendreNormScale β ≠ 0 :=
    mul_ne_zero (legendreNormScale_pos α).ne' (legendreNormScale_pos β).ne'
  have hrel : ∀ x : Fin d → ℝ,
      Polynomial.tensorProbLegendreFun a b α x * Polynomial.tensorProbLegendreFun a b β x =
        (legendreNormScale α * legendreNormScale β) *
          (scaledLegendrePoly center boxSize α x * scaledLegendrePoly center boxSize β x) := by
    intro x
    rw [tensorProbLegendreFun_boundingBox_eq center boxSize (fun m ↦ (hbox m).ne') α x,
      tensorProbLegendreFun_boundingBox_eq center boxSize (fun m ↦ (hbox m).ne') β x]
    ring
  have hpi_meas :
      (volume : Measure (Fin d → ℝ)).restrict (Set.univ.pi fun m : Fin d ↦ Set.Icc (a m) (b m)) =
      Measure.pi fun m : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (a m) (b m)) := by
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict
      (Set.univ.pi fun m : Fin d ↦ Set.Icc (a m) (b m)) = _
    rw [Measure.restrict_pi_pi]
  have hint_prob :
      (∫ x in Set.univ.pi (fun m : Fin d ↦ Set.Icc (a m) (b m)),
        Polynomial.tensorProbLegendreFun a b α x * Polynomial.tensorProbLegendreFun a b β x) =
      if α = β then ∏ m : Fin d, boxSize m else 0 := by
    rw [hpi_meas]
    simp_rw [Polynomial.tensorProbLegendreFun_def, ← Finset.prod_mul_distrib]
    rw [integral_fintype_prod_eq_prod
      (f := fun m t ↦ Polynomial.probLegendreFun (a m) (b m) (α m) t *
        Polynomial.probLegendreFun (a m) (b m) (β m) t)]
    simp_rw [fun m ↦ integral_Icc_probLegendreFun_mul (hab m) (α m) (β m), hba]
    split_ifs with hαβ
    · subst hαβ; simp
    · obtain ⟨m, hm⟩ := Function.ne_iff.mp hαβ
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
  have hint_rel :
      (∫ x in Set.univ.pi (fun m : Fin d ↦ Set.Icc (a m) (b m)),
        Polynomial.tensorProbLegendreFun a b α x * Polynomial.tensorProbLegendreFun a b β x) =
      (legendreNormScale α * legendreNormScale β) *
        ∫ x in Set.univ.pi (fun m : Fin d ↦ Set.Icc (a m) (b m)),
          scaledLegendrePoly center boxSize α x * scaledLegendrePoly center boxSize β x := by
    simp_rw [hrel]
    rw [integral_const_mul]
  rw [hint_rel] at hint_prob
  have hdiv :
      (∫ x in Set.univ.pi (fun m : Fin d ↦ Set.Icc (a m) (b m)),
        scaledLegendrePoly center boxSize α x * scaledLegendrePoly center boxSize β x) =
      (if α = β then ∏ m : Fin d, boxSize m else 0) /
        (legendreNormScale α * legendreNormScale β) :=
    eq_div_of_mul_eq hscale_ne (by linarith [hint_prob])
  rw [hdiv]
  split_ifs with hαβ
  · subst hαβ
    rw [legendreNormScale_def, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have h2m : (0 : ℝ) < 2 * (α m : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt h2m.le]
  · simp

end TensorLegendreBasis

/-! ### 3. Moment-Fitting Cubature Rules -/

section MomentFittingCubature

/-- Coordinate-wise characterization of the moment-fitting linear system $\Psi \vec{w} = \vec{b}$.
-/
theorem momentMatrix_mulVec_eq_momentRHS_iff {d : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (Fin d → ℝ)) (ψ : ι → (Fin d → ℝ) → ℝ) (pts : ι → Fin d → ℝ) (w : ι → ℝ) :
    (momentMatrix ψ pts).mulVec w = momentRHS Ω ψ ↔
      ∀ m : ι, ∑ q : ι, ψ m (pts q) * w q = (1 / volume.real Ω) * ∫ x in Ω, ψ m x := by
  simp only [funext_iff, Matrix.mulVec, dotProduct, momentMatrix_apply, momentRHS_apply]

/-- When the moment matrix $\Psi_{m, q} = \psi_m(\vec{x}_q)$ is nonsingular (`IsUnit Ψ.det`),
there exists a unique quadrature weight vector $\vec{w}$ solving $\Psi \vec{w} = \vec{b}$. -/
theorem exists_unique_momentFitting_weights {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Set (Fin d → ℝ)) (ψ : ι → (Fin d → ℝ) → ℝ) (pts : ι → Fin d → ℝ)
    (hdet : IsUnit (momentMatrix ψ pts).det) :
    ∃! w : ι → ℝ, (momentMatrix ψ pts).mulVec w = momentRHS Ω ψ := by
  refine ⟨(momentMatrix ψ pts)⁻¹.mulVec (momentRHS Ω ψ), ?_, ?_⟩
  · have h1 := Matrix.mulVec_mulVec (momentRHS Ω ψ) (momentMatrix ψ pts) (momentMatrix ψ pts)⁻¹
    rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] at h1
    exact h1
  · intro w hw
    have h2 := Matrix.mulVec_mulVec w (momentMatrix ψ pts)⁻¹ (momentMatrix ψ pts)
    rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, hw] at h2
    exact h2.symm

private lemma setIntegral_finset_sum_of_integrableOn {d : ℕ} {ι : Type*}
    (Ω : Set (Fin d → ℝ)) (s : Finset ι) {f : ι → (Fin d → ℝ) → ℝ}
    (hf : ∀ m ∈ s, IntegrableOn (f m) Ω) :
    (∫ x in Ω, ∑ m ∈ s, f m x) = ∑ m ∈ s, ∫ x in Ω, f m x := by
  classical
  have hboth :
      IntegrableOn (fun x ↦ ∑ m ∈ s, f m x) Ω ∧
        (∫ x in Ω, ∑ m ∈ s, f m x) = ∑ m ∈ s, ∫ x in Ω, f m x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfa : IntegrableOn (f a) Ω := hf a (Finset.mem_insert_self a s)
      obtain ⟨hfs_int, hfs_eq⟩ := ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
      have hsum : (fun x ↦ ∑ m ∈ insert a s, f m x) =
          fun x ↦ f a x + ∑ m ∈ s, f m x := by
        ext x; rw [Finset.sum_insert ha]
      rw [hsum]
      exact ⟨hfa.add hfs_int, by
        rw [integral_add hfa hfs_int, Finset.sum_insert ha, hfs_eq]⟩
  exact hboth.2

/-- **Exactness of moment-fitting cubature on the discrete dG space**: if `w` solves the
moment-fitting linear system `(momentMatrix ψ pts) *ᵥ w = momentRHS Ω ψ` on a cell `Ω` of
positive volume `0 < volume.real Ω`, then the resulting cubature rule integrates every function
$u = \sum_m c_m \psi_m$ in the span of $\{\psi_m\}_{m \in \iota}$ exactly:
$$|\Omega|\sum_{q} w_q u(\vec{x}_q) = \int_\Omega u\,\mathrm{d}V.$$ -/
theorem momentFitting_exact_on_span {d : ℕ} {ι : Type*} [Fintype ι]
    (Ω : Set (Fin d → ℝ)) (ψ : ι → (Fin d → ℝ) → ℝ) (pts : ι → Fin d → ℝ) (w : ι → ℝ)
    (hvol : 0 < volume.real Ω) (hfit : (momentMatrix ψ pts).mulVec w = momentRHS Ω ψ)
    (hψ : ∀ m : ι, IntegrableOn (ψ m) Ω) (c : ι → ℝ) :
    volume.real Ω * ∑ q : ι, w q * (∑ m : ι, c m * ψ m (pts q)) =
      ∫ x in Ω, ∑ m : ι, c m * ψ m x := by
  have hmom := (momentMatrix_mulVec_eq_momentRHS_iff Ω ψ pts w).mp hfit
  have hquad :
      (∑ q : ι, w q * (∑ m : ι, c m * ψ m (pts q))) =
      ∑ m : ι, c m * ((1 / volume.real Ω) * ∫ x in Ω, ψ m x) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc
      (∑ q : ι, w q * (c m * ψ m (pts q))) = c m * ∑ q : ι, ψ m (pts q) * w q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = c m * ((1 / volume.real Ω) * ∫ x in Ω, ψ m x) := by rw [hmom m]
  have hint :
      (∫ x in Ω, ∑ m : ι, c m * ψ m x) = ∑ m : ι, c m * ∫ x in Ω, ψ m x := by
    rw [setIntegral_finset_sum_of_integrableOn Ω Finset.univ fun m _ ↦ (hψ m).const_mul (c m)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcm : (fun x ↦ c m * ψ m x) = fun x ↦ c m • ψ m x := by ext x; simp [smul_eq_mul]
    rw [hcm, integral_smul, smul_eq_mul]
  rw [hquad, hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  field_simp [hvol.ne']

end MomentFittingCubature

/-! ### 4. Mimetic Constant Cell-Velocity Reconstruction -/

section MimeticVelocity

/-- Linearity of `mimeticCellVelocity` with respect to the volumetric facet fluxes `flux`. -/
theorem mimeticCellVelocity_linear_flux {d : ℕ} {Face : Type*} (s : Finset Face) (vol : ℝ)
    (flux₁ flux₂ : Face → ℝ) (a b : ℝ) (faceCenter : Face → Fin d → ℝ)
    (cellCenter : Fin d → ℝ) :
    mimeticCellVelocity s vol (fun f ↦ a * flux₁ f + b * flux₂ f) faceCenter cellCenter =
      a • mimeticCellVelocity s vol flux₁ faceCenter cellCenter +
        b • mimeticCellVelocity s vol flux₂ faceCenter cellCenter := by
  ext m
  simp only [mimeticCellVelocity_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Consistency of mimetic cell-velocity reconstruction**: for any polyhedral cell `C` and any
constant velocity field $\vec{v}(\vec{x}) = \vec{c} \in \mathbb{R}^d$, applying
`mimeticCellVelocity` to the exact volumetric facet fluxes
$v_f = \int_{\Gamma_f} \vec{c}\cdot\vec{n}_f\,\mathrm{d}\sigma$ reproduces $\vec{c}$ identically. -/
theorem mimeticCellVelocity_exact_of_const {d : ℕ} {Face : Type*} [Fintype Face]
    (C : PolyhedralCell d Face) (c : Fin d → ℝ) :
    mimeticCellVelocity Finset.univ (volume.real C.domain)
      (fun f ↦ C.faceInt f (fun _ ↦ ∑ m : Fin d, c m * C.faceNormal f m))
      C.faceCentroid C.centroid = c := by
  ext k
  rw [mimeticCellVelocity_apply]
  let ψ : (Fin d → ℝ) → ℝ := fun x ↦ x k - C.centroid k
  have hψ : ContDiff ℝ 1 ψ := (contDiff_pi.mp contDiff_id k).sub contDiff_const
  have hfderiv : ∀ (x : Fin d → ℝ) (m : Fin d),
      fderiv ℝ ψ x (Pi.single m 1) = if m = k then 1 else 0 := by
    intro x m
    have hsub : fderiv ℝ ψ x = fderiv ℝ (fun y : Fin d → ℝ ↦ y k) x := by
      simpa [ψ] using fderiv_sub_const (C.centroid k) (f := fun y : Fin d → ℝ ↦ y k) (x := x)
    have hproj : (fun y : Fin d → ℝ ↦ y k) =
        (ContinuousLinearMap.proj (R := ℝ) k : (Fin d → ℝ) → ℝ) := rfl
    rw [hsub, hproj, ContinuousLinearMap.fderiv]
    simp [Pi.single_apply, eq_comm]
  have hGG := NumericalAnalysis.FiniteVolume.hasCellGaussGreen_iff.mp C.gaussGreen c ψ hψ
  have hrhs : (∫ x in C.domain, ∑ m : Fin d, c m * fderiv ℝ ψ x (Pi.single m 1)) =
      volume.real C.domain * c k := by
    have hintegrand : (fun x : Fin d → ℝ ↦ ∑ m : Fin d, c m * fderiv ℝ ψ x (Pi.single m 1)) =
        fun _ ↦ c k := by
      ext x
      simp [hfderiv]
    rw [hintegrand, setIntegral_const, smul_eq_mul]
  have hlhs :
      (∑ f : Face, C.faceInt f (fun x ↦ (∑ m : Fin d, c m * C.faceNormal f m) * ψ x)) =
      ∑ f : Face,
        C.faceInt f (fun _ ↦ ∑ m : Fin d, c m * C.faceNormal f m) *
          (C.faceCentroid f k - C.centroid k) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    set vn : ℝ := ∑ m : Fin d, c m * C.faceNormal f m
    have hfun : (fun x : Fin d → ℝ ↦ vn * ψ x) =
        fun x ↦ vn * (fun y ↦ y k) x + (-vn * C.centroid k) * (fun _ ↦ (1 : ℝ)) x := by
      ext x; dsimp [ψ]; ring
    have hvn : C.faceInt f (fun _ ↦ vn) = vn * C.faceInt f (fun _ ↦ 1) := by
      have hlin := C.faceInt_linear f vn 0 (ψ₁ := fun _ ↦ (1 : ℝ)) (ψ₂ := fun _ ↦ (1 : ℝ))
        continuous_const continuous_const
      simpa using hlin
    rw [hfun, C.faceInt_linear f vn (-vn * C.centroid k)
      (continuous_apply k) continuous_const, C.faceCentroid_eq f k]
    change (vn * ((C.faceInt f fun _ ↦ 1) * C.faceCentroid f k) +
      -vn * C.centroid k * C.faceInt f (fun _ ↦ 1)) =
      C.faceInt f (fun _ ↦ vn) * (C.faceCentroid f k - C.centroid k)
    rw [hvn]
    ring
  rw [hlhs, hrhs] at hGG
  rw [hGG]
  field_simp [C.volume_pos.ne']

end MimeticVelocity

/-! ### 5. Local Order Reduction to $\mathrm{dG}(0)$ & Two-Phase Water Cut -/

section OrderReductionAndWaterCut

/-- Exact characterization of when `shouldReduceOrder` keeps the higher-order representation
(`= false`): intercell jump is within `jumpTol` and extrema stay within `[lo - ε, hi + ε]`. -/
theorem shouldReduceOrder_eq_false_iff {jumpTol ε lo hi maxJump uMin uMax : ℝ} :
    shouldReduceOrder jumpTol ε lo hi maxJump uMin uMax = false ↔
      maxJump ≤ jumpTol ∧ lo - ε ≤ uMin ∧ uMax ≤ hi + ε := by
  rw [shouldReduceOrder_def, decide_eq_false_iff_not]
  push Not
  rfl

/-- When `reduce = false`, `orderReducedCellField` preserves `u` identically on `Ω`. -/
@[simp]
theorem orderReducedCellField_of_false {d : ℕ} (Ω : Set (Fin d → ℝ))
    (u : (Fin d → ℝ) → ℝ) :
    orderReducedCellField Ω false u = Ω.indicator u := by
  ext x
  simp [orderReducedCellField_def]

/-- When `reduce = true`, `orderReducedCellField` projects `u` onto the constant $\mathrm{dG}(0)$
state `cellAverage Ω u` on `Ω`. -/
@[simp]
theorem orderReducedCellField_of_true {d : ℕ} (Ω : Set (Fin d → ℝ))
    (u : (Fin d → ℝ) → ℝ) :
    orderReducedCellField Ω true u = Ω.indicator (fun _ ↦ cellAverage Ω u) := by
  ext x
  simp [orderReducedCellField_def]

/-- **Exact cell-mass conservation under order reduction**: for any cell `Ω` of positive volume
`0 < volume.real Ω`, reducing to $\mathrm{dG}(0)$ (`reduce = true`) or retaining higher order
(`reduce = false`) preserves the exact cell integral $\int_\Omega u\,\mathrm{d}V$. -/
theorem integral_orderReducedCellField {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : MeasurableSet Ω)
    (hvol : 0 < volume.real Ω) (reduce : Bool) (u : (Fin d → ℝ) → ℝ) :
    ∫ x in Ω, orderReducedCellField Ω reduce u x = ∫ x in Ω, u x := by
  cases reduce
  · rw [orderReducedCellField_of_false, setIntegral_indicator hΩ, Set.inter_self]
  · rw [orderReducedCellField_of_true, setIntegral_indicator hΩ, Set.inter_self,
      setIntegral_const, smul_eq_mul, cellAverage_def]
    field_simp [hvol.ne']

/-- **Bounds preservation of the $\mathrm{dG}(0)$ cell average**: if
$u(\vec{x}) \in [\mathrm{lo}, \mathrm{hi}]$ a.e. on `Ω` with `0 < volume.real Ω` and
`volume Ω ≠ ⊤`, then `cellAverage Ω u ∈ [lo, hi]`. -/
theorem cellAverage_mem_Icc {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hvol_pos : 0 < volume.real Ω) (hvol_fin : volume Ω ≠ ⊤)
    {u : (Fin d → ℝ) → ℝ} (hu : IntegrableOn u Ω) {lo hi : ℝ}
    (hbnd : ∀ᵐ x ∂volume.restrict Ω, u x ∈ Set.Icc lo hi) :
    cellAverage Ω u ∈ Set.Icc lo hi := by
  have hfin : Fact (volume.restrict Ω Set.univ < ⊤) :=
    ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hvol_fin⟩
  have hlo_int : ∫ _ in Ω, lo ≤ ∫ x in Ω, u x :=
    setIntegral_mono_ae_restrict (integrableOn_const hvol_fin) hu
      (hbnd.mono fun _ hx ↦ hx.1)
  have hhi_int : ∫ x in Ω, u x ≤ ∫ _ in Ω, hi :=
    setIntegral_mono_ae_restrict hu (integrableOn_const hvol_fin)
      (hbnd.mono fun _ hx ↦ hx.2)
  rw [setIntegral_const, smul_eq_mul] at hlo_int hhi_int
  rw [Set.mem_Icc, cellAverage_def, one_div, inv_mul_eq_div, le_div_iff₀ hvol_pos,
    div_le_iff₀ hvol_pos]
  exact ⟨by linarith [show volume.real Ω * lo = lo * volume.real Ω by ring],
    by linarith [show volume.real Ω * hi = hi * volume.real Ω by ring]⟩

/-- Fractional water cut $f_w = \lambda_w / (\lambda_w + \lambda_o)$ in two-phase oil--water
displacement. -/
def waterCut (lamW lamO : ℝ) : ℝ :=
  lamW / (lamW + lamO)

theorem waterCut_def (lamW lamO : ℝ) :
    waterCut lamW lamO = lamW / (lamW + lamO) := rfl

/-- Water cut is nonnegative whenever water and oil mobilities are nonnegative. -/
theorem waterCut_nonneg {lamW lamO : ℝ} (hw : 0 ≤ lamW) (ho : 0 ≤ lamO) :
    0 ≤ waterCut lamW lamO :=
  div_nonneg hw (add_nonneg hw ho)

/-- Water cut is bounded above by $1$ whenever water and oil mobilities are nonnegative. -/
theorem waterCut_le_one {lamW lamO : ℝ} (hw : 0 ≤ lamW) (ho : 0 ≤ lamO) :
    waterCut lamW lamO ≤ 1 := by
  rcases eq_or_lt_of_le (add_nonneg hw ho) with h0 | hpos
  · rw [waterCut_def, ← h0, div_zero]
    exact zero_le_one
  · rw [waterCut_def, div_le_one hpos]
    linarith

/-- Monotonicity of water cut with respect to water saturation under Corey quadratic relative
permeabilities ($S_o = 1 - S_w$, positive viscosities $\mu_w, \mu_o > 0$, and
$S_w \in [S_{rw}, 1 - S_{ro}]$): higher water saturation yields strictly higher water cut. -/
theorem waterCut_mono_of_corey {Srw Sro μw μo Sw₁ Sw₂ : ℝ}
    (hμw : 0 < μw) (hμo : 0 < μo)
    (hscaleW : 0 < 1 - Srw - Sro) (hscaleO : 0 < 1 - Srw - Sro)
    (h1_lo : Srw ≤ Sw₁) (h2_hi : Sw₂ ≤ 1 - Sro) (hlt : Sw₁ < Sw₂) :
    let lamW : ℝ → ℝ := fun S ↦ phaseMobility (coreyQuadraticRelPerm Srw (1 - Srw - Sro) S) μw
    let lamO : ℝ → ℝ := fun S ↦ phaseMobility (coreyQuadraticRelPerm Sro (1 - Srw - Sro) (1 - S)) μo
    waterCut (lamW Sw₁) (lamO Sw₁) < waterCut (lamW Sw₂) (lamO Sw₂) := by
  intro lamW lamO
  have h1_hi : Sw₁ < 1 - Sro := hlt.trans_le h2_hi
  have h2_lo : Srw < Sw₂ := h1_lo.trans_lt hlt
  have hkrW₁_nn : 0 ≤ coreyQuadraticRelPerm Srw (1 - Srw - Sro) Sw₁ :=
    sq_nonneg _
  have hkrW_lt : coreyQuadraticRelPerm Srw (1 - Srw - Sro) Sw₁ <
      coreyQuadraticRelPerm Srw (1 - Srw - Sro) Sw₂ := by
    rw [coreyQuadraticRelPerm_def, coreyQuadraticRelPerm_def,
      max_eq_right (sub_nonneg.mpr h1_lo), max_eq_right (sub_nonneg.mpr h2_lo.le)]
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (sub_lt_sub_right hlt Srw) hscaleW)
      (div_nonneg (sub_nonneg.mpr h1_lo) hscaleW.le) two_ne_zero
  have hkrO₂_nn : 0 ≤ coreyQuadraticRelPerm Sro (1 - Srw - Sro) (1 - Sw₂) :=
    sq_nonneg _
  have hkrO_lt : coreyQuadraticRelPerm Sro (1 - Srw - Sro) (1 - Sw₂) <
      coreyQuadraticRelPerm Sro (1 - Srw - Sro) (1 - Sw₁) := by
    rw [coreyQuadraticRelPerm_def, coreyQuadraticRelPerm_def,
      max_eq_right (by linarith : 0 ≤ 1 - Sw₂ - Sro),
      max_eq_right (by linarith : 0 ≤ 1 - Sw₁ - Sro)]
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (by linarith) hscaleO)
      (div_nonneg (by linarith) hscaleO.le) two_ne_zero
  have hlamW₁_nn : 0 ≤ lamW Sw₁ := div_nonneg hkrW₁_nn hμw.le
  have hlamW_lt : lamW Sw₁ < lamW Sw₂ := div_lt_div_of_pos_right hkrW_lt hμw
  have hlamO₂_nn : 0 ≤ lamO Sw₂ := div_nonneg hkrO₂_nn hμo.le
  have hlamO_lt : lamO Sw₂ < lamO Sw₁ := div_lt_div_of_pos_right hkrO_lt hμo
  have hden₁ : 0 < lamW Sw₁ + lamO Sw₁ := by linarith
  have hden₂ : 0 < lamW Sw₂ + lamO Sw₂ := by linarith
  rw [waterCut_def, waterCut_def, div_lt_div_iff₀ hden₁ hden₂]
  nlinarith

/-- Non-degenerate 3D ($d = 3$) unit-cube polyhedral cell and $\mathrm{dG}(1)$ witness
(`card_degreeLeIndex 3 1 = 4`) simultaneously verifying `PolyhedralCell`, exact constant-velocity
mimetic reconstruction, exact 4-point moment-fitting cubature, and mass-preserving order
reduction. -/
theorem exists_threeDim_dg_cell_witness :
    ∃ (C : PolyhedralCell 3 (Fin 3 × Bool)) (pts : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ),
      Fintype.card (MultiIndex.DegreeLeIndex 3 1) = 4 ∧
      (∀ c : Fin 3 → ℝ,
        mimeticCellVelocity Finset.univ (volume.real C.domain)
          (fun f ↦ C.faceInt f (fun _ ↦ ∑ m : Fin 3, c m * C.faceNormal f m))
          C.faceCentroid C.centroid = c) ∧
      (∀ c : Fin 4 → ℝ,
        let ψ : Fin 4 → (Fin 3 → ℝ) → ℝ :=
          fun q x ↦ if q = 0 then 1 else x ⟨q.1 - 1, by omega⟩
        volume.real C.domain * ∑ q : Fin 4, w q * (∑ m : Fin 4, c m * ψ m (pts q)) =
          ∫ x in C.domain, ∑ m : Fin 4, c m * ψ m x) := by
  let L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    NumericalAnalysis.FiniteVolume.uniformCubeEquiv 3 (one_ne_zero : (1 : ℝ) ≠ 0)
  let p₀ : Fin 3 → ℝ := fun _ ↦ 0
  let dom : Set (Fin 3 → ℝ) := Set.Icc (0 : Fin 3 → ℝ) 1
  have himg : ((fun u ↦ p₀ + L u) '' Set.Icc (0 : Fin 3 → ℝ) 1) = dom := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc, p₀, L,
      NumericalAnalysis.FiniteVolume.uniformCubeEquiv_apply, dom, one_smul]
    refine ⟨?_, fun hx ↦ ⟨x, hx, by ext m; simp⟩⟩
    rintro ⟨u, hu, rfl⟩
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · have h0 := hu.1 m; simp only [Pi.add_apply, Pi.zero_apply, zero_add] at h0 ⊢; exact h0
    · have h1 := hu.2 m; simp only [Pi.add_apply, zero_add] at h1 ⊢; exact h1
  have hdom_eq : dom =
      NumericalAnalysis.FiniteVolume.uniformCubeCell (d := 3) (r := 1) one_ne_zero 0 := by
    ext x
    simp only [dom, NumericalAnalysis.FiniteVolume.mem_uniformCubeCell_iff zero_lt_one,
      Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, Int.cast_zero, mul_zero,
      zero_add, mul_one]
    exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  have hvol : volume.real dom = 1 := by
    rw [hdom_eq, NumericalAnalysis.FiniteVolume.volume_real_uniformCubeCell zero_lt_one 0]
    norm_num
  have hGG := NumericalAnalysis.FiniteVolume.hasCellGaussGreen_affineParallelepiped L p₀
  rw [himg] at hGG
  let C : PolyhedralCell 3 (Fin 3 × Bool) :=
    { domain := dom
      measurableSet_domain := measurableSet_Icc
      isCompact_domain := isCompact_Icc
      volume_pos := by rw [hvol]; exact zero_lt_one
      interior_nonempty := ⟨fun _ ↦ 1 / 2, by
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
        refine ⟨1 / 2, by norm_num, fun y hy ↦ ⟨fun m ↦ ?_, fun m ↦ ?_⟩⟩
        · have hdist := (dist_pi_lt_iff (by norm_num)).mp hy m
          rw [Real.dist_eq, abs_lt] at hdist
          simp only [Pi.zero_apply]
          linarith [hdist.1]
        · have hdist := (dist_pi_lt_iff (by norm_num)).mp hy m
          rw [Real.dist_eq, abs_lt] at hdist
          simp only [Pi.one_apply]
          linarith [hdist.2]⟩
      centroid := fun _ ↦ 1 / 2
      centroid_eq := fun m ↦ by
        rw [hvol]
        norm_num
        rw [hdom_eq, NumericalAnalysis.FiniteVolume.uniformCubeCell_eq_pi_Icc zero_lt_one 0]
        simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_add, mul_one]
        have hpi : (volume : Measure (Fin 3 → ℝ)).restrict
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) =
            Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
          change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)).restrict
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) = _
          rw [Measure.restrict_pi_pi]
        have hprod : (fun x : Fin 3 → ℝ ↦ x m) =
            fun x ↦ ∏ j : Fin 3, (fun t : ℝ ↦ if j = m then t else (1 : ℝ)) (x j) := by
          ext x
          rw [Finset.prod_ite_eq']
          simp
        rw [hpi, hprod,
          integral_fintype_prod_eq_prod (fun j (t : ℝ) ↦ if j = m then t else (1 : ℝ))]
        have h1d : ∀ j : Fin 3,
            (∫ t in Set.Icc (0 : ℝ) 1, (if j = m then t else (1 : ℝ))) =
              if j = m then (1 / 2 : ℝ) else 1 := by
          intro j
          split_ifs with hjm
          · rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le zero_le_one, integral_id]
            norm_num
          · rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, mul_one]
        simp_rw [h1d]
        rw [Finset.prod_ite_eq']
        simp
      boxSize := fun _ ↦ 1
      boxSize_pos := fun _ ↦ zero_lt_one
      mem_boundingBox := fun x hx m ↦ by
        have hm0 : (0 : ℝ) ≤ x m := hx.1 m
        have hm1 : x m ≤ (1 : ℝ) := hx.2 m
        rw [abs_le]
        constructor <;> linarith
      faceInt := NumericalAnalysis.FiniteVolume.parallelepipedFaceInt L p₀
      faceNormal := NumericalAnalysis.FiniteVolume.parallelepipedFaceNormal L
      faceArea_pos := fun f ↦ by
        rw [NumericalAnalysis.FiniteVolume.parallelepipedFaceInt_one,
          NumericalAnalysis.FiniteVolume.det_uniformCubeEquiv]
        norm_num
      faceCentroid := fun f m ↦
        NumericalAnalysis.FiniteVolume.parallelepipedFaceInt L p₀ f (fun x ↦ x m)
      faceCentroid_eq := fun f m ↦ by
        rw [NumericalAnalysis.FiniteVolume.parallelepipedFaceInt_one,
          NumericalAnalysis.FiniteVolume.det_uniformCubeEquiv]
        norm_num
      faceInt_linear := fun f a b {ψ₁ ψ₂} hψ₁ hψ₂ ↦
        NumericalAnalysis.FiniteVolume.parallelepipedFaceInt_linear L p₀ f a b hψ₁ hψ₂
      gaussGreen := hGG }
  let pts : Fin 4 → Fin 3 → ℝ := fun q m ↦
    if q.1 = m.1 + 1 then 1 else 0
  let w : Fin 4 → ℝ := fun q ↦ if q = 0 then -(1 / 2 : ℝ) else 1 / 2
  refine ⟨C, pts, w, card_degreeLeIndex_one 3,
    fun c ↦ mimeticCellVelocity_exact_of_const C c, fun c ↦ ?_⟩
  let ψ : Fin 4 → (Fin 3 → ℝ) → ℝ := fun q x ↦ if q = 0 then 1 else x ⟨q.1 - 1, by omega⟩
  have hfit : (momentMatrix ψ pts).mulVec w = momentRHS C.domain ψ := by
    rw [momentMatrix_mulVec_eq_momentRHS_iff]
    intro m
    have hrhs_m : (1 / volume.real C.domain) * ∫ x in C.domain, ψ m x =
        if m = 0 then 1 else 1 / 2 := by
      have hc_vol : volume.real C.domain = 1 := hvol
      rw [hc_vol, one_div, inv_one, one_mul]
      fin_cases m
      · have hψ0 : ψ 0 = fun _ ↦ (1 : ℝ) := rfl
        change ∫ x in C.domain, ψ 0 x = 1
        rw [hψ0, setIntegral_const, hc_vol, smul_eq_mul, mul_one]
      · have hc0 := (C.centroid_eq 0).symm
        rw [hc_vol, one_div, inv_one, one_mul] at hc0
        exact hc0
      · have hc1 := (C.centroid_eq 1).symm
        rw [hc_vol, one_div, inv_one, one_mul] at hc1
        exact hc1
      · have hc2 := (C.centroid_eq 2).symm
        rw [hc_vol, one_div, inv_one, one_mul] at hc2
        exact hc2
    rw [hrhs_m]
    fin_cases m
    · simp [Fin.sum_univ_four, ψ, pts, w]; norm_num
    · simp [Fin.sum_univ_four, ψ, pts, w]
    · simp [Fin.sum_univ_four, ψ, pts, w]
    · simp [Fin.sum_univ_four, ψ, pts, w]
  have hψ_int : ∀ m : Fin 4, IntegrableOn (ψ m) C.domain := fun m ↦ by
    have hcont : Continuous (ψ m) := by
      fin_cases m
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_apply 2
    exact hcont.continuousOn.integrableOn_compact C.isCompact_domain
  exact momentFitting_exact_on_span C.domain ψ pts w C.volume_pos hfit hψ_int c

end OrderReductionAndWaterCut

end Papers.arxiv_2001_01630
