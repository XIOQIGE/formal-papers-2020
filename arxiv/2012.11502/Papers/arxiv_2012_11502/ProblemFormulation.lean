module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Jiani Wang, Liwei Zhang,
   "Majorized Semi-proximal Alternating Coordinate Method for Nonsmooth Convex-Concave Minimax
   Optimization", arXiv:2012.11502 (v1), https://arxiv.org/abs/2012.11502. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Problem Formulation and Majorized Saddle-Coupling Calculus

Nonsmooth convex-concave minimax formulation and static majorized coupling calculus for
`arXiv:2012.11502v1` (`Majorized-spADM-minmax-Dec22.tex`,
Sections 1 and 3) over product real inner product and Hilbert spaces `WithLp 2 (X × Y)`:

- **Product `L²` calculus**: coordinate inclusions `inlL2`, `inrL2`, partial Fréchet derivatives
  `pderivX`, `pderivY`, twisted saddle differential `twistedFDeriv` (`norm_twistedFDeriv_sub_eq`),
  and Riesz partial/saddle gradients `pgradX`, `pgradY`, `saddleGrad` (`norm_saddleGrad_sub_eq`).
- **Minimax formulation and constrained reductions**: extended-real `minimaxLagrangian`, domain
  `effDomProd`, `saddlePointSet`, constrained reduction `IsConstrainedSaddlePoint`, and
  graph-convex preimage reduction via `IsGraphConvex`.
- **Majorized models and four-point difference bounds**: `IsMajorizedConvexConcaveOn` (with
  subgradient bounds and monotonicity of `twistedFDeriv` and `saddleGrad`), `HasLipschitzFDerivOn`,
  models `majorizedK`, `majorizedL`, coupling differences `couplingDiffK`, `couplingDiffL`,
  `majorizedDiffK`, `majorizedDiffL`, four-difference bounds with `η₀` and `majorizedLipConst`, and
  instantiation on continuous bilinear couplings `bilinearCoupling`.

## Main declarations

- `inlL2`, `inrL2`, `pderivX`, `pderivY`, `twistedFDeriv`, `pgradX`, `pgradY`, `saddleGrad`,
  `norm_twistedFDeriv_sub_eq`, `norm_saddleGrad_sub_eq`.
- `minimaxLagrangian`, `effDomProd`, `saddlePointSet`, `mem_effDomProd_of_mem_saddlePointSet`,
  `mem_saddlePointSet_iff_toReal`, `IsConstrainedSaddlePoint`,
  `mem_saddlePointSet_charIndicator_iff`, `IsGraphConvex`, `convex_preimage_of_isGraphConvex`,
  `mem_saddlePointSet_charIndicator_comp_iff`.
- `IsMajorizedConvexConcaveOn`, `sub_le_twistedFDeriv_of_isMajorizedConvexConcaveOn`,
  `inner_saddleGrad_sub_nonneg_of_isMajorizedConvexConcaveOn`, `HasLipschitzFDerivOn`,
  `majorizedK`, `majorizedL`, `couplingDiffK`, `couplingDiffL`,
  `norm_couplingDiffK_four_diff_le`, `norm_couplingDiffL_four_diff_le`, `majorizedDiffK`,
  `majorizedDiffL`, `majorizedLipConst`, `norm_majorizedDiffK_four_diff_le`,
  `norm_majorizedDiffL_four_diff_le`, `bilinearCoupling`,
  `isMajorizedConvexConcaveOn_bilinearCoupling`, `hasLipschitzFDerivOn_bilinearCoupling`.

## Source correspondence

Anchored to `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`):

- `\label{cminimax}`, `\label{ass-o}`: `minimaxLagrangian`, `effDomProd`, `saddlePointSet`,
  `mem_effDomProd_of_mem_saddlePointSet`, `mem_saddlePointSet_iff_toReal`,
  `mem_saddlePointSet_iff_couplingDiffL_nonneg`.
- `\label{ex-1}`, `\label{Ecminimax}`: `IsConstrainedSaddlePoint`, `effDomProd_charIndicator`,
  `minimaxLagrangian_charIndicator_of_mem`, `mem_saddlePointSet_charIndicator_iff`,
  `inGamma0_charIndicator_pair`.
- `\label{ex-2}`: `IsGraphConvex`, `isGraphConvex_sub_image_of_linear`,
  `convex_preimage_of_isGraphConvex`, `isClosed_and_convex_preimage_of_isGraphConvex`,
  `charIndicator_preimage_apply`, `inGamma0_charIndicator_comp`,
  `mem_saddlePointSet_charIndicator_comp_iff`.
- `\label{K-cc}`, `\label{def-LB-f}`, `\label{def-LB-g}`, `\label{hatSigma}`, `\label{assu-K}`:
  `inlL2`, `inrL2`, `pderivX`, `pderivY`, `twistedFDeriv`, `pgradX`, `pgradY`, `saddleGrad`,
  `IsMajorizedConvexConcaveOn`, `HasLipschitzFDerivOn`, `majorizedK`, `majorizedL`,
  `sub_le_twistedFDeriv_of_isMajorizedConvexConcaveOn`,
  `inner_saddleGrad_sub_nonneg_of_isMajorizedConvexConcaveOn`, `bilinearCoupling`,
  `isMajorizedConvexConcaveOn_bilinearCoupling`, `hasLipschitzFDerivOn_bilinearCoupling`.
- `\label{4diff}`, `\label{4diffa}`, `\label{f1}`, `\label{f2}`, `\label{f3}`: `couplingDiffK`,
  `couplingDiffL`, `couplingDiffL_four_diff_eq`, `norm_couplingDiffK_four_diff_le`,
  `norm_couplingDiffL_four_diff_le`, `majorizedDiffK`, `majorizedDiffL`,
  `majorizedDiffK_add_add_self`, `majorizedDiffK_add_self`, `majorizedDiffK_add_add_shift`,
  `majorizedLipConst`, `majorizedDiffL_four_diff_eq`, `norm_majorizedDiffK_four_diff_le`,
  `norm_majorizedDiffL_four_diff_le`, `norm_majorizedDiffL_three_point_le`.

## Formalization notes

None.
-/

public section

open Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2012_11502

/-! ### Product `L²` Coordinate Embeddings, Partial Derivatives, and Saddle Gradients -/

section ProductInclusions
variable (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Continuous linear embedding $x \mapsto (x, 0)$ into the `L²` product `WithLp 2 (X × Y)`. -/
@[expose] def inlL2 : X →L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp (.inl ℝ X Y)
theorem inlL2_def :
    inlL2 X Y = (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
      (.inl ℝ X Y) := rfl
@[grind =] theorem inlL2_apply (x : X) : inlL2 X Y x = WithLp.toLp 2 (x, (0 : Y)) := rfl

/-- Continuous linear embedding $y \mapsto (0, y)$ into the `L²` product `WithLp 2 (X × Y)`. -/
@[expose] def inrL2 : Y →L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp (.inr ℝ X Y)
theorem inrL2_def :
    inrL2 X Y = (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
      (.inr ℝ X Y) := rfl
@[grind =] theorem inrL2_apply (y : Y) : inrL2 X Y y = WithLp.toLp 2 ((0 : X), y) := rfl
end ProductInclusions

section ProductCalculus
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The first-coordinate `L²` inclusion preserves norms: `‖inlL2 X Y x‖ = ‖x‖`. -/
theorem norm_inlL2_apply (x : X) : ‖inlL2 X Y x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp [inlL2_apply]

/-- The second-coordinate `L²` inclusion preserves norms: `‖inrL2 X Y y‖ = ‖y‖`. -/
theorem norm_inrL2_apply (y : Y) : ‖inrL2 X Y y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp [inrL2_apply]

private lemma norm_inlL2_le : ‖inlL2 X Y‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [norm_inlL2_apply, one_mul]
private lemma norm_inrL2_le : ‖inrL2 X Y‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by rw [norm_inrL2_apply, one_mul]

/-- Coordinate decomposition of `WithLp.toLp 2 (x, y)` as `inlL2 X Y x + inrL2 X Y y`. -/
theorem toLp_eq_inlL2_add_inrL2 (x : X) (y : Y) :
    WithLp.toLp 2 (x, y) = inlL2 X Y x + inrL2 X Y y :=
  WithLp.ofLp_injective 2 <| Prod.ext (add_zero x).symm (zero_add y).symm

/-- Partial Fréchet derivative $\mathrm{D}_x K(z) : X \to_L \mathbb{R}$ along the first factor. -/
@[expose]
noncomputable def pderivX (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) : X →L[ℝ] ℝ :=
  (fderiv ℝ K z).comp (inlL2 X Y)
theorem pderivX_def (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    pderivX K z = (fderiv ℝ K z).comp (inlL2 X Y) := rfl
@[grind =] theorem pderivX_apply (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) (dx : X) :
    pderivX K z dx = fderiv ℝ K z (WithLp.toLp 2 (dx, 0)) := rfl

/-- Partial Fréchet derivative $\mathrm{D}_y K(z) : Y \to_L \mathbb{R}$ along the second factor. -/
@[expose]
noncomputable def pderivY (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) : Y →L[ℝ] ℝ :=
  (fderiv ℝ K z).comp (inrL2 X Y)
theorem pderivY_def (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    pderivY K z = (fderiv ℝ K z).comp (inrL2 X Y) := rfl
@[grind =] theorem pderivY_apply (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) (dy : Y) :
    pderivY K z dy = fderiv ℝ K z (WithLp.toLp 2 (0, dy)) := rfl

/-- The total Fréchet derivative on `WithLp 2 (X × Y)` splits into `pderivX` plus `pderivY`. -/
theorem fderiv_apply_toLp_eq_pderivX_add_pderivY (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) (dx : X) (dy : Y) :
    fderiv ℝ K z (WithLp.toLp 2 (dx, dy)) = pderivX K z dx + pderivY K z dy := by
  rw [toLp_eq_inlL2_add_inrL2, map_add]; rfl

private lemma norm_pderivX_sub_le (K : WithLp 2 (X × Y) → ℝ) (z z' : WithLp 2 (X × Y)) :
    ‖pderivX K z - pderivX K z'‖ ≤ ‖fderiv ℝ K z - fderiv ℝ K z'‖ := by
  have hcomp : pderivX K z - pderivX K z' = (fderiv ℝ K z - fderiv ℝ K z').comp (inlL2 X Y) := by
    ext dx; simp [pderivX_apply, inlL2_apply]
  rw [hcomp]; exact ((fderiv ℝ K z - fderiv ℝ K z').opNorm_comp_le (inlL2 X Y)).trans
    (mul_le_of_le_one_right (norm_nonneg _) norm_inlL2_le)

private lemma norm_pderivY_sub_le (K : WithLp 2 (X × Y) → ℝ) (z z' : WithLp 2 (X × Y)) :
    ‖pderivY K z - pderivY K z'‖ ≤ ‖fderiv ℝ K z - fderiv ℝ K z'‖ := by
  have hcomp : pderivY K z - pderivY K z' = (fderiv ℝ K z - fderiv ℝ K z').comp (inrL2 X Y) := by
    ext dy; simp [pderivY_apply, inrL2_apply]
  rw [hcomp]; exact ((fderiv ℝ K z - fderiv ℝ K z').opNorm_comp_le (inrL2 X Y)).trans
    (mul_le_of_le_one_right (norm_nonneg _) norm_inrL2_le)

/-- Joint differentiability of $K$ at $(x, y)$ implies Fréchet differentiability of the slice
$x' \mapsto K(x', y)$ with derivative `pderivX K (WithLp.toLp 2 (x, y))`. -/
theorem hasFDerivAt_slice_left {K : WithLp 2 (X × Y) → ℝ} {x : X} {y : Y}
    (hK : DifferentiableAt ℝ K (WithLp.toLp 2 (x, y))) :
    HasFDerivAt (fun x' ↦ K (WithLp.toLp 2 (x', y))) (pderivX K (WithLp.toLp 2 (x, y))) x := by
  have hin := ((inlL2 X Y).hasFDerivAt (x := x)).add (hasFDerivAt_const (inrL2 X Y y) x)
  rw [add_zero] at hin
  have hK' : HasFDerivAt K (fderiv ℝ K (WithLp.toLp 2 (x, y)))
      ((⇑(inlL2 X Y) + fun _ : X ↦ inrL2 X Y y) x) := by
    change HasFDerivAt K (fderiv ℝ K (WithLp.toLp 2 (x, y))) (inlL2 X Y x + inrL2 X Y y)
    rw [← toLp_eq_inlL2_add_inrL2]; exact hK.hasFDerivAt
  have hcomp := hK'.comp x hin
  have hfun : K ∘ (⇑(inlL2 X Y) + fun _ : X ↦ inrL2 X Y y) =
      fun x' : X ↦ K (WithLp.toLp 2 (x', y)) := by
    ext x'; exact congrArg K (toLp_eq_inlL2_add_inrL2 x' y).symm
  rwa [hfun] at hcomp

/-- Joint differentiability of $K$ at $(x, y)$ implies Fréchet differentiability of the slice
$y' \mapsto K(x, y')$ with derivative `pderivY K (WithLp.toLp 2 (x, y))`. -/
theorem hasFDerivAt_slice_right {K : WithLp 2 (X × Y) → ℝ} {x : X} {y : Y}
    (hK : DifferentiableAt ℝ K (WithLp.toLp 2 (x, y))) :
    HasFDerivAt (fun y' ↦ K (WithLp.toLp 2 (x, y'))) (pderivY K (WithLp.toLp 2 (x, y))) y := by
  have hin := (hasFDerivAt_const (inlL2 X Y x) y).add ((inrL2 X Y).hasFDerivAt (x := y))
  rw [zero_add] at hin
  have hK' : HasFDerivAt K (fderiv ℝ K (WithLp.toLp 2 (x, y)))
      ((fun _ : Y ↦ inlL2 X Y x) + ⇑(inrL2 X Y) <| y) := by
    change HasFDerivAt K (fderiv ℝ K (WithLp.toLp 2 (x, y))) (inlL2 X Y x + inrL2 X Y y)
    rw [← toLp_eq_inlL2_add_inrL2]; exact hK.hasFDerivAt
  have hcomp := hK'.comp y hin
  have hfun : K ∘ ((fun _ : Y ↦ inlL2 X Y x) + ⇑(inrL2 X Y)) =
      fun y' : Y ↦ K (WithLp.toLp 2 (x, y')) := by
    ext y'; exact congrArg K (toLp_eq_inlL2_add_inrL2 x y').symm
  rwa [hfun] at hcomp

/-- Sign-twisted saddle differential
$h = (h_x, h_y) \mapsto \mathrm{D}_x K(z) h_x - \mathrm{D}_y K(z) h_y$. -/
@[expose] noncomputable def twistedFDeriv (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    WithLp 2 (X × Y) →L[ℝ] ℝ :=
  (fderiv ℝ K z).comp (MonotoneOperator.prodMetricOp (.id ℝ X) (-.id ℝ Y))
theorem twistedFDeriv_def (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    twistedFDeriv K z =
      (fderiv ℝ K z).comp (MonotoneOperator.prodMetricOp (.id ℝ X) (-.id ℝ Y)) := rfl
@[simp, grind =] theorem twistedFDeriv_apply (K : WithLp 2 (X × Y) → ℝ) (z h : WithLp 2 (X × Y)) :
    twistedFDeriv K z h = pderivX K z h.ofLp.1 - pderivY K z h.ofLp.2 := by
  rw [twistedFDeriv_def, ContinuousLinearMap.comp_apply, MonotoneOperator.prodMetricOp_apply,
    ContinuousLinearMap.id_apply, neg_apply, ContinuousLinearMap.id_apply,
    fderiv_apply_toLp_eq_pderivX_add_pderivY, map_neg, sub_eq_add_neg]

private lemma norm_comp_signFlip_eq (ℓ : WithLp 2 (X × Y) →L[ℝ] ℝ) :
    ‖ℓ.comp (MonotoneOperator.prodMetricOp (.id ℝ X) (-.id ℝ Y))‖ = ‖ℓ‖ := by
  set J := MonotoneOperator.prodMetricOp (ContinuousLinearMap.id ℝ X) (-ContinuousLinearMap.id ℝ Y)
  have hJ_norm (h : WithLp 2 (X × Y)) : ‖J h‖ = ‖h‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]; simp [J]
  have hJ_le : ‖J‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by rw [hJ_norm, one_mul]
  have hJJ : (ℓ.comp J).comp J = ℓ := by
    ext h; simp only [J, ContinuousLinearMap.comp_apply, MonotoneOperator.prodMetricOp_apply,
      ContinuousLinearMap.id_apply, neg_apply, neg_neg]
  refine le_antisymm ((ℓ.opNorm_comp_le J).trans (mul_le_of_le_one_right (norm_nonneg _) hJ_le)) ?_
  calc ‖ℓ‖ = ‖(ℓ.comp J).comp J‖ := by rw [hJJ]
    _ ≤ ‖ℓ.comp J‖ * ‖J‖ := (ℓ.comp J).opNorm_comp_le J
    _ ≤ ‖ℓ.comp J‖ := mul_le_of_le_one_right (norm_nonneg _) hJ_le

/-- The operator norm of `twistedFDeriv K z - twistedFDeriv K z'` equals that of
`fderiv ℝ K z - fderiv ℝ K z'`. -/
theorem norm_twistedFDeriv_sub_eq (K : WithLp 2 (X × Y) → ℝ) (z z' : WithLp 2 (X × Y)) :
    ‖twistedFDeriv K z - twistedFDeriv K z'‖ = ‖fderiv ℝ K z - fderiv ℝ K z'‖ := by
  have hsub : twistedFDeriv K z - twistedFDeriv K z' = (fderiv ℝ K z - fderiv ℝ K z').comp
      (MonotoneOperator.prodMetricOp (.id ℝ X) (-.id ℝ Y)) := by ext h; rfl
  rw [hsub, norm_comp_signFlip_eq]

/-- Riesz partial gradient $\nabla_x K(z) \in X$ representing `pderivX K z`. -/
@[expose]
noncomputable def pgradX [CompleteSpace X] (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) : X :=
  (InnerProductSpace.toDual ℝ X).symm (pderivX K z)
theorem pgradX_def [CompleteSpace X] (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    pgradX K z = (InnerProductSpace.toDual ℝ X).symm (pderivX K z) := rfl
@[simp, grind =] theorem inner_pgradX [CompleteSpace X] (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) (dx : X) : ⟪pgradX K z, dx⟫_ℝ = pderivX K z dx :=
  InnerProductSpace.toDual_symm_apply

/-- Riesz partial gradient $\nabla_y K(z) \in Y$ representing `pderivY K z`. -/
@[expose]
noncomputable def pgradY [CompleteSpace Y] (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) : Y :=
  (InnerProductSpace.toDual ℝ Y).symm (pderivY K z)
theorem pgradY_def [CompleteSpace Y] (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    pgradY K z = (InnerProductSpace.toDual ℝ Y).symm (pderivY K z) := rfl
@[simp, grind =] theorem inner_pgradY [CompleteSpace Y] (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) (dy : Y) : ⟪pgradY K z, dy⟫_ℝ = pderivY K z dy :=
  InnerProductSpace.toDual_symm_apply

/-- Riesz saddle gradient operator
$\widetilde{\mathrm{D}} K(z) = (\nabla_x K(z), -\nabla_y K(z)) \in X \times_2 Y$. -/
@[expose]
noncomputable def saddleGrad [CompleteSpace X] [CompleteSpace Y] (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) : WithLp 2 (X × Y) := WithLp.toLp 2 (pgradX K z, -pgradY K z)
theorem saddleGrad_def [CompleteSpace X] [CompleteSpace Y] (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) : saddleGrad K z = WithLp.toLp 2 (pgradX K z, -pgradY K z) := rfl
@[simp, grind =] theorem saddleGrad_fst [CompleteSpace X] [CompleteSpace Y]
    (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) : (saddleGrad K z).fst = pgradX K z := rfl
@[simp, grind =] theorem saddleGrad_snd [CompleteSpace X] [CompleteSpace Y]
    (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) : (saddleGrad K z).snd = -pgradY K z := rfl

/-- The `L²` inner product with `saddleGrad K z` represents `twistedFDeriv K z`. -/
@[grind =] theorem inner_saddleGrad [CompleteSpace X] [CompleteSpace Y] (K : WithLp 2 (X × Y) → ℝ)
    (z h : WithLp 2 (X × Y)) : ⟪saddleGrad K z, h⟫_ℝ = twistedFDeriv K z h := by
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, saddleGrad_fst, saddleGrad_snd,
    inner_neg_left, inner_pgradX, inner_pgradY, twistedFDeriv_apply, WithLp.ofLp_fst,
    WithLp.ofLp_snd, sub_eq_add_neg]

/-- The `L²` norm of `saddleGrad K z - saddleGrad K z'` equals the operator norm of
`fderiv ℝ K z - fderiv ℝ K z'`. -/
theorem norm_saddleGrad_sub_eq [CompleteSpace X] [CompleteSpace Y] (K : WithLp 2 (X × Y) → ℝ)
    (z z' : WithLp 2 (X × Y)) :
    ‖saddleGrad K z - saddleGrad K z'‖ = ‖fderiv ℝ K z - fderiv ℝ K z'‖ := by
  have hdual : InnerProductSpace.toDualMap ℝ (WithLp 2 (X × Y))
      (saddleGrad K z - saddleGrad K z') = twistedFDeriv K z - twistedFDeriv K z' := by
    ext h
    change ⟪saddleGrad K z - saddleGrad K z', h⟫_ℝ = twistedFDeriv K z h - twistedFDeriv K z' h
    rw [inner_sub_left, inner_saddleGrad, inner_saddleGrad]
  rw [← (InnerProductSpace.toDualMap ℝ (WithLp 2 (X × Y))).norm_map, hdual,
    norm_twistedFDeriv_sub_eq]

/-- Pythagorean identity equating squared partial-gradient differences to the squared operator-norm
difference of `fderiv ℝ K`. -/
theorem norm_pgradX_sub_sq_add_norm_pgradY_sub_sq [CompleteSpace X] [CompleteSpace Y]
    (K : WithLp 2 (X × Y) → ℝ) (z z' : WithLp 2 (X × Y)) :
    ‖pgradX K z - pgradX K z'‖ ^ 2 + ‖pgradY K z - pgradY K z'‖ ^ 2 =
      ‖fderiv ℝ K z - fderiv ℝ K z'‖ ^ 2 := by
  rw [← norm_saddleGrad_sub_eq, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
    saddleGrad_fst, saddleGrad_fst, saddleGrad_snd, saddleGrad_snd]
  have hneg : -pgradY K z - -pgradY K z' = -(pgradY K z - pgradY K z') := by abel
  rw [hneg, norm_neg]
end ProductCalculus

/-! ### Minimax Lagrangian, Effective Domain, Saddle Points, and Constrained Reductions -/

section MinimaxFormulation
variable {X Y : Type*}

/-- Nonsmooth minimax Lagrangian $L(x, y) = f(x) + K(x, y) - g(y)$ valued in `EReal`. -/
@[expose]
noncomputable def minimaxLagrangian (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) : EReal := f z.ofLp.1 + (K z : EReal) - g z.ofLp.2
theorem minimaxLagrangian_def (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) :
    minimaxLagrangian f g K z = f z.ofLp.1 + (K z : EReal) - g z.ofLp.2 := rfl

/-- Product effective domain $\mathrm{dom}\, f \times \mathrm{dom}\, g \subseteq X \times_2 Y$. -/
@[expose] def effDomProd (f : X → EReal) (g : Y → EReal) : Set (WithLp 2 (X × Y)) :=
  {z | f z.ofLp.1 ≠ ⊤ ∧ g z.ofLp.2 ≠ ⊤}
theorem effDomProd_def (f : X → EReal) (g : Y → EReal) :
    effDomProd f g = {z | f z.ofLp.1 ≠ ⊤ ∧ g z.ofLp.2 ≠ ⊤} := rfl
@[grind =] theorem mem_effDomProd_iff {f : X → EReal} {g : Y → EReal}
    {z : WithLp 2 (X × Y)} : z ∈ effDomProd f g ↔ f z.ofLp.1 ≠ ⊤ ∧ g z.ofLp.2 ≠ ⊤ := Iff.rfl

/-- If `f` and `g` have convex real epigraphs, then `effDomProd f g` is convex. -/
theorem convex_effDomProd [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {f : X → EReal} {g : Y → EReal}
    (hf : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)}) : Convex ℝ (effDomProd f g) :=
  fun _ hz₁ _ hz₂ _ _ ha hb hab ↦ ⟨TauCeti.convex_setOf_ne_top hf hz₁.1 hz₂.1 ha hb hab,
    TauCeti.convex_setOf_ne_top hg hz₁.2 hz₂.2 ha hb hab⟩

/-- If `f` and `g` are proper extended-real functionals, then `effDomProd f g` is nonempty. -/
theorem effDomProd_nonempty {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g) : (effDomProd f g).Nonempty :=
  let ⟨x₀, hx₀⟩ := hf.exists_ne_top; let ⟨y₀, hy₀⟩ := hg.exists_ne_top
  ⟨WithLp.toLp 2 (x₀, y₀), hx₀, hy₀⟩

/-- On `effDomProd f g`, `minimaxLagrangian` for proper `f` and `g` agrees with the real-valued
combination `(f x).toReal + K (x, y) - (g y).toReal`. -/
theorem minimaxLagrangian_eq_coe_of_mem_effDomProd {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g) (K : WithLp 2 (X × Y) → ℝ)
    {z : WithLp 2 (X × Y)} (hz : z ∈ effDomProd f g) :
    minimaxLagrangian f g K z =
      (((f z.ofLp.1).toReal + K z - (g z.ofLp.2).toReal : ℝ) : EReal) := by
  rw [minimaxLagrangian_def]
  conv_lhs => rw [← EReal.coe_toReal hz.1 (hf.ne_bot _), ← EReal.coe_toReal hz.2 (hg.ne_bot _)]
  rw [← EReal.coe_add, ← EReal.coe_sub]

/-- Set of saddle points $\overline{\Omega}$ of `minimaxLagrangian f g K` with test points ranging
over `effDomProd f g`. -/
@[expose] def saddlePointSet (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ) :
    Set (WithLp 2 (X × Y)) :=
  {z | ∀ z' ∈ effDomProd f g,
    minimaxLagrangian f g K (WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) ≤ minimaxLagrangian f g K z ∧
    minimaxLagrangian f g K z ≤ minimaxLagrangian f g K (WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2))}
theorem saddlePointSet_def (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ) :
    saddlePointSet f g K = {z | ∀ z' ∈ effDomProd f g,
      minimaxLagrangian f g K (WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) ≤ minimaxLagrangian f g K z ∧
      minimaxLagrangian f g K z ≤ minimaxLagrangian f g K (WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2))} :=
  rfl
@[grind =] theorem mem_saddlePointSet_iff {f : X → EReal} {g : Y → EReal}
    {K : WithLp 2 (X × Y) → ℝ} {z : WithLp 2 (X × Y)} :
    z ∈ saddlePointSet f g K ↔ ∀ z' ∈ effDomProd f g,
      minimaxLagrangian f g K (WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) ≤ minimaxLagrangian f g K z ∧
      minimaxLagrangian f g K z ≤
        minimaxLagrangian f g K (WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2)) := Iff.rfl

/-- Every saddle point of `minimaxLagrangian f g K` lies in `effDomProd f g` when `f` and `g` are
proper. -/
theorem mem_effDomProd_of_mem_saddlePointSet {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g) {K : WithLp 2 (X × Y) → ℝ}
    {z : WithLp 2 (X × Y)} (hz : z ∈ saddlePointSet f g K) : z ∈ effDomProd f g := by
  obtain ⟨z₀, hz₀⟩ := effDomProd_nonempty hf hg; obtain ⟨hleft, hright⟩ := hz z₀ hz₀
  have hy : g z.ofLp.2 ≠ ⊤ := by
    intro hy_top
    have hLz : minimaxLagrangian f g K z = ⊥ := by rw [minimaxLagrangian_def, hy_top, EReal.sub_top]
    rw [hLz, le_bot_iff, minimaxLagrangian_def, sub_eq_add_neg] at hleft
    exact EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨hf.ne_bot _, EReal.coe_ne_bot _⟩,
      by rw [ne_eq, EReal.neg_eq_bot_iff]; exact hz₀.2⟩ hleft
  refine ⟨fun hx_top ↦ ?_, hy⟩
  have hLz : minimaxLagrangian f g K z = ⊤ := by
    rw [minimaxLagrangian_def, hx_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), sub_eq_add_neg]
    exact EReal.top_add_of_ne_bot (by rw [ne_eq, EReal.neg_eq_bot_iff]; exact hy)
  rw [hLz, top_le_iff, minimaxLagrangian_eq_coe_of_mem_effDomProd hf hg K
    (z := WithLp.toLp 2 (z₀.ofLp.1, z.ofLp.2)) ⟨hz₀.1, hy⟩] at hright
  exact EReal.coe_ne_top _ hright

/-- Real-valued characterization of `saddlePointSet` when `f` and `g` are proper. -/
theorem mem_saddlePointSet_iff_toReal {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g) {K : WithLp 2 (X × Y) → ℝ}
    {z : WithLp 2 (X × Y)} :
    z ∈ saddlePointSet f g K ↔
      z ∈ effDomProd f g ∧ ∀ z' ∈ effDomProd f g,
        (f z.ofLp.1).toReal + K (WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) - (g z'.ofLp.2).toReal ≤
          (f z.ofLp.1).toReal + K z - (g z.ofLp.2).toReal ∧
        (f z.ofLp.1).toReal + K z - (g z.ofLp.2).toReal ≤
          (f z'.ofLp.1).toReal + K (WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2)) - (g z.ofLp.2).toReal := by
  refine ⟨fun hz ↦ ?_, fun ⟨hdom, hreal⟩ z' hz' ↦ ?_⟩
  · have hdom := mem_effDomProd_of_mem_saddlePointSet hf hg hz
    refine ⟨hdom, fun z' hz' ↦ ?_⟩; obtain ⟨h1, h2⟩ := hz z' hz'
    rw [minimaxLagrangian_eq_coe_of_mem_effDomProd hf hg K
      (z := WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) ⟨hdom.1, hz'.2⟩,
      minimaxLagrangian_eq_coe_of_mem_effDomProd hf hg K hdom, EReal.coe_le_coe_iff] at h1
    rw [minimaxLagrangian_eq_coe_of_mem_effDomProd hf hg K hdom,
      minimaxLagrangian_eq_coe_of_mem_effDomProd hf hg K
        (z := WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2)) ⟨hz'.1, hdom.2⟩, EReal.coe_le_coe_iff] at h2
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hreal z' hz'
    rw [minimaxLagrangian_eq_coe_of_mem_effDomProd hf hg K
      (z := WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) ⟨hdom.1, hz'.2⟩,
      minimaxLagrangian_eq_coe_of_mem_effDomProd hf hg K hdom,
      minimaxLagrangian_eq_coe_of_mem_effDomProd hf hg K
        (z := WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2)) ⟨hz'.1, hdom.2⟩]
    exact ⟨EReal.coe_le_coe_iff.2 h1, EReal.coe_le_coe_iff.2 h2⟩

/-- Skew-symmetric smooth coupling difference $\Phi_K(z', z) = K(z'_1, z_2) - K(z_1, z'_2)$. -/
@[expose] def couplingDiffK (K : WithLp 2 (X × Y) → ℝ) (z' z : WithLp 2 (X × Y)) : ℝ :=
  K (WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2)) - K (WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2))
theorem couplingDiffK_def (K : WithLp 2 (X × Y) → ℝ) (z' z : WithLp 2 (X × Y)) :
    couplingDiffK K z' z =
      K (WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2)) - K (WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) := rfl
@[simp] theorem couplingDiffK_self (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    couplingDiffK K z z = 0 := sub_self _
@[simp] theorem couplingDiffK_add_swap (K : WithLp 2 (X × Y) → ℝ) (z' z : WithLp 2 (X × Y)) :
    couplingDiffK K z' z + couplingDiffK K z z' = 0 := by simp only [couplingDiffK_def]; ring

/-- Skew-symmetric Lagrangian coupling difference $\Phi_L(z', z) = L(z'_1, z_2) - L(z_1, z'_2)$
evaluated via real representatives. -/
@[expose]
noncomputable def couplingDiffL (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (z' z : WithLp 2 (X × Y)) : ℝ :=
  ((f z'.ofLp.1).toReal + K (WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2)) - (g z.ofLp.2).toReal) -
    ((f z.ofLp.1).toReal + K (WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) - (g z'.ofLp.2).toReal)
theorem couplingDiffL_def (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (z' z : WithLp 2 (X × Y)) : couplingDiffL f g K z' z =
      ((f z'.ofLp.1).toReal + K (WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2)) - (g z.ofLp.2).toReal) -
        ((f z.ofLp.1).toReal + K (WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) -
          (g z'.ofLp.2).toReal) := rfl
@[simp] theorem couplingDiffL_self (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) : couplingDiffL f g K z z = 0 := sub_self _
@[simp] theorem couplingDiffL_add_swap (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (z' z : WithLp 2 (X × Y)) : couplingDiffL f g K z' z + couplingDiffL f g K z z' = 0 := by
  simp only [couplingDiffL_def]; ring

/-- Separable decomposition of `couplingDiffL` into `couplingDiffK` plus separable endpoint terms.
-/
theorem couplingDiffL_eq_couplingDiffK_add (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (z' z : WithLp 2 (X × Y)) :
    couplingDiffL f g K z' z = couplingDiffK K z' z +
      (((f z'.ofLp.1).toReal + (g z'.ofLp.2).toReal) -
        ((f z.ofLp.1).toReal + (g z.ofLp.2).toReal)) := by
  simp only [couplingDiffL_def, couplingDiffK_def]; ring

/-- Variational characterization of `saddlePointSet` via nonnegativity of `couplingDiffL`. -/
theorem mem_saddlePointSet_iff_couplingDiffL_nonneg {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g) {K : WithLp 2 (X × Y) → ℝ}
    {z : WithLp 2 (X × Y)} :
    z ∈ saddlePointSet f g K ↔
      z ∈ effDomProd f g ∧ ∀ z' ∈ effDomProd f g, 0 ≤ couplingDiffL f g K z' z := by
  rw [mem_saddlePointSet_iff_toReal hf hg]
  refine and_congr_right fun hz ↦ ⟨fun h z' hz' ↦ ?_, fun h z' hz' ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h z' hz'; simp only [couplingDiffL_def]; linarith
  · have hx := h (WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2)) ⟨hz'.1, hz.2⟩
    have hy := h (WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) ⟨hz.1, hz'.2⟩
    have hzz : WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) = z := rfl
    dsimp only [couplingDiffL_def, WithLp.ofLp_toLp] at hx hy
    rw [hzz] at hx hy; exact ⟨by linarith, by linarith⟩

/-- Constrained saddle point of $K$ over $S_X \times S_Y$:
$z \in S_X \times S_Y$ and $K(z_1, y') \le K(z) \le K(x', z_2)$ for all $x' \in S_X, y' \in S_Y$. -/
@[expose] def IsConstrainedSaddlePoint (SX : Set X) (SY : Set Y) (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) : Prop :=
  z.ofLp.1 ∈ SX ∧ z.ofLp.2 ∈ SY ∧ ∀ x' ∈ SX, ∀ y' ∈ SY,
    K (WithLp.toLp 2 (z.ofLp.1, y')) ≤ K z ∧ K z ≤ K (WithLp.toLp 2 (x', z.ofLp.2))
theorem isConstrainedSaddlePoint_def (SX : Set X) (SY : Set Y) (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) : IsConstrainedSaddlePoint SX SY K z =
      (z.ofLp.1 ∈ SX ∧ z.ofLp.2 ∈ SY ∧ ∀ x' ∈ SX, ∀ y' ∈ SY,
        K (WithLp.toLp 2 (z.ofLp.1, y')) ≤ K z ∧ K z ≤ K (WithLp.toLp 2 (x', z.ofLp.2))) := rfl
@[grind =] theorem isConstrainedSaddlePoint_iff {SX : Set X} {SY : Set Y}
    {K : WithLp 2 (X × Y) → ℝ} {z : WithLp 2 (X × Y)} :
    IsConstrainedSaddlePoint SX SY K z ↔ z.ofLp.1 ∈ SX ∧ z.ofLp.2 ∈ SY ∧ ∀ x' ∈ SX, ∀ y' ∈ SY,
      K (WithLp.toLp 2 (z.ofLp.1, y')) ≤ K z ∧ K z ≤ K (WithLp.toLp 2 (x', z.ofLp.2)) := Iff.rfl

@[simp] theorem effDomProd_charIndicator (SX : Set X) (SY : Set Y) :
    effDomProd (VariationalAnalysis.charIndicator SX) (VariationalAnalysis.charIndicator SY) =
      {z | z.ofLp.1 ∈ SX ∧ z.ofLp.2 ∈ SY} := by
  ext z; simp [mem_effDomProd_iff, VariationalAnalysis.charIndicator_eq_top_iff]

/-- On $S_X \times S_Y$, the indicator minimax Lagrangian equals `(K z : EReal)`. -/
theorem minimaxLagrangian_charIndicator_of_mem {SX : Set X} {SY : Set Y}
    (K : WithLp 2 (X × Y) → ℝ) {z : WithLp 2 (X × Y)} (hx : z.ofLp.1 ∈ SX) (hy : z.ofLp.2 ∈ SY) :
    minimaxLagrangian (VariationalAnalysis.charIndicator SX)
      (VariationalAnalysis.charIndicator SY) K z = (K z : EReal) := by
  rw [minimaxLagrangian_def, VariationalAnalysis.charIndicator_of_mem hx,
    VariationalAnalysis.charIndicator_of_mem hy, zero_add, sub_zero]

private lemma isProper_charIndicator {E : Type*} {S : Set E} (hS : S.Nonempty) :
    TauCeti.IsProper (VariationalAnalysis.charIndicator S) :=
  let ⟨x₀, hx₀⟩ := hS
  TauCeti.isProper_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot S, x₀, by simp [hx₀]⟩

/-- For nonempty constraint sets $S_X$ and $S_Y$, saddle points of `minimaxLagrangian` with
characteristic indicators coincide with `IsConstrainedSaddlePoint SX SY K`. -/
theorem mem_saddlePointSet_charIndicator_iff {SX : Set X} {SY : Set Y}
    (hSX : SX.Nonempty) (hSY : SY.Nonempty) (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    z ∈ saddlePointSet (VariationalAnalysis.charIndicator SX)
      (VariationalAnalysis.charIndicator SY) K ↔ IsConstrainedSaddlePoint SX SY K z := by
  rw [mem_saddlePointSet_iff_toReal (isProper_charIndicator hSX) (isProper_charIndicator hSY)]
  simp only [effDomProd_charIndicator, mem_ofPred_eq, isConstrainedSaddlePoint_iff]
  refine ⟨fun ⟨⟨hx, hy⟩, h⟩ ↦ ⟨hx, hy, fun x' hx' y' hy' ↦ ?_⟩,
    fun ⟨hx, hy, h⟩ ↦ ⟨⟨hx, hy⟩, fun z' ⟨hx', hy'⟩ ↦ ?_⟩⟩
  · have h' := h (WithLp.toLp 2 (x', y')) ⟨hx', hy'⟩; dsimp only [WithLp.ofLp_toLp] at h'
    rw [VariationalAnalysis.charIndicator_of_mem hx, VariationalAnalysis.charIndicator_of_mem hy,
      VariationalAnalysis.charIndicator_of_mem hx',
      VariationalAnalysis.charIndicator_of_mem hy'] at h'
    simpa only [EReal.toReal_zero, zero_add, sub_zero] using h'
  · have h' := h z'.ofLp.1 hx' z'.ofLp.2 hy'
    rw [VariationalAnalysis.charIndicator_of_mem hx, VariationalAnalysis.charIndicator_of_mem hy,
      VariationalAnalysis.charIndicator_of_mem hx', VariationalAnalysis.charIndicator_of_mem hy']
    simpa only [EReal.toReal_zero, zero_add, sub_zero] using h'

/-- Nonempty closed convex constraint sets induce $\Gamma_0$ characteristic indicator potentials on
both factors. -/
theorem inGamma0_charIndicator_pair [AddCommMonoid X] [SMul ℝ X] [TopologicalSpace X]
    [AddCommMonoid Y] [SMul ℝ Y] [TopologicalSpace Y] {SX : Set X} {SY : Set Y}
    (hSX_ne : SX.Nonempty) (hSX_cl : IsClosed SX) (hSX_conv : Convex ℝ SX)
    (hSY_ne : SY.Nonempty) (hSY_cl : IsClosed SY) (hSY_conv : Convex ℝ SY) :
    VariationalAnalysis.InGamma0 (VariationalAnalysis.charIndicator SX) ∧
      VariationalAnalysis.InGamma0 (VariationalAnalysis.charIndicator SY) :=
  ⟨VariationalAnalysis.inGamma0_charIndicator_iff.2 ⟨hSX_ne, hSX_cl, hSX_conv⟩,
    VariationalAnalysis.inGamma0_charIndicator_iff.2 ⟨hSY_ne, hSY_cl, hSY_conv⟩⟩
end MinimaxFormulation

/-! ### Graph-Convex Set-Valued Mappings and Functional Constraint Preimages -/

section GraphConvex
/-- A set-valued mapping $M : E \to \mathcal{P}(F)$ is *graph-convex* if its graph
$\{(x, v) \in E \times F \mid v \in M(x)\}$ is a convex subset of $E \times F$. -/
@[expose]
def IsGraphConvex {E F : Type*} [AddCommMonoid E] [AddCommMonoid F] [SMul ℝ E] [SMul ℝ F]
    (M : E → Set F) : Prop := Convex ℝ {p : E × F | p.2 ∈ M p.1}
theorem isGraphConvex_def {E F : Type*} [AddCommMonoid E] [AddCommMonoid F] [SMul ℝ E] [SMul ℝ F]
    (M : E → Set F) : IsGraphConvex M = Convex ℝ {p : E × F | p.2 ∈ M p.1} := rfl
@[simp, grind =] theorem isGraphConvex_iff {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [SMul ℝ E] [SMul ℝ F] {M : E → Set F} :
    IsGraphConvex M ↔ Convex ℝ {p : E × F | p.2 ∈ M p.1} := Iff.rfl

/-- For any linear map $G : E \to_l F$ and convex set $C \subseteq F$, the set-valued mapping
$x \mapsto G(x) - C$ is graph-convex. -/
theorem isGraphConvex_sub_image_of_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (G : E →ₗ[ℝ] F) {C : Set F} (hC : Convex ℝ C) :
    IsGraphConvex (fun x ↦ (fun c ↦ G x - c) '' C) := by
  intro ⟨x₁, v₁⟩ hv₁ ⟨x₂, v₂⟩ hv₂ a b ha hb hab
  rcases hv₁ with ⟨c₁, hc₁, h1⟩; rcases hv₂ with ⟨c₂, hc₂, h2⟩; dsimp only at h1 h2 ⊢
  refine ⟨a • c₁ + b • c₂, hC hc₁ hc₂ ha hb hab, ?_⟩
  rw [← h1, ← h2]; simp only [Prod.smul_mk, Prod.mk_add_mk, map_add, map_smul, smul_sub]; abel

/-- If the set-valued mapping $x \mapsto \{G(x) - c \mid c \in C\}$ is graph-convex, then the
constraint set $\{x \mid G(x) \in C\}$ is convex. -/
theorem convex_preimage_of_isGraphConvex {E F : Type*} [AddCommMonoid E] [SMul ℝ E]
    [AddCommGroup F] [Module ℝ F] {G : E → F} {C : Set F}
    (hM : IsGraphConvex (fun x ↦ (fun c ↦ G x - c) '' C)) : Convex ℝ {x : E | G x ∈ C} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hp₁ : ((x₁, (0 : F)) : E × F) ∈ {p : E × F | p.2 ∈ (fun c ↦ G p.1 - c) '' C} :=
    ⟨G x₁, hx₁, sub_self _⟩
  have hp₂ : ((x₂, (0 : F)) : E × F) ∈ {p : E × F | p.2 ∈ (fun c ↦ G p.1 - c) '' C} :=
    ⟨G x₂, hx₂, sub_self _⟩
  have hcomb := hM hp₁ hp₂ ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, mem_ofPred_eq] at hcomb
  rcases hcomb with ⟨c, hc, hGc⟩; dsimp only at hGc
  change G (a • x₁ + b • x₂) ∈ C; rwa [sub_eq_zero.mp hGc]

/-- If $C$ is closed, $G$ is continuous, and $x \mapsto G(x) - C$ is graph-convex, then
$\{x \mid G(x) \in C\}$ is closed and convex. -/
theorem isClosed_and_convex_preimage_of_isGraphConvex {E F : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    {G : E → F} {C : Set F} (hC : IsClosed C) (hG : Continuous G)
    (hM : IsGraphConvex (fun x ↦ (fun c ↦ G x - c) '' C)) :
    IsClosed {x : E | G x ∈ C} ∧ Convex ℝ {x : E | G x ∈ C} :=
  ⟨hC.preimage hG, convex_preimage_of_isGraphConvex hM⟩

/-- The characteristic indicator of $\{x \mid G(x) \in C\}$ equals $\delta_C(G(x))$. -/
theorem charIndicator_preimage_apply {E F : Type*} (C : Set F) (G : E → F) (x : E) :
    VariationalAnalysis.charIndicator {x' : E | G x' ∈ C} x =
      VariationalAnalysis.charIndicator C (G x) := by
  by_cases hx : G x ∈ C
  · have hx' : x ∈ {x' : E | G x' ∈ C} := hx
    rw [VariationalAnalysis.charIndicator_of_mem hx', VariationalAnalysis.charIndicator_of_mem hx]
  · have hx' : x ∉ {x' : E | G x' ∈ C} := hx
    rw [VariationalAnalysis.charIndicator_of_notMem hx',
      VariationalAnalysis.charIndicator_of_notMem hx]

/-- Under nonemptiness, closedness of $C$, continuity of $G$, and graph-convexity of
$x \mapsto G(x) - C$, the composite indicator $x \mapsto \delta_C(G(x))$ belongs to $\Gamma_0(E)$.
-/
theorem inGamma0_charIndicator_comp {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [SMul ℝ E] [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] {G : E → F} {C : Set F}
    (hne : ∃ x₀ : E, G x₀ ∈ C) (hC : IsClosed C) (hG : Continuous G)
    (hM : IsGraphConvex (fun x ↦ (fun c ↦ G x - c) '' C)) :
    VariationalAnalysis.InGamma0 (fun x ↦ VariationalAnalysis.charIndicator C (G x)) := by
  have heq : (fun x ↦ VariationalAnalysis.charIndicator C (G x)) =
      VariationalAnalysis.charIndicator {x : E | G x ∈ C} := by
    ext x; exact (charIndicator_preimage_apply C G x).symm
  rw [heq, VariationalAnalysis.inGamma0_charIndicator_iff]
  exact ⟨let ⟨x₀, hx₀⟩ := hne; ⟨x₀, hx₀⟩, hC.preimage hG, convex_preimage_of_isGraphConvex hM⟩

/-- Setting $f(x) = \delta_C(G(x))$ and $g(y) = \delta_D(H(y))$ reduces constrained minimax over
$\{x \mid G(x) \in C\} \times \{y \mid H(y) \in D\}$ to `saddlePointSet f g K`. -/
theorem mem_saddlePointSet_charIndicator_comp_iff {X Y E₁ E₂ : Type*}
    {G : X → E₁} {C : Set E₁} {H : Y → E₂} {D : Set E₂}
    (hx₀ : ∃ x₀ : X, G x₀ ∈ C) (hy₀ : ∃ y₀ : Y, H y₀ ∈ D)
    (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    z ∈ saddlePointSet (fun x ↦ VariationalAnalysis.charIndicator C (G x))
      (fun y ↦ VariationalAnalysis.charIndicator D (H y)) K ↔
      IsConstrainedSaddlePoint {x : X | G x ∈ C} {y : Y | H y ∈ D} K z := by
  have hf : (fun x ↦ VariationalAnalysis.charIndicator C (G x)) =
      VariationalAnalysis.charIndicator {x : X | G x ∈ C} := by
    ext x; exact (charIndicator_preimage_apply C G x).symm
  have hg : (fun y ↦ VariationalAnalysis.charIndicator D (H y)) =
      VariationalAnalysis.charIndicator {y : Y | H y ∈ D} := by
    ext y; exact (charIndicator_preimage_apply D H y).symm
  rw [hf, hg, mem_saddlePointSet_charIndicator_iff
    (let ⟨x₀, h⟩ := hx₀; ⟨x₀, h⟩) (let ⟨y₀, h⟩ := hy₀; ⟨y₀, h⟩)]
end GraphConvex

/-! ### Majorized Convex-Concave Structure, Smoothness, and Saddle Monotonicity -/

section CouplingFourDiffAlgebra
variable {X₀ Y₀ : Type*} [AddCommGroup X₀] [AddCommGroup Y₀]

/-- Separable `f` and `g` terms cancel identically in the four-point difference of `couplingDiffL`.
-/
theorem couplingDiffL_four_diff_eq (f : X₀ → EReal) (g : Y₀ → EReal)
    (K : WithLp 2 (X₀ × Y₀) → ℝ) (z' z h' h : WithLp 2 (X₀ × Y₀)) :
    (couplingDiffL f g K (z' + h') (z + h) - couplingDiffL f g K z' (z + h)) -
      (couplingDiffL f g K (z' + h') z - couplingDiffL f g K z' z) =
    (couplingDiffK K (z' + h') (z + h) - couplingDiffK K z' (z + h)) -
      (couplingDiffK K (z' + h') z - couplingDiffK K z' z) := by
  simp only [couplingDiffL_eq_couplingDiffK_add]; ring

/-- Norm form of `couplingDiffL_four_diff_eq`. -/
theorem norm_couplingDiffL_four_diff_eq (f : X₀ → EReal) (g : Y₀ → EReal)
    (K : WithLp 2 (X₀ × Y₀) → ℝ) (z' z h' h : WithLp 2 (X₀ × Y₀)) :
    ‖(couplingDiffL f g K (z' + h') (z + h) - couplingDiffL f g K z' (z + h)) -
      (couplingDiffL f g K (z' + h') z - couplingDiffL f g K z' z)‖ =
    ‖(couplingDiffK K (z' + h') (z + h) - couplingDiffK K z' (z + h)) -
      (couplingDiffK K (z' + h') z - couplingDiffK K z' z)‖ :=
  congrArg norm (couplingDiffL_four_diff_eq f g K z' z h' h)
end CouplingFourDiffAlgebra

section MajorizedCalculus
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Smooth convex-concave coupling $K$ on an open neighborhood $O \supseteq \mathrm{dom}\, f \times
\mathrm{dom}\, g$ majorized slicewise by positive semidefinite operators $S_f$ and $S_g$. -/
@[expose]
def IsMajorizedConvexConcaveOn (f : X → EReal) (g : Y → EReal) (O : Set (WithLp 2 (X × Y)))
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) : Prop :=
  IsOpen O ∧ effDomProd f g ⊆ O ∧ (∀ z ∈ O, DifferentiableAt ℝ K z) ∧
    (∀ y Cx, Convex ℝ Cx → (∀ x ∈ Cx, WithLp.toLp 2 (x, y) ∈ O) →
      ConvexOn ℝ Cx (fun x ↦ K (WithLp.toLp 2 (x, y)))) ∧
    (∀ x Cy, Convex ℝ Cy → (∀ y ∈ Cy, WithLp.toLp 2 (x, y) ∈ O) →
      ConvexOn ℝ Cy (fun y ↦ -K (WithLp.toLp 2 (x, y)))) ∧
    Sf.IsPositive ∧ Sg.IsPositive ∧
    (∀ x x' y, WithLp.toLp 2 (x, y) ∈ O → WithLp.toLp 2 (x', y) ∈ O →
      K (WithLp.toLp 2 (x, y)) ≤ K (WithLp.toLp 2 (x', y)) +
        pderivX K (WithLp.toLp 2 (x', y)) (x - x') + (1 / 2 : ℝ) * ⟪Sf (x - x'), x - x'⟫_ℝ) ∧
    (∀ x y y', WithLp.toLp 2 (x, y) ∈ O → WithLp.toLp 2 (x, y') ∈ O →
      -K (WithLp.toLp 2 (x, y)) ≤ -K (WithLp.toLp 2 (x, y')) -
        pderivY K (WithLp.toLp 2 (x, y')) (y - y') + (1 / 2 : ℝ) * ⟪Sg (y - y'), y - y'⟫_ℝ)

section IsMajorizedAPI
variable {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))}
  {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}

theorem isMajorizedConvexConcaveOn_def (f : X → EReal) (g : Y → EReal)
    (O : Set (WithLp 2 (X × Y))) (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) :
    IsMajorizedConvexConcaveOn f g O K Sf Sg =
      (IsOpen O ∧ effDomProd f g ⊆ O ∧ (∀ z ∈ O, DifferentiableAt ℝ K z) ∧
        (∀ y Cx, Convex ℝ Cx → (∀ x ∈ Cx, WithLp.toLp 2 (x, y) ∈ O) →
          ConvexOn ℝ Cx (fun x ↦ K (WithLp.toLp 2 (x, y)))) ∧
        (∀ x Cy, Convex ℝ Cy → (∀ y ∈ Cy, WithLp.toLp 2 (x, y) ∈ O) →
          ConvexOn ℝ Cy (fun y ↦ -K (WithLp.toLp 2 (x, y)))) ∧
        Sf.IsPositive ∧ Sg.IsPositive ∧
        (∀ x x' y, WithLp.toLp 2 (x, y) ∈ O → WithLp.toLp 2 (x', y) ∈ O →
          K (WithLp.toLp 2 (x, y)) ≤ K (WithLp.toLp 2 (x', y)) +
            pderivX K (WithLp.toLp 2 (x', y)) (x - x') + (1 / 2 : ℝ) * ⟪Sf (x - x'), x - x'⟫_ℝ) ∧
        (∀ x y y', WithLp.toLp 2 (x, y) ∈ O → WithLp.toLp 2 (x, y') ∈ O →
          -K (WithLp.toLp 2 (x, y)) ≤ -K (WithLp.toLp 2 (x, y')) -
            pderivY K (WithLp.toLp 2 (x, y')) (y - y') +
            (1 / 2 : ℝ) * ⟪Sg (y - y'), y - y'⟫_ℝ)) := rfl

@[grind =] theorem isMajorizedConvexConcaveOn_iff :
    IsMajorizedConvexConcaveOn f g O K Sf Sg ↔
      IsOpen O ∧ effDomProd f g ⊆ O ∧ (∀ z ∈ O, DifferentiableAt ℝ K z) ∧
        (∀ y Cx, Convex ℝ Cx → (∀ x ∈ Cx, WithLp.toLp 2 (x, y) ∈ O) →
          ConvexOn ℝ Cx (fun x ↦ K (WithLp.toLp 2 (x, y)))) ∧
        (∀ x Cy, Convex ℝ Cy → (∀ y ∈ Cy, WithLp.toLp 2 (x, y) ∈ O) →
          ConvexOn ℝ Cy (fun y ↦ -K (WithLp.toLp 2 (x, y)))) ∧
        Sf.IsPositive ∧ Sg.IsPositive ∧
        (∀ x x' y, WithLp.toLp 2 (x, y) ∈ O → WithLp.toLp 2 (x', y) ∈ O →
          K (WithLp.toLp 2 (x, y)) ≤ K (WithLp.toLp 2 (x', y)) +
            pderivX K (WithLp.toLp 2 (x', y)) (x - x') + (1 / 2 : ℝ) * ⟪Sf (x - x'), x - x'⟫_ℝ) ∧
        (∀ x y y', WithLp.toLp 2 (x, y) ∈ O → WithLp.toLp 2 (x, y') ∈ O →
          -K (WithLp.toLp 2 (x, y)) ≤ -K (WithLp.toLp 2 (x, y')) -
            pderivY K (WithLp.toLp 2 (x, y')) (y - y') +
            (1 / 2 : ℝ) * ⟪Sg (y - y'), y - y'⟫_ℝ) := Iff.rfl

theorem IsMajorizedConvexConcaveOn.isOpen (h : IsMajorizedConvexConcaveOn f g O K Sf Sg) :
    IsOpen O := h.1
theorem IsMajorizedConvexConcaveOn.effDomProd_subset
    (h : IsMajorizedConvexConcaveOn f g O K Sf Sg) : effDomProd f g ⊆ O := h.2.1
theorem IsMajorizedConvexConcaveOn.differentiableAt (h : IsMajorizedConvexConcaveOn f g O K Sf Sg)
    {z : WithLp 2 (X × Y)} (hz : z ∈ O) : DifferentiableAt ℝ K z := h.2.2.1 z hz
theorem IsMajorizedConvexConcaveOn.convexOn_left (h : IsMajorizedConvexConcaveOn f g O K Sf Sg)
    (y : Y) (Cx : Set X) (hCx : Convex ℝ Cx) (hO : ∀ x ∈ Cx, WithLp.toLp 2 (x, y) ∈ O) :
    ConvexOn ℝ Cx (fun x ↦ K (WithLp.toLp 2 (x, y))) := h.2.2.2.1 y Cx hCx hO
theorem IsMajorizedConvexConcaveOn.convexOn_neg_right (h : IsMajorizedConvexConcaveOn f g O K Sf Sg)
    (x : X) (Cy : Set Y) (hCy : Convex ℝ Cy) (hO : ∀ y ∈ Cy, WithLp.toLp 2 (x, y) ∈ O) :
    ConvexOn ℝ Cy (fun y ↦ -K (WithLp.toLp 2 (x, y))) := h.2.2.2.2.1 x Cy hCy hO
theorem IsMajorizedConvexConcaveOn.isPositive_left (h : IsMajorizedConvexConcaveOn f g O K Sf Sg) :
    Sf.IsPositive := h.2.2.2.2.2.1
theorem IsMajorizedConvexConcaveOn.isPositive_right (h : IsMajorizedConvexConcaveOn f g O K Sf Sg) :
    Sg.IsPositive := h.2.2.2.2.2.2.1
theorem IsMajorizedConvexConcaveOn.majorized_left (h : IsMajorizedConvexConcaveOn f g O K Sf Sg)
    {x x' : X} {y : Y} (hxy : WithLp.toLp 2 (x, y) ∈ O) (hx'y : WithLp.toLp 2 (x', y) ∈ O) :
    K (WithLp.toLp 2 (x, y)) ≤ K (WithLp.toLp 2 (x', y)) +
      pderivX K (WithLp.toLp 2 (x', y)) (x - x') +
      (1 / 2 : ℝ) * ⟪Sf (x - x'), x - x'⟫_ℝ := h.2.2.2.2.2.2.2.1 x x' y hxy hx'y
theorem IsMajorizedConvexConcaveOn.majorized_right (h : IsMajorizedConvexConcaveOn f g O K Sf Sg)
    {x : X} {y y' : Y} (hxy : WithLp.toLp 2 (x, y) ∈ O) (hxy' : WithLp.toLp 2 (x, y') ∈ O) :
    -K (WithLp.toLp 2 (x, y)) ≤ -K (WithLp.toLp 2 (x, y')) -
      pderivY K (WithLp.toLp 2 (x, y')) (y - y') +
      (1 / 2 : ℝ) * ⟪Sg (y - y'), y - y'⟫_ℝ := h.2.2.2.2.2.2.2.2 x y y' hxy hxy'

private lemma convexOn_add_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {u u' : E}
    (hconv : ConvexOn ℝ C φ) (hu : u ∈ C) (hu' : u' ∈ C) (hd : HasFDerivAt φ φ' u') :
    φ u' + φ' (u - u') ≤ φ u := by
  have hseg : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ φ (AffineMap.lineMap u' u t)) :=
    (hconv.comp_affineMap (AffineMap.lineMap u' u)).subset
      (fun _ ht ↦ hconv.1.lineMap_mem hu' hu ht) (convex_Icc 0 1)
  have hd0 : HasDerivAt (fun t : ℝ ↦ φ (AffineMap.lineMap u' u t)) (φ' (u - u')) (0 : ℝ) := by
    have hd' : HasFDerivAt φ φ' (AffineMap.lineMap u' u (0 : ℝ)) := by
      rwa [AffineMap.lineMap_apply_zero]
    exact hd'.comp_hasDerivAt (0 : ℝ) (AffineMap.hasDerivAt_lineMap (𝕜 := ℝ))
  have hslope := hseg.le_slope_of_hasDerivAt (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_lt_one hd0
  rw [slope_def_field, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_zero, div_one] at hslope
  linarith

/-- First-order tangent lower bound for $x \mapsto K(x, y)$ on `effDomProd f g` when $f$ has convex
real epigraph. -/
theorem IsMajorizedConvexConcaveOn.add_pderivX_le (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg)
    (hf : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)}) {x x' : X} {y : Y}
    (hxy : WithLp.toLp 2 (x, y) ∈ effDomProd f g) (hx'y : WithLp.toLp 2 (x', y) ∈ effDomProd f g) :
    K (WithLp.toLp 2 (x', y)) + pderivX K (WithLp.toLp 2 (x', y)) (x - x') ≤
      K (WithLp.toLp 2 (x, y)) :=
  convexOn_add_fderiv_le
    (hK.convexOn_left y _ (TauCeti.convex_setOf_ne_top hf) fun _ hu ↦
      hK.effDomProd_subset ⟨hu, hxy.2⟩)
    hxy.1 hx'y.1 (hasFDerivAt_slice_left (hK.differentiableAt (hK.effDomProd_subset hx'y)))

/-- First-order tangent lower bound for $y \mapsto -K(x, y)$ on `effDomProd f g` when $g$ has
convex real epigraph. -/
theorem IsMajorizedConvexConcaveOn.neg_sub_pderivY_le
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg)
    (hg : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)}) {x : X} {y y' : Y}
    (hxy : WithLp.toLp 2 (x, y) ∈ effDomProd f g) (hxy' : WithLp.toLp 2 (x, y') ∈ effDomProd f g) :
    -K (WithLp.toLp 2 (x, y')) - pderivY K (WithLp.toLp 2 (x, y')) (y - y') ≤
      -K (WithLp.toLp 2 (x, y)) := by
  have hd := (hasFDerivAt_slice_right (hK.differentiableAt (hK.effDomProd_subset hxy'))).neg
  simpa [sub_eq_add_neg] using convexOn_add_fderiv_le
    (hK.convexOn_neg_right x _ (TauCeti.convex_setOf_ne_top hg) fun _ hv ↦
      hK.effDomProd_subset ⟨hxy.1, hv⟩) hxy.2 hxy'.2 hd

/-- First-order saddle inequality under `IsMajorizedConvexConcaveOn`: for
$z, z' \in \mathrm{dom}\, f \times \mathrm{dom}\, g$,
$K(z_1, z'_2) - K(z'_1, z_2) \le \widetilde{\mathrm{D}} K(z)(z - z')$. -/
theorem sub_le_twistedFDeriv_of_isMajorizedConvexConcaveOn
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg)
    (hf : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)})
    {z z' : WithLp 2 (X × Y)} (hz : z ∈ effDomProd f g) (hz' : z' ∈ effDomProd f g) :
    K (WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) - K (WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2)) ≤
      twistedFDeriv K z (z - z') := by
  have hx := hK.add_pderivX_le hf (x := z'.ofLp.1) (x' := z.ofLp.1) (y := z.ofLp.2)
    ⟨hz'.1, hz.2⟩ hz
  have hy := hK.neg_sub_pderivY_le hg (x := z.ofLp.1) (y := z'.ofLp.2) (y' := z.ofLp.2)
    ⟨hz.1, hz'.2⟩ hz
  have hzx : WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) = z := rfl
  rw [hzx] at hx hy
  have hdx : pderivX K z (z'.ofLp.1 - z.ofLp.1) = -pderivX K z (z.ofLp.1 - z'.ofLp.1) := by
    rw [← map_neg, neg_sub]
  have hdy : pderivY K z (z'.ofLp.2 - z.ofLp.2) = -pderivY K z (z.ofLp.2 - z'.ofLp.2) := by
    rw [← map_neg, neg_sub]
  rw [twistedFDeriv_apply]; simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]; linarith

/-- Monotonicity of `twistedFDeriv` on `effDomProd f g` under `IsMajorizedConvexConcaveOn`. -/
theorem twistedFDeriv_sub_nonneg_of_isMajorizedConvexConcaveOn
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg)
    (hf : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)})
    {z z' : WithLp 2 (X × Y)} (hz : z ∈ effDomProd f g) (hz' : z' ∈ effDomProd f g) :
    0 ≤ twistedFDeriv K z (z - z') - twistedFDeriv K z' (z - z') := by
  have h1 := sub_le_twistedFDeriv_of_isMajorizedConvexConcaveOn hK hf hg hz hz'
  have h2 := sub_le_twistedFDeriv_of_isMajorizedConvexConcaveOn hK hf hg hz' hz
  have hneg : twistedFDeriv K z' (z' - z) = -twistedFDeriv K z' (z - z') := by
    rw [← map_neg, neg_sub]
  linarith

/-- Monotonicity of the Riesz saddle gradient operator `saddleGrad` on `effDomProd f g` under
`IsMajorizedConvexConcaveOn`. -/
theorem inner_saddleGrad_sub_nonneg_of_isMajorizedConvexConcaveOn [CompleteSpace X]
    [CompleteSpace Y] (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg)
    (hf : Convex ℝ {p : X × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hg : Convex ℝ {p : Y × ℝ | g p.1 ≤ (p.2 : EReal)})
    {z z' : WithLp 2 (X × Y)} (hz : z ∈ effDomProd f g) (hz' : z' ∈ effDomProd f g) :
    0 ≤ ⟪saddleGrad K z - saddleGrad K z', z - z'⟫_ℝ := by
  rw [inner_sub_left, inner_saddleGrad, inner_saddleGrad]
  exact twistedFDeriv_sub_nonneg_of_isMajorizedConvexConcaveOn hK hf hg hz hz'
end IsMajorizedAPI

/-- Smoothness and $\eta_0$-Lipschitz Fréchet derivative regularity of $K$ on an open neighborhood
$O \supseteq \mathrm{dom}\, f \times \mathrm{dom}\, g$. -/
@[expose] def HasLipschitzFDerivOn (f : X → EReal) (g : Y → EReal)
    (O : Set (WithLp 2 (X × Y))) (K : WithLp 2 (X × Y) → ℝ) (η₀ : ℝ) : Prop :=
  IsOpen O ∧ effDomProd f g ⊆ O ∧ (∀ z ∈ O, DifferentiableAt ℝ K z) ∧ 0 < η₀ ∧
    ∀ z ∈ O, ∀ z' ∈ O, ‖fderiv ℝ K z - fderiv ℝ K z'‖ ≤ η₀ * ‖z - z'‖
theorem hasLipschitzFDerivOn_def (f : X → EReal) (g : Y → EReal)
    (O : Set (WithLp 2 (X × Y))) (K : WithLp 2 (X × Y) → ℝ) (η₀ : ℝ) :
    HasLipschitzFDerivOn f g O K η₀ =
      (IsOpen O ∧ effDomProd f g ⊆ O ∧ (∀ z ∈ O, DifferentiableAt ℝ K z) ∧ 0 < η₀ ∧
        ∀ z ∈ O, ∀ z' ∈ O, ‖fderiv ℝ K z - fderiv ℝ K z'‖ ≤ η₀ * ‖z - z'‖) := rfl
@[grind =] theorem hasLipschitzFDerivOn_iff {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {η₀ : ℝ} :
    HasLipschitzFDerivOn f g O K η₀ ↔
      IsOpen O ∧ effDomProd f g ⊆ O ∧ (∀ z ∈ O, DifferentiableAt ℝ K z) ∧ 0 < η₀ ∧
        ∀ z ∈ O, ∀ z' ∈ O, ‖fderiv ℝ K z - fderiv ℝ K z'‖ ≤ η₀ * ‖z - z'‖ := Iff.rfl

section HasLipschitzAPI
variable {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))}
  {K : WithLp 2 (X × Y) → ℝ} {η₀ : ℝ}
theorem HasLipschitzFDerivOn.isOpen (h : HasLipschitzFDerivOn f g O K η₀) : IsOpen O := h.1
theorem HasLipschitzFDerivOn.effDomProd_subset
    (h : HasLipschitzFDerivOn f g O K η₀) : effDomProd f g ⊆ O := h.2.1
theorem HasLipschitzFDerivOn.differentiableAt (h : HasLipschitzFDerivOn f g O K η₀)
    {z : WithLp 2 (X × Y)} (hz : z ∈ O) : DifferentiableAt ℝ K z := h.2.2.1 z hz
theorem HasLipschitzFDerivOn.pos (h : HasLipschitzFDerivOn f g O K η₀) : 0 < η₀ := h.2.2.2.1
theorem HasLipschitzFDerivOn.norm_fderiv_sub_le (h : HasLipschitzFDerivOn f g O K η₀)
    {z z' : WithLp 2 (X × Y)} (hz : z ∈ O) (hz' : z' ∈ O) :
    ‖fderiv ℝ K z - fderiv ℝ K z'‖ ≤ η₀ * ‖z - z'‖ := h.2.2.2.2 z hz z' hz'
end HasLipschitzAPI

/-! ### Majorized Models and Coupling Four-Point Difference Estimates -/

/-- Quadratic convex-concave majorized approximation $\widehat{K}(z; z')$ of $K$ around $z'$. -/
@[expose]
noncomputable def majorizedK (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (z z' : WithLp 2 (X × Y)) : ℝ :=
  K z' + pderivX K z' (z.ofLp.1 - z'.ofLp.1) + pderivY K z' (z.ofLp.2 - z'.ofLp.2) +
    (1 / 2 : ℝ) * ⟪Sf (z.ofLp.1 - z'.ofLp.1), z.ofLp.1 - z'.ofLp.1⟫_ℝ -
    (1 / 2 : ℝ) * ⟪Sg (z.ofLp.2 - z'.ofLp.2), z.ofLp.2 - z'.ofLp.2⟫_ℝ
theorem majorizedK_def (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (z z' : WithLp 2 (X × Y)) : majorizedK K Sf Sg z z' =
      K z' + pderivX K z' (z.ofLp.1 - z'.ofLp.1) + pderivY K z' (z.ofLp.2 - z'.ofLp.2) +
        (1 / 2 : ℝ) * ⟪Sf (z.ofLp.1 - z'.ofLp.1), z.ofLp.1 - z'.ofLp.1⟫_ℝ -
        (1 / 2 : ℝ) * ⟪Sg (z.ofLp.2 - z'.ofLp.2), z.ofLp.2 - z'.ofLp.2⟫_ℝ := rfl
@[simp] theorem majorizedK_self (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (z : WithLp 2 (X × Y)) : majorizedK K Sf Sg z z = K z := by
  simp only [majorizedK_def, sub_self, map_zero, inner_zero_right, mul_zero, add_zero, sub_zero]

/-- Majorized nonsmooth minimax Lagrangian $\widehat{L}(z; z') = f(z_1) + \widehat{K}(z; z') -
g(z_2)$ valued in `EReal`. -/
@[expose]
noncomputable def majorizedL (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (z z' : WithLp 2 (X × Y)) : EReal :=
  f z.ofLp.1 + (majorizedK K Sf Sg z z' : EReal) - g z.ofLp.2
theorem majorizedL_def (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (z z' : WithLp 2 (X × Y)) :
    majorizedL f g K Sf Sg z z' =
      f z.ofLp.1 + (majorizedK K Sf Sg z z' : EReal) - g z.ofLp.2 := rfl

/-- On `effDomProd f g`, `majorizedL` for proper `f` and `g` equals the real value
`(f z_1).toReal + majorizedK K Sf Sg z z' - (g z_2).toReal`. -/
theorem majorizedL_eq_coe_of_mem_effDomProd {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) {z : WithLp 2 (X × Y)}
    (hz : z ∈ effDomProd f g) (z' : WithLp 2 (X × Y)) :
    majorizedL f g K Sf Sg z z' =
      (((f z.ofLp.1).toReal + majorizedK K Sf Sg z z' - (g z.ofLp.2).toReal : ℝ) : EReal) :=
  minimaxLagrangian_eq_coe_of_mem_effDomProd hf hg (fun w ↦ majorizedK K Sf Sg w z') hz

private lemma l2_cross_le (a b c d : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu2 : u ^ 2 = a ^ 2 + b ^ 2) (hv2 : v ^ 2 = c ^ 2 + d ^ 2) : a * d + c * b ≤ u * v := by
  have hmul : 0 ≤ u * v := mul_nonneg hu hv
  nlinarith [sq_nonneg (a * c - b * d)]

private lemma norm_unit_sub_le {φ φ' : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ' t‖ ≤ C) :
    ‖φ 1 - φ 0‖ ≤ C := by
  simpa only [sub_zero, norm_one, mul_one] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hd t ht).hasDerivWithinAt) hb (convex_Icc 0 1)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- Bilinear norm bound $\eta_0 \|h'\| \|h\|$ for the four-point difference of `couplingDiffK` on
`effDomProd f g` under $\Gamma_0$ convexity of `f, g` and `HasLipschitzFDerivOn`. -/
theorem norm_couplingDiffK_four_diff_le {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {η₀ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hLip : HasLipschitzFDerivOn f g O K η₀)
    {z' z h' h : WithLp 2 (X × Y)} (hz' : z' ∈ effDomProd f g) (hz : z ∈ effDomProd f g)
    (hz'h' : z' + h' ∈ effDomProd f g) (hzh : z + h ∈ effDomProd f g) :
    ‖(couplingDiffK K (z' + h') (z + h) - couplingDiffK K z' (z + h)) -
      (couplingDiffK K (z' + h') z - couplingDiffK K z' z)‖ ≤ η₀ * ‖h'‖ * ‖h‖ := by
  set x' := z'.ofLp.1; set y' := z'.ofLp.2; set x := z.ofLp.1; set y := z.ofLp.2
  set hx' := h'.ofLp.1; set hy' := h'.ofLp.2; set hx := h.ofLp.1; set hy := h.ofLp.2
  have hx'_mem : ∀ t ∈ Icc (0 : ℝ) 1, f (x' + t • hx') ≠ ⊤ := fun t ht ↦ by
    have hlin : AffineMap.lineMap x' (x' + hx') t = x' + t • hx' := by
      rw [AffineMap.lineMap_apply_module]; module
    rw [← hlin]; exact (TauCeti.convex_setOf_ne_top hf.convex_epigraph).lineMap_mem hz'.1 hz'h'.1 ht
  have hy'_mem : ∀ t ∈ Icc (0 : ℝ) 1, g (y' + t • hy') ≠ ⊤ := fun t ht ↦ by
    have hlin : AffineMap.lineMap y' (y' + hy') t = y' + t • hy' := by
      rw [AffineMap.lineMap_apply_module]; module
    rw [← hlin]; exact (TauCeti.convex_setOf_ne_top hg.convex_epigraph).lineMap_mem hz'.2 hz'h'.2 ht
  set φ₁ : ℝ → ℝ := fun t ↦
    K (WithLp.toLp 2 (x' + t • hx', y + hy)) - K (WithLp.toLp 2 (x' + t • hx', y))
  set φ₂ : ℝ → ℝ := fun t ↦
    K (WithLp.toLp 2 (x + hx, y' + t • hy')) - K (WithLp.toLp 2 (x, y' + t • hy'))
  have hφ₁_bound : ‖φ₁ 1 - φ₁ 0‖ ≤ η₀ * ‖hx'‖ * ‖hy‖ :=
    norm_unit_sub_le (φ' := fun t ↦ pderivX K (WithLp.toLp 2 (x' + t • hx', y + hy)) hx' -
        pderivX K (WithLp.toLp 2 (x' + t • hx', y)) hx')
      (fun t ht ↦ by
        have hw1 := hLip.effDomProd_subset (a := WithLp.toLp 2 (x' + t • hx', y + hy))
          ⟨hx'_mem t ht, hzh.2⟩
        have hw0 := hLip.effDomProd_subset (a := WithLp.toLp 2 (x' + t • hx', y))
          ⟨hx'_mem t ht, hz.2⟩
        have hlin : HasDerivAt (fun s : ℝ ↦ x' + s • hx') hx' t := by
          simpa only [one_smul] using ((hasDerivAt_id' t).smul_const hx').const_add x'
        exact ((hasFDerivAt_slice_left (x := x' + t • hx') (y := y + hy)
          (hLip.differentiableAt hw1)).comp_hasDerivAt t hlin).sub
          ((hasFDerivAt_slice_left (x := x' + t • hx') (y := y)
            (hLip.differentiableAt hw0)).comp_hasDerivAt t hlin))
      (fun t ht ↦ by
        have hw1 := hLip.effDomProd_subset (a := WithLp.toLp 2 (x' + t • hx', y + hy))
          ⟨hx'_mem t ht, hzh.2⟩
        have hw0 := hLip.effDomProd_subset (a := WithLp.toLp 2 (x' + t • hx', y))
          ⟨hx'_mem t ht, hz.2⟩
        have hdiff_eq : WithLp.toLp 2 (x' + t • hx', y + hy) - WithLp.toLp 2 (x' + t • hx', y) =
            inrL2 X Y hy :=
          WithLp.ofLp_injective 2 <| Prod.ext (sub_self _) (add_sub_cancel_left _ _)
        rw [← sub_apply]
        exact (ContinuousLinearMap.le_opNorm _ _).trans <|
          (mul_le_mul_of_nonneg_right ((norm_pderivX_sub_le K _ _).trans
            (hLip.norm_fderiv_sub_le hw1 hw0)) (norm_nonneg _)).trans_eq
            (by rw [hdiff_eq, norm_inrL2_apply]; ring))
  have hφ₂_bound : ‖φ₂ 1 - φ₂ 0‖ ≤ η₀ * ‖hx‖ * ‖hy'‖ :=
    norm_unit_sub_le (φ' := fun t ↦ pderivY K (WithLp.toLp 2 (x + hx, y' + t • hy')) hy' -
        pderivY K (WithLp.toLp 2 (x, y' + t • hy')) hy')
      (fun t ht ↦ by
        have hw1 := hLip.effDomProd_subset (a := WithLp.toLp 2 (x + hx, y' + t • hy'))
          ⟨hzh.1, hy'_mem t ht⟩
        have hw0 := hLip.effDomProd_subset (a := WithLp.toLp 2 (x, y' + t • hy'))
          ⟨hz.1, hy'_mem t ht⟩
        have hlin : HasDerivAt (fun s : ℝ ↦ y' + s • hy') hy' t := by
          simpa only [one_smul] using ((hasDerivAt_id' t).smul_const hy').const_add y'
        exact ((hasFDerivAt_slice_right (x := x + hx) (y := y' + t • hy')
          (hLip.differentiableAt hw1)).comp_hasDerivAt t hlin).sub
          ((hasFDerivAt_slice_right (x := x) (y := y' + t • hy')
            (hLip.differentiableAt hw0)).comp_hasDerivAt t hlin))
      (fun t ht ↦ by
        have hw1 := hLip.effDomProd_subset (a := WithLp.toLp 2 (x + hx, y' + t • hy'))
          ⟨hzh.1, hy'_mem t ht⟩
        have hw0 := hLip.effDomProd_subset (a := WithLp.toLp 2 (x, y' + t • hy'))
          ⟨hz.1, hy'_mem t ht⟩
        have hdiff_eq : WithLp.toLp 2 (x + hx, y' + t • hy') - WithLp.toLp 2 (x, y' + t • hy') =
            inlL2 X Y hx :=
          WithLp.ofLp_injective 2 <| Prod.ext (add_sub_cancel_left _ _) (sub_self _)
        rw [← sub_apply]
        exact (ContinuousLinearMap.le_opNorm _ _).trans <|
          (mul_le_mul_of_nonneg_right ((norm_pderivY_sub_le K _ _).trans
            (hLip.norm_fderiv_sub_le hw1 hw0)) (norm_nonneg _)).trans_eq
            (by rw [hdiff_eq, norm_inlL2_apply]))
  have hdecomp : (couplingDiffK K (z' + h') (z + h) - couplingDiffK K z' (z + h)) -
      (couplingDiffK K (z' + h') z - couplingDiffK K z' z) =
      (φ₁ 1 - φ₁ 0) - (φ₂ 1 - φ₂ 0) := by
    simp only [couplingDiffK_def, φ₁, φ₂, one_smul, zero_smul, add_zero, WithLp.ofLp_add,
      Prod.fst_add, Prod.snd_add, x', y', x, y, hx', hy', hx, hy]; ring
  have hcs := l2_cross_le ‖hx'‖ ‖hy'‖ ‖hx‖ ‖hy‖ (norm_nonneg h') (norm_nonneg h)
    (WithLp.prod_norm_sq_eq_of_L2 h') (WithLp.prod_norm_sq_eq_of_L2 h)
  calc ‖(couplingDiffK K (z' + h') (z + h) - couplingDiffK K z' (z + h)) -
        (couplingDiffK K (z' + h') z - couplingDiffK K z' z)‖
      = ‖(φ₁ 1 - φ₁ 0) - (φ₂ 1 - φ₂ 0)‖ := by rw [hdecomp]
    _ ≤ ‖φ₁ 1 - φ₁ 0‖ + ‖φ₂ 1 - φ₂ 0‖ := norm_sub_le _ _
    _ ≤ η₀ * (‖hx'‖ * ‖hy‖ + ‖hx‖ * ‖hy'‖) := by linarith
    _ ≤ η₀ * (‖h'‖ * ‖h‖) := mul_le_mul_of_nonneg_left hcs hLip.pos.le
    _ = η₀ * ‖h'‖ * ‖h‖ := by ring

/-- Bilinear norm bound $\eta_0 \|h'\| \|h\|$ for the four-point difference of `couplingDiffL` on
`effDomProd f g` under $\Gamma_0$ convexity of `f, g` and `HasLipschitzFDerivOn`. -/
theorem norm_couplingDiffL_four_diff_le {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {η₀ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hLip : HasLipschitzFDerivOn f g O K η₀)
    {z' z h' h : WithLp 2 (X × Y)} (hz' : z' ∈ effDomProd f g) (hz : z ∈ effDomProd f g)
    (hz'h' : z' + h' ∈ effDomProd f g) (hzh : z + h ∈ effDomProd f g) :
    ‖(couplingDiffL f g K (z' + h') (z + h) - couplingDiffL f g K z' (z + h)) -
      (couplingDiffL f g K (z' + h') z - couplingDiffL f g K z' z)‖ ≤ η₀ * ‖h'‖ * ‖h‖ := by
  rw [norm_couplingDiffL_four_diff_eq]
  exact norm_couplingDiffK_four_diff_le hf hg hLip hz' hz hz'h' hzh

/-! ### Majorized Coupling Differences and Four-Point Lipschitz Estimate -/

/-- Majorized smooth coupling difference
$\widehat{\Phi}_K(z', z''; z) = \widehat{K}(z'_1, z''_2; z) - \widehat{K}(z''_1, z'_2; z)$. -/
@[expose]
noncomputable def majorizedDiffK (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (z' z'' z : WithLp 2 (X × Y)) : ℝ :=
  majorizedK K Sf Sg (WithLp.toLp 2 (z'.ofLp.1, z''.ofLp.2)) z -
    majorizedK K Sf Sg (WithLp.toLp 2 (z''.ofLp.1, z'.ofLp.2)) z
theorem majorizedDiffK_def (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (z' z'' z : WithLp 2 (X × Y)) : majorizedDiffK K Sf Sg z' z'' z =
      majorizedK K Sf Sg (WithLp.toLp 2 (z'.ofLp.1, z''.ofLp.2)) z -
        majorizedK K Sf Sg (WithLp.toLp 2 (z''.ofLp.1, z'.ofLp.2)) z := rfl
@[simp] theorem majorizedDiffK_self (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (z' z : WithLp 2 (X × Y)) : majorizedDiffK K Sf Sg z' z' z = 0 := sub_self _
@[simp] theorem majorizedDiffK_add_swap (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X)
    (Sg : Y →L[ℝ] Y) (z' z'' z : WithLp 2 (X × Y)) :
    majorizedDiffK K Sf Sg z' z'' z + majorizedDiffK K Sf Sg z'' z' z = 0 := by
  simp only [majorizedDiffK_def]; ring

/-- Majorized Lagrangian coupling difference
$\widehat{\Phi}_L(z', z''; z) = \widehat{L}(z'_1, z''_2; z) - \widehat{L}(z''_1, z'_2; z)$
evaluated via real representatives. -/
@[expose]
noncomputable def majorizedDiffL (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (z' z'' z : WithLp 2 (X × Y)) : ℝ :=
  ((f z'.ofLp.1).toReal + majorizedK K Sf Sg (WithLp.toLp 2 (z'.ofLp.1, z''.ofLp.2)) z -
    (g z''.ofLp.2).toReal) -
    ((f z''.ofLp.1).toReal + majorizedK K Sf Sg (WithLp.toLp 2 (z''.ofLp.1, z'.ofLp.2)) z -
      (g z'.ofLp.2).toReal)
theorem majorizedDiffL_def (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (z' z'' z : WithLp 2 (X × Y)) :
    majorizedDiffL f g K Sf Sg z' z'' z =
      ((f z'.ofLp.1).toReal + majorizedK K Sf Sg (WithLp.toLp 2 (z'.ofLp.1, z''.ofLp.2)) z -
        (g z''.ofLp.2).toReal) -
        ((f z''.ofLp.1).toReal + majorizedK K Sf Sg (WithLp.toLp 2 (z''.ofLp.1, z'.ofLp.2)) z -
          (g z'.ofLp.2).toReal) := rfl
@[simp] theorem majorizedDiffL_self (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (z' z : WithLp 2 (X × Y)) :
    majorizedDiffL f g K Sf Sg z' z' z = 0 := sub_self _
@[simp] theorem majorizedDiffL_add_swap (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (z' z'' z : WithLp 2 (X × Y)) :
    majorizedDiffL f g K Sf Sg z' z'' z + majorizedDiffL f g K Sf Sg z'' z' z = 0 := by
  simp only [majorizedDiffL_def]; ring

/-- Separable decomposition of `majorizedDiffL` into `majorizedDiffK` plus basepoint-independent
endpoint terms. -/
theorem majorizedDiffL_eq_majorizedDiffK_add (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (z' z'' z : WithLp 2 (X × Y)) :
    majorizedDiffL f g K Sf Sg z' z'' z = majorizedDiffK K Sf Sg z' z'' z +
      (((f z'.ofLp.1).toReal + (g z'.ofLp.2).toReal) -
        ((f z''.ofLp.1).toReal + (g z''.ofLp.2).toReal)) := by
  simp only [majorizedDiffL_def, majorizedDiffK_def]; ring

/-- Quadratic-linear expansion of $\widehat{\Phi}_K(z + h, z; z)$ in terms of `twistedFDeriv` and
`MonotoneOperator.prodMetricOp Sf Sg`. -/
theorem majorizedDiffK_add_self (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (z h : WithLp 2 (X × Y)) : majorizedDiffK K Sf Sg (z + h) z z =
      twistedFDeriv K z h + (1 / 2 : ℝ) * ⟪MonotoneOperator.prodMetricOp Sf Sg h, h⟫_ℝ := by
  simp only [majorizedDiffK_def, majorizedK_def, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
    add_sub_cancel_left, sub_self, map_zero, inner_zero_right, mul_zero, add_zero, sub_zero,
    twistedFDeriv_apply, MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply]; ring

/-- Quadratic-linear expansion of $\widehat{\Phi}_K(z + h + h', z; z)$. -/
theorem majorizedDiffK_add_add_self (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (z h h' : WithLp 2 (X × Y)) : majorizedDiffK K Sf Sg (z + h + h') z z =
      twistedFDeriv K z (h + h') +
        (1 / 2 : ℝ) * ⟪MonotoneOperator.prodMetricOp Sf Sg (h + h'), h + h'⟫_ℝ := by
  rw [add_assoc, majorizedDiffK_add_self]

/-- Quadratic-linear expansion of $\widehat{\Phi}_K(z + h + h', z + h; z + h)$. -/
theorem majorizedDiffK_add_add_shift (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y)
    (z h h' : WithLp 2 (X × Y)) : majorizedDiffK K Sf Sg (z + h + h') (z + h) (z + h) =
      twistedFDeriv K (z + h) h' +
        (1 / 2 : ℝ) * ⟪MonotoneOperator.prodMetricOp Sf Sg h', h'⟫_ℝ :=
  majorizedDiffK_add_self K Sf Sg (z + h) h'

/-- Effective majorized Lipschitz constant $\widehat{\eta}_0 = \|\widehat{\Sigma}\| + \eta_0$,
where $\widehat{\Sigma} = \mathrm{diag}(S_f, S_g)$. -/
@[expose] noncomputable def majorizedLipConst (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (η₀ : ℝ) : ℝ :=
  ‖MonotoneOperator.prodMetricOp Sf Sg‖ + η₀
theorem majorizedLipConst_def (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (η₀ : ℝ) :
    majorizedLipConst Sf Sg η₀ = ‖MonotoneOperator.prodMetricOp Sf Sg‖ + η₀ := rfl

private lemma majorizedDiffK_four_diff_eq_inner (K : WithLp 2 (X × Y) → ℝ)
    {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y} (hSf : Sf.toLinearMap.IsSymmetric)
    (hSg : Sg.toLinearMap.IsSymmetric) (z h h' : WithLp 2 (X × Y)) :
    (majorizedDiffK K Sf Sg (z + h + h') z z - majorizedDiffK K Sf Sg (z + h) z z) -
      (majorizedDiffK K Sf Sg (z + h + h') (z + h) (z + h) -
        majorizedDiffK K Sf Sg (z + h) (z + h) (z + h)) =
    (twistedFDeriv K z - twistedFDeriv K (z + h)) h' +
      ⟪MonotoneOperator.prodMetricOp Sf Sg h, h'⟫_ℝ := by
  set M := MonotoneOperator.prodMetricOp Sf Sg
  have hsymm : ⟪M h', h⟫_ℝ = ⟪M h, h'⟫_ℝ := by
    have h1 : ⟪Sf h'.ofLp.1, h.ofLp.1⟫_ℝ = ⟪h'.ofLp.1, Sf h.ofLp.1⟫_ℝ := hSf _ _
    have h2 : ⟪Sg h'.ofLp.2, h.ofLp.2⟫_ℝ = ⟪h'.ofLp.2, Sg h.ofLp.2⟫_ℝ := hSg _ _
    simp only [M, MonotoneOperator.prodMetricOp_apply, WithLp.prod_inner_apply]
    rw [h1, h2, real_inner_comm h'.ofLp.1, real_inner_comm h'.ofLp.2]
  rw [majorizedDiffK_add_add_self, majorizedDiffK_add_self, majorizedDiffK_add_add_shift,
    majorizedDiffK_self, sub_zero, map_add, sub_apply]
  have hpol : ⟪M (h + h'), h + h'⟫_ℝ = ⟪M h, h⟫_ℝ + 2 * ⟪M h, h'⟫_ℝ + ⟪M h', h'⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsymm]; ring
  change (twistedFDeriv K z h + twistedFDeriv K z h' + (1 / 2 : ℝ) * ⟪M (h + h'), h + h'⟫_ℝ -
    (twistedFDeriv K z h + (1 / 2 : ℝ) * ⟪M h, h⟫_ℝ)) -
    (twistedFDeriv K (z + h) h' + (1 / 2 : ℝ) * ⟪M h', h'⟫_ℝ) =
    (twistedFDeriv K z h' - twistedFDeriv K (z + h) h') + ⟪M h, h'⟫_ℝ
  rw [hpol]; ring

/-- Separable `f` and `g` terms cancel identically in the four-point difference of
`majorizedDiffL`. -/
theorem majorizedDiffL_four_diff_eq (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (z h h' : WithLp 2 (X × Y)) :
    (majorizedDiffL f g K Sf Sg (z + h + h') z z - majorizedDiffL f g K Sf Sg (z + h) z z) -
      (majorizedDiffL f g K Sf Sg (z + h + h') (z + h) (z + h) -
        majorizedDiffL f g K Sf Sg (z + h) (z + h) (z + h)) =
    (majorizedDiffK K Sf Sg (z + h + h') z z - majorizedDiffK K Sf Sg (z + h) z z) -
      (majorizedDiffK K Sf Sg (z + h + h') (z + h) (z + h) -
        majorizedDiffK K Sf Sg (z + h) (z + h) (z + h)) := by
  simp only [majorizedDiffL_eq_majorizedDiffK_add]; ring

/-- Norm form of `majorizedDiffL_four_diff_eq`. -/
theorem norm_majorizedDiffL_four_diff_eq (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (Sf : X →L[ℝ] X) (Sg : Y →L[ℝ] Y) (z h h' : WithLp 2 (X × Y)) :
    ‖(majorizedDiffL f g K Sf Sg (z + h + h') z z - majorizedDiffL f g K Sf Sg (z + h) z z) -
      (majorizedDiffL f g K Sf Sg (z + h + h') (z + h) (z + h) -
        majorizedDiffL f g K Sf Sg (z + h) (z + h) (z + h))‖ =
    ‖(majorizedDiffK K Sf Sg (z + h + h') z z - majorizedDiffK K Sf Sg (z + h) z z) -
      (majorizedDiffK K Sf Sg (z + h + h') (z + h) (z + h) -
        majorizedDiffK K Sf Sg (z + h) (z + h) (z + h))‖ :=
  congrArg norm (majorizedDiffL_four_diff_eq f g K Sf Sg z h h')

/-- Bilinear norm bound $\widehat{\eta}_0 \|h\| \|h'\|$ for the four-point difference of
`majorizedDiffK` under symmetric $S_f, S_g$ and `HasLipschitzFDerivOn`. -/
theorem norm_majorizedDiffK_four_diff_le {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {η₀ : ℝ} (hSf : Sf.toLinearMap.IsSymmetric) (hSg : Sg.toLinearMap.IsSymmetric)
    (hLip : HasLipschitzFDerivOn f g O K η₀) {z h : WithLp 2 (X × Y)}
    (hz : z ∈ effDomProd f g) (hzh : z + h ∈ effDomProd f g) (h' : WithLp 2 (X × Y)) :
    ‖(majorizedDiffK K Sf Sg (z + h + h') z z - majorizedDiffK K Sf Sg (z + h) z z) -
      (majorizedDiffK K Sf Sg (z + h + h') (z + h) (z + h) -
        majorizedDiffK K Sf Sg (z + h) (z + h) (z + h))‖ ≤
      majorizedLipConst Sf Sg η₀ * ‖h‖ * ‖h'‖ := by
  rw [majorizedDiffK_four_diff_eq_inner K hSf hSg z h h']
  have h1 : ‖(twistedFDeriv K z - twistedFDeriv K (z + h)) h'‖ ≤ η₀ * ‖h‖ * ‖h'‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      (mul_le_mul_of_nonneg_right ((norm_twistedFDeriv_sub_eq K z (z + h)).le.trans
        (hLip.norm_fderiv_sub_le (hLip.effDomProd_subset hz) (hLip.effDomProd_subset hzh)))
        (norm_nonneg _)).trans_eq (by rw [sub_add_cancel_left, norm_neg, mul_assoc])
  have h2 : ‖⟪MonotoneOperator.prodMetricOp Sf Sg h, h'⟫_ℝ‖ ≤
      ‖MonotoneOperator.prodMetricOp Sf Sg‖ * ‖h‖ * ‖h'‖ :=
    (norm_inner_le_norm _ _).trans <|
      mul_le_mul_of_nonneg_right ((MonotoneOperator.prodMetricOp Sf Sg).le_opNorm h) (norm_nonneg _)
  exact (norm_add_le _ _).trans <| (add_le_add h1 h2).trans_eq (by rw [majorizedLipConst_def]; ring)

/-- Bilinear norm bound $\widehat{\eta}_0 \|h\| \|h'\|$ for the four-point difference of
`majorizedDiffL` under symmetric $S_f, S_g$ and `HasLipschitzFDerivOn`. -/
theorem norm_majorizedDiffL_four_diff_le {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {η₀ : ℝ} (hSf : Sf.toLinearMap.IsSymmetric) (hSg : Sg.toLinearMap.IsSymmetric)
    (hLip : HasLipschitzFDerivOn f g O K η₀) {z h : WithLp 2 (X × Y)}
    (hz : z ∈ effDomProd f g) (hzh : z + h ∈ effDomProd f g) (h' : WithLp 2 (X × Y)) :
    ‖(majorizedDiffL f g K Sf Sg (z + h + h') z z - majorizedDiffL f g K Sf Sg (z + h) z z) -
      (majorizedDiffL f g K Sf Sg (z + h + h') (z + h) (z + h) -
        majorizedDiffL f g K Sf Sg (z + h) (z + h) (z + h))‖ ≤
      majorizedLipConst Sf Sg η₀ * ‖h‖ * ‖h'‖ := by
  rw [norm_majorizedDiffL_four_diff_eq]
  exact norm_majorizedDiffK_four_diff_le hSf hSg hLip hz hzh h'

/-- Three-point iterate specialization of `norm_majorizedDiffL_four_diff_le` at
$(z_0, z_1, z_2)$ with displacements $h = z_1 - z_0$ and $h' = z_2 - z_1$. -/
theorem norm_majorizedDiffL_three_point_le {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    {η₀ : ℝ} (hSf : Sf.toLinearMap.IsSymmetric) (hSg : Sg.toLinearMap.IsSymmetric)
    (hLip : HasLipschitzFDerivOn f g O K η₀) {z₀ z₁ : WithLp 2 (X × Y)}
    (hz₀ : z₀ ∈ effDomProd f g) (hz₁ : z₁ ∈ effDomProd f g) (z₂ : WithLp 2 (X × Y)) :
    ‖(majorizedDiffL f g K Sf Sg z₂ z₀ z₀ - majorizedDiffL f g K Sf Sg z₁ z₀ z₀) -
      (majorizedDiffL f g K Sf Sg z₂ z₁ z₁ - majorizedDiffL f g K Sf Sg z₁ z₁ z₁)‖ ≤
      majorizedLipConst Sf Sg η₀ * ‖z₁ - z₀‖ * ‖z₂ - z₁‖ := by
  have h01 : z₀ + (z₁ - z₀) = z₁ := add_sub_cancel _ _
  have h12 : z₀ + (z₁ - z₀) + (z₂ - z₁) = z₂ := by rw [h01, add_sub_cancel]
  have hzh : z₀ + (z₁ - z₀) ∈ effDomProd f g := by rwa [h01]
  have h := norm_majorizedDiffL_four_diff_le hSf hSg hLip hz₀ hzh (z₂ - z₁)
  rwa [h12, h01] at h

/-! ### Continuous Bilinear Saddle Coupling Instantiation -/

/-- Continuous bilinear saddle coupling $K_A(x, y) = \langle A x, y \rangle_{\mathbb{R}}$ induced
by a bounded linear operator $A : X \to_L Y$. -/
@[expose]
def bilinearCoupling (A : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) : ℝ := ⟪A z.ofLp.1, z.ofLp.2⟫_ℝ
theorem bilinearCoupling_def (A : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    bilinearCoupling A z = ⟪A z.ofLp.1, z.ofLp.2⟫_ℝ := rfl
@[grind =] theorem bilinearCoupling_apply (A : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    bilinearCoupling A z = ⟪A z.fst, z.snd⟫_ℝ := rfl

private lemma hasFDerivAt_bilinearCoupling (A : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    HasFDerivAt (bilinearCoupling A)
      ((innerSL ℝ (A z.fst)).comp (WithLp.sndL 2 ℝ X Y) +
        (innerSL ℝ z.snd).comp (A.comp (WithLp.fstL 2 ℝ X Y))) z := by
  have hu : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ A w.fst) (A.comp (WithLp.fstL 2 ℝ X Y)) z :=
    (A.comp (WithLp.fstL 2 ℝ X Y)).hasFDerivAt
  have hv : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ w.snd) (WithLp.sndL 2 ℝ X Y) z :=
    (WithLp.sndL 2 ℝ X Y).hasFDerivAt
  exact (hu.inner ℝ hv).congr_fderiv <| by
    ext h; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, add_apply, innerSL_apply_apply, real_inner_comm z.snd]

/-- Every continuous bilinear coupling `bilinearCoupling A` satisfies `IsMajorizedConvexConcaveOn`
on `Set.univ` with zero quadratic majorizers `(0, 0)`. -/
theorem isMajorizedConvexConcaveOn_bilinearCoupling (f : X → EReal) (g : Y → EReal)
    (A : X →L[ℝ] Y) : IsMajorizedConvexConcaveOn f g Set.univ (bilinearCoupling A) 0 0 := by
  refine ⟨isOpen_univ, subset_univ _, fun z _ ↦ (hasFDerivAt_bilinearCoupling A z).differentiableAt,
    fun y Cx hCx _ ↦ ⟨hCx, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩,
    fun x Cy hCy _ ↦ ⟨hCy, fun y₁ _ y₂ _ a b _ _ _ ↦ ?_⟩,
    ContinuousLinearMap.isPositive_zero, ContinuousLinearMap.isPositive_zero,
    fun x x' y _ _ ↦ ?_, fun x y y' _ _ ↦ ?_⟩
  · simp [bilinearCoupling_apply, map_add, map_smul, inner_add_left, real_inner_smul_left,
      smul_eq_mul]
  · simp only [bilinearCoupling_def, inner_add_right, real_inner_smul_right, smul_eq_mul]; linarith
  · have hd := (hasFDerivAt_bilinearCoupling A (WithLp.toLp 2 (x', y))).fderiv
    rw [zero_apply, inner_zero_left, mul_zero, add_zero]
    simp only [pderivX_apply, hd, add_apply, ContinuousLinearMap.comp_apply, WithLp.sndL_apply,
      WithLp.fstL_apply, WithLp.toLp_fst, WithLp.toLp_snd, innerSL_apply_apply, inner_zero_right,
      zero_add, bilinearCoupling_def, map_sub]
    have hcomm : ⟪y, A x⟫_ℝ - ⟪y, A x'⟫_ℝ = ⟪A x, y⟫_ℝ - ⟪A x', y⟫_ℝ := by
      rw [real_inner_comm y (A x), real_inner_comm y (A x')]
    linarith
  · have hd := (hasFDerivAt_bilinearCoupling A (WithLp.toLp 2 (x, y'))).fderiv
    rw [zero_apply, inner_zero_left, mul_zero, add_zero]
    simp only [pderivY_apply, hd, add_apply, ContinuousLinearMap.comp_apply, WithLp.sndL_apply,
      WithLp.fstL_apply, WithLp.toLp_fst, WithLp.toLp_snd, innerSL_apply_apply, map_zero,
      add_zero, bilinearCoupling_def, inner_sub_right]
    linarith

/-- Every continuous bilinear coupling `bilinearCoupling A` satisfies `HasLipschitzFDerivOn` on
`Set.univ` for any $\eta_0 > 0$ with $\|A\| \le \eta_0$. -/
theorem hasLipschitzFDerivOn_bilinearCoupling (f : X → EReal) (g : Y → EReal)
    (A : X →L[ℝ] Y) {η₀ : ℝ} (hη₀ : 0 < η₀) (hA : ‖A‖ ≤ η₀) :
    HasLipschitzFDerivOn f g Set.univ (bilinearCoupling A) η₀ := by
  refine ⟨isOpen_univ, subset_univ _, fun z _ ↦ (hasFDerivAt_bilinearCoupling A z).differentiableAt,
    hη₀, fun z _ z' _ ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hη₀.le (norm_nonneg _)) fun h ↦ ?_⟩
  rw [sub_apply, (hasFDerivAt_bilinearCoupling A z).fderiv,
    (hasFDerivAt_bilinearCoupling A z').fderiv]
  have hval : (((innerSL ℝ (A z.fst)).comp (WithLp.sndL 2 ℝ X Y) +
        (innerSL ℝ z.snd).comp (A.comp (WithLp.fstL 2 ℝ X Y))) h -
      ((innerSL ℝ (A z'.fst)).comp (WithLp.sndL 2 ℝ X Y) +
        (innerSL ℝ z'.snd).comp (A.comp (WithLp.fstL 2 ℝ X Y))) h) =
      ⟪A (z - z').fst, h.snd⟫_ℝ + ⟪(z - z').snd, A h.fst⟫_ℝ := by
    simp only [add_apply, ContinuousLinearMap.comp_apply, WithLp.sndL_apply, WithLp.fstL_apply,
      innerSL_apply_apply, WithLp.sub_fst, WithLp.sub_snd, map_sub, inner_sub_left]; ring
  rw [hval]
  have h1 : ‖⟪A (z - z').fst, h.snd⟫_ℝ‖ ≤ ‖A‖ * ‖(z - z').fst‖ * ‖h.snd‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _))
  have h2 : ‖⟪(z - z').snd, A h.fst⟫_ℝ‖ ≤ ‖A‖ * (‖h.fst‖ * ‖(z - z').snd‖) :=
    (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)).trans_eq (by ring)
  have hcs := l2_cross_le ‖(z - z').fst‖ ‖(z - z').snd‖ ‖h.fst‖ ‖h.snd‖
    (norm_nonneg (z - z')) (norm_nonneg h)
    (WithLp.prod_norm_sq_eq_of_L2 (z - z')) (WithLp.prod_norm_sq_eq_of_L2 h)
  calc ‖⟪A (z - z').fst, h.snd⟫_ℝ + ⟪(z - z').snd, A h.fst⟫_ℝ‖
      ≤ ‖⟪A (z - z').fst, h.snd⟫_ℝ‖ + ‖⟪(z - z').snd, A h.fst⟫_ℝ‖ := norm_add_le _ _
    _ ≤ ‖A‖ * (‖(z - z').fst‖ * ‖h.snd‖ + ‖h.fst‖ * ‖(z - z').snd‖) := by linarith
    _ ≤ ‖A‖ * (‖z - z'‖ * ‖h‖) := mul_le_mul_of_nonneg_left hcs (norm_nonneg A)
    _ ≤ η₀ * (‖z - z'‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_right hA (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = η₀ * ‖z - z'‖ * ‖h‖ := by ring
end MajorizedCalculus

end Papers.arxiv_2012_11502
