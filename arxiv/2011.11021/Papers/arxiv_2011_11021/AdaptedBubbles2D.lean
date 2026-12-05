module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Application of adapted-bubbles
   to the Helmholtz equation with large wave numbers in 2d", arXiv:2011.11021,
   https://arxiv.org/abs/2011.11021, DOI: https://doi.org/10.4208/nmtma.OA-2022-0083. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2011_11021.TwoDimTriangleRFB

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Adapted Bubbles in 2D: Triangular & Rectangular Formulations, Robin Benchmarks & Sub-Meshes

This module formalizes the two-dimensional adapted-bubble (AB) sub-problems on triangular and
rectangular elements, equilateral element median geometry, piecewise-linear parameter table
interpolation, sub-mesh interior degree-of-freedom lattice cardinalities, mixed Dirichlet–Neumann
and complex impedance Robin Helmholtz benchmark problems, and $\mathbb{Q}_1$ static-condensation
gradient orthogonality from Adem Kaya, *Application of adapted-bubbles to the Helmholtz equation
with large wave numbers in 2d* (`arXiv:2011.11021v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_11021.triLinearField`, `triAdaptedBubble`,
  `helmholtzOp2D_triAdaptedBubble`, `helmholtzOp2D_triAdaptedBubble_residual_defect`,
  `triAdaptedBubble_residualFree_iff`: triangular $\mathbb{P}_1$ and adapted-bubble superposition,
  residual defect, and residual-freeness iff $\mu_i = 1$ when $c \neq 0$.
- `Papers.arxiv_2011_11021.equilateralMedian`, `isEquilateralTri_dist_midpoint_sq`,
  `isEquilateralTri_euclideanDist_midpoint`, `mul_lt_of_mul_equilateralMedian_le`,
  `pos_and_mul_lt_of_mul_equilateralMedian_le`: equilateral element median
  $m = \frac{\sqrt{3}}{2} h$ and scaled wave-number bound $c m \le 0.57 \implies c h < 0.66$.
- `Papers.arxiv_2011_11021.triInteriorGrid`, `card_triInteriorGrid`, `linearInterp`:
  sub-triangulation interior lattice cardinality $(N_s - 2)(N_s - 3)/2$ ($28$ at $N_s = 10$,
  $78$ at $N_s = 15$) and piecewise-linear parameter interpolation.
- `Papers.arxiv_2011_11021.axialPlaneWave2D`, `partialDeriv2DComplex`, `laplacian2DComplex`,
  `helmholtzOp2DComplex`, `robin_helmholtz2DComplex_variational_eq`, `complexOutgoingWave2D`,
  `robinSinSourceParticular`, `robin_benchmark_c20_nonvacuous`: mixed Dirichlet–Neumann axial plane
  wave, complex 2D Helmholtz operator, iterated integration-by-parts variational identity under
  outgoing impedance Robin condition $\partial_x u = i u$, and smooth $c = 20$ benchmark witnesses.
- `Papers.arxiv_2011_11021.rectSet`, `rectCorner`, `rectEdgeAvg`, `rectBilinearBasis`,
  `rectAdaptedBubble`, `integral_rectSet_grad_bubble_bilinear_eq_zero`, `rectInteriorGrid`,
  `card_rectInteriorGrid`, `card_hexStencilSupport`, `card_rectStencilSupport`: rectangular
  $\mathbb{Q}_1$ harmonic bilinear basis, five-bubble superposition, 2D Lebesgue Fubini
  static-condensation gradient orthogonality, rectangular interior lattice cardinality $(N_s - 2)^2$
  ($36$ at $N_s = 8$, $64$ at $N_s = 10$), and 7-point vs 9-point nodal stencil supports.

## Source correspondence

- Triangular adapted-bubble method, element median $m_i$, interior sub-mesh sizes $N_s = 10, 15$
  ($28 \times 28$ and $78 \times 78$ element systems), linear interpolation of Table 1, and
  isotropic regime $c m_i \le 0.57$: Section 5 (lines 718–804).
- Mixed Dirichlet–Neumann plane-wave benchmarks: Section 6, Eq. (27) (lines 868–879) and
  Section 7, Eq. (33) (lines 1223–1235).
- Complex impedance Robin problem with external source $\sin(x)$ at $c = 20$:
  Section 6, Eq. (28) (lines 962–975).
- Rectangular $\mathbb{Q}_1$ adapted-bubble sub-problems, edge average
  $h = (h_1 + h_2 + h_3 + h_4)/4$, sub-mesh sizes $N_s = 8, 10$ ($36 \times 36$ and $64 \times 64$
  element systems), and comparison of element bubble and nodal stencil counts:
  Section 7, Eqs. (31)–(32) (lines 1127–1221).
-/

public section

open scoped Topology Interval
open MeasureTheory

namespace Papers.arxiv_2011_11021

/-! ### Private Slice-Derivative & Smoothness Helpers -/

private theorem hasDerivAt_slice_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} {z : ℝ × ℝ} (hu : DifferentiableAt ℝ u z) :
    HasDerivAt (fun s ↦ u (s, z.2)) (fderiv ℝ u z (1, 0)) z.1 :=
  hu.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))

private theorem hasDerivAt_slice_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} {z : ℝ × ℝ} (hu : DifferentiableAt ℝ u z) :
    HasDerivAt (fun t ↦ u (z.1, t)) (fderiv ℝ u z (0, 1)) z.2 :=
  hu.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))

private theorem deriv_slice_fst_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : Differentiable ℝ u) (z : ℝ × ℝ) :
    deriv (fun s ↦ u (s, z.2)) z.1 = fderiv ℝ u z (1, 0) :=
  (hasDerivAt_slice_fst (hu z)).deriv

private theorem deriv_slice_snd_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : Differentiable ℝ u) (z : ℝ × ℝ) :
    deriv (fun t ↦ u (z.1, t)) z.2 = fderiv ℝ u z (0, 1) :=
  (hasDerivAt_slice_snd (hu z)).deriv

private theorem contDiff_slice_deriv_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} {m n : WithTop ℕ∞} (hu : ContDiff ℝ n u) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (fun z : ℝ × ℝ ↦ deriv (fun s ↦ u (s, z.2)) z.1) := by
  have hd : Differentiable ℝ u :=
    hu.differentiable (ne_of_gt (lt_of_lt_of_le (by positivity) hmn))
  rw [show (fun z : ℝ × ℝ ↦ deriv (fun s ↦ u (s, z.2)) z.1) =
    fun z : ℝ × ℝ ↦ (fderiv ℝ u z : ℝ × ℝ →L[ℝ] F) (1, 0) from
      funext (deriv_slice_fst_eq_fderiv hd)]
  exact (hu.contDiff_fderiv_apply hmn).comp (contDiff_id.prodMk contDiff_const)

private theorem contDiff_slice_deriv_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} {m n : WithTop ℕ∞} (hu : ContDiff ℝ n u) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (fun z : ℝ × ℝ ↦ deriv (fun t ↦ u (z.1, t)) z.2) := by
  have hd : Differentiable ℝ u :=
    hu.differentiable (ne_of_gt (lt_of_lt_of_le (by positivity) hmn))
  rw [show (fun z : ℝ × ℝ ↦ deriv (fun t ↦ u (z.1, t)) z.2) =
    fun z : ℝ × ℝ ↦ (fderiv ℝ u z : ℝ × ℝ →L[ℝ] F) (0, 1) from
      funext (deriv_slice_snd_eq_fderiv hd)]
  exact (hu.contDiff_fderiv_apply hmn).comp (contDiff_id.prodMk contDiff_const)

private theorem continuous_slice_deriv_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 u) :
    Continuous (fun z : ℝ × ℝ ↦ deriv (fun s ↦ u (s, z.2)) z.1) :=
  (contDiff_slice_deriv_fst (m := 0) hu (by norm_num)).continuous

private theorem continuous_slice_deriv_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 u) :
    Continuous (fun z : ℝ × ℝ ↦ deriv (fun t ↦ u (z.1, t)) z.2) :=
  (contDiff_slice_deriv_snd (m := 0) hu (by norm_num)).continuous

private theorem continuous_grad2D_fst {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (fun z ↦ (grad2D u z).1) := by
  have hfn : (fun z ↦ (grad2D u z).1) = fun z ↦ deriv (fun s ↦ u (s, z.2)) z.1 := by
    ext z; rw [grad2D_fst, partialDeriv2D_one_zero]
  rw [hfn]; exact continuous_slice_deriv_fst hu

private theorem continuous_grad2D_snd {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (fun z ↦ (grad2D u z).2) := by
  have hfn : (fun z ↦ (grad2D u z).2) = fun z ↦ deriv (fun t ↦ u (z.1, t)) z.2 := by
    ext z; rw [grad2D_snd, partialDeriv2D_zero_one]
  rw [hfn]; exact continuous_slice_deriv_snd hu

/-! ### 1. Triangular Adapted-Bubble Sub-Problems, Median Geometry & Sub-Mesh Lattice -/

/-- Linearity of the two-dimensional Laplacian under scalar multiplication. -/
theorem laplacian2D_const_mul (a : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    laplacian2D (fun w ↦ a * u w) z = a * laplacian2D u z := by
  simp only [laplacian2D_def, partialDeriv2D_def, iteratedDeriv_const_mul_field]; ring

/-- Linearity of the two-dimensional Laplacian on $C^2$ scalar fields. -/
theorem laplacian2D_add {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (z : ℝ × ℝ) :
    laplacian2D (fun w ↦ u w + v w) z = laplacian2D u z + laplacian2D v z := by
  have hux : ContDiffAt ℝ 2 (fun x ↦ u (x, z.2)) z.1 :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hvx : ContDiffAt ℝ 2 (fun x ↦ v (x, z.2)) z.1 :=
    (hv.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have huy : ContDiffAt ℝ 2 (fun y ↦ u (z.1, y)) z.2 :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hvy : ContDiffAt ℝ 2 (fun y ↦ v (z.1, y)) z.2 :=
    (hv.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  simp only [laplacian2D_def, partialDeriv2D_def, iteratedDeriv_zero]
  rw [iteratedDeriv_fun_add hux hvx, iteratedDeriv_fun_add huy hvy]; ring

/-- Linearity of `helmholtzOp2D` under scalar multiplication. -/
theorem helmholtzOp2D_const_mul (c a : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    helmholtzOp2D c (fun w ↦ a * u w) z = a * helmholtzOp2D c u z := by
  rw [helmholtzOp2D_def, helmholtzOp2D_def, laplacian2D_const_mul]; ring

/-- Linearity of `helmholtzOp2D` on $C^2$ scalar fields. -/
theorem helmholtzOp2D_add (c : ℝ) {u v : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (z : ℝ × ℝ) :
    helmholtzOp2D c (fun w ↦ u w + v w) z = helmholtzOp2D c u z + helmholtzOp2D c v z := by
  rw [helmholtzOp2D_def, helmholtzOp2D_def, helmholtzOp2D_def, laplacian2D_add hu hv]; ring

/-- Finite-sum linearity of `helmholtzOp2D` on $C^2$ scalar fields. -/
theorem helmholtzOp2D_finset_sum {ι : Type*} (s : Finset ι) (c : ℝ) {φ : ι → ℝ × ℝ → ℝ}
    (hφ : ∀ i ∈ s, ContDiff ℝ 2 (φ i)) (z : ℝ × ℝ) :
    helmholtzOp2D c (fun w ↦ ∑ i ∈ s, φ i w) z = ∑ i ∈ s, helmholtzOp2D c (φ i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialDeriv2D_def]
  | insert a t ha ih =>
    have ha2 := hφ a (Finset.mem_insert_self a t)
    have ht2 : ∀ i ∈ t, ContDiff ℝ 2 (φ i) := fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [helmholtzOp2D_add c ha2 (ContDiff.sum fun i hi ↦ ht2 i hi), ih ht2]

/-- Every $\mathbb{P}_1$ barycentric basis function on a planar triangle is $C^\infty$-smooth. -/
theorem contDiff_triBarycentric (V : Fin 3 → ℝ × ℝ) (i : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (triBarycentric V i) := by
  have hc1 : ContDiff ℝ n (triBarycentric V 1) := by
    rw [funext (triBarycentric_one_def V)]; fun_prop
  have hc2 : ContDiff ℝ n (triBarycentric V 2) := by
    rw [funext (triBarycentric_two_def V)]; fun_prop
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [funext (triBarycentric_zero_def V)]; exact (contDiff_const.sub hc1).sub hc2
  · exact hc1
  · exact hc2

/-- Element-level $\mathbb{P}_1$ coarse linear field $u_L(z) = \sum_{i=0}^2 d_i \psi_i(z)$ on a
planar triangle $V$. -/
noncomputable def triLinearField (V : Fin 3 → ℝ × ℝ) (d : Fin 3 → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i : Fin 3, d i * triBarycentric V i z

@[simp, grind =]
theorem triLinearField_def (V : Fin 3 → ℝ × ℝ) (d : Fin 3 → ℝ) (z : ℝ × ℝ) :
    triLinearField V d z = ∑ i : Fin 3, d i * triBarycentric V i z := by rfl

theorem contDiff_triLinearField (V : Fin 3 → ℝ × ℝ) (d : Fin 3 → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (triLinearField V d) :=
  ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_triBarycentric V i)

/-- Because every $\mathbb{P}_1$ barycentric basis function is harmonic, applying $-\Delta - c^2$
to `triLinearField V d` yields $-c^2 u_L(z)$. -/
@[grind =]
theorem helmholtzOp2D_triLinearField (c : ℝ) (V : Fin 3 → ℝ × ℝ) (d : Fin 3 → ℝ) (z : ℝ × ℝ) :
    helmholtzOp2D c (triLinearField V d) z = -c ^ 2 * triLinearField V d z := by
  have hfn : triLinearField V d = fun w ↦ ∑ i : Fin 3, d i * triBarycentric V i w :=
    funext (triLinearField_def V d)
  rw [hfn, helmholtzOp2D_finset_sum Finset.univ c
    (fun i _ ↦ contDiff_const.mul (contDiff_triBarycentric V i)) z]
  simp only [helmholtzOp2D_const_mul, helmholtzOp2D_triBarycentric, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Local adapted-bubble superposition $u_B(z) = \sum_{i=0}^2 d_i \varphi_i(z) + \varphi_f(z)$ on a
triangular element. -/
def triAdaptedBubble (d : Fin 3 → ℝ) (φ : Fin 3 → ℝ × ℝ → ℝ) (φ_f : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) : ℝ :=
  (∑ i : Fin 3, d i * φ i z) + φ_f z

@[simp, grind =]
theorem triAdaptedBubble_def (d : Fin 3 → ℝ) (φ : Fin 3 → ℝ × ℝ → ℝ) (φ_f : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) :
    triAdaptedBubble d φ φ_f z = (∑ i : Fin 3, d i * φ i z) + φ_f z := by rfl

/-- Homogeneous Dirichlet boundary condition of the superposed triangular adapted bubble on
`frontier (triSet V)`. -/
theorem triAdaptedBubble_eq_zero_on_frontier {V : Fin 3 → ℝ × ℝ} (d : Fin 3 → ℝ)
    {φ : Fin 3 → ℝ × ℝ → ℝ} {φ_f : ℝ × ℝ → ℝ}
    (hφ_bdry : ∀ i : Fin 3, ∀ w ∈ frontier (triSet V), φ i w = 0)
    (hφf_bdry : ∀ w ∈ frontier (triSet V), φ_f w = 0)
    {z : ℝ × ℝ} (hz : z ∈ frontier (triSet V)) :
    triAdaptedBubble d φ φ_f z = 0 := by
  rw [triAdaptedBubble_def, hφf_bdry z hz, add_zero]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hφ_bdry i z hz, mul_zero]

/-- Linear superposition for the modified local adapted-bubble sub-problems on a planar triangle:
if each basis adapted bubble solves $-\Delta \varphi_i - c^2 \varphi_i = \mu_i c^2 \psi_i$ and the
source bubble solves $-\Delta \varphi_f - c^2 \varphi_f = f$, then $u_B$ satisfies
$-\Delta u_B - c^2 u_B = \sum_i d_i \mu_i c^2 \psi_i + f$. -/
theorem helmholtzOp2D_triAdaptedBubble {V : Fin 3 → ℝ × ℝ} (c : ℝ) (μ d : Fin 3 → ℝ)
    {φ : Fin 3 → ℝ × ℝ → ℝ} {φ_f f : ℝ × ℝ → ℝ}
    (hφ_reg : ∀ i : Fin 3, ContDiff ℝ 2 (φ i)) (hφf_reg : ContDiff ℝ 2 φ_f) {z : ℝ × ℝ}
    (hφ_pde : ∀ i : Fin 3, helmholtzOp2D c (φ i) z = μ i * c ^ 2 * triBarycentric V i z)
    (hφf_pde : helmholtzOp2D c φ_f z = f z) :
    helmholtzOp2D c (triAdaptedBubble d φ φ_f) z =
      (∑ i : Fin 3, d i * μ i * c ^ 2 * triBarycentric V i z) + f z := by
  change helmholtzOp2D c (fun w ↦ (∑ i : Fin 3, d i * φ i w) + φ_f w) z = _
  rw [helmholtzOp2D_add c (ContDiff.sum fun i _ ↦ contDiff_const.mul (hφ_reg i)) hφf_reg z,
    helmholtzOp2D_finset_sum Finset.univ c (fun i _ ↦ contDiff_const.mul (hφ_reg i)) z, hφf_pde]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [helmholtzOp2D_const_mul, hφ_pde i]; ring

/-- At unit weights $\mu_i = 1$, the superposed adapted bubble recovers the exact residual-free
bubble equation $-\Delta u_B - c^2 u_B = -(-\Delta u_L - c^2 u_L) + f$. -/
theorem helmholtzOp2D_triAdaptedBubble_rfb {V : Fin 3 → ℝ × ℝ} (c : ℝ) (d : Fin 3 → ℝ)
    {φ : Fin 3 → ℝ × ℝ → ℝ} {φ_f f : ℝ × ℝ → ℝ}
    (hφ_reg : ∀ i : Fin 3, ContDiff ℝ 2 (φ i)) (hφf_reg : ContDiff ℝ 2 φ_f) {z : ℝ × ℝ}
    (hφ_pde : ∀ i : Fin 3, helmholtzOp2D c (φ i) z = c ^ 2 * triBarycentric V i z)
    (hφf_pde : helmholtzOp2D c φ_f z = f z) :
    helmholtzOp2D c (triAdaptedBubble d φ φ_f) z =
      -helmholtzOp2D c (triLinearField V d) z + f z := by
  have h1 : ∀ i : Fin 3, helmholtzOp2D c (φ i) z = 1 * c ^ 2 * triBarycentric V i z :=
    fun i ↦ by rw [one_mul]; exact hφ_pde i
  rw [helmholtzOp2D_triAdaptedBubble c (fun _ ↦ 1) d hφ_reg hφf_reg h1 hφf_pde,
    helmholtzOp2D_triLinearField, triLinearField_def]
  congr 1; rw [neg_mul, neg_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Element interior residual defect of $u_L + u_B$ under modified adapted-bubble weights $\mu_i$:
$(-\Delta - c^2)(u_L + u_B) - f = \sum_{i=0}^2 d_i (\mu_i - 1) c^2 \psi_i$. -/
theorem helmholtzOp2D_triAdaptedBubble_residual_defect {V : Fin 3 → ℝ × ℝ} (c : ℝ)
    (μ d : Fin 3 → ℝ) {φ : Fin 3 → ℝ × ℝ → ℝ} {φ_f f : ℝ × ℝ → ℝ}
    (hφ_reg : ∀ i : Fin 3, ContDiff ℝ 2 (φ i)) (hφf_reg : ContDiff ℝ 2 φ_f) {z : ℝ × ℝ}
    (hφ_pde : ∀ i : Fin 3, helmholtzOp2D c (φ i) z = μ i * c ^ 2 * triBarycentric V i z)
    (hφf_pde : helmholtzOp2D c φ_f z = f z) :
    helmholtzOp2D c (fun w ↦ triLinearField V d w + triAdaptedBubble d φ φ_f w) z - f z =
      ∑ i : Fin 3, d i * (μ i - 1) * c ^ 2 * triBarycentric V i z := by
  have huB_reg : ContDiff ℝ 2 (triAdaptedBubble d φ φ_f) :=
    (ContDiff.sum fun i _ ↦ contDiff_const.mul (hφ_reg i)).add hφf_reg
  rw [helmholtzOp2D_add c (contDiff_triLinearField V d) huB_reg z, helmholtzOp2D_triLinearField,
    helmholtzOp2D_triAdaptedBubble c μ d hφ_reg hφf_reg hφ_pde hφf_pde, triLinearField_def]
  have halg : ∀ a b : ℝ, -c ^ 2 * a + (b + f z) - f z = b - c ^ 2 * a := fun _ _ ↦ by ring
  rw [halg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On a non-degenerate triangle with $c \neq 0$, the element residual defect vanishes for all
nodal coefficient vectors $d$ across `triSet V` if and only if $\mu_i = 1$ for every vertex $i$. -/
theorem triAdaptedBubble_residualFree_iff {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (μ : Fin 3 → ℝ) :
    (∀ (d : Fin 3 → ℝ) (z : ℝ × ℝ), z ∈ triSet V →
      ∑ i : Fin 3, d i * (μ i - 1) * c ^ 2 * triBarycentric V i z = 0) ↔
      ∀ i : Fin 3, μ i = 1 := by
  constructor
  · intro hres j
    have h0 := hres (fun i ↦ if i = j then 1 else 0) (V j) (vertex_mem_triSet V j)
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)] at h0
    simp only [↓reduceIte, one_mul, triBarycentric_vertex hV j j, mul_one, mul_eq_zero] at h0
    exact h0.elim sub_eq_zero.mp fun hc2 ↦ absurd (sq_eq_zero_iff.mp hc2) hc
  · intro hμ d z _
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hμ i]; ring

/-- Pseudo-adaptive bubble height scaling at the isotropic low-frequency parameter $\mu = 27/5$
($5.4$): multiplying `pseudoBubbleAlpha2 c h` by $27/5$ yields
$\frac{(54/5) c^2 h^2}{3(72 - c^2 h^2)}$. -/
theorem pseudoBubbleAlpha2_mul_isotropic_mu (c h : ℝ) :
    (27 / 5 : ℝ) * pseudoBubbleAlpha2 c h =
      (54 / 5 : ℝ) * c ^ 2 * h ^ 2 / (3 * (72 - c ^ 2 * h ^ 2)) := by
  rw [pseudoBubbleAlpha2_def]; ring

/-- Median length $m = \frac{\sqrt{3}}{2} h$ of an equilateral triangle of side length $h$. -/
noncomputable def equilateralMedian (h : ℝ) : ℝ := Real.sqrt 3 / 2 * h

@[simp, grind =]
theorem equilateralMedian_def (h : ℝ) : equilateralMedian h = Real.sqrt 3 / 2 * h := by rfl

/-- On any equilateral triangle `V` of side length `h`, the squared Euclidean distance from vertex
`V i` to the midpoint of the opposite edge equals `(equilateralMedian h) ^ 2`. -/
theorem isEquilateralTri_dist_midpoint_sq {V : Fin 3 → ℝ × ℝ} {h : ℝ}
    (hV : IsEquilateralTri V h) (i : Fin 3) :
    let m := (1 / 2 : ℝ) • V (i + 1) + (1 / 2 : ℝ) • V (i + 2)
    ((V i).1 - m.1) ^ 2 + ((V i).2 - m.2) ^ 2 = (equilateralMedian h) ^ 2 := by
  dsimp only
  rcases (isEquilateralTri_def V h).mp hV with ⟨_, hedge⟩
  have he01 := hedge i (i + 1) (by fin_cases i <;> decide)
  have he02 := hedge i (i + 2) (by fin_cases i <;> decide)
  have he12 := hedge (i + 1) (i + 2) (by fin_cases i <;> decide)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [equilateralMedian_def]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (1 / 2) * he01 + (1 / 2) * he02 - (1 / 4) * he12 - (h ^ 2 / 4) * hsq3

/-- On any equilateral triangle `V` of side length `h`, the Euclidean distance from vertex `V i` to
the midpoint of the opposite edge equals `equilateralMedian h`. -/
theorem isEquilateralTri_euclideanDist_midpoint {V : Fin 3 → ℝ × ℝ} {h : ℝ}
    (hV : IsEquilateralTri V h) (i : Fin 3) :
    let m := (1 / 2 : ℝ) • V (i + 1) + (1 / 2 : ℝ) • V (i + 2)
    Real.sqrt (((V i).1 - m.1) ^ 2 + ((V i).2 - m.2) ^ 2) = equilateralMedian h := by
  dsimp only
  rw [isEquilateralTri_dist_midpoint_sq hV i]
  have hh : 0 < h := ((isEquilateralTri_def V h).mp hV).1
  exact Real.sqrt_sq (by rw [equilateralMedian_def]; positivity)

/-- Isotropic scaled median bound: whenever $c \cdot \mathrm{equilateralMedian}(h) \le 57/100$, one
has $c h < 66/100$. -/
theorem mul_lt_of_mul_equilateralMedian_le {c h : ℝ}
    (hcm : c * equilateralMedian h ≤ 57 / 100) : c * h < 66 / 100 := by
  rw [equilateralMedian_def] at hcm
  have hrt3_gt : (114 / 66 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  by_cases hch : c * h ≤ 0
  · linarith
  · push Not at hch; nlinarith

/-- In the physical regime $c > 0$ and $h > 0$, the scaled median condition
$c \cdot \mathrm{equilateralMedian}(h) \le 57/100$ implies $0 < c h < 66/100$. -/
theorem pos_and_mul_lt_of_mul_equilateralMedian_le {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hcm : c * equilateralMedian h ≤ 57 / 100) : 0 < c * h ∧ c * h < 66 / 100 :=
  ⟨mul_pos hc hh, mul_lt_of_mul_equilateralMedian_le hcm⟩

/-- Strict interior barycentric lattice indices `(i, j)` of a uniform sub-triangulation with `Ns`
nodes along each edge of a triangular element (`i, j ≥ 1` and `i + j + 1 < Ns`). -/
def triInteriorGrid (Ns : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioo 0 Ns ×ˢ Finset.Ioo 0 Ns).filter fun p ↦ p.1 + p.2 + 1 < Ns

theorem triInteriorGrid_def (Ns : ℕ) :
    triInteriorGrid Ns =
      (Finset.Ioo 0 Ns ×ˢ Finset.Ioo 0 Ns).filter fun p ↦ p.1 + p.2 + 1 < Ns := by rfl

@[simp, grind =]
theorem mem_triInteriorGrid {Ns : ℕ} {p : ℕ × ℕ} :
    p ∈ triInteriorGrid Ns ↔
      (0 < p.1 ∧ p.1 < Ns) ∧ (0 < p.2 ∧ p.2 < Ns) ∧ p.1 + p.2 + 1 < Ns := by
  simp [triInteriorGrid, and_assoc]

private theorem card_triInteriorGrid_add_three (m : ℕ) :
    (triInteriorGrid (m + 3)).card = (m + 1) * m / 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hpart : triInteriorGrid (m + 4) =
        triInteriorGrid (m + 3) ∪ (Finset.Ioo 0 (m + 2)).image (fun i ↦ (i, m + 2 - i)) := by
      ext ⟨i, j⟩
      simp only [mem_triInteriorGrid, Finset.mem_union, Finset.mem_image, Finset.mem_Ioo,
        Prod.mk.injEq]
      exact ⟨fun ⟨⟨hi0, _⟩, ⟨hj0, _⟩, hij⟩ ↦
        if hlt : i + j + 1 < m + 3 then Or.inl ⟨⟨hi0, by omega⟩, ⟨hj0, by omega⟩, hlt⟩
        else Or.inr ⟨i, ⟨hi0, by omega⟩, rfl, by omega⟩,
        fun h ↦ h.elim
          (fun ⟨⟨hi0, _⟩, ⟨hj0, _⟩, hij⟩ ↦ ⟨⟨hi0, by omega⟩, ⟨hj0, by omega⟩, by omega⟩)
          fun ⟨k, ⟨hk0, hkm⟩, hk1, hk2⟩ ↦ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩⟩
    have hdisj : Disjoint (triInteriorGrid (m + 3))
        ((Finset.Ioo 0 (m + 2)).image (fun i ↦ (i, m + 2 - i))) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      rw [mem_triInteriorGrid] at h1
      rcases Finset.mem_image.mp h2 with ⟨k, hk, hpair⟩
      rw [Finset.mem_Ioo] at hk; rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; omega
    have hinj : Function.Injective (fun i : ℕ ↦ (i, m + 2 - i)) := fun _ _ h ↦ (Prod.mk.inj h).1
    rw [hpart, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injective _ hinj,
      Nat.card_Ioo]
    rcases (Nat.even_or_odd m).elim
      (fun ⟨k, hk⟩ ↦ (⟨(2 * k + 1) * k, by subst hk; ring⟩ : 2 ∣ (m + 1) * m))
      (fun ⟨k, hk⟩ ↦ ⟨(k + 1) * (2 * k + 1), by subst hk; ring⟩) with ⟨q, hq⟩
    have hnext : (m + 1 + 1) * (m + 1) = 2 * (q + (m + 1)) := by linear_combination hq
    rw [hq, hnext, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]; omega

/-- Exact interior degree-of-freedom count `(Ns - 2) * (Ns - 3) / 2` of a uniform sub-triangulation
with `Ns ≥ 3` nodes on each edge of a triangular element. -/
theorem card_triInteriorGrid {Ns : ℕ} (hNs : 3 ≤ Ns) :
    (triInteriorGrid Ns).card = (Ns - 2) * (Ns - 3) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hNs
  simpa using card_triInteriorGrid_add_three m

@[simp, grind =]
theorem card_triInteriorGrid_ten : (triInteriorGrid 10).card = 28 := by
  rw [card_triInteriorGrid (by omega)]

@[simp, grind =]
theorem card_triInteriorGrid_fifteen : (triInteriorGrid 15).card = 78 := by
  rw [card_triInteriorGrid (by omega)]

/-- Every lattice index `(i, j) ∈ triInteriorGrid Ns` maps via `triMap V` at step `1 / (Ns - 1)`
into the strict topological interior `interior (triSet V)` of any non-degenerate triangle `V`. -/
theorem triMap_mem_interior_triSet_of_mem_triInteriorGrid {V : Fin 3 → ℝ × ℝ}
    (hV : triSignedArea V ≠ 0) {Ns : ℕ} {p : ℕ × ℕ} (hp : p ∈ triInteriorGrid Ns) :
    triMap V ((p.1 : ℝ) / ((Ns - 1 : ℕ) : ℝ), (p.2 : ℝ) / ((Ns - 1 : ℕ) : ℝ)) ∈
      interior (triSet V) := by
  rw [mem_triInteriorGrid] at hp
  rcases hp with ⟨⟨hp1_pos, _⟩, ⟨hp2_pos, _⟩, hp_sum⟩
  have hden_pos : (0 : ℝ) < ((Ns - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_lt : (p.1 : ℝ) + (p.2 : ℝ) < ((Ns - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : p.1 + p.2 < Ns - 1)
  rw [mem_interior_triSet_iff_triBarycentric_pos hV]
  intro k; fin_cases k
  · simp only [Fin.zero_eta, triBarycentric_triMap_zero hV]
    have hdiv_lt := (div_lt_one hden_pos).mpr hsum_lt
    rw [add_div] at hdiv_lt; linarith
  · simp only [Fin.mk_one, triBarycentric_triMap_one hV]
    exact div_pos (Nat.cast_pos.mpr hp1_pos) hden_pos
  · simp only [Fin.reduceFinMk, triBarycentric_triMap_two hV]
    exact div_pos (Nat.cast_pos.mpr hp2_pos) hden_pos

/-- Affine linear interpolation between `(x₀, y₀)` and `(x₁, y₁)` used to evaluate adapted-bubble
weights between consecutive table entries. -/
noncomputable def linearInterp (x₀ x₁ y₀ y₁ x : ℝ) : ℝ :=
  y₀ + (y₁ - y₀) * ((x - x₀) / (x₁ - x₀))

theorem linearInterp_def (x₀ x₁ y₀ y₁ x : ℝ) :
    linearInterp x₀ x₁ y₀ y₁ x = y₀ + (y₁ - y₀) * ((x - x₀) / (x₁ - x₀)) := by rfl

@[simp, grind =]
theorem linearInterp_left (x₀ x₁ y₀ y₁ : ℝ) : linearInterp x₀ x₁ y₀ y₁ x₀ = y₀ := by
  simp [linearInterp]

theorem linearInterp_right {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁) (y₀ y₁ : ℝ) :
    linearInterp x₀ x₁ y₀ y₁ x₁ = y₁ := by
  rw [linearInterp_def, div_self (sub_ne_zero.mpr hne.symm)]; ring

/-- Linear interpolation preserves monotonicity when $x_0 < x_1$ and $y_0 \le y_1$. -/
theorem linearInterp_mono {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ ≤ y₁) :
    Monotone (linearInterp x₀ x₁ y₀ y₁) := fun a b hab ↦ by
  rw [linearInterp_def, linearInterp_def]
  have hdx : 0 < x₁ - x₀ := sub_pos.mpr hx
  have hdy : 0 ≤ y₁ - y₀ := sub_nonneg.mpr hy
  have hfrac := div_le_div_of_nonneg_right (by linarith : a - x₀ ≤ b - x₀) hdx.le
  nlinarith

/-- Convexity enclosure of `linearInterp` on `[x₀, x₁]` for $x_0 < x_1$. -/
theorem linearInterp_mem_Icc_min_max {x₀ x₁ : ℝ} (hx : x₀ < x₁) (y₀ y₁ : ℝ) {x : ℝ}
    (hmem : x ∈ Set.Icc x₀ x₁) :
    min y₀ y₁ ≤ linearInterp x₀ x₁ y₀ y₁ x ∧ linearInterp x₀ x₁ y₀ y₁ x ≤ max y₀ y₁ := by
  rcases hmem with ⟨hx0, hx1⟩
  have hdx : 0 < x₁ - x₀ := sub_pos.mpr hx
  set θ := (x - x₀) / (x₁ - x₀)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx0) hdx.le
  have hθ1 : θ ≤ 1 := (div_le_one hdx).mpr (by linarith)
  rw [show linearInterp x₀ x₁ y₀ y₁ x = (1 - θ) * y₀ + θ * y₁ by rw [linearInterp_def]; ring]
  exact ⟨by nlinarith [min_le_left y₀ y₁, min_le_right y₀ y₁],
    by nlinarith [le_max_left y₀ y₁, le_max_right y₀ y₁]⟩

/-! ### 2. Mixed Dirichlet–Neumann & Complex Impedance Robin Benchmarks -/

/-- Axial plane-wave solution $u(x, y) = \sin(c x)$ of the two-dimensional mixed Dirichlet–Neumann
Helmholtz benchmark problems. -/
noncomputable def axialPlaneWave2D (c : ℝ) (z : ℝ × ℝ) : ℝ := Real.sin (c * z.1)

@[simp, grind =]
theorem axialPlaneWave2D_def (c : ℝ) (z : ℝ × ℝ) : axialPlaneWave2D c z = Real.sin (c * z.1) := by
  rfl

theorem planeWave2DCosSin_zero_eq_axialPlaneWave2D (c : ℝ) (z : ℝ × ℝ) :
    planeWave2DCosSin c 0 z = axialPlaneWave2D c z := by simp

theorem contDiff_axialPlaneWave2D (c : ℝ) : ContDiff ℝ ⊤ (axialPlaneWave2D c) := by
  unfold axialPlaneWave2D; fun_prop

/-- `axialPlaneWave2D c` solves the homogeneous 2D Helmholtz equation $-\Delta u - c^2 u = 0$
everywhere on $\mathbb{R} \times \mathbb{R}$. -/
@[grind =]
theorem helmholtzOp2D_axialPlaneWave2D (c : ℝ) (z : ℝ × ℝ) :
    helmholtzOp2D c (axialPlaneWave2D c) z = 0 := by
  rw [show axialPlaneWave2D c = planeWave2DCosSin c 0 from
    funext fun w ↦ (planeWave2DCosSin_zero_eq_axialPlaneWave2D c w).symm,
    helmholtzOp2D_planeWave2DCosSin]

/-- Explicit spatial gradient $(c \cos(c x), 0)$ of `axialPlaneWave2D c`. -/
theorem grad2D_axialPlaneWave2D (c : ℝ) (z : ℝ × ℝ) :
    grad2D (axialPlaneWave2D c) z = (c * Real.cos (c * z.1), 0) := by
  rw [grad2D_def, partialDeriv2D_one_zero, partialDeriv2D_zero_one]
  have hx : HasDerivAt (fun x : ℝ ↦ Real.sin (c * x)) (Real.cos (c * z.1) * c) z.1 := by
    have hin : HasDerivAt (fun x : ℝ ↦ c * x) c z.1 := by
      simpa using (hasDerivAt_id z.1).const_mul c
    exact hin.sin
  ext
  · simp only [axialPlaneWave2D_def, hx.deriv]; ring
  · simp [axialPlaneWave2D_def]

/-- `axialPlaneWave2D c` satisfies the homogeneous Neumann boundary condition
$\nabla u(z) \cdot (0, n_y) = 0$ along any horizontal boundary segment. -/
@[grind =]
theorem dot2D_grad2D_axialPlaneWave2D_horizontal (c ny : ℝ) (z : ℝ × ℝ) :
    dot2D (grad2D (axialPlaneWave2D c) z) (0, ny) = 0 := by
  rw [grad2D_axialPlaneWave2D, dot2D_apply]; ring

/-- Mixed partial derivative $\partial_x^p \partial_y^q u(z)$ of a complex-valued field
$u : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$, defined via iterated one-dimensional real
derivatives `iteratedDeriv`. -/
noncomputable def partialDeriv2DComplex (p q : ℕ) (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  iteratedDeriv p (fun x ↦ iteratedDeriv q (fun y ↦ u (x, y)) z.2) z.1

theorem partialDeriv2DComplex_def (p q : ℕ) (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    partialDeriv2DComplex p q u z =
      iteratedDeriv p (fun x ↦ iteratedDeriv q (fun y ↦ u (x, y)) z.2) z.1 := by rfl

@[simp, grind =]
theorem partialDeriv2DComplex_zero_zero (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    partialDeriv2DComplex 0 0 u z = u z := by simp [partialDeriv2DComplex]

@[simp, grind =]
theorem partialDeriv2DComplex_one_zero (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    partialDeriv2DComplex 1 0 u z = deriv (fun x ↦ u (x, z.2)) z.1 := by
  simp [partialDeriv2DComplex]

@[simp, grind =]
theorem partialDeriv2DComplex_zero_one (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    partialDeriv2DComplex 0 1 u z = deriv (fun y ↦ u (z.1, y)) z.2 := by
  simp [partialDeriv2DComplex]

theorem partialDeriv2DComplex_two_zero (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    partialDeriv2DComplex 2 0 u z = deriv (fun x ↦ deriv (fun s ↦ u (s, z.2)) x) z.1 := by
  rw [partialDeriv2DComplex_def, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]; simp

theorem partialDeriv2DComplex_zero_two (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    partialDeriv2DComplex 0 2 u z = deriv (fun y ↦ deriv (fun t ↦ u (z.1, t)) y) z.2 := by
  rw [partialDeriv2DComplex_def, iteratedDeriv_zero, show (2 : ℕ) = 1 + 1 from rfl,
    iteratedDeriv_succ]; simp

/-- Complex spatial gradient $(\partial_x u(z), \partial_y u(z))$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def grad2DComplex (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ × ℂ :=
  (partialDeriv2DComplex 1 0 u z, partialDeriv2DComplex 0 1 u z)

theorem grad2DComplex_def (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    grad2DComplex u z = (partialDeriv2DComplex 1 0 u z, partialDeriv2DComplex 0 1 u z) := by rfl

/-- Complex two-dimensional Laplacian $\partial_x^2 u(z) + \partial_y^2 u(z)$. -/
noncomputable def laplacian2DComplex (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  partialDeriv2DComplex 2 0 u z + partialDeriv2DComplex 0 2 u z

@[simp, grind =]
theorem laplacian2DComplex_def (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    laplacian2DComplex u z =
      partialDeriv2DComplex 2 0 u z + partialDeriv2DComplex 0 2 u z := by rfl

/-- Complex two-dimensional Helmholtz differential operator $-\Delta u(z) - c^2 u(z)$. -/
noncomputable def helmholtzOp2DComplex (c : ℝ) (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  -laplacian2DComplex u z - (c : ℂ) ^ 2 * u z

@[simp, grind =]
theorem helmholtzOp2DComplex_def (c : ℝ) (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    helmholtzOp2DComplex c u z = -laplacian2DComplex u z - (c : ℂ) ^ 2 * u z := by rfl

theorem helmholtzOp2DComplex_add (c : ℝ) {u v : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (z : ℝ × ℝ) :
    helmholtzOp2DComplex c (fun w ↦ u w + v w) z =
      helmholtzOp2DComplex c u z + helmholtzOp2DComplex c v z := by
  have hux : ContDiffAt ℝ 2 (fun x ↦ u (x, z.2)) z.1 :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hvx : ContDiffAt ℝ 2 (fun x ↦ v (x, z.2)) z.1 :=
    (hv.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have huy : ContDiffAt ℝ 2 (fun y ↦ u (z.1, y)) z.2 :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hvy : ContDiffAt ℝ 2 (fun y ↦ v (z.1, y)) z.2 :=
    (hv.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  simp only [helmholtzOp2DComplex_def, laplacian2DComplex_def, partialDeriv2DComplex_def,
    iteratedDeriv_zero]
  rw [iteratedDeriv_fun_add hux hvx, iteratedDeriv_fun_add huy hvy]; ring

theorem helmholtzOp2DComplex_const_mul (c : ℝ) (A : ℂ) (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    helmholtzOp2DComplex c (fun w ↦ A * u w) z = A * helmholtzOp2DComplex c u z := by
  simp only [helmholtzOp2DComplex_def, laplacian2DComplex_def, partialDeriv2DComplex_def,
    iteratedDeriv_const_mul_field]; ring

/-- Weak variational identity for the complex 2D Helmholtz problem on $[a_x, b_x] \times [a_y, b_y]$
with Dirichlet test vanishing on $x = a_x$, $y = a_y$, $y = b_y$ and outgoing impedance Robin
boundary condition $\partial_x u(b_x, y) = i u(b_x, y)$ on the right boundary $x = b_x$. -/
theorem robin_helmholtz2DComplex_variational_eq {ax bx ay by' : ℝ} (hx : ax < bx) (hy : ay < by')
    (c : ℝ) {u v f : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hpde : ∀ x ∈ Set.Icc ax bx, ∀ y ∈ Set.Icc ay by', helmholtzOp2DComplex c u (x, y) = f (x, y))
    (hv_left : ∀ y ∈ Set.Icc ay by', v (ax, y) = 0)
    (hv_bot : ∀ x ∈ Set.Icc ax bx, v (x, ay) = 0)
    (hv_top : ∀ x ∈ Set.Icc ax bx, v (x, by') = 0)
    (hu_robin : ∀ y ∈ Set.Icc ay by', deriv (fun x ↦ u (x, y)) bx = Complex.I * u (bx, y)) :
    (∫ x in ax..bx, ∫ y in ay..by',
      (deriv (fun s ↦ u (s, y)) x * star (deriv (fun s ↦ v (s, y)) x) +
        deriv (fun t ↦ u (x, t)) y * star (deriv (fun t ↦ v (x, t)) y) -
        (c : ℂ) ^ 2 * u (x, y) * star (v (x, y)))) -
      Complex.I * (∫ y in ay..by', u (bx, y) * star (v (bx, y))) =
      ∫ x in ax..bx, ∫ y in ay..by', f (x, y) * star (v (x, y)) := by
  set ux : ℝ × ℝ → ℂ := fun z ↦ deriv (fun s ↦ u (s, z.2)) z.1
  set uy : ℝ × ℝ → ℂ := fun z ↦ deriv (fun t ↦ u (z.1, t)) z.2
  set vx : ℝ × ℝ → ℂ := fun z ↦ deriv (fun s ↦ v (s, z.2)) z.1
  set vy : ℝ × ℝ → ℂ := fun z ↦ deriv (fun t ↦ v (z.1, t)) z.2
  set uxx : ℝ × ℝ → ℂ := fun z ↦ deriv (fun s ↦ ux (s, z.2)) z.1
  set uyy : ℝ × ℝ → ℂ := fun z ↦ deriv (fun t ↦ uy (z.1, t)) z.2
  have hux_cd : ContDiff ℝ 1 ux := contDiff_slice_deriv_fst hu (by norm_num)
  have huy_cd : ContDiff ℝ 1 uy := contDiff_slice_deriv_snd hu (by norm_num)
  have hvx_cont := continuous_slice_deriv_fst hv
  have hvy_cont := continuous_slice_deriv_snd hv
  have huxx_cont := continuous_slice_deriv_fst hux_cd
  have huyy_cont := continuous_slice_deriv_snd huy_cd
  have hux_diff := hux_cd.differentiable one_ne_zero
  have huy_diff := huy_cd.differentiable one_ne_zero
  have hv_diff := hv.differentiable one_ne_zero
  have hintY {G : ℝ × ℝ → ℂ} (hG : Continuous G) (x : ℝ) :
      IntervalIntegrable (fun y ↦ G (x, y)) volume ay by' :=
    (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ay by'
  have hintX {G : ℝ × ℝ → ℂ} (hG : Continuous G) (y : ℝ) :
      IntervalIntegrable (fun x ↦ G (x, y)) volume ax bx :=
    (hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable ax bx
  have hint_prod {G : ℝ × ℝ → ℂ} (hG : Continuous G) :
      IntegrableOn (Function.uncurry fun x y ↦ G (x, y))
        (Set.uIoc ax bx ×ˢ Set.uIoc ay by') volume :=
    (hG.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hcont_intY {G : ℝ × ℝ → ℂ} (hG : Continuous G) :
      IntervalIntegrable (fun x : ℝ ↦ ∫ y in ay..by', G (x, y)) volume ax bx :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y ↦ G (x, y)) hG ay by').intervalIntegrable ax bx
  have hibp_y : ∀ x ∈ Set.Icc ax bx, ∫ y in ay..by', uy (x, y) * star (vy (x, y)) =
      -(∫ y in ay..by', uyy (x, y) * star (v (x, y))) := fun x hx_mem ↦ by
    have hd1 : ∀ y ∈ [[ay, by']], HasDerivAt (fun t ↦ uy (x, t)) (uyy (x, y)) y := fun y _ ↦ by
      have h := hasDerivAt_slice_snd (huy_diff (x, y))
      rwa [← deriv_slice_snd_eq_fderiv huy_diff (x, y)] at h
    have hd2 : ∀ y ∈ [[ay, by']], HasDerivAt (fun t ↦ star (v (x, t))) (star (vy (x, y))) y :=
      fun y _ ↦ by
        have h := hasDerivAt_slice_snd (hv_diff (x, y))
        rw [← deriv_slice_snd_eq_fderiv hv_diff (x, y)] at h; exact h.star
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hd1 hd2
      (hintY huyy_cont x) (hintY (continuous_star.comp hvy_cont) x),
      hv_top x hx_mem, hv_bot x hx_mem]; simp
  have hibp_x : ∀ y ∈ Set.Icc ay by', ∫ x in ax..bx, ux (x, y) * star (vx (x, y)) =
      Complex.I * (u (bx, y) * star (v (bx, y))) -
        ∫ x in ax..bx, uxx (x, y) * star (v (x, y)) := fun y hy_mem ↦ by
    have hd1 : ∀ x ∈ [[ax, bx]], HasDerivAt (fun s ↦ ux (s, y)) (uxx (x, y)) x := fun x _ ↦ by
      have h := hasDerivAt_slice_fst (hux_diff (x, y))
      rwa [← deriv_slice_fst_eq_fderiv hux_diff (x, y)] at h
    have hd2 : ∀ x ∈ [[ax, bx]], HasDerivAt (fun s ↦ star (v (s, y))) (star (vx (x, y))) x :=
      fun x _ ↦ by
        have h := hasDerivAt_slice_fst (hv_diff (x, y))
        rw [← deriv_slice_fst_eq_fderiv hv_diff (x, y)] at h; exact h.star
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hd1 hd2
      (hintX huxx_cont y) (hintX (continuous_star.comp hvx_cont) y), hv_left y hy_mem,
      show ux (bx, y) = deriv (fun s ↦ u (s, y)) bx from rfl, hu_robin y hy_mem]
    simp [mul_assoc]
  have hA_cont : Continuous (fun z ↦ ux z * star (vx z)) :=
    hux_cd.continuous.mul (continuous_star.comp hvx_cont)
  have hB_cont : Continuous (fun z ↦ uy z * star (vy z)) :=
    huy_cd.continuous.mul (continuous_star.comp hvy_cont)
  have hC_cont : Continuous (fun z ↦ (c : ℂ) ^ 2 * u z * star (v z)) :=
    (continuous_const.mul hu.continuous).mul (continuous_star.comp hv.continuous)
  have hXX_cont : Continuous (fun z ↦ uxx z * star (v z)) :=
    huxx_cont.mul (continuous_star.comp hv.continuous)
  have hYY_cont : Continuous (fun z ↦ uyy z * star (v z)) :=
    huyy_cont.mul (continuous_star.comp hv.continuous)
  have hsplit_inner : ∀ x : ℝ,
      ∫ y in ay..by', (ux (x, y) * star (vx (x, y)) + uy (x, y) * star (vy (x, y)) -
          (c : ℂ) ^ 2 * u (x, y) * star (v (x, y))) =
      (∫ y in ay..by', ux (x, y) * star (vx (x, y))) +
        (∫ y in ay..by', uy (x, y) * star (vy (x, y))) -
        (∫ y in ay..by', (c : ℂ) ^ 2 * u (x, y) * star (v (x, y))) := fun x ↦ by
    rw [intervalIntegral.integral_sub ((hintY hA_cont x).add (hintY hB_cont x)) (hintY hC_cont x),
      intervalIntegral.integral_add (hintY hA_cont x) (hintY hB_cont x)]
  change (∫ x in ax..bx, ∫ y in ay..by',
      (ux (x, y) * star (vx (x, y)) + uy (x, y) * star (vy (x, y)) -
        (c : ℂ) ^ 2 * u (x, y) * star (v (x, y)))) -
      Complex.I * (∫ y in ay..by', u (bx, y) * star (v (bx, y))) = _
  simp_rw [hsplit_inner]
  rw [intervalIntegral.integral_sub ((hcont_intY hA_cont).add (hcont_intY hB_cont))
    (hcont_intY hC_cont), intervalIntegral.integral_add (hcont_intY hA_cont) (hcont_intY hB_cont),
    intervalIntegral_intervalIntegral_swap (hint_prod hA_cont)]
  have hx_eval : (∫ y in ay..by', ∫ x in ax..bx, ux (x, y) * star (vx (x, y))) =
      Complex.I * (∫ y in ay..by', u (bx, y) * star (v (bx, y))) -
        ∫ x in ax..bx, ∫ y in ay..by', uxx (x, y) * star (v (x, y)) := by
    have hcongr := intervalIntegral.integral_congr (μ := volume) (a := ay) (b := by')
      fun y hy_u ↦ hibp_x y (Set.uIcc_of_le hy.le ▸ hy_u)
    have hi_rob : IntervalIntegrable (fun y ↦ Complex.I * (u (bx, y) * star (v (bx, y))))
        volume ay by' :=
      hintY (continuous_const.mul (hu.continuous.mul (continuous_star.comp hv.continuous))) bx
    have hi_intX : IntervalIntegrable (fun y ↦ ∫ x in ax..bx, uxx (x, y) * star (v (x, y)))
        volume ay by' :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y x ↦ uxx (x, y) * star (v (x, y)))
        (hXX_cont.comp (continuous_snd.prodMk continuous_fst)) ax bx).intervalIntegrable ay by'
    rw [hcongr, intervalIntegral.integral_sub hi_rob hi_intX, intervalIntegral.integral_const_mul,
      (intervalIntegral_intervalIntegral_swap (hint_prod hXX_cont)).symm]
  have hy_eval : (∫ x in ax..bx, ∫ y in ay..by', uy (x, y) * star (vy (x, y))) =
      -(∫ x in ax..bx, ∫ y in ay..by', uyy (x, y) * star (v (x, y))) := by
    rw [intervalIntegral.integral_congr fun x hx_u ↦ hibp_y x (Set.uIcc_of_le hx.le ▸ hx_u),
      intervalIntegral.integral_neg]
  rw [hx_eval, hy_eval]
  have halg : ∀ I₀ X Y C : ℂ, I₀ - X + -Y - C - I₀ = -(X + Y + C) := fun _ _ _ _ ↦ by ring
  rw [halg, ← intervalIntegral.integral_add (hcont_intY hXX_cont) (hcont_intY hYY_cont),
    ← intervalIntegral.integral_add ((hcont_intY hXX_cont).add (hcont_intY hYY_cont))
      (hcont_intY hC_cont), ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx_u ↦ ?_
  rw [Set.uIcc_of_le hx.le] at hx_u
  rw [← intervalIntegral.integral_add (hintY hXX_cont x) (hintY hYY_cont x),
    ← intervalIntegral.integral_add ((hintY hXX_cont x).add (hintY hYY_cont x)) (hintY hC_cont x),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y hy_u ↦ ?_
  rw [Set.uIcc_of_le hy.le] at hy_u
  rw [← hpde x hx_u y hy_u, helmholtzOp2DComplex_def, laplacian2DComplex_def,
    partialDeriv2DComplex_two_zero, partialDeriv2DComplex_zero_two]
  dsimp only [uxx, uyy, ux, uy]; ring

/-- Outgoing complex exponential plane wave $u(x, y) = \exp(i c x)$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def complexOutgoingWave2D (c : ℝ) (z : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (c : ℂ) * (z.1 : ℂ))

@[simp, grind =]
theorem complexOutgoingWave2D_def (c : ℝ) (z : ℝ × ℝ) :
    complexOutgoingWave2D c z = Complex.exp (Complex.I * (c : ℂ) * (z.1 : ℂ)) := by rfl

theorem contDiff_complexOutgoingWave2D (c : ℝ) : ContDiff ℝ ⊤ (complexOutgoingWave2D c) := by
  unfold complexOutgoingWave2D
  exact Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))

/-- First horizontal derivative $\partial_x \exp(i c x) = i c \exp(i c x)$. -/
theorem deriv_complexOutgoingWave2D_fst (c : ℝ) (x y : ℝ) :
    deriv (fun s ↦ complexOutgoingWave2D c (s, y)) x =
      Complex.I * (c : ℂ) * complexOutgoingWave2D c (x, y) := by
  have hin : HasDerivAt (fun s : ℝ ↦ Complex.I * (c : ℂ) * (s : ℂ))
      (Complex.I * (c : ℂ) * (1 : ℂ)) x :=
    (hasDerivAt_id x).ofReal_comp.const_mul (Complex.I * (c : ℂ))
  change deriv (fun s : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (s : ℂ))) x = _
  rw [hin.cexp.deriv, complexOutgoingWave2D_def]; ring

/-- At unit wave number $c = 1$, `complexOutgoingWave2D 1` satisfies the outgoing impedance Robin
condition $\partial_x u = i u$ everywhere. -/
theorem deriv_complexOutgoingWave2D_one_fst (x y : ℝ) :
    deriv (fun s ↦ complexOutgoingWave2D 1 (s, y)) x =
      Complex.I * complexOutgoingWave2D 1 (x, y) := by
  rw [deriv_complexOutgoingWave2D_fst]; simp

/-- `complexOutgoingWave2D c` solves the homogeneous complex 2D Helmholtz equation
$-\Delta u - c^2 u = 0$ everywhere on $\mathbb{R} \times \mathbb{R}$. -/
@[grind =]
theorem helmholtzOp2DComplex_complexOutgoingWave2D (c : ℝ) (z : ℝ × ℝ) :
    helmholtzOp2DComplex c (complexOutgoingWave2D c) z = 0 := by
  rw [helmholtzOp2DComplex_def, laplacian2DComplex_def, partialDeriv2DComplex_two_zero,
    partialDeriv2DComplex_zero_two]
  have hx1 : (fun x ↦ deriv (fun s ↦ complexOutgoingWave2D c (s, z.2)) x) =
      fun x ↦ (Complex.I * (c : ℂ)) * complexOutgoingWave2D c (x, z.2) :=
    funext fun x ↦ deriv_complexOutgoingWave2D_fst c x z.2
  have hy1 : (fun y ↦ deriv (fun t ↦ complexOutgoingWave2D c (z.1, t)) y) = fun _ ↦ 0 := by
    ext y; simp [complexOutgoingWave2D_def]
  rw [hx1, hy1, deriv_const_mul_field, deriv_complexOutgoingWave2D_fst, deriv_const]
  linear_combination -(c : ℂ) ^ 2 * complexOutgoingWave2D c z * Complex.I_sq

/-- Particular solution $u_p(x, y) = \frac{\sin x}{1 - c^2}$ of the inhomogeneous 2D Helmholtz
equation $-\Delta u - c^2 u = \sin x$ for $c^2 \neq 1$. -/
noncomputable def robinSinSourceParticular (c : ℝ) (z : ℝ × ℝ) : ℂ :=
  ((Real.sin z.1 / (1 - c ^ 2) : ℝ) : ℂ)

@[simp, grind =]
theorem robinSinSourceParticular_def (c : ℝ) (z : ℝ × ℝ) :
    robinSinSourceParticular c z = ((Real.sin z.1 / (1 - c ^ 2) : ℝ) : ℂ) := by rfl

theorem contDiff_robinSinSourceParticular (c : ℝ) :
    ContDiff ℝ ⊤ (robinSinSourceParticular c) := by
  unfold robinSinSourceParticular
  exact Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ fun z : ℝ × ℝ ↦
    Real.sin z.1 / (1 - c ^ 2))

theorem deriv_robinSinSourceParticular_fst (c : ℝ) (x y : ℝ) :
    deriv (fun s ↦ robinSinSourceParticular c (s, y)) x =
      ((Real.cos x / (1 - c ^ 2) : ℝ) : ℂ) :=
  ((Real.hasDerivAt_sin x).div_const (1 - c ^ 2)).ofReal_comp.deriv

/-- Whenever $c^2 \neq 1$, `robinSinSourceParticular c` satisfies
$-\Delta u_p - c^2 u_p = \sin(x)$ everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem helmholtzOp2DComplex_robinSinSourceParticular {c : ℝ} (hc : c ^ 2 ≠ 1) (z : ℝ × ℝ) :
    helmholtzOp2DComplex c (robinSinSourceParticular c) z = (Real.sin z.1 : ℂ) := by
  have hden : (1 : ℂ) - (c : ℂ) ^ 2 ≠ 0 := fun h0 ↦ by
    have h0' : ((1 - c ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h0
    exact hc (by linarith [Complex.ofReal_eq_zero.mp h0'])
  rw [helmholtzOp2DComplex_def, laplacian2DComplex_def, partialDeriv2DComplex_two_zero,
    partialDeriv2DComplex_zero_two]
  have hx1 : (fun x ↦ deriv (fun s ↦ robinSinSourceParticular c (s, z.2)) x) =
      fun x ↦ ((Real.cos x / (1 - c ^ 2) : ℝ) : ℂ) :=
    funext fun x ↦ deriv_robinSinSourceParticular_fst c x z.2
  have hx2 : deriv (fun x : ℝ ↦ ((Real.cos x / (1 - c ^ 2) : ℝ) : ℂ)) z.1 =
      ((-Real.sin z.1 / (1 - c ^ 2) : ℝ) : ℂ) :=
    ((Real.hasDerivAt_cos z.1).div_const (1 - c ^ 2)).ofReal_comp.deriv
  have hy1 : (fun y ↦ deriv (fun t ↦ robinSinSourceParticular c (z.1, t)) y) = fun _ ↦ 0 := by
    ext y; simp [robinSinSourceParticular_def]
  rw [hx1, hx2, hy1, deriv_const, robinSinSourceParticular_def]
  push_cast; field_simp [hden]; ring

/-- Concrete specialization at the benchmark wave number $c = 20$ ($1 - 20^2 = -399 \neq 0$). -/
theorem helmholtzOp2DComplex_robinSinSourceParticular_twenty (z : ℝ × ℝ) :
    helmholtzOp2DComplex 20 (robinSinSourceParticular 20) z = (Real.sin z.1 : ℂ) :=
  helmholtzOp2DComplex_robinSinSourceParticular (by norm_num) z

/-- Joint intended-domain non-vacuity witness for `robin_helmholtz2DComplex_variational_eq` at the
benchmark wave number $c = 20$ on $[0, 1] \times [0, 1]$ with external source $f(x, y) = \sin x$:
there exist smooth complex fields $u, v$ with $v(1, 1/2) = 1 \neq 0$ jointly satisfying the PDE,
Dirichlet test boundary conditions on three sides, and outgoing Robin boundary condition
$\partial_x u(1, y) = i u(1, y)$ on $x = 1$. -/
theorem robin_benchmark_c20_nonvacuous :
    ∃ u v : ℝ × ℝ → ℂ,
      ContDiff ℝ 2 u ∧ ContDiff ℝ 1 v ∧ v (1, 1 / 2) ≠ 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        helmholtzOp2DComplex 20 u (x, y) = (Real.sin x : ℂ)) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, v (0, y) = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, v (x, 0) = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, v (x, 1) = 0) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) 1, deriv (fun x ↦ u (x, y)) 1 = Complex.I * u (1, y)) := by
  let A : ℂ := (((Real.cos 1 : ℂ) - Complex.I * (Real.sin 1 : ℂ)) / 399) /
    ((19 : ℂ) * Complex.I * Complex.exp (Complex.I * 20))
  let u : ℝ × ℝ → ℂ := fun z ↦ robinSinSourceParticular 20 z + A * complexOutgoingWave2D 20 z
  let v : ℝ × ℝ → ℂ := fun z ↦ ((z.1 * Real.sin (Real.pi * z.2) : ℝ) : ℂ)
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_robinSinSourceParticular 20).of_le le_top).add
      (contDiff_const.mul ((contDiff_complexOutgoingWave2D 20).of_le le_top))
  · exact (Complex.ofRealCLM.contDiff.of_le le_top).comp
      (by fun_prop : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ z.1 * Real.sin (Real.pi * z.2))
  · dsimp only [v]
    rw [one_mul, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
  · intro x _ y _; dsimp only [u]
    rw [helmholtzOp2DComplex_add 20 ((contDiff_robinSinSourceParticular 20).of_le le_top)
      (contDiff_const.mul ((contDiff_complexOutgoingWave2D 20).of_le le_top)),
      helmholtzOp2DComplex_robinSinSourceParticular_twenty,
      helmholtzOp2DComplex_const_mul, helmholtzOp2DComplex_complexOutgoingWave2D]; simp
  · intro y _; simp [v]
  · intro x _; simp [v]
  · intro x _; dsimp only [v]; rw [mul_one, Real.sin_pi, mul_zero, Complex.ofReal_zero]
  · intro y _
    have hd1 : HasDerivAt (fun x ↦ robinSinSourceParticular 20 (x, y))
        ((Real.cos 1 / (1 - 20 ^ 2) : ℝ) : ℂ) 1 :=
      ((Real.hasDerivAt_sin 1).div_const (1 - 20 ^ 2)).ofReal_comp
    have hd2 : HasDerivAt (fun x ↦ A * complexOutgoingWave2D 20 (x, y))
        (A * (Complex.I * (20 : ℂ) * complexOutgoingWave2D 20 (1, y))) 1 := by
      have hin : HasDerivAt (fun s : ℝ ↦ Complex.I * (20 : ℂ) * (s : ℂ))
          (Complex.I * (20 : ℂ) * (1 : ℂ)) 1 :=
        (hasDerivAt_id 1).ofReal_comp.const_mul (Complex.I * (20 : ℂ))
      have hexp : HasDerivAt (fun x ↦ complexOutgoingWave2D 20 (x, y))
          (Complex.I * (20 : ℂ) * complexOutgoingWave2D 20 (1, y)) 1 := by
        simpa [complexOutgoingWave2D_def, mul_comm, mul_left_comm] using hin.cexp
      exact hexp.const_mul A
    change deriv ((fun x ↦ robinSinSourceParticular 20 (x, y)) +
      fun x ↦ A * complexOutgoingWave2D 20 (x, y)) 1 = _
    rw [(hd1.add hd2).deriv]
    dsimp only [u, A]; rw [robinSinSourceParticular_def, complexOutgoingWave2D_def]
    have hden_ne : (19 : ℂ) * Complex.I * Complex.exp (Complex.I * 20) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.exp_ne_zero _)
    push_cast; norm_num; field_simp [hden_ne]; ring

/-! ### 3. Rectangular $\mathbb{Q}_1$ Adapted-Bubble Method & Static Condensation -/

/-- Closed axis-aligned rectangular element $[x_0, x_0 + h_x] \times [y_0, y_0 + h_y]$. -/
def rectSet (z₀ : ℝ × ℝ) (hx hy : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc z₀.1 (z₀.1 + hx) ×ˢ Set.Icc z₀.2 (z₀.2 + hy)

theorem rectSet_def (z₀ : ℝ × ℝ) (hx hy : ℝ) :
    rectSet z₀ hx hy = Set.Icc z₀.1 (z₀.1 + hx) ×ˢ Set.Icc z₀.2 (z₀.2 + hy) := by rfl

@[simp, grind =]
theorem mem_rectSet {z₀ : ℝ × ℝ} {hx hy : ℝ} {z : ℝ × ℝ} :
    z ∈ rectSet z₀ hx hy ↔
      (z₀.1 ≤ z.1 ∧ z.1 ≤ z₀.1 + hx) ∧ (z₀.2 ≤ z.2 ∧ z.2 ≤ z₀.2 + hy) := by rfl

theorem isCompact_rectSet (z₀ : ℝ × ℝ) (hx hy : ℝ) : IsCompact (rectSet z₀ hx hy) :=
  isCompact_Icc.prod isCompact_Icc

theorem isClosed_rectSet (z₀ : ℝ × ℝ) (hx hy : ℝ) : IsClosed (rectSet z₀ hx hy) :=
  isClosed_Icc.prod isClosed_Icc

theorem measurableSet_rectSet (z₀ : ℝ × ℝ) (hx hy : ℝ) : MeasurableSet (rectSet z₀ hx hy) :=
  (isClosed_rectSet z₀ hx hy).measurableSet

/-- Counterclockwise corner vertices of `rectSet z₀ hx hy`. -/
def rectCorner (z₀ : ℝ × ℝ) (hx hy : ℝ) : Fin 4 → ℝ × ℝ
  | ⟨0, _⟩ => z₀
  | ⟨1, _⟩ => (z₀.1 + hx, z₀.2)
  | ⟨2, _⟩ => (z₀.1 + hx, z₀.2 + hy)
  | ⟨3, _⟩ => (z₀.1, z₀.2 + hy)

theorem rectCorner_def (z₀ : ℝ × ℝ) (hx hy : ℝ) (i : Fin 4) :
    rectCorner z₀ hx hy i =
      match i with
      | ⟨0, _⟩ => z₀
      | ⟨1, _⟩ => (z₀.1 + hx, z₀.2)
      | ⟨2, _⟩ => (z₀.1 + hx, z₀.2 + hy)
      | ⟨3, _⟩ => (z₀.1, z₀.2 + hy) := by rfl

@[simp, grind =]
theorem rectCorner_zero (z₀ : ℝ × ℝ) (hx hy : ℝ) : rectCorner z₀ hx hy 0 = z₀ := by rfl

@[simp, grind =]
theorem rectCorner_one (z₀ : ℝ × ℝ) (hx hy : ℝ) :
    rectCorner z₀ hx hy 1 = (z₀.1 + hx, z₀.2) := by rfl

@[simp, grind =]
theorem rectCorner_two (z₀ : ℝ × ℝ) (hx hy : ℝ) :
    rectCorner z₀ hx hy 2 = (z₀.1 + hx, z₀.2 + hy) := by rfl

@[simp, grind =]
theorem rectCorner_three (z₀ : ℝ × ℝ) (hx hy : ℝ) :
    rectCorner z₀ hx hy 3 = (z₀.1, z₀.2 + hy) := by rfl

theorem rectCorner_mem_rectSet {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (z₀ : ℝ × ℝ)
    (i : Fin 4) : rectCorner z₀ hx hy i ∈ rectSet z₀ hx hy := by
  fin_cases i <;> simp [hhx, hhy]

/-- Characteristic edge-length average $h = (h_1 + h_2 + h_3 + h_4) / 4$ of a four-sided
quadrilateral or rectangular element. -/
noncomputable def rectEdgeAvg (h₁ h₂ h₃ h₄ : ℝ) : ℝ := (h₁ + h₂ + h₃ + h₄) / 4

theorem rectEdgeAvg_def (h₁ h₂ h₃ h₄ : ℝ) :
    rectEdgeAvg h₁ h₂ h₃ h₄ = (h₁ + h₂ + h₃ + h₄) / 4 := by rfl

@[simp, grind =]
theorem rectEdgeAvg_square (h : ℝ) : rectEdgeAvg h h h h = h := by rw [rectEdgeAvg_def]; ring

theorem rectEdgeAvg_rectangle (hx hy : ℝ) : rectEdgeAvg hx hy hx hy = (hx + hy) / 2 := by
  rw [rectEdgeAvg_def]; ring

/-- Four $\mathbb{Q}_1$ bilinear nodal basis functions $\psi_0, \psi_1, \psi_2, \psi_3$ on
`rectSet z₀ hx hy`. -/
noncomputable def rectBilinearBasis (z₀ : ℝ × ℝ) (hx hy : ℝ) : Fin 4 → ℝ × ℝ → ℝ
  | ⟨0, _⟩ => fun z ↦ ((z₀.1 + hx - z.1) / hx) * ((z₀.2 + hy - z.2) / hy)
  | ⟨1, _⟩ => fun z ↦ ((z.1 - z₀.1) / hx) * ((z₀.2 + hy - z.2) / hy)
  | ⟨2, _⟩ => fun z ↦ ((z.1 - z₀.1) / hx) * ((z.2 - z₀.2) / hy)
  | ⟨3, _⟩ => fun z ↦ ((z₀.1 + hx - z.1) / hx) * ((z.2 - z₀.2) / hy)

theorem rectBilinearBasis_zero_def (z₀ : ℝ × ℝ) (hx hy : ℝ) (z : ℝ × ℝ) :
    rectBilinearBasis z₀ hx hy 0 z =
      ((z₀.1 + hx - z.1) / hx) * ((z₀.2 + hy - z.2) / hy) := by rfl

theorem rectBilinearBasis_one_def (z₀ : ℝ × ℝ) (hx hy : ℝ) (z : ℝ × ℝ) :
    rectBilinearBasis z₀ hx hy 1 z = ((z.1 - z₀.1) / hx) * ((z₀.2 + hy - z.2) / hy) := by rfl

theorem rectBilinearBasis_two_def (z₀ : ℝ × ℝ) (hx hy : ℝ) (z : ℝ × ℝ) :
    rectBilinearBasis z₀ hx hy 2 z = ((z.1 - z₀.1) / hx) * ((z.2 - z₀.2) / hy) := by rfl

theorem rectBilinearBasis_three_def (z₀ : ℝ × ℝ) (hx hy : ℝ) (z : ℝ × ℝ) :
    rectBilinearBasis z₀ hx hy 3 z = ((z₀.1 + hx - z.1) / hx) * ((z.2 - z₀.2) / hy) := by rfl

theorem contDiff_rectBilinearBasis (z₀ : ℝ × ℝ) (hx hy : ℝ) (i : Fin 4) {n : WithTop ℕ∞} :
    ContDiff ℝ n (rectBilinearBasis z₀ hx hy i) := by
  fin_cases i <;> unfold rectBilinearBasis <;> fun_prop

/-- Kronecker delta property $\psi_i(V_j) = \delta_{ij}$ of `rectBilinearBasis` at the four
corners `rectCorner z₀ hx hy j` when $h_x \neq 0$ and $h_y \neq 0$. -/
theorem rectBilinearBasis_corner {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) (z₀ : ℝ × ℝ)
    (i j : Fin 4) :
    rectBilinearBasis z₀ hx hy i (rectCorner z₀ hx hy j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      rectCorner_zero, rectCorner_one, rectCorner_two, rectCorner_three,
      rectBilinearBasis_zero_def, rectBilinearBasis_one_def, rectBilinearBasis_two_def,
      rectBilinearBasis_three_def] <;>
    field_simp [hhx, hhy] <;> ring

/-- Partition of unity $\sum_{i=0}^3 \psi_i(z) = 1$ for `rectBilinearBasis` when $h_x \neq 0$ and
$h_y \neq 0$. -/
theorem sum_rectBilinearBasis {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) (z₀ z : ℝ × ℝ) :
    ∑ i : Fin 4, rectBilinearBasis z₀ hx hy i z = 1 := by
  rw [Fin.sum_univ_four, rectBilinearBasis_zero_def, rectBilinearBasis_one_def,
    rectBilinearBasis_two_def, rectBilinearBasis_three_def]
  field_simp [hhx, hhy]; ring

/-- Horizontal coordinate reproduction $\sum_{i=0}^3 x_i \psi_i(z) = z_1$ for
`rectBilinearBasis`. -/
theorem sum_fst_rectCorner_mul_rectBilinearBasis {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (z₀ z : ℝ × ℝ) :
    ∑ i : Fin 4, (rectCorner z₀ hx hy i).1 * rectBilinearBasis z₀ hx hy i z = z.1 := by
  rw [Fin.sum_univ_four, rectCorner_zero, rectCorner_one, rectCorner_two, rectCorner_three,
    rectBilinearBasis_zero_def, rectBilinearBasis_one_def, rectBilinearBasis_two_def,
    rectBilinearBasis_three_def]
  field_simp [hhx, hhy]; ring

/-- Vertical coordinate reproduction $\sum_{i=0}^3 y_i \psi_i(z) = z_2$ for `rectBilinearBasis`. -/
theorem sum_snd_rectCorner_mul_rectBilinearBasis {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (z₀ z : ℝ × ℝ) :
    ∑ i : Fin 4, (rectCorner z₀ hx hy i).2 * rectBilinearBasis z₀ hx hy i z = z.2 := by
  rw [Fin.sum_univ_four, rectCorner_zero, rectCorner_one, rectCorner_two, rectCorner_three,
    rectBilinearBasis_zero_def, rectBilinearBasis_one_def, rectBilinearBasis_two_def,
    rectBilinearBasis_three_def]
  field_simp [hhx, hhy]; ring

/-- Vector coordinate reproduction $\sum_{i=0}^3 \psi_i(z) V_i = z$ for `rectBilinearBasis`. -/
theorem sum_rectBilinearBasis_smul_rectCorner {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (z₀ z : ℝ × ℝ) :
    ∑ i : Fin 4, rectBilinearBasis z₀ hx hy i z • rectCorner z₀ hx hy i = z := by
  ext
  · simpa [Prod.fst_sum, mul_comm] using sum_fst_rectCorner_mul_rectBilinearBasis hhx hhy z₀ z
  · simpa [Prod.snd_sum, mul_comm] using sum_snd_rectCorner_mul_rectBilinearBasis hhx hhy z₀ z

private theorem grad2D_mul_affine (a₁ b₁ a₂ b₂ : ℝ) (z : ℝ × ℝ) :
    grad2D (fun w : ℝ × ℝ ↦ (a₁ * w.1 + b₁) * (a₂ * w.2 + b₂)) z =
      (a₁ * (a₂ * z.2 + b₂), (a₁ * z.1 + b₁) * a₂) := by
  have hx : HasDerivAt (fun x : ℝ ↦ (a₁ * x + b₁) * (a₂ * z.2 + b₂))
      (a₁ * (a₂ * z.2 + b₂)) z.1 := by
    simpa using (((hasDerivAt_id z.1).const_mul a₁).add_const b₁).mul_const (a₂ * z.2 + b₂)
  have hy : HasDerivAt (fun y : ℝ ↦ (a₁ * z.1 + b₁) * (a₂ * y + b₂))
      ((a₁ * z.1 + b₁) * a₂) z.2 := by
    simpa using (((hasDerivAt_id z.2).const_mul a₂).add_const b₂).const_mul (a₁ * z.1 + b₁)
  rw [grad2D_def, partialDeriv2D_one_zero, partialDeriv2D_zero_one, hx.deriv, hy.deriv]

/-- Explicit spatial gradient of each $\mathbb{Q}_1$ bilinear basis function, exhibiting that
$\partial_x \psi_i(x, y)$ depends only on $y$ and $\partial_y \psi_i(x, y)$ depends only on $x$. -/
theorem grad2D_rectBilinearBasis (z₀ : ℝ × ℝ) (hx hy : ℝ) (i : Fin 4) (z : ℝ × ℝ) :
    grad2D (rectBilinearBasis z₀ hx hy i) z =
      match i with
      | ⟨0, _⟩ => ((-1 / hx) * ((z₀.2 + hy - z.2) / hy),
          ((z₀.1 + hx - z.1) / hx) * (-1 / hy))
      | ⟨1, _⟩ => ((1 / hx) * ((z₀.2 + hy - z.2) / hy),
          ((z.1 - z₀.1) / hx) * (-1 / hy))
      | ⟨2, _⟩ => ((1 / hx) * ((z.2 - z₀.2) / hy),
          ((z.1 - z₀.1) / hx) * (1 / hy))
      | ⟨3, _⟩ => ((-1 / hx) * ((z.2 - z₀.2) / hy),
          ((z₀.1 + hx - z.1) / hx) * (1 / hy)) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [show rectBilinearBasis z₀ hx hy 0 = fun w ↦
      ((-1 / hx) * w.1 + (z₀.1 + hx) / hx) * ((-1 / hy) * w.2 + (z₀.2 + hy) / hy) by
        ext w; rw [rectBilinearBasis_zero_def]; ring, grad2D_mul_affine]
    ext <;> dsimp only <;> ring
  · rw [show rectBilinearBasis z₀ hx hy 1 = fun w ↦
      ((1 / hx) * w.1 + -z₀.1 / hx) * ((-1 / hy) * w.2 + (z₀.2 + hy) / hy) by
        ext w; rw [rectBilinearBasis_one_def]; ring, grad2D_mul_affine]
    ext <;> dsimp only <;> ring
  · rw [show rectBilinearBasis z₀ hx hy 2 = fun w ↦
      ((1 / hx) * w.1 + -z₀.1 / hx) * ((1 / hy) * w.2 + -z₀.2 / hy) by
        ext w; rw [rectBilinearBasis_two_def]; ring, grad2D_mul_affine]
    ext <;> dsimp only <;> ring
  · rw [show rectBilinearBasis z₀ hx hy 3 = fun w ↦
      ((-1 / hx) * w.1 + (z₀.1 + hx) / hx) * ((1 / hy) * w.2 + -z₀.2 / hy) by
        ext w; rw [rectBilinearBasis_three_def]; ring, grad2D_mul_affine]
    ext <;> dsimp only <;> ring

/-- Every $\mathbb{Q}_1$ bilinear basis function is harmonic ($\Delta \psi_i = 0$) everywhere on
$\mathbb{R} \times \mathbb{R}$. -/
@[grind =]
theorem laplacian2D_rectBilinearBasis (z₀ : ℝ × ℝ) (hx hy : ℝ) (i : Fin 4) (z : ℝ × ℝ) :
    laplacian2D (rectBilinearBasis z₀ hx hy i) z = 0 := by
  have hx_d (x : ℝ) : deriv (fun x' ↦ rectBilinearBasis z₀ hx hy i (x', z.2)) x =
      (grad2D (rectBilinearBasis z₀ hx hy i) (x, z.2)).1 := by
    rw [grad2D_fst, partialDeriv2D_one_zero]
  have hy_d (y : ℝ) : deriv (fun y' ↦ rectBilinearBasis z₀ hx hy i (z.1, y')) y =
      (grad2D (rectBilinearBasis z₀ hx hy i) (z.1, y)).2 := by
    rw [grad2D_snd, partialDeriv2D_zero_one]
  rw [laplacian2D_def, partialDeriv2D_two_zero, partialDeriv2D_zero_two]
  simp_rw [hx_d, hy_d]; fin_cases i <;> simp [grad2D_rectBilinearBasis]

/-- Applying $-\Delta - c^2$ to a $\mathbb{Q}_1$ bilinear basis function $\psi_i$ yields
$-c^2 \psi_i$, justifying the right-hand side $\mu c^2 \psi_i$ of the rectangular adapted-bubble
sub-problems. -/
@[grind =]
theorem helmholtzOp2D_rectBilinearBasis (c : ℝ) (z₀ : ℝ × ℝ) (hx hy : ℝ) (i : Fin 4)
    (z : ℝ × ℝ) :
    helmholtzOp2D c (rectBilinearBasis z₀ hx hy i) z =
      -c ^ 2 * rectBilinearBasis z₀ hx hy i z := by
  rw [helmholtzOp2D_def, laplacian2D_rectBilinearBasis, neg_zero, zero_sub, neg_mul]

/-- Element-level $\mathbb{Q}_1$ coarse bilinear field $u_L(z) = \sum_{i=0}^3 d_i \psi_i(z)$ on
`rectSet z₀ hx hy`. -/
noncomputable def rectLinearField (z₀ : ℝ × ℝ) (hx hy : ℝ) (d : Fin 4 → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i : Fin 4, d i * rectBilinearBasis z₀ hx hy i z

@[simp, grind =]
theorem rectLinearField_def (z₀ : ℝ × ℝ) (hx hy : ℝ) (d : Fin 4 → ℝ) (z : ℝ × ℝ) :
    rectLinearField z₀ hx hy d z = ∑ i : Fin 4, d i * rectBilinearBasis z₀ hx hy i z := by rfl

@[grind =]
theorem helmholtzOp2D_rectLinearField (c : ℝ) (z₀ : ℝ × ℝ) (hx hy : ℝ) (d : Fin 4 → ℝ)
    (z : ℝ × ℝ) :
    helmholtzOp2D c (rectLinearField z₀ hx hy d) z =
      -c ^ 2 * rectLinearField z₀ hx hy d z := by
  have hfn : rectLinearField z₀ hx hy d =
      fun w ↦ ∑ i : Fin 4, d i * rectBilinearBasis z₀ hx hy i w :=
    funext (rectLinearField_def z₀ hx hy d)
  rw [hfn, helmholtzOp2D_finset_sum Finset.univ c
    (fun i _ ↦ contDiff_const.mul (contDiff_rectBilinearBasis z₀ hx hy i)) z]
  simp only [helmholtzOp2D_const_mul, helmholtzOp2D_rectBilinearBasis, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Local adapted-bubble superposition $u_B(z) = \sum_{i=0}^3 d_i \varphi_i(z) + \varphi_f(z)$ of
the five bubble equations ($4$ basis bubbles + $1$ source bubble) on a rectangular element. -/
def rectAdaptedBubble (d : Fin 4 → ℝ) (φ : Fin 4 → ℝ × ℝ → ℝ) (φ_f : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) : ℝ :=
  (∑ i : Fin 4, d i * φ i z) + φ_f z

@[simp, grind =]
theorem rectAdaptedBubble_def (d : Fin 4 → ℝ) (φ : Fin 4 → ℝ × ℝ → ℝ) (φ_f : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) :
    rectAdaptedBubble d φ φ_f z = (∑ i : Fin 4, d i * φ i z) + φ_f z := by rfl

/-- Boundary vanishing of `rectAdaptedBubble` on `frontier (rectSet z₀ hx hy)`. -/
theorem rectAdaptedBubble_eq_zero_on_frontier {z₀ : ℝ × ℝ} {hx hy : ℝ} (d : Fin 4 → ℝ)
    {φ : Fin 4 → ℝ × ℝ → ℝ} {φ_f : ℝ × ℝ → ℝ}
    (hφ_bdry : ∀ i : Fin 4, ∀ w ∈ frontier (rectSet z₀ hx hy), φ i w = 0)
    (hφf_bdry : ∀ w ∈ frontier (rectSet z₀ hx hy), φ_f w = 0)
    {z : ℝ × ℝ} (hz : z ∈ frontier (rectSet z₀ hx hy)) :
    rectAdaptedBubble d φ φ_f z = 0 := by
  rw [rectAdaptedBubble_def, hφf_bdry z hz, add_zero]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hφ_bdry i z hz, mul_zero]

/-- Superposition of the five rectangular adapted-bubble sub-problems:
$-\Delta u_B - c^2 u_B = \mu c^2 u_L + f$, reducing at $\mu = 1$ to
$-(-\Delta u_L - c^2 u_L) + f$. -/
theorem helmholtzOp2D_rectAdaptedBubble (z₀ : ℝ × ℝ) (hx hy c μ : ℝ) (d : Fin 4 → ℝ)
    {φ : Fin 4 → ℝ × ℝ → ℝ} {φ_f f : ℝ × ℝ → ℝ}
    (hφ_reg : ∀ i : Fin 4, ContDiff ℝ 2 (φ i)) (hφf_reg : ContDiff ℝ 2 φ_f) {z : ℝ × ℝ}
    (hφ_pde : ∀ i : Fin 4, helmholtzOp2D c (φ i) z = μ * c ^ 2 * rectBilinearBasis z₀ hx hy i z)
    (hφf_pde : helmholtzOp2D c φ_f z = f z) :
    helmholtzOp2D c (rectAdaptedBubble d φ φ_f) z =
      μ * c ^ 2 * rectLinearField z₀ hx hy d z + f z := by
  change helmholtzOp2D c (fun w ↦ (∑ i : Fin 4, d i * φ i w) + φ_f w) z = _
  rw [helmholtzOp2D_add c (ContDiff.sum fun i _ ↦ contDiff_const.mul (hφ_reg i)) hφf_reg z,
    helmholtzOp2D_finset_sum Finset.univ c (fun i _ ↦ contDiff_const.mul (hφ_reg i)) z,
    hφf_pde, rectLinearField_def, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [helmholtzOp2D_const_mul, hφ_pde i]; ring

theorem helmholtzOp2D_rectAdaptedBubble_rfb (z₀ : ℝ × ℝ) (hx hy c : ℝ) (d : Fin 4 → ℝ)
    {φ : Fin 4 → ℝ × ℝ → ℝ} {φ_f f : ℝ × ℝ → ℝ}
    (hφ_reg : ∀ i : Fin 4, ContDiff ℝ 2 (φ i)) (hφf_reg : ContDiff ℝ 2 φ_f) {z : ℝ × ℝ}
    (hφ_pde : ∀ i : Fin 4, helmholtzOp2D c (φ i) z = c ^ 2 * rectBilinearBasis z₀ hx hy i z)
    (hφf_pde : helmholtzOp2D c φ_f z = f z) :
    helmholtzOp2D c (rectAdaptedBubble d φ φ_f) z =
      -helmholtzOp2D c (rectLinearField z₀ hx hy d) z + f z := by
  have h1 : ∀ i : Fin 4, helmholtzOp2D c (φ i) z = 1 * c ^ 2 * rectBilinearBasis z₀ hx hy i z :=
    fun i ↦ by rw [one_mul]; exact hφ_pde i
  rw [helmholtzOp2D_rectAdaptedBubble z₀ hx hy c 1 d hφ_reg hφf_reg h1 hφf_pde,
    helmholtzOp2D_rectLinearField]; ring

/-- Static-condensation gradient orthogonality on a rectangular element: for any $C^1$ bubble field
`u_B` vanishing on all four boundary sides of `rectSet z₀ hx hy` ($h_x > 0$, $h_y > 0$) and every
$\mathbb{Q}_1$ bilinear basis function $\psi_i$, the 2D Lebesgue stiffness integral
$\int_K \nabla u_B \cdot \nabla \psi_i\,\mathrm{d}S$ vanishes identically. -/
theorem integral_rectSet_grad_bubble_bilinear_eq_zero (z₀ : ℝ × ℝ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) {u_B : ℝ × ℝ → ℝ} (huB : ContDiff ℝ 1 u_B)
    (h_horiz : ∀ x ∈ Set.Icc z₀.1 (z₀.1 + hx), u_B (x, z₀.2) = 0 ∧ u_B (x, z₀.2 + hy) = 0)
    (h_vert : ∀ y ∈ Set.Icc z₀.2 (z₀.2 + hy), u_B (z₀.1, y) = 0 ∧ u_B (z₀.1 + hx, y) = 0)
    (i : Fin 4) :
    ∫ z in rectSet z₀ hx hy,
      dot2D (grad2D u_B z) (grad2D (rectBilinearBasis z₀ hx hy i) z) = 0 := by
  have huB_diff := huB.differentiable one_ne_zero
  have hψ_cd := contDiff_rectBilinearBasis z₀ hx hy i (n := 1)
  set F₁ : ℝ × ℝ → ℝ := fun z ↦ (grad2D u_B z).1 * (grad2D (rectBilinearBasis z₀ hx hy i) z).1
  set F₂ : ℝ × ℝ → ℝ := fun z ↦ (grad2D u_B z).2 * (grad2D (rectBilinearBasis z₀ hx hy i) z).2
  have hF₁_int : IntegrableOn F₁ (rectSet z₀ hx hy) volume :=
    (((continuous_grad2D_fst huB).mul (continuous_grad2D_fst hψ_cd)).continuousOn)
      |>.integrableOn_compact (isCompact_rectSet z₀ hx hy)
  have hF₂_int : IntegrableOn F₂ (rectSet z₀ hx hy) volume :=
    (((continuous_grad2D_snd huB).mul (continuous_grad2D_snd hψ_cd)).continuousOn)
      |>.integrableOn_compact (isCompact_rectSet z₀ hx hy)
  simp_rw [dot2D_apply]
  change ∫ z in rectSet z₀ hx hy, (F₁ z + F₂ z) = 0
  rw [MeasureTheory.integral_add hF₁_int hF₂_int]
  have hψx_ind : ∀ x y : ℝ, (grad2D (rectBilinearBasis z₀ hx hy i) (x, y)).1 =
      (grad2D (rectBilinearBasis z₀ hx hy i) (0, y)).1 := fun x y ↦ by
    fin_cases i <;> simp [grad2D_rectBilinearBasis]
  have hψy_ind : ∀ x y : ℝ, (grad2D (rectBilinearBasis z₀ hx hy i) (x, y)).2 =
      (grad2D (rectBilinearBasis z₀ hx hy i) (x, 0)).2 := fun x y ↦ by
    fin_cases i <;> simp [grad2D_rectBilinearBasis]
  have hint1 : ∫ z in rectSet z₀ hx hy, F₁ z = 0 := by
    have hF₁_p : Integrable F₁ ((volume.restrict (Set.Icc z₀.1 (z₀.1 + hx))).prod
        (volume.restrict (Set.Icc z₀.2 (z₀.2 + hy)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hF₁_int
    rw [rectSet_def, Measure.volume_eq_prod,
      ← Measure.prod_restrict (Set.Icc z₀.1 (z₀.1 + hx)) (Set.Icc z₀.2 (z₀.2 + hy)),
      MeasureTheory.integral_prod_symm F₁ hF₁_p]
    refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Icc).mono fun y hy_mem ↦ ?_)
    have hfn : (fun x ↦ F₁ (x, y)) = fun x ↦
        (grad2D (rectBilinearBasis z₀ hx hy i) (0, y)).1 * deriv (fun s ↦ u_B (s, y)) x := by
      ext x; dsimp only [F₁]; rw [hψx_ind x y, grad2D_fst, partialDeriv2D_one_zero, mul_comm]
    dsimp only
    rw [hfn, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : z₀.1 ≤ z₀.1 + hx),
      intervalIntegral.integral_const_mul]
    have hftc : ∀ x ∈ Set.uIcc z₀.1 (z₀.1 + hx),
        HasDerivAt (fun s ↦ u_B (s, y)) (deriv (fun s ↦ u_B (s, y)) x) x := fun x _ ↦ by
      have h := hasDerivAt_slice_fst (huB_diff (x, y))
      rwa [← deriv_slice_fst_eq_fderiv huB_diff (x, y)] at h
    have hint_s : IntervalIntegrable (fun x ↦ deriv (fun s ↦ u_B (s, y)) x)
        volume z₀.1 (z₀.1 + hx) :=
      ((continuous_slice_deriv_fst huB).comp (continuous_id.prodMk continuous_const))
        |>.intervalIntegrable z₀.1 (z₀.1 + hx)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_s,
      (h_vert y hy_mem).2, (h_vert y hy_mem).1, sub_self, mul_zero]; rfl
  have hint2 : ∫ z in rectSet z₀ hx hy, F₂ z = 0 := by
    have hF₂_p : IntegrableOn F₂
        (Set.Icc z₀.1 (z₀.1 + hx) ×ˢ Set.Icc z₀.2 (z₀.2 + hy)) (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod]
    rw [rectSet_def, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod F₂ hF₂_p]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx_mem ↦ ?_
    have hfn : (fun y ↦ F₂ (x, y)) = fun y ↦
        (grad2D (rectBilinearBasis z₀ hx hy i) (x, 0)).2 * deriv (fun t ↦ u_B (x, t)) y := by
      ext y; dsimp only [F₂]; rw [hψy_ind x y, grad2D_snd, partialDeriv2D_zero_one, mul_comm]
    rw [hfn, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : z₀.2 ≤ z₀.2 + hy),
      intervalIntegral.integral_const_mul]
    have hftc : ∀ y ∈ Set.uIcc z₀.2 (z₀.2 + hy),
        HasDerivAt (fun t ↦ u_B (x, t)) (deriv (fun t ↦ u_B (x, t)) y) y := fun y _ ↦ by
      have h := hasDerivAt_slice_snd (huB_diff (x, y))
      rwa [← deriv_slice_snd_eq_fderiv huB_diff (x, y)] at h
    have hint_s : IntervalIntegrable (fun y ↦ deriv (fun t ↦ u_B (x, t)) y)
        volume z₀.2 (z₀.2 + hy) :=
      ((continuous_slice_deriv_snd huB).comp (continuous_const.prodMk continuous_id))
        |>.intervalIntegrable z₀.2 (z₀.2 + hy)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_s,
      (h_horiz x hx_mem).2, (h_horiz x hx_mem).1, sub_self, mul_zero]
  rw [hint1, hint2, add_zero]

/-- By static-condensation gradient orthogonality, the element Helmholtz bilinear pairing of any
$C^1$ bubble field `u_B` vanishing on the four boundary sides of `rectSet z₀ hx hy` against a
$\mathbb{Q}_1$ basis function $\psi_i$ reduces purely to the mass integral
$-c^2 \int_K u_B \psi_i\,\mathrm{d}S$. -/
theorem integral_rectSet_helmholtz_pairing_bubble_bilinear (c : ℝ) (z₀ : ℝ × ℝ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) {u_B : ℝ × ℝ → ℝ} (huB : ContDiff ℝ 1 u_B)
    (h_horiz : ∀ x ∈ Set.Icc z₀.1 (z₀.1 + hx), u_B (x, z₀.2) = 0 ∧ u_B (x, z₀.2 + hy) = 0)
    (h_vert : ∀ y ∈ Set.Icc z₀.2 (z₀.2 + hy), u_B (z₀.1, y) = 0 ∧ u_B (z₀.1 + hx, y) = 0)
    (i : Fin 4) :
    ∫ z in rectSet z₀ hx hy,
      (dot2D (grad2D u_B z) (grad2D (rectBilinearBasis z₀ hx hy i) z) -
        c ^ 2 * u_B z * rectBilinearBasis z₀ hx hy i z) =
      -c ^ 2 * ∫ z in rectSet z₀ hx hy, u_B z * rectBilinearBasis z₀ hx hy i z := by
  have hψ_cd := contDiff_rectBilinearBasis z₀ hx hy i (n := 1)
  have hstiff_int : IntegrableOn
      (fun z ↦ dot2D (grad2D u_B z) (grad2D (rectBilinearBasis z₀ hx hy i) z))
      (rectSet z₀ hx hy) volume := by
    have hcont : Continuous
        (fun z ↦ dot2D (grad2D u_B z) (grad2D (rectBilinearBasis z₀ hx hy i) z)) := by
      simp_rw [dot2D_apply]
      exact ((continuous_grad2D_fst huB).mul (continuous_grad2D_fst hψ_cd)).add
        ((continuous_grad2D_snd huB).mul (continuous_grad2D_snd hψ_cd))
    exact hcont.continuousOn.integrableOn_compact (isCompact_rectSet z₀ hx hy)
  have hmass_int : IntegrableOn (fun z ↦ c ^ 2 * u_B z * rectBilinearBasis z₀ hx hy i z)
      (rectSet z₀ hx hy) volume :=
    (((continuous_const.mul huB.continuous).mul hψ_cd.continuous).continuousOn)
      |>.integrableOn_compact (isCompact_rectSet z₀ hx hy)
  rw [MeasureTheory.integral_sub hstiff_int hmass_int,
    integral_rectSet_grad_bubble_bilinear_eq_zero z₀ hhx hhy huB h_horiz h_vert i, zero_sub]
  rw [show (fun z ↦ c ^ 2 * u_B z * rectBilinearBasis z₀ hx hy i z) =
    fun z ↦ c ^ 2 * (u_B z * rectBilinearBasis z₀ hx hy i z) from funext fun _ ↦ by ring,
    MeasureTheory.integral_const_mul, neg_mul]

/-- Smooth biquadratic interior bubble $(x - x_0)(x_0 + h_x - x)(y - y_0)(y_0 + h_y - y)$ providing
a non-degenerate smooth witness for `integral_rectSet_grad_bubble_bilinear_eq_zero`. -/
def rectBiquadraticBubble (z₀ : ℝ × ℝ) (hx hy : ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 - z₀.1) * (z₀.1 + hx - z.1) * (z.2 - z₀.2) * (z₀.2 + hy - z.2)

theorem rectBiquadraticBubble_def (z₀ : ℝ × ℝ) (hx hy : ℝ) (z : ℝ × ℝ) :
    rectBiquadraticBubble z₀ hx hy z =
      (z.1 - z₀.1) * (z₀.1 + hx - z.1) * (z.2 - z₀.2) * (z₀.2 + hy - z.2) := by rfl

/-- Non-vacuity witness for rectangular static condensation: for any $h_x > 0$ and $h_y > 0$,
`rectBiquadraticBubble z₀ hx hy` is $C^\infty$-smooth, strictly positive at the element center,
vanishes on all four boundary sides, and is gradient-orthogonal to every $\mathbb{Q}_1$ basis
function. -/
theorem rectBiquadraticBubble_static_condensation_nonvacuous (z₀ : ℝ × ℝ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) :
    let u_B := rectBiquadraticBubble z₀ hx hy
    ContDiff ℝ ⊤ u_B ∧
      0 < u_B (z₀.1 + hx / 2, z₀.2 + hy / 2) ∧
      (∀ x ∈ Set.Icc z₀.1 (z₀.1 + hx), u_B (x, z₀.2) = 0 ∧ u_B (x, z₀.2 + hy) = 0) ∧
      (∀ y ∈ Set.Icc z₀.2 (z₀.2 + hy), u_B (z₀.1, y) = 0 ∧ u_B (z₀.1 + hx, y) = 0) ∧
      (∀ i : Fin 4, ∫ z in rectSet z₀ hx hy,
        dot2D (grad2D u_B z) (grad2D (rectBilinearBasis z₀ hx hy i) z) = 0) := by
  dsimp only
  have hcd : ContDiff ℝ ⊤ (rectBiquadraticBubble z₀ hx hy) := by
    unfold rectBiquadraticBubble; fun_prop
  have hcenter : 0 < rectBiquadraticBubble z₀ hx hy (z₀.1 + hx / 2, z₀.2 + hy / 2) := by
    rw [show rectBiquadraticBubble z₀ hx hy (z₀.1 + hx / 2, z₀.2 + hy / 2) =
      hx ^ 2 * hy ^ 2 / 16 by rw [rectBiquadraticBubble_def]; ring]
    positivity
  have h_horiz : ∀ x ∈ Set.Icc z₀.1 (z₀.1 + hx),
      rectBiquadraticBubble z₀ hx hy (x, z₀.2) = 0 ∧
        rectBiquadraticBubble z₀ hx hy (x, z₀.2 + hy) = 0 := fun _ _ ↦ by
    simp [rectBiquadraticBubble_def]
  have h_vert : ∀ y ∈ Set.Icc z₀.2 (z₀.2 + hy),
      rectBiquadraticBubble z₀ hx hy (z₀.1, y) = 0 ∧
        rectBiquadraticBubble z₀ hx hy (z₀.1 + hx, y) = 0 := fun _ _ ↦ by
    simp [rectBiquadraticBubble_def]
  exact ⟨hcd, hcenter, h_horiz, h_vert, fun i ↦
    integral_rectSet_grad_bubble_bilinear_eq_zero z₀ hhx hhy (hcd.of_le le_top) h_horiz h_vert i⟩

/-- Strict interior grid indices `(i, j)` of an `Ns × Ns` uniform sub-grid on a rectangular element
(`0 < i < Ns - 1` and `0 < j < Ns - 1`). -/
def rectInteriorGrid (Ns : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ioo 0 (Ns - 1) ×ˢ Finset.Ioo 0 (Ns - 1)

theorem rectInteriorGrid_def (Ns : ℕ) :
    rectInteriorGrid Ns = Finset.Ioo 0 (Ns - 1) ×ˢ Finset.Ioo 0 (Ns - 1) := by rfl

@[simp, grind =]
theorem mem_rectInteriorGrid {Ns : ℕ} {p : ℕ × ℕ} :
    p ∈ rectInteriorGrid Ns ↔ (0 < p.1 ∧ p.1 < Ns - 1) ∧ (0 < p.2 ∧ p.2 < Ns - 1) := by
  simp [rectInteriorGrid]

/-- Exact interior degree-of-freedom count `(Ns - 2) ^ 2` of an `Ns × Ns` rectangular element
sub-grid for all `Ns ≥ 2`. -/
theorem card_rectInteriorGrid {Ns : ℕ} (hNs : 2 ≤ Ns) :
    (rectInteriorGrid Ns).card = (Ns - 2) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hNs
  rw [rectInteriorGrid_def, Finset.card_product, Nat.card_Ioo]; simp [sq]

@[simp, grind =]
theorem card_rectInteriorGrid_eight : (rectInteriorGrid 8).card = 36 := by
  rw [card_rectInteriorGrid (by omega)]; norm_num

@[simp, grind =]
theorem card_rectInteriorGrid_ten : (rectInteriorGrid 10).card = 64 := by
  rw [card_rectInteriorGrid (by omega)]; norm_num

/-- Every lattice index `(i, j) ∈ rectInteriorGrid Ns` maps into the open rectangle
`Set.Ioo z₀.1 (z₀.1 + hx) ×ˢ Set.Ioo z₀.2 (z₀.2 + hy)` when $h_x > 0$ and $h_y > 0$. -/
theorem gridPoint_mem_open_rect_of_mem_rectInteriorGrid (z₀ : ℝ × ℝ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) {Ns : ℕ} {p : ℕ × ℕ} (hp : p ∈ rectInteriorGrid Ns) :
    (z₀.1 + (p.1 : ℝ) / ((Ns - 1 : ℕ) : ℝ) * hx,
      z₀.2 + (p.2 : ℝ) / ((Ns - 1 : ℕ) : ℝ) * hy) ∈
      Set.Ioo z₀.1 (z₀.1 + hx) ×ˢ Set.Ioo z₀.2 (z₀.2 + hy) := by
  rw [mem_rectInteriorGrid] at hp; rcases hp with ⟨⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩
  have hden_pos : (0 : ℝ) < ((Ns - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfi_pos := div_pos (Nat.cast_pos.mpr hi0) hden_pos
  have hfi_lt : (p.1 : ℝ) / ((Ns - 1 : ℕ) : ℝ) < 1 :=
    (div_lt_one hden_pos).mpr (by exact_mod_cast hi1)
  have hfj_pos := div_pos (Nat.cast_pos.mpr hj0) hden_pos
  have hfj_lt : (p.2 : ℝ) / ((Ns - 1 : ℕ) : ℝ) < 1 :=
    (div_lt_one hden_pos).mpr (by exact_mod_cast hj1)
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Physical 7-point hexagonal nodal stencil support in $\mathbb{R} \times \mathbb{R}$ around $z_0$
on a uniform equilateral triangulation of mesh size $h$. -/
noncomputable def hexStencilSupport (z₀ : ℝ × ℝ) (h : ℝ) : Finset (ℝ × ℝ) :=
  insert z₀ (Finset.univ.image (hexNeighbor z₀ h))

theorem hexStencilSupport_def (z₀ : ℝ × ℝ) (h : ℝ) :
    hexStencilSupport z₀ h = insert z₀ (Finset.univ.image (hexNeighbor z₀ h)) := by rfl

/-- Physical 9-point rectangular nodal stencil support in $\mathbb{R} \times \mathbb{R}$ around
$z_0$ on a uniform rectangular grid of spacings $h_x, h_y$. -/
noncomputable def rectStencilSupport (z₀ : ℝ × ℝ) (hx hy : ℝ) : Finset (ℝ × ℝ) :=
  (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).image
    fun p ↦ (z₀.1 + (p.1 : ℝ) * hx, z₀.2 + (p.2 : ℝ) * hy)

theorem rectStencilSupport_def (z₀ : ℝ × ℝ) (hx hy : ℝ) :
    rectStencilSupport z₀ hx hy =
      (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).image
        fun p ↦ (z₀.1 + (p.1 : ℝ) * hx, z₀.2 + (p.2 : ℝ) * hy) := by rfl

/-- For any positive mesh size $h > 0$, `hexStencilSupport z₀ h` consists of exactly $7$ distinct
planar nodes ($z_0$ plus its $6$ hexagonal neighbors). -/
theorem card_hexStencilSupport {h : ℝ} (hh : 0 < h) (z₀ : ℝ × ℝ) :
    (hexStencilSupport z₀ h).card = 7 := by
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hnot_mem : z₀ ∉ Finset.univ.image (hexNeighbor z₀ h) := by
    rw [Finset.mem_image]; rintro ⟨m, _, hm⟩
    have h1 := congr_arg Prod.fst hm; have h2 := congr_arg Prod.snd hm
    fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hexNeighbor_fst, hexNeighbor_snd,
        hexShift_zero, hexShift_one, hexShift_two, hexShift_three, hexShift_four,
        hexShift_five] at h1 h2 <;> nlinarith
  have hinj : Function.Injective (hexNeighbor z₀ h) := fun a b hab ↦ by
    have h1 := congr_arg Prod.fst hab; have h2 := congr_arg Prod.snd hab
    fin_cases a <;> fin_cases b
    all_goals try rfl
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hexNeighbor_fst, hexNeighbor_snd,
        hexShift_zero, hexShift_one, hexShift_two, hexShift_three, hexShift_four,
        hexShift_five] at h1 h2; nlinarith
  rw [hexStencilSupport_def, Finset.card_insert_of_notMem hnot_mem,
    Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- For any positive grid spacings $h_x > 0$ and $h_y > 0$, `rectStencilSupport z₀ hx hy` consists
of exactly $9$ distinct planar nodes. -/
theorem card_rectStencilSupport {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (z₀ : ℝ × ℝ) :
    (rectStencilSupport z₀ hx hy).card = 9 := by
  have hinj : Function.Injective
      (fun p : ℤ × ℤ ↦ (z₀.1 + (p.1 : ℝ) * hx, z₀.2 + (p.2 : ℝ) * hy)) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
    dsimp only at h1 h2
    exact Prod.ext (Int.cast_injective (mul_right_cancel₀ hhx.ne' (by linarith)))
      (Int.cast_injective (mul_right_cancel₀ hhy.ne' (by linarith)))
  rw [rectStencilSupport_def, Finset.card_image_of_injective _ hinj, Finset.card_product,
    Int.card_Icc]; norm_num

end Papers.arxiv_2011_11021
