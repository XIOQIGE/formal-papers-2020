module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Chalvidal, Emilie Chouzenoux,
   "Block Distributed Majorize-Minimize Memory Gradient Algorithm and its application to 3D
   image restoration", arXiv:2002.02328 (v1), https://arxiv.org/abs/2002.02328v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2002_02328.Convergence

import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# 3D Image Deblurring Model, Half-Quadratic Majorant, and Distributed `BD3MG` Convergence

Section 3.1 of Chalvidal and Chouzenoux (`arXiv:2002.02328v1`) formalized under standard Lean
axioms: 3D voxel indexing, linear degradation model, Neumann forward finite-difference 3D discrete
gradients, projection and squared distance to $[x_{\min}, x_{\max}]^N$, the 4-term smooth 3D
deblurring criterion, state-dependent Chouzenoux et al. (2013) half-quadratic majorant,
semialgebraicity, Lipschitz gradient continuity, coercivity, Z-slice partitioning, end-to-end
distributed `BD3MG` convergence, and a concrete $2 \times 2 \times 2$ asynchronous instantiation.

## Main declarations

- `Papers.arxiv_2002_02328.voxelEquiv`, `degradedObservation`, `discreteGradX`, `discreteGradY`,
  `discreteGradZ`: 3D voxel bijection, observation equation, and 3D finite differences.
- `Papers.arxiv_2002_02328.intensityBox`, `nearestPointProj_intensityBox`,
  `halfInfDistSq_intensityBox`, `hasGradientAt_halfInfDistSq_intensityBox`,
  `lipschitzWith_one_gradient_halfInfDistSq_intensityBox`, `deblurringObjective`: box projection,
  squared-distance calculus, and 4-term 3D deblurring criterion.
- `Papers.arxiv_2002_02328.tvWeight`, `deblurringMajorantFull`, `deblurringBlockMajorant`,
  `deblurringGrad`, `hasGradientAt_deblurringObjective`, `gradient_deblurringObjective`,
  `isGlobalQuadraticMajorant_deblurringMajorantFull`,
  `isBlockQuadraticMajorant_deblurringBlockMajorant`: gradient and half-quadratic majorant.
- `Papers.arxiv_2002_02328.matrixFrobSq`, `deblurringCurvatureBound`, `deblurringLipschitzConst`,
  `smul_one_le_deblurringMajorantFull`, `deblurringMajorantFull_le_smul_one`,
  `isSmoothSemialgebraicObjective_deblurringObjective`,
  `tendsto_deblurringObjective_cobounded_atTop`,
  `hasMajorantCurvatureSqrt_deblurringBlockMajorant`: Loewner, regularity, coercivity, curvature.
- `Papers.arxiv_2002_02328.zSliceBlock`, `hasEssentialCyclicBlocks_zSliceBlock_mod`,
  `deblurring_masterState_bd3mg_summable_and_tendsto_stationary`,
  `exists_concrete_3d_deblurring_bd3mg_convergence`: Z-slices and end-to-end `BD3MG` convergence.

## Source correspondence

- `Implementation.tex` (§3.1, lines 5–24): ,
  , $V^{\mathsf{X}}, V^{\mathsf{Y}}, V^{\mathsf{Z}}$, $[x_{\min}, x_{\max}]^N$,
  Chouzenoux et al. (2013) majorants, and sequential Z-slice partitioning.

## Formalization Notes

In `Implementation.tex` (§3.1, line 23): direct Chouzenoux et al.
(2013) majorants ($\mu = 0$) satisfy $\mathcal{A}(x) \succeq 2\eta\,\mathrm{Id}$, whereas nonzero
latency $\tau \ge 1$ requires $\Gamma^k \succeq (\mathcal{L}\sqrt{\tau} + \underline{\nu})
\mathrm{Id}$; adding explicit damping $\mu\,\mathrm{Id}$ above the curvature-delay threshold
satisfies `HasMajorantCurvatureSqrt`, and coercivity from $\eta > 0$ on bounded
$[x_{\min}, x_{\max}]^N$ confines `BD3MG` iterates to a bounded sublevel set automatically.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix InnerProductSpace MatrixOrder Gradient NNReal

namespace Papers.arxiv_2002_02328

/-! ### 1. 3D Voxel Indexing, Observation Equation, and Discrete 3D Gradient Matrices -/

section VoxelAndGradients

/-- Canonical 3D voxel-to-linear index equivalence mapping `(ix, iy, iz)` in
`Fin N_X × Fin N_Y × Fin N_Z` to `Fin (N_X * N_Y * N_Z)`. -/
def voxelEquiv (N_X N_Y N_Z : ℕ) : Fin N_X × Fin N_Y × Fin N_Z ≃ Fin (N_X * N_Y * N_Z) :=
  ((Equiv.prodAssoc (Fin N_X) (Fin N_Y) (Fin N_Z)).symm.trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin N_Z)))).trans finProdFinEquiv
/-- Defining formula for `voxelEquiv`. -/
theorem voxelEquiv_def (N_X N_Y N_Z : ℕ) : voxelEquiv N_X N_Y N_Z =
    ((Equiv.prodAssoc (Fin N_X) (Fin N_Y) (Fin N_Z)).symm.trans
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin N_Z)))).trans finProdFinEquiv := rfl
/-- Left-inverse simplification for `voxelEquiv`. -/
@[grind =] theorem voxelEquiv_symm_apply (N_X N_Y N_Z : ℕ) (p : Fin N_X × Fin N_Y × Fin N_Z) :
    (voxelEquiv N_X N_Y N_Z).symm (voxelEquiv N_X N_Y N_Z p) = p :=
  (voxelEquiv N_X N_Y N_Z).symm_apply_apply p
/-- Right-inverse simplification for `voxelEquiv`. -/
@[grind =] theorem voxelEquiv_apply_symm (N_X N_Y N_Z : ℕ) (n : Fin (N_X * N_Y * N_Z)) :
    voxelEquiv N_X N_Y N_Z ((voxelEquiv N_X N_Y N_Z).symm n) = n :=
  (voxelEquiv N_X N_Y N_Z).apply_symm_apply n
/-- Injectivity simplification for `voxelEquiv`. -/
@[grind =] theorem voxelEquiv_eq_iff (N_X N_Y N_Z : ℕ)
    (p₁ p₂ : Fin N_X × Fin N_Y × Fin N_Z) :
    voxelEquiv N_X N_Y N_Z p₁ = voxelEquiv N_X N_Y N_Z p₂ ↔ p₁ = p₂ :=
  (voxelEquiv N_X N_Y N_Z).apply_eq_iff_eq
/-- Linear 3D image degradation equation `y = H x̄ + b` on `EuclideanSpace ℝ (Fin N)`. -/
def degradedObservation {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (xBar b : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (H *ᵥ xBar.ofLp) + b
/-- Defining formula for `degradedObservation`. -/
theorem degradedObservation_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (xBar b : EuclideanSpace ℝ (Fin N)) :
    degradedObservation H xBar b = WithLp.toLp 2 (H *ᵥ xBar.ofLp) + b := rfl
/-- Coordinatewise evaluation of `degradedObservation`. -/
@[simp, grind =] theorem degradedObservation_ofLp {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (xBar b : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    (degradedObservation H xBar b).ofLp n = (H *ᵥ xBar.ofLp) n + b.ofLp n := rfl
/-- Forward finite-difference discrete gradient matrix $V^{\mathsf{X}}$ with Neumann BC. -/
def discreteGradX (N_X N_Y N_Z : ℕ) :
    Matrix (Fin (N_X * N_Y * N_Z)) (Fin (N_X * N_Y * N_Z)) ℝ :=
  Matrix.of fun i j ↦ let p := (voxelEquiv N_X N_Y N_Z).symm i
    if h : p.1.1 + 1 < N_X then
      (if j = voxelEquiv N_X N_Y N_Z (⟨p.1.1 + 1, h⟩, p.2.1, p.2.2) then 1 else 0) -
        (if j = i then 1 else 0) else 0
/-- Defining formula for `discreteGradX`. -/
theorem discreteGradX_def (N_X N_Y N_Z : ℕ) : discreteGradX N_X N_Y N_Z =
    Matrix.of fun i j ↦ let p := (voxelEquiv N_X N_Y N_Z).symm i
      if h : p.1.1 + 1 < N_X then
        (if j = voxelEquiv N_X N_Y N_Z (⟨p.1.1 + 1, h⟩, p.2.1, p.2.2) then 1 else 0) -
          (if j = i then 1 else 0) else 0 := rfl
/-- Forward finite-difference discrete gradient matrix $V^{\mathsf{Y}}$ with Neumann BC. -/
def discreteGradY (N_X N_Y N_Z : ℕ) :
    Matrix (Fin (N_X * N_Y * N_Z)) (Fin (N_X * N_Y * N_Z)) ℝ :=
  Matrix.of fun i j ↦ let p := (voxelEquiv N_X N_Y N_Z).symm i
    if h : p.2.1.1 + 1 < N_Y then
      (if j = voxelEquiv N_X N_Y N_Z (p.1, ⟨p.2.1.1 + 1, h⟩, p.2.2) then 1 else 0) -
        (if j = i then 1 else 0) else 0
/-- Defining formula for `discreteGradY`. -/
theorem discreteGradY_def (N_X N_Y N_Z : ℕ) : discreteGradY N_X N_Y N_Z =
    Matrix.of fun i j ↦ let p := (voxelEquiv N_X N_Y N_Z).symm i
      if h : p.2.1.1 + 1 < N_Y then
        (if j = voxelEquiv N_X N_Y N_Z (p.1, ⟨p.2.1.1 + 1, h⟩, p.2.2) then 1 else 0) -
          (if j = i then 1 else 0) else 0 := rfl
/-- Forward finite-difference discrete gradient matrix $V^{\mathsf{Z}}$ with Neumann BC. -/
def discreteGradZ (N_X N_Y N_Z : ℕ) :
    Matrix (Fin (N_X * N_Y * N_Z)) (Fin (N_X * N_Y * N_Z)) ℝ :=
  Matrix.of fun i j ↦ let p := (voxelEquiv N_X N_Y N_Z).symm i
    if h : p.2.2.1 + 1 < N_Z then
      (if j = voxelEquiv N_X N_Y N_Z (p.1, p.2.1, ⟨p.2.2.1 + 1, h⟩) then 1 else 0) -
        (if j = i then 1 else 0) else 0
/-- Defining formula for `discreteGradZ`. -/
theorem discreteGradZ_def (N_X N_Y N_Z : ℕ) : discreteGradZ N_X N_Y N_Z =
    Matrix.of fun i j ↦ let p := (voxelEquiv N_X N_Y N_Z).symm i
      if h : p.2.2.1 + 1 < N_Z then
        (if j = voxelEquiv N_X N_Y N_Z (p.1, p.2.1, ⟨p.2.2.1 + 1, h⟩) then 1 else 0) -
          (if j = i then 1 else 0) else 0 := rfl
private lemma sum_indicator_sub_mul {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I) (v : I → ℝ) :
    ∑ j : I, ((if j = a then (1 : ℝ) else 0) - (if j = b then 1 else 0)) * v j = v a - v b := by
  simp [sub_mul, Finset.sum_sub_distrib]
/-- Action of `discreteGradX` at voxel `(ix, iy, iz)`. -/
theorem discreteGradX_mulVec_voxelEquiv (N_X N_Y N_Z : ℕ) (ix : Fin N_X) (iy : Fin N_Y)
    (iz : Fin N_Z) (v : Fin (N_X * N_Y * N_Z) → ℝ) :
    (discreteGradX N_X N_Y N_Z *ᵥ v) (voxelEquiv N_X N_Y N_Z (ix, iy, iz)) =
      if h : ix.1 + 1 < N_X then v (voxelEquiv N_X N_Y N_Z (⟨ix.1 + 1, h⟩, iy, iz)) -
        v (voxelEquiv N_X N_Y N_Z (ix, iy, iz)) else 0 := by
  rw [discreteGradX_def]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply,
    voxelEquiv_symm_apply]; split_ifs with h <;> simp [sum_indicator_sub_mul]
/-- Action of `discreteGradY` at voxel `(ix, iy, iz)`. -/
theorem discreteGradY_mulVec_voxelEquiv (N_X N_Y N_Z : ℕ) (ix : Fin N_X) (iy : Fin N_Y)
    (iz : Fin N_Z) (v : Fin (N_X * N_Y * N_Z) → ℝ) :
    (discreteGradY N_X N_Y N_Z *ᵥ v) (voxelEquiv N_X N_Y N_Z (ix, iy, iz)) =
      if h : iy.1 + 1 < N_Y then v (voxelEquiv N_X N_Y N_Z (ix, ⟨iy.1 + 1, h⟩, iz)) -
        v (voxelEquiv N_X N_Y N_Z (ix, iy, iz)) else 0 := by
  rw [discreteGradY_def]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply,
    voxelEquiv_symm_apply]; split_ifs with h <;> simp [sum_indicator_sub_mul]
/-- Action of `discreteGradZ` at voxel `(ix, iy, iz)`. -/
theorem discreteGradZ_mulVec_voxelEquiv (N_X N_Y N_Z : ℕ) (ix : Fin N_X) (iy : Fin N_Y)
    (iz : Fin N_Z) (v : Fin (N_X * N_Y * N_Z) → ℝ) :
    (discreteGradZ N_X N_Y N_Z *ᵥ v) (voxelEquiv N_X N_Y N_Z (ix, iy, iz)) =
      if h : iz.1 + 1 < N_Z then v (voxelEquiv N_X N_Y N_Z (ix, iy, ⟨iz.1 + 1, h⟩)) -
        v (voxelEquiv N_X N_Y N_Z (ix, iy, iz)) else 0 := by
  rw [discreteGradZ_def]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply,
    voxelEquiv_symm_apply]; split_ifs with h <;> simp [sum_indicator_sub_mul]
end VoxelAndGradients

/-! ### 2. Intensity Box $[x_{\min}, x_{\max}]^N$ and 4-Term Deblurring Criterion -/

section IntensityBoxAndObjective
variable {N : ℕ}
/-- Intensity box $[x_{\min}, x_{\max}]^N \subseteq \mathbb{R}^N$ of admissible intensities. -/
def intensityBox (N : ℕ) (xMin xMax : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ n : Fin N, x.ofLp n ∈ Set.Icc xMin xMax}
/-- Defining formula for `intensityBox`. -/
theorem intensityBox_def (N : ℕ) (xMin xMax : ℝ) :
    intensityBox N xMin xMax = {x | ∀ n : Fin N, x.ofLp n ∈ Set.Icc xMin xMax} := rfl
/-- Membership characterization for `intensityBox`. -/
@[simp, grind =] theorem mem_intensityBox_iff {xMin xMax : ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ intensityBox N xMin xMax ↔ ∀ n : Fin N, x.ofLp n ∈ Set.Icc xMin xMax := Iff.rfl
/-- Whenever `xMin ≤ xMax`, `intensityBox N xMin xMax` is nonempty. -/
theorem nonempty_intensityBox (N : ℕ) {xMin xMax : ℝ} (hBox : xMin ≤ xMax) :
    (intensityBox N xMin xMax).Nonempty := ⟨WithLp.toLp 2 (fun _ ↦ xMin), fun _ ↦ ⟨le_rfl, hBox⟩⟩
/-- For every `N` and `xMin, xMax`, `intensityBox N xMin xMax` is closed. -/
theorem isClosed_intensityBox (N : ℕ) (xMin xMax : ℝ) : IsClosed (intensityBox N xMin xMax) := by
  rw [show intensityBox N xMin xMax = ⋂ n : Fin N, (fun x : EuclideanSpace ℝ (Fin N) ↦
    x.ofLp n) ⁻¹' Set.Icc xMin xMax from by ext x; simp [intensityBox_def]]
  exact isClosed_iInter fun n ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ n)
/-- For every `N` and `xMin, xMax`, `intensityBox N xMin xMax` is convex. -/
theorem convex_intensityBox (N : ℕ) (xMin xMax : ℝ) : Convex ℝ (intensityBox N xMin xMax) :=
  fun _ hx _ hy _ _ ha hb hab n ↦ convex_Icc xMin xMax (hx n) (hy n) ha hb hab
/-- For every `N` and `xMin, xMax`, `intensityBox N xMin xMax` is bounded in norm. -/
theorem isBounded_intensityBox (N : ℕ) (xMin xMax : ℝ) :
    Bornology.IsBounded (intensityBox N xMin xMax) := by
  let R : ℝ := max |xMin| |xMax|
  rw [isBounded_iff_forall_norm_le]; refine ⟨Real.sqrt ((N : ℝ) * R ^ 2), fun x hx ↦ ?_⟩
  have hcoord : ∀ n : Fin N, ‖x.ofLp n‖ ^ 2 ≤ R ^ 2 := fun n ↦ by
    rcases hx n with ⟨hlo, hhi⟩; rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [le_abs_self (-xMin), abs_neg xMin, le_max_left |xMin| |xMax|],
        by linarith [le_abs_self xMax, le_max_right |xMin| |xMax|]⟩) 2
  exact (Real.le_sqrt (norm_nonneg x) (by positivity)).mpr <| (EuclideanSpace.norm_sq_eq x).trans_le
    ((Finset.sum_le_sum fun n _ ↦ hcoord n).trans_eq (by simp))
private lemma mem_unpSet_intensityBox {xMin xMax : ℝ} (hBox : xMin ≤ xMax)
    (w : EuclideanSpace ℝ (Fin N)) : w ∈ Metric.unpSet (intensityBox N xMin xMax) := by
  rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_intensityBox N hBox)
    (isClosed_intensityBox N xMin xMax) (convex_intensityBox N xMin xMax)]; trivial
private lemma clamp_variational_nonpos {xMin xMax t z : ℝ} (hBox : xMin ≤ xMax)
    (hz : z ∈ Set.Icc xMin xMax) :
    (t - max xMin (min xMax t)) * (z - max xMin (min xMax t)) ≤ 0 := by
  rcases hz with ⟨hz_lo, hz_hi⟩; rcases lt_or_ge t xMin with ht_lo | ht_lo
  · rw [min_eq_right (ht_lo.le.trans hBox), max_eq_left ht_lo.le]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rcases le_or_gt t xMax with ht_hi | ht_hi
    · rw [min_eq_right ht_hi, max_eq_right ht_lo]; ring_nf; exact le_rfl
    · rw [min_eq_left ht_hi.le, max_eq_right hBox]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
/-- Explicit clamp formula for `Metric.nearestPointProj (intensityBox N xMin xMax)` (`xMin ≤ xMax`).
-/
theorem nearestPointProj_intensityBox {xMin xMax : ℝ} (hBox : xMin ≤ xMax)
    (x : EuclideanSpace ℝ (Fin N)) :
    Metric.nearestPointProj (intensityBox N xMin xMax) x =
      WithLp.toLp 2 (fun n ↦ max xMin (min xMax (x.ofLp n))) := by
  refine (Metric.eq_nearestPointProj_of_mem_unpSet (mem_unpSet_intensityBox hBox x) <|
    (Metric.mem_metricProjSet_iff_inner_le_zero (convex_intensityBox N xMin xMax)).2
      ⟨fun _ ↦ ⟨le_max_left _ _, max_le hBox (min_le_left _ _)⟩, fun z hz ↦ ?_⟩).symm
  simp only [PiLp.inner_apply, RCLike.inner_apply', RCLike.conj_to_real, PiLp.sub_apply]
  exact Finset.sum_nonpos fun n _ ↦ clamp_variational_nonpos hBox (hz n)
/-- Coordinate sum formula for `VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax) x`. -/
theorem halfInfDistSq_intensityBox {xMin xMax : ℝ} (hBox : xMin ≤ xMax)
    (x : EuclideanSpace ℝ (Fin N)) :
    VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax) x =
      (1 / 2 : ℝ) * ∑ n : Fin N, (x.ofLp n - max xMin (min xMax (x.ofLp n))) ^ 2 := by
  rw [VariationalAnalysis.halfInfDistSq_def,
    ← Metric.dist_nearestPointProj_of_mem_unpSet (mem_unpSet_intensityBox hBox x),
    dist_eq_norm, nearestPointProj_intensityBox hBox x, EuclideanSpace.norm_sq_eq]
  congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
/-- Explicit Fréchet gradient of `VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax)`
at `x` when `xMin ≤ xMax`. -/
theorem hasGradientAt_halfInfDistSq_intensityBox {xMin xMax : ℝ} (hBox : xMin ≤ xMax)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax))
      (WithLp.toLp 2 (fun n ↦ x.ofLp n - max xMin (min xMax (x.ofLp n)))) x := by
  have h := VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex
    (nonempty_intensityBox N hBox) (isClosed_intensityBox N xMin xMax)
    (convex_intensityBox N xMin xMax) x
  rwa [nearestPointProj_intensityBox hBox x] at h
/-- Pointwise gradient formula for `VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax)`
when `xMin ≤ xMax`. -/
theorem gradient_halfInfDistSq_intensityBox {xMin xMax : ℝ} (hBox : xMin ≤ xMax)
    (x : EuclideanSpace ℝ (Fin N)) :
    gradient (VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax)) x =
      WithLp.toLp 2 (fun n ↦ x.ofLp n - max xMin (min xMax (x.ofLp n))) :=
  (hasGradientAt_halfInfDistSq_intensityBox hBox x).gradient
private lemma halfInfDistSq_intensityBox_sub_bounds {xMin xMax : ℝ} (hBox : xMin ≤ xMax)
    (x z : EuclideanSpace ℝ (Fin N)) :
    let S := intensityBox N xMin xMax; let p := Metric.nearestPointProj S x
    0 ≤ VariationalAnalysis.halfInfDistSq S z - VariationalAnalysis.halfInfDistSq S x -
      ⟪x - p, z - x⟫_ℝ ∧ VariationalAnalysis.halfInfDistSq S z -
      VariationalAnalysis.halfInfDistSq S x - ⟪x - p, z - x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 := by
  intro S p; let q := Metric.nearestPointProj S z
  have hdist : ∀ u, Metric.infDist u S = ‖u - Metric.nearestPointProj S u‖ := fun u ↦ by
    rw [← dist_eq_norm]
    exact (Metric.dist_nearestPointProj_of_mem_unpSet (mem_unpSet_intensityBox hBox u)).symm
  have hn : ⟪x - p, q - p⟫_ℝ ≤ 0 := (VariationalAnalysis.mem_convexNormalCone_iff.mp
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj (nonempty_intensityBox N hBox)
      (isClosed_intensityBox N xMin xMax) (convex_intensityBox N xMin xMax) x)).2 q
    (Metric.nearestPointProj_mem_of_mem_unpSet (mem_unpSet_intensityBox hBox z))
  refine ⟨?_, ?_⟩
  · rw [VariationalAnalysis.halfInfDistSq_def, VariationalAnalysis.halfInfDistSq_def, hdist x,
      hdist z, show z - q = (x - p) + ((z - x) + (p - q)) from by abel, norm_add_sq_real,
      inner_add_right, show p - q = -(q - p) from by abel, inner_neg_right]
    nlinarith [sq_nonneg ‖(z - x) + -(q - p)‖]
  · rw [VariationalAnalysis.halfInfDistSq_def, VariationalAnalysis.halfInfDistSq_def, hdist x]
    have hle : Metric.infDist z S ≤ ‖z - p‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem
        (Metric.nearestPointProj_mem_of_mem_unpSet (mem_unpSet_intensityBox hBox x))
    have hsq1 := pow_le_pow_left₀ Metric.infDist_nonneg hle 2
    rw [show z - p = (x - p) + (z - x) from by abel, norm_add_sq_real] at hsq1; linarith
private lemma lipschitzWith_gradient_of_subgradient_and_quad_upper
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ} (hL_pos : 0 < L)
    (hlo_all : ∀ u z, 0 ≤ f z - f u - ⟪gradient f u, z - u⟫_ℝ)
    (hupper : ∀ u w, f w ≤ f u + ⟪gradient f u, w - u⟫_ℝ + (L / 2) * ‖w - u‖ ^ 2) :
    LipschitzWith (Real.toNNReal L) (gradient f) := by
  have hcocoerc : ∀ u v : EuclideanSpace ℝ (Fin N),
      (1 / (2 * L)) * ‖gradient f u - gradient f v‖ ^ 2 ≤ f v - f u - ⟪gradient f u, v - u⟫_ℝ :=
    fun u v ↦ by
      let g := gradient f u - gradient f v; let z := v + (1 / L) • g
      have hlo := hlo_all u z; have hhi := hupper v z
      rw [show z - u = (v - u) + (1 / L) • g from by dsimp only [z]; abel, inner_add_right,
        inner_smul_right] at hlo
      rw [show z - v = (1 / L) • g from by dsimp only [z]; abel, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow] at hhi
      have hing : (1 / L) * ⟪gradient f v, g⟫_ℝ - (1 / L) * ⟪gradient f u, g⟫_ℝ =
          -(1 / L) * ‖g‖ ^ 2 := by
        rw [← mul_sub, ← inner_sub_left, show gradient f v - gradient f u = -g from by
          dsimp only [g]; abel, inner_neg_left, real_inner_self_eq_norm_sq]; ring
      change (1 / (2 * L)) * ‖g‖ ^ 2 ≤ f v - f u - ⟪gradient f u, v - u⟫_ℝ
      linarith [show (L / 2) * ((1 / L) ^ 2 * ‖g‖ ^ 2) = (1 / (2 * L)) * ‖g‖ ^ 2 by
        field_simp [hL_pos.ne'], show -(1 / L) * ‖g‖ ^ 2 + (1 / (2 * L)) * ‖g‖ ^ 2 =
        -(1 / (2 * L)) * ‖g‖ ^ 2 by ring]
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal L hL_pos.le, dist_eq_norm, dist_eq_norm]
  have hc1 := hcocoerc x₁ x₂; have hc2 := hcocoerc x₂ x₁
  rw [norm_sub_rev (gradient f x₂) (gradient f x₁)] at hc2
  have hsum : (1 / L) * ‖gradient f x₁ - gradient f x₂‖ ^ 2 ≤
      ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ := by
    have hin : -⟪gradient f x₁, x₂ - x₁⟫_ℝ - ⟪gradient f x₂, x₁ - x₂⟫_ℝ =
        ⟪gradient f x₁ - gradient f x₂, x₁ - x₂⟫_ℝ := by
      rw [inner_sub_left, show x₂ - x₁ = -(x₁ - x₂) from by abel, inner_neg_right]; ring
    linarith [show (1 / (2 * L)) * ‖gradient f x₁ - gradient f x₂‖ ^ 2 + (1 / (2 * L)) *
      ‖gradient f x₁ - gradient f x₂‖ ^ 2 = (1 / L) * ‖gradient f x₁ - gradient f x₂‖ ^ 2 by
      field_simp [hL_pos.ne']; ring]
  have hmul : ‖gradient f x₁ - gradient f x₂‖ ^ 2 ≤
      L * (‖gradient f x₁ - gradient f x₂‖ * ‖x₁ - x₂‖) := by
    have hle := mul_le_mul_of_nonneg_left (hsum.trans (real_inner_le_norm _ _)) hL_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hL_pos.ne', one_mul] at hle
  by_cases hg : ‖gradient f x₁ - gradient f x₂‖ = 0
  · rw [hg]; positivity
  · nlinarith [lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)]
/-- The gradient of `VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax)` is
`1`-Lipschitz whenever `xMin ≤ xMax`. -/
theorem lipschitzWith_one_gradient_halfInfDistSq_intensityBox {xMin xMax : ℝ}
    (hBox : xMin ≤ xMax) :
    LipschitzWith 1 (gradient (VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax))) := by
  have hg : ∀ u, gradient (VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax)) u =
      u - Metric.nearestPointProj (intensityBox N xMin xMax) u := fun u ↦
    (VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex (nonempty_intensityBox N
      hBox) (isClosed_intensityBox N xMin xMax) (convex_intensityBox N xMin xMax) u).gradient
  simpa using lipschitzWith_gradient_of_subgradient_and_quad_upper zero_lt_one
    (fun u z ↦ by rw [hg u]; exact (halfInfDistSq_intensityBox_sub_bounds hBox u z).1)
    (fun u w ↦ by rw [hg u]; linarith [(halfInfDistSq_intensityBox_sub_bounds hBox u w).2])
/-- Composite 4-term smooth 3D image deblurring criterion combining least-squares data fidelity,
squared Euclidean distance to `intensityBox`, smoothed isotropic XY total variation, and quadratic
Z-gradient regularization. -/
noncomputable def deblurringObjective (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (xMin xMax η lam δ kap : ℝ)
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (H *ᵥ x.ofLp) - y‖ ^ 2 +
    (2 * η) * VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax) x +
    lam * ∑ n : Fin N, Real.sqrt (((VX *ᵥ x.ofLp) n) ^ 2 + ((VY *ᵥ x.ofLp) n) ^ 2 + δ ^ 2) +
    kap * ‖WithLp.toLp 2 (VZ *ᵥ x.ofLp)‖ ^ 2
/-- Defining formula for `deblurringObjective`. -/
theorem deblurringObjective_def (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (xMin xMax η lam δ kap : ℝ)
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    deblurringObjective H y xMin xMax η lam δ kap VX VY VZ x =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (H *ᵥ x.ofLp) - y‖ ^ 2 +
        (2 * η) * VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax) x +
        lam * ∑ n : Fin N, Real.sqrt (((VX *ᵥ x.ofLp) n) ^ 2 + ((VY *ᵥ x.ofLp) n) ^ 2 + δ ^ 2) +
        kap * ‖WithLp.toLp 2 (VZ *ᵥ x.ofLp)‖ ^ 2 := rfl
/-- Equivalent presentation of `deblurringObjective` directly in terms of
`η * Metric.infDist x (intensityBox N xMin xMax) ^ 2`. -/
theorem deblurringObjective_eq_infDistSq (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (xMin xMax η lam δ kap : ℝ)
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    deblurringObjective H y xMin xMax η lam δ kap VX VY VZ x =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (H *ᵥ x.ofLp) - y‖ ^ 2 +
        η * Metric.infDist x (intensityBox N xMin xMax) ^ 2 +
        lam * ∑ n : Fin N, Real.sqrt (((VX *ᵥ x.ofLp) n) ^ 2 + ((VY *ᵥ x.ofLp) n) ^ 2 + δ ^ 2) +
        kap * ‖WithLp.toLp 2 (VZ *ᵥ x.ofLp)‖ ^ 2 := by
  rw [deblurringObjective_def, VariationalAnalysis.halfInfDistSq_def]; ring
/-- Nonnegativity of `deblurringObjective` for nonnegative weights `η, lam, kap`. -/
theorem deblurringObjective_nonneg (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (xMin xMax : ℝ) {η lam : ℝ} (δ : ℝ) {kap : ℝ}
    (hη : 0 ≤ η) (hlam : 0 ≤ lam) (hkap : 0 ≤ kap)
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ deblurringObjective H y xMin xMax η lam δ kap VX VY VZ x := by
  rw [deblurringObjective_eq_infDistSq]
  have htv : 0 ≤ ∑ n : Fin N, Real.sqrt (((VX *ᵥ x.ofLp) n) ^ 2 +
    ((VY *ᵥ x.ofLp) n) ^ 2 + δ ^ 2) := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  positivity
end IntensityBoxAndObjective

/-! ### 3. State-Dependent Half-Quadratic Majorant, Gradient, Semialgebraicity, and Curvature -/

section MajorantAndRegularity
variable {N : ℕ}
/-- State-dependent smoothed total-variation half-quadratic weight vector
`w_n(x̃) = λ / √(([V^X x̃]_n)^2 + ([V^Y x̃]_n)^2 + δ^2)`. -/
noncomputable def tvWeight (VX VY : Matrix (Fin N) (Fin N) ℝ) (lam δ : ℝ)
    (xTilde : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ :=
  fun n ↦ lam / Real.sqrt (((VX *ᵥ xTilde.ofLp) n) ^ 2 + ((VY *ᵥ xTilde.ofLp) n) ^ 2 + δ ^ 2)
/-- Defining formula for `tvWeight`. -/
theorem tvWeight_def (VX VY : Matrix (Fin N) (Fin N) ℝ) (lam δ : ℝ)
    (xTilde : EuclideanSpace ℝ (Fin N)) : tvWeight VX VY lam δ xTilde = fun n ↦
      lam / Real.sqrt (((VX *ᵥ xTilde.ofLp) n) ^ 2 + ((VY *ᵥ xTilde.ofLp) n) ^ 2 + δ ^ 2) := rfl
/-- Pointwise evaluation of `tvWeight`. -/
@[simp, grind =] theorem tvWeight_apply (VX VY : Matrix (Fin N) (Fin N) ℝ) (lam δ : ℝ)
    (xTilde : EuclideanSpace ℝ (Fin N)) (n : Fin N) : tvWeight VX VY lam δ xTilde n =
      lam / Real.sqrt (((VX *ᵥ xTilde.ofLp) n) ^ 2 + ((VY *ᵥ xTilde.ofLp) n) ^ 2 + δ ^ 2) := rfl
/-- Coordinatewise nonnegativity of `tvWeight` when `0 ≤ lam`. -/
theorem tvWeight_nonneg (VX VY : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ} (δ : ℝ)
    (hlam : 0 ≤ lam) (xTilde : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    0 ≤ tvWeight VX VY lam δ xTilde n := div_nonneg hlam (Real.sqrt_nonneg _)
/-- Uniform coordinatewise upper bound `tvWeight ... n ≤ lam / δ` when `0 ≤ lam` and `0 < δ`. -/
theorem tvWeight_le_div (VX VY : Matrix (Fin N) (Fin N) ℝ) {lam δ : ℝ}
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (xTilde : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    tvWeight VX VY lam δ xTilde n ≤ lam / δ := by
  rw [tvWeight_apply]; refine div_le_div_of_nonneg_left hlam hδ ?_
  exact (Real.sqrt_sq hδ.le).symm.trans_le (Real.sqrt_le_sqrt
    (by linarith [sq_nonneg ((VX *ᵥ xTilde.ofLp) n), sq_nonneg ((VY *ᵥ xTilde.ofLp) n)]))
/-- Chouzenoux et al. (2013) state-dependent full half-quadratic majorant matrix for
`deblurringObjective` with isotropic damping shift `μ ≥ 0`. -/
noncomputable def deblurringMajorantFull (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    (η lam δ kap μ : ℝ) (xTilde : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Hᵀ * H + (2 * η + μ) • 1 + VXᵀ * Matrix.diagonal (tvWeight VX VY lam δ xTilde) * VX +
    VYᵀ * Matrix.diagonal (tvWeight VX VY lam δ xTilde) * VY + (2 * kap) • (VZᵀ * VZ)
/-- Defining formula for `deblurringMajorantFull`. -/
theorem deblurringMajorantFull_def (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    (η lam δ kap μ : ℝ) (xTilde : EuclideanSpace ℝ (Fin N)) :
    deblurringMajorantFull H VX VY VZ η lam δ kap μ xTilde =
      Hᵀ * H + (2 * η + μ) • 1 + VXᵀ * Matrix.diagonal (tvWeight VX VY lam δ xTilde) * VX +
        VYᵀ * Matrix.diagonal (tvWeight VX VY lam δ xTilde) * VY + (2 * kap) • (VZᵀ * VZ) := rfl
/-- Principal-submatrix block majorant family extracted from `deblurringMajorantFull`. -/
noncomputable def deblurringBlockMajorant (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    (η lam δ kap μ : ℝ) (S : Finset (Fin N)) (xTilde : EuclideanSpace ℝ (Fin N)) : Matrix S S ℝ :=
  principalSubmatrix (deblurringMajorantFull H VX VY VZ η lam δ kap μ xTilde) S
/-- Defining formula for `deblurringBlockMajorant`. -/
theorem deblurringBlockMajorant_def (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    (η lam δ kap μ : ℝ) (S : Finset (Fin N)) (xTilde : EuclideanSpace ℝ (Fin N)) :
    deblurringBlockMajorant H VX VY VZ η lam δ kap μ S xTilde =
      principalSubmatrix (deblurringMajorantFull H VX VY VZ η lam δ kap μ xTilde) S := rfl
/-- Explicit Euclidean gradient vector of `deblurringObjective` at `x`. -/
noncomputable def deblurringGrad (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (xMin xMax η lam δ kap : ℝ)
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Hᵀ *ᵥ (H *ᵥ x.ofLp - y.ofLp)) +
    (2 * η) • (x - Metric.nearestPointProj (intensityBox N xMin xMax) x) +
    WithLp.toLp 2 ((VXᵀ * Matrix.diagonal (tvWeight VX VY lam δ x) * VX +
      VYᵀ * Matrix.diagonal (tvWeight VX VY lam δ x) * VY) *ᵥ x.ofLp) +
    WithLp.toLp 2 ((2 * kap) • ((VZᵀ * VZ) *ᵥ x.ofLp))
/-- Defining formula for `deblurringGrad`. -/
theorem deblurringGrad_def (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (xMin xMax η lam δ kap : ℝ)
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    deblurringGrad H y xMin xMax η lam δ kap VX VY VZ x =
      WithLp.toLp 2 (Hᵀ *ᵥ (H *ᵥ x.ofLp - y.ofLp)) +
        (2 * η) • (x - Metric.nearestPointProj (intensityBox N xMin xMax) x) +
        WithLp.toLp 2 ((VXᵀ * Matrix.diagonal (tvWeight VX VY lam δ x) * VX +
          VYᵀ * Matrix.diagonal (tvWeight VX VY lam δ x) * VY) *ᵥ x.ofLp) +
        WithLp.toLp 2 ((2 * kap) • ((VZᵀ * VZ) *ᵥ x.ofLp)) := rfl
/-- Squared Frobenius norm `∑ i, ∑ j, (M i j)^2` of an `N × N` real matrix. -/
def matrixFrobSq (M : Matrix (Fin N) (Fin N) ℝ) : ℝ := ∑ i : Fin N, ∑ j : Fin N, (M i j) ^ 2
/-- Defining formula for `matrixFrobSq`. -/
theorem matrixFrobSq_def (M : Matrix (Fin N) (Fin N) ℝ) :
    matrixFrobSq M = ∑ i : Fin N, ∑ j : Fin N, (M i j) ^ 2 := rfl
/-- Explicit Frobenius curvature bound for the non-box terms of `deblurringObjective`. -/
noncomputable def deblurringCurvatureBound (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    (lam δ kap : ℝ) : ℝ :=
  matrixFrobSq H + (lam / δ) * (matrixFrobSq VX + matrixFrobSq VY) + 2 * kap * matrixFrobSq VZ
/-- Defining formula for `deblurringCurvatureBound`. -/
theorem deblurringCurvatureBound_def (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (lam δ kap : ℝ) :
    deblurringCurvatureBound H VX VY VZ lam δ kap = matrixFrobSq H +
      (lam / δ) * (matrixFrobSq VX + matrixFrobSq VY) + 2 * kap * matrixFrobSq VZ := rfl
/-- Explicit global gradient Lipschitz constant `2 * η + deblurringCurvatureBound ...` for
`deblurringObjective`. -/
noncomputable def deblurringLipschitzConst (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    (η lam δ kap : ℝ) : ℝ := 2 * η + deblurringCurvatureBound H VX VY VZ lam δ kap
/-- Defining formula for `deblurringLipschitzConst`. -/
theorem deblurringLipschitzConst_def (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (η lam δ kap : ℝ) :
    deblurringLipschitzConst H VX VY VZ η lam δ kap =
      2 * η + deblurringCurvatureBound H VX VY VZ lam δ kap := rfl
private lemma matrixFrobSq_nonneg (M : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ matrixFrobSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- Nonnegativity of `deblurringCurvatureBound` when `0 ≤ lam`, `0 < δ`, and `0 ≤ kap`. -/
theorem deblurringCurvatureBound_nonneg (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    {lam δ kap : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (hkap : 0 ≤ kap) :
    0 ≤ deblurringCurvatureBound H VX VY VZ lam δ kap := by
  rw [deblurringCurvatureBound_def]
  have h1 := matrixFrobSq_nonneg H; have h2 := matrixFrobSq_nonneg VX
  have h3 := matrixFrobSq_nonneg VY; have h4 := matrixFrobSq_nonneg VZ; positivity
/-- Strict positivity of `deblurringLipschitzConst` when `0 < η`, `0 ≤ lam`, `0 < δ`, `0 ≤ kap`. -/
theorem deblurringLipschitzConst_pos (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    {η lam δ kap : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (hδ : 0 < δ) (hkap : 0 ≤ kap) :
    0 < deblurringLipschitzConst H VX VY VZ η lam δ kap := by
  have hcurv := deblurringCurvatureBound_nonneg H VX VY VZ hlam hδ hkap
  rw [deblurringLipschitzConst_def]; linarith
private lemma inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin N)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', RCLike.conj_to_real, dotProduct]
private lemma dotProduct_transpose_mul_diagonal_mul_mulVec
    (M : Matrix (Fin N) (Fin N) ℝ) (w u v : Fin N → ℝ) :
    u ⬝ᵥ ((Mᵀ * Matrix.diagonal w * M) *ᵥ v) = ∑ n : Fin N, w n * (M *ᵥ u) n * (M *ᵥ v) n := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, show ∀ z n, (Matrix.diagonal w *ᵥ z) n = w n * z n from fun z n ↦ by
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal]]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma norm_toLp_mulVec_sq (M : Matrix (Fin N) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N)) :
    ‖WithLp.toLp 2 (M *ᵥ d.ofLp)‖ ^ 2 = ∑ i : Fin N, ((M *ᵥ d.ofLp) i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.norm_eq_abs, sq_abs]
private lemma energyQuad_transpose_mul_self (M : Matrix (Fin N) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) :
    Matrix.energyQuad (Mᵀ * M) d.ofLp = ‖WithLp.toLp 2 (M *ᵥ d.ofLp)‖ ^ 2 := by
  rw [Matrix.energyQuad_apply, norm_toLp_mulVec_sq]
  simpa [sq] using dotProduct_transpose_mul_diagonal_mul_mulVec M 1 d.ofLp d.ofLp
private lemma energyQuad_transpose_mul_diagonal_mul (M : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) (d : EuclideanSpace ℝ (Fin N)) :
    Matrix.energyQuad (Mᵀ * Matrix.diagonal w * M) d.ofLp =
      ∑ n : Fin N, w n * ((M *ᵥ d.ofLp) n) ^ 2 := by
  rw [Matrix.energyQuad_apply, dotProduct_transpose_mul_diagonal_mul_mulVec]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_mulVec_sq_le_matrixFrobSq_mul_norm_sq (M : Matrix (Fin N) (Fin N) ℝ)
    (d : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, ((M *ᵥ d.ofLp) i) ^ 2 ≤ matrixFrobSq M * ‖d‖ ^ 2 := by
  have hnorm : ∑ j : Fin N, (d.ofLp j) ^ 2 = ‖d‖ ^ 2 := (Finset.sum_congr rfl fun j _ ↦ by
    rw [← sq_abs, ← Real.norm_eq_abs]).trans (EuclideanSpace.norm_sq_eq d).symm
  refine (Finset.sum_le_sum fun i _ ↦
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) d.ofLp).trans_eq ?_
  rw [← Finset.sum_mul, matrixFrobSq_def, hnorm]
private lemma leastSquares_taylor_identity (M : Matrix (Fin N) (Fin N) ℝ)
    (y x z : EuclideanSpace ℝ (Fin N)) :
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 (M *ᵥ z.ofLp) - y‖ ^ 2 -
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (M *ᵥ x.ofLp) - y‖ ^ 2 -
        ⟪WithLp.toLp 2 (Mᵀ *ᵥ (M *ᵥ x.ofLp - y.ofLp)), z - x⟫_ℝ =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (M *ᵥ (z - x).ofLp)‖ ^ 2 := by
  let r : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (M *ᵥ x.ofLp) - y
  let w : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (M *ᵥ (z - x).ofLp)
  have hsplit : WithLp.toLp 2 (M *ᵥ z.ofLp) - y = r + w := by
    ext i; simp only [r, w, PiLp.add_apply, PiLp.sub_apply]
    linarith [show (M *ᵥ z.ofLp) i - (M *ᵥ x.ofLp) i = (M *ᵥ (z - x).ofLp) i by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl]
  have hadj : ⟪WithLp.toLp 2 (Mᵀ *ᵥ (M *ᵥ x.ofLp - y.ofLp)), z - x⟫_ℝ = ⟪r, w⟫_ℝ := by
    rw [inner_eq_dotProduct, inner_eq_dotProduct]
    change (Mᵀ *ᵥ r.ofLp) ⬝ᵥ (z - x).ofLp = r.ofLp ⬝ᵥ (M *ᵥ (z - x).ofLp)
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
  rw [hsplit, norm_add_sq_real, hadj]; ring
private lemma vz_grad_vec (kap : ℝ) (VZ : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    (2 * kap) • WithLp.toLp 2 (VZᵀ *ᵥ (VZ *ᵥ x.ofLp - (0 : EuclideanSpace ℝ (Fin N)).ofLp)) =
      WithLp.toLp 2 ((2 * kap) • ((VZᵀ * VZ) *ᵥ x.ofLp)) := by ext i; simp [Matrix.mulVec_mulVec]
/-- Exact subgradient lower bound and Chouzenoux half-quadratic upper bound for the smoothed
2D total-variation potential `√(u^2 + v^2 + δ^2)` (`0 < δ`). -/
theorem sqrt_tv_subgradient_and_half_quadratic_majorant {u₀ v₀ u v δ : ℝ} (hδ : 0 < δ) :
    let s₀ := Real.sqrt (u₀ ^ 2 + v₀ ^ 2 + δ ^ 2); let s := Real.sqrt (u ^ 2 + v ^ 2 + δ ^ 2)
    0 ≤ s - s₀ - ((u₀ / s₀) * (u - u₀) + (v₀ / s₀) * (v - v₀)) ∧
      s - s₀ - ((u₀ / s₀) * (u - u₀) + (v₀ / s₀) * (v - v₀)) ≤
        (1 / (2 * s₀)) * ((u - u₀) ^ 2 + (v - v₀) ^ 2) := by
  intro s₀ s; have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have hs₀_sq : s₀ ^ 2 = u₀ ^ 2 + v₀ ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  have hs_sq : s ^ 2 = u ^ 2 + v ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_⟩
  · have hcs : u₀ * u + v₀ * v + δ ^ 2 ≤ s₀ * s := by
      have hlagrange : (u₀ * u + v₀ * v + δ ^ 2) ^ 2 ≤ (s₀ * s) ^ 2 := by
        rw [mul_pow, hs₀_sq, hs_sq]; nlinarith [sq_nonneg (u₀ * v - v₀ * u),
          sq_nonneg (δ * (u - u₀)), sq_nonneg (δ * (v - v₀))]
      nlinarith [mul_nonneg hs₀_pos.le (Real.sqrt_nonneg (u ^ 2 + v ^ 2 + δ ^ 2))]
    rw [show s - s₀ - ((u₀ / s₀) * (u - u₀) + (v₀ / s₀) * (v - v₀)) =
      (s₀ * s - s₀ ^ 2 - (u₀ * (u - u₀) + v₀ * (v - v₀))) / s₀ by field_simp [hs₀_pos.ne']]
    exact div_nonneg (by nlinarith [hs₀_sq, hcs]) hs₀_pos.le
  · have hquad : 2 * s₀ * (s - s₀) ≤
        2 * u₀ * (u - u₀) + 2 * v₀ * (v - v₀) + (u - u₀) ^ 2 + (v - v₀) ^ 2 := by
      nlinarith [sq_nonneg (s - s₀), hs₀_sq, hs_sq]
    have hrew : (1 / (2 * s₀)) * ((u - u₀) ^ 2 + (v - v₀) ^ 2) -
        (s - s₀ - ((u₀ / s₀) * (u - u₀) + (v₀ / s₀) * (v - v₀))) = (2 * u₀ * (u - u₀) +
        2 * v₀ * (v - v₀) + (u - u₀) ^ 2 + (v - v₀) ^ 2 - 2 * s₀ * (s - s₀)) / (2 * s₀) := by
      field_simp [hs₀_pos.ne']; ring
    linarith [div_nonneg (sub_nonneg.mpr hquad) (by positivity : (0 : ℝ) ≤ 2 * s₀)]
private lemma tv_grad_smul (VX VY : Matrix (Fin N) (Fin N) ℝ) (lam δ : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    lam • WithLp.toLp 2 ((VXᵀ * Matrix.diagonal (tvWeight VX VY 1 δ x) * VX +
        VYᵀ * Matrix.diagonal (tvWeight VX VY 1 δ x) * VY) *ᵥ x.ofLp) =
      WithLp.toLp 2 ((VXᵀ * Matrix.diagonal (tvWeight VX VY lam δ x) * VX +
        VYᵀ * Matrix.diagonal (tvWeight VX VY lam δ x) * VY) *ᵥ x.ofLp) := by
  rw [show Matrix.diagonal (tvWeight VX VY lam δ x) =
      lam • Matrix.diagonal (tvWeight VX VY 1 δ x) by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, tvWeight_apply, div_eq_mul_inv],
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
    Matrix.smul_mulVec]; rfl
private lemma tv_term_taylor_bounds (VX VY : Matrix (Fin N) (Fin N) ℝ)
    (lam : ℝ) {δ : ℝ} (hδ : 0 < δ) (x z : EuclideanSpace ℝ (Fin N)) :
    let fTV := fun w : EuclideanSpace ℝ (Fin N) ↦
      ∑ n : Fin N, Real.sqrt (((VX *ᵥ w.ofLp) n) ^ 2 + ((VY *ᵥ w.ofLp) n) ^ 2 + δ ^ 2)
    let gTV : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2
      ((VXᵀ * Matrix.diagonal (tvWeight VX VY 1 δ x) * VX +
        VYᵀ * Matrix.diagonal (tvWeight VX VY 1 δ x) * VY) *ᵥ x.ofLp)
    (0 ≤ fTV z - fTV x - ⟪gTV, z - x⟫_ℝ ∧ fTV z - fTV x - ⟪gTV, z - x⟫_ℝ ≤
      (1 / 2 : ℝ) * ∑ n : Fin N, tvWeight VX VY 1 δ x n *
        (((VX *ᵥ (z - x).ofLp) n) ^ 2 + ((VY *ᵥ (z - x).ofLp) n) ^ 2)) ∧
    |lam * fTV z - lam * fTV x - ⟪lam • gTV, z - x⟫_ℝ| ≤
      (|lam| * (matrixFrobSq VX + matrixFrobSq VY) / (2 * δ)) * ‖z - x‖ ^ 2 := by
  intro fTV gTV
  have hinner : ⟪gTV, z - x⟫_ℝ = ∑ n : Fin N,
      (tvWeight VX VY 1 δ x n * (VX *ᵥ x.ofLp) n * (VX *ᵥ (z - x).ofLp) n +
        tvWeight VX VY 1 δ x n * (VY *ᵥ x.ofLp) n * (VY *ᵥ (z - x).ofLp) n) := by
    rw [inner_eq_dotProduct, dotProduct_comm]; dsimp only [gTV, WithLp.ofLp_toLp]
    rw [Matrix.add_mulVec, dotProduct_add,
      dotProduct_transpose_mul_diagonal_mul_mulVec VX _ _ x.ofLp,
      dotProduct_transpose_mul_diagonal_mul_mulVec VY _ _ x.ofLp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hterm : ∀ n : Fin N,
      0 ≤ Real.sqrt (((VX *ᵥ z.ofLp) n) ^ 2 + ((VY *ᵥ z.ofLp) n) ^ 2 + δ ^ 2) -
        Real.sqrt (((VX *ᵥ x.ofLp) n) ^ 2 + ((VY *ᵥ x.ofLp) n) ^ 2 + δ ^ 2) -
        (tvWeight VX VY 1 δ x n * (VX *ᵥ x.ofLp) n * (VX *ᵥ (z - x).ofLp) n +
          tvWeight VX VY 1 δ x n * (VY *ᵥ x.ofLp) n * (VY *ᵥ (z - x).ofLp) n) ∧
      Real.sqrt (((VX *ᵥ z.ofLp) n) ^ 2 + ((VY *ᵥ z.ofLp) n) ^ 2 + δ ^ 2) -
        Real.sqrt (((VX *ᵥ x.ofLp) n) ^ 2 + ((VY *ᵥ x.ofLp) n) ^ 2 + δ ^ 2) -
        (tvWeight VX VY 1 δ x n * (VX *ᵥ x.ofLp) n * (VX *ᵥ (z - x).ofLp) n +
          tvWeight VX VY 1 δ x n * (VY *ᵥ x.ofLp) n * (VY *ᵥ (z - x).ofLp) n) ≤
        (1 / 2 : ℝ) * tvWeight VX VY 1 δ x n *
          (((VX *ᵥ (z - x).ofLp) n) ^ 2 + ((VY *ᵥ (z - x).ofLp) n) ^ 2) := fun n ↦ by
    have h1 := sqrt_tv_subgradient_and_half_quadratic_majorant (u₀ := (VX *ᵥ x.ofLp) n)
      (v₀ := (VY *ᵥ x.ofLp) n) (u := (VX *ᵥ z.ofLp) n) (v := (VY *ᵥ z.ofLp) n) hδ
    have hux : (VX *ᵥ z.ofLp) n - (VX *ᵥ x.ofLp) n = (VX *ᵥ (z - x).ofLp) n := by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl
    have huy : (VY *ᵥ z.ofLp) n - (VY *ᵥ x.ofLp) n = (VY *ᵥ (z - x).ofLp) n := by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl
    dsimp only at h1 ⊢; rw [hux, huy] at h1; rw [tvWeight_apply]
    exact ⟨by convert h1.1 using 1; ring, by convert h1.2 using 1 <;> ring⟩
  have hrem_eq : fTV z - fTV x - ⟪gTV, z - x⟫_ℝ = ∑ n : Fin N,
      (Real.sqrt (((VX *ᵥ z.ofLp) n) ^ 2 + ((VY *ᵥ z.ofLp) n) ^ 2 + δ ^ 2) -
        Real.sqrt (((VX *ᵥ x.ofLp) n) ^ 2 + ((VY *ᵥ x.ofLp) n) ^ 2 + δ ^ 2) -
        (tvWeight VX VY 1 δ x n * (VX *ᵥ x.ofLp) n * (VX *ᵥ (z - x).ofLp) n +
          tvWeight VX VY 1 δ x n * (VY *ᵥ x.ofLp) n * (VY *ᵥ (z - x).ofLp) n)) := by
    dsimp only [fTV]; rw [hinner, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hlo : 0 ≤ fTV z - fTV x - ⟪gTV, z - x⟫_ℝ :=
    hrem_eq ▸ Finset.sum_nonneg fun n _ ↦ (hterm n).1
  have hhi : fTV z - fTV x - ⟪gTV, z - x⟫_ℝ ≤ (1 / 2 : ℝ) * ∑ n : Fin N,
      tvWeight VX VY 1 δ x n * (((VX *ᵥ (z - x).ofLp) n) ^ 2 + ((VY *ᵥ (z - x).ofLp) n) ^ 2) := by
    rw [hrem_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ ↦ by simpa only [mul_assoc] using (hterm n).2
  refine ⟨⟨hlo, hhi⟩, ?_⟩
  have hw_le : (1 / 2 : ℝ) * ∑ n : Fin N, tvWeight VX VY 1 δ x n *
        (((VX *ᵥ (z - x).ofLp) n) ^ 2 + ((VY *ᵥ (z - x).ofLp) n) ^ 2) ≤
      ((matrixFrobSq VX + matrixFrobSq VY) / (2 * δ)) * ‖z - x‖ ^ 2 := by
    have hsum_le : ∑ n : Fin N, tvWeight VX VY 1 δ x n *
          (((VX *ᵥ (z - x).ofLp) n) ^ 2 + ((VY *ᵥ (z - x).ofLp) n) ^ 2) ≤
        (1 / δ) * (∑ n : Fin N, ((VX *ᵥ (z - x).ofLp) n) ^ 2 +
          ∑ n : Fin N, ((VY *ᵥ (z - x).ofLp) n) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_right (tvWeight_le_div VX VY zero_le_one hδ x n) (by positivity)
    have hcomb := mul_le_mul_of_nonneg_left (add_le_add
      (sum_mulVec_sq_le_matrixFrobSq_mul_norm_sq VX (z - x))
      (sum_mulVec_sq_le_matrixFrobSq_mul_norm_sq VY (z - x))) (by positivity : 0 ≤ 1 / δ)
    linarith [show (1 / 2 : ℝ) * ((1 / δ) *
      (matrixFrobSq VX * ‖z - x‖ ^ 2 + matrixFrobSq VY * ‖z - x‖ ^ 2)) =
      ((matrixFrobSq VX + matrixFrobSq VY) / (2 * δ)) * ‖z - x‖ ^ 2 by ring]
  rw [show lam * fTV z - lam * fTV x - ⟪lam • gTV, z - x⟫_ℝ =
    lam * (fTV z - fTV x - ⟪gTV, z - x⟫_ℝ) by rw [real_inner_smul_left]; ring,
    abs_mul, abs_of_nonneg hlo]
  exact (mul_le_mul_of_nonneg_left (hhi.trans hw_le) (abs_nonneg lam)).trans_eq (by ring)
private lemma hasGradientAt_of_abs_sub_le_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ h : E, |f (x + h) - f x - ⟪g, h⟫_ℝ| ≤ K * ‖h‖ ^ 2) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : 0 < c / (K + 1))] with h hh
  have hKr : K * ‖h‖ ≤ c := (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_ball,
    dist_zero_right] using hh : ‖h‖ < c / (K + 1)).le hK).trans
    (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  rw [Real.norm_eq_abs]; exact (hb h).trans (by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hKr (norm_nonneg h))
/-- Explicit Fréchet gradient of `deblurringObjective` at `x` whenever `xMin ≤ xMax` and `0 < δ`. -/
theorem hasGradientAt_deblurringObjective (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {xMin xMax : ℝ} (η lam : ℝ) {δ : ℝ} (kap : ℝ)
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (hBox : xMin ≤ xMax) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (deblurringObjective H y xMin xMax η lam δ kap VX VY VZ)
      (deblurringGrad H y xMin xMax η lam δ kap VX VY VZ x) x := by
  have hadd : ∀ {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ} {g₁ g₂},
      HasGradientAt f₁ g₁ x → HasGradientAt f₂ g₂ x →
      HasGradientAt (fun z ↦ f₁ z + f₂ z) (g₁ + g₂) x := fun h₁ h₂ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact h₁.hasFDerivAt.add h₂.hasFDerivAt
  have hsm : ∀ (c : ℝ) {f : EuclideanSpace ℝ (Fin N) → ℝ} {g},
      HasGradientAt f g x → HasGradientAt (fun z ↦ c * f z) (c • g) x := fun c {f g} hf ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_mul c
  have hls : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (y₀ : EuclideanSpace ℝ (Fin N)),
      HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (M *ᵥ z.ofLp) - y₀‖ ^ 2)
        (WithLp.toLp 2 (Mᵀ *ᵥ (M *ᵥ x.ofLp - y₀.ofLp))) x := fun M y₀ ↦ by
    refine hasGradientAt_of_abs_sub_le_mul_norm_sq (K := (1 / 2 : ℝ) * matrixFrobSq M)
      (mul_nonneg (by norm_num) (matrixFrobSq_nonneg M)) fun h ↦ ?_
    have hid := leastSquares_taylor_identity M y₀ x (x + h); rw [add_sub_cancel_left] at hid
    rw [hid, abs_of_nonneg (by positivity), mul_assoc, norm_toLp_mulVec_sq]
    exact mul_le_mul_of_nonneg_left (sum_mulVec_sq_le_matrixFrobSq_mul_norm_sq M h) (by norm_num)
  have h2 := hsm (2 * η) (VariationalAnalysis.hasGradientAt_halfInfDistSq_of_isClosed_convex
    (nonempty_intensityBox N hBox) (isClosed_intensityBox N xMin xMax)
    (convex_intensityBox N xMin xMax) x)
  have h3 : HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦
      lam * ∑ n : Fin N, Real.sqrt (((VX *ᵥ z.ofLp) n) ^ 2 + ((VY *ᵥ z.ofLp) n) ^ 2 + δ ^ 2))
      (WithLp.toLp 2 ((VXᵀ * Matrix.diagonal (tvWeight VX VY lam δ x) * VX +
        VYᵀ * Matrix.diagonal (tvWeight VX VY lam δ x) * VY) *ᵥ x.ofLp)) x := by
    rw [← tv_grad_smul VX VY lam δ x]
    have hVx := matrixFrobSq_nonneg VX; have hVy := matrixFrobSq_nonneg VY
    refine hasGradientAt_of_abs_sub_le_mul_norm_sq
      (K := |lam| * (matrixFrobSq VX + matrixFrobSq VY) / (2 * δ)) (by positivity) fun h ↦ ?_
    simpa only [add_sub_cancel_left] using (tv_term_taylor_bounds VX VY lam hδ x (x + h)).2
  have h4_raw := hsm (2 * kap) (hls VZ 0); rw [vz_grad_vec] at h4_raw
  have h4 : HasGradientAt (fun z : EuclideanSpace ℝ (Fin N) ↦
      kap * ‖WithLp.toLp 2 (VZ *ᵥ z.ofLp)‖ ^ 2)
      (WithLp.toLp 2 ((2 * kap) • ((VZᵀ * VZ) *ᵥ x.ofLp))) x :=
    h4_raw.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by dsimp only; rw [sub_zero]; ring)
  rw [deblurringGrad_def]
  exact (hadd (hadd (hadd (hls H y) h2) h3) h4).congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    (deblurringObjective_def H y xMin xMax η lam δ kap VX VY VZ z).symm)
/-- Global differentiability of `deblurringObjective` when `xMin ≤ xMax` and `0 < δ`. -/
theorem differentiable_deblurringObjective (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {xMin xMax : ℝ} (η lam : ℝ) {δ : ℝ} (kap : ℝ)
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (hBox : xMin ≤ xMax) (hδ : 0 < δ) :
    Differentiable ℝ (deblurringObjective H y xMin xMax η lam δ kap VX VY VZ) :=
  fun x ↦ (hasGradientAt_deblurringObjective H y η lam kap VX VY VZ hBox hδ x).differentiableAt
/-- Pointwise gradient identification `gradient (deblurringObjective ...) x = deblurringGrad ... x`
whenever `xMin ≤ xMax` and `0 < δ`. -/
theorem gradient_deblurringObjective (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {xMin xMax : ℝ} (η lam : ℝ) {δ : ℝ} (kap : ℝ)
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (hBox : xMin ≤ xMax) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin N)) :
    gradient (deblurringObjective H y xMin xMax η lam δ kap VX VY VZ) x =
      deblurringGrad H y xMin xMax η lam δ kap VX VY VZ x :=
  (hasGradientAt_deblurringObjective H y η lam kap VX VY VZ hBox hδ x).gradient
private lemma energyQuad_deblurringMajorantFull (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    (η lam δ kap μ : ℝ) (x d : EuclideanSpace ℝ (Fin N)) :
    Matrix.energyQuad (deblurringMajorantFull H VX VY VZ η lam δ kap μ x) d.ofLp =
      ‖WithLp.toLp 2 (H *ᵥ d.ofLp)‖ ^ 2 + (2 * η + μ) * ‖d‖ ^ 2 +
        (∑ n : Fin N, tvWeight VX VY lam δ x n * ((VX *ᵥ d.ofLp) n) ^ 2 +
          ∑ n : Fin N, tvWeight VX VY lam δ x n * ((VY *ᵥ d.ofLp) n) ^ 2) +
        (2 * kap) * ‖WithLp.toLp 2 (VZ *ᵥ d.ofLp)‖ ^ 2 := by
  have hadd : ∀ A B : Matrix (Fin N) (Fin N) ℝ, Matrix.energyQuad (A + B) d.ofLp =
      Matrix.energyQuad A d.ofLp + Matrix.energyQuad B d.ofLp := fun _ _ ↦ by
    simp only [Matrix.energyQuad_apply, Matrix.add_mulVec, dotProduct_add]
  have hsmul : ∀ (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ),
      Matrix.energyQuad (c • A) d.ofLp = c * Matrix.energyQuad A d.ofLp := fun _ _ ↦ by
    simp only [Matrix.energyQuad_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [deblurringMajorantFull_def, hadd, hadd, hadd, hadd, energyQuad_transpose_mul_self H,
    energyQuad_smul_one, energyQuad_transpose_mul_diagonal_mul VX,
    energyQuad_transpose_mul_diagonal_mul VY, hsmul, energyQuad_transpose_mul_self VZ]; ring
private lemma deblurringObjective_taylor_bounds (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {xMin xMax η lam δ kap μ : ℝ}
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (hBox : xMin ≤ xMax) (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (hkap : 0 ≤ kap) (hμ : 0 ≤ μ) (x z : EuclideanSpace ℝ (Fin N)) :
    let f := deblurringObjective H y xMin xMax η lam δ kap VX VY VZ
    0 ≤ f z - f x - ⟪gradient f x, z - x⟫_ℝ ∧ f z ≤ f x + ⟪gradient f x, z - x⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.energyQuad
        (deblurringMajorantFull H VX VY VZ η lam δ kap μ x) (z - x).ofLp := by
  intro f; dsimp only [f]
  rw [gradient_deblurringObjective H y η lam kap VX VY VZ hBox hδ x, deblurringGrad_def,
    deblurringObjective_def, deblurringObjective_def, energyQuad_deblurringMajorantFull]
  simp only [inner_add_left]
  have h1 := leastSquares_taylor_identity H y x z
  have h1_nn : 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (H *ᵥ (z - x).ofLp)‖ ^ 2 := by positivity
  have h2 := halfInfDistSq_intensityBox_sub_bounds hBox x z
  have h2_in : (2 * η) * ⟪x - Metric.nearestPointProj (intensityBox N xMin xMax) x, z - x⟫_ℝ =
      ⟪(2 * η) • (x - Metric.nearestPointProj (intensityBox N xMin xMax) x), z - x⟫_ℝ :=
    (real_inner_smul_left _ _ _).symm
  have h3 := (tv_term_taylor_bounds VX VY lam hδ x z).1
  have h3_in : lam * ⟪WithLp.toLp 2 ((VXᵀ * Matrix.diagonal (tvWeight VX VY 1 δ x) * VX +
          VYᵀ * Matrix.diagonal (tvWeight VX VY 1 δ x) * VY) *ᵥ x.ofLp), z - x⟫_ℝ =
      ⟪WithLp.toLp 2 ((VXᵀ * Matrix.diagonal (tvWeight VX VY lam δ x) * VX +
        VYᵀ * Matrix.diagonal (tvWeight VX VY lam δ x) * VY) *ᵥ x.ofLp), z - x⟫_ℝ := by
    rw [← tv_grad_smul VX VY lam δ x, real_inner_smul_left]
  have h3_quad : lam * ((1 / 2 : ℝ) * ∑ n : Fin N, tvWeight VX VY 1 δ x n *
        (((VX *ᵥ (z - x).ofLp) n) ^ 2 + ((VY *ᵥ (z - x).ofLp) n) ^ 2)) =
      (1 / 2 : ℝ) * (∑ n : Fin N, tvWeight VX VY lam δ x n * ((VX *ᵥ (z - x).ofLp) n) ^ 2 +
        ∑ n : Fin N, tvWeight VX VY lam δ x n * ((VY *ᵥ (z - x).ofLp) n) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← mul_assoc, mul_comm lam (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    exact congrArg ((1 / 2 : ℝ) * ·)
      (Finset.sum_congr rfl fun n _ ↦ by simp only [tvWeight_apply]; ring)
  have h4 := congrArg ((2 * kap) * ·) (leastSquares_taylor_identity VZ 0 x z)
  have h4_in : (2 * kap) * ⟪WithLp.toLp 2 (VZᵀ *ᵥ (VZ *ᵥ x.ofLp - (0 : EuclideanSpace ℝ
      (Fin N)).ofLp)), z - x⟫_ℝ = ⟪WithLp.toLp 2 ((2 * kap) • ((VZᵀ * VZ) *ᵥ x.ofLp)),
      z - x⟫_ℝ := by rw [← vz_grad_vec, real_inner_smul_left]
  simp only [sub_zero] at h4
  have h4_nn : 0 ≤ kap * ‖WithLp.toLp 2 (VZ *ᵥ (z - x).ofLp)‖ ^ 2 := by positivity
  exact ⟨by linarith [mul_nonneg (by positivity : 0 ≤ 2 * η) h2.1, mul_nonneg hlam h3.1],
    by linarith [mul_le_mul_of_nonneg_left h2.2 (by positivity : 0 ≤ 2 * η),
      mul_nonneg hμ (sq_nonneg ‖z - x‖), mul_le_mul_of_nonneg_left h3.2 hlam]⟩
/-- Global convex subgradient lower bound for `deblurringObjective` when `xMin ≤ xMax`, `0 ≤ η`,
`0 ≤ lam`, `0 < δ`, and `0 ≤ kap`. -/
theorem deblurringObjective_subgradient_lower (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {xMin xMax η lam δ kap : ℝ}
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (hBox : xMin ≤ xMax) (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (hkap : 0 ≤ kap) (x z : EuclideanSpace ℝ (Fin N)) :
    0 ≤ deblurringObjective H y xMin xMax η lam δ kap VX VY VZ z -
      deblurringObjective H y xMin xMax η lam δ kap VX VY VZ x -
      ⟪gradient (deblurringObjective H y xMin xMax η lam δ kap VX VY VZ) x, z - x⟫_ℝ :=
  (deblurringObjective_taylor_bounds H y (μ := 0) VX VY VZ hBox hη hlam hδ hkap le_rfl x z).1
private lemma isHermitian_transpose_mul_diagonal_mul (M : Matrix (Fin N) (Fin N) ℝ)
    (w : Fin N → ℝ) : (Mᵀ * Matrix.diagonal w * M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
private lemma posSemidef_transpose_mul_diagonal_mul (M : Matrix (Fin N) (Fin N) ℝ)
    {w : Fin N → ℝ} (hw : ∀ n, 0 ≤ w n) : (Mᵀ * Matrix.diagonal w * M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_transpose_mul_diagonal_mul M w) fun u ↦ ?_
  rw [star_trivial, dotProduct_transpose_mul_diagonal_mul_mulVec]
  exact Finset.sum_nonneg fun n _ ↦ by rw [mul_assoc, ← sq]; exact mul_nonneg (hw n) (sq_nonneg _)
private lemma transpose_mul_diagonal_mul_le_smul_one (M : Matrix (Fin N) (Fin N) ℝ)
    {w : Fin N → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ n, w n ≤ C) :
    Mᵀ * Matrix.diagonal w * M ≤ (C * matrixFrobSq M) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((by rw [Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, Matrix.transpose_one] :
    ((C * matrixFrobSq M) • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian).sub
    (isHermitian_transpose_mul_diagonal_mul M w)) fun u ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.energyQuad_apply,
    energyQuad_smul_one (C * matrixFrobSq M) (WithLp.toLp 2 u),
    dotProduct_transpose_mul_diagonal_mul_mulVec]
  have h1 : ∑ n : Fin N, w n * (M *ᵥ u) n * (M *ᵥ u) n ≤ C * ∑ n : Fin N, ((M *ᵥ u) n) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ ↦ by
      rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right (hw n) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left
    (sum_mulVec_sq_le_matrixFrobSq_mul_norm_sq M (WithLp.toLp 2 u)) hC]
private lemma diagonal_const_eq_smul_one (c : ℝ) :
    Matrix.diagonal (fun _ : Fin N ↦ c) = c • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
/-- Uniform Loewner lower bound `(2 * η + μ) • 1 ≤ deblurringMajorantFull ... xTilde`. -/
theorem smul_one_le_deblurringMajorantFull (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    (η : ℝ) {lam : ℝ} (δ : ℝ) {kap : ℝ} (μ : ℝ) (hlam : 0 ≤ lam) (hkap : 0 ≤ kap)
    (xTilde : EuclideanSpace ℝ (Fin N)) :
    (2 * η + μ) • (1 : Matrix (Fin N) (Fin N) ℝ) ≤
      deblurringMajorantFull H VX VY VZ η lam δ kap μ xTilde := by
  rw [Matrix.le_iff, show deblurringMajorantFull H VX VY VZ η lam δ kap μ xTilde -
      (2 * η + μ) • (1 : Matrix (Fin N) (Fin N) ℝ) =
      Hᵀ * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * H +
        VXᵀ * Matrix.diagonal (tvWeight VX VY lam δ xTilde) * VX +
        VYᵀ * Matrix.diagonal (tvWeight VX VY lam δ xTilde) * VY +
        VZᵀ * Matrix.diagonal (fun _ ↦ 2 * kap) * VZ by
    rw [deblurringMajorantFull_def, diagonal_const_eq_smul_one (1 : ℝ), one_smul, Matrix.mul_one,
      diagonal_const_eq_smul_one (2 * kap), Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; abel]
  exact (((posSemidef_transpose_mul_diagonal_mul H fun _ ↦ zero_le_one).add
    (posSemidef_transpose_mul_diagonal_mul VX (tvWeight_nonneg VX VY δ hlam xTilde))).add
    (posSemidef_transpose_mul_diagonal_mul VY (tvWeight_nonneg VX VY δ hlam xTilde))).add
    (posSemidef_transpose_mul_diagonal_mul VZ fun _ ↦ by positivity)
/-- Uniform Loewner upper bound `deblurringMajorantFull ... xTilde ≤ (L + μ) • 1`. -/
theorem deblurringMajorantFull_le_smul_one (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    (η : ℝ) {lam δ kap : ℝ} (μ : ℝ) (hlam : 0 ≤ lam) (hδ : 0 < δ) (hkap : 0 ≤ kap)
    (xTilde : EuclideanSpace ℝ (Fin N)) :
    deblurringMajorantFull H VX VY VZ η lam δ kap μ xTilde ≤
      (deblurringLipschitzConst H VX VY VZ η lam δ kap + μ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have hadd_le : ∀ {A₁ B₁ A₂ B₂ : Matrix (Fin N) (Fin N) ℝ},
      A₁ ≤ B₁ → A₂ ≤ B₂ → A₁ + A₂ ≤ B₁ + B₂ := fun h1 h2 ↦ by
    rw [Matrix.le_iff] at h1 h2 ⊢; convert h1.add h2 using 1; abel
  have hH : Hᵀ * H ≤ matrixFrobSq H • 1 := by
    simpa [diagonal_const_eq_smul_one, Matrix.mul_one] using
      transpose_mul_diagonal_mul_le_smul_one H (w := fun _ ↦ (1 : ℝ)) zero_le_one (fun _ ↦ le_rfl)
  have hVZ : (2 * kap) • (VZᵀ * VZ) ≤ (2 * kap * matrixFrobSq VZ) • 1 := by
    simpa [diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using
      transpose_mul_diagonal_mul_le_smul_one VZ (w := fun _ ↦ 2 * kap) (by positivity)
        (fun _ ↦ le_rfl)
  rw [deblurringMajorantFull_def]
  refine (hadd_le (hadd_le (hadd_le (hadd_le hH le_rfl)
    (transpose_mul_diagonal_mul_le_smul_one VX (div_nonneg hlam hδ.le)
      (tvWeight_le_div VX VY hlam hδ xTilde)))
    (transpose_mul_diagonal_mul_le_smul_one VY (div_nonneg hlam hδ.le)
      (tvWeight_le_div VX VY hlam hδ xTilde))) hVZ).trans_eq ?_
  rw [deblurringLipschitzConst_def, deblurringCurvatureBound_def]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
/-- Uniform Loewner lower bound on `deblurringBlockMajorant`. -/
theorem smul_one_le_deblurringBlockMajorant (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    (η : ℝ) {lam : ℝ} (δ : ℝ) {kap : ℝ} (μ : ℝ) (hlam : 0 ≤ lam) (hkap : 0 ≤ kap)
    (S : Finset (Fin N)) (xTilde : EuclideanSpace ℝ (Fin N)) :
    (2 * η + μ) • (1 : Matrix S S ℝ) ≤
      deblurringBlockMajorant H VX VY VZ η lam δ kap μ S xTilde := by
  rw [deblurringBlockMajorant_def]
  simpa only [principalSubmatrix_smul, principalSubmatrix_one] using
    principalSubmatrix_mono (smul_one_le_deblurringMajorantFull H VX VY VZ η δ μ hlam hkap xTilde) S
/-- Uniform Loewner upper bound on `deblurringBlockMajorant`. -/
theorem deblurringBlockMajorant_le_smul_one (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    (η : ℝ) {lam δ kap : ℝ} (μ : ℝ) (hlam : 0 ≤ lam) (hδ : 0 < δ) (hkap : 0 ≤ kap)
    (S : Finset (Fin N)) (xTilde : EuclideanSpace ℝ (Fin N)) :
    deblurringBlockMajorant H VX VY VZ η lam δ kap μ S xTilde ≤
      (deblurringLipschitzConst H VX VY VZ η lam δ kap + μ) • (1 : Matrix S S ℝ) := by
  rw [deblurringBlockMajorant_def]
  simpa only [principalSubmatrix_smul, principalSubmatrix_one] using principalSubmatrix_mono
    (deblurringMajorantFull_le_smul_one H VX VY VZ η μ hlam hδ hkap xTilde) S
/-- Positive definiteness of `deblurringMajorantFull` for `0 < η`, `0 ≤ lam`, `0 ≤ kap`, `0 ≤ μ`. -/
theorem posDef_deblurringMajorantFull (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    {η lam : ℝ} (δ : ℝ) {kap μ : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (hkap : 0 ≤ kap)
    (hμ : 0 ≤ μ) (xTilde : EuclideanSpace ℝ (Fin N)) :
    (deblurringMajorantFull H VX VY VZ η lam δ kap μ xTilde).PosDef := by
  simpa only [add_sub_cancel] using (Matrix.PosDef.smul Matrix.PosDef.one
    (by linarith : 0 < 2 * η + μ)).add_posSemidef
    (Matrix.le_iff.mp (smul_one_le_deblurringMajorantFull H VX VY VZ η δ μ hlam hkap xTilde))
/-- **Global half-quadratic majorant property** for `deblurringMajorantFull`. -/
theorem isGlobalQuadraticMajorant_deblurringMajorantFull (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {xMin xMax η lam δ kap μ : ℝ}
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (hBox : xMin ≤ xMax) (hη : 0 < η) (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (hkap : 0 ≤ kap) (hμ : 0 ≤ μ) :
    IsGlobalQuadraticMajorant (deblurringObjective H y xMin xMax η lam δ kap VX VY VZ)
      (deblurringMajorantFull H VX VY VZ η lam δ kap μ) := by
  rw [isGlobalQuadraticMajorant_iff]
  exact ⟨posDef_deblurringMajorantFull H VX VY VZ δ hη hlam hkap hμ,
    fun x z ↦ (deblurringObjective_taylor_bounds H y VX VY VZ hBox hη.le hlam hδ hkap hμ x z).2⟩
/-- **Block half-quadratic majorant property** for `deblurringBlockMajorant`. -/
theorem isBlockQuadraticMajorant_deblurringBlockMajorant (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {xMin xMax η lam δ kap μ : ℝ}
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (hBox : xMin ≤ xMax) (hη : 0 < η) (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (hkap : 0 ≤ kap) (hμ : 0 ≤ μ) :
    IsBlockQuadraticMajorant (deblurringObjective H y xMin xMax η lam δ kap VX VY VZ)
      (deblurringBlockMajorant H VX VY VZ η lam δ kap μ) :=
  (isGlobalQuadraticMajorant_deblurringMajorantFull H y VX VY VZ hBox hη hlam hδ hkap
    hμ).isBlockQuadraticMajorant
/-- Global Lipschitz continuity of `gradient (deblurringObjective ...)` via Baillon–Haddad. -/
theorem lipschitzWith_gradient_deblurringObjective (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {xMin xMax η lam δ kap : ℝ}
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (hBox : xMin ≤ xMax) (hη : 0 < η) (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (hkap : 0 ≤ kap) :
    LipschitzWith (Real.toNNReal (deblurringLipschitzConst H VX VY VZ η lam δ kap))
      (gradient (deblurringObjective H y xMin xMax η lam δ kap VX VY VZ)) := by
  refine lipschitzWith_gradient_of_subgradient_and_quad_upper
    (deblurringLipschitzConst_pos H VX VY VZ hη hlam hδ hkap)
    (deblurringObjective_subgradient_lower H y VX VY VZ hBox hη.le hlam hδ hkap) fun u w ↦ ?_
  have hm := (deblurringObjective_taylor_bounds H y (μ := 0) VX VY VZ hBox hη.le hlam hδ hkap
    le_rfl u w).2
  have hhi := (Matrix.le_iff.mp (deblurringMajorantFull_le_smul_one H VX VY VZ η 0 hlam hδ hkap
    u)).energyQuad_nonneg (w - u).ofLp; rw [add_zero] at hhi
  have hq : Matrix.energyQuad (deblurringLipschitzConst H VX VY VZ η lam δ kap •
        (1 : Matrix (Fin N) (Fin N) ℝ) -
        deblurringMajorantFull H VX VY VZ η lam δ kap 0 u) (w - u).ofLp =
      deblurringLipschitzConst H VX VY VZ η lam δ kap * ‖w - u‖ ^ 2 -
        Matrix.energyQuad (deblurringMajorantFull H VX VY VZ η lam δ kap 0 u) (w - u).ofLp := by
    rw [Matrix.energyQuad_apply, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.energyQuad_apply,
      ← Matrix.energyQuad_apply, energyQuad_smul_one]
  dsimp only at hm; linarith
private def saMapOf (g : (Fin N → ℝ) → ℝ) : (Fin N → ℝ) → Unit → ℝ := fun x _ ↦ g x
private lemma isSemialgebraicMap_congr {f g : (Fin N → ℝ) → Unit → ℝ}
    (hf : TauCeti.IsSemialgebraicMap f) (h : ∀ x, f x () = g x ()) :
    TauCeti.IsSemialgebraicMap g := by
  have heq : f = g := by ext x ⟨⟩; exact h x
  rwa [← heq]
private lemma saMapOf_const (c : ℝ) : TauCeti.IsSemialgebraicMap (saMapOf (N := N) fun _ ↦ c) :=
  TauCeti.isSemialgebraicMap_const (fun _ : Unit ↦ c)
private lemma saMapOf_coord (j : Fin N) :
    TauCeti.IsSemialgebraicMap (saMapOf fun x : Fin N → ℝ ↦ x j) :=
  isSemialgebraicMap_congr (TauCeti.isSemialgebraicMap_eval (R := ℝ) (σ := Fin N) (τ := Unit)
    (fun _ ↦ MvPolynomial.X j)) fun _ ↦ by simp [saMapOf]
private lemma saMapOf_sq {f : (Fin N → ℝ) → ℝ} (hf : TauCeti.IsSemialgebraicMap (saMapOf f)) :
    TauCeti.IsSemialgebraicMap (saMapOf fun x ↦ (f x) ^ 2) :=
  isSemialgebraicMap_congr (hf.mul hf) fun x ↦ by simp [saMapOf, sq]
private lemma saMapOf_sum {ι : Type*} (s : Finset ι) {g : ι → (Fin N → ℝ) → ℝ}
    (hg : ∀ i ∈ s, TauCeti.IsSemialgebraicMap (saMapOf (g i))) :
    TauCeti.IsSemialgebraicMap (saMapOf fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isSemialgebraicMap_congr (saMapOf_const (N := N) 0) fun _ ↦ by simp [saMapOf]
  | insert a s ha ih =>
      exact isSemialgebraicMap_congr ((hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))) fun x ↦ by
          simp [saMapOf, Finset.sum_insert ha]
private lemma isSemialgebraicMap_min1D (b : ℝ) :
    TauCeti.IsSemialgebraicMap (fun (u : Unit → ℝ) (_ : Unit) ↦ min b (u ())) := by
  let T : Set (Unit → ℝ) :=
    {u | MvPolynomial.eval u (MvPolynomial.X ()) ≤ MvPolynomial.eval u (MvPolynomial.C b)}
  have hT : TauCeti.IsSemialgebraic T := TauCeti.isSemialgebraic_eval_le _ _
  rw [← TauCeti.isSemialgebraicOn_univ]
  refine TauCeti.IsSemialgebraicOn.glue (f := id) (g := fun _ _ ↦ b) (t := T)
    (TauCeti.isSemialgebraicMap_id.isSemialgebraicOn (TauCeti.isSemialgebraic_univ.inter hT))
    (TauCeti.isSemialgebraicOn_const _ (TauCeti.isSemialgebraic_univ.sdiff hT))
    (fun u ⟨_, hu⟩ ↦ by ext ⟨⟩; simpa [T, min_eq_right] using hu)
    (fun u ⟨_, hu⟩ ↦ by ext ⟨⟩; simp only [T, Set.mem_ofPred_eq, MvPolynomial.eval_X,
      MvPolynomial.eval_C, not_le] at hu; exact min_eq_left hu.le)
private lemma isSemialgebraicMap_max1D (a : ℝ) :
    TauCeti.IsSemialgebraicMap (fun (u : Unit → ℝ) (_ : Unit) ↦ max a (u ())) := by
  have heq : (fun (u : Unit → ℝ) (_ : Unit) ↦ max a (u ())) =
      -((fun (u : Unit → ℝ) (_ : Unit) ↦ min (-a) (u ())) ∘ (-id)) := by
    ext u ⟨⟩; dsimp only [Pi.neg_apply, Function.comp_apply, id]
    rcases le_total a (u ()) with h | h <;> simp [h]
  rw [heq]; exact ((isSemialgebraicMap_min1D (-a)).comp TauCeti.isSemialgebraicMap_id.neg).neg
private lemma saMapOf_sqrt {g : (Fin N → ℝ) → ℝ} (hg : TauCeti.IsSemialgebraicMap (saMapOf g))
    (hnn : ∀ x, 0 ≤ g x) : TauCeti.IsSemialgebraicMap (saMapOf fun x ↦ Real.sqrt (g x)) := by
  let S_nn : Set (Unit → ℝ) := {u | 0 ≤ MvPolynomial.eval u (MvPolynomial.X ())}
  have hsqrt1D :
      TauCeti.IsSemialgebraicOn (fun (u : Unit → ℝ) (_ : Unit) ↦ Real.sqrt (u ())) S_nn := by
    rw [TauCeti.isSemialgebraicOn_def]
    refine ⟨TauCeti.isSemialgebraic_eval_nonneg (MvPolynomial.X ()), ?_⟩
    let P_in : MvPolynomial (Unit ⊕ Unit) ℝ := MvPolynomial.X (Sum.inl ())
    let P_out : MvPolynomial (Unit ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
    convert (TauCeti.isSemialgebraic_eval_nonneg P_in).inter
      ((TauCeti.isSemialgebraic_eval_nonneg P_out).inter
        (TauCeti.isSemialgebraic_eval_eq_zero (P_out ^ 2 - P_in))) using 1
    ext z; rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp only [S_nn, P_in, P_out, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.comp_apply,
      MvPolynomial.eval_X, map_sub, map_pow]
    refine and_congr_right fun hz_nn ↦ ⟨fun heq ↦
      ⟨heq ▸ Real.sqrt_nonneg _, by rw [← heq, Real.sq_sqrt hz_nn, sub_self]⟩,
      fun ⟨hz_out, hsq⟩ ↦ by rw [← sub_eq_zero.mp hsq, Real.sqrt_sq hz_out]⟩
  rw [← TauCeti.isSemialgebraicOn_univ]
  exact hsqrt1D.comp (TauCeti.isSemialgebraicOn_univ.mpr hg) fun x _ ↦ by
    simpa [S_nn, saMapOf] using hnn x
/-- Semialgebraicity of `deblurringObjective` whenever `xMin ≤ xMax`. -/
theorem isSemialgebraicMap_deblurringObjective (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {xMin xMax : ℝ} (η lam δ kap : ℝ)
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (hBox : xMin ≤ xMax) :
    TauCeti.IsSemialgebraicMap (fun (x : Fin N → ℝ) (_ : Unit) ↦
      deblurringObjective H y xMin xMax η lam δ kap VX VY VZ (WithLp.toLp 2 x)) := by
  have hmulVec : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N),
      TauCeti.IsSemialgebraicMap (saMapOf fun x : Fin N → ℝ ↦ (M *ᵥ x) i) := fun M i ↦
    saMapOf_sum Finset.univ fun j _ ↦
      isSemialgebraicMap_congr ((saMapOf_const (M i j)).mul (saMapOf_coord j)) fun _ ↦ rfl
  have h1 : TauCeti.IsSemialgebraicMap (saMapOf fun x : Fin N → ℝ ↦
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (H *ᵥ x) - y‖ ^ 2) :=
    isSemialgebraicMap_congr ((saMapOf_const (1 / 2)).mul (saMapOf_sum Finset.univ fun i _ ↦
      saMapOf_sq (isSemialgebraicMap_congr ((hmulVec H i).sub (saMapOf_const (y.ofLp i)))
        fun _ ↦ rfl))) fun x ↦ by
      dsimp only [saMapOf, Pi.mul_apply]; congr 1; rw [EuclideanSpace.norm_sq_eq]
      exact (Finset.sum_congr rfl fun i _ ↦ by
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; rfl).symm
  have h2 : TauCeti.IsSemialgebraicMap (saMapOf fun x : Fin N → ℝ ↦
      (2 * η) * VariationalAnalysis.halfInfDistSq (intensityBox N xMin xMax) (WithLp.toLp 2 x)) :=
    isSemialgebraicMap_congr ((saMapOf_const (2 * η)).mul ((saMapOf_const (1 / 2)).mul
      (saMapOf_sum Finset.univ fun n _ ↦ saMapOf_sq (isSemialgebraicMap_congr ((saMapOf_coord n).sub
        (((isSemialgebraicMap_max1D xMin).comp (isSemialgebraicMap_min1D xMax)).comp
          (saMapOf_coord n))) fun _ ↦ rfl)))) fun x ↦ by
      dsimp only [saMapOf, Pi.mul_apply]; rw [halfInfDistSq_intensityBox hBox (WithLp.toLp 2 x)]
      rfl
  have h3 : TauCeti.IsSemialgebraicMap (saMapOf fun x : Fin N → ℝ ↦
      lam * ∑ n : Fin N, Real.sqrt (((VX *ᵥ x) n) ^ 2 + ((VY *ᵥ x) n) ^ 2 + δ ^ 2)) :=
    isSemialgebraicMap_congr ((saMapOf_const lam).mul (saMapOf_sum Finset.univ fun n _ ↦
      saMapOf_sqrt (isSemialgebraicMap_congr (((saMapOf_sq (hmulVec VX n)).add
        (saMapOf_sq (hmulVec VY n))).add (saMapOf_const (δ ^ 2))) fun _ ↦ rfl)
        fun _ ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))) fun _ ↦ rfl
  have h4 : TauCeti.IsSemialgebraicMap (saMapOf fun x : Fin N → ℝ ↦
      kap * ‖WithLp.toLp 2 (VZ *ᵥ x)‖ ^ 2) :=
    isSemialgebraicMap_congr ((saMapOf_const kap).mul (saMapOf_sum Finset.univ fun i _ ↦
      saMapOf_sq (hmulVec VZ i))) fun x ↦ by
      dsimp only [saMapOf, Pi.mul_apply]; rw [norm_toLp_mulVec_sq VZ (WithLp.toLp 2 x)]
  exact isSemialgebraicMap_congr (((h1.add h2).add h3).add h4) fun x ↦
    (deblurringObjective_def H y xMin xMax η lam δ kap VX VY VZ (WithLp.toLp 2 x)).symm
/-- Smooth semialgebraic regularity (`IsSmoothSemialgebraicObjective`) of `deblurringObjective`. -/
theorem isSmoothSemialgebraicObjective_deblurringObjective (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {xMin xMax η lam δ kap : ℝ}
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (hBox : xMin ≤ xMax) (hη : 0 < η) (hlam : 0 ≤ lam)
    (hδ : 0 < δ) (hkap : 0 ≤ kap) :
    IsSmoothSemialgebraicObjective (deblurringObjective H y xMin xMax η lam δ kap VX VY VZ)
      (deblurringLipschitzConst H VX VY VZ η lam δ kap) := by
  rw [isSmoothSemialgebraicObjective_iff]
  exact ⟨differentiable_deblurringObjective H y η lam kap VX VY VZ hBox hδ,
    ⟨0, fun _ ⟨x, h⟩ ↦ h ▸ deblurringObjective_nonneg H y xMin xMax δ hη.le hlam hkap VX VY VZ x⟩,
    isSemialgebraicMap_deblurringObjective H y η lam δ kap VX VY VZ hBox,
    deblurringLipschitzConst_pos H VX VY VZ hη hlam hδ hkap,
    lipschitzWith_gradient_deblurringObjective H y VX VY VZ hBox hη hlam hδ hkap⟩
/-- Coercivity of `deblurringObjective` (`→ +∞` along `cobounded`) for `xMin ≤ xMax`, `0 < η`. -/
theorem tendsto_deblurringObjective_cobounded_atTop (H : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {xMin xMax η lam : ℝ} (δ : ℝ) {kap : ℝ}
    (VX VY VZ : Matrix (Fin N) (Fin N) ℝ) (hBox : xMin ≤ xMax) (hη : 0 < η) (hlam : 0 ≤ lam)
    (hkap : 0 ≤ kap) :
    Tendsto (deblurringObjective H y xMin xMax η lam δ kap VX VY VZ)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin N))) atTop := by
  let S := intensityBox N xMin xMax; obtain ⟨z₀, hz₀⟩ := nonempty_intensityBox N hBox
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (isBounded_intensityBox N xMin xMax)
  have hdist_lb : ∀ x : EuclideanSpace ℝ (Fin N), ‖x‖ - R ≤ Metric.infDist x S := fun x ↦
    (Metric.le_infDist ⟨z₀, hz₀⟩).mpr fun z hz ↦ by
      rw [dist_eq_norm]; linarith [norm_sub_norm_le x z, hR z hz, le_abs_self (‖x‖ - ‖z‖)]
  have hf_lb : ∀ x : EuclideanSpace ℝ (Fin N),
      η * Metric.infDist x S ^ 2 ≤ deblurringObjective H y xMin xMax η lam δ kap VX VY VZ x :=
    fun x ↦ by
      rw [deblurringObjective_eq_infDistSq]
      have htv : 0 ≤ lam * ∑ n : Fin N, Real.sqrt (((VX *ᵥ x.ofLp) n) ^ 2 +
        ((VY *ᵥ x.ofLp) n) ^ 2 + δ ^ 2) := mul_nonneg hlam
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
      linarith [show 0 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (H *ᵥ x.ofLp) - y‖ ^ 2 by positivity,
        show 0 ≤ kap * ‖WithLp.toLp 2 (VZ *ᵥ x.ofLp)‖ ^ 2 by positivity]
  rw [Filter.tendsto_atTop]; intro B; let M : ℝ := R + Real.sqrt (max 0 B / η)
  filter_upwards [Bornology.isBounded_def.mp
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N))) (r := M))] with x hx
  have hx_gt : M < ‖x‖ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx
  have hinf_gt : Real.sqrt (max 0 B / η) < Metric.infDist x S :=
    (by dsimp only [M] at hx_gt; linarith : Real.sqrt (max 0 B / η) < ‖x‖ - R).trans_le (hdist_lb x)
  have hsq_gt : max 0 B / η < Metric.infDist x S ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_lt
    (by nlinarith [Real.sqrt_nonneg (max 0 B / η), Metric.infDist_nonneg (x := x) (s := S)])
  exact (by linarith [le_max_right 0 B, mul_comm (Metric.infDist x S ^ 2) η,
    (div_lt_iff₀ hη).mp hsq_gt] : B ≤ η * Metric.infDist x S ^ 2).trans (hf_lb x)
private lemma gammaMatrix_deblurringBlockMajorant_bounds
    (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ) {η lam δ kap μ : ℝ}
    (hη : 0 < η) (hlam : 0 ≤ lam) (hδ : 0 < δ) (hkap : 0 ≤ kap) (hμ : 0 ≤ μ)
    (S : Finset (Fin N)) (xRead xCur : EuclideanSpace ℝ (Fin N)) :
    let L := deblurringLipschitzConst H VX VY VZ η lam δ kap
    let Ccurv := deblurringCurvatureBound H VX VY VZ lam δ kap
    ((μ - Ccurv + 2 * η) / 2) • (1 : Matrix S S ℝ) ≤
        gammaMatrix (deblurringBlockMajorant H VX VY VZ η lam δ kap μ) S xRead xCur ∧
      gammaMatrix (deblurringBlockMajorant H VX VY VZ η lam δ kap μ) S xRead xCur ≤
        (L + μ) • (1 : Matrix S S ℝ) ∧
      deblurringBlockMajorant H VX VY VZ η lam δ kap μ S xRead ≤ (L + μ) • (1 : Matrix S S ℝ) := by
  intro L Ccurv; let AR := deblurringBlockMajorant H VX VY VZ η lam δ kap μ S xRead
  let AC := deblurringBlockMajorant H VX VY VZ η lam δ kap μ S xCur
  have hRead_lo := Matrix.le_iff.mp
    (smul_one_le_deblurringBlockMajorant H VX VY VZ η δ μ hlam hkap S xRead)
  have hRead_hi := deblurringBlockMajorant_le_smul_one H VX VY VZ η μ hlam hδ hkap S xRead
  have hCur_hi := Matrix.le_iff.mp
    (deblurringBlockMajorant_le_smul_one H VX VY VZ η μ hlam hδ hkap S xCur)
  have hCur_psd : AC.PosSemidef := (posDef_principalSubmatrix
    (posDef_deblurringMajorantFull H VX VY VZ δ hη hlam hkap hμ xCur) S).posSemidef
  refine ⟨?_, ?_, hRead_hi⟩
  · rw [Matrix.le_iff, show gammaMatrix (deblurringBlockMajorant H VX VY VZ η lam δ kap μ) S xRead
        xCur - ((μ - Ccurv + 2 * η) / 2) • (1 : Matrix S S ℝ) =
        (AR - (2 * η + μ) • 1) + (1 / 2 : ℝ) • ((L + μ) • 1 - AC) by
      rw [gammaMatrix_def]; dsimp only [AR, AC, L, Ccurv]; rw [deblurringLipschitzConst_def]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
    exact hRead_lo.add (hCur_hi.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  · rw [Matrix.le_iff, show (L + μ) • (1 : Matrix S S ℝ) -
        gammaMatrix (deblurringBlockMajorant H VX VY VZ η lam δ kap μ) S xRead xCur =
        ((L + μ) • 1 - AR) + (1 / 2 : ℝ) • AC by rw [gammaMatrix_def]; dsimp only [AR, AC]; abel]
    exact (Matrix.le_iff.mp hRead_hi).add (hCur_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
/-- Uniform `HasMajorantCurvatureSqrt` (`L√τ` regime) for `deblurringBlockMajorant`. -/
theorem hasMajorantCurvatureSqrt_deblurringBlockMajorant (H VX VY VZ : Matrix (Fin N) (Fin N) ℝ)
    {η lam δ kap μ : ℝ} {τ : ℕ} (hη : 0 < η) (hlam : 0 ≤ lam) (hδ : 0 < δ) (hkap : 0 ≤ kap)
    (hμ_nn : 0 ≤ μ)
    (hμ : deblurringCurvatureBound H VX VY VZ lam δ kap +
      2 * deblurringLipschitzConst H VX VY VZ η lam δ kap * Real.sqrt τ - 2 * η < μ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (δSeq : ℕ → Fin N → ℕ) (S_upd : ℕ → Finset (Fin N)) :
    let L := deblurringLipschitzConst H VX VY VZ η lam δ kap
    let Ccurv := deblurringCurvatureBound H VX VY VZ lam δ kap
    HasMajorantCurvatureSqrt (deblurringBlockMajorant H VX VY VZ η lam δ kap μ) x δSeq S_upd L τ
      ((μ - (Ccurv + 2 * L * Real.sqrt τ - 2 * η)) / 2) (L + μ) := by
  intro L Ccurv; have hL_pos : 0 < L := deblurringLipschitzConst_pos H VX VY VZ hη hlam hδ hkap
  rw [hasMajorantCurvatureSqrt_iff]
  refine ⟨by dsimp only [L, Ccurv]; linarith, by linarith, fun k ↦ ?_⟩
  simpa only [show L * Real.sqrt τ + (μ - (Ccurv + 2 * L * Real.sqrt τ - 2 * η)) / 2 =
    (μ - Ccurv + 2 * η) / 2 by ring] using gammaMatrix_deblurringBlockMajorant_bounds H VX VY VZ hη
    hlam hδ hkap hμ_nn (S_upd k) (delayedReadVec x δSeq k) (x k)
end MajorantAndRegularity

/-! ### 4. Z-Slice Partitioning, End-to-End Convergence, and Concrete `2 × 2 × 2` Instantiation -/

section ZSliceAndConvergence
/-- Coordinate block for horizontal Z-slice `iz : Fin N_Z` of an `N_X × N_Y × N_Z` volume. -/
def zSliceBlock (N_X N_Y N_Z : ℕ) (iz : Fin N_Z) : Finset (Fin (N_X * N_Y * N_Z)) :=
  Finset.univ.filter fun n ↦ ((voxelEquiv N_X N_Y N_Z).symm n).2.2 = iz
/-- Defining formula for `zSliceBlock`. -/
theorem zSliceBlock_def (N_X N_Y N_Z : ℕ) (iz : Fin N_Z) : zSliceBlock N_X N_Y N_Z iz =
    Finset.univ.filter fun n ↦ ((voxelEquiv N_X N_Y N_Z).symm n).2.2 = iz := rfl
/-- Membership characterization for `zSliceBlock`. -/
@[simp, grind =] theorem mem_zSliceBlock_iff {N_X N_Y N_Z : ℕ} {iz : Fin N_Z}
    {n : Fin (N_X * N_Y * N_Z)} :
    n ∈ zSliceBlock N_X N_Y N_Z iz ↔ ((voxelEquiv N_X N_Y N_Z).symm n).2.2 = iz := by
  simp [zSliceBlock_def]
/-- Voxel-coordinate membership characterization for `zSliceBlock`. -/
@[grind =] theorem voxelEquiv_mem_zSliceBlock_iff (N_X N_Y N_Z : ℕ)
    (ix : Fin N_X) (iy : Fin N_Y) (iz₁ iz₂ : Fin N_Z) :
    voxelEquiv N_X N_Y N_Z (ix, iy, iz₁) ∈ zSliceBlock N_X N_Y N_Z iz₂ ↔ iz₁ = iz₂ := by simp
/-- Distinct Z-slices form disjoint coordinate blocks. -/
theorem disjoint_zSliceBlock {N_X N_Y N_Z : ℕ} {iz₁ iz₂ : Fin N_Z} (hne : iz₁ ≠ iz₂) :
    Disjoint (zSliceBlock N_X N_Y N_Z iz₁) (zSliceBlock N_X N_Y N_Z iz₂) := by
  rw [Finset.disjoint_left]; intro n h1 h2; rw [mem_zSliceBlock_iff] at h1 h2
  exact hne (h1.symm.trans h2)
/-- The family `zSliceBlock N_X N_Y N_Z` satisfies `PairwiseDisjointBlocks`. -/
theorem pairwiseDisjointBlocks_zSliceBlock (N_X N_Y N_Z : ℕ) :
    PairwiseDisjointBlocks (zSliceBlock N_X N_Y N_Z) := by
  rw [pairwiseDisjointBlocks_iff]; intro _ _ hne; exact disjoint_zSliceBlock hne
/-- The union of all Z-slice blocks covers `Fin (N_X * N_Y * N_Z)`. -/
theorem biUnion_zSliceBlock_eq_univ (N_X N_Y N_Z : ℕ) :
    (Finset.univ : Finset (Fin N_Z)).biUnion (zSliceBlock N_X N_Y N_Z) = Finset.univ := by
  ext n; simp
/-- Sequential Z-slice selection satisfies `HasEssentialCyclicBlocks` with `B = N_Z - 1`. -/
theorem hasEssentialCyclicBlocks_zSliceBlock_mod (N_X N_Y : ℕ) {N_Z : ℕ} (hNZ : 0 < N_Z) :
    HasEssentialCyclicBlocks
      (fun k ↦ zSliceBlock N_X N_Y N_Z ⟨k % N_Z, Nat.mod_lt k hNZ⟩) (N_Z - 1) := by
  rw [hasEssentialCyclicBlocks_iff]; intro k n _
  let iz : Fin N_Z := ((voxelEquiv N_X N_Y N_Z).symm n).2.2
  let r : ℕ := (iz.1 + N_Z - k % N_Z) % N_Z
  have hr_lt : r < N_Z := Nat.mod_lt _ hNZ
  refine Finset.mem_biUnion.mpr ⟨k + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [mem_zSliceBlock_iff]; apply Fin.ext; dsimp only [r]
  have hkm : k % N_Z < N_Z := Nat.mod_lt k hNZ
  rw [show (k + (iz.1 + N_Z - k % N_Z) % N_Z) % N_Z = (k % N_Z + (iz.1 + N_Z - k % N_Z)) % N_Z by
    simp [Nat.add_mod], show k % N_Z + (iz.1 + N_Z - k % N_Z) = iz.1 + N_Z by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt iz.2]
/-- **End-to-End 3D Image Deblurring `BD3MG` Convergence Theorem**: for any 3D volume dimensions
`N_X, N_Y, N_Z`, linear blur operator `H`, observation `y`, intensity bounds `xMin ≤ xMax`,
positive weights `0 < η`, `0 ≤ lam`, `0 < δ`, `0 ≤ kap`, discrete 3D gradients
`discreteGradX, discreteGradY, discreteGradZ`, damping `μ` above the `L√τ` curvature-delay
threshold, and any valid asynchronous `MasterState` trace with latency `≤ τ` and
`HasEssentialCyclicBlocks _ B`, the iterates have summable steps and converge globally to a
stationary point of `deblurringObjective`. -/
theorem deblurring_masterState_bd3mg_summable_and_tendsto_stationary
    {N_X N_Y N_Z C τ B : ℕ} (H : Matrix (Fin (N_X * N_Y * N_Z)) (Fin (N_X * N_Y * N_Z)) ℝ)
    (y x0 : EuclideanSpace ℝ (Fin (N_X * N_Y * N_Z)))
    {blocks0 : Fin C → Finset (Fin (N_X * N_Y * N_Z))}
    {state : ℕ → MasterState (N_X * N_Y * N_Z) C}
    {cSeq : ℕ → Fin C} {SNext : ℕ → Finset (Fin (N_X * N_Y * N_Z))} {xMin xMax η lam δ kap μ : ℝ}
    (hBox : xMin ≤ xMax) (hη : 0 < η) (hlam : 0 ≤ lam) (hδ : 0 < δ) (hkap : 0 ≤ kap) (hμ_nn : 0 ≤ μ)
    (hμ : deblurringCurvatureBound H (discreteGradX N_X N_Y N_Z) (discreteGradY N_X N_Y N_Z)
        (discreteGradZ N_X N_Y N_Z) lam δ kap +
      2 * deblurringLipschitzConst H (discreteGradX N_X N_Y N_Z) (discreteGradY N_X N_Y N_Z)
        (discreteGradZ N_X N_Y N_Z) η lam δ kap * Real.sqrt τ - 2 * η < μ)
    (hdisj0 : PairwiseDisjointBlocks blocks0) (hinit : state 0 = initMasterState x0 blocks0)
    (hstep : ∀ k, state (k + 1) = masterStep
      (deblurringObjective H y xMin xMax η lam δ kap (discreteGradX N_X N_Y N_Z)
        (discreteGradY N_X N_Y N_Z) (discreteGradZ N_X N_Y N_Z))
      (deblurringBlockMajorant H (discreteGradX N_X N_Y N_Z) (discreteGradY N_X N_Y N_Z)
        (discreteGradZ N_X N_Y N_Z) η lam δ kap μ) (state k) (cSeq k) (SNext k))
    (hS : ∀ k, SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k)))
    (hlat : ∀ k, (state k).iter - (state k).dispatchIter (cSeq k) ≤ τ)
    (hCyc : HasEssentialCyclicBlocks (fun k ↦ (state k).blocks (cSeq k)) B) :
    Summable (fun k ↦ ‖(state (k + 1)).x - (state k).x‖) ∧
      ∃ xStar, Tendsto (fun k ↦ (state k).x) atTop (𝓝 xStar) ∧
        gradient (deblurringObjective H y xMin xMax η lam δ kap (discreteGradX N_X N_Y N_Z)
          (discreteGradY N_X N_Y N_Z) (discreteGradZ N_X N_Y N_Z)) xStar = 0 :=
  masterState_bd3mg_summable_and_tendsto_stationary_of_coercive
    (isSmoothSemialgebraicObjective_deblurringObjective H y _ _ _ hBox hη hlam hδ hkap)
    (tendsto_deblurringObjective_cobounded_atTop H y δ _ _ _ hBox hη hlam hkap)
    (isBlockQuadraticMajorant_deblurringBlockMajorant H y _ _ _ hBox hη hlam hδ hkap hμ_nn)
    hdisj0 hinit hstep hS hlat hCyc (hasMajorantCurvatureSqrt_deblurringBlockMajorant H _ _ _
      hη hlam hδ hkap hμ_nn hμ _ (masterDispatchDelay state cSeq) _)
private lemma matrixFrobSq_le_of_entry_sq_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} {B : ℝ}
    (hB : ∀ i j, (M i j) ^ 2 ≤ B) : matrixFrobSq M ≤ (N : ℝ) * ((N : ℝ) * B) := by
  rw [matrixFrobSq_def]
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hB i j).trans_eq (by simp)
private def concreteDepthBlur : Matrix (Fin (2 * 2 * 2)) (Fin (2 * 2 * 2)) ℝ :=
  Matrix.of fun i j ↦ let p := (voxelEquiv 2 2 2).symm i
    if p.2.2 = 0 then if j = i then 1 else 0 else (if j = i then 2 else 0) +
      (if j = voxelEquiv 2 2 2 (⟨1 - p.1.1, by omega⟩, p.2.1, p.2.2) then 1 else 0)
private lemma concreteDepthBlur_majorant_entry (u : EuclideanSpace ℝ (Fin (2 * 2 * 2))) :
    let i₀ := voxelEquiv 2 2 2 (0, 0, 0); let i₁ := voxelEquiv 2 2 2 (1, 0, 0)
    deblurringMajorantFull concreteDepthBlur (discreteGradX 2 2 2) (discreteGradY 2 2 2)
      (discreteGradZ 2 2 2) 1 1 1 1 3000 u i₀ i₁ =
      -tvWeight (discreteGradX 2 2 2) (discreteGradY 2 2 2) 1 1 u i₀ := by
  intro i₀ i₁
  have hdiag : ∀ (M : Matrix (Fin (2 * 2 * 2)) (Fin (2 * 2 * 2)) ℝ) (w : Fin (2 * 2 * 2) → ℝ),
      (Mᵀ * Matrix.diagonal w * M) i₀ i₁ = ∑ p : Fin 2 × Fin 2 × Fin 2,
        M (voxelEquiv 2 2 2 p) i₀ * w (voxelEquiv 2 2 2 p) * M (voxelEquiv 2 2 2 p) i₁ :=
    fun M w ↦ by rw [Matrix.mul_apply, ← (voxelEquiv 2 2 2).sum_comp]; exact
      Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_apply]; simp [Matrix.diagonal]
  have hHH : (concreteDepthBlurᵀ * concreteDepthBlur) i₀ i₁ = 0 := by
    rw [Matrix.mul_apply, ← (voxelEquiv 2 2 2).sum_comp]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, concreteDepthBlur, i₀, i₁]
  have hVX : ((discreteGradX 2 2 2)ᵀ * Matrix.diagonal (tvWeight (discreteGradX 2 2 2)
      (discreteGradY 2 2 2) 1 1 u) * discreteGradX 2 2 2) i₀ i₁ =
      -tvWeight (discreteGradX 2 2 2) (discreteGradY 2 2 2) 1 1 u i₀ := by
    rw [hdiag]; simp [Fintype.sum_prod_type, Fin.sum_univ_two, discreteGradX_def, i₀, i₁]
  have hVY : ((discreteGradY 2 2 2)ᵀ * Matrix.diagonal (tvWeight (discreteGradX 2 2 2)
      (discreteGradY 2 2 2) 1 1 u) * discreteGradY 2 2 2) i₀ i₁ = 0 := by
    rw [hdiag]; simp [Fintype.sum_prod_type, Fin.sum_univ_two, discreteGradY_def, i₀, i₁]
  have hVZ : ((discreteGradZ 2 2 2)ᵀ * discreteGradZ 2 2 2) i₀ i₁ = 0 := by
    rw [Matrix.mul_apply, ← (voxelEquiv 2 2 2).sum_comp]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, discreteGradZ_def, i₀, i₁]
  rw [deblurringMajorantFull_def]; simp [hHH, show (1 : Matrix (Fin (2 * 2 * 2))
    (Fin (2 * 2 * 2)) ℝ) i₀ i₁ = 0 by simp [i₀, i₁], hVX, hVY, hVZ]
/-- **Concrete non-degenerate `2 × 2 × 2` (`N = 8, C = 2, τ = 1, B = 1`) intended-domain
instantiation**: two asynchronous workers on `zSliceBlock 2 2 2 0/1` execute `BD3MG` with latency
`τ = 1`, depth-variant blur `H`, anisotropic state-dependent majorant, `(state 1).x ≠ (state 0).x`,
summable step lengths, and global convergence to a stationary volume `xStar`. -/
theorem exists_concrete_3d_deblurring_bd3mg_convergence :
    ∃ (H : Matrix (Fin (2 * 2 * 2)) (Fin (2 * 2 * 2)) ℝ)
      (y x0 : EuclideanSpace ℝ (Fin (2 * 2 * 2))) (μ : ℝ)
      (state : ℕ → MasterState (2 * 2 * 2) 2) (cSeq : ℕ → Fin 2)
      (SNext : ℕ → Finset (Fin (2 * 2 * 2))),
      let VX := discreteGradX 2 2 2; let VY := discreteGradY 2 2 2; let VZ := discreteGradZ 2 2 2
      let f := deblurringObjective H y 0 1 1 1 1 1 VX VY VZ
      let A := deblurringBlockMajorant H VX VY VZ 1 1 1 1 μ
      0 < μ ∧ state 0 = initMasterState x0 (zSliceBlock 2 2 2) ∧
      (∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k)) ∧
      (∀ k, SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k))) ∧
      (∀ k, (state k).iter - (state k).dispatchIter (cSeq k) ≤ 1) ∧
      (state 1).iter - (state 1).dispatchIter (cSeq 1) = 1 ∧
      HasEssentialCyclicBlocks (fun k ↦ (state k).blocks (cSeq k)) 1 ∧
      (H *ᵥ (fun _ ↦ (1 : ℝ))) (voxelEquiv 2 2 2 (0, 0, 0)) ≠
        (H *ᵥ (fun _ ↦ (1 : ℝ))) (voxelEquiv 2 2 2 (0, 0, 1)) ∧
      (∀ α : ℝ, deblurringMajorantFull H VX VY VZ 1 1 1 1 μ 0 ≠ α • 1) ∧
      (∃ u₁ u₂ : EuclideanSpace ℝ (Fin (2 * 2 * 2)),
        deblurringMajorantFull H VX VY VZ 1 1 1 1 μ u₁ ≠
          deblurringMajorantFull H VX VY VZ 1 1 1 1 μ u₂) ∧
      (state 1).x ≠ (state 0).x ∧ Summable (fun k ↦ ‖(state (k + 1)).x - (state k).x‖) ∧
      ∃ xStar, Tendsto (fun k ↦ (state k).x) atTop (𝓝 xStar) ∧ gradient f xStar = 0 := by
  let H := concreteDepthBlur; let VX := discreteGradX 2 2 2
  let VY := discreteGradY 2 2 2; let VZ := discreteGradZ 2 2 2
  let i₀ := voxelEquiv 2 2 2 (0, 0, 0); let i₁ := voxelEquiv 2 2 2 (1, 0, 0)
  let y : EuclideanSpace ℝ (Fin (2 * 2 * 2)) := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  let x0 : EuclideanSpace ℝ (Fin (2 * 2 * 2)) := 0; let μ : ℝ := 3000
  let f := deblurringObjective H y 0 1 1 1 1 1 VX VY VZ
  let A := deblurringBlockMajorant H VX VY VZ 1 1 1 1 μ
  let cSeq : ℕ → Fin 2 := fun k ↦ ⟨k % 2, Nat.mod_lt k (by decide)⟩
  let SNext : ℕ → Finset (Fin (2 * 2 * 2)) := fun k ↦ zSliceBlock 2 2 2 (cSeq k)
  let state : ℕ → MasterState (2 * 2 * 2) 2 := fun k ↦ Nat.rec
    (initMasterState x0 (zSliceBlock 2 2 2)) (fun m st ↦ masterStep f A st (cSeq m) (SNext m)) k
  have hstep : ∀ k, state (k + 1) = masterStep f A (state k) (cSeq k) (SNext k) := fun _ ↦ rfl
  have hblocks : ∀ k, (state k).blocks = zSliceBlock 2 2 2 := fun k ↦ by
    induction k with
    | zero => exact initMasterState_blocks x0 (zSliceBlock 2 2 2)
    | succ k ih => rw [hstep k, masterStep_blocks, ih, masterUpdateBlocks_def]; exact
        Function.update_eq_self (cSeq k) (zSliceBlock 2 2 2)
  have hS : ∀ k,
      SNext k ⊆ Finset.univ \ (activeUnion (state k).blocks \ (state k).blocks (cSeq k)) :=
    fun k n hn ↦ by rw [hblocks k]; dsimp only [SNext] at hn; simp [hn]
  have hdisp_inv : ∀ k, (state k).iter = k ∧
      (state k).dispatchIter ⟨(k + 1) % 2, Nat.mod_lt _ (by decide)⟩ = k ∧
      (state k).dispatchIter (cSeq k) = k - 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨hiter, hnext, _⟩
      refine ⟨by rw [hstep k, masterStep_iter, hiter], ?_, ?_⟩
      · rw [show (⟨(k + 1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = cSeq k from
          Fin.ext (by dsimp only [cSeq]; omega), hstep k, masterStep_def]
        dsimp only; rw [Function.update_self, hiter]
      · have hc_ne : cSeq (k + 1) ≠ cSeq k := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp only [cSeq] at hv; omega
        rw [hstep k, masterStep_def]; dsimp only; rw [Function.update_of_ne hc_ne, hnext]; omega
  have hlat : ∀ k, (state k).iter - (state k).dispatchIter (cSeq k) ≤ 1 := fun k ↦ by
    rw [(hdisp_inv k).1, (hdisp_inv k).2.2]; omega
  have hlat1 : (state 1).iter - (state 1).dispatchIter (cSeq 1) = 1 := by
    rw [(hdisp_inv 1).1, (hdisp_inv 1).2.2]
  have hSupd_eq : (fun k ↦ (state k).blocks (cSeq k)) =
      (fun k ↦ zSliceBlock 2 2 2 ⟨k % 2, Nat.mod_lt k (by decide)⟩) := by ext k n; rw [hblocks k]
  have hCyc : HasEssentialCyclicBlocks (fun k ↦ (state k).blocks (cSeq k)) 1 :=
    hSupd_eq ▸ hasEssentialCyclicBlocks_zSliceBlock_mod 2 2 (by decide)
  have hfrobH : matrixFrobSq H ≤ 576 := (matrixFrobSq_le_of_entry_sq_le (B := 9) fun i j ↦ by
    dsimp only [H, concreteDepthBlur]; rw [Matrix.of_apply]; split_ifs <;> norm_num).trans_eq
      (by norm_num)
  have hfrobX : matrixFrobSq VX ≤ 64 := (matrixFrobSq_le_of_entry_sq_le (B := 1) fun i j ↦ by
    dsimp only [VX]; rw [discreteGradX_def, Matrix.of_apply]; dsimp only; split_ifs <;>
      norm_num).trans_eq (by norm_num)
  have hfrobY : matrixFrobSq VY ≤ 64 := (matrixFrobSq_le_of_entry_sq_le (B := 1) fun i j ↦ by
    dsimp only [VY]; rw [discreteGradY_def, Matrix.of_apply]; dsimp only; split_ifs <;>
      norm_num).trans_eq (by norm_num)
  have hfrobZ : matrixFrobSq VZ ≤ 64 := (matrixFrobSq_le_of_entry_sq_le (B := 1) fun i j ↦ by
    dsimp only [VZ]; rw [discreteGradZ_def, Matrix.of_apply]; dsimp only; split_ifs <;>
      norm_num).trans_eq (by norm_num)
  have hμ_thresh : deblurringCurvatureBound H VX VY VZ 1 1 1 +
      2 * deblurringLipschitzConst H VX VY VZ 1 1 1 1 * Real.sqrt (1 : ℕ) - 2 * 1 < μ := by
    rw [Nat.cast_one, Real.sqrt_one, deblurringLipschitzConst_def, deblurringCurvatureBound_def]
    dsimp only [μ]; linarith
  have hdepth : (H *ᵥ (fun _ ↦ (1 : ℝ))) (voxelEquiv 2 2 2 (0, 0, 0)) ≠
      (H *ᵥ (fun _ ↦ (1 : ℝ))) (voxelEquiv 2 2 2 (0, 0, 1)) := by
    rw [show (H *ᵥ (fun _ ↦ (1 : ℝ))) (voxelEquiv 2 2 2 (0, 0, 0)) = 1 by
      dsimp only [H, concreteDepthBlur]; simp [Matrix.mulVec, dotProduct],
      show (H *ᵥ (fun _ ↦ (1 : ℝ))) (voxelEquiv 2 2 2 (0, 0, 1)) = 3 by
        dsimp only [H, concreteDepthBlur]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply,
          voxelEquiv_symm_apply, one_ne_zero, ↓reduceIte, mul_one, Finset.sum_add_distrib]
        norm_num]; norm_num
  have haniso : ∀ α : ℝ, deblurringMajorantFull H VX VY VZ 1 1 1 1 μ 0 ≠ α • 1 := fun α hEq ↦ by
    have hent := congrArg (fun M ↦ M i₀ i₁) hEq; have hm := concreteDepthBlur_majorant_entry 0
    dsimp only at hm; rw [hm, tvWeight_apply] at hent; simp [i₀, i₁] at hent
  have hstate_dep : ∃ u₁ u₂ : EuclideanSpace ℝ (Fin (2 * 2 * 2)),
      deblurringMajorantFull H VX VY VZ 1 1 1 1 μ u₁ ≠
        deblurringMajorantFull H VX VY VZ 1 1 1 1 μ u₂ := by
    let u₂ : EuclideanSpace ℝ (Fin (2 * 2 * 2)) := WithLp.toLp 2 (Pi.single i₁ (1 : ℝ))
    refine ⟨0, u₂, fun hEq ↦ ?_⟩
    have hent := congrArg (fun M ↦ M i₀ i₁) hEq
    have hm0 := concreteDepthBlur_majorant_entry 0; have hm2 := concreteDepthBlur_majorant_entry u₂
    dsimp only at hm0 hm2; rw [hm0, hm2, tvWeight_apply, tvWeight_apply] at hent
    have hvx2 : (VX *ᵥ u₂.ofLp) i₀ = 1 := by
      dsimp only [VX, i₀, u₂]; rw [discreteGradX_mulVec_voxelEquiv]; simp [i₁]
    have hvy2 : (VY *ᵥ u₂.ofLp) i₀ = 0 := by
      dsimp only [VY, i₀, u₂]; rw [discreteGradY_mulVec_voxelEquiv]; simp [i₁]
    rw [hvx2, hvy2] at hent; simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow, zero_add,
      Real.sqrt_one, div_one, neg_inj] at hent
    have hsq2 : Real.sqrt (1 + 1) = 1 := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt (1 + 1 : ℝ)).ne'] at hent
      linarith
    have h2eq1 := congrArg (· ^ 2) hsq2; rw [Real.sq_sqrt (by norm_num)] at h2eq1; norm_num at h2eq1
  have hstep1_ne : (state 1).x ≠ (state 0).x := by
    let S₀ := zSliceBlock 2 2 2 0
    have hgrad0 : (gradient f 0).ofLp i₀ = -1 := by
      dsimp only [f]
      rw [gradient_deblurringObjective H y 1 1 1 VX VY VZ zero_le_one zero_lt_one 0,
        deblurringGrad_def]
      have hproj0 : Metric.nearestPointProj (intensityBox (2 * 2 * 2) 0 1) 0 = 0 := by
        rw [nearestPointProj_intensityBox zero_le_one]; ext n; simp
      have hHt_y : (Hᵀ *ᵥ -y.ofLp) i₀ = -1 := by
        simp only [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.neg_apply, mul_neg,
          Finset.sum_neg_distrib]
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]; dsimp only [H, concreteDepthBlur, i₀]; simp
      simp [hproj0, hHt_y]
    have hbg_ne : ‖blockGrad f S₀ 0‖ ≠ 0 := by
      rw [norm_ne_zero_iff]; intro h0
      have hc := congr_fun (congrArg WithLp.ofLp h0)
        ⟨i₀, by dsimp only [S₀, i₀]; rw [voxelEquiv_mem_zSliceBlock_iff]⟩
      rw [blockGrad_ofLp, hgrad0] at hc; norm_num at hc
    let L := deblurringLipschitzConst H VX VY VZ 1 1 1 1
    have hL_pos : 0 < L := deblurringLipschitzConst_pos H VX VY VZ zero_lt_one zero_le_one
      zero_lt_one zero_le_one
    have hA_pd : (A S₀ 0).PosDef := posDef_principalSubmatrix (posDef_deblurringMajorantFull H VX
      VY VZ 1 zero_lt_one zero_le_one zero_le_one (by dsimp [μ]; norm_num) 0) S₀
    have hA_hi : A S₀ 0 ≤ (L + μ) • 1 :=
      deblurringBlockMajorant_le_smul_one H VX VY VZ 1 μ zero_le_one zero_lt_one zero_le_one S₀ 0
    have hbd := norm_blockGrad_le_mul_norm_bd3mgWorkerStep (f := f) hA_pd hA_hi
      (by dsimp [μ]; linarith) 0 0
    have hd_pos : 0 < ‖bd3mgWorkerStep f S₀ (A S₀ 0) 0 0‖ := by
      by_contra hle; push Not at hle; rw [le_antisymm hle (norm_nonneg _), mul_zero] at hbd
      exact hbg_ne (le_antisymm hbd (norm_nonneg _))
    have hx1 : (state 1).x - (state 0).x = blockEmbed S₀ (bd3mgWorkerStep f S₀ (A S₀ 0) 0 0) := by
      have hs0 : state 0 = initMasterState 0 (zSliceBlock 2 2 2) := rfl
      rw [show (1 : ℕ) = 0 + 1 from rfl, hstep 0, hs0, masterStep_def]; dsimp only [cSeq]
      simp [initMasterState_blocks, initMasterState_xSent, initMasterState_memSent,
        initMasterState_x, blockUpdate_def, S₀]
    intro heq; have hnorm0 : ‖(state 1).x - (state 0).x‖ = 0 := by rw [heq, sub_self, norm_zero]
    rw [hx1, norm_blockEmbed] at hnorm0; linarith
  have hconv := deblurring_masterState_bd3mg_summable_and_tendsto_stationary (τ := 1) (B := 1) H y
    x0 zero_le_one zero_lt_one zero_le_one zero_lt_one zero_le_one (by dsimp [μ]; norm_num)
    hμ_thresh (pairwiseDisjointBlocks_zSliceBlock 2 2 2) rfl hstep hS hlat hCyc
  exact ⟨H, y, x0, μ, state, cSeq, SNext, by dsimp [μ]; norm_num, rfl, hstep, hS, hlat, hlat1,
    hCyc, hdepth, haniso, hstate_dep, hstep1_ne, hconv.1, hconv.2⟩

end ZSliceAndConvergence

end Papers.arxiv_2002_02328
