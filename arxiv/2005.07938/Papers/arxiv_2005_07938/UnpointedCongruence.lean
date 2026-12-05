module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Noonan, Anatoly Zhigljavsky,
   "Efficient quantization and weak covering of high dimensional cubes", arXiv:2005.07938,
   https://arxiv.org/abs/2005.07938. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_07938.Voronoi

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexample to Unpointed Single-Cell Voronoi Congruence Reductions

Explicit $2$-point design in $[-1, 1]^5$ ($d = 5 \ge 5$, $n = 2 \le 2^5$) whose cube-restricted
Voronoi cells are congruent under central inversion $x \mapsto -x$, yet fail both the single-cell
quantization error reduction and the single-cell ball-coverage reduction unless the ambient isometry
also maps each site $Z_i$ to $Z_j$ (`IsPointedVoronoiCongruent`), complementing Sections 2.1 and
3.1 of Jack Noonan and Anatoly Zhigljavsky, *Efficient quantization and weak covering of high
dimensional cubes*, `arXiv:2005.07938` (`Quant-and-weak-covering-Revision-3.tex`).

## Main declarations

- `Papers.arxiv_2005_07938.unpointedCongruenceDesign`,
  `Papers.arxiv_2005_07938.unpointedCongruenceDesign_mem_symmCube`,
  `Papers.arxiv_2005_07938.injective_unpointedCongruenceDesign`,
  `Papers.arxiv_2005_07938.norm_sq_unpointedCongruenceDesign`: $2$-point design in $[-1, 1]^5$
  with $Z_0 = (\frac{1}{4}, 1, 0, 0, 0)$ and $Z_1 = (\frac{13}{20}, \frac{4}{5}, 0, 0, 0)$.
- `Papers.arxiv_2005_07938.cubeVoronoiCell_unpointedCongruenceDesign_zero`,
  `Papers.arxiv_2005_07938.cubeVoronoiCell_unpointedCongruenceDesign_one`,
  `Papers.arxiv_2005_07938.image_neg_cubeVoronoiCell_unpointedCongruenceDesign_zero`,
  `Papers.arxiv_2005_07938.isIsometricSet_cubeVoronoiCell_unpointedCongruenceDesign`,
  `Papers.arxiv_2005_07938.volume_real_cubeVoronoiCell_unpointedCongruenceDesign`: linear
  half-space descriptions, central-inversion congruence, and equal cell volumes ($16$).
- `Papers.arxiv_2005_07938.closedBall_subset_cubeVoronoiCell_unpointedCongruenceDesign_one`,
  `Papers.arxiv_2005_07938.voronoiCoverageRatio_unpointedCongruenceDesign_lt`,
  `Papers.arxiv_2005_07938.cubeCoverage_unpointedCongruenceDesign_ne_voronoiCoverageRatio`:
  strict inequality $V_{5, Z_0, 1/5} < V_{5, Z_1, 1/5}$ and failure of
  $C_5(Z, 1/5) = V_{5, Z_i, 1/5}$.
- `Papers.arxiv_2005_07938.setIntegral_norm_sub_sq_unpointedCongruenceDesign_sub`,
  `Papers.arxiv_2005_07938.setIntegral_norm_sub_sq_unpointedCongruenceDesign_lt`,
  `Papers.arxiv_2005_07938.quantError_unpointedCongruenceDesign_ne_div_volume_setIntegral`,
  `Papers.arxiv_2005_07938.not_isPointedVoronoiCongruent_unpointedCongruenceDesign`,
  `Papers.arxiv_2005_07938.exists_unpointed_voronoi_congruent_counterexample`: exact cell-moment
  gap ($-\frac{18}{5}$) and failure of $\theta(Z) = \mathrm{vol}(V(Z_i))^{-1} \int_{V(Z_i)}
  \lVert x - Z_i \rVert^2 \, dx$.

## Source correspondence

- Section 2.1 and Section 3.1:
  hypothesis-sharpness counterexample showing why `IsPointedVoronoiCongruent` (proved for
  $\mathbb{D}_{n, \delta}^{(0)}$ and $\mathbb{D}_{n, \delta}$ in
  `Papers/arxiv_2005_07938/Voronoi.lean`) is needed in addition to `IsIsometricSet`.

## Formalization Notes

In Section 2.1 eq.  and Section 3.1 Lemma 1 of
`arXiv:2005.07938`, congruence of the Voronoi cells $V(Z_i)$ as subsets of $\mathbb{R}^d$ does not
by itself imply equality of $\int_{V(Z_i)} \lVert X - Z_i \rVert^2 \, dX$ or
$\mathrm{vol}(V(Z_i) \cap \mathcal{B}_d(Z_i, r))$ when the congruence isometry fails to send $Z_i$
to $Z_j$. For `unpointedCongruenceDesign` in $[-1, 1]^5$ ($d = 5$, $n = 2 \le 2^5$), central
inversion $x \mapsto -x$ maps $V(Z_0)$ onto $V(Z_1)$, yet both single-cell formulas fail for every
$i \in \{0, 1\}$. See `README.md#formalization-notes`.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2005_07938

/-! ### 1. Definition and Voronoi Cell Congruence of the $d = 5$, $n = 2$ Design -/

/-- Explicit $2$-point design in $[-1, 1]^5$ with $Z_0 = (\frac{1}{4}, 1, 0, 0, 0)$ and
$Z_1 = (\frac{13}{20}, \frac{4}{5}, 0, 0, 0)$, whose perpendicular bisector passes through the
origin so that central inversion maps $V(Z_0)$ onto $V(Z_1)$ without mapping $Z_0$ to $Z_1$. -/
noncomputable def unpointedCongruenceDesign (i : Fin 2) : EuclideanSpace ℝ (Fin 5) :=
  if i = 0 then WithLp.toLp 2 (fun k : Fin 5 ↦ if k = 0 then 1 / 4 else if k = 1 then 1 else 0)
  else WithLp.toLp 2 (fun k : Fin 5 ↦ if k = 0 then 13 / 20 else if k = 1 then 4 / 5 else 0)

lemma unpointedCongruenceDesign_def (i : Fin 2) :
    unpointedCongruenceDesign i =
      if i = 0 then WithLp.toLp 2 (fun k : Fin 5 ↦ if k = 0 then 1 / 4 else if k = 1 then 1 else 0)
      else WithLp.toLp 2 (fun k : Fin 5 ↦ if k = 0 then 13 / 20 else if k = 1 then 4 / 5 else 0) :=
  by rfl

@[simp, grind =] lemma unpointedCongruenceDesign_zero_ofLp (k : Fin 5) :
    (unpointedCongruenceDesign 0).ofLp k =
      if k = 0 then 1 / 4 else if k = 1 then 1 else 0 := by rfl

@[simp, grind =] lemma unpointedCongruenceDesign_one_ofLp (k : Fin 5) :
    (unpointedCongruenceDesign 1).ofLp k =
      if k = 0 then 13 / 20 else if k = 1 then 4 / 5 else 0 := by rfl

/-- Both points of `unpointedCongruenceDesign` belong to the symmetric cube $[-1, 1]^5$. -/
theorem unpointedCongruenceDesign_mem_symmCube (i : Fin 2) :
    unpointedCongruenceDesign i ∈ symmCube 5 := by
  rw [mem_symmCube_iff]; intro k
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [unpointedCongruenceDesign_zero_ofLp]; split_ifs <;> norm_num
  · simp only [unpointedCongruenceDesign_one_ofLp]; split_ifs <;> norm_num

/-- The $2$-point design `unpointedCongruenceDesign` has distinct sites. -/
theorem injective_unpointedCongruenceDesign : Function.Injective unpointedCongruenceDesign := by
  intro i j hij
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · rfl
  · exfalso; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 5) ↦ x.ofLp 0) hij
    norm_num [unpointedCongruenceDesign_zero_ofLp, unpointedCongruenceDesign_one_ofLp] at h0
  · exfalso; have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 5) ↦ x.ofLp 0) hij
    norm_num [unpointedCongruenceDesign_zero_ofLp, unpointedCongruenceDesign_one_ofLp] at h0
  · rfl

/-- Both sites of `unpointedCongruenceDesign` have squared Euclidean norm $\frac{17}{16}$, placing
the origin on their perpendicular bisector. -/
theorem norm_sq_unpointedCongruenceDesign (i : Fin 2) :
    ‖unpointedCongruenceDesign i‖ ^ 2 = 17 / 16 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · norm_num [unpointedCongruenceDesign_zero_ofLp]
  · norm_num [unpointedCongruenceDesign_one_ofLp]

private lemma norm_sub_sq_diff_unpointedCongruenceDesign (x : EuclideanSpace ℝ (Fin 5)) :
    ‖unpointedCongruenceDesign 0 - x‖ ^ 2 - ‖unpointedCongruenceDesign 1 - x‖ ^ 2 =
      (2 / 5 : ℝ) * (2 * x.ofLp 0 - x.ofLp 1) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [PiLp.sub_apply, unpointedCongruenceDesign_zero_ofLp,
    unpointedCongruenceDesign_one_ofLp, Fin.isValue, Fin.reduceEq, ↓reduceIte, Real.norm_eq_abs,
    sq_abs]
  ring

/-- The cube Voronoi cell $V(Z_0)$ of `unpointedCongruenceDesign` is the closed linear half-cube
$\{x \in [-1, 1]^5 : 2 x_0 - x_1 \le 0\}$. -/
theorem cubeVoronoiCell_unpointedCongruenceDesign_zero :
    cubeVoronoiCell unpointedCongruenceDesign 0 =
      {x ∈ symmCube 5 | 2 * x.ofLp 0 - x.ofLp 1 ≤ 0} := by
  ext x; rw [mem_cubeVoronoiCell_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
  · have h1 := pow_le_pow_left₀ (norm_nonneg _) (h 1 (by decide)) 2
    linarith [norm_sub_sq_diff_unpointedCongruenceDesign x]
  · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact absurd rfl hj
    · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by linarith [norm_sub_sq_diff_unpointedCongruenceDesign x])

/-- The cube Voronoi cell $V(Z_1)$ of `unpointedCongruenceDesign` is the closed linear half-cube
$\{x \in [-1, 1]^5 : 0 \le 2 x_0 - x_1\}$. -/
theorem cubeVoronoiCell_unpointedCongruenceDesign_one :
    cubeVoronoiCell unpointedCongruenceDesign 1 =
      {x ∈ symmCube 5 | 0 ≤ 2 * x.ofLp 0 - x.ofLp 1} := by
  ext x; rw [mem_cubeVoronoiCell_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
  · have h0 := pow_le_pow_left₀ (norm_nonneg _) (h 0 (by decide)) 2
    linarith [norm_sub_sq_diff_unpointedCongruenceDesign x]
  · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by linarith [norm_sub_sq_diff_unpointedCongruenceDesign x])
    · exact absurd rfl hj

/-- Central inversion `signFlipIsometryEquiv Finset.univ` ($x \mapsto -x$) maps $V(Z_0)$ onto
$V(Z_1)$ for `unpointedCongruenceDesign`. -/
theorem image_neg_cubeVoronoiCell_unpointedCongruenceDesign_zero :
    signFlipIsometryEquiv Finset.univ '' cubeVoronoiCell unpointedCongruenceDesign 0 =
      cubeVoronoiCell unpointedCongruenceDesign 1 := by
  let φ := signFlipIsometryEquiv (Finset.univ : Finset (Fin 5))
  have hmem_cube : ∀ x ∈ symmCube 5, φ x ∈ symmCube 5 := fun x hx ↦ by
    rw [mem_symmCube_iff]; intro k
    have hxk := Set.mem_Icc.mp (mem_symmCube_iff.mp hx k)
    rw [signFlipIsometryEquiv_ofLp]; simp only [Finset.mem_univ, ↓reduceIte]
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  rw [cubeVoronoiCell_unpointedCongruenceDesign_zero, cubeVoronoiCell_unpointedCongruenceDesign_one]
  ext y; constructor
  · rintro ⟨x, ⟨hxc, hxh⟩, rfl⟩
    refine ⟨hmem_cube x hxc, ?_⟩
    simp only [signFlipIsometryEquiv_ofLp, Finset.mem_univ, ↓reduceIte]; linarith
  · rintro ⟨hyc, hyh⟩
    refine ⟨φ y, ⟨hmem_cube y hyc, ?_⟩, signFlipIsometryEquiv_self Finset.univ y⟩
    simp only [φ, signFlipIsometryEquiv_ofLp, Finset.mem_univ, ↓reduceIte]; linarith

/-- All cube Voronoi cells of `unpointedCongruenceDesign` are congruent as Euclidean subsets of
$\mathbb{R}^5$. -/
theorem isIsometricSet_cubeVoronoiCell_unpointedCongruenceDesign (i j : Fin 2) :
    IsIsometricSet (cubeVoronoiCell unpointedCongruenceDesign i)
      (cubeVoronoiCell unpointedCongruenceDesign j) := by
  rw [isIsometricSet_iff]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact ⟨IsometryEquiv.refl _, Set.image_id _⟩
  · exact ⟨signFlipIsometryEquiv Finset.univ,
      image_neg_cubeVoronoiCell_unpointedCongruenceDesign_zero⟩
  · refine ⟨signFlipIsometryEquiv Finset.univ, ?_⟩
    rw [← image_neg_cubeVoronoiCell_unpointedCongruenceDesign_zero, Set.image_image]
    simp [signFlipIsometryEquiv_self]
  · exact ⟨IsometryEquiv.refl _, Set.image_id _⟩

/-- Each cube Voronoi cell of `unpointedCongruenceDesign` has Lebesgue volume $16$. -/
theorem volume_real_cubeVoronoiCell_unpointedCongruenceDesign (i : Fin 2) :
    MeasureTheory.volume.real (cubeVoronoiCell unpointedCongruenceDesign i) = 16 := by
  have hsum := sum_volume_real_cubeVoronoiCell injective_unpointedCongruenceDesign
  rw [Fin.sum_univ_two] at hsum
  have heq : volume.real (cubeVoronoiCell unpointedCongruenceDesign 1) =
      volume.real (cubeVoronoiCell unpointedCongruenceDesign 0) := by
    rw [← image_neg_cubeVoronoiCell_unpointedCongruenceDesign_zero,
      volume_real_image_isometryEquiv (signFlipIsometryEquiv Finset.univ)
        (measurableSet_cubeVoronoiCell unpointedCongruenceDesign 0)]
  norm_num at hsum
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> linarith

/-! ### 2. Disproof of the Unpointed Single-Cell Ball-Coverage Reduction -/

private lemma coord_sub_le_of_norm_sub_le {x z : EuclideanSpace ℝ (Fin 5)} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖x - z‖ ≤ r) (k : Fin 5) : -r ≤ x.ofLp k - z.ofLp k ∧ x.ofLp k - z.ofLp k ≤ r := by
  refine abs_le_of_sq_le_sq' ?_ hr
  calc
    (x.ofLp k - z.ofLp k) ^ 2 = ‖(x - z).ofLp k‖ ^ 2 := by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ m : Fin 5, ‖(x - z).ofLp m‖ ^ 2 :=
      Finset.single_le_sum (f := fun m : Fin 5 ↦ ‖(x - z).ofLp m‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    _ = ‖x - z‖ ^ 2 := (EuclideanSpace.norm_sq_eq (x - z)).symm
    _ ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The closed ball $\overline{B}(Z_1, \frac{1}{5})$ is contained entirely inside $V(Z_1)$ for
`unpointedCongruenceDesign`. -/
theorem closedBall_subset_cubeVoronoiCell_unpointedCongruenceDesign_one :
    Metric.closedBall (unpointedCongruenceDesign 1) (1 / 5) ⊆
      cubeVoronoiCell unpointedCongruenceDesign 1 := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hsq : ‖y - unpointedCongruenceDesign 1‖ ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five] at hsq
  simp only [PiLp.sub_apply, unpointedCongruenceDesign_one_ofLp, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, sub_zero, Real.norm_eq_abs, sq_abs] at hsq
  have hlin_sq : (2 * (y.ofLp 0 - 13 / 20) - (y.ofLp 1 - 4 / 5)) ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((y.ofLp 0 - 13 / 20) + 2 * (y.ofLp 1 - 4 / 5)), sq_nonneg (y.ofLp 2),
      sq_nonneg (y.ofLp 3), sq_nonneg (y.ofLp 4)]
  have hlin := (abs_le_of_sq_le_sq' hlin_sq (by positivity)).1
  rw [cubeVoronoiCell_unpointedCongruenceDesign_one]
  refine ⟨mem_symmCube_iff.mpr fun k ↦ ?_, by linarith⟩
  have hk := coord_sub_le_of_norm_sub_le (by positivity) hy k
  rw [unpointedCongruenceDesign_one_ofLp] at hk
  split_ifs at hk <;> exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩

/-- At radius $r = \frac{1}{5} > 0$, `unpointedCongruenceDesign` has strictly smaller single-cell
ball-coverage ratio around $Z_0$ than around $Z_1$. -/
theorem voronoiCoverageRatio_unpointedCongruenceDesign_lt :
    voronoiCoverageRatio unpointedCongruenceDesign 0 (1 / 5) <
      voronoiCoverageRatio unpointedCongruenceDesign 1 (1 / 5) := by
  let Z := unpointedCongruenceDesign
  let w : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 (fun k : Fin 5 ↦ if k = 0 then 1 / 4 else if k = 1 then 11 / 10 else 0)
  have hw_dist : ‖w - Z 0‖ = 1 / 10 := by
    have hsq : ‖w - Z 0‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
      simp only [w, Z, PiLp.sub_apply, unpointedCongruenceDesign_zero_ofLp, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg (w - Z 0)), hsq, Real.sqrt_sq (by positivity)]
  have hball_sub : Metric.ball w (1 / 20) ⊆ Metric.closedBall (Z 0) (1 / 5) \
      (cubeVoronoiCell Z 0 ∩ Metric.closedBall (Z 0) (1 / 5)) := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hy_cb : y ∈ Metric.closedBall (Z 0) (1 / 5) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le_norm_sub_add_norm_sub y w (Z 0)]
    refine ⟨hy_cb, fun ⟨hy_vor, _⟩ ↦ ?_⟩
    have hy1_le := (Set.mem_Icc.mp (mem_symmCube_iff.mp (mem_cubeVoronoiCell_iff.mp hy_vor).1 1)).2
    have hy1_ge := (coord_sub_le_of_norm_sub_le (by positivity) hy.le 1).1
    have hw1 : w.ofLp 1 = 11 / 10 := by simp [w]
    linarith
  have hpos_open : 0 < volume (Metric.ball w (1 / 20)) :=
    Metric.isOpen_ball.measure_pos volume ⟨w, Metric.mem_ball_self (by positivity)⟩
  have hfin_cb0 : volume (Metric.closedBall (Z 0) (1 / 5)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hsdiff_pos : 0 < volume.real (Metric.closedBall (Z 0) (1 / 5) \
      (cubeVoronoiCell Z 0 ∩ Metric.closedBall (Z 0) (1 / 5))) :=
    (ENNReal.toReal_pos hpos_open.ne'
      (ne_top_of_le_ne_top hfin_cb0 (measure_mono (hball_sub.trans Set.sdiff_subset)))).trans_le
      (measureReal_mono hball_sub (ne_top_of_le_ne_top hfin_cb0 (measure_mono Set.sdiff_subset)))
  have hvol_lt : volume.real (cubeVoronoiCell Z 0 ∩ Metric.closedBall (Z 0) (1 / 5)) <
      volume.real (Metric.closedBall (Z 0) (1 / 5)) := by
    linarith [measureReal_sdiff Set.inter_subset_right
      ((measurableSet_cubeVoronoiCell Z 0).inter measurableSet_closedBall) hfin_cb0]
  have hcb_eq : volume.real (Metric.closedBall (Z 0) (1 / 5)) =
      volume.real (Metric.closedBall (Z 1) (1 / 5)) := by
    let τ : EuclideanSpace ℝ (Fin 5) ≃ᵢ EuclideanSpace ℝ (Fin 5) :=
      IsometryEquiv.vaddConst (Z 1 - Z 0)
    have himg : τ '' Metric.closedBall (Z 0) (1 / 5) = Metric.closedBall (Z 1) (1 / 5) := by
      rw [τ.image_closedBall]; simp [τ]
    rw [← himg, volume_real_image_isometryEquiv τ measurableSet_closedBall]
  have hcell1_eq : cubeVoronoiCell Z 1 ∩ Metric.closedBall (Z 1) (1 / 5) =
      Metric.closedBall (Z 1) (1 / 5) :=
    Set.inter_eq_self_of_subset_right
      closedBall_subset_cubeVoronoiCell_unpointedCongruenceDesign_one
  rw [voronoiCoverageRatio_def, voronoiCoverageRatio_def,
    volume_real_cubeVoronoiCell_unpointedCongruenceDesign 0,
    volume_real_cubeVoronoiCell_unpointedCongruenceDesign 1, hcell1_eq, ← hcb_eq]
  linarith

/-- At radius $r = \frac{1}{5} > 0$, `cubeCoverage unpointedCongruenceDesign (1 / 5)` differs from
`voronoiCoverageRatio unpointedCongruenceDesign i (1 / 5)` for every $i \in \mathrm{Fin}\,2$. -/
theorem cubeCoverage_unpointedCongruenceDesign_ne_voronoiCoverageRatio (i : Fin 2) :
    cubeCoverage unpointedCongruenceDesign (1 / 5) ≠
      voronoiCoverageRatio unpointedCongruenceDesign i (1 / 5) := by
  let Z := unpointedCongruenceDesign
  let B : Fin 2 → Set (EuclideanSpace ℝ (Fin 5)) :=
    fun j ↦ cubeVoronoiCell Z j ∩ Metric.closedBall (Z j) (1 / 5)
  have hdecomp : symmCube 5 ∩ designBallUnion Z (1 / 5) = B 0 ∪ B 1 := by
    ext x; refine ⟨fun ⟨hc, hb⟩ ↦ ?_, ?_⟩
    · obtain ⟨k, hk⟩ := mem_designBallUnion_iff.mp hb
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (iUnion_cubeVoronoiCell Z ▸ hc)
      have hjk : ‖x - Z j‖ ≤ ‖x - Z k‖ := by
        by_cases h : k = j
        · exact h ▸ le_rfl
        · simpa only [norm_sub_rev] using (mem_cubeVoronoiCell_iff.mp hj).2 k h
      have hjb : x ∈ B j := ⟨hj, by rw [Metric.mem_closedBall, dist_eq_norm]; exact hjk.trans hk⟩
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · exact Or.inl hjb
      · exact Or.inr hjb
    · rintro (h | h) <;> exact ⟨(mem_cubeVoronoiCell_iff.mp h.1).1, mem_designBallUnion_iff.mpr
        ⟨_, by simpa only [Metric.mem_closedBall, dist_eq_norm] using h.2⟩⟩
  have hae : AEDisjoint volume (B 0) (B 1) :=
    (aeDisjoint_cubeVoronoiCell injective_unpointedCongruenceDesign (by decide)).mono
      Set.inter_subset_left Set.inter_subset_left
  have hmeas1 : MeasurableSet (B 1) :=
    (measurableSet_cubeVoronoiCell Z 1).inter measurableSet_closedBall
  have hfin0 : volume (B 0) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.inter_subset_right)
  have hfin1 : volume (B 1) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.inter_subset_right)
  have hunion : volume.real (B 0 ∪ B 1) = volume.real (B 0) + volume.real (B 1) := by
    rw [Measure.real, measure_union₀ hmeas1.nullMeasurableSet hae, ENNReal.toReal_add hfin0 hfin1]
    rfl
  have havg : cubeCoverage Z (1 / 5) =
      (voronoiCoverageRatio Z 0 (1 / 5) + voronoiCoverageRatio Z 1 (1 / 5)) / 2 := by
    rw [cubeCoverage_def, hdecomp, hunion, voronoiCoverageRatio_def, voronoiCoverageRatio_def,
      volume_real_cubeVoronoiCell_unpointedCongruenceDesign 0,
      volume_real_cubeVoronoiCell_unpointedCongruenceDesign 1]
    dsimp only [B]; ring
  have hlt : voronoiCoverageRatio Z 0 (1 / 5) < voronoiCoverageRatio Z 1 (1 / 5) :=
    voronoiCoverageRatio_unpointedCongruenceDesign_lt
  change cubeCoverage Z (1 / 5) ≠ voronoiCoverageRatio Z i (1 / 5)
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> linarith

/-! ### 3. Disproof of the Unpointed Single-Cell Quantization Error Reduction -/

private lemma integral_linear_cubeVoronoiCell_unpointedCongruenceDesign_zero :
    (∫ x in cubeVoronoiCell unpointedCongruenceDesign 0, (x.ofLp 0 + 2 * x.ofLp 1)) = -2 := by
  let C₃ : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hmeasC₃ : MeasurableSet C₃ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hrealC₃ : volume.real C₃ = 8 := by
    have hvol : volume C₃ = ENNReal.ofReal 8 := by
      dsimp [C₃]; rw [volume_pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      norm_num [ENNReal.ofReal_pow]
    rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
  let e : EuclideanSpace ℝ (Fin 5) ≃ᵐ ℝ × (ℝ × (Fin 3 → ℝ)) :=
    (EuclideanSpace.equiv (Fin 5) ℝ).toHomeomorph.toMeasurableEquiv.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 1).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0)))
  have hmp : MeasurePreserving e volume volume :=
    (((MeasurePreserving.id volume).prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 5 ↦ ℝ) 1)).comp
      (PiLp.volume_preserving_ofLp (Fin 5))
  let S : Set (ℝ × (ℝ × (Fin 3 → ℝ))) :=
    {p | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2.1 ∈ Set.Icc (-1 : ℝ) (p.1 / 2) ∧ p.2.2 ∈ C₃}
  have hmeasS : MeasurableSet S := by
    have heq : S = ((fun p : ℝ × (ℝ × (Fin 3 → ℝ)) ↦ p.1) ⁻¹' Set.Icc (-1 : ℝ) 1) ∩
        ({p : ℝ × (ℝ × (Fin 3 → ℝ)) | -1 ≤ p.2.1 ∧ p.2.1 ≤ p.1 / 2} ∩
          ((fun p : ℝ × (ℝ × (Fin 3 → ℝ)) ↦ p.2.2) ⁻¹' C₃)) := by
      ext p; simp [S, Set.mem_Icc, and_assoc]
    exact heq ▸ (measurableSet_Icc.preimage measurable_fst).inter
      (((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        (isClosed_le (continuous_fst.comp continuous_snd)
          (continuous_fst.div_const 2))).measurableSet.inter
        (hmeasC₃.preimage (measurable_snd.comp measurable_snd)))
  have hpre : e ⁻¹' S = cubeVoronoiCell unpointedCongruenceDesign 0 := by
    ext x; rw [cubeVoronoiCell_unpointedCongruenceDesign_zero]
    change x.ofLp 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ x.ofLp 0 ∈ Set.Icc (-1 : ℝ) (x.ofLp 1 / 2) ∧
        (fun j : Fin 3 ↦ x.ofLp j.succ.succ) ∈ C₃ ↔
      x ∈ symmCube 5 ∧ 2 * x.ofLp 0 - x.ofLp 1 ≤ 0
    simp only [mem_symmCube_iff, C₃, Set.mem_univ_pi, Set.mem_Icc]
    refine ⟨fun ⟨⟨hx1a, hx1b⟩, ⟨hx0a, hx0b⟩, hw⟩ ↦ ⟨fun k ↦ ?_, by linarith⟩,
      fun ⟨hcube, hhalf⟩ ↦ ⟨hcube 1, ⟨(hcube 0).1, by linarith⟩, fun j ↦ ?_⟩⟩
    · fin_cases k <;> [exact ⟨hx0a, by change x.ofLp 0 ≤ 1; linarith⟩; exact ⟨hx1a, hx1b⟩;
        exact hw 0; exact hw 1; exact hw 2]
    · fin_cases j <;> [exact hcube 2; exact hcube 3; exact hcube 4]
  have htrans : (∫ x in cubeVoronoiCell unpointedCongruenceDesign 0, (x.ofLp 0 + 2 * x.ofLp 1)) =
      ∫ p in S, (p.2.1 + 2 * p.1) :=
    hpre ▸ hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ p.2.1 + 2 * p.1) S
  rw [htrans, ← integral_indicator hmeasS]
  have hbox : S ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ C₃) :=
    fun ⟨_, _, _⟩ ⟨hu, hv, hw⟩ ↦ ⟨hu, ⟨hv.1, by linarith [hu.2, hv.2]⟩, hw⟩
  have hint_ind : Integrable (S.indicator fun p : ℝ × (ℝ × (Fin 3 → ℝ)) ↦ p.2.1 + 2 * p.1)
      volume :=
    (integrable_indicator_iff hmeasS).mpr <|
      (((continuous_fst.comp continuous_snd).add
        (continuous_const.mul continuous_fst)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod
          (isCompact_univ_pi fun _ ↦ isCompact_Icc)))).mono_set hbox
  rw [show (volume : Measure (ℝ × (ℝ × (Fin 3 → ℝ)))) = volume.prod volume from rfl,
    integral_prod _ hint_ind]
  have hinner : ∀ u : ℝ,
      (∫ q : ℝ × (Fin 3 → ℝ),
          S.indicator (fun p : ℝ × (ℝ × (Fin 3 → ℝ)) ↦ p.2.1 + 2 * p.1) (u, q)) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ 8 * ((9 / 8 : ℝ) * u ^ 2 + 2 * u - 1 / 2)) u := by
    intro u; by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · have hfn : (fun q : ℝ × (Fin 3 → ℝ) ↦
          S.indicator (fun p : ℝ × (ℝ × (Fin 3 → ℝ)) ↦ p.2.1 + 2 * p.1) (u, q)) =
          (Set.Icc (-1 : ℝ) (u / 2) ×ˢ C₃).indicator
            (fun q : ℝ × (Fin 3 → ℝ) ↦ (q.1 + 2 * u) * (1 : ℝ)) := by
        ext ⟨v, w⟩
        by_cases hvw : v ∈ Set.Icc (-1 : ℝ) (u / 2) ∧ w ∈ C₃
        · have hmemS : (u, (v, w)) ∈ S := ⟨hu, hvw.1, hvw.2⟩
          have hmemP : (v, w) ∈ Set.Icc (-1 : ℝ) (u / 2) ×ˢ C₃ := hvw
          simp [hmemS, hmemP]
        · have hnS : (u, (v, w)) ∉ S := fun hs ↦ hvw ⟨hs.2.1, hs.2.2⟩
          have hnP : (v, w) ∉ Set.Icc (-1 : ℝ) (u / 2) ×ˢ C₃ := hvw
          simp [hnS, hnP]
      rw [Set.indicator_of_mem hu, hfn, integral_indicator (measurableSet_Icc.prod hmeasC₃),
        show (volume : Measure (ℝ × (Fin 3 → ℝ))) = volume.prod volume from rfl,
        setIntegral_prod_mul (fun v : ℝ ↦ v + 2 * u) (fun _ : Fin 3 → ℝ ↦ (1 : ℝ))
          (Set.Icc (-1 : ℝ) (u / 2)) C₃]
      have hC₃_int : (∫ _ in C₃, (1 : ℝ)) = 8 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, hrealC₃]
      have hv_int : (∫ v in Set.Icc (-1 : ℝ) (u / 2), (v + 2 * u)) =
          (9 / 8 : ℝ) * u ^ 2 + 2 * u - 1 / 2 := by
        rw [integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [(Set.mem_Icc.mp hu).1])]
        have hderiv : ∀ v ∈ Set.uIcc (-1 : ℝ) (u / 2),
            HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * (v * v) + 2 * u * v) (v + 2 * u) v :=
          fun v _ ↦ ((((hasDerivAt_id' v).mul (hasDerivAt_id' v)).const_mul (1 / 2 : ℝ)).add
            ((hasDerivAt_id' v).const_mul (2 * u))).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_id.add continuous_const).intervalIntegrable _ _)]
        ring
      rw [hv_int, hC₃_int]; ring
    · have hzero : (fun q : ℝ × (Fin 3 → ℝ) ↦
          S.indicator (fun p : ℝ × (ℝ × (Fin 3 → ℝ)) ↦ p.2.1 + 2 * p.1) (u, q)) =
          fun _ ↦ (0 : ℝ) := by
        ext ⟨v, w⟩; have hnS : (u, (v, w)) ∉ S := fun hs ↦ hu hs.1; simp [hnS]
      rw [Set.indicator_of_notMem hu, hzero, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hderivG : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ 3 * ((u * u) * u) + 8 * (u * u) - 4 * u)
        (8 * ((9 / 8 : ℝ) * u ^ 2 + 2 * u - 1 / 2)) u := fun u _ ↦ by
    have hd2 := (hasDerivAt_id' u).mul (hasDerivAt_id' u)
    exact ((((hd2.mul (hasDerivAt_id' u)).const_mul 3).add (hd2.const_mul 8)).sub
      ((hasDerivAt_id' u).const_mul 4)).congr_deriv (by dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderivG
    ((continuous_const.mul (((continuous_const.mul (continuous_pow 2)).add
      (continuous_const.mul continuous_id)).sub continuous_const)).intervalIntegrable _ _)]
  norm_num

/-- Exact difference $-\frac{18}{5}$ between the site-centered second-moment integrals over $V(Z_1)$
and $V(Z_0)$ for `unpointedCongruenceDesign`. -/
theorem setIntegral_norm_sub_sq_unpointedCongruenceDesign_sub :
    (∫ y in cubeVoronoiCell unpointedCongruenceDesign 1, ‖y - unpointedCongruenceDesign 1‖ ^ 2) -
      (∫ x in cubeVoronoiCell unpointedCongruenceDesign 0, ‖x - unpointedCongruenceDesign 0‖ ^ 2) =
      -18 / 5 := by
  let Z := unpointedCongruenceDesign
  let φ := signFlipIsometryEquiv (Finset.univ : Finset (Fin 5))
  have himg_int : (∫ y in cubeVoronoiCell Z 1, ‖y - Z 1‖ ^ 2) =
      ∫ x in cubeVoronoiCell Z 0, ‖φ x - Z 1‖ ^ 2 := by
    rw [← image_neg_cubeVoronoiCell_unpointedCongruenceDesign_zero]
    exact (measurePreserving_isometryEquiv φ).setIntegral_image_emb
      φ.toHomeomorph.measurableEmbedding (fun y ↦ ‖y - Z 1‖ ^ 2) (cubeVoronoiCell Z 0)
  have hint1 : IntegrableOn (fun x ↦ ‖φ x - Z 1‖ ^ 2) (cubeVoronoiCell Z 0) volume :=
    (((φ.continuous.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_symmCube 5)).mono_set fun _ hx ↦ (mem_cubeVoronoiCell_iff.mp hx).1
  have hint0 : IntegrableOn (fun x ↦ ‖x - Z 0‖ ^ 2) (cubeVoronoiCell Z 0) volume :=
    (((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_symmCube 5)).mono_set fun _ hx ↦ (mem_cubeVoronoiCell_iff.mp hx).1
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 5),
      ‖φ x - Z 1‖ ^ 2 - ‖x - Z 0‖ ^ 2 = (9 / 5 : ℝ) * (x.ofLp 0 + 2 * x.ofLp 1) := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [φ, Z, PiLp.sub_apply, signFlipIsometryEquiv_ofLp, Finset.mem_univ, ↓reduceIte,
      unpointedCongruenceDesign_zero_ofLp, unpointedCongruenceDesign_one_ofLp, Fin.isValue,
      Fin.reduceEq, Real.norm_eq_abs, sq_abs]
    ring
  change (∫ y in cubeVoronoiCell Z 1, ‖y - Z 1‖ ^ 2) -
      (∫ x in cubeVoronoiCell Z 0, ‖x - Z 0‖ ^ 2) = -18 / 5
  rw [himg_int, ← integral_sub hint1 hint0]; simp_rw [hpt]
  rw [integral_const_mul, integral_linear_cubeVoronoiCell_unpointedCongruenceDesign_zero]; norm_num

/-- For `unpointedCongruenceDesign`, the site-centered second-moment integral over $V(Z_1)$ is
strictly smaller than over $V(Z_0)$. -/
theorem setIntegral_norm_sub_sq_unpointedCongruenceDesign_lt :
    (∫ y in cubeVoronoiCell unpointedCongruenceDesign 1, ‖y - unpointedCongruenceDesign 1‖ ^ 2) <
      ∫ x in cubeVoronoiCell unpointedCongruenceDesign 0, ‖x - unpointedCongruenceDesign 0‖ ^ 2 :=
  by linarith [setIntegral_norm_sub_sq_unpointedCongruenceDesign_sub]

/-- For every site $i \in \mathrm{Fin}\,2$, `quantError unpointedCongruenceDesign` differs from the
single-cell expression $\mathrm{vol}(V(Z_i))^{-1} \int_{V(Z_i)} \lVert x - Z_i \rVert^2 \, dx$. -/
theorem quantError_unpointedCongruenceDesign_ne_div_volume_setIntegral (i : Fin 2) :
    quantError unpointedCongruenceDesign ≠
      (MeasureTheory.volume.real (cubeVoronoiCell unpointedCongruenceDesign i))⁻¹ *
        ∫ x in cubeVoronoiCell unpointedCongruenceDesign i,
          ‖x - unpointedCongruenceDesign i‖ ^ 2 := by
  have hq := quantError_eq_sum_setIntegral_cubeVoronoiCell injective_unpointedCongruenceDesign
  rw [Fin.sum_univ_two] at hq
  have hsub := setIntegral_norm_sub_sq_unpointedCongruenceDesign_sub
  have hv0 := volume_real_cubeVoronoiCell_unpointedCongruenceDesign 0
  have hv1 := volume_real_cubeVoronoiCell_unpointedCongruenceDesign 1
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    [rw [hv0]; rw [hv1]] <;> norm_num at hq ⊢ <;> linarith

/-- Although all Voronoi cells of `unpointedCongruenceDesign` are congruent as subsets of
$\mathbb{R}^5$, `unpointedCongruenceDesign` is not pointed-Voronoi-congruent. -/
theorem not_isPointedVoronoiCongruent_unpointedCongruenceDesign :
    ¬ IsPointedVoronoiCongruent unpointedCongruenceDesign := fun hcong ↦
  quantError_unpointedCongruenceDesign_ne_div_volume_setIntegral 0
    (quantError_eq_div_volume_setIntegral_of_isPointedVoronoiCongruent
      injective_unpointedCongruenceDesign hcong 0)

/-- In dimension $d = 5$ with $n = 2 \le 2^5$, there exists an injective design
$Z : \mathrm{Fin}\,2 \to [-1, 1]^5$ whose cube Voronoi cells are pairwise congruent as Euclidean
sets, yet fail both the single-cell quantization formula and the single-cell coverage reduction at
radius $r = \frac{1}{5} > 0$ for every site $i \in \mathrm{Fin}\,2$. -/
theorem exists_unpointed_voronoi_congruent_counterexample :
    ∃ Z : Fin 2 → EuclideanSpace ℝ (Fin 5), Function.Injective Z ∧
      (∀ i : Fin 2, Z i ∈ symmCube 5) ∧
      (∀ i j : Fin 2, IsIsometricSet (cubeVoronoiCell Z i) (cubeVoronoiCell Z j)) ∧
      (∀ i : Fin 2, quantError Z ≠ (MeasureTheory.volume.real (cubeVoronoiCell Z i))⁻¹ *
        ∫ x in cubeVoronoiCell Z i, ‖x - Z i‖ ^ 2) ∧
      (∀ i : Fin 2, cubeCoverage Z (1 / 5) ≠ voronoiCoverageRatio Z i (1 / 5)) :=
  ⟨unpointedCongruenceDesign, injective_unpointedCongruenceDesign,
    unpointedCongruenceDesign_mem_symmCube,
    isIsometricSet_cubeVoronoiCell_unpointedCongruenceDesign,
    quantError_unpointedCongruenceDesign_ne_div_volume_setIntegral,
    cubeCoverage_unpointedCongruenceDesign_ne_voronoiCoverageRatio⟩

end Papers.arxiv_2005_07938
end
