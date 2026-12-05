module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Speleers, Deepesh Toshniwal, "A
   general class of $C^1$ smooth rational splines: Application to construction of exact ellipses
   and ellipsoids", arXiv:2012.03229, https://arxiv.org/abs/2012.03229. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03229.MdbContinuity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# $C^1$ Rational Spline Descriptions of Exact Circles and Ellipses

Formalizes Section 2.4 (`conics_2d.tex:395-606`) of `arXiv:2012.03229v1` on top of
`Papers.arxiv-2012.03229.MdbContinuity`:

1. **Planar spline curves, exact ellipses, affine equivariance, and perturbations**:
   `splineCurve2D`, `IsExactEllipse`, `perturbedCtrlPts2D`, `contDiffOn_splineCurve2D`,
   `contDiffOn_perturbedCurve`, `splineCurve2D_affine_map`, `isExactEllipse_affine_map`,
   `mdbPeriodicBasis4`, and segment-wise evaluation of `splineCurve2D`.
2. **Closed-form quadratic and cubic Bézier NURBS evaluations**: direct Cox–de Boor evaluations of
   `BSpline.zBasis` and `NURBS.clampedBasisClosed` on `BSpline.bezierKnotVector 0 b` (`b > 0`),
   yielding explicit closed-form denominators and basis functions for `quadEllipseSeg`
   (`[0,0,0,1,1,1]`, weights `[1, √2/2, 1]`) and `cubicEllipseSeg b` (`[0,0,0,0,b,b,b,b]`, weights
   `[1, 1/3, 1/3, 1]`).
3. **Three $C^1$ periodic ellipse constructions**:
   - Degree `2` with `4` pieces (`ssec:ellipse2`, `eq:matH-ellipse_2`, `rmk:verification`,
     `ex:ellipse_2`): `ellipse2Seg`, `ellipse2CtrlPts`, `ellipse2Curve`.
   - Degree `3` with `2` pieces (`ssec:ellipse3`, `eq:matH-ellipse_3`, `ex:ellipse_3`):
     `ellipse3Seg`, `ellipse3CtrlPts`, `ellipse3Curve`.
   - Multi-degree `(3, 2, 2)` with `3` pieces (`ssec:ellipse322`, `ex:ellipse_322`):
     `ellipse322Seg`, `ellipse322CtrlPts`, `ellipse322Curve`.
   In each case we verify `NurbsSegment.IsC1`, `composedDomain`, exact periodic extraction matrices
   `extractMatPer`, $C^1$ smoothness of exact and perturbed curves, `IsExactEllipse` for all
   `ax ≠ 0, ay ≠ 0`, and unit circle `(1, 1)` and ellipse `(1, 1/2)` instances.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 2.4 (`conics_2d.tex:395-421`):
  `splineCurve2D`, `IsExactEllipse`, `perturbedCtrlPts2D`, `contDiffOn_splineCurve2D`,
  `contDiffOn_perturbedCurve`, `splineCurve2D_affine_map`, `isExactEllipse_affine_map`.
* Section 2.4 (`conics_2d.tex:470-526`): `quadEllipseSeg`, `ellipse2Seg`,
  `extractMatPer_ellipse2Seg`, `ellipse2Curve`, `ellipse2Curve_piece_zero`,
  `contDiffOn_ellipse2Curve`, `contDiffOn_ellipse2PerturbedCurve`, `isExactEllipse_ellipse2Curve`,
  `ex_ellipse_2_circle`, `ex_ellipse_2_half`.
* Section 2.4 (`conics_2d.tex:528-562`): `cubicEllipseSeg`, `ellipse3Seg`,
  `extractMatPer_ellipse3Seg`,
  `ellipse3Curve`, `contDiffOn_ellipse3Curve`, `contDiffOn_ellipse3PerturbedCurve`,
  `isExactEllipse_ellipse3Curve`, `ex_ellipse_3_circle`, `ex_ellipse_3_half`.
* Section 2.4 (`conics_2d.tex:564-606`):
  `ellipse322Seg`, `extractMatPer_ellipse322Seg`, `ellipse322Curve`,
  `contDiffOn_ellipse322Curve`, `contDiffOn_ellipse322PerturbedCurve`,
  `isExactEllipse_ellipse322Curve`, `ex_ellipse_322_circle`, `ex_ellipse_322_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-! ### 1. Planar Spline Curves, Exact Ellipses, and Perturbations -/

/-- Planar spline curve `∑ i, N i t • f i` in `EuclideanSpace ℝ (Fin 2)` (`conics_2d.tex:401`). -/
noncomputable def splineCurve2D {d : ℕ} (N : Fin d → ℝ → ℝ)
    (f : Fin d → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i, N i t • f i

theorem splineCurve2D_def {d : ℕ} (N : Fin d → ℝ → ℝ) (f : Fin d → EuclideanSpace ℝ (Fin 2)) :
    splineCurve2D N f = fun t ↦ ∑ i, N i t • f i := by rfl

@[simp, grind =]
theorem splineCurve2D_apply {d : ℕ} (N : Fin d → ℝ → ℝ) (f : Fin d → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : splineCurve2D N f t = ∑ i, N i t • f i := by rfl

private lemma euclidean2_sum_coord {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin 2)) (r : Fin 2) :
    (∑ i ∈ s, c i • v i) r = ∑ i ∈ s, c i * v i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (c a • v a + ∑ i ∈ s, c i • v i).ofLp r = _
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact congrArg (c a * v a r + ·) ih

theorem splineCurve2D_coord {d : ℕ} (N : Fin d → ℝ → ℝ) (f : Fin d → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (r : Fin 2) : splineCurve2D N f t r = ∑ i, N i t * f i r := by
  rw [splineCurve2D_apply, euclidean2_sum_coord]

/-- Predicate asserting that a planar curve `f` traces the exact axis-aligned ellipse
`(f t 0 / ax)^2 + (f t 1 / ay)^2 = 1` on `Ω` (`eq:ellipse`, `conics_2d.tex:404-407`). -/
def IsExactEllipse (f : ℝ → EuclideanSpace ℝ (Fin 2)) (Ω : Set ℝ) (ax ay : ℝ) : Prop :=
  ∀ t ∈ Ω, (f t 0 / ax) ^ 2 + (f t 1 / ay) ^ 2 = 1

theorem isExactEllipse_iff (f : ℝ → EuclideanSpace ℝ (Fin 2)) (Ω : Set ℝ) (ax ay : ℝ) :
    IsExactEllipse f Ω ax ay ↔ ∀ t ∈ Ω, (f t 0 / ax) ^ 2 + (f t 1 / ay) ^ 2 = 1 := by
  exact Iff.rfl

/-- Perturbed control points raising the first control point by `(0, ay)` (`eq:conic2-perturb`,
`conics_2d.tex:415-421`). -/
noncomputable def perturbedCtrlPts2D (f : Fin 4 → EuclideanSpace ℝ (Fin 2)) (ay : ℝ) :
    Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i = 0 then f 0 + !₂[0, ay] else f i

theorem perturbedCtrlPts2D_def (f : Fin 4 → EuclideanSpace ℝ (Fin 2)) (ay : ℝ) :
    perturbedCtrlPts2D f ay = fun i ↦ if i = 0 then f 0 + !₂[0, ay] else f i := by rfl

@[simp, grind =]
theorem perturbedCtrlPts2D_zero (f : Fin 4 → EuclideanSpace ℝ (Fin 2)) (ay : ℝ) :
    perturbedCtrlPts2D f ay 0 = f 0 + !₂[0, ay] := by simp [perturbedCtrlPts2D_def]

theorem perturbedCtrlPts2D_of_ne (f : Fin 4 → EuclideanSpace ℝ (Fin 2)) (ay : ℝ) {i : Fin 4}
    (hi : i ≠ 0) : perturbedCtrlPts2D f ay i = f i := by simp [perturbedCtrlPts2D_def, hi]

/-- Smoothness (`ContDiffOn ℝ 1`) of `splineCurve2D N f` whenever every basis function `N i` is
`ContDiffOn ℝ 1` on `Ω`. -/
theorem contDiffOn_splineCurve2D {d : ℕ} {N : Fin d → ℝ → ℝ}
    (f : Fin d → EuclideanSpace ℝ (Fin 2)) {Ω : Set ℝ} (hN : ∀ i, ContDiffOn ℝ 1 (N i) Ω) :
    ContDiffOn ℝ 1 (splineCurve2D N f) Ω := by
  rw [splineCurve2D_def]
  exact ContDiffOn.sum fun i _ ↦ (hN i).smul contDiffOn_const

/-- Smoothness (`ContDiffOn ℝ 1`) of the perturbed curve (`eq:conic2-perturb`) whenever the four
basis functions are `ContDiffOn ℝ 1` on `Ω`. -/
theorem contDiffOn_perturbedCurve {N : Fin 4 → ℝ → ℝ} (f : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (ay : ℝ) {Ω : Set ℝ} (hN : ∀ i, ContDiffOn ℝ 1 (N i) Ω) :
    ContDiffOn ℝ 1 (splineCurve2D N (perturbedCtrlPts2D f ay)) Ω :=
  contDiffOn_splineCurve2D (perturbedCtrlPts2D f ay) hN

/-- Affine equivariance of `splineCurve2D` under a partition of unity (`conics_2d.tex:409`). -/
theorem splineCurve2D_affine_map {d : ℕ} {N : Fin d → ℝ → ℝ}
    (f : Fin d → EuclideanSpace ℝ (Fin 2)) {Ω : Set ℝ} (hpou : ∀ t ∈ Ω, ∑ i, N i t = 1)
    (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ∈ Ω) :
    splineCurve2D N (A ∘ f) t = A (splineCurve2D N f t) := by
  rw [splineCurve2D_apply, splineCurve2D_apply]
  have hmap (v : EuclideanSpace ℝ (Fin 2)) : A v = A.linear v + A 0 := by
    have hv := A.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) v
    rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
    exact hv
  have hsum : ∑ i, N i t = 1 := hpou t ht
  symm
  calc
    A (∑ i, N i t • f i) = A.linear (∑ i, N i t • f i) + A 0 := hmap _
    _ = (∑ i, N i t • A.linear (f i)) + (∑ i, N i t) • A 0 := by
          rw [map_sum, hsum, one_smul]; simp_rw [LinearMap.map_smul]
    _ = ∑ i, N i t • (A.linear (f i) + A 0) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]; simp_rw [smul_add]
    _ = ∑ i, N i t • (A ∘ f) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Function.comp_apply, hmap (f i)]

/-- Affine transformation of exact ellipses via transforming control points (`conics_2d.tex:409`):
under a partition of unity, `T ∘ f` generates the `T`-image of the exact ellipse. -/
theorem isExactEllipse_affine_map {d : ℕ} {N : Fin d → ℝ → ℝ}
    {f : Fin d → EuclideanSpace ℝ (Fin 2)} {Ω : Set ℝ} {ax ay : ℝ}
    (hf : IsExactEllipse (splineCurve2D N f) Ω ax ay) (hpou : ∀ t ∈ Ω, ∑ i, N i t = 1)
    (T : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsExactEllipse (fun t ↦ T.symm (splineCurve2D N (T ∘ f) t)) Ω ax ay := by
  intro t ht
  have h := splineCurve2D_affine_map f hpou T.toAffineMap ht
  simp only [AffineEquiv.coe_toAffineMap] at h
  dsimp only
  rw [h, AffineEquiv.symm_apply_apply]
  exact hf t ht

/-- Any planar curve built from `mdbPeriodicBasis` is `ContDiffOn ℝ 1` on `composedDomain`. -/
theorem contDiffOn_splineCurve2D_mdbPeriodicBasis {m : ℕ} (seg : Fin m → NurbsSegment)
    (origin : ℝ) (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1)
    (f : Fin (etaTotal seg) → EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ 1 (splineCurve2D (mdbPeriodicBasis seg origin hm) f)
      (composedDomain seg origin) :=
  contDiffOn_splineCurve2D f
    (thm_univariate_dta_compatibility_periodic seg origin hm hseg).2.1

/-- Segment-wise representation of a periodic multi-degree spline curve via `extractMatPer`
transpose control-point extraction (`eq:mdbControlPointExtraction`). -/
theorem splineCurve2D_mdbPeriodicBasis_eq_segment {m : ℕ} (seg : Fin m → NurbsSegment)
    (origin : ℝ) (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1)
    (f : Fin (etaTotal seg) → EuclideanSpace ℝ (Fin 2)) (q : Fin m) {x : ℝ}
    (hx : x ∈ Set.Icc (segLeft seg origin q) (segRight seg origin q)) :
    splineCurve2D (mdbPeriodicBasis seg origin hm) f x =
      ∑ j : Fin (seg q).dim,
        (seg q).basisFun j (x - segLeft seg origin q + (seg q).a) •
          (∑ i : Fin (etaTotal seg), extractMatPer seg hm i (globalCol seg q j) • f i) := by
  ext r
  rw [splineCurve2D_coord, euclidean2_sum_coord]
  let fr : Fin (etaTotal seg) → ℝ := fun i ↦ f i r
  let g : Fin (totalDim seg) → ℝ := (extractMatPer seg hm)ᵀ *ᵥ fr
  have hg : IsC1JoinCoeffs seg hseg g := isC1JoinCoeffs_extractMatPer_transpose seg hm hseg fr
  have hval : ∀ i : Fin m, ∀ hi : i.1 + 1 < m,
      g (globalCol seg i ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩) =
      g (globalCol seg ⟨i.1 + 1, hi⟩ ⟨0, by have := (hseg ⟨i.1 + 1, hi⟩).three_le_dim; omega⟩) :=
    fun i hi ↦ ((isC1JoinCoeffs_iff seg hseg g).mp hg i hi).1
  have hlhs : (∑ i : Fin (etaTotal seg), mdbPeriodicBasis seg origin hm i x * f i r) =
      ∑ K : Fin (totalDim seg), g K * piecewiseBasis seg origin K x := by
    have hcongr : (∑ i : Fin (etaTotal seg), mdbPeriodicBasis seg origin hm i x * f i r) =
        ∑ i : Fin (etaTotal seg), fr i * mdbPeriodicBasis seg origin hm i x :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcongr]
    simp_rw [mdbPeriodicBasis_def]
    exact basisExpansion_eq_sum_transpose (extractMatPer seg hm) (piecewiseBasis seg origin) fr x
  rw [hlhs, piecewiseComb_eq_segment_on_Icc seg origin hseg hval q hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgr : (∑ i : Fin (etaTotal seg), extractMatPer seg hm i (globalCol seg q j) • f i) r =
      g (globalCol seg q j) := by
    rw [euclidean2_sum_coord]
    simp only [g, Matrix.mulVec, dotProduct, Matrix.transpose_apply, fr]
  rw [hgr, mul_comm]

/-- Periodic multi-degree spline basis reindexed over `Fin 4` when `etaTotal seg = 4`
(`sec:ellipse`). -/
noncomputable def mdbPeriodicBasis4 {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (h_eta : etaTotal seg = 4) (i : Fin 4) (x : ℝ) : ℝ :=
  mdbPeriodicBasis seg origin hm (Fin.cast h_eta.symm i) x

theorem mdbPeriodicBasis4_def {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (hm : 0 < m)
    (h_eta : etaTotal seg = 4) (i : Fin 4) :
    mdbPeriodicBasis4 seg origin hm h_eta i =
      mdbPeriodicBasis seg origin hm (Fin.cast h_eta.symm i) := by rfl

@[simp, grind =]
theorem mdbPeriodicBasis4_apply {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (hm : 0 < m)
    (h_eta : etaTotal seg = 4) (i : Fin 4) (x : ℝ) :
    mdbPeriodicBasis4 seg origin hm h_eta i x =
      mdbPeriodicBasis seg origin hm (Fin.cast h_eta.symm i) x := by rfl

private lemma splineCurve2D_mdbPeriodicBasis4_eq {m : ℕ} (seg : Fin m → NurbsSegment)
    (origin : ℝ) (hm : 0 < m) (h_eta : etaTotal seg = 4)
    (f : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    splineCurve2D (mdbPeriodicBasis4 seg origin hm h_eta) f =
      splineCurve2D (mdbPeriodicBasis seg origin hm) (f ∘ Fin.cast h_eta) := by
  funext t
  simp only [splineCurve2D_apply, mdbPeriodicBasis4_apply]
  refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 2)) (finCongr h_eta.symm)
    (fun i ↦ mdbPeriodicBasis seg origin hm (Fin.cast h_eta.symm i) t • f i)
    (fun i ↦ mdbPeriodicBasis seg origin hm i t • (f ∘ Fin.cast h_eta) i) fun i ↦ ?_
  simp

/-- Smoothness (`ContDiffOn ℝ 1`) of a planar curve built from `mdbPeriodicBasis4`. -/
theorem contDiffOn_splineCurve2D_mdbPeriodicBasis4 {m : ℕ} (seg : Fin m → NurbsSegment)
    (origin : ℝ) (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) (h_eta : etaTotal seg = 4)
    (f : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ 1 (splineCurve2D (mdbPeriodicBasis4 seg origin hm h_eta) f)
      (composedDomain seg origin) := by
  rw [splineCurve2D_mdbPeriodicBasis4_eq]
  exact contDiffOn_splineCurve2D_mdbPeriodicBasis seg origin hm hseg _

private lemma mem_seg_Icc_of_mem_composedDomain {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) {t : ℝ} (ht : t ∈ composedDomain seg 0) :
    ∃ q : Fin m, t ∈ Set.Icc (segLeft seg 0 q) (segRight seg 0 q) := by
  obtain ⟨q, hq, _⟩ := exists_unique_segment_of_mem_composedDomain seg 0 hm hseg ht
  refine ⟨q, ?_⟩
  rcases hq with h | h
  · exact ⟨h.1, h.2.le⟩
  · rw [h.2]; exact ⟨(segLeft_lt_segRight seg 0 hseg q).le, le_rfl⟩

theorem mdbPeriodicBasis4_piece_eval {m N : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (h_eta : etaTotal seg = 4) (h_tot : totalDim seg = N)
    {H : Matrix (Fin 4) (Fin N) ℝ}
    (hH : Matrix.reindex (finCongr h_eta) (finCongr h_tot) (extractMatPer seg hm) = H)
    (f : Fin 4 → EuclideanSpace ℝ (Fin 2)) (q : Fin m) {x : ℝ}
    (hx : x ∈ Set.Icc (segLeft seg 0 q) (segRight seg 0 q))
    {d : ℕ} (hd : (seg q).dim = d) (g : Fin d → EuclideanSpace ℝ (Fin 2))
    (hg : ∀ j : Fin d,
      (∑ i : Fin 4,
        H i ⟨cumDim seg q.1 + j.1, by
          rw [← h_tot]
          have h1 := cumDim_le_totalDim seg (q.1 + 1)
          rw [cumDim_succ, hd] at h1
          omega⟩ • f i) = g j) :
    splineCurve2D (mdbPeriodicBasis4 seg 0 hm h_eta) f x =
      ∑ j : Fin d,
        (seg q).basisFun (Fin.cast hd.symm j) (x - segLeft seg 0 q + (seg q).a) • g j := by
  rw [splineCurve2D_mdbPeriodicBasis4_eq,
    splineCurve2D_mdbPeriodicBasis_eq_segment seg 0 hm hseg _ q hx]
  refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 2)) (finCongr hd)
    (fun j : Fin (seg q).dim ↦ (seg q).basisFun j (x - segLeft seg 0 q + (seg q).a) •
      (∑ i : Fin (etaTotal seg),
        extractMatPer seg hm i (globalCol seg q j) • (f ∘ Fin.cast h_eta) i))
    (fun j : Fin d ↦
      (seg q).basisFun (Fin.cast hd.symm j) (x - segLeft seg 0 q + (seg q).a) • g j)
    fun j ↦ ?_
  have hj_eq : Fin.cast hd.symm (finCongr hd j) = j := by ext; simp
  rw [hj_eq]
  congr 1
  rw [← hg (finCongr hd j)]
  refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 2)) (finCongr h_eta) _ _ fun i ↦ ?_
  have hcol_lt : cumDim seg q.1 + j.1 < N := by
    rw [← h_tot]
    have h1 := cumDim_le_totalDim seg (q.1 + 1)
    rw [cumDim_succ] at h1
    omega
  have hcol : globalCol seg q j = (finCongr h_tot).symm ⟨cumDim seg q.1 + j.1, hcol_lt⟩ := by
    ext; simp [globalCol_val]
  have hi_eq : (finCongr h_eta).symm (finCongr h_eta i) = i := by ext; simp
  have hH' := congrArg (fun M : Matrix (Fin 4) (Fin N) ℝ ↦
      M (finCongr h_eta i) ⟨cumDim seg q.1 + j.1, hcol_lt⟩) hH
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hi_eq, ← hcol] at hH'
  have hidx_eq : (⟨cumDim seg q.1 + (finCongr hd j).1, by
      rw [← h_tot]
      have h1 := cumDim_le_totalDim seg (q.1 + 1)
      rw [cumDim_succ, hd] at h1
      omega⟩ : Fin N) = ⟨cumDim seg q.1 + j.1, hcol_lt⟩ := by
    ext; simp [finCongr_apply]
  rw [hidx_eq, ← hH']
  rfl

/-! ### 2. Closed-Form Quadratic and Cubic NURBS Evaluations -/

private lemma bezier_zBasis_zero {b : ℝ} (i : ℤ) {u : ℝ} (hu : u ∈ Set.Ico 0 b) :
    BSpline.zBasis (BSpline.bezierKnotVector 0 b) 0 i u = if i = 1 then 1 else 0 := by
  rw [BSpline.zBasis_zero]
  simp only [BSpline.bezierKnotVector_apply]
  rcases lt_trichotomy i 1 with hlt | rfl | hgt
  · have h1 : i ≤ 0 := by omega
    have h2 : i - 1 ≤ 0 := by omega
    simp [h1, h2, hu.1, not_lt_of_ge hu.1, show i ≠ 1 by omega]
  · simp [hu.1, hu.2]
  · have h1 : ¬ i ≤ 0 := by omega
    have h2 : ¬ i - 1 ≤ 0 := by omega
    simp [h1, h2, not_le.mpr hu.2, show i ≠ 1 by omega]

private lemma bezier_zBasis_one {b : ℝ} (hb : b ≠ 0) (i : ℤ) {u : ℝ} (hu : u ∈ Set.Ico 0 b) :
    BSpline.zBasis (BSpline.bezierKnotVector 0 b) 1 i u =
      if i = 0 then 1 - u / b else if i = 1 then u / b else 0 := by
  rw [BSpline.zBasis_succ, bezier_zBasis_zero i hu, bezier_zBasis_zero (i + 1) hu]
  rcases eq_or_ne i 0 with rfl | h0
  · norm_num [BSpline.bezierKnotVector_apply]; field_simp
  · rcases eq_or_ne i 1 with rfl | h1
    · norm_num [BSpline.bezierKnotVector_apply]
    · simp [h0, h1, show i + 1 ≠ 1 by omega]

private lemma bezier_zBasis_two {b : ℝ} (hb : b ≠ 0) (i : ℤ) {u : ℝ} (hu : u ∈ Set.Ico 0 b) :
    BSpline.zBasis (BSpline.bezierKnotVector 0 b) 2 i u =
      if i = -1 then (1 - u / b) ^ 2
      else if i = 0 then 2 * (u / b) * (1 - u / b)
      else if i = 1 then (u / b) ^ 2
      else 0 := by
  rw [BSpline.zBasis_succ, bezier_zBasis_one hb i hu, bezier_zBasis_one hb (i + 1) hu]
  rcases eq_or_ne i (-1) with rfl | hm1
  · norm_num [BSpline.bezierKnotVector_apply]; field_simp
  · rcases eq_or_ne i 0 with rfl | h0
    · norm_num [BSpline.bezierKnotVector_apply]; field_simp; ring
    · rcases eq_or_ne i 1 with rfl | h1
      · norm_num [BSpline.bezierKnotVector_apply]; ring
      · simp [hm1, h0, h1, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega]

private lemma bezier_zBasis_three {b : ℝ} (hb : b ≠ 0) (i : ℤ) {u : ℝ} (hu : u ∈ Set.Ico 0 b) :
    BSpline.zBasis (BSpline.bezierKnotVector 0 b) 3 i u =
      if i = -2 then (1 - u / b) ^ 3
      else if i = -1 then 3 * (u / b) * (1 - u / b) ^ 2
      else if i = 0 then 3 * (u / b) ^ 2 * (1 - u / b)
      else if i = 1 then (u / b) ^ 3
      else 0 := by
  rw [BSpline.zBasis_succ, bezier_zBasis_two hb i hu, bezier_zBasis_two hb (i + 1) hu]
  rcases eq_or_ne i (-2) with rfl | hm2
  · norm_num [BSpline.bezierKnotVector_apply]; field_simp
  · rcases eq_or_ne i (-1) with rfl | hm1
    · norm_num [BSpline.bezierKnotVector_apply]; field_simp; ring
    · rcases eq_or_ne i 0 with rfl | h0
      · norm_num [BSpline.bezierKnotVector_apply]; field_simp; ring
      · rcases eq_or_ne i 1 with rfl | h1
        · norm_num [BSpline.bezierKnotVector_apply]; ring
        · simp [hm2, hm1, h0, h1, show i + 1 ≠ -1 by omega, show i + 1 ≠ 0 by omega,
            show i + 1 ≠ 1 by omega]

private lemma bezier_clampedZBasis_two {b : ℝ} (hb : 0 < b) (i : ℤ) {u : ℝ}
    (hu : u ∈ Set.Icc 0 b) :
    BSpline.clampedZBasis (BSpline.bezierKnotVector 0 b) 2 3 i u =
      if i = -1 then (1 - u / b) ^ 2
      else if i = 0 then 2 * (u / b) * (1 - u / b)
      else if i = 1 then (u / b) ^ 2
      else 0 := by
  have ht := BSpline.isClampedKnotVector_bezierKnotVector 2 hb
  rcases eq_or_lt_of_le hu.2 with rfl | hub
  · rw [BSpline.clampedZBasis_right_eq ht, div_self hb.ne']
    rcases eq_or_ne i 1 with rfl | hi
    · norm_num
    · rw [show ((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = 1 by norm_num, ite_eq_right hi]
      simp [hi]
  · rw [BSpline.clampedZBasis_eq_zBasis_of_mem_Ico ht i ⟨hu.1, hub⟩]
    exact bezier_zBasis_two hb.ne' i ⟨hu.1, hub⟩

private lemma bezier_clampedZBasis_three {b : ℝ} (hb : 0 < b) (i : ℤ) {u : ℝ}
    (hu : u ∈ Set.Icc 0 b) :
    BSpline.clampedZBasis (BSpline.bezierKnotVector 0 b) 3 4 i u =
      if i = -2 then (1 - u / b) ^ 3
      else if i = -1 then 3 * (u / b) * (1 - u / b) ^ 2
      else if i = 0 then 3 * (u / b) ^ 2 * (1 - u / b)
      else if i = 1 then (u / b) ^ 3
      else 0 := by
  have ht := BSpline.isClampedKnotVector_bezierKnotVector 3 hb
  rcases eq_or_lt_of_le hu.2 with rfl | hub
  · rw [BSpline.clampedZBasis_right_eq ht, div_self hb.ne']
    rcases eq_or_ne i 1 with rfl | hi
    · norm_num
    · rw [show ((4 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) = 1 by norm_num, ite_eq_right hi]
      simp [hi]
  · rw [BSpline.clampedZBasis_eq_zBasis_of_mem_Ico ht i ⟨hu.1, hub⟩]
    exact bezier_zBasis_three hb.ne' i ⟨hu.1, hub⟩

/-- Quadratic NURBS denominator `w(u) = (1 - u)^2 + √2 u (1 - u) + u^2` (`rmk:verification`,
`conics_2d.tex:517`). -/
noncomputable def quadEllipseDenom (u : ℝ) : ℝ :=
  (1 - u) ^ 2 + Real.sqrt 2 * u * (1 - u) + u ^ 2

theorem quadEllipseDenom_def (u : ℝ) :
    quadEllipseDenom u = (1 - u) ^ 2 + Real.sqrt 2 * u * (1 - u) + u ^ 2 := by rfl

theorem quadEllipseDenom_pos {u : ℝ} (hu : u ∈ Set.Icc 0 1) : 0 < quadEllipseDenom u := by
  rw [quadEllipseDenom_def]
  have h1 : 0 ≤ Real.sqrt 2 * u * (1 - u) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hu.1) (sub_nonneg.mpr hu.2)
  nlinarith [sq_nonneg (1 - 2 * u)]

/-- Clamped quadratic Bézier NURBS segment on `[0, 1]` with knot vector `[0,0,0,1,1,1]` and weights
`[1, √2/2, 1]` (`ssec:ellipse2`, `ssec:ellipse322`). -/
noncomputable def quadEllipseSeg : NurbsSegment where
  degree := 2
  dim := 3
  a := 0
  b := 1
  knots := BSpline.bezierKnotVector 0 1
  weights := fun i ↦ if i = 0 then Real.sqrt 2 / 2 else 1

theorem quadEllipseSeg_degree : quadEllipseSeg.degree = 2 := by rfl
theorem quadEllipseSeg_dim : quadEllipseSeg.dim = 3 := by rfl
theorem quadEllipseSeg_a : quadEllipseSeg.a = 0 := by rfl
theorem quadEllipseSeg_b : quadEllipseSeg.b = 1 := by rfl

theorem quadEllipseSeg_isC1 : quadEllipseSeg.IsC1 := by
  rw [NurbsSegment.isC1_iff]
  refine ⟨by norm_num [quadEllipseSeg], BSpline.isClampedKnotVector_bezierKnotVector 2 zero_lt_one,
    ?_, ?_⟩
  · intro τ _; simp [quadEllipseSeg]
  · intro j _; dsimp [quadEllipseSeg]; split_ifs <;> positivity

theorem quadEllipseSeg_leftDerivCoeff : quadEllipseSeg.leftDerivCoeff = Real.sqrt 2 := by
  rw [NurbsSegment.leftDerivCoeff_def]
  dsimp [quadEllipseSeg]
  norm_num [BSpline.bezierKnotVector_apply]; ring

theorem quadEllipseSeg_rightDerivCoeff : quadEllipseSeg.rightDerivCoeff = Real.sqrt 2 := by
  rw [NurbsSegment.rightDerivCoeff_def]
  dsimp [quadEllipseSeg]
  norm_num [BSpline.bezierKnotVector_apply]; ring

/-- Closed-form basis evaluations on `[0, 1]` for `quadEllipseSeg` (`conics_2d.tex:513-517`). -/
theorem quadEllipseSeg_basisFun_apply (j : Fin 3) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    quadEllipseSeg.basisFun (Fin.cast quadEllipseSeg_dim.symm j) u =
      ![(1 - u) ^ 2 / quadEllipseDenom u,
        Real.sqrt 2 * u * (1 - u) / quadEllipseDenom u,
        u ^ 2 / quadEllipseDenom u] j := by
  have hb := fun i ↦ bezier_clampedZBasis_two zero_lt_one i hu
  have hdeg : quadEllipseSeg.degree = 2 := by rfl
  have hdim : quadEllipseSeg.dim = 3 := quadEllipseSeg_dim
  have hknots : quadEllipseSeg.knots = BSpline.bezierKnotVector 0 1 := by rfl
  have hw : quadEllipseSeg.weights (-1) = 1 ∧ quadEllipseSeg.weights 0 = Real.sqrt 2 / 2 ∧
      quadEllipseSeg.weights 1 = 1 := by
    dsimp [quadEllipseSeg]; norm_num
  have hden : NURBS.clampedWeightDenomClosed quadEllipseSeg.knots quadEllipseSeg.weights
      quadEllipseSeg.degree quadEllipseSeg.dim u = quadEllipseDenom u := by
    rw [NURBS.clampedWeightDenomClosed_apply, hdeg, hdim, hknots,
      show Finset.Icc (1 - ((2 : ℕ) : ℤ)) (((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) = {-1, 0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hb (-1), hb 0, hb 1, hw.1, hw.2.1, hw.2.2, quadEllipseDenom_def]
    norm_num; ring
  have hcb (i : ℤ) :
      BSpline.clampedZBasis (BSpline.bezierKnotVector 0 1) 2 quadEllipseSeg.dim i u =
        BSpline.clampedZBasis (BSpline.bezierKnotVector 0 1) 2 3 i u := by rw [hdim]
  rw [NurbsSegment.basisFun_apply, NURBS.clampedBasisClosed_apply, hden, hknots, hdeg, hcb]
  simp_rw [hb]
  fin_cases j <;>
    simp [NurbsSegment.idx_apply, hdeg, Fin.val_cast, hw]; ring

/-- Cubic NURBS denominator `w(s) = (1 - s)^2 + s^2` in normalized parameter `s = u / b`. -/
def cubicEllipseDenom (s : ℝ) : ℝ :=
  (1 - s) ^ 2 + s ^ 2

theorem cubicEllipseDenom_def (s : ℝ) : cubicEllipseDenom s = (1 - s) ^ 2 + s ^ 2 := by rfl

theorem cubicEllipseDenom_pos (s : ℝ) : 0 < cubicEllipseDenom s := by
  rw [cubicEllipseDenom_def]
  nlinarith [sq_nonneg (1 - 2 * s)]

/-- Clamped cubic Bézier NURBS segment on `[0, b]` with knot vector `[0,0,0,0,b,b,b,b]` and
weights `[1, 1/3, 1/3, 1]` (`ssec:ellipse3`, `ssec:ellipse322`). -/
noncomputable def cubicEllipseSeg (b : ℝ) : NurbsSegment where
  degree := 3
  dim := 4
  a := 0
  b := b
  knots := BSpline.bezierKnotVector 0 b
  weights := fun i ↦ if i = -1 ∨ i = 0 then 1 / 3 else 1

theorem cubicEllipseSeg_degree (b : ℝ) : (cubicEllipseSeg b).degree = 3 := by rfl
theorem cubicEllipseSeg_dim (b : ℝ) : (cubicEllipseSeg b).dim = 4 := by rfl
theorem cubicEllipseSeg_a (b : ℝ) : (cubicEllipseSeg b).a = 0 := by rfl
theorem cubicEllipseSeg_b (b : ℝ) : (cubicEllipseSeg b).b = b := by rfl

theorem cubicEllipseSeg_isC1 {b : ℝ} (hb : 0 < b) : (cubicEllipseSeg b).IsC1 := by
  rw [NurbsSegment.isC1_iff]
  refine ⟨by norm_num [cubicEllipseSeg], BSpline.isClampedKnotVector_bezierKnotVector 3 hb, ?_, ?_⟩
  · intro τ _; simp [cubicEllipseSeg]
  · intro j _; dsimp [cubicEllipseSeg]; split_ifs <;> norm_num

theorem cubicEllipseSeg_leftDerivCoeff (b : ℝ) : (cubicEllipseSeg b).leftDerivCoeff = 1 / b := by
  rw [NurbsSegment.leftDerivCoeff_def]
  dsimp [cubicEllipseSeg]
  norm_num [BSpline.bezierKnotVector_apply]

theorem cubicEllipseSeg_rightDerivCoeff (b : ℝ) : (cubicEllipseSeg b).rightDerivCoeff = 1 / b := by
  rw [NurbsSegment.rightDerivCoeff_def]
  dsimp [cubicEllipseSeg]
  norm_num [BSpline.bezierKnotVector_apply]

/-- Closed-form basis evaluations on `[0, b]` (`b > 0`) for `cubicEllipseSeg b` in normalized
coordinate `s = u / b`. -/
theorem cubicEllipseSeg_basisFun_apply {b : ℝ} (hb : 0 < b) (j : Fin 4) {u : ℝ}
    (hu : u ∈ Set.Icc 0 b) :
    let s := u / b
    (cubicEllipseSeg b).basisFun (Fin.cast (cubicEllipseSeg_dim b).symm j) u =
      ![(1 - s) ^ 3 / cubicEllipseDenom s,
        s * (1 - s) ^ 2 / cubicEllipseDenom s,
        s ^ 2 * (1 - s) / cubicEllipseDenom s,
        s ^ 3 / cubicEllipseDenom s] j := by
  intro s
  have hc := fun i ↦ bezier_clampedZBasis_three hb i hu
  have hdeg : (cubicEllipseSeg b).degree = 3 := by rfl
  have hdim : (cubicEllipseSeg b).dim = 4 := cubicEllipseSeg_dim b
  have hknots : (cubicEllipseSeg b).knots = BSpline.bezierKnotVector 0 b := by rfl
  have hw : (cubicEllipseSeg b).weights (-2) = 1 ∧ (cubicEllipseSeg b).weights (-1) = 1 / 3 ∧
      (cubicEllipseSeg b).weights 0 = 1 / 3 ∧ (cubicEllipseSeg b).weights 1 = 1 := by
    dsimp [cubicEllipseSeg]; norm_num
  have hden : NURBS.clampedWeightDenomClosed (cubicEllipseSeg b).knots (cubicEllipseSeg b).weights
      (cubicEllipseSeg b).degree (cubicEllipseSeg b).dim u = cubicEllipseDenom s := by
    rw [NURBS.clampedWeightDenomClosed_apply, hdeg, hdim, hknots,
      show Finset.Icc (1 - ((3 : ℕ) : ℤ)) (((4 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) =
        {-2, -1, 0, 1} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hc (-2), hc (-1), hc 0, hc 1, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, cubicEllipseDenom_def]
    norm_num [s]; ring
  have hcb (i : ℤ) :
      BSpline.clampedZBasis (BSpline.bezierKnotVector 0 b) 3 (cubicEllipseSeg b).dim i u =
        BSpline.clampedZBasis (BSpline.bezierKnotVector 0 b) 3 4 i u := by rw [hdim]
  rw [NurbsSegment.basisFun_apply, NURBS.clampedBasisClosed_apply, hden, hknots, hdeg, hcb]
  simp_rw [hc]
  fin_cases j <;>
    simp [NurbsSegment.idx_apply, hdeg, Fin.val_cast, hw, s] <;>
    ring

private lemma quad_piece_ellipse_eq {ax ay u : ℝ} (hax : ax ≠ 0) (hay : ay ≠ 0)
    (hu : u ∈ Set.Icc 0 1) (sx sy : ℝ) (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (swap : Bool) (g : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hg : g = if swap then
        ![!₂[0, sy * ay], !₂[sx * ax, sy * ay], !₂[sx * ax, 0]]
      else
        ![!₂[sx * ax, 0], !₂[sx * ax, sy * ay], !₂[0, sy * ay]]) :
    let P := ∑ j : Fin 3, quadEllipseSeg.basisFun (Fin.cast quadEllipseSeg_dim.symm j) u • g j
    (P 0 / ax) ^ 2 + (P 1 / ay) ^ 2 = 1 := by
  intro P
  have hP0 : P 0 = ∑ j : Fin 3,
      quadEllipseSeg.basisFun (Fin.cast quadEllipseSeg_dim.symm j) u * g j 0 := by
    dsimp [P]; rw [euclidean2_sum_coord]
  have hP1 : P 1 = ∑ j : Fin 3,
      quadEllipseSeg.basisFun (Fin.cast quadEllipseSeg_dim.symm j) u * g j 1 := by
    dsimp [P]; rw [euclidean2_sum_coord]
  have hsq_x : sx ^ 2 = 1 := by rcases hsx with rfl | rfl <;> norm_num
  have hsq_y : sy ^ 2 = 1 := by rcases hsy with rfl | rfl <;> norm_num
  have hden : quadEllipseDenom u ≠ 0 := (quadEllipseDenom_pos hu).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbf := fun j ↦ quadEllipseSeg_basisFun_apply j hu
  have hnum : (((1 - u) ^ 2 + Real.sqrt 2 * u * (1 - u)) ^ 2 +
      (Real.sqrt 2 * u * (1 - u) + u ^ 2) ^ 2) = quadEllipseDenom u ^ 2 := by
    rw [quadEllipseDenom_def]
    calc
      ((1 - u) ^ 2 + Real.sqrt 2 * u * (1 - u)) ^ 2 + (Real.sqrt 2 * u * (1 - u) + u ^ 2) ^ 2
          = ((1 - u) ^ 2 + Real.sqrt 2 * u * (1 - u) + u ^ 2) ^ 2 +
              u ^ 2 * (1 - u) ^ 2 * (Real.sqrt 2 ^ 2 - 2) := by ring
      _ = ((1 - u) ^ 2 + Real.sqrt 2 * u * (1 - u) + u ^ 2) ^ 2 := by rw [hsq2]; ring
  cases swap <;> subst hg
  · have hx : P 0 / ax =
        sx * (((1 - u) ^ 2 + Real.sqrt 2 * u * (1 - u)) / quadEllipseDenom u) := by
      rw [hP0]; simp_rw [hbf]; simp [Fin.sum_univ_three]; field_simp [hax]
    have hy : P 1 / ay =
        sy * ((Real.sqrt 2 * u * (1 - u) + u ^ 2) / quadEllipseDenom u) := by
      rw [hP1]; simp_rw [hbf]; simp [Fin.sum_univ_three]; field_simp [hay]
    rw [hx, hy, mul_pow, mul_pow, hsq_x, hsq_y, one_mul, one_mul]
    field_simp [hden]; rw [← hnum]; ring
  · have hx : P 0 / ax =
        sx * ((Real.sqrt 2 * u * (1 - u) + u ^ 2) / quadEllipseDenom u) := by
      rw [hP0]; simp_rw [hbf]; simp [Fin.sum_univ_three]; field_simp [hax]
    have hy : P 1 / ay =
        sy * (((1 - u) ^ 2 + Real.sqrt 2 * u * (1 - u)) / quadEllipseDenom u) := by
      rw [hP1]; simp_rw [hbf]; simp [Fin.sum_univ_three]; field_simp [hay]
    rw [hx, hy, mul_pow, mul_pow, hsq_x, hsq_y, one_mul, one_mul, add_comm]
    field_simp [hden]; rw [← hnum]; ring

private lemma cubic_piece_ellipse_eq {b ax ay u : ℝ} (hb : 0 < b) (hax : ax ≠ 0) (hay : ay ≠ 0)
    (hu : u ∈ Set.Icc 0 b) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (g : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hg : g = ![!₂[0, sgn * ay], !₂[sgn * (2 * ax), sgn * ay],
        !₂[sgn * (2 * ax), -(sgn * ay)], !₂[0, -(sgn * ay)]]) :
    let P := ∑ j : Fin 4,
      (cubicEllipseSeg b).basisFun (Fin.cast (cubicEllipseSeg_dim b).symm j) u • g j
    (P 0 / ax) ^ 2 + (P 1 / ay) ^ 2 = 1 := by
  intro P
  set s := u / b
  have hP0 : P 0 = ∑ j : Fin 4,
      (cubicEllipseSeg b).basisFun (Fin.cast (cubicEllipseSeg_dim b).symm j) u * g j 0 := by
    dsimp [P]; rw [euclidean2_sum_coord]
  have hP1 : P 1 = ∑ j : Fin 4,
      (cubicEllipseSeg b).basisFun (Fin.cast (cubicEllipseSeg_dim b).symm j) u * g j 1 := by
    dsimp [P]; rw [euclidean2_sum_coord]
  have hsq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hden : cubicEllipseDenom s ≠ 0 := (cubicEllipseDenom_pos s).ne'
  have hbf := fun j ↦ cubicEllipseSeg_basisFun_apply hb j hu
  subst hg
  have hx : P 0 / ax = sgn * ((2 * (s * (1 - s) ^ 2 + s ^ 2 * (1 - s))) / cubicEllipseDenom s) := by
    rw [hP0]; simp_rw [hbf]; simp [Fin.sum_univ_four, s]; field_simp [hax]
  have hy : P 1 / ay =
      sgn * (((1 - s) ^ 3 + s * (1 - s) ^ 2 - s ^ 2 * (1 - s) - s ^ 3) /
        cubicEllipseDenom s) := by
    rw [hP1]; simp_rw [hbf]; simp [Fin.sum_univ_four, s]; field_simp [hay]; ring
  rw [hx, hy, mul_pow, mul_pow, hsq, one_mul, one_mul]
  field_simp [hden]
  rw [cubicEllipseDenom_def]; ring

private lemma sum_fin_eq_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ j : Fin n, f j = f ⟨0, by omega⟩ := by
  subst hn; simp

private lemma sum_fin_eq_two {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    ∑ j : Fin n, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; simp [Fin.sum_univ_two]

/-! ### 3. Degree-2 Periodic $C^1$ Ellipse (`ssec:ellipse2`) -/

/-- Four-segment quadratic NURBS configuration for degree-2 $C^1$ ellipses (`ssec:ellipse2`,
`conics_2d.tex:472-479`). -/
noncomputable def ellipse2Seg : Fin 4 → NurbsSegment := fun _ ↦ quadEllipseSeg

@[simp, grind =]
theorem ellipse2Seg_apply (i : Fin 4) : ellipse2Seg i = quadEllipseSeg := by rfl

theorem ellipse2Seg_isC1 : ∀ i : Fin 4, (ellipse2Seg i).IsC1 := fun _ ↦ quadEllipseSeg_isC1

theorem etaTotal_ellipse2Seg : etaTotal ellipse2Seg = 4 := by
  simp [etaTotal_def, eta_def, ellipse2Seg, quadEllipseSeg]

theorem totalDim_ellipse2Seg : totalDim ellipse2Seg = 12 := by
  simp [totalDim_def, cumDim_def, ellipse2Seg, quadEllipseSeg]

theorem composedDomain_ellipse2Seg : composedDomain ellipse2Seg 0 = Set.Icc 0 4 := by
  rw [composedDomain_def, composedEnd_def]
  simp [ellipse2Seg, quadEllipseSeg]

/-- Explicit `4 × 12` periodic extraction matrix `H^{per}` for `ellipse2Seg` (`eq:matH-ellipse_2`,
`conics_2d.tex:481-488`). -/
noncomputable def ellipse2ExtractMat : Matrix (Fin 4) (Fin 12) ℝ :=
  Matrix.of
    ![ ![1 / 2, 1, 1 / 2, 1 / 2, 0, 0, 0, 0, 0, 0, 0, 1 / 2],
       ![0, 0, 1 / 2, 1 / 2, 1, 1 / 2, 1 / 2, 0, 0, 0, 0, 0],
       ![0, 0, 0, 0, 0, 1 / 2, 1 / 2, 1, 1 / 2, 1 / 2, 0, 0],
       ![1 / 2, 0, 0, 0, 0, 0, 0, 0, 1 / 2, 1 / 2, 1, 1 / 2] ]

theorem ellipse2ExtractMat_def :
    ellipse2ExtractMat = Matrix.of
      ![ ![1 / 2, 1, 1 / 2, 1 / 2, 0, 0, 0, 0, 0, 0, 0, 1 / 2],
         ![0, 0, 1 / 2, 1 / 2, 1, 1 / 2, 1 / 2, 0, 0, 0, 0, 0],
         ![0, 0, 0, 0, 0, 1 / 2, 1 / 2, 1, 1 / 2, 1 / 2, 0, 0],
         ![1 / 2, 0, 0, 0, 0, 0, 0, 0, 1 / 2, 1 / 2, 1, 1 / 2] ] := by rfl

/-- Entrywise agreement of `extractMatPer ellipse2Seg` with `ellipse2ExtractMat`
(`eq:matH-ellipse_2`). -/
theorem extractMatPer_ellipse2Seg :
    Matrix.reindex (finCongr etaTotal_ellipse2Seg) (finCongr totalDim_ellipse2Seg)
      (extractMatPer ellipse2Seg (by decide)) = ellipse2ExtractMat := by
  have he2 (i : Fin 4) : (ellipse2Seg i).dim - 2 = 1 := by simp [ellipse2Seg, quadEllipseSeg_dim]
  have hcum : ∀ k : ℕ, cumDim ellipse2Seg k = ∑ l : Fin 4, if (l : ℕ) < k then 3 else 0 := by
    intro k; simp [cumDim_def, ellipse2Seg, quadEllipseSeg]
  have heta : ∀ k : ℕ, eta ellipse2Seg k = ∑ l : Fin 4, if (l : ℕ) < k then 1 else 0 := by
    intro k; simp [eta_def, ellipse2Seg, quadEllipseSeg]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, extractMatPer_apply, ellipse2ExtractMat,
    Matrix.of_apply]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, totalDim_ellipse2Seg,
    etaTotal_ellipse2Seg, extractInterior_apply, segAlpha_def, segBeta_def, segBetaPer_def,
    Fin.sum_univ_four, hcum, heta]
  rw [sum_fin_eq_one (he2 0), sum_fin_eq_one (he2 1), sum_fin_eq_one (he2 2),
    sum_fin_eq_one (he2 3)]
  norm_num [ellipse2Seg, quadEllipseSeg_leftDerivCoeff, quadEllipseSeg_rightDerivCoeff]
  fin_cases r <;> fin_cases c <;> norm_num
  all_goals (field_simp [hne]; ring)

/-- Control points for the degree-2 ellipse (`ssec:ellipse2`, `conics_2d.tex:490-494`). -/
def ellipse2CtrlPts (ax ay : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[ax, ay], !₂[ax, -ay], !₂[-ax, -ay], !₂[-ax, ay]]

theorem ellipse2CtrlPts_def (ax ay : ℝ) :
    ellipse2CtrlPts ax ay = ![!₂[ax, ay], !₂[ax, -ay], !₂[-ax, -ay], !₂[-ax, ay]] := by rfl

/-- Degree-2 $C^1$ periodic spline curve for an axis-aligned ellipse (`ssec:ellipse2`). -/
noncomputable def ellipse2Curve (ax ay : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  splineCurve2D (mdbPeriodicBasis4 ellipse2Seg 0 (by decide) etaTotal_ellipse2Seg)
    (ellipse2CtrlPts ax ay)

theorem ellipse2Curve_def (ax ay : ℝ) :
    ellipse2Curve ax ay =
      splineCurve2D (mdbPeriodicBasis4 ellipse2Seg 0 (by decide) etaTotal_ellipse2Seg)
        (ellipse2CtrlPts ax ay) := by rfl

@[simp, grind =]
theorem ellipse2Curve_apply (ax ay t : ℝ) :
    ellipse2Curve ax ay t =
      splineCurve2D (mdbPeriodicBasis4 ellipse2Seg 0 (by decide) etaTotal_ellipse2Seg)
        (ellipse2CtrlPts ax ay) t := by rfl

theorem ellipse2_segLeft_val (q : Fin 4) : segLeft ellipse2Seg 0 q = (q : ℝ) := by
  rw [segLeft_def, Fin.sum_univ_four]
  fin_cases q <;> simp [ellipse2Seg, quadEllipseSeg] <;> norm_num

theorem ellipse2_segRight_val (q : Fin 4) : segRight ellipse2Seg 0 q = (q : ℝ) + 1 := by
  rw [segRight_def, ellipse2_segLeft_val]; simp [ellipse2Seg, quadEllipseSeg]

theorem ellipse2_cumDim_val (q : Fin 4) : cumDim ellipse2Seg q.1 = 3 * q.1 := by
  fin_cases q <;> simp [cumDim_def, ellipse2Seg, quadEllipseSeg, Fin.sum_univ_four]

/-- Verification remark (`rmk:verification`, `conics_2d.tex:506-510`): on the first quarter
`[0, 1]`, `ellipse2Curve ax ay` has Bézier control points `(0, ay), (ax, ay), (ax, 0)`. -/
theorem ellipse2Curve_piece_zero (ax ay : ℝ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    ellipse2Curve ax ay u =
      ∑ j : Fin 3,
        quadEllipseSeg.basisFun (Fin.cast quadEllipseSeg_dim.symm j) u •
          ![!₂[0, ay], !₂[ax, ay], !₂[ax, 0]] j := by
  have hx : u ∈ Set.Icc (segLeft ellipse2Seg 0 0) (segRight ellipse2Seg 0 0) := by
    simpa [ellipse2_segLeft_val, ellipse2_segRight_val] using hu
  have hev := mdbPeriodicBasis4_piece_eval ellipse2Seg (by decide) ellipse2Seg_isC1
    etaTotal_ellipse2Seg totalDim_ellipse2Seg extractMatPer_ellipse2Seg (ellipse2CtrlPts ax ay) 0 hx
    quadEllipseSeg_dim ![!₂[0, ay], !₂[ax, ay], !₂[ax, 0]] (fun j ↦ by
      ext r; rw [euclidean2_sum_coord]
      have h0 : cumDim ellipse2Seg 0 = 0 := ellipse2_cumDim_val 0
      fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse2ExtractMat, ellipse2CtrlPts, h0] <;> ring)
  change ellipse2Curve ax ay u = _ at hev
  rw [hev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : u - segLeft ellipse2Seg 0 0 + (ellipse2Seg 0).a = u := by
    simp [ellipse2_segLeft_val, ellipse2Seg, quadEllipseSeg]
  rw [harg]; rfl

/-- Smoothness (`ContDiffOn ℝ 1`) of `ellipse2Curve` on `[0, 4]` (`ssec:ellipse2`). -/
theorem contDiffOn_ellipse2Curve (ax ay : ℝ) :
    ContDiffOn ℝ 1 (ellipse2Curve ax ay) (Set.Icc 0 4) := by
  rw [← composedDomain_ellipse2Seg]
  exact contDiffOn_splineCurve2D_mdbPeriodicBasis4 ellipse2Seg 0 (by decide) ellipse2Seg_isC1
    etaTotal_ellipse2Seg (ellipse2CtrlPts ax ay)

/-- Smoothness (`ContDiffOn ℝ 1`) of the perturbed degree-2 curve (`eq:conic2-perturb`,
`ex:ellipse_2`). -/
theorem contDiffOn_ellipse2PerturbedCurve (ax ay : ℝ) :
    ContDiffOn ℝ 1
      (splineCurve2D (mdbPeriodicBasis4 ellipse2Seg 0 (by decide) etaTotal_ellipse2Seg)
        (perturbedCtrlPts2D (ellipse2CtrlPts ax ay) ay))
      (Set.Icc 0 4) := by
  rw [← composedDomain_ellipse2Seg]
  exact contDiffOn_splineCurve2D_mdbPeriodicBasis4 ellipse2Seg 0 (by decide) ellipse2Seg_isC1
    etaTotal_ellipse2Seg (perturbedCtrlPts2D (ellipse2CtrlPts ax ay) ay)

/-- Exactness of `ellipse2Curve ax ay` on `[0, 4]` for all `ax ≠ 0, ay ≠ 0` (`ssec:ellipse2`,
`eq:ellipse`). -/
theorem isExactEllipse_ellipse2Curve {ax ay : ℝ} (hax : ax ≠ 0) (hay : ay ≠ 0) :
    IsExactEllipse (ellipse2Curve ax ay) (Set.Icc 0 4) ax ay := by
  intro t ht
  rw [← composedDomain_ellipse2Seg] at ht
  obtain ⟨q, hx⟩ := mem_seg_Icc_of_mem_composedDomain ellipse2Seg (by decide) ellipse2Seg_isC1 ht
  set u := t - segLeft ellipse2Seg 0 q + (ellipse2Seg q).a
  have hu : u ∈ Set.Icc 0 1 := by
    have hq' := hx
    rw [ellipse2_segLeft_val, ellipse2_segRight_val] at hq'
    dsimp only [u, ellipse2Seg, quadEllipseSeg]
    rw [ellipse2_segLeft_val]
    exact ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
  have heval : ∀ (g : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ j : Fin 3,
        (∑ i : Fin 4, ellipse2ExtractMat i ⟨3 * q.1 + j.1, by omega⟩ •
          ellipse2CtrlPts ax ay i) = g j) →
      ellipse2Curve ax ay t =
        ∑ j : Fin 3, quadEllipseSeg.basisFun (Fin.cast quadEllipseSeg_dim.symm j) u • g j := by
    intro g hg
    exact mdbPeriodicBasis4_piece_eval ellipse2Seg (by decide) ellipse2Seg_isC1
      etaTotal_ellipse2Seg totalDim_ellipse2Seg extractMatPer_ellipse2Seg (ellipse2CtrlPts ax ay)
      q hx quadEllipseSeg_dim g fun j ↦ by
        rw [← hg j]; simp_rw [ellipse2_cumDim_val q]
  fin_cases q
  · let g : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, ay], !₂[ax, ay], !₂[ax, 0]]
    rw [heval g fun j ↦ by
      ext r; rw [euclidean2_sum_coord]
      fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse2ExtractMat, ellipse2CtrlPts, g] <;> ring]
    exact quad_piece_ellipse_eq hax hay hu 1 1 (Or.inl rfl) (Or.inl rfl) true g (by simp [g])
  · let g : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[ax, 0], !₂[ax, -ay], !₂[0, -ay]]
    rw [heval g fun j ↦ by
      ext r; rw [euclidean2_sum_coord]
      fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse2ExtractMat, ellipse2CtrlPts, g] <;> ring]
    exact quad_piece_ellipse_eq hax hay hu 1 (-1) (Or.inl rfl) (Or.inr rfl) false g (by simp [g])
  · let g : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, -ay], !₂[-ax, -ay], !₂[-ax, 0]]
    rw [heval g fun j ↦ by
      ext r; rw [euclidean2_sum_coord]
      fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse2ExtractMat, ellipse2CtrlPts, g] <;> ring]
    exact quad_piece_ellipse_eq hax hay hu (-1) (-1) (Or.inr rfl) (Or.inr rfl) true g (by simp [g])
  · let g : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[-ax, 0], !₂[-ax, ay], !₂[0, ay]]
    rw [heval g fun j ↦ by
      ext r; rw [euclidean2_sum_coord]
      fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse2ExtractMat, ellipse2CtrlPts, g] <;> ring]
    exact quad_piece_ellipse_eq hax hay hu (-1) 1 (Or.inr rfl) (Or.inl rfl) false g (by simp [g])

/-- Example `ex:ellipse_2` (unit circle, `ax = ay = 1`, `conics_2d.tex:522-525`):
exact unit circle and smooth perturbed curve on `[0, 4]`. -/
theorem ex_ellipse_2_circle :
    IsExactEllipse (ellipse2Curve 1 1) (Set.Icc 0 4) 1 1 ∧
      ContDiffOn ℝ 1 (ellipse2Curve 1 1) (Set.Icc 0 4) ∧
      ContDiffOn ℝ 1
        (splineCurve2D (mdbPeriodicBasis4 ellipse2Seg 0 (by decide) etaTotal_ellipse2Seg)
          (perturbedCtrlPts2D (ellipse2CtrlPts 1 1) 1))
        (Set.Icc 0 4) :=
  ⟨isExactEllipse_ellipse2Curve one_ne_zero one_ne_zero, contDiffOn_ellipse2Curve 1 1,
    contDiffOn_ellipse2PerturbedCurve 1 1⟩

/-- Example `ex:ellipse_2` (ellipse with axis lengths `(1, 1/2)`, `conics_2d.tex:524-525`):
exact ellipse and smooth perturbed curve on `[0, 4]`. -/
theorem ex_ellipse_2_half :
    IsExactEllipse (ellipse2Curve 1 (1 / 2)) (Set.Icc 0 4) 1 (1 / 2) ∧
      ContDiffOn ℝ 1 (ellipse2Curve 1 (1 / 2)) (Set.Icc 0 4) ∧
      ContDiffOn ℝ 1
        (splineCurve2D (mdbPeriodicBasis4 ellipse2Seg 0 (by decide) etaTotal_ellipse2Seg)
          (perturbedCtrlPts2D (ellipse2CtrlPts 1 (1 / 2)) (1 / 2)))
        (Set.Icc 0 4) :=
  ⟨isExactEllipse_ellipse2Curve one_ne_zero (by norm_num), contDiffOn_ellipse2Curve 1 (1 / 2),
    contDiffOn_ellipse2PerturbedCurve 1 (1 / 2)⟩

/-! ### 4. Degree-3 Periodic $C^1$ Ellipse (`ssec:ellipse3`) -/

/-- Two-segment cubic NURBS configuration for degree-3 $C^1$ ellipses (`ssec:ellipse3`,
`conics_2d.tex:530-537`). -/
noncomputable def ellipse3Seg : Fin 2 → NurbsSegment := fun _ ↦ cubicEllipseSeg 1

@[simp, grind =]
theorem ellipse3Seg_apply (i : Fin 2) : ellipse3Seg i = cubicEllipseSeg 1 := by rfl

theorem ellipse3Seg_isC1 : ∀ i : Fin 2, (ellipse3Seg i).IsC1 :=
  fun _ ↦ cubicEllipseSeg_isC1 zero_lt_one

theorem etaTotal_ellipse3Seg : etaTotal ellipse3Seg = 4 := by
  simp [etaTotal_def, eta_def, ellipse3Seg, cubicEllipseSeg]

theorem totalDim_ellipse3Seg : totalDim ellipse3Seg = 8 := by
  simp [totalDim_def, cumDim_def, ellipse3Seg, cubicEllipseSeg]

theorem composedDomain_ellipse3Seg : composedDomain ellipse3Seg 0 = Set.Icc 0 2 := by
  rw [composedDomain_def, composedEnd_def]
  simp [ellipse3Seg, cubicEllipseSeg]

/-- Explicit `4 × 8` periodic extraction matrix `H^{per}` for `ellipse3Seg` (`eq:matH-ellipse_3`,
`conics_2d.tex:540-546`). -/
noncomputable def ellipse3ExtractMat : Matrix (Fin 4) (Fin 8) ℝ :=
  Matrix.of
    ![ ![1 / 2, 1, 0, 0, 0, 0, 0, 1 / 2],
       ![0, 0, 1, 1 / 2, 1 / 2, 0, 0, 0],
       ![0, 0, 0, 1 / 2, 1 / 2, 1, 0, 0],
       ![1 / 2, 0, 0, 0, 0, 0, 1, 1 / 2] ]

theorem ellipse3ExtractMat_def :
    ellipse3ExtractMat = Matrix.of
      ![ ![1 / 2, 1, 0, 0, 0, 0, 0, 1 / 2],
         ![0, 0, 1, 1 / 2, 1 / 2, 0, 0, 0],
         ![0, 0, 0, 1 / 2, 1 / 2, 1, 0, 0],
         ![1 / 2, 0, 0, 0, 0, 0, 1, 1 / 2] ] := by rfl

/-- Entrywise agreement of `extractMatPer ellipse3Seg` with `ellipse3ExtractMat`
(`eq:matH-ellipse_3`). -/
theorem extractMatPer_ellipse3Seg :
    Matrix.reindex (finCongr etaTotal_ellipse3Seg) (finCongr totalDim_ellipse3Seg)
      (extractMatPer ellipse3Seg (by decide)) = ellipse3ExtractMat := by
  have he3 (i : Fin 2) : (ellipse3Seg i).dim - 2 = 2 := by simp [ellipse3Seg, cubicEllipseSeg_dim]
  have hcum : ∀ k : ℕ, cumDim ellipse3Seg k = ∑ l : Fin 2, if (l : ℕ) < k then 4 else 0 := by
    intro k; simp [cumDim_def, ellipse3Seg, cubicEllipseSeg]
  have heta : ∀ k : ℕ, eta ellipse3Seg k = ∑ l : Fin 2, if (l : ℕ) < k then 2 else 0 := by
    intro k; simp [eta_def, ellipse3Seg, cubicEllipseSeg]
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, extractMatPer_apply, ellipse3ExtractMat,
    Matrix.of_apply]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, totalDim_ellipse3Seg,
    etaTotal_ellipse3Seg, extractInterior_apply, segAlpha_def, segBeta_def, segBetaPer_def,
    Fin.sum_univ_two, hcum, heta]
  rw [sum_fin_eq_two (he3 0), sum_fin_eq_two (he3 1)]
  norm_num [ellipse3Seg, cubicEllipseSeg_leftDerivCoeff, cubicEllipseSeg_rightDerivCoeff]
  fin_cases r <;> fin_cases c <;> norm_num

/-- Control points for the degree-3 ellipse (`ssec:ellipse3`, `conics_2d.tex:549-552`). -/
def ellipse3CtrlPts (ax ay : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[2 * ax, ay], !₂[2 * ax, -ay], !₂[-(2 * ax), -ay], !₂[-(2 * ax), ay]]

theorem ellipse3CtrlPts_def (ax ay : ℝ) :
    ellipse3CtrlPts ax ay =
      ![!₂[2 * ax, ay], !₂[2 * ax, -ay], !₂[-(2 * ax), -ay], !₂[-(2 * ax), ay]] := by rfl

/-- Degree-3 $C^1$ periodic spline curve for an axis-aligned ellipse (`ssec:ellipse3`). -/
noncomputable def ellipse3Curve (ax ay : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  splineCurve2D (mdbPeriodicBasis4 ellipse3Seg 0 (by decide) etaTotal_ellipse3Seg)
    (ellipse3CtrlPts ax ay)

theorem ellipse3Curve_def (ax ay : ℝ) :
    ellipse3Curve ax ay =
      splineCurve2D (mdbPeriodicBasis4 ellipse3Seg 0 (by decide) etaTotal_ellipse3Seg)
        (ellipse3CtrlPts ax ay) := by rfl

@[simp, grind =]
theorem ellipse3Curve_apply (ax ay t : ℝ) :
    ellipse3Curve ax ay t =
      splineCurve2D (mdbPeriodicBasis4 ellipse3Seg 0 (by decide) etaTotal_ellipse3Seg)
        (ellipse3CtrlPts ax ay) t := by rfl

theorem ellipse3_segLeft_val (q : Fin 2) : segLeft ellipse3Seg 0 q = (q : ℝ) := by
  rw [segLeft_def, Fin.sum_univ_two]
  fin_cases q <;> simp [ellipse3Seg, cubicEllipseSeg]

theorem ellipse3_segRight_val (q : Fin 2) : segRight ellipse3Seg 0 q = (q : ℝ) + 1 := by
  rw [segRight_def, ellipse3_segLeft_val]; simp [ellipse3Seg, cubicEllipseSeg]

theorem ellipse3_cumDim_val (q : Fin 2) : cumDim ellipse3Seg q.1 = 4 * q.1 := by
  fin_cases q <;> simp [cumDim_def, ellipse3Seg, cubicEllipseSeg]

/-- Smoothness (`ContDiffOn ℝ 1`) of `ellipse3Curve` on `[0, 2]` (`ssec:ellipse3`). -/
theorem contDiffOn_ellipse3Curve (ax ay : ℝ) :
    ContDiffOn ℝ 1 (ellipse3Curve ax ay) (Set.Icc 0 2) := by
  rw [← composedDomain_ellipse3Seg]
  exact contDiffOn_splineCurve2D_mdbPeriodicBasis4 ellipse3Seg 0 (by decide) ellipse3Seg_isC1
    etaTotal_ellipse3Seg (ellipse3CtrlPts ax ay)

/-- Smoothness (`ContDiffOn ℝ 1`) of the perturbed degree-3 curve (`eq:conic2-perturb`,
`ex:ellipse_3`). -/
theorem contDiffOn_ellipse3PerturbedCurve (ax ay : ℝ) :
    ContDiffOn ℝ 1
      (splineCurve2D (mdbPeriodicBasis4 ellipse3Seg 0 (by decide) etaTotal_ellipse3Seg)
        (perturbedCtrlPts2D (ellipse3CtrlPts ax ay) ay))
      (Set.Icc 0 2) := by
  rw [← composedDomain_ellipse3Seg]
  exact contDiffOn_splineCurve2D_mdbPeriodicBasis4 ellipse3Seg 0 (by decide) ellipse3Seg_isC1
    etaTotal_ellipse3Seg (perturbedCtrlPts2D (ellipse3CtrlPts ax ay) ay)

/-- Exactness of `ellipse3Curve ax ay` on `[0, 2]` for all `ax ≠ 0, ay ≠ 0` (`ssec:ellipse3`,
`eq:ellipse`). -/
theorem isExactEllipse_ellipse3Curve {ax ay : ℝ} (hax : ax ≠ 0) (hay : ay ≠ 0) :
    IsExactEllipse (ellipse3Curve ax ay) (Set.Icc 0 2) ax ay := by
  intro t ht
  rw [← composedDomain_ellipse3Seg] at ht
  obtain ⟨q, hx⟩ := mem_seg_Icc_of_mem_composedDomain ellipse3Seg (by decide) ellipse3Seg_isC1 ht
  set u := t - segLeft ellipse3Seg 0 q + (ellipse3Seg q).a
  have hu : u ∈ Set.Icc 0 1 := by
    have hq' := hx
    rw [ellipse3_segLeft_val, ellipse3_segRight_val] at hq'
    dsimp only [u, ellipse3Seg, cubicEllipseSeg]
    rw [ellipse3_segLeft_val]
    exact ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
  have heval : ∀ (g : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (∀ j : Fin 4,
        (∑ i : Fin 4, ellipse3ExtractMat i ⟨4 * q.1 + j.1, by omega⟩ •
          ellipse3CtrlPts ax ay i) = g j) →
      ellipse3Curve ax ay t =
        ∑ j : Fin 4,
          (cubicEllipseSeg 1).basisFun (Fin.cast (cubicEllipseSeg_dim 1).symm j) u • g j := by
    intro g hg
    exact mdbPeriodicBasis4_piece_eval ellipse3Seg (by decide) ellipse3Seg_isC1
      etaTotal_ellipse3Seg totalDim_ellipse3Seg extractMatPer_ellipse3Seg (ellipse3CtrlPts ax ay)
      q hx (cubicEllipseSeg_dim 1) g fun j ↦ by
        rw [← hg j]; simp_rw [ellipse3_cumDim_val q]
  fin_cases q
  · let g : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[0, ay], !₂[2 * ax, ay], !₂[2 * ax, -ay], !₂[0, -ay]]
    rw [heval g fun j ↦ by
      ext r; rw [euclidean2_sum_coord]
      fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse3ExtractMat, ellipse3CtrlPts, g] <;> ring]
    exact cubic_piece_ellipse_eq zero_lt_one hax hay hu 1 (Or.inl rfl) g (by simp [g])
  · let g : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[0, -ay], !₂[-(2 * ax), -ay], !₂[-(2 * ax), ay], !₂[0, ay]]
    rw [heval g fun j ↦ by
      ext r; rw [euclidean2_sum_coord]
      fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse3ExtractMat, ellipse3CtrlPts, g] <;> ring]
    exact cubic_piece_ellipse_eq zero_lt_one hax hay hu (-1) (Or.inr rfl) g (by simp [g])

/-- Example `ex:ellipse_3` (unit circle, `ax = ay = 1`, `conics_2d.tex:557-559`):
exact unit circle and smooth perturbed curve on `[0, 2]`. -/
theorem ex_ellipse_3_circle :
    IsExactEllipse (ellipse3Curve 1 1) (Set.Icc 0 2) 1 1 ∧
      ContDiffOn ℝ 1 (ellipse3Curve 1 1) (Set.Icc 0 2) ∧
      ContDiffOn ℝ 1
        (splineCurve2D (mdbPeriodicBasis4 ellipse3Seg 0 (by decide) etaTotal_ellipse3Seg)
          (perturbedCtrlPts2D (ellipse3CtrlPts 1 1) 1))
        (Set.Icc 0 2) :=
  ⟨isExactEllipse_ellipse3Curve one_ne_zero one_ne_zero, contDiffOn_ellipse3Curve 1 1,
    contDiffOn_ellipse3PerturbedCurve 1 1⟩

/-- Example `ex:ellipse_3` (ellipse with axis lengths `(1, 1/2)`, `conics_2d.tex:558-559`):
exact ellipse and smooth perturbed curve on `[0, 2]`. -/
theorem ex_ellipse_3_half :
    IsExactEllipse (ellipse3Curve 1 (1 / 2)) (Set.Icc 0 2) 1 (1 / 2) ∧
      ContDiffOn ℝ 1 (ellipse3Curve 1 (1 / 2)) (Set.Icc 0 2) ∧
      ContDiffOn ℝ 1
        (splineCurve2D (mdbPeriodicBasis4 ellipse3Seg 0 (by decide) etaTotal_ellipse3Seg)
          (perturbedCtrlPts2D (ellipse3CtrlPts 1 (1 / 2)) (1 / 2)))
        (Set.Icc 0 2) :=
  ⟨isExactEllipse_ellipse3Curve one_ne_zero (by norm_num), contDiffOn_ellipse3Curve 1 (1 / 2),
    contDiffOn_ellipse3PerturbedCurve 1 (1 / 2)⟩

/-! ### 5. Multi-Degree `(3, 2, 2)` Periodic $C^1$ Ellipse (`ssec:ellipse322`) -/

/-- Three-segment `(3, 2, 2)` multi-degree NURBS configuration (`ssec:ellipse322`,
`conics_2d.tex:567-574`): one cubic piece on `[0, √2]` and two quadratic pieces on `[0, 1]`. -/
noncomputable def ellipse322Seg : Fin 3 → NurbsSegment :=
  fun i ↦ if i.1 = 0 then cubicEllipseSeg (Real.sqrt 2) else quadEllipseSeg

theorem ellipse322Seg_isC1 : ∀ i : Fin 3, (ellipse322Seg i).IsC1 := by
  intro i
  dsimp [ellipse322Seg]
  split_ifs
  · exact cubicEllipseSeg_isC1 (Real.sqrt_pos.mpr zero_lt_two)
  · exact quadEllipseSeg_isC1

theorem etaTotal_ellipse322Seg : etaTotal ellipse322Seg = 4 := by
  simp [etaTotal_def, eta_def, ellipse322Seg, cubicEllipseSeg, quadEllipseSeg, Fin.sum_univ_three]

theorem totalDim_ellipse322Seg : totalDim ellipse322Seg = 10 := by
  simp [totalDim_def, cumDim_def, ellipse322Seg, cubicEllipseSeg, quadEllipseSeg,
    Fin.sum_univ_three]

theorem composedDomain_ellipse322Seg :
    composedDomain ellipse322Seg 0 = Set.Icc 0 (Real.sqrt 2 + 2) := by
  rw [composedDomain_def, composedEnd_def]
  simp only [ellipse322Seg, cubicEllipseSeg, quadEllipseSeg, Fin.sum_univ_three]
  norm_num [add_assoc]

/-- Explicit `4 × 10` periodic extraction matrix `H^{per}` for `ellipse322Seg`
(`conics_2d.tex:580-585`). -/
noncomputable def ellipse322ExtractMat : Matrix (Fin 4) (Fin 10) ℝ :=
  Matrix.of
    ![ ![1 / 3, 1, 0, 0, 0, 0, 0, 0, 0, 1 / 3],
       ![0, 0, 1, 1 / 3, 1 / 3, 0, 0, 0, 0, 0],
       ![0, 0, 0, 2 / 3, 2 / 3, 1, 1 / 2, 1 / 2, 0, 0],
       ![2 / 3, 0, 0, 0, 0, 0, 1 / 2, 1 / 2, 1, 2 / 3] ]

/-- Entrywise agreement of `extractMatPer ellipse322Seg` with `ellipse322ExtractMat`
(`conics_2d.tex:580-585`). -/
theorem extractMatPer_ellipse322Seg :
    Matrix.reindex (finCongr etaTotal_ellipse322Seg) (finCongr totalDim_ellipse322Seg)
      (extractMatPer ellipse322Seg (by decide)) = ellipse322ExtractMat := by
  have h0 : (ellipse322Seg 0).dim - 2 = 2 := by simp [ellipse322Seg, cubicEllipseSeg_dim]
  have h1 : (ellipse322Seg 1).dim - 2 = 1 := by simp [ellipse322Seg, quadEllipseSeg_dim]
  have h2 : (ellipse322Seg 2).dim - 2 = 1 := by simp [ellipse322Seg, quadEllipseSeg_dim]
  have hcum : ∀ k : ℕ, cumDim ellipse322Seg k =
      (if (0 : ℕ) < k then 4 else 0) + (if (1 : ℕ) < k then 3 else 0) +
        (if (2 : ℕ) < k then 3 else 0) := fun k ↦ by
    simp [cumDim_def, ellipse322Seg, cubicEllipseSeg, quadEllipseSeg, Fin.sum_univ_three]
  have heta : ∀ k : ℕ, eta ellipse322Seg k =
      (if (0 : ℕ) < k then 2 else 0) + (if (1 : ℕ) < k then 1 else 0) +
        (if (2 : ℕ) < k then 1 else 0) := fun k ↦ by
    simp [eta_def, ellipse322Seg, cubicEllipseSeg, quadEllipseSeg, Fin.sum_univ_three]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, extractMatPer_apply, ellipse322ExtractMat,
    Matrix.of_apply]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, totalDim_ellipse322Seg,
    etaTotal_ellipse322Seg, extractInterior_apply, segAlpha_def, segBeta_def, segBetaPer_def,
    Fin.sum_univ_three, hcum, heta]
  rw [sum_fin_eq_two h0, sum_fin_eq_one h1, sum_fin_eq_one h2]
  norm_num [ellipse322Seg, cubicEllipseSeg_leftDerivCoeff, cubicEllipseSeg_rightDerivCoeff,
    quadEllipseSeg_leftDerivCoeff, quadEllipseSeg_rightDerivCoeff]
  fin_cases r <;> fin_cases c <;> norm_num
  all_goals (field_simp [hne]; nlinarith [hsq])

/-- Control points for the multi-degree `(3, 2, 2)` ellipse (`ssec:ellipse322`,
`conics_2d.tex:590-596`). -/
def ellipse322CtrlPts (ax ay : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[2 * ax, ay], !₂[2 * ax, -ay], !₂[-ax, -ay], !₂[-ax, ay]]

/-- Multi-degree `(3, 2, 2)` $C^1$ periodic spline curve for an axis-aligned ellipse
(`ssec:ellipse322`). -/
noncomputable def ellipse322Curve (ax ay : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  splineCurve2D (mdbPeriodicBasis4 ellipse322Seg 0 (by decide) etaTotal_ellipse322Seg)
    (ellipse322CtrlPts ax ay)

private lemma ellipse322_segLeft_val (q : Fin 3) :
    segLeft ellipse322Seg 0 q =
      if q.1 = 0 then 0 else if q.1 = 1 then Real.sqrt 2 else Real.sqrt 2 + 1 := by
  rw [segLeft_def, Fin.sum_univ_three]
  fin_cases q <;> simp [ellipse322Seg, cubicEllipseSeg, quadEllipseSeg]

private lemma ellipse322_segRight_val (q : Fin 3) :
    segRight ellipse322Seg 0 q =
      if q.1 = 0 then Real.sqrt 2 else if q.1 = 1 then Real.sqrt 2 + 1 else Real.sqrt 2 + 2 := by
  rw [segRight_def, ellipse322_segLeft_val]
  fin_cases q <;> simp [ellipse322Seg, cubicEllipseSeg, quadEllipseSeg]; ring

private lemma ellipse322_cumDim_val :
    cumDim ellipse322Seg 0 = 0 ∧ cumDim ellipse322Seg 1 = 4 ∧ cumDim ellipse322Seg 2 = 7 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [cumDim_def, ellipse322Seg, cubicEllipseSeg, quadEllipseSeg, Fin.sum_univ_three]

/-- Smoothness (`ContDiffOn ℝ 1`) of `ellipse322Curve` on `[0, √2 + 2]` (`ssec:ellipse322`). -/
theorem contDiffOn_ellipse322Curve (ax ay : ℝ) :
    ContDiffOn ℝ 1 (ellipse322Curve ax ay) (Set.Icc 0 (Real.sqrt 2 + 2)) := by
  rw [← composedDomain_ellipse322Seg]
  exact contDiffOn_splineCurve2D_mdbPeriodicBasis4 ellipse322Seg 0 (by decide) ellipse322Seg_isC1
    etaTotal_ellipse322Seg (ellipse322CtrlPts ax ay)

/-- Smoothness (`ContDiffOn ℝ 1`) of the perturbed `(3, 2, 2)` curve (`eq:conic2-perturb`,
`ex:ellipse_322`). -/
theorem contDiffOn_ellipse322PerturbedCurve (ax ay : ℝ) :
    ContDiffOn ℝ 1
      (splineCurve2D (mdbPeriodicBasis4 ellipse322Seg 0 (by decide) etaTotal_ellipse322Seg)
        (perturbedCtrlPts2D (ellipse322CtrlPts ax ay) ay))
      (Set.Icc 0 (Real.sqrt 2 + 2)) := by
  rw [← composedDomain_ellipse322Seg]
  exact contDiffOn_splineCurve2D_mdbPeriodicBasis4 ellipse322Seg 0 (by decide) ellipse322Seg_isC1
    etaTotal_ellipse322Seg (perturbedCtrlPts2D (ellipse322CtrlPts ax ay) ay)

/-- Exactness of `ellipse322Curve ax ay` on `[0, √2 + 2]` for all `ax ≠ 0, ay ≠ 0`
(`ssec:ellipse322`, `eq:ellipse`). -/
theorem isExactEllipse_ellipse322Curve {ax ay : ℝ} (hax : ax ≠ 0) (hay : ay ≠ 0) :
    IsExactEllipse (ellipse322Curve ax ay) (Set.Icc 0 (Real.sqrt 2 + 2)) ax ay := by
  intro t ht
  rw [← composedDomain_ellipse322Seg] at ht
  obtain ⟨q, hx⟩ :=
    mem_seg_Icc_of_mem_composedDomain ellipse322Seg (by decide) ellipse322Seg_isC1 ht
  set u := t - segLeft ellipse322Seg 0 q + (ellipse322Seg q).a
  have hq' := hx
  rw [ellipse322_segLeft_val, ellipse322_segRight_val] at hq'
  fin_cases q
  · have hu : u ∈ Set.Icc 0 (Real.sqrt 2) := by
      dsimp only [u, ellipse322Seg, cubicEllipseSeg]
      rw [ellipse322_segLeft_val]
      norm_num at hq' ⊢
      exact ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
    let g : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[0, ay], !₂[2 * ax, ay], !₂[2 * ax, -ay], !₂[0, -ay]]
    have hev := mdbPeriodicBasis4_piece_eval ellipse322Seg (by decide) ellipse322Seg_isC1
      etaTotal_ellipse322Seg totalDim_ellipse322Seg extractMatPer_ellipse322Seg
      (ellipse322CtrlPts ax ay) 0 hx (by simp [ellipse322Seg, cubicEllipseSeg_dim]) g fun j ↦ by
        ext r; rw [euclidean2_sum_coord]
        fin_cases j <;> fin_cases r <;>
          simp [Fin.sum_univ_four, ellipse322ExtractMat, ellipse322CtrlPts,
            ellipse322_cumDim_val.1, g] <;> ring
    change ellipse322Curve ax ay t = _ at hev
    rw [hev]
    exact cubic_piece_ellipse_eq (Real.sqrt_pos.mpr zero_lt_two) hax hay hu 1 (Or.inl rfl) g
      (by simp [g])
  · have hu : u ∈ Set.Icc 0 1 := by
      dsimp only [u, ellipse322Seg, quadEllipseSeg]
      rw [ellipse322_segLeft_val]
      norm_num at hq' ⊢
      exact ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, -ay], !₂[-ax, -ay], !₂[-ax, 0]]
    have hev := mdbPeriodicBasis4_piece_eval ellipse322Seg (by decide) ellipse322Seg_isC1
      etaTotal_ellipse322Seg totalDim_ellipse322Seg extractMatPer_ellipse322Seg
      (ellipse322CtrlPts ax ay) 1 hx (by simp [ellipse322Seg, quadEllipseSeg_dim]) g fun j ↦ by
        ext r; rw [euclidean2_sum_coord]
        fin_cases j <;> fin_cases r <;>
          simp [Fin.sum_univ_four, ellipse322ExtractMat, ellipse322CtrlPts,
            ellipse322_cumDim_val.2.1, g] <;> ring
    change ellipse322Curve ax ay t = _ at hev
    rw [hev]
    exact quad_piece_ellipse_eq hax hay hu (-1) (-1) (Or.inr rfl) (Or.inr rfl) true g
      (by simp [g])
  · have hu : u ∈ Set.Icc 0 1 := by
      dsimp only [u, ellipse322Seg, quadEllipseSeg]
      rw [ellipse322_segLeft_val]
      norm_num at hq' ⊢
      exact ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
    let g : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[-ax, 0], !₂[-ax, ay], !₂[0, ay]]
    have hev := mdbPeriodicBasis4_piece_eval ellipse322Seg (by decide) ellipse322Seg_isC1
      etaTotal_ellipse322Seg totalDim_ellipse322Seg extractMatPer_ellipse322Seg
      (ellipse322CtrlPts ax ay) 2 hx (by simp [ellipse322Seg, quadEllipseSeg_dim]) g fun j ↦ by
        ext r; rw [euclidean2_sum_coord]
        fin_cases j <;> fin_cases r <;>
          simp [Fin.sum_univ_four, ellipse322ExtractMat, ellipse322CtrlPts,
            ellipse322_cumDim_val.2.2, g] <;> ring
    change ellipse322Curve ax ay t = _ at hev
    rw [hev]
    exact quad_piece_ellipse_eq hax hay hu (-1) 1 (Or.inr rfl) (Or.inl rfl) false g
      (by simp [g])

/-- Example `ex:ellipse_322` (unit circle, `ax = ay = 1`, `conics_2d.tex:601-603`):
exact unit circle and smooth perturbed curve on `[0, √2 + 2]`. -/
theorem ex_ellipse_322_circle :
    IsExactEllipse (ellipse322Curve 1 1) (Set.Icc 0 (Real.sqrt 2 + 2)) 1 1 ∧
      ContDiffOn ℝ 1 (ellipse322Curve 1 1) (Set.Icc 0 (Real.sqrt 2 + 2)) ∧
      ContDiffOn ℝ 1
        (splineCurve2D (mdbPeriodicBasis4 ellipse322Seg 0 (by decide) etaTotal_ellipse322Seg)
          (perturbedCtrlPts2D (ellipse322CtrlPts 1 1) 1))
        (Set.Icc 0 (Real.sqrt 2 + 2)) :=
  ⟨isExactEllipse_ellipse322Curve one_ne_zero one_ne_zero, contDiffOn_ellipse322Curve 1 1,
    contDiffOn_ellipse322PerturbedCurve 1 1⟩

/-- Example `ex:ellipse_322` (ellipse with axis lengths `(1, 1/2)`, `conics_2d.tex:602-603`):
exact ellipse and smooth perturbed curve on `[0, √2 + 2]`. -/
theorem ex_ellipse_322_half :
    IsExactEllipse (ellipse322Curve 1 (1 / 2)) (Set.Icc 0 (Real.sqrt 2 + 2)) 1 (1 / 2) ∧
      ContDiffOn ℝ 1 (ellipse322Curve 1 (1 / 2)) (Set.Icc 0 (Real.sqrt 2 + 2)) ∧
      ContDiffOn ℝ 1
        (splineCurve2D (mdbPeriodicBasis4 ellipse322Seg 0 (by decide) etaTotal_ellipse322Seg)
          (perturbedCtrlPts2D (ellipse322CtrlPts 1 (1 / 2)) (1 / 2)))
        (Set.Icc 0 (Real.sqrt 2 + 2)) :=
  ⟨isExactEllipse_ellipse322Curve one_ne_zero (by norm_num), contDiffOn_ellipse322Curve 1 (1 / 2),
    contDiffOn_ellipse322PerturbedCurve 1 (1 / 2)⟩

end Papers.arxiv_2012_03229
