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

public import Papers.arxiv_2012_03229.EllipsoidRadialReg

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Polar-Map Regularity for `(2,2)`, `(2,3)`, and `(3,3)` Ellipsoids

Proves `IsRegularPolarMap` and `IsRegularTopPolarMap` for all three exact-ellipsoid configurations
of Section 3.4 (`conics_3d.tex:517-696`) in `arXiv:2012.03229`:

1. **Quadratic angular curve (`ellipse2Seg`)**: maps `ellipse2Curve 1 1` linearly onto
   `polarAngCurve ellipse2Seg`, proving constant norm `1 / √2`, positive determinant
   `polarDet (C'(s)) (C(s))`, and ray injectivity modulo `4`.
2. **Cubic angular curve (`ellipse3Seg`)**: maps `ellipse3Curve 1 1` linearly onto
   `polarAngCurve ellipse3Seg`, proving norm lower bound `1 / (2√2)`, positive determinant
   `polarDet (C'(s)) (C(s))`, and ray injectivity modulo `2`.
3. **Main regularity theorems**: `isRegularPolarMap_ellipsoid22`,
   `isRegularTopPolarMap_ellipsoid22`, `isRegularPolarMap_ellipsoid23`,
   `isRegularTopPolarMap_ellipsoid23`, `isRegularPolarMap_ellipsoid33`,
   and `isRegularTopPolarMap_ellipsoid33`.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.4 (`conics_3d.tex:517-696`): `isRegularPolarMap_ellipsoid22`,
  `isRegularTopPolarMap_ellipsoid22`, `isRegularPolarMap_ellipsoid23`,
  `isRegularTopPolarMap_ellipsoid23`, `isRegularPolarMap_ellipsoid33`,
  `isRegularTopPolarMap_ellipsoid33`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix Set

/-! ### 1. Quadratic Angular Curve (`ellipse2Seg`) Star-Shapedness -/

/-- Linear isomorphism sending the standard unit circle `ellipse2Curve 1 1` to
`polarAngCurve ellipse2Seg`. -/
noncomputable def angMap2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v 1 / Real.sqrt 2, -(v 0 / Real.sqrt 2)]

private lemma angMap2_inj : Function.Injective angMap2 := by
  intro v w h
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
  simp only [angMap2, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  ext r; fin_cases r
  · exact (div_left_inj₀ hne).mp (neg_inj.mp h1)
  · exact (div_left_inj₀ hne).mp h0

private lemma angMap2_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    angMap2 (c • v) = c • angMap2 v := by
  ext r; fin_cases r <;> simp [angMap2] <;> ring

private lemma angMap2_add (v w : EuclideanSpace ℝ (Fin 2)) :
    angMap2 (v + w) = angMap2 v + angMap2 w := by
  ext r; fin_cases r <;> simp [angMap2] <;> ring

private lemma angMap2_sum {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2)) :
    angMap2 (∑ i ∈ s, f i) = ∑ i ∈ s, angMap2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext r; fin_cases r <;> simp [angMap2]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, angMap2_add, ih]

theorem ellipse2Seg_polarAngCurve_eq {s : ℝ} (hs : s ∈ composedDomain ellipse2Seg 0) :
    polarAngCurve ellipse2Seg (by decide) s = angMap2 (ellipse2Curve 1 1 s) := by
  rw [polarAngCurve_apply, ellipse2Curve_apply, splineCurve2D_apply, angMap2_sum]
  have hsum : (∑ i : Fin (etaTotal ellipse2Seg),
      mdbPeriodicBasisExt ellipse2Seg (by decide) i s •
        !₂[Real.cos (polarAngle (etaTotal ellipse2Seg) i),
          Real.sin (polarAngle (etaTotal ellipse2Seg) i)]) =
      ∑ j : Fin 4,
        mdbPeriodicBasis4 ellipse2Seg 0 (by decide) etaTotal_ellipse2Seg j s •
          !₂[Real.cos (polarAngle 4 j), Real.sin (polarAngle 4 j)] := by
    refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 2))
      (finCongr etaTotal_ellipse2Seg) _ _ fun i ↦ ?_
    have heq1 : mdbPeriodicBasisExt ellipse2Seg (by decide) i s =
        mdbPeriodicBasis4 ellipse2Seg 0 (by decide) etaTotal_ellipse2Seg
          (finCongr etaTotal_ellipse2Seg i) s := by
      rw [mdbPeriodicBasis4_apply, mdbPeriodicBasisExt_eq_of_mem _ _ _ hs]
      congr 1
    have hang : polarAngle (etaTotal ellipse2Seg) i =
        polarAngle 4 (finCongr etaTotal_ellipse2Seg i) := by
      simp [polarAngle_def, etaTotal_ellipse2Seg]
    rw [heq1, hang]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [angMap2_smul, polarAngle_four_vec j]
  congr 1
  fin_cases j <;> ext r <;> fin_cases r <;> simp [angMap2, ellipse2CtrlPts_def] <;> ring

theorem ellipse2Seg_polarAngCurve_norm {s : ℝ} (hs : s ∈ composedDomain ellipse2Seg 0) :
    ‖polarAngCurve ellipse2Seg (by decide) s‖ = 1 / Real.sqrt 2 := by
  rw [ellipse2Seg_polarAngCurve_eq hs]
  have hs4 : s ∈ Icc (0 : ℝ) 4 := by rwa [← composedDomain_ellipse2Seg]
  have hex := (isExactEllipse_iff _ _ _ _).mp
    (isExactEllipse_ellipse2Curve one_ne_zero one_ne_zero) s hs4
  simp only [div_one] at hex
  have hsq_eq : ‖angMap2 (ellipse2Curve 1 1 s)‖ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [angMap2, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, neg_sq, one_pow]
    have hsum : (ellipse2Curve 1 1 s 1) ^ 2 / Real.sqrt 2 ^ 2 +
        (ellipse2Curve 1 1 s 0) ^ 2 / Real.sqrt 2 ^ 2 = 1 / Real.sqrt 2 ^ 2 := by
      rw [← add_div, add_comm, hex]
    exact hsum
  have h1 : 0 ≤ ‖angMap2 (ellipse2Curve 1 1 s)‖ := norm_nonneg _
  have h2 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  nlinarith

private lemma seg_eq_basisFun {s₁ s₂ : NurbsSegment} (hs : s₁ = s₂) {d : ℕ}
    (h1 : s₁.dim = d) (h2 : s₂.dim = d) (j : Fin d) (u : ℝ) :
    s₁.basisFun (Fin.cast h1.symm j) u = s₂.basisFun (Fin.cast h2.symm j) u := by
  subst hs; rfl

private noncomputable def quadEllipseX (u : ℝ) : ℝ :=
  ((1 - Real.sqrt 2) * u ^ 2 + Real.sqrt 2 * u) / quadEllipseDenom u

private noncomputable def quadEllipseY (u : ℝ) : ℝ :=
  ((1 - Real.sqrt 2) * u ^ 2 - (2 - Real.sqrt 2) * u + 1) / quadEllipseDenom u

private lemma hasDerivAt_quadEllipseX (u : ℝ) (hu : u ∈ Icc 0 1) :
    HasDerivAt quadEllipseX
      (((2 * (1 - Real.sqrt 2) * u + Real.sqrt 2) * quadEllipseDenom u -
        ((1 - Real.sqrt 2) * u ^ 2 + Real.sqrt 2 * u) *
          (2 * (2 - Real.sqrt 2) * u - (2 - Real.sqrt 2))) / quadEllipseDenom u ^ 2) u := by
  have hn : HasDerivAt (fun x : ℝ ↦ (1 - Real.sqrt 2) * x ^ 2 + Real.sqrt 2 * x + 0)
      (2 * (1 - Real.sqrt 2) * u + Real.sqrt 2) u :=
    hasDerivAt_quadPoly (1 - Real.sqrt 2) (Real.sqrt 2) 0 u
  have hq := hn.div (quadEllipseDenom_deriv u) (quadEllipseDenom_pos hu).ne'
  convert hq using 1
  · ext x; simp only [Pi.div_apply, quadEllipseX]; ring
  · ring

private lemma hasDerivAt_quadEllipseY (u : ℝ) (hu : u ∈ Icc 0 1) :
    HasDerivAt quadEllipseY
      (((2 * (1 - Real.sqrt 2) * u - (2 - Real.sqrt 2)) * quadEllipseDenom u -
        ((1 - Real.sqrt 2) * u ^ 2 - (2 - Real.sqrt 2) * u + 1) *
          (2 * (2 - Real.sqrt 2) * u - (2 - Real.sqrt 2))) / quadEllipseDenom u ^ 2) u := by
  have hn : HasDerivAt (fun x : ℝ ↦ (1 - Real.sqrt 2) * x ^ 2 + -(2 - Real.sqrt 2) * x + 1)
      (2 * (1 - Real.sqrt 2) * u + -(2 - Real.sqrt 2)) u :=
    hasDerivAt_quadPoly (1 - Real.sqrt 2) (-(2 - Real.sqrt 2)) 1 u
  have hq := hn.div (quadEllipseDenom_deriv u) (quadEllipseDenom_pos hu).ne'
  convert hq using 1
  · ext x; simp only [Pi.div_apply, quadEllipseY]; ring
  · ring

private lemma ellipse2_piece_eval (q : Fin 4) {s : ℝ} (hs : s ∈ Icc (q.1 : ℝ) (q.1 + 1)) :
    let u := s - q.1
    ellipse2Curve 1 1 s =
      match q with
      | 0 => !₂[quadEllipseX u, quadEllipseY u]
      | 1 => !₂[quadEllipseY u, -quadEllipseX u]
      | 2 => !₂[-quadEllipseX u, -quadEllipseY u]
      | 3 => !₂[-quadEllipseY u, quadEllipseX u] := by
  intro u
  have hx : s ∈ Icc (segLeft ellipse2Seg 0 q) (segRight ellipse2Seg 0 q) := by
    simpa [ellipse2_segLeft_val, ellipse2_segRight_val] using hs
  have hu : u ∈ Icc 0 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have harg : s - segLeft ellipse2Seg 0 q + (ellipse2Seg q).a = u := by
    simp [u, ellipse2_segLeft_val, ellipse2Seg_apply, quadEllipseSeg_a]
  have hdim : (ellipse2Seg q).dim = 3 := by rw [ellipse2Seg_apply, quadEllipseSeg_dim]
  have hev : ∀ g : Fin 3 → EuclideanSpace ℝ (Fin 2),
      (∀ j : Fin 3,
        (∑ i : Fin 4, ellipse2ExtractMat i ⟨3 * q.1 + j.1, by omega⟩ •
          ellipse2CtrlPts 1 1 i) = g j) →
      ellipse2Curve 1 1 s =
        ∑ j : Fin 3, quadEllipseSeg.basisFun (Fin.cast quadEllipseSeg_dim.symm j) u • g j := by
    intro g hg
    have h := mdbPeriodicBasis4_piece_eval ellipse2Seg (by decide) ellipse2Seg_isC1
      etaTotal_ellipse2Seg totalDim_ellipse2Seg extractMatPer_ellipse2Seg (ellipse2CtrlPts 1 1)
      q hx hdim g fun j ↦ by
        rw [← hg j]; simp_rw [ellipse2_cumDim_val q]
    rw [ellipse2Curve_apply, h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [harg, seg_eq_basisFun (ellipse2Seg_apply q) hdim quadEllipseSeg_dim j u]
  have hbf := fun j ↦ quadEllipseSeg_basisFun_apply j hu
  fin_cases q <;> dsimp only
  · rw [hev ![!₂[0, 1], !₂[1, 1], !₂[1, 0]] fun j ↦ by
      ext r; fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse2ExtractMat_def, ellipse2CtrlPts_def] <;> ring]
    ext r; simp_rw [hbf]
    fin_cases r <;> simp [Fin.sum_univ_three, quadEllipseX, quadEllipseY] <;> ring
  · rw [hev ![!₂[1, 0], !₂[1, -1], !₂[0, -1]] fun j ↦ by
      ext r; fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse2ExtractMat_def, ellipse2CtrlPts_def] <;> ring]
    ext r; simp_rw [hbf]
    fin_cases r <;> simp [Fin.sum_univ_three, quadEllipseX, quadEllipseY] <;> ring
  · rw [hev ![!₂[0, -1], !₂[-1, -1], !₂[-1, 0]] fun j ↦ by
      ext r; fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse2ExtractMat_def, ellipse2CtrlPts_def] <;> ring]
    ext r; simp_rw [hbf]
    fin_cases r <;> simp [Fin.sum_univ_three, quadEllipseX, quadEllipseY] <;> ring
  · rw [hev ![!₂[-1, 0], !₂[-1, 1], !₂[0, 1]] fun j ↦ by
      ext r; fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse2ExtractMat_def, ellipse2CtrlPts_def] <;> ring]
    ext r; simp_rw [hbf]
    fin_cases r <;> simp [Fin.sum_univ_three, quadEllipseX, quadEllipseY] <;> ring

private lemma polarDet_quad_pair {u dx dy : ℝ} (hu : u ∈ Icc 0 1)
    (hdx : dx = ((2 * (1 - Real.sqrt 2) * u + Real.sqrt 2) * quadEllipseDenom u -
      ((1 - Real.sqrt 2) * u ^ 2 + Real.sqrt 2 * u) *
        (2 * (2 - Real.sqrt 2) * u - (2 - Real.sqrt 2))) / quadEllipseDenom u ^ 2)
    (hdy : dy = ((2 * (1 - Real.sqrt 2) * u - (2 - Real.sqrt 2)) * quadEllipseDenom u -
      ((1 - Real.sqrt 2) * u ^ 2 - (2 - Real.sqrt 2) * u + 1) *
        (2 * (2 - Real.sqrt 2) * u - (2 - Real.sqrt 2))) / quadEllipseDenom u ^ 2) :
    0 < (dx * quadEllipseY u - dy * quadEllipseX u) / 2 := by
  have hw_pos : 0 < quadEllipseDenom u := quadEllipseDenom_pos hu
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hident : dx * quadEllipseY u - dy * quadEllipseX u = Real.sqrt 2 / quadEllipseDenom u := by
    rw [hdx, hdy, quadEllipseX, quadEllipseY]
    have hw_ne : quadEllipseDenom u ≠ 0 := hw_pos.ne'
    field_simp [hw_ne]
    have hdiff :
        (((2 * (1 - Real.sqrt 2) * u + Real.sqrt 2) * quadEllipseDenom u -
              ((1 - Real.sqrt 2) * u ^ 2 + Real.sqrt 2 * u) *
                (2 * (2 - Real.sqrt 2) * u - (2 - Real.sqrt 2))) *
            ((1 - Real.sqrt 2) * u ^ 2 - (2 - Real.sqrt 2) * u + 1) -
          ((2 * (1 - Real.sqrt 2) * u - (2 - Real.sqrt 2)) * quadEllipseDenom u -
              ((1 - Real.sqrt 2) * u ^ 2 - (2 - Real.sqrt 2) * u + 1) *
                (2 * (2 - Real.sqrt 2) * u - (2 - Real.sqrt 2))) *
            ((1 - Real.sqrt 2) * u ^ 2 + Real.sqrt 2 * u)) -
          Real.sqrt 2 * quadEllipseDenom u ^ 2 =
        quadEllipseDenom u * (Real.sqrt 2 ^ 2 - 2) * (u ^ 2 - u) := by
      rw [quadEllipseDenom_def]; ring
    rw [hsq2] at hdiff
    linarith
  rw [hident]
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  positivity

private lemma ellipse2Seg_polarDet_piece {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ composedDomain ellipse2Seg 0) {s : ℝ} (hs : s ∈ Icc a b)
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} {dg : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ x ∈ Icc a b, angMap2 (ellipse2Curve 1 1 x) = g x)
    (hgd : HasDerivAt g dg s)
    (hpos : 0 < polarDet dg (g s)) :
    0 < polarDet (polarAngDeriv ellipse2Seg (by decide) s)
      (polarAngCurve ellipse2Seg (by decide) s) := by
  have heq : ∀ x ∈ Icc a b, polarAngCurve ellipse2Seg (by decide) x = g x := fun x hx ↦ by
    rw [ellipse2Seg_polarAngCurve_eq (hsub hx), hg x hx]
  have hd := polarAngDeriv_eq_of_piece ellipse2Seg (by decide) ellipse2Seg_isC1 hab hsub heq hs hgd
  rw [hd, heq s hs]
  exact hpos

private lemma hasDerivAt_neg' {f : ℝ → ℝ} {df s : ℝ} (h : HasDerivAt f df s) :
    HasDerivAt (fun x ↦ -f x) (-df) s :=
  h.neg

private lemma hasDerivAt_quadEllipseX_sub (k s : ℝ) (hu : s - k ∈ Icc 0 1) :
    HasDerivAt (fun x ↦ quadEllipseX (x - k))
      (((2 * (1 - Real.sqrt 2) * (s - k) + Real.sqrt 2) * quadEllipseDenom (s - k) -
        ((1 - Real.sqrt 2) * (s - k) ^ 2 + Real.sqrt 2 * (s - k)) *
          (2 * (2 - Real.sqrt 2) * (s - k) - (2 - Real.sqrt 2))) /
        quadEllipseDenom (s - k) ^ 2) s := by
  have h := (hasDerivAt_quadEllipseX (s - k) hu).comp s ((hasDerivAt_id s).sub_const k)
  convert h using 1
  · ext x; dsimp
  · ring

private lemma hasDerivAt_quadEllipseY_sub (k s : ℝ) (hu : s - k ∈ Icc 0 1) :
    HasDerivAt (fun x ↦ quadEllipseY (x - k))
      (((2 * (1 - Real.sqrt 2) * (s - k) - (2 - Real.sqrt 2)) * quadEllipseDenom (s - k) -
        ((1 - Real.sqrt 2) * (s - k) ^ 2 - (2 - Real.sqrt 2) * (s - k) + 1) *
          (2 * (2 - Real.sqrt 2) * (s - k) - (2 - Real.sqrt 2))) /
        quadEllipseDenom (s - k) ^ 2) s := by
  have h := (hasDerivAt_quadEllipseY (s - k) hu).comp s ((hasDerivAt_id s).sub_const k)
  convert h using 1
  · ext x; dsimp
  · ring

private lemma hasDerivAt_angMap2 {fx fy : ℝ → ℝ} {dfx dfy s : ℝ}
    (hfx : HasDerivAt fx dfx s) (hfy : HasDerivAt fy dfy s) :
    HasDerivAt (fun x ↦ angMap2 !₂[fx x, fy x]) (angMap2 !₂[dfx, dfy]) s := by
  convert hasDerivAt_pair2 (hfy.div_const (Real.sqrt 2))
    (hasDerivAt_neg' (hfx.div_const (Real.sqrt 2))) using 1
  · ext x r; fin_cases r <;> simp [angMap2]
  · ext r; fin_cases r <;> simp [angMap2]

private lemma polarDet_angMap2 (dx dy x y : ℝ) :
    polarDet (angMap2 !₂[dx, dy]) (angMap2 !₂[x, y]) = (dx * y - dy * x) / 2 := by
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  simp only [polarDet_def, angMap2, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hne]
  rw [Real.sq_sqrt zero_le_two]
  ring

theorem ellipse2Seg_polarDet_pos {s : ℝ} (hs : s ∈ composedDomain ellipse2Seg 0) :
    0 < polarDet (polarAngDeriv ellipse2Seg (by decide) s)
      (polarAngCurve ellipse2Seg (by decide) s) := by
  obtain ⟨q, hx⟩ := mem_seg_Icc_composed ellipse2Seg (by decide) ellipse2Seg_isC1 hs
  fin_cases q
  · have hq : s ∈ Icc (0 : ℝ) 1 := by
      simpa [ellipse2_segLeft_val, ellipse2_segRight_val] using hx
    have hsub : Icc (0 : ℝ) 1 ⊆ composedDomain ellipse2Seg 0 := by
      rw [composedDomain_ellipse2Seg]; exact Icc_subset_Icc le_rfl (by norm_num)
    have hu : s - 0 ∈ Icc 0 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hdx := hasDerivAt_quadEllipseX_sub 0 s hu
    have hdy := hasDerivAt_quadEllipseY_sub 0 s hu
    have hpos := polarDet_quad_pair hu rfl rfl
    refine ellipse2Seg_polarDet_piece (by norm_num) hsub hq (fun x hx' ↦ ?_)
      (hasDerivAt_angMap2 hdx hdy) ?_
    · rw [ellipse2_piece_eval 0 (by simpa using hx')]; simp
    · rw [polarDet_angMap2]; exact hpos
  · have hq : s ∈ Icc (1 : ℝ) 2 := by
      simpa [ellipse2_segLeft_val, ellipse2_segRight_val, one_add_one_eq_two] using hx
    have hsub : Icc (1 : ℝ) 2 ⊆ composedDomain ellipse2Seg 0 := by
      rw [composedDomain_ellipse2Seg]; exact Icc_subset_Icc (by norm_num) (by norm_num)
    have hu : s - 1 ∈ Icc 0 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hdx := hasDerivAt_quadEllipseX_sub 1 s hu
    have hdy := hasDerivAt_quadEllipseY_sub 1 s hu
    have hpos := polarDet_quad_pair hu rfl rfl
    refine ellipse2Seg_polarDet_piece (by norm_num) hsub hq (fun x hx' ↦ ?_)
      (hasDerivAt_angMap2 hdy (hasDerivAt_neg' hdx)) ?_
    · rw [ellipse2_piece_eval 1 (by simpa [one_add_one_eq_two] using hx')]; simp
    · rw [polarDet_angMap2]; convert hpos using 1; ring
  · have hq : s ∈ Icc (2 : ℝ) 3 := by
      simpa [ellipse2_segLeft_val, ellipse2_segRight_val,
        show (2 : ℝ) + 1 = 3 by norm_num] using hx
    have hsub : Icc (2 : ℝ) 3 ⊆ composedDomain ellipse2Seg 0 := by
      rw [composedDomain_ellipse2Seg]; exact Icc_subset_Icc (by norm_num) (by norm_num)
    have hu : s - 2 ∈ Icc 0 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hdx := hasDerivAt_quadEllipseX_sub 2 s hu
    have hdy := hasDerivAt_quadEllipseY_sub 2 s hu
    have hpos := polarDet_quad_pair hu rfl rfl
    refine ellipse2Seg_polarDet_piece (by norm_num) hsub hq (fun x hx' ↦ ?_)
      (hasDerivAt_angMap2 (hasDerivAt_neg' hdx) (hasDerivAt_neg' hdy)) ?_
    · rw [ellipse2_piece_eval 2 (by simpa [show (2 : ℝ) + 1 = 3 by norm_num] using hx')]; simp
    · rw [polarDet_angMap2]; convert hpos using 1; ring
  · have hq : s ∈ Icc (3 : ℝ) 4 := by
      simpa [ellipse2_segLeft_val, ellipse2_segRight_val,
        show (3 : ℝ) + 1 = 4 by norm_num] using hx
    have hsub : Icc (3 : ℝ) 4 ⊆ composedDomain ellipse2Seg 0 := by
      rw [composedDomain_ellipse2Seg]; exact Icc_subset_Icc (by norm_num) le_rfl
    have hu : s - 3 ∈ Icc 0 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hdx := hasDerivAt_quadEllipseX_sub 3 s hu
    have hdy := hasDerivAt_quadEllipseY_sub 3 s hu
    have hpos := polarDet_quad_pair hu rfl rfl
    refine ellipse2Seg_polarDet_piece (by norm_num) hsub hq (fun x hx' ↦ ?_)
      (hasDerivAt_angMap2 (hasDerivAt_neg' hdy) hdx) ?_
    · rw [ellipse2_piece_eval 3 (by simpa [show (3 : ℝ) + 1 = 4 by norm_num] using hx')]; simp
    · rw [polarDet_angMap2]; convert hpos using 1; ring

private lemma quadEllipseXY_inj {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Icc 0 1) (hu₂ : u₂ ∈ Icc 0 1)
    (hx : quadEllipseX u₁ = quadEllipseX u₂) (hy : quadEllipseY u₁ = quadEllipseY u₂) :
    u₁ = u₂ := by
  have hw₁ := quadEllipseDenom_pos hu₁
  have hw₂ := quadEllipseDenom_pos hu₂
  have hsub : quadEllipseX u₁ - quadEllipseY u₁ = quadEllipseX u₂ - quadEllipseY u₂ := by
    rw [hx, hy]
  have hs1 : quadEllipseX u₁ - quadEllipseY u₁ = (2 * u₁ - 1) / quadEllipseDenom u₁ := by
    rw [quadEllipseX, quadEllipseY, ← sub_div]; congr 1; ring
  have hs2 : quadEllipseX u₂ - quadEllipseY u₂ = (2 * u₂ - 1) / quadEllipseDenom u₂ := by
    rw [quadEllipseX, quadEllipseY, ← sub_div]; congr 1; ring
  rw [hs1, hs2, div_eq_div_iff hw₁.ne' hw₂.ne'] at hsub
  set z₁ := 2 * u₁ - 1
  set z₂ := 2 * u₂ - 1
  have hfac : 4 * (z₁ * quadEllipseDenom u₂ - z₂ * quadEllipseDenom u₁) =
      (z₁ - z₂) * ((2 + Real.sqrt 2) - (2 - Real.sqrt 2) * z₁ * z₂) := by
    simp only [z₁, z₂, quadEllipseDenom_def]; ring
  have h0 : 4 * (z₁ * quadEllipseDenom u₂ - z₂ * quadEllipseDenom u₁) = 0 := by linarith
  rw [hfac, mul_eq_zero] at h0
  rcases h0 with hzz | hpos
  · linarith
  · have hz1 : |z₁| ≤ 1 := abs_le.mpr ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
    have hz2 : |z₂| ≤ 1 := abs_le.mpr ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩
    have hprod : z₁ * z₂ ≤ 1 := le_trans (le_abs_self _)
      (by rw [abs_mul]; nlinarith [abs_nonneg z₁, abs_nonneg z₂])
    have hsqrt_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpos' : 0 < (2 + Real.sqrt 2) - (2 - Real.sqrt 2) * z₁ * z₂ := by
      have : (2 - Real.sqrt 2) * (z₁ * z₂) ≤ (2 - Real.sqrt 2) * 1 :=
        mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hsqrt_lt.le)
      nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    linarith

private lemma quadEllipseX_nonneg {u : ℝ} (hu : u ∈ Icc 0 1) : 0 ≤ quadEllipseX u := by
  rw [quadEllipseX]
  refine div_nonneg ?_ (quadEllipseDenom_pos hu).le
  have h : (1 - Real.sqrt 2) * u ^ 2 + Real.sqrt 2 * u =
      Real.sqrt 2 * u * (1 - u) + u ^ 2 := by ring
  rw [h]
  exact add_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hu.1) (sub_nonneg.mpr hu.2))
    (sq_nonneg _)

private lemma quadEllipseY_nonneg {u : ℝ} (hu : u ∈ Icc 0 1) : 0 ≤ quadEllipseY u := by
  rw [quadEllipseY]
  refine div_nonneg ?_ (quadEllipseDenom_pos hu).le
  have h : (1 - Real.sqrt 2) * u ^ 2 - (2 - Real.sqrt 2) * u + 1 =
      (1 - u) ^ 2 + Real.sqrt 2 * u * (1 - u) := by ring
  rw [h]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hu.1) (sub_nonneg.mpr hu.2))

private lemma quadEllipseX_eq_zero {u : ℝ} (hu : u ∈ Icc 0 1) (hx : quadEllipseX u = 0) :
    u = 0 := by
  rw [quadEllipseX, div_eq_zero_iff] at hx
  rcases hx with hx | hw
  · have h : (1 - Real.sqrt 2) * u ^ 2 + Real.sqrt 2 * u =
        Real.sqrt 2 * u * (1 - u) + u ^ 2 := by ring
    have h1 : 0 ≤ Real.sqrt 2 * u * (1 - u) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hu.1) (sub_nonneg.mpr hu.2)
    have : u ^ 2 = 0 := by nlinarith [sq_nonneg u]
    exact sq_eq_zero_iff.mp this
  · exact absurd hw (quadEllipseDenom_pos hu).ne'

private lemma quadEllipseY_eq_zero {u : ℝ} (hu : u ∈ Icc 0 1) (hy : quadEllipseY u = 0) :
    u = 1 := by
  rw [quadEllipseY, div_eq_zero_iff] at hy
  rcases hy with hy | hw
  · have h : (1 - Real.sqrt 2) * u ^ 2 - (2 - Real.sqrt 2) * u + 1 =
        (1 - u) ^ 2 + Real.sqrt 2 * u * (1 - u) := by ring
    have h1 : 0 ≤ Real.sqrt 2 * u * (1 - u) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hu.1) (sub_nonneg.mpr hu.2)
    have : (1 - u) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - u)]
    linarith [sq_eq_zero_iff.mp this]
  · exact absurd hw (quadEllipseDenom_pos hu).ne'

private lemma composedEnd_ellipse2Seg : composedEnd ellipse2Seg 0 = 4 := by
  rw [composedEnd_def, Fin.sum_univ_four]
  simp [ellipse2Seg_apply, quadEllipseSeg_a, quadEllipseSeg_b]; norm_num

private lemma quad_pair_ne_zero {u : ℝ} (hu : u ∈ Icc 0 1) :
    ¬ (quadEllipseX u = 0 ∧ quadEllipseY u = 0) := by
  rintro ⟨hx, hy⟩
  have h0 := quadEllipseX_eq_zero hu hx
  have h1 := quadEllipseY_eq_zero hu hy
  linarith

theorem ellipse2Seg_polarAngCurve_ray_inj {s₁ s₂ lam : ℝ}
    (hs₁ : s₁ ∈ composedDomain ellipse2Seg 0) (hs₂ : s₂ ∈ composedDomain ellipse2Seg 0)
    (hlam : 0 < lam)
    (heq : polarAngCurve ellipse2Seg (by decide) s₁ =
      lam • polarAngCurve ellipse2Seg (by decide) s₂) :
    s₁ = s₂ ∨ (s₁ = 0 ∧ s₂ = composedEnd ellipse2Seg 0) ∨
      (s₁ = composedEnd ellipse2Seg 0 ∧ s₂ = 0) := by
  have hn1 := ellipse2Seg_polarAngCurve_norm hs₁
  have hn2 := ellipse2Seg_polarAngCurve_norm hs₂
  have hnorm := congrArg norm heq
  rw [norm_smul, Real.norm_of_nonneg hlam.le, hn1, hn2] at hnorm
  have hsqrt_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hlam1 : lam = 1 := by nlinarith
  rw [hlam1, one_smul, ellipse2Seg_polarAngCurve_eq hs₁, ellipse2Seg_polarAngCurve_eq hs₂] at heq
  have hcurve : ellipse2Curve 1 1 s₁ = ellipse2Curve 1 1 s₂ := angMap2_inj heq
  obtain ⟨q₁, hx₁⟩ := mem_seg_Icc_composed ellipse2Seg (by decide) ellipse2Seg_isC1 hs₁
  obtain ⟨q₂, hx₂⟩ := mem_seg_Icc_composed ellipse2Seg (by decide) ellipse2Seg_isC1 hs₂
  have hq₁ : s₁ ∈ Icc (q₁.1 : ℝ) (q₁.1 + 1) := by
    simpa [ellipse2_segLeft_val, ellipse2_segRight_val] using hx₁
  have hq₂ : s₂ ∈ Icc (q₂.1 : ℝ) (q₂.1 + 1) := by
    simpa [ellipse2_segLeft_val, ellipse2_segRight_val] using hx₂
  set u₁ := s₁ - q₁.1
  set u₂ := s₂ - q₂.1
  have hu₁ : u₁ ∈ Icc 0 1 := ⟨by linarith [hq₁.1], by linarith [hq₁.2]⟩
  have hu₂ : u₂ ∈ Icc 0 1 := ⟨by linarith [hq₂.1], by linarith [hq₂.2]⟩
  have hx1_nn := quadEllipseX_nonneg hu₁
  have hy1_nn := quadEllipseY_nonneg hu₁
  have hx2_nn := quadEllipseX_nonneg hu₂
  have hy2_nn := quadEllipseY_nonneg hu₂
  have hend := composedEnd_ellipse2Seg
  have hev₁ := ellipse2_piece_eval q₁ hq₁
  have hev₂ := ellipse2_piece_eval q₂ hq₂
  dsimp only at hev₁ hev₂
  have hu₁_eq : s₁ - (q₁.1 : ℝ) = u₁ := rfl
  have hu₂_eq : s₂ - (q₂.1 : ℝ) = u₂ := rfl
  rw [hu₁_eq] at hev₁
  rw [hu₂_eq] at hev₂
  rw [hev₁, hev₂] at hcurve
  fin_cases q₁ <;> fin_cases q₂ <;> dsimp only at hcurve <;>
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcurve <;>
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcurve <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
  · have hu := quadEllipseXY_inj hu₁ hu₂ hc0 hc1
    left; dsimp [u₁, u₂] at hu; norm_num at hu; linarith
  · have hu1 := quadEllipseY_eq_zero hu₁ (by linarith)
    have hu2 := quadEllipseX_eq_zero hu₂ (by linarith)
    left; dsimp [u₁, u₂] at hu1 hu2; norm_num at hu1 hu2; linarith
  · exfalso; exact quad_pair_ne_zero hu₁ ⟨by linarith, by linarith⟩
  · have hu1 := quadEllipseX_eq_zero hu₁ (by linarith)
    have hu2 := quadEllipseY_eq_zero hu₂ (by linarith)
    right; left; dsimp [u₁, u₂] at hu1 hu2; norm_num at hu1 hu2
    exact ⟨by linarith, by rw [hend]; linarith⟩
  · have hu1 := quadEllipseX_eq_zero hu₁ (by linarith)
    have hu2 := quadEllipseY_eq_zero hu₂ (by linarith)
    left; dsimp [u₁, u₂] at hu1 hu2; norm_num at hu1 hu2; linarith
  · have hu := quadEllipseXY_inj hu₁ hu₂ (by linarith) hc0
    left; dsimp [u₁, u₂] at hu; norm_num at hu; linarith
  · have hu1 := quadEllipseY_eq_zero hu₁ (by linarith)
    have hu2 := quadEllipseX_eq_zero hu₂ (by linarith)
    left; dsimp [u₁, u₂] at hu1 hu2; norm_num at hu1 hu2; linarith
  · exfalso; exact quad_pair_ne_zero hu₁ ⟨by linarith, by linarith⟩
  · exfalso; exact quad_pair_ne_zero hu₁ ⟨by linarith, by linarith⟩
  · have hu1 := quadEllipseX_eq_zero hu₁ (by linarith)
    have hu2 := quadEllipseY_eq_zero hu₂ (by linarith)
    left; dsimp [u₁, u₂] at hu1 hu2; norm_num at hu1 hu2; linarith
  · have hu := quadEllipseXY_inj hu₁ hu₂ (by linarith) (by linarith)
    left; dsimp [u₁, u₂] at hu; norm_num at hu; linarith
  · have hu1 := quadEllipseY_eq_zero hu₁ (by linarith)
    have hu2 := quadEllipseX_eq_zero hu₂ (by linarith)
    have h1' : s₁ - (2 : ℝ) = 1 := by simpa [u₁] using hu1
    have h2' : s₂ - (3 : ℝ) = 0 := by simpa [u₂] using hu2
    left; linarith
  · have hu1 := quadEllipseY_eq_zero hu₁ (by linarith)
    have hu2 := quadEllipseX_eq_zero hu₂ (by linarith)
    right; right; dsimp [u₁, u₂] at hu1 hu2; norm_num at hu1 hu2
    exact ⟨by rw [hend]; linarith, by linarith⟩
  · exfalso; exact quad_pair_ne_zero hu₁ ⟨by linarith, by linarith⟩
  · have hu1 := quadEllipseX_eq_zero hu₁ (by linarith)
    have hu2 := quadEllipseY_eq_zero hu₂ (by linarith)
    have h1' : s₁ - (3 : ℝ) = 0 := by simpa [u₁] using hu1
    have h2' : s₂ - (2 : ℝ) = 1 := by simpa [u₂] using hu2
    left; linarith
  · have hu := quadEllipseXY_inj hu₁ hu₂ hc1 (by linarith)
    left; dsimp [u₁, u₂] at hu; norm_num at hu; linarith

/-! ### 2. Cubic Angular Curve (`ellipse3Seg`) Star-Shapedness -/

/-- Linear isomorphism sending the cubic unit circle `ellipse3Curve 1 1` to
`polarAngCurve ellipse3Seg`. -/
noncomputable def angMap3 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v 1 / Real.sqrt 2, -(v 0 / (2 * Real.sqrt 2))]

private lemma angMap3_inj : Function.Injective angMap3 := by
  intro v w h
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
  simp only [angMap3, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  ext r; fin_cases r
  · have h2ne : 2 * Real.sqrt 2 ≠ 0 := mul_ne_zero two_ne_zero hne
    exact (div_left_inj₀ h2ne).mp (neg_inj.mp h1)
  · exact (div_left_inj₀ hne).mp h0

private lemma angMap3_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    angMap3 (c • v) = c • angMap3 v := by
  ext r; fin_cases r <;> simp [angMap3] <;> ring

private lemma angMap3_add (v w : EuclideanSpace ℝ (Fin 2)) :
    angMap3 (v + w) = angMap3 v + angMap3 w := by
  ext r; fin_cases r <;> simp [angMap3] <;> ring

private lemma angMap3_sum {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2)) :
    angMap3 (∑ i ∈ s, f i) = ∑ i ∈ s, angMap3 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext r; fin_cases r <;> simp [angMap3]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, angMap3_add, ih]

theorem ellipse3Seg_polarAngCurve_eq {s : ℝ} (hs : s ∈ composedDomain ellipse3Seg 0) :
    polarAngCurve ellipse3Seg (by decide) s = angMap3 (ellipse3Curve 1 1 s) := by
  rw [polarAngCurve_apply, ellipse3Curve_apply, splineCurve2D_apply, angMap3_sum]
  have hsum : (∑ i : Fin (etaTotal ellipse3Seg),
      mdbPeriodicBasisExt ellipse3Seg (by decide) i s •
        !₂[Real.cos (polarAngle (etaTotal ellipse3Seg) i),
          Real.sin (polarAngle (etaTotal ellipse3Seg) i)]) =
      ∑ j : Fin 4,
        mdbPeriodicBasis4 ellipse3Seg 0 (by decide) etaTotal_ellipse3Seg j s •
          !₂[Real.cos (polarAngle 4 j), Real.sin (polarAngle 4 j)] := by
    refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 2))
      (finCongr etaTotal_ellipse3Seg) _ _ fun i ↦ ?_
    have heq1 : mdbPeriodicBasisExt ellipse3Seg (by decide) i s =
        mdbPeriodicBasis4 ellipse3Seg 0 (by decide) etaTotal_ellipse3Seg
          (finCongr etaTotal_ellipse3Seg i) s := by
      rw [mdbPeriodicBasis4_apply, mdbPeriodicBasisExt_eq_of_mem _ _ _ hs]
      congr 1
    have hang : polarAngle (etaTotal ellipse3Seg) i =
        polarAngle 4 (finCongr etaTotal_ellipse3Seg i) := by
      simp [polarAngle_def, etaTotal_ellipse3Seg]
    rw [heq1, hang]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [angMap3_smul, polarAngle_four_vec j]
  congr 1
  fin_cases j <;> ext r <;> fin_cases r <;> simp [angMap3, ellipse3CtrlPts_def] <;> ring

private lemma ellipse3Seg_polarAngCurve_elliptic {s : ℝ}
    (hs : s ∈ composedDomain ellipse3Seg 0) :
    2 * (polarAngCurve ellipse3Seg (by decide) s 0) ^ 2 +
      8 * (polarAngCurve ellipse3Seg (by decide) s 1) ^ 2 = 1 := by
  rw [ellipse3Seg_polarAngCurve_eq hs]
  have hs2 : s ∈ Icc (0 : ℝ) 2 := by rwa [← composedDomain_ellipse3Seg]
  have hex := (isExactEllipse_iff _ _ _ _).mp
    (isExactEllipse_ellipse3Curve one_ne_zero one_ne_zero) s hs2
  simp only [div_one] at hex
  simp only [angMap3, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow, neg_sq, mul_pow]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hsq2]
  nlinarith [hex, hsq2]

theorem ellipse3Seg_polarAngCurve_norm_lb {s : ℝ} (hs : s ∈ composedDomain ellipse3Seg 0) :
    1 / (2 * Real.sqrt 2) ≤ ‖polarAngCurve ellipse3Seg (by decide) s‖ := by
  have hel := ellipse3Seg_polarAngCurve_elliptic hs
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (1 / (2 * Real.sqrt 2)) ^ 2 ≤ ‖polarAngCurve ellipse3Seg (by decide) s‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : 0 ≤ (polarAngCurve ellipse3Seg (by decide) s 0) ^ 2 := sq_nonneg _
    have hc : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by
      rw [div_pow, one_pow, mul_pow, hsq2]; norm_num
    linarith
  have h1 : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 2) := by positivity
  have h2 : 0 ≤ ‖polarAngCurve ellipse3Seg (by decide) s‖ := norm_nonneg _
  nlinarith

private noncomputable def cubicEllipseX (u : ℝ) : ℝ :=
  (2 * u * (1 - u)) / cubicEllipseDenom u

private noncomputable def cubicEllipseY (u : ℝ) : ℝ :=
  (1 - 2 * u) / cubicEllipseDenom u

private lemma hasDerivAt_cubicEllipseX (u : ℝ) :
    HasDerivAt cubicEllipseX
      (((2 - 4 * u) * cubicEllipseDenom u - (2 * u * (1 - u)) * (4 * u - 2)) /
        cubicEllipseDenom u ^ 2) u := by
  have hn : HasDerivAt (fun x : ℝ ↦ (-2) * x ^ 2 + 2 * x + 0) (2 * (-2) * u + 2) u :=
    hasDerivAt_quadPoly (-2) 2 0 u
  have hq := hn.div (cubicEllipseDenom_deriv u) (cubicEllipseDenom_pos u).ne'
  convert hq using 1
  · ext x; simp only [Pi.div_apply, cubicEllipseX]; ring
  · ring

private lemma hasDerivAt_cubicEllipseY (u : ℝ) :
    HasDerivAt cubicEllipseY
      ((-2 * cubicEllipseDenom u - (1 - 2 * u) * (4 * u - 2)) /
        cubicEllipseDenom u ^ 2) u := by
  have hn : HasDerivAt (fun x : ℝ ↦ 0 * x ^ 2 + (-2) * x + 1) (2 * 0 * u + (-2)) u :=
    hasDerivAt_quadPoly 0 (-2) 1 u
  have hq := hn.div (cubicEllipseDenom_deriv u) (cubicEllipseDenom_pos u).ne'
  convert hq using 1
  · ext x; simp only [Pi.div_apply, cubicEllipseY]; ring
  · ring

private lemma ellipse3_piece_eval (q : Fin 2) {s : ℝ} (hs : s ∈ Icc (q.1 : ℝ) (q.1 + 1)) :
    let u := s - q.1
    ellipse3Curve 1 1 s =
      match q with
      | 0 => !₂[cubicEllipseX u, cubicEllipseY u]
      | 1 => !₂[-cubicEllipseX u, -cubicEllipseY u] := by
  intro u
  have hx : s ∈ Icc (segLeft ellipse3Seg 0 q) (segRight ellipse3Seg 0 q) := by
    simpa [ellipse3_segLeft_val, ellipse3_segRight_val] using hs
  have hu : u ∈ Icc 0 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have harg : s - segLeft ellipse3Seg 0 q + (ellipse3Seg q).a = u := by
    simp [u, ellipse3_segLeft_val, ellipse3Seg_apply, cubicEllipseSeg_a]
  have hev : ∀ g : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ j : Fin 4,
        (∑ i : Fin 4, ellipse3ExtractMat i ⟨4 * q.1 + j.1, by omega⟩ •
          ellipse3CtrlPts 1 1 i) = g j) →
      ellipse3Curve 1 1 s =
        ∑ j : Fin 4, (cubicEllipseSeg 1).basisFun
          (Fin.cast (cubicEllipseSeg_dim 1).symm j) u • g j := by
    intro g hg
    have hdim : (ellipse3Seg q).dim = 4 := by rw [ellipse3Seg_apply, cubicEllipseSeg_dim]
    have h := mdbPeriodicBasis4_piece_eval ellipse3Seg (by decide) ellipse3Seg_isC1
      etaTotal_ellipse3Seg totalDim_ellipse3Seg extractMatPer_ellipse3Seg (ellipse3CtrlPts 1 1)
      q hx hdim g fun j ↦ by
        rw [← hg j]; simp_rw [ellipse3_cumDim_val q]
    rw [ellipse3Curve_apply, h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [harg, seg_eq_basisFun (ellipse3Seg_apply q) hdim (cubicEllipseSeg_dim 1) j u]
  have hbf := fun j ↦ cubicEllipseSeg_basisFun_apply zero_lt_one j hu
  fin_cases q <;> dsimp only
  · rw [hev ![!₂[0, 1], !₂[2, 1], !₂[2, -1], !₂[0, -1]] fun j ↦ by
      ext r; fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse3ExtractMat_def, ellipse3CtrlPts_def] <;> ring]
    ext r; simp_rw [hbf]
    fin_cases r <;> simp [Fin.sum_univ_four, cubicEllipseX, cubicEllipseY, div_one] <;> ring
  · rw [hev ![!₂[0, -1], !₂[-2, -1], !₂[-2, 1], !₂[0, 1]] fun j ↦ by
      ext r; fin_cases j <;> fin_cases r <;>
        simp [Fin.sum_univ_four, ellipse3ExtractMat_def, ellipse3CtrlPts_def] <;> ring]
    ext r; simp_rw [hbf]
    fin_cases r <;> simp [Fin.sum_univ_four, cubicEllipseX, cubicEllipseY, div_one] <;> ring

private lemma hasDerivAt_cubicEllipseX_sub (k s : ℝ) :
    HasDerivAt (fun x ↦ cubicEllipseX (x - k))
      (((2 - 4 * (s - k)) * cubicEllipseDenom (s - k) -
          (2 * (s - k) * (1 - (s - k))) * (4 * (s - k) - 2)) /
        cubicEllipseDenom (s - k) ^ 2) s := by
  have h := (hasDerivAt_cubicEllipseX (s - k)).comp s ((hasDerivAt_id s).sub_const k)
  convert h using 1
  · ext x; dsimp
  · ring

private lemma hasDerivAt_cubicEllipseY_sub (k s : ℝ) :
    HasDerivAt (fun x ↦ cubicEllipseY (x - k))
      ((-2 * cubicEllipseDenom (s - k) - (1 - 2 * (s - k)) * (4 * (s - k) - 2)) /
        cubicEllipseDenom (s - k) ^ 2) s := by
  have h := (hasDerivAt_cubicEllipseY (s - k)).comp s ((hasDerivAt_id s).sub_const k)
  convert h using 1
  · ext x; dsimp
  · ring

private lemma hasDerivAt_angMap3 {fx fy : ℝ → ℝ} {dfx dfy s : ℝ}
    (hfx : HasDerivAt fx dfx s) (hfy : HasDerivAt fy dfy s) :
    HasDerivAt (fun x ↦ angMap3 !₂[fx x, fy x]) (angMap3 !₂[dfx, dfy]) s := by
  convert hasDerivAt_pair2 (hfy.div_const (Real.sqrt 2))
    (hasDerivAt_neg' (hfx.div_const (2 * Real.sqrt 2))) using 1
  · ext x r; fin_cases r <;> simp [angMap3]
  · ext r; fin_cases r <;> simp [angMap3]

private lemma polarDet_angMap3 (dx dy x y : ℝ) :
    polarDet (angMap3 !₂[dx, dy]) (angMap3 !₂[x, y]) = (dx * y - dy * x) / 4 := by
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  simp only [polarDet_def, angMap3, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hne]
  rw [Real.sq_sqrt zero_le_two]
  ring

private lemma polarDet_cubic_pair (u : ℝ) :
    let dx := ((2 - 4 * u) * cubicEllipseDenom u - (2 * u * (1 - u)) * (4 * u - 2)) /
      cubicEllipseDenom u ^ 2
    let dy := (-2 * cubicEllipseDenom u - (1 - 2 * u) * (4 * u - 2)) / cubicEllipseDenom u ^ 2
    0 < (dx * cubicEllipseY u - dy * cubicEllipseX u) / 4 := by
  intro dx dy
  have hw_pos : 0 < cubicEllipseDenom u := cubicEllipseDenom_pos u
  have hident : (dx * cubicEllipseY u - dy * cubicEllipseX u) / 4 =
      1 / (2 * cubicEllipseDenom u) := by
    dsimp [dx, dy]; rw [cubicEllipseX, cubicEllipseY]
    have hw_ne : cubicEllipseDenom u ≠ 0 := hw_pos.ne'
    field_simp [hw_ne]; rw [cubicEllipseDenom_def]; ring
  rw [hident]; positivity

private lemma ellipse3Seg_polarDet_piece {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ composedDomain ellipse3Seg 0) {s : ℝ} (hs : s ∈ Icc a b)
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} {dg : EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ x ∈ Icc a b, angMap3 (ellipse3Curve 1 1 x) = g x)
    (hgd : HasDerivAt g dg s)
    (hpos : 0 < polarDet dg (g s)) :
    0 < polarDet (polarAngDeriv ellipse3Seg (by decide) s)
      (polarAngCurve ellipse3Seg (by decide) s) := by
  have heq : ∀ x ∈ Icc a b, polarAngCurve ellipse3Seg (by decide) x = g x := fun x hx ↦ by
    rw [ellipse3Seg_polarAngCurve_eq (hsub hx), hg x hx]
  have hd := polarAngDeriv_eq_of_piece ellipse3Seg (by decide) ellipse3Seg_isC1 hab hsub heq hs hgd
  rw [hd, heq s hs]
  exact hpos

theorem ellipse3Seg_polarDet_pos {s : ℝ} (hs : s ∈ composedDomain ellipse3Seg 0) :
    0 < polarDet (polarAngDeriv ellipse3Seg (by decide) s)
      (polarAngCurve ellipse3Seg (by decide) s) := by
  obtain ⟨q, hx⟩ := mem_seg_Icc_composed ellipse3Seg (by decide) ellipse3Seg_isC1 hs
  fin_cases q
  · have hq : s ∈ Icc (0 : ℝ) 1 := by
      simpa [ellipse3_segLeft_val, ellipse3_segRight_val] using hx
    have hsub : Icc (0 : ℝ) 1 ⊆ composedDomain ellipse3Seg 0 := by
      rw [composedDomain_ellipse3Seg]; exact Icc_subset_Icc le_rfl (by norm_num)
    have hdx := hasDerivAt_cubicEllipseX_sub 0 s
    have hdy := hasDerivAt_cubicEllipseY_sub 0 s
    have hpos := polarDet_cubic_pair (s - 0)
    refine ellipse3Seg_polarDet_piece (by norm_num) hsub hq (fun x hx' ↦ ?_)
      (hasDerivAt_angMap3 hdx hdy) ?_
    · rw [ellipse3_piece_eval 0 (by simpa using hx')]; simp
    · rw [polarDet_angMap3]; exact hpos
  · have hq : s ∈ Icc (1 : ℝ) 2 := by
      simpa [ellipse3_segLeft_val, ellipse3_segRight_val, one_add_one_eq_two] using hx
    have hsub : Icc (1 : ℝ) 2 ⊆ composedDomain ellipse3Seg 0 := by
      rw [composedDomain_ellipse3Seg]; exact Icc_subset_Icc (by norm_num) le_rfl
    have hdx := hasDerivAt_cubicEllipseX_sub 1 s
    have hdy := hasDerivAt_cubicEllipseY_sub 1 s
    have hpos := polarDet_cubic_pair (s - 1)
    refine ellipse3Seg_polarDet_piece (by norm_num) hsub hq (fun x hx' ↦ ?_)
      (hasDerivAt_angMap3 (hasDerivAt_neg' hdx) (hasDerivAt_neg' hdy)) ?_
    · rw [ellipse3_piece_eval 1 (by simpa [one_add_one_eq_two] using hx')]; simp
    · rw [polarDet_angMap3]; convert hpos using 1; ring

private lemma cubicEllipseY_inj {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Icc 0 1) (hu₂ : u₂ ∈ Icc 0 1)
    (hy : cubicEllipseY u₁ = cubicEllipseY u₂) : u₁ = u₂ := by
  have hw₁ := cubicEllipseDenom_pos u₁
  have hw₂ := cubicEllipseDenom_pos u₂
  rw [cubicEllipseY, cubicEllipseY, div_eq_div_iff hw₁.ne' hw₂.ne'] at hy
  set z₁ := 1 - 2 * u₁
  set z₂ := 1 - 2 * u₂
  have hfac : 2 * (z₁ * cubicEllipseDenom u₂ - z₂ * cubicEllipseDenom u₁) =
      (z₁ - z₂) * (1 - z₁ * z₂) := by
    simp only [z₁, z₂, cubicEllipseDenom_def]; ring
  have h0 : 2 * (z₁ * cubicEllipseDenom u₂ - z₂ * cubicEllipseDenom u₁) = 0 := by linarith
  rw [hfac, mul_eq_zero] at h0
  rcases h0 with hzz | h1
  · linarith
  · have hz1 : z₁ ^ 2 ≤ 1 := by nlinarith [hu₁.1, hu₁.2]
    have hz2 : z₂ ^ 2 ≤ 1 := by nlinarith [hu₂.1, hu₂.2]
    have hsq : z₁ = z₂ := by nlinarith [sq_nonneg (z₁ - z₂)]
    linarith

private lemma cubicEllipseX_nonneg {u : ℝ} (hu : u ∈ Icc 0 1) : 0 ≤ cubicEllipseX u := by
  rw [cubicEllipseX]
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hu.1) (sub_nonneg.mpr hu.2))
    (cubicEllipseDenom_pos u).le

private lemma cubicEllipseX_eq_zero {u : ℝ} (hx : cubicEllipseX u = 0) : u = 0 ∨ u = 1 := by
  rw [cubicEllipseX, div_eq_zero_iff] at hx
  rcases hx with hx | hw
  · rcases mul_eq_zero.mp hx with h | h
    · rcases mul_eq_zero.mp h with h2 | h0
      · norm_num at h2
      · exact Or.inl h0
    · exact Or.inr (by linarith)
  · exact absurd hw (cubicEllipseDenom_pos u).ne'

private lemma composedEnd_ellipse3Seg : composedEnd ellipse3Seg 0 = 2 := by
  rw [composedEnd_def, Fin.sum_univ_two]
  simp [ellipse3Seg_apply, cubicEllipseSeg_a, cubicEllipseSeg_b]; norm_num

theorem ellipse3Seg_polarAngCurve_ray_inj {s₁ s₂ lam : ℝ}
    (hs₁ : s₁ ∈ composedDomain ellipse3Seg 0) (hs₂ : s₂ ∈ composedDomain ellipse3Seg 0)
    (hlam : 0 < lam)
    (heq : polarAngCurve ellipse3Seg (by decide) s₁ =
      lam • polarAngCurve ellipse3Seg (by decide) s₂) :
    s₁ = s₂ ∨ (s₁ = 0 ∧ s₂ = composedEnd ellipse3Seg 0) ∨
      (s₁ = composedEnd ellipse3Seg 0 ∧ s₂ = 0) := by
  have hel1 := ellipse3Seg_polarAngCurve_elliptic hs₁
  have hel2 := ellipse3Seg_polarAngCurve_elliptic hs₂
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  simp only [PiLp.smul_apply, smul_eq_mul] at hc0 hc1
  have hlam2 : lam ^ 2 = 1 := by
    have h : 2 * (polarAngCurve ellipse3Seg (by decide) s₁ 0) ^ 2 +
        8 * (polarAngCurve ellipse3Seg (by decide) s₁ 1) ^ 2 =
        lam ^ 2 * (2 * (polarAngCurve ellipse3Seg (by decide) s₂ 0) ^ 2 +
          8 * (polarAngCurve ellipse3Seg (by decide) s₂ 1) ^ 2) := by
      rw [hc0, hc1]; ring
    nlinarith
  have hlam1 : lam = 1 := by nlinarith
  rw [hlam1, one_smul, ellipse3Seg_polarAngCurve_eq hs₁, ellipse3Seg_polarAngCurve_eq hs₂] at heq
  have hcurve : ellipse3Curve 1 1 s₁ = ellipse3Curve 1 1 s₂ := angMap3_inj heq
  obtain ⟨q₁, hx₁⟩ := mem_seg_Icc_composed ellipse3Seg (by decide) ellipse3Seg_isC1 hs₁
  obtain ⟨q₂, hx₂⟩ := mem_seg_Icc_composed ellipse3Seg (by decide) ellipse3Seg_isC1 hs₂
  have hq₁ : s₁ ∈ Icc (q₁.1 : ℝ) (q₁.1 + 1) := by
    simpa [ellipse3_segLeft_val, ellipse3_segRight_val] using hx₁
  have hq₂ : s₂ ∈ Icc (q₂.1 : ℝ) (q₂.1 + 1) := by
    simpa [ellipse3_segLeft_val, ellipse3_segRight_val] using hx₂
  set u₁ := s₁ - q₁.1
  set u₂ := s₂ - q₂.1
  have hu₁ : u₁ ∈ Icc 0 1 := ⟨by linarith [hq₁.1], by linarith [hq₁.2]⟩
  have hu₂ : u₂ ∈ Icc 0 1 := ⟨by linarith [hq₂.1], by linarith [hq₂.2]⟩
  have hx1_nn := cubicEllipseX_nonneg hu₁
  have hx2_nn := cubicEllipseX_nonneg hu₂
  have hend := composedEnd_ellipse3Seg
  have hev₁ := ellipse3_piece_eval q₁ hq₁
  have hev₂ := ellipse3_piece_eval q₂ hq₂
  dsimp only at hev₁ hev₂
  have hu₁_eq : s₁ - (q₁.1 : ℝ) = u₁ := rfl
  have hu₂_eq : s₂ - (q₂.1 : ℝ) = u₂ := rfl
  rw [hu₁_eq] at hev₁
  rw [hu₂_eq] at hev₂
  rw [hev₁, hev₂] at hcurve
  fin_cases q₁ <;> fin_cases q₂ <;> dsimp only at hcurve <;>
    have hp0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcurve <;>
    have hp1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcurve <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1
  · have hu := cubicEllipseY_inj hu₁ hu₂ hp1
    left; dsimp [u₁, u₂] at hu; norm_num at hu; linarith
  · have hx0 : cubicEllipseX u₁ = 0 := by linarith
    have hy0 : cubicEllipseX u₂ = 0 := by linarith
    rcases cubicEllipseX_eq_zero hx0 with h1 | h1 <;>
      rcases cubicEllipseX_eq_zero hy0 with h2 | h2
    · rw [h1, h2] at hp1; simp only [cubicEllipseY, cubicEllipseDenom_def] at hp1; norm_num at hp1
    · right; left; dsimp [u₁, u₂] at h1 h2; norm_num at h1 h2
      exact ⟨by linarith, by rw [hend]; linarith⟩
    · left; dsimp [u₁, u₂] at h1 h2; norm_num at h1 h2; linarith
    · rw [h1, h2] at hp1; simp only [cubicEllipseY, cubicEllipseDenom_def] at hp1; norm_num at hp1
  · have hx0 : cubicEllipseX u₁ = 0 := by linarith
    have hy0 : cubicEllipseX u₂ = 0 := by linarith
    rcases cubicEllipseX_eq_zero hx0 with h1 | h1 <;>
      rcases cubicEllipseX_eq_zero hy0 with h2 | h2
    · rw [h1, h2] at hp1; simp only [cubicEllipseY, cubicEllipseDenom_def] at hp1; norm_num at hp1
    · left; dsimp [u₁, u₂] at h1 h2; norm_num at h1 h2; linarith
    · right; right; dsimp [u₁, u₂] at h1 h2; norm_num at h1 h2
      exact ⟨by rw [hend]; linarith, by linarith⟩
    · rw [h1, h2] at hp1; simp only [cubicEllipseY, cubicEllipseDenom_def] at hp1; norm_num at hp1
  · have hu := cubicEllipseY_inj hu₁ hu₂ (by linarith)
    left; dsimp [u₁, u₂] at hu; norm_num at hu; linarith

/-! ### 3. Main Polar-Map Regularity Theorems -/

/-- Polar-map regularity for the bi-degree `(2,2)` ellipsoid (`ssec:ellipsoid22`). -/
theorem isRegularPolarMap_ellipsoid22 :
    IsRegularPolarMap ellipse2Seg ellipsoid22SegT (by decide) :=
  isRegularPolarMap_of_rad_ang ellipse2Seg ellipsoid22SegT (by decide) (by decide)
    ellipse2Seg_isC1 ellipsoid22SegT_isC1
    (by positivity : 0 < Real.sqrt 2 / 6) (by positivity : 0 < 1 / Real.sqrt 2)
    ellipsoid22_polarRadFn_zero ellipsoid22_polarRadFn_end
    (fun _ ht ↦ ellipsoid22_polarRadDeriv_lb ht)
    (fun _ hs ↦ (ellipse2Seg_polarAngCurve_norm hs).ge)
    (fun _ hs ↦ ellipse2Seg_polarDet_pos hs)
    (fun _ hs₁ _ hs₂ _ hlam heq ↦ ellipse2Seg_polarAngCurve_ray_inj hs₁ hs₂ hlam heq)

/-- Top-pole polar-map regularity for the bi-degree `(2,2)` ellipsoid (`ssec:ellipsoid22`). -/
theorem isRegularTopPolarMap_ellipsoid22 :
    IsRegularTopPolarMap ellipse2Seg ellipsoid22SegT (by decide) :=
  isRegularTopPolarMap_of_rad_ang ellipse2Seg ellipsoid22SegT (by decide) (by decide)
    ellipse2Seg_isC1 ellipsoid22SegT_isC1
    (by positivity : 0 < Real.sqrt 2 / 6) (by positivity : 0 < 1 / Real.sqrt 2)
    ellipsoid22_polarRadFn_zero ellipsoid22_polarRadFn_end
    (fun _ ht ↦ ellipsoid22_polarRadDeriv_lb ht)
    (fun _ hs ↦ (ellipse2Seg_polarAngCurve_norm hs).ge)
    (fun _ hs ↦ ellipse2Seg_polarDet_pos hs)
    (fun _ hs₁ _ hs₂ _ hlam heq ↦ ellipse2Seg_polarAngCurve_ray_inj hs₁ hs₂ hlam heq)

/-- Polar-map regularity for the bi-degree `(2,3)` ellipsoid (`ssec:ellipsoid23`). -/
theorem isRegularPolarMap_ellipsoid23 :
    IsRegularPolarMap ellipse2Seg ellipsoid3SegT (by decide) :=
  isRegularPolarMap_of_rad_ang ellipse2Seg ellipsoid3SegT (by decide) (by decide)
    ellipse2Seg_isC1 ellipsoid3SegT_isC1
    (by norm_num : (0 : ℝ) < 1 / 3) (by positivity : 0 < 1 / Real.sqrt 2)
    ellipsoid3_polarRadFn_zero ellipsoid3_polarRadFn_end
    (fun _ ht ↦ ellipsoid3_polarRadDeriv_lb ht)
    (fun _ hs ↦ (ellipse2Seg_polarAngCurve_norm hs).ge)
    (fun _ hs ↦ ellipse2Seg_polarDet_pos hs)
    (fun _ hs₁ _ hs₂ _ hlam heq ↦ ellipse2Seg_polarAngCurve_ray_inj hs₁ hs₂ hlam heq)

/-- Top-pole polar-map regularity for the bi-degree `(2,3)` ellipsoid (`ssec:ellipsoid23`). -/
theorem isRegularTopPolarMap_ellipsoid23 :
    IsRegularTopPolarMap ellipse2Seg ellipsoid3SegT (by decide) :=
  isRegularTopPolarMap_of_rad_ang ellipse2Seg ellipsoid3SegT (by decide) (by decide)
    ellipse2Seg_isC1 ellipsoid3SegT_isC1
    (by norm_num : (0 : ℝ) < 1 / 3) (by positivity : 0 < 1 / Real.sqrt 2)
    ellipsoid3_polarRadFn_zero ellipsoid3_polarRadFn_end
    (fun _ ht ↦ ellipsoid3_polarRadDeriv_lb ht)
    (fun _ hs ↦ (ellipse2Seg_polarAngCurve_norm hs).ge)
    (fun _ hs ↦ ellipse2Seg_polarDet_pos hs)
    (fun _ hs₁ _ hs₂ _ hlam heq ↦ ellipse2Seg_polarAngCurve_ray_inj hs₁ hs₂ hlam heq)

/-- Polar-map regularity for the bi-degree `(3,3)` ellipsoid (`ssec:ellipsoid33`). -/
theorem isRegularPolarMap_ellipsoid33 :
    IsRegularPolarMap ellipse3Seg ellipsoid3SegT (by decide) :=
  isRegularPolarMap_of_rad_ang ellipse3Seg ellipsoid3SegT (by decide) (by decide)
    ellipse3Seg_isC1 ellipsoid3SegT_isC1
    (by norm_num : (0 : ℝ) < 1 / 3) (by positivity : 0 < 1 / (2 * Real.sqrt 2))
    ellipsoid3_polarRadFn_zero ellipsoid3_polarRadFn_end
    (fun _ ht ↦ ellipsoid3_polarRadDeriv_lb ht)
    (fun _ hs ↦ ellipse3Seg_polarAngCurve_norm_lb hs)
    (fun _ hs ↦ ellipse3Seg_polarDet_pos hs)
    (fun _ hs₁ _ hs₂ _ hlam heq ↦ ellipse3Seg_polarAngCurve_ray_inj hs₁ hs₂ hlam heq)

/-- Top-pole polar-map regularity for the bi-degree `(3,3)` ellipsoid (`ssec:ellipsoid33`). -/
theorem isRegularTopPolarMap_ellipsoid33 :
    IsRegularTopPolarMap ellipse3Seg ellipsoid3SegT (by decide) :=
  isRegularTopPolarMap_of_rad_ang ellipse3Seg ellipsoid3SegT (by decide) (by decide)
    ellipse3Seg_isC1 ellipsoid3SegT_isC1
    (by norm_num : (0 : ℝ) < 1 / 3) (by positivity : 0 < 1 / (2 * Real.sqrt 2))
    ellipsoid3_polarRadFn_zero ellipsoid3_polarRadFn_end
    (fun _ ht ↦ ellipsoid3_polarRadDeriv_lb ht)
    (fun _ hs ↦ ellipse3Seg_polarAngCurve_norm_lb hs)
    (fun _ hs ↦ ellipse3Seg_polarDet_pos hs)
    (fun _ hs₁ _ hs₂ _ hlam heq ↦ ellipse3Seg_polarAngCurve_ray_inj hs₁ hs₂ hlam heq)

end Papers.arxiv_2012_03229
