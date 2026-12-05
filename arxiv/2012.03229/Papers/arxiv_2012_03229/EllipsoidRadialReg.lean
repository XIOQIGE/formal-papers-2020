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

public import Papers.arxiv_2012_03229.EllipsoidPolarMaps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Radial Polar-Map Bounds and Derivative Reductions for 3D Ellipsoids

Provides piecewise closed-form derivative bridges and exact radial monotonicity/derivative
bounds for the `(2,2)`, `(2,3)`, and `(3,3)` ellipsoid constructions of Section 3.4
(`conics_3d.tex:517-696`) in `arXiv:2012.03229`:

1. **Piecewise spline & derivative bridges**: `mdbSplineComb_piece_eval`,
   `polarRadDeriv_eq_of_piece`, `polarAngDeriv_eq_of_piece`, `hasDerivAt_quadPoly`,
   `hasDerivAt_pair2`, and `polarAngle_four_vec`.
2. **Radial bounds for `ellipsoid22SegT`**: `ellipsoid22_polarRadFn_zero`,
   `ellipsoid22_polarRadFn_end`, and `ellipsoid22_polarRadDeriv_lb` (`√2 / 6 ≤ r'(t)`).
3. **Radial bounds for `ellipsoid3SegT`**: `ellipsoid3_polarRadFn_zero`,
   `ellipsoid3_polarRadFn_end`, and `ellipsoid3_polarRadDeriv_lb` (`1 / 3 ≤ r'(t)`).

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.4 (`conics_3d.tex:517-696`): `ellipsoid22_polarRadFn_zero`,
  `ellipsoid22_polarRadFn_end`, `ellipsoid22_polarRadDeriv_lb`, `ellipsoid3_polarRadFn_zero`,
  `ellipsoid3_polarRadFn_end`, `ellipsoid3_polarRadDeriv_lb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix Set
open scoped Topology

/-! ### 1. Segment-Wise Evaluators and Closed-Form Derivative Bridges -/

theorem mem_seg_Icc_composed {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) {t : ℝ} (ht : t ∈ composedDomain seg 0) :
    ∃ q : Fin m, t ∈ Icc (segLeft seg 0 q) (segRight seg 0 q) := by
  obtain ⟨q, hq, _⟩ := exists_unique_segment_of_mem_composedDomain seg 0 hm hseg ht
  refine ⟨q, ?_⟩
  rcases hq with h | h
  · exact ⟨h.1, h.2.le⟩
  · rw [h.2]; exact ⟨(segLeft_lt_segRight seg 0 hseg q).le, le_rfl⟩

/-- Segment-wise evaluation of a non-periodic `mdbSplineBasis` combination via `extractMat`. -/
theorem mdbSplineComb_piece_eval {m M N : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (h_dim : mdbDim seg = M) (h_tot : totalDim seg = N)
    {H : Matrix (Fin M) (Fin N) ℝ}
    (hH : Matrix.reindex (finCongr h_dim) (finCongr h_tot) (extractMat seg) = H)
    (f : Fin M → ℝ) (q : Fin m) {x : ℝ}
    (hx : x ∈ Icc (segLeft seg 0 q) (segRight seg 0 q))
    {d : ℕ} (hd : (seg q).dim = d) (g : Fin d → ℝ)
    (hg : ∀ j : Fin d,
      (∑ i : Fin M,
        H i ⟨cumDim seg q.1 + j.1, by
          rw [← h_tot]
          have h1 := cumDim_le_totalDim seg (q.1 + 1)
          rw [cumDim_succ, hd] at h1
          omega⟩ * f i) = g j) :
    (∑ i : Fin M, mdbSplineBasis seg 0 (Fin.cast h_dim.symm i) x * f i) =
      ∑ j : Fin d,
        (seg q).basisFun (Fin.cast hd.symm j) (x - segLeft seg 0 q + (seg q).a) * g j := by
  let f' : Fin (mdbDim seg) → ℝ := f ∘ Fin.cast h_dim
  let g0 : Fin (totalDim seg) → ℝ := (extractMat seg)ᵀ *ᵥ f'
  have hg0 : IsC1JoinCoeffs seg hseg g0 := isC1JoinCoeffs_extractMat_transpose seg hm hseg f'
  have hval : ∀ i : Fin m, ∀ hi : i.1 + 1 < m,
      g0 (globalCol seg i ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩) =
      g0 (globalCol seg ⟨i.1 + 1, hi⟩
        ⟨0, by have := (hseg ⟨i.1 + 1, hi⟩).three_le_dim; omega⟩) :=
    fun i hi ↦ ((isC1JoinCoeffs_iff seg hseg g0).mp hg0 i hi).1
  have hlhs : (∑ i : Fin M, mdbSplineBasis seg 0 (Fin.cast h_dim.symm i) x * f i) =
      ∑ K : Fin (totalDim seg), g0 K * piecewiseBasis seg 0 K x := by
    have heq : (∑ i : Fin M, mdbSplineBasis seg 0 (Fin.cast h_dim.symm i) x * f i) =
        ∑ i : Fin (mdbDim seg), f' i * mdbSplineBasis seg 0 i x := by
      refine Fintype.sum_equiv (M := ℝ) (finCongr h_dim.symm) _ _ fun i ↦ ?_
      simp [f', mul_comm]
    rw [heq]
    simp_rw [mdbSplineBasis_def]
    exact basisExpansion_eq_sum_transpose (extractMat seg) (piecewiseBasis seg 0) f' x
  rw [hlhs, piecewiseComb_eq_segment_on_Icc seg 0 hseg hval q hx]
  refine Fintype.sum_equiv (M := ℝ) (finCongr hd) _ _ fun j ↦ ?_
  have hj_eq : Fin.cast hd.symm (finCongr hd j) = j := by ext; simp
  rw [hj_eq, mul_comm]
  congr 1
  rw [← hg (finCongr hd j)]
  dsimp only [g0, Matrix.mulVec, dotProduct, Matrix.transpose_apply, f']
  refine Fintype.sum_equiv (M := ℝ) (finCongr h_dim) _ _ fun i ↦ ?_
  have hcol_lt : cumDim seg q.1 + j.1 < N := by
    rw [← h_tot]
    have h1 := cumDim_le_totalDim seg (q.1 + 1)
    rw [cumDim_succ] at h1
    omega
  have hcol : globalCol seg q j = (finCongr h_tot).symm ⟨cumDim seg q.1 + j.1, hcol_lt⟩ := by
    ext; simp [globalCol_val]
  have hi_eq : (finCongr h_dim).symm (finCongr h_dim i) = i := by ext; simp
  have hH' := congrArg (fun Mat : Matrix (Fin M) (Fin N) ℝ ↦
      Mat (finCongr h_dim i) ⟨cumDim seg q.1 + j.1, hcol_lt⟩) hH
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hi_eq, ← hcol] at hH'
  have hidx_eq : (⟨cumDim seg q.1 + (finCongr hd j).1, by
      rw [← h_tot]
      have h1 := cumDim_le_totalDim seg (q.1 + 1)
      rw [cumDim_succ, hd] at h1
      omega⟩ : Fin N) = ⟨cumDim seg q.1 + j.1, hcol_lt⟩ := by
    ext; simp [finCongr_apply]
  rw [hidx_eq, ← hH']
  simp

/-- Compute `polarRadDeriv` on `[a, b]` from a closed-form differentiable formula on `[a, b]`. -/
theorem polarRadDeriv_eq_of_piece {mt : ℕ} (segT : Fin mt → NurbsSegment) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ composedDomain segT 0) {g : ℝ → ℝ}
    (heq : ∀ t ∈ Icc a b, polarRadFn segT t = g t) {t : ℝ} (ht : t ∈ Icc a b)
    {dg : ℝ} (hgd : HasDerivAt g dg t) :
    polarRadDeriv segT t = dg := by
  have hd1 : HasDerivWithinAt (polarRadFn segT) (polarRadDeriv segT t) (Icc a b) t :=
    (hasDerivWithinAt_polarRadFn segT hmt hsegT (hsub ht)).mono hsub
  have hd2 : HasDerivWithinAt (polarRadFn segT) dg (Icc a b) t :=
    hgd.hasDerivWithinAt.congr heq (heq t ht)
  have hu := uniqueDiffOn_Icc hab t ht
  exact (hd1.derivWithin hu).symm.trans (hd2.derivWithin hu)

/-- Compute `polarAngDeriv` on `[a, b]` from a closed-form differentiable formula on `[a, b]`. -/
theorem polarAngDeriv_eq_of_piece {ms : ℕ} (segS : Fin ms → NurbsSegment) (hms : 0 < ms)
    (hsegS : ∀ i, (segS i).IsC1) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ composedDomain segS 0) {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (heq : ∀ s ∈ Icc a b, polarAngCurve segS hms s = g s) {s : ℝ} (hs : s ∈ Icc a b)
    {dg : EuclideanSpace ℝ (Fin 2)} (hgd : HasDerivAt g dg s) :
    polarAngDeriv segS hms s = dg := by
  have hs_dom : s ∈ composedDomain segS 0 := hsub hs
  have hs_oo : s ∈ Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) := by
    rw [mem_composedDomain_iff] at hs_dom
    have hL := origin_lt_composedEnd segS 0 hms hsegS
    exact ⟨by linarith [hs_dom.1], by linarith [hs_dom.2]⟩
  have hd1 : HasDerivWithinAt (polarAngCurve segS hms) (polarAngDeriv segS hms s)
      (Icc a b) s :=
    (hasDerivAt_polarAngCurve segS hms hsegS hs_oo).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (polarAngCurve segS hms) dg (Icc a b) s :=
    hgd.hasDerivWithinAt.congr heq (heq s hs)
  have hu := uniqueDiffOn_Icc hab s hs
  exact (hd1.derivWithin hu).symm.trans (hd2.derivWithin hu)

theorem hasDerivAt_quadPoly (a b c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a * y ^ 2 + b * y + c) (2 * a * x + b) x := by
  have h1 := ((hasDerivAt_id x).pow 2).const_mul a
  have h2 := (hasDerivAt_id x).const_mul b
  convert (h1.add h2).add_const c using 1
  · ext y; simp
  · simp; ring

theorem hasDerivAt_pair2 {f g : ℝ → ℝ} {df dg s : ℝ}
    (hf : HasDerivAt f df s) (hg : HasDerivAt g dg s) :
    HasDerivAt (fun x ↦ !₂[f x, g x]) !₂[df, dg] s := by
  have h := (hf.smul_const !₂[(1 : ℝ), 0]).add (hg.smul_const !₂[0, (1 : ℝ)])
  convert h using 1
  · ext x r; fin_cases r <;> simp
  · ext r; fin_cases r <;> simp

theorem quadEllipseDenom_deriv (u : ℝ) :
    HasDerivAt quadEllipseDenom (2 * (2 - Real.sqrt 2) * u - (2 - Real.sqrt 2)) u := by
  have hp := hasDerivAt_quadPoly (2 - Real.sqrt 2) (-(2 - Real.sqrt 2)) 1 u
  have hev : quadEllipseDenom =ᶠ[𝓝 u]
      fun x : ℝ ↦ (2 - Real.sqrt 2) * x ^ 2 + -(2 - Real.sqrt 2) * x + 1 :=
    Filter.Eventually.of_forall fun x ↦ by simp only [quadEllipseDenom_def]; ring
  convert hp.congr_of_eventuallyEq hev using 1

theorem quadEllipseDenom_le_one {u : ℝ} (hu : u ∈ Icc 0 1) :
    quadEllipseDenom u ≤ 1 := by
  rw [quadEllipseDenom_def]
  have hsq : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hprod : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  nlinarith

theorem cubicEllipseDenom_deriv (s : ℝ) :
    HasDerivAt cubicEllipseDenom (4 * s - 2) s := by
  have hp := hasDerivAt_quadPoly 2 (-2) 1 s
  have hev : cubicEllipseDenom =ᶠ[𝓝 s] fun x : ℝ ↦ 2 * x ^ 2 + (-2) * x + 1 :=
    Filter.Eventually.of_forall fun x ↦ by simp only [cubicEllipseDenom_def]; ring
  convert hp.congr_of_eventuallyEq hev using 1
  ring

theorem cubicEllipseDenom_le_one {s : ℝ} (hs : s ∈ Icc 0 1) :
    cubicEllipseDenom s ≤ 1 := by
  rw [cubicEllipseDenom_def]
  have hprod : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  nlinarith

theorem polarAngle_four_vec (i : Fin 4) :
    !₂[Real.cos (polarAngle 4 i), Real.sin (polarAngle 4 i)] =
      ![!₂[1 / Real.sqrt 2, -(1 / Real.sqrt 2)],
        !₂[-(1 / Real.sqrt 2), -(1 / Real.sqrt 2)],
        !₂[-(1 / Real.sqrt 2), 1 / Real.sqrt 2],
        !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]] i := by
  have hinv : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hne]; linarith [hsq]
  ext r
  fin_cases i <;> dsimp only
  · have h : polarAngle 4 0 = 2 * Real.pi - Real.pi / 4 := by rw [polarAngle_def]; norm_num; ring
    fin_cases r <;>
      simp [h, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_four,
        Real.sin_pi_div_four, hinv]
  · have h : polarAngle 4 1 = Real.pi / 4 + Real.pi := by rw [polarAngle_def]; norm_num; ring
    fin_cases r <;>
      simp [h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four,
        Real.sin_pi_div_four, hinv]
  · have h : polarAngle 4 2 = Real.pi - Real.pi / 4 := by rw [polarAngle_def]; norm_num; ring
    fin_cases r <;>
      simp [h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
        Real.sin_pi_div_four, hinv]
  · have h : polarAngle 4 3 = Real.pi / 4 := by rw [polarAngle_def]; norm_num; ring
    fin_cases r <;>
      simp [h, Real.cos_pi_div_four, Real.sin_pi_div_four, hinv]

/-! ### 2. Radial Bounds for `ellipsoid22SegT` -/

private lemma seg_eq_basisFun {s₁ s₂ : NurbsSegment} (hs : s₁ = s₂) {d : ℕ}
    (h1 : s₁.dim = d) (h2 : s₂.dim = d) (j : Fin d) (u : ℝ) :
    s₁.basisFun (Fin.cast h1.symm j) u = s₂.basisFun (Fin.cast h2.symm j) u := by
  subst hs; rfl

private lemma ellipsoid22_polarRadFn_sum_eq (t : ℝ) :
    polarRadFn ellipsoid22SegT t =
      ∑ i : Fin 4, mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm i) t *
        polarRadius 4 i := by
  rw [polarRadFn_apply]
  refine Fintype.sum_equiv (M := ℝ) (finCongr mdbDim_ellipsoid22SegT) _ _ fun i ↦ ?_
  have hi : Fin.cast mdbDim_ellipsoid22SegT.symm (finCongr mdbDim_ellipsoid22SegT i) = i := by
    ext; simp
  have hm : ((mdbDim ellipsoid22SegT : ℕ) : ℝ) = 4 := by rw [mdbDim_ellipsoid22SegT]; norm_num
  have hpr : polarRadius (mdbDim ellipsoid22SegT) i =
      polarRadius 4 (finCongr mdbDim_ellipsoid22SegT i) := by
    simp only [polarRadius_def, finCongr_apply, Fin.val_cast]; rw [hm]; norm_num
  rw [hi, hpr]

private lemma ellipsoid22_polarRadFn_piece0 {t : ℝ} (ht : t ∈ Icc 0 1) :
    polarRadFn ellipsoid22SegT t =
      ((1 / 2 - Real.sqrt 2 / 3) * t ^ 2 + (Real.sqrt 2 / 3) * t) / quadEllipseDenom t := by
  have hx : t ∈ Icc (segLeft ellipsoid22SegT 0 0) (segRight ellipsoid22SegT 0 0) := by
    simpa [ellipsoid22_segLeft_val, ellipsoid22_segRight_val] using ht
  have hdim0 : (ellipsoid22SegT 0).dim = 3 := by rw [ellipsoid22SegT_apply, quadEllipseSeg_dim]
  have heval := mdbSplineComb_piece_eval ellipsoid22SegT (by decide) ellipsoid22SegT_isC1
    mdbDim_ellipsoid22SegT totalDim_ellipsoid22SegT extractMat_ellipsoid22SegT
    (fun i ↦ polarRadius 4 i) 0 hx hdim0 ![0, 1 / 3, 1 / 2] fun j ↦ by
      have hcum := ellipsoid22_cumDim_val 0
      dsimp at hcum
      fin_cases j <;>
        simp [Fin.sum_univ_four, ellipsoid22ExtractMatT_def, polarRadius_def, hcum] <;> norm_num
  rw [ellipsoid22_polarRadFn_sum_eq, heval]
  have harg : t - segLeft ellipsoid22SegT 0 0 + (ellipsoid22SegT 0).a = t := by
    simp [ellipsoid22_segLeft_val, ellipsoid22SegT_apply, quadEllipseSeg_a]
  rw [harg]
  have hbf : ∀ j : Fin 3,
      (ellipsoid22SegT 0).basisFun (Fin.cast hdim0.symm j) t =
        ![(1 - t) ^ 2 / quadEllipseDenom t,
          Real.sqrt 2 * t * (1 - t) / quadEllipseDenom t,
          t ^ 2 / quadEllipseDenom t] j := fun j ↦ by
    rw [seg_eq_basisFun (ellipsoid22SegT_apply 0) hdim0 quadEllipseSeg_dim j t]
    exact quadEllipseSeg_basisFun_apply j ht
  simp only [Fin.sum_univ_three, hbf]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

private lemma ellipsoid22_polarRadFn_piece1 {t : ℝ} (ht : t ∈ Icc 1 2) :
    polarRadFn ellipsoid22SegT t =
      let u := t - 1
      ((1 / 2) * (1 - u) ^ 2 + (2 * Real.sqrt 2 / 3) * u * (1 - u) + u ^ 2) /
        quadEllipseDenom u := by
  have hx : t ∈ Icc (segLeft ellipsoid22SegT 0 1) (segRight ellipsoid22SegT 0 1) := by
    simpa [ellipsoid22_segLeft_val, ellipsoid22_segRight_val, one_add_one_eq_two] using ht
  have hdim1 : (ellipsoid22SegT 1).dim = 3 := by rw [ellipsoid22SegT_apply, quadEllipseSeg_dim]
  have heval := mdbSplineComb_piece_eval ellipsoid22SegT (by decide) ellipsoid22SegT_isC1
    mdbDim_ellipsoid22SegT totalDim_ellipsoid22SegT extractMat_ellipsoid22SegT
    (fun i ↦ polarRadius 4 i) 1 hx hdim1 ![1 / 2, 2 / 3, 1] fun j ↦ by
      have hcum := ellipsoid22_cumDim_val 1
      dsimp at hcum
      fin_cases j <;>
        simp [Fin.sum_univ_four, ellipsoid22ExtractMatT_def, polarRadius_def, hcum] <;> norm_num
  rw [ellipsoid22_polarRadFn_sum_eq, heval]
  have harg : t - segLeft ellipsoid22SegT 0 1 + (ellipsoid22SegT 1).a = t - 1 := by
    simp [ellipsoid22_segLeft_val, ellipsoid22SegT_apply, quadEllipseSeg_a]
  rw [harg]
  have hu : t - 1 ∈ Icc 0 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbf : ∀ j : Fin 3,
      (ellipsoid22SegT 1).basisFun (Fin.cast hdim1.symm j) (t - 1) =
        ![(1 - (t - 1)) ^ 2 / quadEllipseDenom (t - 1),
          Real.sqrt 2 * (t - 1) * (1 - (t - 1)) / quadEllipseDenom (t - 1),
          (t - 1) ^ 2 / quadEllipseDenom (t - 1)] j := fun j ↦ by
    rw [seg_eq_basisFun (ellipsoid22SegT_apply 1) hdim1 quadEllipseSeg_dim j (t - 1)]
    exact quadEllipseSeg_basisFun_apply j hu
  simp only [Fin.sum_univ_three, hbf]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

theorem ellipsoid22_polarRadFn_zero : polarRadFn ellipsoid22SegT 0 = 0 := by
  rw [ellipsoid22_polarRadFn_piece0 ⟨le_rfl, zero_le_one⟩]; simp

theorem composedEnd_ellipsoid22SegT : composedEnd ellipsoid22SegT 0 = 2 := by
  rw [composedEnd_def, Fin.sum_univ_two]
  simp [ellipsoid22SegT_apply, quadEllipseSeg_a, quadEllipseSeg_b]; norm_num

theorem ellipsoid22_polarRadFn_end :
    polarRadFn ellipsoid22SegT (composedEnd ellipsoid22SegT 0) = 1 := by
  rw [composedEnd_ellipsoid22SegT, ellipsoid22_polarRadFn_piece1 ⟨by norm_num, le_rfl⟩]
  simp [quadEllipseDenom_def]; ring

theorem ellipsoid22_polarRadDeriv_lb {t : ℝ} (ht : t ∈ composedDomain ellipsoid22SegT 0) :
    Real.sqrt 2 / 6 ≤ polarRadDeriv ellipsoid22SegT t := by
  rw [composedDomain_ellipsoid22SegT] at ht
  rcases le_total t 1 with ht1 | ht1
  · have ht0 : t ∈ Icc 0 1 := ⟨ht.1, ht1⟩
    have hsub : Icc 0 1 ⊆ composedDomain ellipsoid22SegT 0 := by
      rw [composedDomain_ellipsoid22SegT]; exact Icc_subset_Icc le_rfl (by norm_num)
    let num : ℝ → ℝ := fun x ↦ (1 / 2 - Real.sqrt 2 / 3) * x ^ 2 + (Real.sqrt 2 / 3) * x + 0
    let dnum : ℝ := 2 * (1 / 2 - Real.sqrt 2 / 3) * t + Real.sqrt 2 / 3
    have hnum_d : HasDerivAt num dnum t := hasDerivAt_quadPoly _ _ 0 t
    have hw_pos : quadEllipseDenom t ≠ 0 := (quadEllipseDenom_pos ht0).ne'
    have hgd := hnum_d.div (quadEllipseDenom_deriv t) hw_pos
    have heq : ∀ x ∈ Icc (0 : ℝ) 1, polarRadFn ellipsoid22SegT x = num x / quadEllipseDenom x :=
      fun x hx ↦ by rw [ellipsoid22_polarRadFn_piece0 hx]; dsimp [num]; ring
    have hdrv := polarRadDeriv_eq_of_piece ellipsoid22SegT (by decide) ellipsoid22SegT_isC1
      zero_lt_one hsub heq ht0 hgd
    rw [hdrv]
    have hnum_id : dnum * quadEllipseDenom t -
          num t * (2 * (2 - Real.sqrt 2) * t - (2 - Real.sqrt 2)) =
        (Real.sqrt 2 / 3) * (1 - t) ^ 2 + t * (1 - t) + (Real.sqrt 2 / 6) * t ^ 2 := by
      dsimp [dnum, num]; rw [quadEllipseDenom_def]; ring
    rw [hnum_id]
    have hw_le1 : quadEllipseDenom t ≤ 1 := quadEllipseDenom_le_one ht0
    have hw2_le1 : quadEllipseDenom t ^ 2 ≤ 1 := by nlinarith [quadEllipseDenom_pos ht0]
    have hsqrt_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hq_lb : Real.sqrt 2 / 6 ≤
        (Real.sqrt 2 / 3) * (1 - t) ^ 2 + t * (1 - t) + (Real.sqrt 2 / 6) * t ^ 2 := by
      have h1 : (Real.sqrt 2 / 6) * ((1 - t) ^ 2 + 2 * t * (1 - t) + t ^ 2) =
          Real.sqrt 2 / 6 := by ring
      have h2 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ t * (1 - t) := mul_nonneg ht0.1 (sub_nonneg.mpr ht0.2)
      nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    have hw2_pos : 0 < quadEllipseDenom t ^ 2 := sq_pos_of_pos (quadEllipseDenom_pos ht0)
    rw [le_div_iff₀ hw2_pos]
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  · have ht1' : t ∈ Icc 1 2 := ⟨ht1, ht.2⟩
    have hsub : Icc 1 2 ⊆ composedDomain ellipsoid22SegT 0 := by
      rw [composedDomain_ellipsoid22SegT]; exact Icc_subset_Icc zero_le_one le_rfl
    let u := t - 1
    have hu : u ∈ Icc 0 1 := ⟨by linarith [ht1'.1], by linarith [ht1'.2]⟩
    let a := 3 / 2 - 2 * Real.sqrt 2 / 3
    let b := 2 * Real.sqrt 2 / 3 - 1
    let num : ℝ → ℝ := fun x ↦ a * (x - 1) ^ 2 + b * (x - 1) + 1 / 2
    let dnum : ℝ := 2 * a * u + b
    have hnum_d : HasDerivAt num dnum t := by
      have h := (hasDerivAt_quadPoly a b (1 / 2) u).comp t ((hasDerivAt_id t).sub_const 1)
      convert h using 1
      · ext x; dsimp [num]
      · dsimp [dnum]; ring
    have hden_d : HasDerivAt (fun x ↦ quadEllipseDenom (x - 1))
        (2 * (2 - Real.sqrt 2) * u - (2 - Real.sqrt 2)) t := by
      have h := (quadEllipseDenom_deriv u).comp t ((hasDerivAt_id t).sub_const 1)
      convert h using 1
      · ext x; simp
      · ring
    have hw_pos : quadEllipseDenom u ≠ 0 := (quadEllipseDenom_pos hu).ne'
    have hgd := hnum_d.div hden_d hw_pos
    have heq : ∀ x ∈ Icc (1 : ℝ) 2,
        polarRadFn ellipsoid22SegT x = num x / quadEllipseDenom (x - 1) := fun x hx ↦ by
      rw [ellipsoid22_polarRadFn_piece1 hx]; dsimp [num, a, b]; congr 1; ring
    have hdrv := polarRadDeriv_eq_of_piece ellipsoid22SegT (by decide) ellipsoid22SegT_isC1
      one_lt_two hsub heq ht1' hgd
    rw [hdrv]
    have hnum_id : dnum * quadEllipseDenom u -
          num t * (2 * (2 - Real.sqrt 2) * u - (2 - Real.sqrt 2)) =
        (Real.sqrt 2 / 6) * (1 - u) ^ 2 + u * (1 - u) + (Real.sqrt 2 / 3) * u ^ 2 := by
      dsimp [dnum, num, a, b, u]; rw [quadEllipseDenom_def]; ring
    rw [hnum_id]
    have hw_le1 : quadEllipseDenom u ≤ 1 := quadEllipseDenom_le_one hu
    have hw2_le1 : quadEllipseDenom u ^ 2 ≤ 1 := by nlinarith [quadEllipseDenom_pos hu]
    have hsqrt_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hq_lb : Real.sqrt 2 / 6 ≤
        (Real.sqrt 2 / 6) * (1 - u) ^ 2 + u * (1 - u) + (Real.sqrt 2 / 3) * u ^ 2 := by
      have h1 : (Real.sqrt 2 / 6) * ((1 - u) ^ 2 + 2 * u * (1 - u) + u ^ 2) =
          Real.sqrt 2 / 6 := by ring
      have h2 : 0 ≤ u ^ 2 := sq_nonneg _
      have h3 : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
      nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    have hw2_pos : 0 < quadEllipseDenom u ^ 2 := sq_pos_of_pos (quadEllipseDenom_pos hu)
    rw [le_div_iff₀ hw2_pos]
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]

/-! ### 3. Radial Bounds for `ellipsoid3SegT` -/

private lemma ellipsoid3_polarRadFn_piece {t : ℝ} (ht : t ∈ Icc 0 1) :
    polarRadFn ellipsoid3SegT t = ((t + 2 * t ^ 3) / 3) / cubicEllipseDenom t := by
  have hx : t ∈ Icc (segLeft ellipsoid3SegT 0 0) (segRight ellipsoid3SegT 0 0) := by
    simpa [ellipsoid3_segLeft_val, ellipsoid3_segRight_val] using ht
  have hdim0 : (ellipsoid3SegT 0).dim = 4 := by rw [ellipsoid3SegT_apply, cubicEllipseSeg_dim]
  have heval := mdbSplineComb_piece_eval ellipsoid3SegT (by decide) ellipsoid3SegT_isC1
    mdbDim_ellipsoid3SegT totalDim_ellipsoid3SegT extractMat_ellipsoid3SegT
    (fun i ↦ polarRadius 4 i) 0 hx hdim0 ![0, 1 / 3, 2 / 3, 1] fun j ↦ by
      have hcum := ellipsoid3_cumDim_val
      fin_cases j <;> simp [polarRadius_def, Matrix.one_apply, hcum] <;> norm_num
  have hlhs : polarRadFn ellipsoid3SegT t =
      ∑ i : Fin 4, mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm i) t *
        polarRadius 4 i := by
    rw [polarRadFn_apply]
    refine Fintype.sum_equiv (M := ℝ) (finCongr mdbDim_ellipsoid3SegT) _ _ fun i ↦ ?_
    have hi : Fin.cast mdbDim_ellipsoid3SegT.symm (finCongr mdbDim_ellipsoid3SegT i) = i := by
      ext; simp
    have hm : ((mdbDim ellipsoid3SegT : ℕ) : ℝ) = 4 := by rw [mdbDim_ellipsoid3SegT]; norm_num
    have hpr : polarRadius (mdbDim ellipsoid3SegT) i =
        polarRadius 4 (finCongr mdbDim_ellipsoid3SegT i) := by
      simp only [polarRadius_def, finCongr_apply, Fin.val_cast]; rw [hm]; norm_num
    rw [hi, hpr]
  rw [hlhs, heval]
  have harg : t - segLeft ellipsoid3SegT 0 0 + (ellipsoid3SegT 0).a = t := by
    simp [ellipsoid3_segLeft_val, ellipsoid3SegT_apply, cubicEllipseSeg_a]
  rw [harg]
  have hbf : ∀ j : Fin 4,
      (ellipsoid3SegT 0).basisFun (Fin.cast hdim0.symm j) t =
        ![(1 - t) ^ 3 / cubicEllipseDenom t,
          t * (1 - t) ^ 2 / cubicEllipseDenom t,
          t ^ 2 * (1 - t) / cubicEllipseDenom t,
          t ^ 3 / cubicEllipseDenom t] j := fun j ↦ by
    rw [seg_eq_basisFun (ellipsoid3SegT_apply 0) hdim0 (cubicEllipseSeg_dim 1) j t]
    simpa only [div_one] using cubicEllipseSeg_basisFun_apply zero_lt_one j ht
  simp only [Fin.sum_univ_four, hbf]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

theorem ellipsoid3_polarRadFn_zero : polarRadFn ellipsoid3SegT 0 = 0 := by
  rw [ellipsoid3_polarRadFn_piece ⟨le_rfl, zero_le_one⟩]; simp

theorem composedEnd_ellipsoid3SegT : composedEnd ellipsoid3SegT 0 = 1 := by
  rw [composedEnd_def, Fin.sum_univ_one]
  simp [ellipsoid3SegT_apply, cubicEllipseSeg_a, cubicEllipseSeg_b]

theorem ellipsoid3_polarRadFn_end :
    polarRadFn ellipsoid3SegT (composedEnd ellipsoid3SegT 0) = 1 := by
  rw [composedEnd_ellipsoid3SegT, ellipsoid3_polarRadFn_piece ⟨zero_le_one, le_rfl⟩]
  simp [cubicEllipseDenom_def]; ring

theorem ellipsoid3_polarRadDeriv_lb {t : ℝ} (ht : t ∈ composedDomain ellipsoid3SegT 0) :
    (1 : ℝ) / 3 ≤ polarRadDeriv ellipsoid3SegT t := by
  rw [composedDomain_ellipsoid3SegT] at ht
  have hsub : Icc 0 1 ⊆ composedDomain ellipsoid3SegT 0 := by
    rw [composedDomain_ellipsoid3SegT]
  let num : ℝ → ℝ := fun x ↦ (x + 2 * x ^ 3) / 3
  let dnum : ℝ := (1 + 6 * t ^ 2) / 3
  have hnum_d : HasDerivAt num dnum t := by
    have h := ((hasDerivAt_id t).add (((hasDerivAt_id t).pow 3).const_mul 2)).div_const 3
    convert h using 1
    · ext x; simp; ring
    · dsimp [dnum]; simp; ring
  have hw_pos : cubicEllipseDenom t ≠ 0 := (cubicEllipseDenom_pos t).ne'
  have hgd := hnum_d.div (cubicEllipseDenom_deriv t) hw_pos
  have hdrv := polarRadDeriv_eq_of_piece ellipsoid3SegT (by decide) ellipsoid3SegT_isC1
    zero_lt_one hsub (fun x hx ↦ ellipsoid3_polarRadFn_piece hx) ht hgd
  rw [hdrv]
  have hnum_id : dnum * cubicEllipseDenom t - num t * (4 * t - 2) =
      (1 + 4 * t ^ 2 * (1 - t) ^ 2) / 3 := by
    dsimp [dnum, num]; rw [cubicEllipseDenom_def]; ring
  rw [hnum_id]
  have hw_le1 : cubicEllipseDenom t ≤ 1 := cubicEllipseDenom_le_one ht
  have hw2_le1 : cubicEllipseDenom t ^ 2 ≤ 1 := by nlinarith [cubicEllipseDenom_pos t]
  have hw2_pos : 0 < cubicEllipseDenom t ^ 2 := sq_pos_of_pos (cubicEllipseDenom_pos t)
  have hq_lb : (1 : ℝ) / 3 ≤ (1 + 4 * t ^ 2 * (1 - t) ^ 2) / 3 := by
    have : 0 ≤ t ^ 2 * (1 - t) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  rw [le_div_iff₀ hw2_pos]
  nlinarith

end Papers.arxiv_2012_03229
