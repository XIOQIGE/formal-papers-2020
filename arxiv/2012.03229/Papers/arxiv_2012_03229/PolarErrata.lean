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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexample to Unconditional Polar-Map Orientation and Pushforward Well-Definedness

Formalizes the genuine-carrier counterexample showing why Remark `rmk:polar-local`
(`conics_3d.tex:157-159`) fails in full generality and why Theorem `thm:polar_properties`
(`conics_3d.tex:263-265`) requires explicit polar-map regularity (`IsRegularPolarMap`):

For `ms = 3` quadratic Bézier NURBS segments `err3SegS` with weights `[1, 1/4, 1]` on segment `0`
and `[1, 5/4, 1]` on segments `1, 2`, every periodic spline basis function `N_i^s` (`i : Fin 3`)
satisfies `N_i^s(1/2) = 1/3`. Since the three polar angles `θ₀, θ₁, θ₂` (`eq:theta` for `n^s = 3`)
sum to zero as unit vectors, for ANY valid radial spline space `segT`:

1. `polarMap err3SegS segT (by decide) (1/2, t) = 0` and
   `topPolarMap err3SegS segT (by decide) (1/2, t) = 0` along the entire `s = 1/2` ray
   (`erratum_polarMap_degenerate_ray`).
2. Both `t`-partial derivatives vanish and `polarDet` vanishes along the entire `s = 1/2` ray
   (`erratum_polarMap_det_zero_ray`), refuting Remark `rmk:polar-local` (`conics_3d.tex:157-159`).
3. Pairing `err3SegS` with `ellipsoid22SegT` gives valid $C^1$ spaces (`3 ≤ etaTotal`, `4 ≤ mdbDim`)
   with `¬ IsRegularPolarMap` and `¬ IsRegularTopPolarMap` (`erratum_polarMap_not_regular`), where
   `(1/2, 0)` and `(1/2, 2)` collide at `0` while `N_0^{pol}(1/2, 0) = 1/3 ≠ 0 = N_0^{pol}(1/2, 2)`,
   disproving single-valued pushforward well-definedness without `IsRegularPolarMap`
   (`erratum_polar_properties_needs_regularity`).

## Source correspondence (`arXiv:2012.03229v2`)

* Section 3.1 (`conics_3d.tex:157-159`):
  `err3SegS`, `erratum_polarMap_degenerate_ray`, `erratum_polarMap_det_zero_ray`,
  `erratum_polarMap_not_regular`.
* Section 3.2 (`conics_3d.tex:263-265`):
  `erratum_polar_properties_needs_regularity`.

## Formalization Notes

* `conics_3d.tex:157-159` (`rmk:polar-local`) & `conics_3d.tex:263-265` (`thm:polar_properties`):
  unconditional orientation-preservation claim for `polarMap`/`topPolarMap` and regularity-free
  pushforward well-definedness in `thm:polar_properties`; repaired in `PolarSplines.lean` and
  `EllipsoidRegularity.lean` via explicit `IsRegularPolarMap`/`IsRegularTopPolarMap` hypotheses.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix Set

/-! ### 1. Three-Segment Asymmetric-Weight Counterexample `err3SegS` -/

/-- Three-segment quadratic NURBS configuration (`n^s = 3`, `p = 2`) with weights `[1, 1/4, 1]`
on segment `0` and `[1, 5/4, 1]` on segments `1, 2`. -/
noncomputable def err3SegS : Fin 3 → NurbsSegment := fun i ↦
  { degree := 2
    dim := 3
    a := 0
    b := 1
    knots := BSpline.bezierKnotVector 0 1
    weights := fun k ↦ if k = 0 then (if i.1 = 0 then 1 / 4 else 5 / 4) else 1 }

@[simp, grind =]
theorem err3SegS_apply (i : Fin 3) :
    err3SegS i =
      { degree := 2
        dim := 3
        a := 0
        b := 1
        knots := BSpline.bezierKnotVector 0 1
        weights := fun k ↦ if k = 0 then (if i.1 = 0 then 1 / 4 else 5 / 4) else 1 } := by
  rfl

theorem err3SegS_isC1 : ∀ i : Fin 3, (err3SegS i).IsC1 := by
  intro i
  rw [NurbsSegment.isC1_iff]
  refine ⟨by norm_num [err3SegS], BSpline.isClampedKnotVector_bezierKnotVector 2 zero_lt_one,
    ?_, ?_⟩
  · intro τ _; simp [err3SegS]
  · intro j _; dsimp [err3SegS]; split_ifs <;> norm_num

theorem etaTotal_err3SegS : etaTotal err3SegS = 3 := by
  simp [etaTotal_def, eta_def, err3SegS]

theorem totalDim_err3SegS : totalDim err3SegS = 9 := by
  simp [totalDim_def, cumDim_def, err3SegS]

theorem composedDomain_err3SegS : composedDomain err3SegS 0 = Icc 0 3 := by
  rw [composedDomain_def, composedEnd_def]
  simp [err3SegS]

theorem err3SegS_leftDerivCoeff (i : Fin 3) :
    (err3SegS i).leftDerivCoeff = if i.1 = 0 then 1 / 2 else 5 / 2 := by
  rw [NurbsSegment.leftDerivCoeff_def]
  dsimp [err3SegS]
  norm_num [BSpline.bezierKnotVector_apply]

theorem err3SegS_rightDerivCoeff (i : Fin 3) :
    (err3SegS i).rightDerivCoeff = if i.1 = 0 then 1 / 2 else 5 / 2 := by
  rw [NurbsSegment.rightDerivCoeff_def]
  dsimp [err3SegS]
  norm_num [BSpline.bezierKnotVector_apply]

private lemma bezier01_zBasis_two_half (k : ℤ) :
    BSpline.zBasis (BSpline.bezierKnotVector 0 1) 2 k (1 / 2 : ℝ) =
      if k = -1 then 1 / 4 else if k = 0 then 1 / 2 else if k = 1 then 1 / 4 else 0 := by
  have hu : (1 / 2 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have h0 (i : ℤ) : BSpline.zBasis (BSpline.bezierKnotVector 0 1) 0 i (1 / 2 : ℝ) =
      if i = 1 then 1 else 0 := by
    rw [BSpline.zBasis_zero]
    simp only [BSpline.bezierKnotVector_apply]
    rcases lt_trichotomy i 1 with hlt | rfl | hgt
    · have h1 : i ≤ 0 := by omega
      have h2 : i - 1 ≤ 0 := by omega
      simp [h1, h2, show i ≠ 1 by omega]
    · norm_num
    · have h1 : ¬ i ≤ 0 := by omega
      have h2 : ¬ i - 1 ≤ 0 := by omega
      simp [h1, h2, show i ≠ 1 by omega]
  have h1 (i : ℤ) : BSpline.zBasis (BSpline.bezierKnotVector 0 1) 1 i (1 / 2 : ℝ) =
      if i = 0 then 1 / 2 else if i = 1 then 1 / 2 else 0 := by
    rw [BSpline.zBasis_succ, h0 i, h0 (i + 1)]
    rcases eq_or_ne i 0 with rfl | hi0
    · norm_num [BSpline.bezierKnotVector_apply]
    · rcases eq_or_ne i 1 with rfl | hi1
      · norm_num [BSpline.bezierKnotVector_apply]
      · simp [hi0, hi1, show i + 1 ≠ 1 by omega]
  rw [BSpline.zBasis_succ, h1 k, h1 (k + 1)]
  rcases eq_or_ne k (-1) with rfl | hm1
  · norm_num [BSpline.bezierKnotVector_apply]
  · rcases eq_or_ne k 0 with rfl | h0'
    · norm_num [BSpline.bezierKnotVector_apply]
    · rcases eq_or_ne k 1 with rfl | h1'
      · norm_num [BSpline.bezierKnotVector_apply]
      · simp [hm1, h0', h1', show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega]

private lemma err3SegS_zero_basisFun_half (j : Fin 3) :
    (err3SegS 0).basisFun (Fin.cast rfl j) (1 / 2) = ![2 / 5, 1 / 5, 2 / 5] j := by
  have ht := BSpline.isClampedKnotVector_bezierKnotVector 2 zero_lt_one
  have hu : (1 / 2 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hb (k : ℤ) :
      BSpline.clampedZBasis (BSpline.bezierKnotVector 0 1) 2 3 k (1 / 2 : ℝ) =
        if k = -1 then 1 / 4 else if k = 0 then 1 / 2 else if k = 1 then 1 / 4 else 0 := by
    rw [BSpline.clampedZBasis_eq_zBasis_of_mem_Ico ht k hu]
    exact bezier01_zBasis_two_half k
  have hdeg : (err3SegS 0).degree = 2 := rfl
  have hdim0 : (err3SegS 0).dim = 3 := rfl
  have hkn : (err3SegS 0).knots = BSpline.bezierKnotVector 0 1 := rfl
  have hwt (k : ℤ) : (err3SegS 0).weights k = if k = 0 then 1 / 4 else 1 := rfl
  have hden : NURBS.clampedWeightDenomClosed (err3SegS 0).knots (err3SegS 0).weights
      (err3SegS 0).degree (err3SegS 0).dim (1 / 2) = 5 / 8 := by
    rw [NURBS.clampedWeightDenomClosed_apply, hdeg, hdim0, hkn]
    simp_rw [hwt, hb]
    have hIcc : Finset.Icc (1 - ((2 : ℕ) : ℤ)) (((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) =
        {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have hidx : (err3SegS 0).idx (Fin.cast rfl j) = (j : ℤ) - 1 := by
    rw [NurbsSegment.idx_apply, hdeg]
    change (j : ℤ) + 1 - 2 = (j : ℤ) - 1
    ring
  rw [NurbsSegment.basisFun_apply, NURBS.clampedBasisClosed_apply, hden, hidx,
    hdeg, hdim0, hkn, hwt, hb]
  fin_cases j <;> norm_num

private lemma sum_fin_one_eq {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ j : Fin n, f j = f ⟨0, by omega⟩ := by
  subst hn; simp

private lemma err3SegS_extractMatPer_col012 (i j : Fin 3) :
    extractMatPer err3SegS (by decide) (Fin.cast etaTotal_err3SegS.symm i)
        (globalCol err3SegS 0 ⟨j.1, by simp [err3SegS]⟩) =
      ![ ![1 / 6, 1, 1 / 6],
         ![0, 0, 5 / 6],
         ![5 / 6, 0, 0] ] i j := by
  have he (l : Fin 3) : (err3SegS l).dim - 2 = 1 := by simp [err3SegS]
  have hcum0 : cumDim err3SegS 0 = 0 := by simp [cumDim_def]
  have hcum : ∀ k : ℕ, cumDim err3SegS k = ∑ l : Fin 3, if (l : ℕ) < k then 3 else 0 :=
    fun k ↦ by simp [cumDim_def, err3SegS]
  have heta : ∀ k : ℕ, eta err3SegS k = ∑ l : Fin 3, if (l : ℕ) < k then 1 else 0 :=
    fun k ↦ by simp [eta_def, err3SegS]
  have hgl : (globalCol err3SegS 0 ⟨j.1, by simp [err3SegS]⟩).1 = j.1 := by
    simp [globalCol_val, hcum0]
  rw [extractMatPer_apply]
  by_cases hj0 : j.1 = 0
  · have hnot : ¬ (0 < (globalCol err3SegS 0 ⟨j.1, by simp [err3SegS]⟩).1 ∧
        (globalCol err3SegS 0 ⟨j.1, by simp [err3SegS]⟩).1 + 1 < totalDim err3SegS) := by
      omega
    rw [dite_eq_right hnot]
    simp only [Fin.val_cast, etaTotal_err3SegS, segAlpha_def, segBetaPer_def,
      err3SegS_rightDerivCoeff, err3SegS_leftDerivCoeff]
    fin_cases i <;> fin_cases j <;> (dsimp only at hj0 ⊢; try omega) <;> norm_num
  · have hc : 0 < (globalCol err3SegS 0 ⟨j.1, by simp [err3SegS]⟩).1 ∧
        (globalCol err3SegS 0 ⟨j.1, by simp [err3SegS]⟩).1 + 1 < totalDim err3SegS := by
      have htot := totalDim_err3SegS; omega
    rw [dite_eq_left hc, extractInterior_apply]
    simp only [Fin.val_cast, hgl, Fin.sum_univ_three, sum_fin_one_eq (he 0),
      sum_fin_one_eq (he 1), sum_fin_one_eq (he 2), hcum, heta, segAlpha_def, segBeta_def,
      err3SegS_rightDerivCoeff, err3SegS_leftDerivCoeff]
    fin_cases i <;> fin_cases j <;> (dsimp only at hj0 ⊢; try omega) <;> norm_num

private lemma err3SegS_row_dot_half (i : Fin 3) :
    (∑ j : Fin 3,
      (![ ![1 / 6, 1, 1 / 6], ![0, 0, 5 / 6], ![5 / 6, 0, 0] ] : Matrix (Fin 3) (Fin 3) ℝ) i j *
        (![2 / 5, 1 / 5, 2 / 5] : Fin 3 → ℝ) j) = 1 / 3 := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> norm_num

/-- At `s = 1/2`, all three periodic spline basis functions of `err3SegS` equal `1/3`. -/
theorem err3SegS_mdbPeriodicBasis_half (i : Fin (etaTotal err3SegS)) :
    mdbPeriodicBasis err3SegS 0 (by decide) i (1 / 2) = 1 / 3 := by
  let f : Fin (etaTotal err3SegS) → ℝ := Pi.single i 1
  let g : Fin (totalDim err3SegS) → ℝ := (extractMatPer err3SegS (by decide))ᵀ *ᵥ f
  have hg : IsC1JoinCoeffs err3SegS err3SegS_isC1 g :=
    isC1JoinCoeffs_extractMatPer_transpose err3SegS (by decide) err3SegS_isC1 f
  have hval : ∀ k : Fin 3, ∀ hk : k.1 + 1 < 3,
      g (globalCol err3SegS k ⟨(err3SegS k).dim - 1, by
        have := (err3SegS_isC1 k).three_le_dim; omega⟩) =
      g (globalCol err3SegS ⟨k.1 + 1, hk⟩ ⟨0, by
        have := (err3SegS_isC1 ⟨k.1 + 1, hk⟩).three_le_dim; omega⟩) :=
    fun k hk ↦ ((isC1JoinCoeffs_iff err3SegS err3SegS_isC1 g).mp hg k hk).1
  have hlhs : mdbPeriodicBasis err3SegS 0 (by decide) i (1 / 2) =
      ∑ K : Fin (totalDim err3SegS), g K * piecewiseBasis err3SegS 0 K (1 / 2) := by
    have hsum : mdbPeriodicBasis err3SegS 0 (by decide) i (1 / 2) =
        ∑ r : Fin (etaTotal err3SegS), f r * mdbPeriodicBasis err3SegS 0 (by decide) r (1 / 2) := by
      rw [Finset.sum_eq_single i]
      · simp [f]
      · intro r _ hne; simp [f, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    simp_rw [mdbPeriodicBasis_def]
    exact basisExpansion_eq_sum_transpose (extractMatPer err3SegS (by decide))
      (piecewiseBasis err3SegS 0) f (1 / 2)
  have hx : (1 / 2 : ℝ) ∈ Icc (segLeft err3SegS 0 0) (segRight err3SegS 0 0) := by
    simp [segLeft_def, segRight_def, err3SegS]; norm_num
  rw [hlhs, piecewiseComb_eq_segment_on_Icc err3SegS 0 err3SegS_isC1 hval 0 hx]
  have harg : (1 / 2 : ℝ) - segLeft err3SegS 0 0 + (err3SegS 0).a = 1 / 2 := by
    simp [segLeft_def, err3SegS]
  rw [harg]
  have hg_eval : ∀ j : Fin 3,
      g (globalCol err3SegS 0 ⟨j.1, by simp [err3SegS]⟩) =
        (![ ![1 / 6, 1, 1 / 6], ![0, 0, 5 / 6], ![5 / 6, 0, 0] ] : Matrix (Fin 3) (Fin 3) ℝ)
          (finCongr etaTotal_err3SegS i) j := by
    intro j
    have hg_eq : g (globalCol err3SegS 0 ⟨j.1, by simp [err3SegS]⟩) =
        extractMatPer err3SegS (by decide) i (globalCol err3SegS 0 ⟨j.1, by simp [err3SegS]⟩) := by
      simp only [g, Matrix.mulVec, dotProduct, Matrix.transpose_apply, f]
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hi_cast : Fin.cast etaTotal_err3SegS.symm (finCongr etaTotal_err3SegS i) = i := by
      ext; simp
    rw [hg_eq]
    conv_lhs => rw [← hi_cast]
    exact err3SegS_extractMatPer_col012 (finCongr etaTotal_err3SegS i) j
  have hdim : (err3SegS 0).dim = 3 := by simp [err3SegS]
  refine (Fintype.sum_equiv (M := ℝ) (finCongr hdim) _
    (fun j : Fin 3 ↦
      (![ ![1 / 6, 1, 1 / 6], ![0, 0, 5 / 6], ![5 / 6, 0, 0] ] : Matrix (Fin 3) (Fin 3) ℝ)
        (finCongr etaTotal_err3SegS i) j * (![2 / 5, 1 / 5, 2 / 5] : Fin 3 → ℝ) j)
    fun j ↦ ?_).trans (err3SegS_row_dot_half (finCongr etaTotal_err3SegS i))
  rw [← hg_eval (finCongr hdim j), ← err3SegS_zero_basisFun_half (finCongr hdim j)]
  congr 1

/-! ### 2. Degenerate Ray `s = 1/2` and Disproofs of Unconditional Claims -/

private lemma sum_polarAngle_three_vec :
    (∑ i : Fin 3, !₂[Real.cos (polarAngle 3 i), Real.sin (polarAngle 3 i)]) = 0 := by
  have h0 : polarAngle 3 0 = 2 * Real.pi - Real.pi / 3 := by rw [polarAngle_def]; norm_num; ring
  have h1 : polarAngle 3 1 = Real.pi := by rw [polarAngle_def]; norm_num; ring
  have h2 : polarAngle 3 2 = Real.pi / 3 := by rw [polarAngle_def]; norm_num; ring
  rw [Fin.sum_univ_three]
  ext r
  simp only [PiLp.add_apply, PiLp.zero_apply]
  fin_cases r
  · change Real.cos (polarAngle 3 0) + Real.cos (polarAngle 3 1) + Real.cos (polarAngle 3 2) = 0
    rw [h0, h1, h2, Real.cos_two_pi_sub, Real.cos_pi, Real.cos_pi_div_three]; norm_num
  · change Real.sin (polarAngle 3 0) + Real.sin (polarAngle 3 1) + Real.sin (polarAngle 3 2) = 0
    rw [h0, h1, h2, Real.sin_two_pi_sub, Real.sin_pi, Real.sin_pi_div_three]; norm_num

private lemma sum_topPolarAngle_three_vec :
    (∑ i : Fin 3, !₂[Real.cos (topPolarAngle 3 i), Real.sin (topPolarAngle 3 i)]) = 0 := by
  have h0 : Real.cos (polarAngle 3 0) + Real.cos (polarAngle 3 1) +
      Real.cos (polarAngle 3 2) = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) sum_polarAngle_three_vec
    simpa [Fin.sum_univ_three] using h
  have h1 : Real.sin (polarAngle 3 0) + Real.sin (polarAngle 3 1) +
      Real.sin (polarAngle 3 2) = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) sum_polarAngle_three_vec
    simpa [Fin.sum_univ_three] using h
  ext r
  rw [Fin.sum_univ_three]
  fin_cases r
  · change Real.cos (topPolarAngle 3 0) + Real.cos (topPolarAngle 3 1) +
        Real.cos (topPolarAngle 3 2) = 0
    simp only [topPolarAngle_def, Real.cos_two_pi_sub]; exact h0
  · change Real.sin (topPolarAngle 3 0) + Real.sin (topPolarAngle 3 1) +
        Real.sin (topPolarAngle 3 2) = 0
    simp only [topPolarAngle_def, Real.sin_two_pi_sub]; linarith

theorem polarAngCurve_err3SegS_half :
    polarAngCurve err3SegS (by decide) (1 / 2) = 0 := by
  have hs : (1 / 2 : ℝ) ∈ composedDomain err3SegS 0 := by
    rw [composedDomain_err3SegS]; exact ⟨by norm_num, by norm_num⟩
  rw [polarAngCurve_apply]
  have hsum : (∑ i : Fin (etaTotal err3SegS),
        mdbPeriodicBasisExt err3SegS (by decide) i (1 / 2) •
          !₂[Real.cos (polarAngle (etaTotal err3SegS) i),
            Real.sin (polarAngle (etaTotal err3SegS) i)]) =
      (1 / 3 : ℝ) • ∑ i : Fin 3, !₂[Real.cos (polarAngle 3 i), Real.sin (polarAngle 3 i)] := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 2)) (finCongr etaTotal_err3SegS)
      _ _ fun i ↦ ?_
    rw [mdbPeriodicBasisExt_eq_of_mem _ _ _ hs, err3SegS_mdbPeriodicBasis_half i]
    congr 1
    simp [polarAngle_def, etaTotal_err3SegS]
  rw [hsum, sum_polarAngle_three_vec, smul_zero]

/-- Remark `rmk:polar-local` ray-collapse counterexample (`conics_3d.tex:157-159`): for any radial
spline `segT`, both `polarMap` and `topPolarMap` map the entire segment `s = 1/2` to `(0, 0)`. -/
theorem erratum_polarMap_degenerate_ray {mt : ℕ} (segT : Fin mt → NurbsSegment) (t : ℝ) :
    polarMap err3SegS segT (by decide) (1 / 2, t) = 0 ∧
      topPolarMap err3SegS segT (by decide) (1 / 2, t) = 0 := by
  constructor
  · rw [polarMap_def, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsum : (∑ i : Fin (etaTotal err3SegS),
          tpBasis err3SegS segT (by decide) (i, j) (1 / 2, t) •
            polarCtrlPt (etaTotal err3SegS) (mdbDim segT) i j) =
        ((1 / 3 : ℝ) * mdbSplineBasis segT 0 j t * polarRadius (mdbDim segT) j) •
          ∑ i : Fin 3, !₂[Real.cos (polarAngle 3 i), Real.sin (polarAngle 3 i)] := by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 2)) (finCongr etaTotal_err3SegS)
        _ _ fun i ↦ ?_
      rw [tpBasis_apply, err3SegS_mdbPeriodicBasis_half i]
      ext r; fin_cases r <;> simp [polarCtrlPt_def, polarAngle_def, etaTotal_err3SegS] <;> ring
    rw [hsum, sum_polarAngle_three_vec, smul_zero]
  · rw [topPolarMap_def, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsum : (∑ i : Fin (etaTotal err3SegS),
          tpBasis err3SegS segT (by decide) (i, j) (1 / 2, t) •
            topPolarCtrlPt (etaTotal err3SegS) (mdbDim segT) i j) =
        ((1 / 3 : ℝ) * mdbSplineBasis segT 0 j t * topPolarRadius (mdbDim segT) j) •
          ∑ i : Fin 3, !₂[Real.cos (topPolarAngle 3 i), Real.sin (topPolarAngle 3 i)] := by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 2)) (finCongr etaTotal_err3SegS)
        _ _ fun i ↦ ?_
      rw [tpBasis_apply, err3SegS_mdbPeriodicBasis_half i]
      ext r; fin_cases r <;>
        simp [topPolarCtrlPt_def, topPolarAngle_def, polarAngle_def, etaTotal_err3SegS] <;> ring
    rw [hsum, sum_topPolarAngle_three_vec, smul_zero]

/-- Zero `t`-derivative and zero Jacobian determinant along the entire `s = 1/2` ray, disproving
orientation preservation in Remark `rmk:polar-local` (`conics_3d.tex:157-159`). -/
theorem erratum_polarMap_det_zero_ray {mt : ℕ} (segT : Fin mt → NurbsSegment) (t : ℝ) :
    polarMapDerivT err3SegS segT (by decide) (1 / 2, t) = 0 ∧
      polarDet (polarMapDerivS err3SegS segT (by decide) (1 / 2, t))
        (polarMapDerivT err3SegS segT (by decide) (1 / 2, t)) = 0 ∧
      topPolarMapDerivT err3SegS segT (by decide) (1 / 2, t) = 0 ∧
      polarDet (topPolarMapDerivS err3SegS segT (by decide) (1 / 2, t))
        (topPolarMapDerivT err3SegS segT (by decide) (1 / 2, t)) = 0 := by
  have hs : (1 / 2 : ℝ) ∈ composedDomain err3SegS 0 := by
    rw [composedDomain_err3SegS]; exact ⟨by norm_num, by norm_num⟩
  have hbot : polarMapDerivT err3SegS segT (by decide) (1 / 2, t) = 0 := by
    rw [polarMapDerivT_apply, tpCombDerivT_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsum : (∑ i : Fin (etaTotal err3SegS),
          (mdbPeriodicBasisExt err3SegS (by decide) i (1 / 2) * mdbSplineBasisDerivT segT j t) •
            polarCtrlPt (etaTotal err3SegS) (mdbDim segT) i j) =
        ((1 / 3 : ℝ) * mdbSplineBasisDerivT segT j t * polarRadius (mdbDim segT) j) •
          ∑ i : Fin 3, !₂[Real.cos (polarAngle 3 i), Real.sin (polarAngle 3 i)] := by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 2)) (finCongr etaTotal_err3SegS)
        _ _ fun i ↦ ?_
      rw [mdbPeriodicBasisExt_eq_of_mem _ _ _ hs, err3SegS_mdbPeriodicBasis_half i]
      ext r; fin_cases r <;> simp [polarCtrlPt_def, polarAngle_def, etaTotal_err3SegS] <;> ring
    rw [hsum, sum_polarAngle_three_vec, smul_zero]
  have htop : topPolarMapDerivT err3SegS segT (by decide) (1 / 2, t) = 0 := by
    rw [topPolarMapDerivT_apply, tpCombDerivT_apply, Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsum : (∑ i : Fin (etaTotal err3SegS),
          (mdbPeriodicBasisExt err3SegS (by decide) i (1 / 2) * mdbSplineBasisDerivT segT j t) •
            topPolarCtrlPt (etaTotal err3SegS) (mdbDim segT) i j) =
        ((1 / 3 : ℝ) * mdbSplineBasisDerivT segT j t * topPolarRadius (mdbDim segT) j) •
          ∑ i : Fin 3, !₂[Real.cos (topPolarAngle 3 i), Real.sin (topPolarAngle 3 i)] := by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 2)) (finCongr etaTotal_err3SegS)
        _ _ fun i ↦ ?_
      rw [mdbPeriodicBasisExt_eq_of_mem _ _ _ hs, err3SegS_mdbPeriodicBasis_half i]
      ext r; fin_cases r <;>
        simp [topPolarCtrlPt_def, topPolarAngle_def, polarAngle_def, etaTotal_err3SegS] <;> ring
    rw [hsum, sum_topPolarAngle_three_vec, smul_zero]
  refine ⟨hbot, ?_, htop, ?_⟩
  · rw [hbot, polarDet_def]; simp
  · rw [htop, polarDet_def]; simp

/-- `err3SegS` paired with `ellipsoid22SegT` violates both `IsRegularPolarMap` and
`IsRegularTopPolarMap`. -/
theorem erratum_polarMap_not_regular :
    ¬ IsRegularPolarMap err3SegS ellipsoid22SegT (by decide) ∧
      ¬ IsRegularTopPolarMap err3SegS ellipsoid22SegT (by decide) := by
  have hs : (1 / 2 : ℝ) ∈ composedDomain err3SegS 0 := by
    rw [composedDomain_err3SegS]; exact ⟨by norm_num, by norm_num⟩
  constructor
  · intro hreg
    exact hreg.det_pole_ne_zero (1 / 2) hs (by
      rw [(erratum_polarMap_det_zero_ray ellipsoid22SegT 0).1, polarDet_def]; simp)
  · intro hreg
    exact hreg.det_pole_ne_zero (1 / 2) hs (by
      rw [(erratum_polarMap_det_zero_ray ellipsoid22SegT
        (composedEnd ellipsoid22SegT 0)).2.2.1, polarDet_def]; simp)

/-- Counterexample showing Theorem `thm:polar_properties` (`conics_3d.tex:263-265`) fails for
general $C^1$ rational spline spaces without `IsRegularPolarMap`: `(1/2, 0)` and `(1/2, 2)` map
to the same point `(0, 0)` under `polarMap`, yet `polarSingleBasis ... 0` takes distinct values
`1/3` and `0`, so no pushed-forward basis function `\hat{N}_0` on `polarImage` can satisfy
`\hat{N}_0 ∘ polarMap = N_0`. -/
theorem erratum_polar_properties_needs_regularity :
    let l0 : Fin (polarSingleDim (etaTotal err3SegS) (mdbDim ellipsoid22SegT)) :=
      ⟨0, by rw [polarSingleDim_def, etaTotal_err3SegS, mdbDim_ellipsoid22SegT]; omega⟩
    (∀ i : Fin 3, (err3SegS i).IsC1) ∧
      3 ≤ etaTotal err3SegS ∧
      (∀ j : Fin 2, (ellipsoid22SegT j).IsC1) ∧
      4 ≤ mdbDim ellipsoid22SegT ∧
      (1 / 2, (0 : ℝ)) ∈ tpDomain err3SegS ellipsoid22SegT ∧
      (1 / 2, (2 : ℝ)) ∈ tpDomain err3SegS ellipsoid22SegT ∧
      polarMap err3SegS ellipsoid22SegT (by decide) (1 / 2, 0) =
        polarMap err3SegS ellipsoid22SegT (by decide) (1 / 2, 2) ∧
      polarSingleBasis err3SegS ellipsoid22SegT (by decide) l0 (1 / 2, 0) = 1 / 3 ∧
      polarSingleBasis err3SegS ellipsoid22SegT (by decide) l0 (1 / 2, 2) = 0 ∧
      ¬ ∃ Nhat :
          Fin (polarSingleDim (etaTotal err3SegS) (mdbDim ellipsoid22SegT)) →
            EuclideanSpace ℝ (Fin 2) → ℝ,
        ∀ l, ∀ st ∈ tpDomain err3SegS ellipsoid22SegT,
          Nhat l (polarMap err3SegS ellipsoid22SegT (by decide) st) =
            polarSingleBasis err3SegS ellipsoid22SegT (by decide) l st := by
  intro l0
  have hs : (1 / 2 : ℝ) ∈ composedDomain err3SegS 0 := by
    rw [composedDomain_err3SegS]; exact ⟨by norm_num, by norm_num⟩
  have h0T : (0 : ℝ) ∈ composedDomain ellipsoid22SegT 0 := by
    rw [composedDomain_ellipsoid22SegT]; exact ⟨le_rfl, by norm_num⟩
  have h2T : (2 : ℝ) ∈ composedDomain ellipsoid22SegT 0 := by
    rw [composedDomain_ellipsoid22SegT]; exact ⟨by norm_num, le_rfl⟩
  have hst0 : (1 / 2, (0 : ℝ)) ∈ tpDomain err3SegS ellipsoid22SegT :=
    (mem_tpDomain_iff _ _ _).mpr ⟨hs, h0T⟩
  have hst2 : (1 / 2, (2 : ℝ)) ∈ tpDomain err3SegS ellipsoid22SegT :=
    (mem_tpDomain_iff _ _ _).mpr ⟨hs, h2T⟩
  have hmap0 := (erratum_polarMap_degenerate_ray ellipsoid22SegT 0).1
  have hmap2 := (erratum_polarMap_degenerate_ray ellipsoid22SegT 2).1
  have hEnd2 : composedEnd ellipsoid22SegT 0 = 2 := by
    rw [composedEnd_def, Fin.sum_univ_two]
    simp [ellipsoid22SegT_apply, quadEllipseSeg_a, quadEllipseSeg_b]; norm_num
  have hval0 : polarSingleBasis err3SegS ellipsoid22SegT (by decide) l0 (1 / 2, 0) = 1 / 3 := by
    have hev := tpComb_bottom_eval err3SegS ellipsoid22SegT (by decide) (by decide)
      ellipsoid22SegT_isC1 (1 / 2) fun p ↦
        polarSingleE (etaTotal err3SegS) (mdbDim ellipsoid22SegT) l0
          (tpPairToFin (etaTotal err3SegS) (mdbDim ellipsoid22SegT) p)
    rw [polarSingleBasis_apply, tpBasisExpansion_apply]
    have hsm : (∑ p : Fin (etaTotal err3SegS) × Fin (mdbDim ellipsoid22SegT),
          polarSingleE (etaTotal err3SegS) (mdbDim ellipsoid22SegT) l0
            (tpPairToFin (etaTotal err3SegS) (mdbDim ellipsoid22SegT) p) *
            tpBasis err3SegS ellipsoid22SegT (by decide) p (1 / 2, 0)) =
        ∑ i : Fin (etaTotal err3SegS),
          mdbPeriodicBasis err3SegS 0 (by decide) i (1 / 2) *
            polarSingleE (etaTotal err3SegS) (mdbDim ellipsoid22SegT) l0
              (tpPairToFin (etaTotal err3SegS) (mdbDim ellipsoid22SegT)
                (i, ⟨0, by rw [mdbDim_ellipsoid22SegT]; omega⟩)) := by
      simpa only [smul_eq_mul, mul_comm] using hev
    rw [hsm]
    have hsum : (∑ i : Fin (etaTotal err3SegS),
          mdbPeriodicBasis err3SegS 0 (by decide) i (1 / 2) *
            polarSingleE (etaTotal err3SegS) (mdbDim ellipsoid22SegT) l0
              (tpPairToFin (etaTotal err3SegS) (mdbDim ellipsoid22SegT)
                (i, ⟨0, by rw [mdbDim_ellipsoid22SegT]; omega⟩))) =
        ∑ _i : Fin (etaTotal err3SegS), (1 / 3 : ℝ) * (1 / 3) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_lt : (tpPairToFin (etaTotal err3SegS) (mdbDim ellipsoid22SegT)
          (i, ⟨0, by rw [mdbDim_ellipsoid22SegT]; omega⟩)).1 < 2 * etaTotal err3SegS := by
        rw [tpPairToFin_apply]
        have := i.2
        dsimp; omega
      rw [err3SegS_mdbPeriodicBasis_half i,
        polarSingleE_topLeft l0 _ (by dsimp [l0]; omega) hi_lt]
      simp only [tpPairToFin_apply, zero_mul, add_zero]
      rw [polarBarE_ring0]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, etaTotal_err3SegS]
    norm_num
  have hval2 : polarSingleBasis err3SegS ellipsoid22SegT (by decide) l0 (1 / 2, 2) = 0 := by
    have hev := tpComb_top_eval err3SegS ellipsoid22SegT (by decide) (by decide)
      ellipsoid22SegT_isC1 (1 / 2) fun p ↦
        polarSingleE (etaTotal err3SegS) (mdbDim ellipsoid22SegT) l0
          (tpPairToFin (etaTotal err3SegS) (mdbDim ellipsoid22SegT) p)
    rw [show ((1 / 2 : ℝ), (2 : ℝ)) = ((1 / 2 : ℝ), composedEnd ellipsoid22SegT 0) by
        rw [hEnd2],
      polarSingleBasis_apply, tpBasisExpansion_apply]
    have hsm : (∑ p : Fin (etaTotal err3SegS) × Fin (mdbDim ellipsoid22SegT),
          polarSingleE (etaTotal err3SegS) (mdbDim ellipsoid22SegT) l0
            (tpPairToFin (etaTotal err3SegS) (mdbDim ellipsoid22SegT) p) *
            tpBasis err3SegS ellipsoid22SegT (by decide) p
              (1 / 2, composedEnd ellipsoid22SegT 0)) =
        ∑ i : Fin (etaTotal err3SegS),
          mdbPeriodicBasis err3SegS 0 (by decide) i (1 / 2) *
            polarSingleE (etaTotal err3SegS) (mdbDim ellipsoid22SegT) l0
              (tpPairToFin (etaTotal err3SegS) (mdbDim ellipsoid22SegT)
                (i, ⟨mdbDim ellipsoid22SegT - 1, by
                  rw [mdbDim_ellipsoid22SegT]; omega⟩)) := by
      simpa only [smul_eq_mul, mul_comm] using hev
    rw [hsm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h2le : 2 * etaTotal err3SegS ≤ (tpPairToFin (etaTotal err3SegS) (mdbDim ellipsoid22SegT)
        (i, ⟨mdbDim ellipsoid22SegT - 1, by rw [mdbDim_ellipsoid22SegT]; omega⟩)).1 := by
      rw [tpPairToFin_apply]; dsimp; rw [mdbDim_ellipsoid22SegT]; omega
    rw [polarSingleE_offDiag l0 _ (Or.inl ⟨by dsimp [l0]; omega, h2le⟩), mul_zero]
  refine ⟨err3SegS_isC1, by rw [etaTotal_err3SegS], ellipsoid22SegT_isC1,
    by rw [mdbDim_ellipsoid22SegT], hst0, hst2, hmap0.trans hmap2.symm, hval0, hval2, ?_⟩
  rintro ⟨Nhat, hNhat⟩
  have heq0 := hNhat l0 (1 / 2, 0) hst0
  have heq2 := hNhat l0 (1 / 2, 2) hst2
  rw [hmap0, hval0] at heq0
  rw [hmap2, hval2] at heq2
  linarith

end Papers.arxiv_2012_03229
