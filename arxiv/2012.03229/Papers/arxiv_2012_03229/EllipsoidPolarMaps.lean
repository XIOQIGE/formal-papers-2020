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

public import Papers.arxiv_2012_03229.Ellipses2D
public import Papers.arxiv_2012_03229.PolarRefinement
public import Papers.arxiv_2012_03229.PolarSplines

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Polar-Map Regularity and Extraction Operators for 3D Ellipsoids

Provides the 3D ellipsoid surface predicate, control-point perturbations, tensor-product and
double-pole extraction operators (`eq:matH-ellipsoid`, `eq:matE-ellipsoid`), radial-angular
factorization of `polarMap` and `topPolarMap`, and generic sufficient criteria
(`isRegularPolarMap_of_rad_ang`, `isRegularTopPolarMap_of_rad_ang`) for `IsRegularPolarMap` and
`IsRegularTopPolarMap` in Section 3.4 (`conics_3d.tex:439-696`) of `arXiv:2012.03229`.

1. **Ellipsoid surface predicate, perturbations & extraction operators (`eq:ellipsoid`,
   `eq:conic3-perturb`)**: `IsExactEllipsoid`, `perturbedCtrlPts3D`, `ellipsoid22SegT`,
   `ellipsoid22ExtractMatT`, `ellipsoid3SegT`, `ellipsoidBarE`, `ellipsoidDoubleE`, and
   `polarDoubleBasis_eq_tpExtractMat`.
2. **Radial-angular factorization of `polarMap` and `topPolarMap`**: factors
   `polarMap(s, t) = r(t) • C(s)` and `topPolarMap(s, t) = (1 - r(t)) • reflectY (C(s))` together
   with partial derivatives, proving `isRegularPolarMap_of_rad_ang` and
   `isRegularTopPolarMap_of_rad_ang`.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.2 Remark (`conics_3d.tex:305-307`) & Section 3.4 (`conics_3d.tex:439-696`):
  `IsExactEllipsoid`, `perturbedCtrlPts3D`, `ellipsoid22SegT`, `ellipsoid22ExtractMatT`,
  `ellipsoid3SegT`, `ellipsoidBarE`, `ellipsoidDoubleE`, `polarDoubleBasis_eq_tpExtractMat`,
  `isRegularPolarMap_of_rad_ang`, `isRegularTopPolarMap_of_rad_ang`.

## Formalization Notes

None (see `PolarErrata.lean` for the Remark `rmk:polar-local` degenerate-ray counterexample).
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix Set
open scoped Topology

/-! ### 1. Exact Ellipsoids, Perturbations, and Extraction Matrices -/

/-- Predicate asserting that a surface `f` lies on the axis-aligned ellipsoid
`(x / ax)^2 + (y / ay)^2 + (z / az)^2 = 1` over `Ω` (`eq:ellipsoid`, `conics_3d.tex:450-455`). -/
def IsExactEllipsoid {X : Type*} (f : X → EuclideanSpace ℝ (Fin 3)) (Ω : Set X)
    (ax ay az : ℝ) : Prop :=
  ∀ x ∈ Ω, (f x 0 / ax) ^ 2 + (f x 1 / ay) ^ 2 + (f x 2 / az) ^ 2 = 1

theorem isExactEllipsoid_iff {X : Type*} (f : X → EuclideanSpace ℝ (Fin 3)) (Ω : Set X)
    (ax ay az : ℝ) :
    IsExactEllipsoid f Ω ax ay az ↔
      ∀ x ∈ Ω, (f x 0 / ax) ^ 2 + (f x 1 / ay) ^ 2 + (f x 2 / az) ^ 2 = 1 :=
  Iff.rfl

/-- Control-point perturbation adding `(0, 0, 4 * ax)` to the 3rd control point (`l = 3` in
1-based indexing, `eq:conic3-perturb`, `conics_3d.tex:460-465`). -/
noncomputable def perturbedCtrlPts3D (f : Fin 6 → EuclideanSpace ℝ (Fin 3)) (ax : ℝ) :
    Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  fun l ↦ if l = 2 then f 2 + !₂[0, 0, 4 * ax] else f l

theorem perturbedCtrlPts3D_def (f : Fin 6 → EuclideanSpace ℝ (Fin 3)) (ax : ℝ) :
    perturbedCtrlPts3D f ax = fun l ↦ if l = 2 then f 2 + !₂[0, 0, 4 * ax] else f l := by rfl

@[simp, grind =]
theorem perturbedCtrlPts3D_two (f : Fin 6 → EuclideanSpace ℝ (Fin 3)) (ax : ℝ) :
    perturbedCtrlPts3D f ax 2 = f 2 + !₂[0, 0, 4 * ax] := by simp [perturbedCtrlPts3D_def]

theorem perturbedCtrlPts3D_of_ne (f : Fin 6 → EuclideanSpace ℝ (Fin 3)) (ax : ℝ) {l : Fin 6}
    (hl : l ≠ 2) : perturbedCtrlPts3D f ax l = f l := by simp [perturbedCtrlPts3D_def, hl]

/-- Two-segment quadratic `t`-direction configuration on `[0, 2]` (`ssec:ellipsoid22`,
`conics_3d.tex:528-535`). -/
noncomputable def ellipsoid22SegT : Fin 2 → NurbsSegment := fun _ ↦ quadEllipseSeg

@[simp, grind =]
theorem ellipsoid22SegT_apply (j : Fin 2) : ellipsoid22SegT j = quadEllipseSeg := by rfl

theorem ellipsoid22SegT_isC1 : ∀ j : Fin 2, (ellipsoid22SegT j).IsC1 :=
  fun _ ↦ quadEllipseSeg_isC1

theorem etaTotal_ellipsoid22SegT : etaTotal ellipsoid22SegT = 2 := by
  rw [etaTotal_eq_sum, Fin.sum_univ_two]
  simp [ellipsoid22SegT_apply, quadEllipseSeg_dim]

theorem mdbDim_ellipsoid22SegT : mdbDim ellipsoid22SegT = 4 := by
  rw [mdbDim_def, etaTotal_ellipsoid22SegT]

theorem totalDim_ellipsoid22SegT : totalDim ellipsoid22SegT = 6 := by
  simp [totalDim_def, cumDim_def, ellipsoid22SegT_apply, quadEllipseSeg_dim]

theorem composedDomain_ellipsoid22SegT : composedDomain ellipsoid22SegT 0 = Icc 0 2 := by
  rw [composedDomain_def, composedEnd_def]
  simp [ellipsoid22SegT_apply, quadEllipseSeg_a, quadEllipseSeg_b]

theorem ellipsoid22_segLeft_val (q : Fin 2) : segLeft ellipsoid22SegT 0 q = (q : ℝ) := by
  rw [segLeft_def, Fin.sum_univ_two]
  fin_cases q <;> simp [ellipsoid22SegT_apply, quadEllipseSeg_a, quadEllipseSeg_b]

theorem ellipsoid22_segRight_val (q : Fin 2) : segRight ellipsoid22SegT 0 q = (q : ℝ) + 1 := by
  rw [segRight_def, ellipsoid22_segLeft_val]
  simp [ellipsoid22SegT_apply, quadEllipseSeg_a, quadEllipseSeg_b]

theorem ellipsoid22_cumDim_val (q : Fin 2) : cumDim ellipsoid22SegT q.1 = 3 * q.1 := by
  fin_cases q <;> simp [cumDim_def, ellipsoid22SegT_apply, quadEllipseSeg_dim]

/-- Explicit `4 × 6` non-periodic extraction matrix `H^t` for `ellipsoid22SegT`
(`conics_3d.tex:539-545`). -/
noncomputable def ellipsoid22ExtractMatT : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of
    ![ ![1, 0, 0, 0, 0, 0],
       ![0, 1, 1 / 2, 1 / 2, 0, 0],
       ![0, 0, 1 / 2, 1 / 2, 1, 0],
       ![0, 0, 0, 0, 0, 1] ]

theorem ellipsoid22ExtractMatT_def :
    ellipsoid22ExtractMatT = Matrix.of
      ![ ![1, 0, 0, 0, 0, 0],
         ![0, 1, 1 / 2, 1 / 2, 0, 0],
         ![0, 0, 1 / 2, 1 / 2, 1, 0],
         ![0, 0, 0, 0, 0, 1] ] := by rfl

private lemma sum_fin_one_helper {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ j : Fin n, f j = f ⟨0, by omega⟩ := by
  subst hn; simp

private lemma sum_fin_two_helper {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    ∑ j : Fin n, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; simp [Fin.sum_univ_two]

theorem extractMat_ellipsoid22SegT :
    Matrix.reindex (finCongr mdbDim_ellipsoid22SegT) (finCongr totalDim_ellipsoid22SegT)
      (extractMat ellipsoid22SegT) = ellipsoid22ExtractMatT := by
  have he (j : Fin 2) : (ellipsoid22SegT j).dim - 2 = 1 := by
    simp [ellipsoid22SegT_apply, quadEllipseSeg_dim]
  have hcum : ∀ k : ℕ, cumDim ellipsoid22SegT k = ∑ l : Fin 2, if (l : ℕ) < k then 3 else 0 :=
    fun k ↦ by simp [cumDim_def, ellipsoid22SegT_apply, quadEllipseSeg_dim]
  have heta : ∀ k : ℕ, eta ellipsoid22SegT k = ∑ l : Fin 2, if (l : ℕ) < k then 1 else 0 :=
    fun k ↦ by simp [eta_def, ellipsoid22SegT_apply, quadEllipseSeg_dim]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, extractMat_apply, ellipsoid22ExtractMatT_def,
    Matrix.of_apply]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, totalDim_ellipsoid22SegT,
    etaTotal_ellipsoid22SegT, extractInterior_apply, segAlpha_def, segBeta_def, Fin.sum_univ_two,
    hcum, heta]
  rw [sum_fin_one_helper (he 0), sum_fin_one_helper (he 1)]
  norm_num [ellipsoid22SegT_apply, quadEllipseSeg_leftDerivCoeff, quadEllipseSeg_rightDerivCoeff]
  fin_cases r <;> fin_cases c <;> norm_num
  all_goals (field_simp [hne]; ring)

/-- Single-segment cubic `t`-direction configuration on `[0, 1]` (`ssec:ellipsoid23`,
`ssec:ellipsoid33`, `conics_3d.tex:614-617, 662-665`). -/
noncomputable def ellipsoid3SegT : Fin 1 → NurbsSegment := fun _ ↦ cubicEllipseSeg 1

@[simp, grind =]
theorem ellipsoid3SegT_apply (j : Fin 1) : ellipsoid3SegT j = cubicEllipseSeg 1 := by rfl

theorem ellipsoid3SegT_isC1 : ∀ j : Fin 1, (ellipsoid3SegT j).IsC1 :=
  fun _ ↦ cubicEllipseSeg_isC1 zero_lt_one

theorem etaTotal_ellipsoid3SegT : etaTotal ellipsoid3SegT = 2 := by
  simp [etaTotal_def, eta_def, ellipsoid3SegT_apply, cubicEllipseSeg_dim]

theorem mdbDim_ellipsoid3SegT : mdbDim ellipsoid3SegT = 4 := by
  rw [mdbDim_def, etaTotal_ellipsoid3SegT]

theorem totalDim_ellipsoid3SegT : totalDim ellipsoid3SegT = 4 := by
  simp [totalDim_def, cumDim_def, ellipsoid3SegT_apply, cubicEllipseSeg_dim]

theorem composedDomain_ellipsoid3SegT : composedDomain ellipsoid3SegT 0 = Icc 0 1 := by
  rw [composedDomain_def, composedEnd_def]
  simp [ellipsoid3SegT_apply, cubicEllipseSeg_a, cubicEllipseSeg_b]

theorem ellipsoid3_segLeft_val : segLeft ellipsoid3SegT 0 0 = 0 := by
  simp [segLeft_def]

theorem ellipsoid3_segRight_val : segRight ellipsoid3SegT 0 0 = 1 := by
  rw [segRight_def, ellipsoid3_segLeft_val]
  simp [ellipsoid3SegT_apply, cubicEllipseSeg_a, cubicEllipseSeg_b]

theorem ellipsoid3_cumDim_val : cumDim ellipsoid3SegT 0 = 0 := by
  simp [cumDim_def]

theorem extractMat_ellipsoid3SegT :
    Matrix.reindex (finCongr mdbDim_ellipsoid3SegT) (finCongr totalDim_ellipsoid3SegT)
      (extractMat ellipsoid3SegT) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have he : (ellipsoid3SegT 0).dim - 2 = 2 := by simp [ellipsoid3SegT_apply, cubicEllipseSeg_dim]
  have hcum : ∀ k : ℕ, cumDim ellipsoid3SegT k = if (0 : ℕ) < k then 4 else 0 := fun k ↦ by
    simp [cumDim_def, ellipsoid3SegT_apply, cubicEllipseSeg_dim]
  have heta : ∀ k : ℕ, eta ellipsoid3SegT k = if (0 : ℕ) < k then 2 else 0 := fun k ↦ by
    simp [eta_def, ellipsoid3SegT_apply, cubicEllipseSeg_dim]
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, extractMat_apply, Matrix.one_apply]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, totalDim_ellipsoid3SegT,
    etaTotal_ellipsoid3SegT, extractInterior_apply, hcum, heta, Fin.sum_univ_one]
  simp_rw [sum_fin_two_helper he]
  fin_cases r <;> fin_cases c <;> norm_num

/-- Constant `e_+ = (√3 + 1) / 6` (`conics_3d.tex:573`). -/
noncomputable def ellipsoidEPlus : ℝ := (Real.sqrt 3 + 1) / 6

theorem ellipsoidEPlus_def : ellipsoidEPlus = (Real.sqrt 3 + 1) / 6 := by rfl

/-- Constant `e_- = (√3 - 1) / 6` (`conics_3d.tex:573`). -/
noncomputable def ellipsoidEMinus : ℝ := (Real.sqrt 3 - 1) / 6

theorem ellipsoidEMinus_def : ellipsoidEMinus = (Real.sqrt 3 - 1) / 6 := by rfl

/-- Explicit `3 × 8` reduced polar extraction matrix `\bar{E}` for `n^s = 4`
(`conics_3d.tex:561-574`). -/
noncomputable def ellipsoidBarE : Matrix (Fin 3) (Fin 8) ℝ :=
  Matrix.of fun l k ↦
    1 / 3 + (1 / Real.sqrt 2) *
      (![ ![0, 0, 0, 0, 1 / 3, -1 / 3, -1 / 3, 1 / 3],
          ![0, 0, 0, 0, -ellipsoidEPlus, -ellipsoidEMinus, ellipsoidEPlus, ellipsoidEMinus],
          ![0, 0, 0, 0, ellipsoidEMinus, ellipsoidEPlus, -ellipsoidEMinus, -ellipsoidEPlus] ] l k)

theorem ellipsoidBarE_def :
    ellipsoidBarE = Matrix.of fun l k ↦
      1 / 3 + (1 / Real.sqrt 2) *
        (![ ![0, 0, 0, 0, 1 / 3, -1 / 3, -1 / 3, 1 / 3],
            ![0, 0, 0, 0, -ellipsoidEPlus, -ellipsoidEMinus, ellipsoidEPlus, ellipsoidEMinus],
            ![0, 0, 0, 0, ellipsoidEMinus, ellipsoidEPlus, -ellipsoidEMinus, -ellipsoidEPlus] ]
          l k) := by
  rfl

private lemma polarAngle_four_cos_sin (i : Fin 4) :
    Real.cos (polarAngle 4 i) =
      ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), -(1 / Real.sqrt 2), 1 / Real.sqrt 2] i ∧
    Real.sin (polarAngle 4 i) =
      ![-(1 / Real.sqrt 2), -(1 / Real.sqrt 2), 1 / Real.sqrt 2, 1 / Real.sqrt 2] i := by
  have hinv : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hne]; linarith [hsq]
  fin_cases i <;> dsimp only
  · change Real.cos (polarAngle 4 0) = _ ∧ Real.sin (polarAngle 4 0) = _
    have h : polarAngle 4 0 = 2 * Real.pi - Real.pi / 4 := by rw [polarAngle_def]; norm_num; ring
    rw [h, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four,
      hinv]
    exact ⟨rfl, rfl⟩
  · change Real.cos (polarAngle 4 1) = _ ∧ Real.sin (polarAngle 4 1) = _
    have h : polarAngle 4 1 = Real.pi / 4 + Real.pi := by rw [polarAngle_def]; norm_num; ring
    rw [h, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four, hinv]
    exact ⟨rfl, rfl⟩
  · change Real.cos (polarAngle 4 2) = _ ∧ Real.sin (polarAngle 4 2) = _
    have h : polarAngle 4 2 = Real.pi - Real.pi / 4 := by rw [polarAngle_def]; norm_num; ring
    rw [h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, hinv]
    exact ⟨rfl, rfl⟩
  · change Real.cos (polarAngle 4 3) = _ ∧ Real.sin (polarAngle 4 3) = _
    have h : polarAngle 4 3 = Real.pi / 4 := by rw [polarAngle_def]; norm_num; ring
    rw [h, Real.cos_pi_div_four, Real.sin_pi_div_four, hinv]
    exact ⟨rfl, rfl⟩

private lemma triGrad_val_vec (ρ₂ : ℝ) (l : Fin 3) :
    triGradU ρ₂ l = ![1 / (3 * ρ₂), -1 / (6 * ρ₂), -1 / (6 * ρ₂)] l ∧
      triGradV ρ₂ l = ![0, Real.sqrt 3 / (6 * ρ₂), -Real.sqrt 3 / (6 * ρ₂)] l := by
  fin_cases l
  · exact ⟨triGradU_zero ρ₂, triGradV_zero ρ₂⟩
  · exact ⟨triGradU_one ρ₂, triGradV_one ρ₂⟩
  · exact ⟨triGradU_two ρ₂, triGradV_two ρ₂⟩

theorem polarBarE_four_eq_ellipsoidBarE : polarBarE 4 = ellipsoidBarE := by
  ext l k
  rw [polarBarE_def, Matrix.of_apply, ellipsoidBarE_def, Matrix.of_apply]
  by_cases hk : k.1 < 4
  · rw [dite_eq_left hk]
    fin_cases k <;> (dsimp only at hk ⊢; try omega) <;> fin_cases l <;> simp
  · rw [dite_eq_right hk]
    let i : Fin 4 := ⟨k.1 - 4, by omega⟩
    obtain ⟨hcos, hsin⟩ := polarAngle_four_cos_sin i
    obtain ⟨hu, hv⟩ := triGrad_val_vec 1 l
    change 1 / 3 + triGradU 1 l * Real.cos (polarAngle 4 i) +
        triGradV 1 l * Real.sin (polarAngle 4 i) = _
    rw [hcos, hsin, hu, hv]
    fin_cases k <;> (dsimp only at hk ⊢; try omega) <;>
      fin_cases l <;> (simp [i, ellipsoidEPlus_def, ellipsoidEMinus_def]; ring)

/-- Explicit `6 × 16` double-pole extraction matrix `E` (`eq:matE-ellipsoid`,
`conics_3d.tex:552-558`). -/
noncomputable def ellipsoidDoubleE : Matrix (Fin 6) (Fin 16) ℝ :=
  Matrix.of fun r c ↦
    if h₁ : r.1 < 3 ∧ c.1 < 8 then ellipsoidBarE ⟨r.1, h₁.1⟩ ⟨c.1, h₁.2⟩
    else if h₂ : 3 ≤ r.1 ∧ 8 ≤ c.1 then
      (exchangeMat 3 * ellipsoidBarE * exchangeMat 8) ⟨r.1 - 3, by omega⟩ ⟨c.1 - 8, by omega⟩
    else 0

theorem ellipsoidDoubleE_def :
    ellipsoidDoubleE = Matrix.of fun r c ↦
      if h₁ : r.1 < 3 ∧ c.1 < 8 then ellipsoidBarE ⟨r.1, h₁.1⟩ ⟨c.1, h₁.2⟩
      else if h₂ : 3 ≤ r.1 ∧ 8 ≤ c.1 then
        (exchangeMat 3 * ellipsoidBarE * exchangeMat 8) ⟨r.1 - 3, by omega⟩ ⟨c.1 - 8, by omega⟩
      else 0 := by
  rfl

theorem polarDoubleDim_four_four : polarDoubleDim 4 4 = 6 := by
  rw [polarDoubleDim_def]

theorem polarDoubleE_four_four_eq :
    Matrix.reindex (finCongr polarDoubleDim_four_four) (finCongr (by decide : 4 * 4 = 16))
      (polarDoubleE 4 4) = ellipsoidDoubleE := by
  ext r c
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, polarDoubleE_def, Matrix.of_apply,
    ellipsoidDoubleE_def, Matrix.of_apply]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, polarTopBarE_def,
    polarBarE_four_eq_ellipsoidBarE]
  by_cases hr : r.1 < 3 <;> by_cases hc : c.1 < 8
  · simp [hr, hc]
  · have hr2 : ¬ (3 ≤ r.1 ∧ 8 ≤ c.1) := by omega
    simp [hr, hc, hr2]
  · have hr2 : ¬ (3 ≤ r.1 ∧ 8 ≤ c.1) := by omega
    simp [hr, hc, hr2]
  · have h3r : 3 ≤ r.1 := by omega
    have h8c : 8 ≤ c.1 := by omega
    simp [hr, hc, h3r, h8c]

/-- Factoring `polarDoubleBasis` directly through the local tensor-product NURBS extraction
`polarDoubleE * (extractMatPer segS hms ⊗ extractMat segT)` (`conics_3d.tex:305-307`). -/
theorem polarDoubleBasis_eq_tpExtractMat {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) (st : ℝ × ℝ) :
    polarDoubleBasis segS segT hms l st =
      ∑ K : Fin (totalDim segS * totalDim segT),
        (polarDoubleE (etaTotal segS) (mdbDim segT) *
          tpKroneckerMat (extractMatPer segS hms) (extractMat segT)) l K *
          (piecewiseBasis segS 0
              ((tpPairToFin (totalDim segS) (totalDim segT)).symm K).1 st.1 *
            piecewiseBasis segT 0
              ((tpPairToFin (totalDim segS) (totalDim segT)).symm K).2 st.2) := by
  rw [polarDoubleBasis_apply, tpBasisExpansion_apply]
  have htp : ∀ p : Fin (etaTotal segS) × Fin (mdbDim segT),
      tpBasis segS segT hms p st =
        ∑ q : Fin (totalDim segS) × Fin (totalDim segT),
          tpKroneckerMat (extractMatPer segS hms) (extractMat segT)
            (tpPairToFin _ _ p) (tpPairToFin _ _ q) *
            (piecewiseBasis segS 0 q.1 st.1 * piecewiseBasis segT 0 q.2 st.2) := by
    intro p
    rw [tpBasis_apply, mdbPeriodicBasis_apply, mdbSplineBasis_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [tpKroneckerMat_pair]; ring
  simp_rw [htp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (tpPairToFin (totalDim segS) (totalDim segT)) _ _ fun q ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, Equiv.symm_apply_apply]
  congr 1
  congr 1
  rw [Matrix.mul_apply]
  refine Fintype.sum_equiv (M := ℝ) (tpPairToFin (etaTotal segS) (mdbDim segT)) _ _ fun p ↦ ?_
  rfl

/-! ### 2. Radial-Angular Factorization of `polarMap` and `topPolarMap` -/

/-- Univariate radial map `r(t) = ∑ j, N_j^t(t) * ρ_j` of the polar parameterization. -/
noncomputable def polarRadFn {mt : ℕ} (segT : Fin mt → NurbsSegment) (t : ℝ) : ℝ :=
  ∑ j : Fin (mdbDim segT), mdbSplineBasis segT 0 j t * polarRadius (mdbDim segT) j

theorem polarRadFn_apply {mt : ℕ} (segT : Fin mt → NurbsSegment) (t : ℝ) :
    polarRadFn segT t =
      ∑ j : Fin (mdbDim segT), mdbSplineBasis segT 0 j t * polarRadius (mdbDim segT) j := by rfl

/-- Spatial `t`-derivative `r'(t) = ∑ j, (N_j^t)'(t) * ρ_j` within `composedDomain segT 0`. -/
noncomputable def polarRadDeriv {mt : ℕ} (segT : Fin mt → NurbsSegment) (t : ℝ) : ℝ :=
  ∑ j : Fin (mdbDim segT), mdbSplineBasisDerivT segT j t * polarRadius (mdbDim segT) j

theorem polarRadDeriv_apply {mt : ℕ} (segT : Fin mt → NurbsSegment) (t : ℝ) :
    polarRadDeriv segT t =
      ∑ j : Fin (mdbDim segT), mdbSplineBasisDerivT segT j t * polarRadius (mdbDim segT) j := by rfl

/-- Planar angular curve `C(s) = ∑ i, N_i^s(s) • (cos θ_i, sin θ_i)`. -/
noncomputable def polarAngCurve {ms : ℕ} (segS : Fin ms → NurbsSegment) (hms : 0 < ms)
    (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin (etaTotal segS),
    mdbPeriodicBasisExt segS hms i s •
      !₂[Real.cos (polarAngle (etaTotal segS) i), Real.sin (polarAngle (etaTotal segS) i)]

theorem polarAngCurve_apply {ms : ℕ} (segS : Fin ms → NurbsSegment) (hms : 0 < ms) (s : ℝ) :
    polarAngCurve segS hms s =
      ∑ i : Fin (etaTotal segS),
        mdbPeriodicBasisExt segS hms i s •
          !₂[Real.cos (polarAngle (etaTotal segS) i), Real.sin (polarAngle (etaTotal segS) i)] := by
  rfl

/-- Spatial `s`-derivative `C'(s)` of the extended angular curve `polarAngCurve`. -/
noncomputable def polarAngDeriv {ms : ℕ} (segS : Fin ms → NurbsSegment) (hms : 0 < ms)
    (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i : Fin (etaTotal segS),
    mdbPeriodicBasisDerivS segS hms i s •
      !₂[Real.cos (polarAngle (etaTotal segS) i), Real.sin (polarAngle (etaTotal segS) i)]

theorem polarAngDeriv_apply {ms : ℕ} (segS : Fin ms → NurbsSegment) (hms : 0 < ms) (s : ℝ) :
    polarAngDeriv segS hms s =
      ∑ i : Fin (etaTotal segS),
        mdbPeriodicBasisDerivS segS hms i s •
          !₂[Real.cos (polarAngle (etaTotal segS) i), Real.sin (polarAngle (etaTotal segS) i)] := by
  rfl

/-- Reflection across the horizontal axis `(u, v) ↦ (u, -v)` relating `F̂` to `F`. -/
def reflectY (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v 0, -v 1]

@[simp, grind =]
theorem reflectY_apply (v : EuclideanSpace ℝ (Fin 2)) :
    reflectY v = !₂[v 0, -v 1] := by rfl

private lemma reflectY_reflectY (v : EuclideanSpace ℝ (Fin 2)) : reflectY (reflectY v) = v := by
  ext r; fin_cases r <;> simp [reflectY_apply]

private lemma norm_reflectY (v : EuclideanSpace ℝ (Fin 2)) : ‖reflectY v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [reflectY_apply]

private lemma reflectY_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    reflectY (c • v) = c • reflectY v := by
  ext r; fin_cases r <;> simp [reflectY_apply]

private lemma reflectY_sum {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2)) :
    reflectY (∑ i ∈ s, f i) = ∑ i ∈ s, reflectY (f i) := by
  ext r; fin_cases r <;> simp [reflectY_apply, Finset.sum_neg_distrib]

theorem polarDet_reflectY (u v : EuclideanSpace ℝ (Fin 2)) :
    polarDet (reflectY u) (reflectY v) = -polarDet u v := by
  rw [polarDet_def, polarDet_def]; simp [reflectY_apply]; ring

theorem polarDet_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    polarDet (c • u) v = c * polarDet u v := by
  rw [polarDet_def, polarDet_def]; simp; ring

theorem polarDet_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    polarDet u (c • v) = c * polarDet u v := by
  rw [polarDet_def, polarDet_def]; simp; ring

private lemma sum_prod_smul_polarCtrlPt {nS nT : ℕ} (a : Fin nS → ℝ) (b : Fin nT → ℝ) :
    (∑ p : Fin nS × Fin nT, (a p.1 * b p.2) • polarCtrlPt nS nT p.1 p.2) =
      (∑ j : Fin nT, b j * polarRadius nT j) •
        (∑ i : Fin nS, a i • !₂[Real.cos (polarAngle nS i), Real.sin (polarAngle nS i)]) := by
  rw [Fintype.sum_prod_type_right, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpt : polarCtrlPt nS nT i j =
      polarRadius nT j • !₂[Real.cos (polarAngle nS i), Real.sin (polarAngle nS i)] := by
    ext r; fin_cases r <;> simp [polarCtrlPt_def]
  rw [hpt, smul_smul, smul_smul]; congr 1; ring

private lemma sum_prod_smul_topPolarCtrlPt {nS nT : ℕ} (a : Fin nS → ℝ) (b : Fin nT → ℝ) :
    (∑ p : Fin nS × Fin nT, (a p.1 * b p.2) • topPolarCtrlPt nS nT p.1 p.2) =
      (∑ j : Fin nT, b j * topPolarRadius nT j) •
        reflectY (∑ i : Fin nS,
          a i • !₂[Real.cos (polarAngle nS i), Real.sin (polarAngle nS i)]) := by
  rw [Fintype.sum_prod_type_right, reflectY_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpt : topPolarCtrlPt nS nT i j =
      topPolarRadius nT j •
        reflectY !₂[Real.cos (polarAngle nS i), Real.sin (polarAngle nS i)] := by
    ext r; fin_cases r <;> simp [topPolarCtrlPt_def, topPolarAngle_def, reflectY_apply]
  rw [hpt, reflectY_smul, smul_smul, smul_smul]; congr 1; ring

private lemma sum_mdbSplineBasisDerivT_eq_zero {mt : ℕ} (segT : Fin mt → NurbsSegment)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) {t : ℝ} (ht : t ∈ composedDomain segT 0) :
    ∑ j : Fin (mdbDim segT), mdbSplineBasisDerivT segT j t = 0 := by
  have hd : HasDerivWithinAt (fun x ↦ ∑ j : Fin (mdbDim segT), mdbSplineBasis segT 0 j x)
      (∑ j : Fin (mdbDim segT), mdbSplineBasisDerivT segT j t) (composedDomain segT 0) t := by
    have h := HasDerivWithinAt.sum fun j (_ : j ∈ Finset.univ) ↦
      hasDerivWithinAt_mdbSplineBasis segT hmt hsegT j ht
    convert h using 1
    ext x
    simp [Finset.sum_apply]
  have hpou := (thm_univariate_dta_compatibility segT 0 hmt hsegT).2.2.2.1
  have hc : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (composedDomain segT 0) t :=
    hasDerivWithinAt_const t (composedDomain segT 0) 1
  have hd' := hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ (hpou x hx).symm)
    (hpou t ht).symm
  have hu : UniqueDiffWithinAt ℝ (composedDomain segT 0) t := by
    rw [composedDomain_def] at ht ⊢
    exact (uniqueDiffOn_Icc (origin_lt_composedEnd segT 0 hmt hsegT)) t ht
  exact (hd'.derivWithin hu).symm.trans (hc.derivWithin hu)

private lemma one_sub_polarRadFn_eq {mt : ℕ} (segT : Fin mt → NurbsSegment) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) {t : ℝ} (ht : t ∈ composedDomain segT 0) :
    1 - polarRadFn segT t =
      ∑ j : Fin (mdbDim segT), mdbSplineBasis segT 0 j t * topPolarRadius (mdbDim segT) j := by
  have hpou := (thm_univariate_dta_compatibility segT 0 hmt hsegT).2.2.2.1 t ht
  rw [polarRadFn_apply, ← hpou, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [topPolarRadius_def]; ring

private lemma neg_polarRadDeriv_eq {mt : ℕ} (segT : Fin mt → NurbsSegment) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) {t : ℝ} (ht : t ∈ composedDomain segT 0) :
    -polarRadDeriv segT t =
      ∑ j : Fin (mdbDim segT), mdbSplineBasisDerivT segT j t * topPolarRadius (mdbDim segT) j := by
  have hsum0 := sum_mdbSplineBasisDerivT_eq_zero segT hmt hsegT ht
  rw [polarRadDeriv_apply, ← zero_sub (∑ j, _), ← hsum0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [topPolarRadius_def]; ring

private lemma polarMap_eq_rad_smul_ang {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) {st : ℝ × ℝ}
    (hs : st.1 ∈ composedDomain segS 0) :
    polarMap segS segT hms st = polarRadFn segT st.2 • polarAngCurve segS hms st.1 := by
  rw [polarMap_def, polarRadFn_apply, polarAngCurve_apply]
  have hbasis : (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        tpBasis segS segT hms p st • polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) =
      ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        (mdbPeriodicBasisExt segS hms p.1 st.1 * mdbSplineBasis segT 0 p.2 st.2) •
          polarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [tpBasis_apply, mdbPeriodicBasisExt_eq_of_mem segS hms p.1 hs]
  rw [hbasis]
  exact sum_prod_smul_polarCtrlPt (fun i ↦ mdbPeriodicBasisExt segS hms i st.1)
    (fun j ↦ mdbSplineBasis segT 0 j st.2)

private lemma topPolarMap_eq_one_sub_rad_smul_reflectY_ang {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) {st : ℝ × ℝ}
    (hs : st.1 ∈ composedDomain segS 0) (ht : st.2 ∈ composedDomain segT 0) :
    topPolarMap segS segT hms st =
      (1 - polarRadFn segT st.2) • reflectY (polarAngCurve segS hms st.1) := by
  rw [topPolarMap_def, one_sub_polarRadFn_eq segT hmt hsegT ht, polarAngCurve_apply]
  have hbasis : (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        tpBasis segS segT hms p st • topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2) =
      ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
        (mdbPeriodicBasisExt segS hms p.1 st.1 * mdbSplineBasis segT 0 p.2 st.2) •
          topPolarCtrlPt (etaTotal segS) (mdbDim segT) p.1 p.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [tpBasis_apply, mdbPeriodicBasisExt_eq_of_mem segS hms p.1 hs]
  rw [hbasis]
  exact sum_prod_smul_topPolarCtrlPt (fun i ↦ mdbPeriodicBasisExt segS hms i st.1)
    (fun j ↦ mdbSplineBasis segT 0 j st.2)

private lemma polarMapDerivS_eq {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    polarMapDerivS segS segT hms st = polarRadFn segT st.2 • polarAngDeriv segS hms st.1 := by
  rw [polarMapDerivS_apply, tpCombDerivS_apply, polarRadFn_apply, polarAngDeriv_apply]
  exact sum_prod_smul_polarCtrlPt (fun i ↦ mdbPeriodicBasisDerivS segS hms i st.1)
    (fun j ↦ mdbSplineBasis segT 0 j st.2)

private lemma polarMapDerivT_eq {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    polarMapDerivT segS segT hms st = polarRadDeriv segT st.2 • polarAngCurve segS hms st.1 := by
  rw [polarMapDerivT_apply, tpCombDerivT_apply, polarRadDeriv_apply, polarAngCurve_apply]
  exact sum_prod_smul_polarCtrlPt (fun i ↦ mdbPeriodicBasisExt segS hms i st.1)
    (fun j ↦ mdbSplineBasisDerivT segT j st.2)

private lemma polarMapDerivST_eq {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (st : ℝ × ℝ) :
    polarMapDerivST segS segT hms st =
      polarRadDeriv segT st.2 • polarAngDeriv segS hms st.1 := by
  rw [polarMapDerivST_apply, tpCombDerivST_apply, polarRadDeriv_apply, polarAngDeriv_apply]
  exact sum_prod_smul_polarCtrlPt (fun i ↦ mdbPeriodicBasisDerivS segS hms i st.1)
    (fun j ↦ mdbSplineBasisDerivT segT j st.2)

private lemma topPolarMapDerivS_eq {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) {st : ℝ × ℝ} (ht : st.2 ∈ composedDomain segT 0) :
    topPolarMapDerivS segS segT hms st =
      (1 - polarRadFn segT st.2) • reflectY (polarAngDeriv segS hms st.1) := by
  rw [topPolarMapDerivS_apply, tpCombDerivS_apply, one_sub_polarRadFn_eq segT hmt hsegT ht,
    polarAngDeriv_apply]
  exact sum_prod_smul_topPolarCtrlPt (fun i ↦ mdbPeriodicBasisDerivS segS hms i st.1)
    (fun j ↦ mdbSplineBasis segT 0 j st.2)

private lemma topPolarMapDerivT_eq {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) {st : ℝ × ℝ} (ht : st.2 ∈ composedDomain segT 0) :
    topPolarMapDerivT segS segT hms st =
      (-polarRadDeriv segT st.2) • reflectY (polarAngCurve segS hms st.1) := by
  rw [topPolarMapDerivT_apply, tpCombDerivT_apply, neg_polarRadDeriv_eq segT hmt hsegT ht,
    polarAngCurve_apply]
  exact sum_prod_smul_topPolarCtrlPt (fun i ↦ mdbPeriodicBasisExt segS hms i st.1)
    (fun j ↦ mdbSplineBasisDerivT segT j st.2)

private lemma topPolarMapDerivST_eq {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) {st : ℝ × ℝ} (ht : st.2 ∈ composedDomain segT 0) :
    topPolarMapDerivST segS segT hms st =
      (-polarRadDeriv segT st.2) • reflectY (polarAngDeriv segS hms st.1) := by
  rw [topPolarMapDerivST_apply, tpCombDerivST_apply, neg_polarRadDeriv_eq segT hmt hsegT ht,
    polarAngDeriv_apply]
  exact sum_prod_smul_topPolarCtrlPt (fun i ↦ mdbPeriodicBasisDerivS segS hms i st.1)
    (fun j ↦ mdbSplineBasisDerivT segT j st.2)

theorem hasDerivWithinAt_polarRadFn {mt : ℕ} (segT : Fin mt → NurbsSegment)
    (hmt : 0 < mt) (hsegT : ∀ j, (segT j).IsC1) {t : ℝ} (ht : t ∈ composedDomain segT 0) :
    HasDerivWithinAt (polarRadFn segT) (polarRadDeriv segT t) (composedDomain segT 0) t := by
  have h := HasDerivWithinAt.sum fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivWithinAt_mdbSplineBasis segT hmt hsegT j ht).mul_const (polarRadius (mdbDim segT) j)
  convert h using 1
  · ext x
    simp [Finset.sum_apply, polarRadFn_apply]
  · rw [polarRadDeriv_apply]

theorem hasDerivAt_polarAngCurve {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1) {s : ℝ}
    (hs : s ∈ Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0)) :
    HasDerivAt (polarAngCurve segS hms) (polarAngDeriv segS hms s) s := by
  have h := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    (hasDerivAt_mdbPeriodicBasisExt segS hms hsegS i hs).smul_const
      !₂[Real.cos (polarAngle (etaTotal segS) i), Real.sin (polarAngle (etaTotal segS) i)]
  convert h using 1
  · ext y
    simp [Finset.sum_apply, polarAngCurve_apply]
  · rw [polarAngDeriv_apply]

private lemma polarAngCurve_zero_eq_end {ms : ℕ} (segS : Fin ms → NurbsSegment)
    (hms : 0 < ms) (hsegS : ∀ i, (segS i).IsC1) :
    polarAngCurve segS hms (composedEnd segS 0) = polarAngCurve segS hms 0 := by
  have h0 : (0 : ℝ) ∈ composedDomain segS 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segS 0 hms hsegS).le⟩
  have hL : composedEnd segS 0 ∈ composedDomain segS 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨(origin_lt_composedEnd segS 0 hms hsegS).le, le_rfl⟩
  rw [polarAngCurve_apply, polarAngCurve_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mdbPeriodicBasisExt_eq_of_mem segS hms i hL, mdbPeriodicBasisExt_eq_of_mem segS hms i h0]
  have hmem := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).1 i
  rw [mem_mdbPeriodicSplineSpace_iff] at hmem
  rw [hmem.2.1]

private lemma radFn_bounds_of_deriv_pos {mt : ℕ} (segT : Fin mt → NurbsSegment) (hmt : 0 < mt)
    (hsegT : ∀ j, (segT j).IsC1) {cr : ℝ} (hcr : 0 < cr)
    (hr0 : polarRadFn segT 0 = 0) (hr1 : polarRadFn segT (composedEnd segT 0) = 1)
    (hrd : ∀ t ∈ composedDomain segT 0, cr ≤ polarRadDeriv segT t) :
    StrictMonoOn (polarRadFn segT) (composedDomain segT 0) ∧
      (∀ t ∈ composedDomain segT 0, cr * t ≤ polarRadFn segT t) ∧
      (∀ t ∈ composedDomain segT 0, cr * (composedEnd segT 0 - t) ≤ 1 - polarRadFn segT t) := by
  have hcd : ContinuousOn (polarRadFn segT) (composedDomain segT 0) :=
    (ContDiffOn.sum fun j _ ↦
      ((thm_univariate_dta_compatibility segT 0 hmt hsegT).2.1 j).mul
        contDiffOn_const).continuousOn
  have hdrv : ∀ t ∈ interior (composedDomain segT 0),
      HasDerivWithinAt (polarRadFn segT) (polarRadDeriv segT t)
        (interior (composedDomain segT 0)) t := fun t ht ↦
    (hasDerivWithinAt_polarRadFn segT hmt hsegT (interior_subset ht)).mono interior_subset
  have hstrict : StrictMonoOn (polarRadFn segT) (composedDomain segT 0) := by
    rw [composedDomain_def] at hcd hdrv ⊢
    exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcd
      (fun t ht ↦ hdrv t (by simpa [composedDomain_def] using ht))
      fun t ht ↦ lt_of_lt_of_le hcr (hrd t (by
        rw [composedDomain_def]; exact interior_subset ht))
  have hmvt : ∀ x ∈ composedDomain segT 0, ∀ y ∈ composedDomain segT 0, x ≤ y →
      cr * (y - x) ≤ polarRadFn segT y - polarRadFn segT x := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hsub : Icc x y ⊆ composedDomain segT 0 := by
        rw [composedDomain_def] at hx hy ⊢
        exact Icc_subset_Icc hx.1 hy.2
      obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (polarRadFn segT) (polarRadDeriv segT)
        hlt (hcd.mono hsub) fun t ht ↦ by
          have ht_dom : t ∈ composedDomain segT 0 := hsub (Ioo_subset_Icc_self ht)
          have hIoo : Ioo x y ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
          have hdom_nhd : composedDomain segT 0 ∈ 𝓝 t := Filter.mem_of_superset hIoo
            (Ioo_subset_Icc_self.trans hsub)
          exact (hasDerivWithinAt_polarRadFn segT hmt hsegT ht_dom).hasDerivAt hdom_nhd
      have hpos : 0 < y - x := sub_pos.mpr hlt
      have hle : cr ≤ (polarRadFn segT y - polarRadFn segT x) / (y - x) := by
        rw [← heq]; exact hrd c (hsub (Ioo_subset_Icc_self hc))
      exact (le_div_iff₀ hpos).mp hle
  have h0_mem : (0 : ℝ) ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segT 0 hmt hsegT).le⟩
  have h1_mem : composedEnd segT 0 ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨(origin_lt_composedEnd segT 0 hmt hsegT).le, le_rfl⟩
  refine ⟨hstrict, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := hmvt 0 h0_mem t ht ((mem_composedDomain_iff _ _ _).mp ht).1
    rw [hr0, sub_zero, sub_zero] at h; exact h
  · have h := hmvt t ht (composedEnd segT 0) h1_mem ((mem_composedDomain_iff _ _ _).mp ht).2
    rw [hr1] at h; exact h

private lemma seam_eq_of_ang_curve_ray {ms : ℕ} {segS : Fin ms → NurbsSegment} {hms : 0 < ms}
    (hsegS : ∀ i, (segS i).IsC1) {cs : ℝ} (hcs : 0 < cs)
    (hcs_lb : ∀ s ∈ composedDomain segS 0, cs ≤ ‖polarAngCurve segS hms s‖)
    (hang_inj : ∀ s₁ ∈ composedDomain segS 0, ∀ s₂ ∈ composedDomain segS 0,
      ∀ lam : ℝ, 0 < lam → polarAngCurve segS hms s₁ = lam • polarAngCurve segS hms s₂ →
        s₁ = s₂ ∨ (s₁ = 0 ∧ s₂ = composedEnd segS 0) ∨ (s₁ = composedEnd segS 0 ∧ s₂ = 0))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ composedDomain segS 0) (hs₂ : s₂ ∈ composedDomain segS 0)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (heq : a₁ • polarAngCurve segS hms s₁ = a₂ • polarAngCurve segS hms s₂) :
    a₁ = a₂ ∧
      (s₁ = s₂ ∨ (s₁ = 0 ∧ s₂ = composedEnd segS 0) ∨ (s₁ = composedEnd segS 0 ∧ s₂ = 0)) := by
  have hlam : polarAngCurve segS hms s₁ = (a₂ / a₁) • polarAngCurve segS hms s₂ := by
    have := congrArg (a₁⁻¹ • ·) heq
    simpa [smul_smul, inv_mul_cancel₀ ha₁.ne', div_eq_inv_mul, mul_comm] using this
  have hs_eq := hang_inj s₁ hs₁ s₂ hs₂ (a₂ / a₁) (div_pos ha₂ ha₁) hlam
  have hCs_eq : polarAngCurve segS hms s₁ = polarAngCurve segS hms s₂ := by
    have hper := polarAngCurve_zero_eq_end segS hms hsegS
    rcases hs_eq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hper.symm
    · exact hper
  have hnorm_eq : ‖polarAngCurve segS hms s₁‖ = ‖polarAngCurve segS hms s₂‖ :=
    congrArg norm hCs_eq
  have hnorm_scaled : ‖polarAngCurve segS hms s₁‖ = (a₂ / a₁) * ‖polarAngCurve segS hms s₂‖ := by
    rw [hlam, norm_smul, Real.norm_of_nonneg (div_pos ha₂ ha₁).le]
  have hnorm_pos : 0 < ‖polarAngCurve segS hms s₂‖ := lt_of_lt_of_le hcs (hcs_lb s₂ hs₂)
  have hdiv1 : a₂ / a₁ = 1 := by nlinarith
  exact ⟨((div_eq_one_iff_eq ha₁.ne').mp hdiv1).symm, hs_eq⟩

/-- Sufficient radial-monotonicity and angular star-shapedness conditions implying
`IsRegularPolarMap segS segT hms`. -/
theorem isRegularPolarMap_of_rad_ang {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    {cr cs : ℝ} (hcr : 0 < cr) (hcs : 0 < cs)
    (hr0 : polarRadFn segT 0 = 0) (hr1 : polarRadFn segT (composedEnd segT 0) = 1)
    (hrd : ∀ t ∈ composedDomain segT 0, cr ≤ polarRadDeriv segT t)
    (hcs_lb : ∀ s ∈ composedDomain segS 0, cs ≤ ‖polarAngCurve segS hms s‖)
    (hdet : ∀ s ∈ composedDomain segS 0,
      0 < polarDet (polarAngDeriv segS hms s) (polarAngCurve segS hms s))
    (hang_inj : ∀ s₁ ∈ composedDomain segS 0, ∀ s₂ ∈ composedDomain segS 0,
      ∀ lam : ℝ, 0 < lam → polarAngCurve segS hms s₁ = lam • polarAngCurve segS hms s₂ →
        s₁ = s₂ ∨ (s₁ = 0 ∧ s₂ = composedEnd segS 0) ∨
          (s₁ = composedEnd segS 0 ∧ s₂ = 0)) :
    IsRegularPolarMap segS segT hms := by
  obtain ⟨hstrict, hlb, _⟩ := radFn_bounds_of_deriv_pos segT hmt hsegT hcr hr0 hr1 hrd
  have h0_mem : (0 : ℝ) ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, (origin_lt_composedEnd segT 0 hmt hsegT).le⟩
  refine ⟨?_, ⟨cr * cs, mul_pos hcr hcs, fun st hst ↦ ?_⟩, ?_, ?_⟩
  · rintro ⟨s₁, t₁⟩ hst₁ ⟨s₂, t₂⟩ hst₂ heq
    rw [mem_tpDomain_iff] at hst₁ hst₂
    rw [polarMap_eq_rad_smul_ang segS segT hms hst₁.1,
      polarMap_eq_rad_smul_ang segS segT hms hst₂.1] at heq
    by_cases ht1 : t₁ = 0
    · by_cases ht2 : t₂ = 0
      · exact Or.inl ⟨ht1, ht2⟩
      · have ht2_pos : 0 < t₂ :=
          lt_of_le_of_ne ((mem_composedDomain_iff _ _ _).mp hst₂.2).1 (Ne.symm ht2)
        have hr2_pos : 0 < polarRadFn segT t₂ := by have := hlb t₂ hst₂.2; nlinarith
        have hang2 : polarAngCurve segS hms s₂ ≠ 0 := fun h ↦ by
          have := hcs_lb s₂ hst₂.1; rw [h, norm_zero] at this; linarith
        rw [ht1, hr0, zero_smul] at heq
        exact absurd (smul_eq_zero.mp heq.symm) (by push Not; exact ⟨hr2_pos.ne', hang2⟩)
    · have ht1_pos : 0 < t₁ :=
        lt_of_le_of_ne ((mem_composedDomain_iff _ _ _).mp hst₁.2).1 (Ne.symm ht1)
      have hr1_pos : 0 < polarRadFn segT t₁ := by have := hlb t₁ hst₁.2; nlinarith
      by_cases ht2 : t₂ = 0
      · have hang1 : polarAngCurve segS hms s₁ ≠ 0 := fun h ↦ by
          have := hcs_lb s₁ hst₁.1; rw [h, norm_zero] at this; linarith
        rw [ht2, hr0, zero_smul] at heq
        exact absurd (smul_eq_zero.mp heq) (by push Not; exact ⟨hr1_pos.ne', hang1⟩)
      · have ht2_pos : 0 < t₂ :=
          lt_of_le_of_ne ((mem_composedDomain_iff _ _ _).mp hst₂.2).1 (Ne.symm ht2)
        have hr2_pos : 0 < polarRadFn segT t₂ := by have := hlb t₂ hst₂.2; nlinarith
        obtain ⟨hr_eq, hs_eq⟩ := seam_eq_of_ang_curve_ray hsegS hcs hcs_lb hang_inj
          hst₁.1 hst₂.1 hr1_pos hr2_pos heq
        exact Or.inr ⟨hstrict.injOn hst₁.2 hst₂.2 hr_eq, hs_eq⟩
  · rw [mem_tpDomain_iff] at hst
    have hnonneg : 0 ≤ polarRadFn segT st.2 :=
      le_trans (mul_nonneg hcr.le ((mem_composedDomain_iff _ _ _).mp hst.2).1) (hlb st.2 hst.2)
    rw [polarMap_eq_rad_smul_ang segS segT hms hst.1, norm_smul, Real.norm_of_nonneg hnonneg]
    calc
      cr * cs * st.2 = (cr * st.2) * cs := by ring
      _ ≤ polarRadFn segT st.2 * ‖polarAngCurve segS hms st.1‖ :=
        mul_le_mul (hlb st.2 hst.2) (hcs_lb st.1 hst.1) hcs.le hnonneg
  · intro s hs t ht ht_pos
    rw [polarMapDerivS_eq, polarMapDerivT_eq, polarDet_smul_left, polarDet_smul_right]
    dsimp only
    have hr_pos : 0 < polarRadFn segT t := by have := hlb t ht; nlinarith
    exact mul_ne_zero hr_pos.ne'
      (mul_ne_zero (lt_of_lt_of_le hcr (hrd t ht)).ne' (hdet s hs).ne')
  · intro s hs
    rw [polarMapDerivST_eq, polarMapDerivT_eq, polarDet_smul_left, polarDet_smul_right]
    dsimp only
    exact mul_ne_zero (lt_of_lt_of_le hcr (hrd 0 h0_mem)).ne'
      (mul_ne_zero (lt_of_lt_of_le hcr (hrd 0 h0_mem)).ne' (hdet s hs).ne')

/-- Sufficient radial-monotonicity and angular star-shapedness conditions implying
`IsRegularTopPolarMap segS segT hms`. -/
theorem isRegularTopPolarMap_of_rad_ang {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    {cr cs : ℝ} (hcr : 0 < cr) (hcs : 0 < cs)
    (hr0 : polarRadFn segT 0 = 0) (hr1 : polarRadFn segT (composedEnd segT 0) = 1)
    (hrd : ∀ t ∈ composedDomain segT 0, cr ≤ polarRadDeriv segT t)
    (hcs_lb : ∀ s ∈ composedDomain segS 0, cs ≤ ‖polarAngCurve segS hms s‖)
    (hdet : ∀ s ∈ composedDomain segS 0,
      0 < polarDet (polarAngDeriv segS hms s) (polarAngCurve segS hms s))
    (hang_inj : ∀ s₁ ∈ composedDomain segS 0, ∀ s₂ ∈ composedDomain segS 0,
      ∀ lam : ℝ, 0 < lam → polarAngCurve segS hms s₁ = lam • polarAngCurve segS hms s₂ →
        s₁ = s₂ ∨ (s₁ = 0 ∧ s₂ = composedEnd segS 0) ∨
          (s₁ = composedEnd segS 0 ∧ s₂ = 0)) :
    IsRegularTopPolarMap segS segT hms := by
  obtain ⟨hstrict, _, hub⟩ := radFn_bounds_of_deriv_pos segT hmt hsegT hcr hr0 hr1 hrd
  let T := composedEnd segT 0
  have hT_mem : T ∈ composedDomain segT 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨(origin_lt_composedEnd segT 0 hmt hsegT).le, le_rfl⟩
  refine ⟨?_, ⟨cr * cs, mul_pos hcr hcs, fun st hst ↦ ?_⟩, ?_, ?_⟩
  · rintro ⟨s₁, t₁⟩ hst₁ ⟨s₂, t₂⟩ hst₂ heq
    rw [mem_tpDomain_iff] at hst₁ hst₂
    rw [topPolarMap_eq_one_sub_rad_smul_reflectY_ang segS segT hms hmt hsegT hst₁.1 hst₁.2,
      topPolarMap_eq_one_sub_rad_smul_reflectY_ang segS segT hms hmt hsegT hst₂.1 hst₂.2] at heq
    have heq' := congrArg reflectY heq
    simp only [reflectY_smul, reflectY_reflectY] at heq'
    by_cases ht1 : t₁ = T
    · by_cases ht2 : t₂ = T
      · exact Or.inl ⟨ht1, ht2⟩
      · have ht2_lt : t₂ < T :=
          lt_of_le_of_ne ((mem_composedDomain_iff _ _ _).mp hst₂.2).2 ht2
        have h1r2_pos : 0 < 1 - polarRadFn segT t₂ := by
          have := hub t₂ hst₂.2; have : 0 < T - t₂ := sub_pos.mpr ht2_lt; nlinarith
        have hang2 : polarAngCurve segS hms s₂ ≠ 0 := fun h ↦ by
          have := hcs_lb s₂ hst₂.1; rw [h, norm_zero] at this; linarith
        rw [ht1, hr1, sub_self, zero_smul] at heq'
        exact absurd (smul_eq_zero.mp heq'.symm) (by push Not; exact ⟨h1r2_pos.ne', hang2⟩)
    · have ht1_lt : t₁ < T :=
        lt_of_le_of_ne ((mem_composedDomain_iff _ _ _).mp hst₁.2).2 ht1
      have h1r1_pos : 0 < 1 - polarRadFn segT t₁ := by
        have := hub t₁ hst₁.2; have : 0 < T - t₁ := sub_pos.mpr ht1_lt; nlinarith
      by_cases ht2 : t₂ = T
      · have hang1 : polarAngCurve segS hms s₁ ≠ 0 := fun h ↦ by
          have := hcs_lb s₁ hst₁.1; rw [h, norm_zero] at this; linarith
        rw [ht2, hr1, sub_self, zero_smul] at heq'
        exact absurd (smul_eq_zero.mp heq') (by push Not; exact ⟨h1r1_pos.ne', hang1⟩)
      · have ht2_lt : t₂ < T :=
          lt_of_le_of_ne ((mem_composedDomain_iff _ _ _).mp hst₂.2).2 ht2
        have h1r2_pos : 0 < 1 - polarRadFn segT t₂ := by
          have := hub t₂ hst₂.2; have : 0 < T - t₂ := sub_pos.mpr ht2_lt; nlinarith
        obtain ⟨h1r_eq, hs_eq⟩ := seam_eq_of_ang_curve_ray hsegS hcs hcs_lb hang_inj
          hst₁.1 hst₂.1 h1r1_pos h1r2_pos heq'
        have hr_eq : polarRadFn segT t₁ = polarRadFn segT t₂ := by linarith
        exact Or.inr ⟨hstrict.injOn hst₁.2 hst₂.2 hr_eq, hs_eq⟩
  · rw [mem_tpDomain_iff] at hst
    have hsub_nn : 0 ≤ T - st.2 := sub_nonneg.mpr ((mem_composedDomain_iff _ _ _).mp hst.2).2
    have h1r_nn : 0 ≤ 1 - polarRadFn segT st.2 :=
      le_trans (mul_nonneg hcr.le hsub_nn) (hub st.2 hst.2)
    rw [topPolarMap_eq_one_sub_rad_smul_reflectY_ang segS segT hms hmt hsegT hst.1 hst.2,
      norm_smul, Real.norm_of_nonneg h1r_nn, norm_reflectY]
    calc
      cr * cs * (T - st.2) = (cr * (T - st.2)) * cs := by ring
      _ ≤ (1 - polarRadFn segT st.2) * ‖polarAngCurve segS hms st.1‖ :=
        mul_le_mul (hub st.2 hst.2) (hcs_lb st.1 hst.1) hcs.le h1r_nn
  · intro s hs t ht ht_lt
    rw [topPolarMapDerivS_eq segS segT hms hmt hsegT ht,
      topPolarMapDerivT_eq segS segT hms hmt hsegT ht,
      polarDet_smul_left, polarDet_smul_right, polarDet_reflectY]
    dsimp only
    have h1r_pos : 0 < 1 - polarRadFn segT t := by
      have := hub t ht; have : 0 < T - t := sub_pos.mpr ht_lt; nlinarith
    have hr'_pos : 0 < polarRadDeriv segT t := lt_of_lt_of_le hcr (hrd t ht)
    have hprod : (1 - polarRadFn segT t) * (-polarRadDeriv segT t * -polarDet
        (polarAngDeriv segS hms s) (polarAngCurve segS hms s)) =
        (1 - polarRadFn segT t) * (polarRadDeriv segT t *
          polarDet (polarAngDeriv segS hms s) (polarAngCurve segS hms s)) := by ring
    rw [hprod]
    exact mul_ne_zero h1r_pos.ne' (mul_ne_zero hr'_pos.ne' (hdet s hs).ne')
  · intro s hs
    rw [topPolarMapDerivST_eq segS segT hms hmt hsegT hT_mem,
      topPolarMapDerivT_eq segS segT hms hmt hsegT hT_mem,
      polarDet_smul_left, polarDet_smul_right, polarDet_reflectY]
    dsimp only
    have hr'_pos : 0 < polarRadDeriv segT T := lt_of_lt_of_le hcr (hrd T hT_mem)
    exact mul_ne_zero (neg_ne_zero.mpr hr'_pos.ne')
      (mul_ne_zero (neg_ne_zero.mpr hr'_pos.ne') (neg_ne_zero.mpr (hdet s hs).ne'))

end Papers.arxiv_2012_03229
