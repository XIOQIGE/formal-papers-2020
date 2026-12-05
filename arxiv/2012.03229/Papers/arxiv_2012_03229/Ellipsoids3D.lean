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

public import Papers.arxiv_2012_03229.EllipsoidRegularity

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exact $C^1$ Polar Spline Descriptions of 3D Ellipsoids and Spheres

Formalizes Section 3.4 (`sec:ellipsoid`, `conics_3d.tex:439-710`) and the 3D entries of Table 1
(`tab:conic-sections`, `introduction.tex:50-55`) of `arXiv:2012.03229v2`:

1. **Generic `(4, 4)` double-pole tensor-product factorization & control triangles**: expresses
   `polarDoubleSurfacePullback` through `ellipsoidDoubleE` and `mdbPeriodicBasis4`, evaluates the
   16 tensor-product control points `g(i, j)` for the shared control-point template
   `ellipsoidTemplateCtrlPts`, and proves non-collinearity of both control triangles for exact and
   perturbed surfaces (`eq:conic3-perturb`) whenever `ax ≠ 0` and `ay ≠ 0`.
2. **Bi-degree `(2,2)` exact ellipsoid (`ssec:ellipsoid22`, `ex:ellipsoid_22`)**: `8` rational
   pieces (`[0, 4] × [0, 2]`), `6` DOFs, `72` $C^{-1}$ NURBS DOFs, exact ellipsoid identity
   (`eq:ellipsoid`), $C^1$ polar-chart regularity + 2D pole tangent planes for both exact and
   perturbed surfaces, and sphere `(1, 1, 1)` / ellipsoid `(1, 1/2, 1/3)` examples.
3. **Bi-degree `(2,3)` exact ellipsoid (`ssec:ellipsoid23`, `ex:ellipsoid_23`)**: `4` rational
   pieces (`[0, 4] × [0, 1]`), `6` DOFs, `48` $C^{-1}$ NURBS DOFs, exactness, $C^1$ regularity,
   pole tangent planes, and `(1, 1, 1)` / `(1, 1/2, 1/3)` examples.
4. **Bi-degree `(3,3)` exact ellipsoid (`ssec:ellipsoid33`, `ex:ellipsoid_33`)**: `2` rational
   pieces (`[0, 2] × [0, 1]`), `6` DOFs, `32` $C^{-1}$ NURBS DOFs, exactness, $C^1$ regularity,
   pole tangent planes, and `(1, 1, 1)` / `(1, 1/2, 1/3)` examples.

## Source correspondence (`arXiv:2012.03229v2`)

* Section 3.4 (`conics_3d.tex:439-465`):
  `ellipsoid22CtrlPts`, `ellipsoid23CtrlPts`, `ellipsoid33CtrlPts`, exactness & perturbation
  regularity.
* Section 3.4.1 (`conics_3d.tex:517-600`):
  `isExactEllipsoid_ellipsoid22`, `ellipsoid22_properties`, `ellipsoid22_nurbs_extraction`,
  `ex_ellipsoid_22_sphere`, `ex_ellipsoid_22_ellipsoid`.
* Section 3.4.2 (`conics_3d.tex:602-647`):
  `isExactEllipsoid_ellipsoid23`, `ellipsoid23_properties`, `ellipsoid23_nurbs_extraction`,
  `ex_ellipsoid_23_sphere`, `ex_ellipsoid_23_ellipsoid`.
* Section 3.4.3 (`conics_3d.tex:650-695`):
  `isExactEllipsoid_ellipsoid33`, `ellipsoid33_properties`, `ellipsoid33_nurbs_extraction`,
  `ex_ellipsoid_33_sphere`, `ex_ellipsoid_33_ellipsoid`.

## Formalization Notes

None (see `PolarErrata.lean` for Remark `rmk:polar-local` and `PolarRefinement.lean` for Section
3.3 errata).
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix Set

/-! ### 1. Generic `(4, 4)` Pullback Factorization and Ellipsoid Control-Point Template -/

private lemma sum_euclidean3_coord {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin 3)) (r : Fin 3) :
    (∑ i ∈ s, c i • v i) r = ∑ i ∈ s, c i * v i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (c a • v a + ∑ i ∈ s, c i • v i).ofLp r = _
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact congrArg (c a * v a r + ·) ih

private lemma not_collinear_of_xy_det_ne_zero {p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    ¬ Collinear ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨q, v, hmem⟩ := hcol
  obtain ⟨r₀, hr₀⟩ := hmem p₀ (Set.mem_insert p₀ _)
  obtain ⟨r₁, hr₁⟩ := hmem p₁ (Set.mem_insert_of_mem _ (Set.mem_insert p₁ _))
  obtain ⟨r₂, hr₂⟩ := hmem p₂ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  simp only [vadd_eq_add] at hr₀ hr₁ hr₂
  apply hdet
  rw [hr₀, hr₁, hr₂]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma polarDoubleE_congr {nS nT : ℕ} (hS : nS = 4) (hT : nT = 4)
    (l : Fin (polarDoubleDim nS nT)) (i : Fin nS) (j : Fin nT) :
    polarDoubleE nS nT l (tpPairToFin nS nT (i, j)) =
      ellipsoidDoubleE (finCongr (by rw [polarDoubleDim_def, hS, hT]) l)
        ⟨i.1 + 4 * j.1, by omega⟩ := by
  subst hS hT
  have h := congrArg (fun M : Matrix (Fin 6) (Fin 16) ℝ ↦
      M (finCongr polarDoubleDim_four_four l) ⟨i.1 + 4 * j.1, by omega⟩)
    polarDoubleE_four_four_eq
  have hi' : (finCongr polarDoubleDim_four_four).symm (finCongr polarDoubleDim_four_four l) = l :=
    Equiv.symm_apply_apply _ _
  have hj' : (finCongr (by decide : 4 * 4 = 16)).symm ⟨i.1 + 4 * j.1, by omega⟩ =
      tpPairToFin 4 4 (i, j) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    change i.1 + 4 * j.1 = (tpPairToFin 4 4 (i, j)).1
    rw [tpPairToFin_apply]; dsimp; ring
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hi', hj'] at h
  exact h

/-- Factors `polarDoubleSurfacePullback` on any `(4, 4)` configuration through `ellipsoidDoubleE`
and univariate `mdbSplineBasis` / `mdbPeriodicBasis4`. -/
theorem polarDoubleSurfacePullback_four_four_eq {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hS : etaTotal segS = 4) (hT : mdbDim segT = 4)
    (hd6 : polarDoubleDim (etaTotal segS) (mdbDim segT) = 6)
    (f : Fin 6 → EuclideanSpace ℝ (Fin 3)) (st : ℝ × ℝ) :
    let g : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i j ↦
      ∑ l : Fin 6, ellipsoidDoubleE l ⟨i.1 + 4 * j.1, by omega⟩ • f l
    polarDoubleSurfacePullback segS segT hms (f ∘ Fin.cast hd6) st =
      ∑ j : Fin 4, mdbSplineBasis segT 0 (Fin.cast hT.symm j) st.2 •
        ∑ i : Fin 4, mdbPeriodicBasis4 segS 0 hms hS i st.1 • g i j := by
  intro g
  rw [polarDoubleSurfacePullback_apply]
  have hrw : ∀ l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)),
      polarDoubleBasis segS segT hms l st • (f ∘ Fin.cast hd6) l =
        ∑ p : Fin (etaTotal segS) × Fin (mdbDim segT),
          tpBasis segS segT hms p st •
            (polarDoubleE (etaTotal segS) (mdbDim segT) l
              (tpPairToFin (etaTotal segS) (mdbDim segT) p) •
              f (Fin.cast hd6 l)) := by
    intro l
    rw [polarDoubleBasis_apply, tpBasisExpansion_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_smul, mul_comm]; rfl
  simp_rw [hrw]
  rw [Finset.sum_comm, Fintype.sum_prod_type_right]
  refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 3)) (finCongr hT) _ _ fun j ↦ ?_
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 3)) (finCongr hS) _ _ fun i ↦ ?_
  rw [mdbPeriodicBasis4_apply, Finset.smul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (M := EuclideanSpace ℝ (Fin 3)) (finCongr hd6) _ _ fun l ↦ ?_
  rw [tpBasis_apply, polarDoubleE_congr hS hT l i j]
  have hi_eq : Fin.cast hS.symm (finCongr hS i) = i := by ext; simp
  have hj_eq : Fin.cast hT.symm (finCongr hT j) = j := by ext; simp
  have hl_eq : finCongr (by rw [polarDoubleDim_def, hS, hT]) l = Fin.cast hd6 l := by ext; simp
  have hi2 : i.1 < 4 := by rw [← hS]; exact i.2
  have hj2 : j.1 < 4 := by rw [← hT]; exact j.2
  have hidx_eq : (⟨((finCongr hS i) : ℕ) + 4 * ((finCongr hT j) : ℕ), by
      have := (finCongr hS i).2; have := (finCongr hT j).2; omega⟩ : Fin 16) =
      ⟨i.1 + 4 * j.1, by omega⟩ := by
    ext; simp [finCongr_apply]
  rw [hi_eq, hj_eq, hl_eq, hidx_eq]
  simp only [smul_smul]
  exact congrArg (· • _) (by ring)

/-- Parametric 6-point template covering all three exact ellipsoid control nets:
`(mx, my) = (1, 1)` for `(2,2)`, `(2, 2)` for `(2,3)`, and `(4, 2)` for `(3,3)`. -/
noncomputable def ellipsoidTemplateCtrlPts (mx my ax ay az : ℝ) :
    Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 2 * Real.sqrt 2 * my * ay, az],
    !₂[-(Real.sqrt 6 * mx * ax), -(Real.sqrt 2 * my * ay), az],
    !₂[Real.sqrt 6 * mx * ax, -(Real.sqrt 2 * my * ay), az],
    !₂[-(Real.sqrt 6 * mx * ax), -(Real.sqrt 2 * my * ay), -az],
    !₂[Real.sqrt 6 * mx * ax, -(Real.sqrt 2 * my * ay), -az],
    !₂[0, 2 * Real.sqrt 2 * my * ay, -az]]

/-- Control points for the bi-degree `(2,2)` ellipsoid (`ssec:ellipsoid22`,
`conics_3d.tex:586-592`). -/
noncomputable def ellipsoid22CtrlPts (ax ay az : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 2 * Real.sqrt 2 * ay, az],
    !₂[-(Real.sqrt 6 * ax), -(Real.sqrt 2 * ay), az],
    !₂[Real.sqrt 6 * ax, -(Real.sqrt 2 * ay), az],
    !₂[-(Real.sqrt 6 * ax), -(Real.sqrt 2 * ay), -az],
    !₂[Real.sqrt 6 * ax, -(Real.sqrt 2 * ay), -az],
    !₂[0, 2 * Real.sqrt 2 * ay, -az]]

/-- Control points for the bi-degree `(2,3)` ellipsoid (`ssec:ellipsoid23`,
`conics_3d.tex:632-638`). -/
noncomputable def ellipsoid23CtrlPts (ax ay az : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 4 * Real.sqrt 2 * ay, az],
    !₂[-(2 * Real.sqrt 6 * ax), -(2 * Real.sqrt 2 * ay), az],
    !₂[2 * Real.sqrt 6 * ax, -(2 * Real.sqrt 2 * ay), az],
    !₂[-(2 * Real.sqrt 6 * ax), -(2 * Real.sqrt 2 * ay), -az],
    !₂[2 * Real.sqrt 6 * ax, -(2 * Real.sqrt 2 * ay), -az],
    !₂[0, 4 * Real.sqrt 2 * ay, -az]]

/-- Control points for the bi-degree `(3,3)` ellipsoid (`ssec:ellipsoid33`,
`conics_3d.tex:680-686`). -/
noncomputable def ellipsoid33CtrlPts (ax ay az : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 4 * Real.sqrt 2 * ay, az],
    !₂[-(4 * Real.sqrt 6 * ax), -(2 * Real.sqrt 2 * ay), az],
    !₂[4 * Real.sqrt 6 * ax, -(2 * Real.sqrt 2 * ay), az],
    !₂[-(4 * Real.sqrt 6 * ax), -(2 * Real.sqrt 2 * ay), -az],
    !₂[4 * Real.sqrt 6 * ax, -(2 * Real.sqrt 2 * ay), -az],
    !₂[0, 4 * Real.sqrt 2 * ay, -az]]

private lemma ellipsoid22CtrlPts_eq_template (ax ay az : ℝ) :
    ellipsoid22CtrlPts ax ay az = ellipsoidTemplateCtrlPts 1 1 ax ay az := by
  ext l r; fin_cases l <;> fin_cases r <;>
    simp [ellipsoid22CtrlPts, ellipsoidTemplateCtrlPts]

private lemma ellipsoid23CtrlPts_eq_template (ax ay az : ℝ) :
    ellipsoid23CtrlPts ax ay az = ellipsoidTemplateCtrlPts 2 2 ax ay az := by
  ext l r; fin_cases l <;> fin_cases r <;>
    dsimp [ellipsoid23CtrlPts, ellipsoidTemplateCtrlPts] <;> ring

private lemma ellipsoid33CtrlPts_eq_template (ax ay az : ℝ) :
    ellipsoid33CtrlPts ax ay az = ellipsoidTemplateCtrlPts 4 2 ax ay az := by
  ext l r; fin_cases l <;> fin_cases r <;>
    dsimp [ellipsoid33CtrlPts, ellipsoidTemplateCtrlPts] <;> ring

private lemma ellipsoidTemplateCtrlPts_noncollinear {mx my ax ay az : ℝ}
    (hmx : mx ≠ 0) (hmy : my ≠ 0) (hax : ax ≠ 0) (hay : ay ≠ 0)
    (f : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (hf : f = ellipsoidTemplateCtrlPts mx my ax ay az ∨
      f = perturbedCtrlPts3D (ellipsoidTemplateCtrlPts mx my ax ay az) ax) :
    ¬ Collinear ℝ ({f 0, f 1, f 2} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ Collinear ℝ ({f 3, f 4, f 5} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hxy : ∀ l : Fin 6,
      f l 0 = ellipsoidTemplateCtrlPts mx my ax ay az l 0 ∧
        f l 1 = ellipsoidTemplateCtrlPts mx my ax ay az l 1 := by
    intro l
    rcases hf with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · by_cases hl : l = 2
      · subst hl; simp
      · simp [perturbedCtrlPts3D_of_ne _ _ hl]
  have hsqrt : Real.sqrt 6 * Real.sqrt 2 ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hnz : 6 * (mx * my * ax * ay * (Real.sqrt 6 * Real.sqrt 2)) ≠ 0 :=
    mul_ne_zero (by norm_num)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hmx hmy) hax) hay) hsqrt)
  have hdet1 :
      (ellipsoidTemplateCtrlPts mx my ax ay az 1 0 -
          ellipsoidTemplateCtrlPts mx my ax ay az 0 0) *
        (ellipsoidTemplateCtrlPts mx my ax ay az 2 1 -
          ellipsoidTemplateCtrlPts mx my ax ay az 0 1) -
      (ellipsoidTemplateCtrlPts mx my ax ay az 1 1 -
          ellipsoidTemplateCtrlPts mx my ax ay az 0 1) *
        (ellipsoidTemplateCtrlPts mx my ax ay az 2 0 -
          ellipsoidTemplateCtrlPts mx my ax ay az 0 0) =
      6 * (mx * my * ax * ay * (Real.sqrt 6 * Real.sqrt 2)) := by
    simp [ellipsoidTemplateCtrlPts]; ring
  have hdet2 :
      (ellipsoidTemplateCtrlPts mx my ax ay az 4 0 -
          ellipsoidTemplateCtrlPts mx my ax ay az 3 0) *
        (ellipsoidTemplateCtrlPts mx my ax ay az 5 1 -
          ellipsoidTemplateCtrlPts mx my ax ay az 3 1) -
      (ellipsoidTemplateCtrlPts mx my ax ay az 4 1 -
          ellipsoidTemplateCtrlPts mx my ax ay az 3 1) *
        (ellipsoidTemplateCtrlPts mx my ax ay az 5 0 -
          ellipsoidTemplateCtrlPts mx my ax ay az 3 0) =
      6 * (mx * my * ax * ay * (Real.sqrt 6 * Real.sqrt 2)) := by
    simp [ellipsoidTemplateCtrlPts]; ring
  constructor
  · apply not_collinear_of_xy_det_ne_zero
    rw [(hxy 0).1, (hxy 0).2, (hxy 1).1, (hxy 1).2, (hxy 2).1, (hxy 2).2, hdet1]
    exact hnz
  · apply not_collinear_of_xy_det_ne_zero
    rw [(hxy 3).1, (hxy 3).2, (hxy 4).1, (hxy 4).2, (hxy 5).1, (hxy 5).2, hdet2]
    exact hnz

private lemma ellipsoidTemplate_tpCtrl_eval (mx my ax ay az : ℝ) (i j : Fin 4) :
    (∑ l : Fin 6, ellipsoidDoubleE l ⟨i.1 + 4 * j.1, by omega⟩ •
        ellipsoidTemplateCtrlPts mx my ax ay az l) =
      match j with
      | 0 => !₂[0, 0, az]
      | 1 => !₂[ellipse2CtrlPts (mx * ax) (my * ay) i 0,
                ellipse2CtrlPts (mx * ax) (my * ay) i 1, az]
      | 2 => !₂[ellipse2CtrlPts (mx * ax) (my * ay) i 0,
                ellipse2CtrlPts (mx * ax) (my * ay) i 1, -az]
      | 3 => !₂[0, 0, -az] := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  ext r
  rw [sum_euclidean3_coord, Fin.sum_univ_six]
  simp only [ellipsoidDoubleE_def, ellipsoidBarE_def, ellipsoidEPlus_def, ellipsoidEMinus_def,
    exchangeMat_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_eight]
  fin_cases j <;> fin_cases i <;> fin_cases r <;>
    simp only [ellipsoidTemplateCtrlPts, ellipse2CtrlPts_def,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.ofNat_pos, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceMod, Nat.reduceSub,
      Nat.reduceEqDiff, Nat.one_mod, Nat.one_lt_ofNat, Nat.not_ofNat_le_one, Nat.lt_add_one,
      Nat.succ_eq_add_one, Nat.succ_ne_self, Nat.mod_succ, OfNat.ofNat_ne_zero,
      OfNat.one_ne_ofNat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, cons_val,
      and_false, and_self, and_true, ↓reduceDIte, ↓reduceIte, Std.le_refl,
      lt_self_iff_false, nonpos_iff_eq_zero, one_div, zero_mul, mul_zero,
      add_zero, zero_add, tsub_self, one_mul, mul_one, mul_neg]
  all_goals (
    try rw [hsq6]
    field_simp [hne2]
    ring_nf
    first | done | (rw [hsq3]; ring))

private lemma isExactEllipsoid_of_rad_ang_decomp {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {Ωs Ωt : Set ℝ} {R Z : ℝ → ℝ} {C : ℝ → EuclideanSpace ℝ (Fin 2)} {ax ay az : ℝ}
    (hdec : ∀ st ∈ Ωs ×ˢ Ωt, f st = !₂[R st.2 * C st.1 0, R st.2 * C st.1 1, az * Z st.2])
    (hC : ∀ s ∈ Ωs, (C s 0 / ax) ^ 2 + (C s 1 / ay) ^ 2 = 1)
    (hRZ : ∀ t ∈ Ωt, R t ^ 2 + Z t ^ 2 = 1) (haz : az ≠ 0) :
    IsExactEllipsoid f (Ωs ×ˢ Ωt) ax ay az := by
  rw [isExactEllipsoid_iff]
  rintro ⟨s, t⟩ hst
  rw [hdec (s, t) hst]
  have hs := hC s hst.1
  have ht := hRZ t hst.2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (R t * C s 0 / ax) ^ 2 + (R t * C s 1 / ay) ^ 2 + (az * Z t / az) ^ 2
        = R t ^ 2 * ((C s 0 / ax) ^ 2 + (C s 1 / ay) ^ 2) + Z t ^ 2 := by
          field_simp [haz]
    _ = 1 := by rw [hs, mul_one, ht]

private lemma nurbsSegment_basisFun_eq {s₁ s₂ : NurbsSegment} (hs : s₁ = s₂)
    {d : ℕ} (hd₁ : s₁.dim = d) (hd₂ : s₂.dim = d) (j : Fin d) (x : ℝ) :
    s₁.basisFun (Fin.cast hd₁.symm j) x = s₂.basisFun (Fin.cast hd₂.symm j) x := by
  subst hs; rfl

private lemma ell22_radial_decomp {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    let R := mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 1) t +
      mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 2) t
    let Z := mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 0) t +
      mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 1) t -
      mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 2) t -
      mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 3) t
    R ^ 2 + Z ^ 2 = 1 := by
  intro R Z
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hR_sum : R = ∑ j : Fin 4,
      mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm j) t *
        ![0, 1, 1, 0] j := by
    dsimp [R]; simp [Fin.sum_univ_four]
  have hZ_sum : Z = ∑ j : Fin 4,
      mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm j) t *
        ![1, 1, -1, -1] j := by
    dsimp [Z]; simp [Fin.sum_univ_four]; ring
  have hdim : ∀ q : Fin 2, (ellipsoid22SegT q).dim = 3 := fun q ↦ by
    rw [ellipsoid22SegT_apply, quadEllipseSeg_dim]
  rcases le_total t 1 with ht1 | ht1
  · have ht0 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht1⟩
    have hx : t ∈ Icc (segLeft ellipsoid22SegT 0 0) (segRight ellipsoid22SegT 0 0) := by
      simpa [ellipsoid22_segLeft_val, ellipsoid22_segRight_val] using ht0
    have hR := mdbSplineComb_piece_eval ellipsoid22SegT (by decide) ellipsoid22SegT_isC1
      mdbDim_ellipsoid22SegT totalDim_ellipsoid22SegT extractMat_ellipsoid22SegT
      ![0, 1, 1, 0] 0 hx (hdim 0) ![0, 1, 1] fun j ↦ by
        fin_cases j <;> simp [Fin.sum_univ_four, ellipsoid22ExtractMatT_def]; norm_num
    have hZ := mdbSplineComb_piece_eval ellipsoid22SegT (by decide) ellipsoid22SegT_isC1
      mdbDim_ellipsoid22SegT totalDim_ellipsoid22SegT extractMat_ellipsoid22SegT
      ![1, 1, -1, -1] 0 hx (hdim 0) ![1, 1, 0] fun j ↦ by
        fin_cases j <;> simp [Fin.sum_univ_four, ellipsoid22ExtractMatT_def]
    have harg : t - segLeft ellipsoid22SegT 0 0 + (ellipsoid22SegT 0).a = t := by
      simp [ellipsoid22_segLeft_val, ellipsoid22SegT_apply, quadEllipseSeg_a]
    have hbf (j : Fin 3) :
        (ellipsoid22SegT 0).basisFun (Fin.cast (hdim 0).symm j) t =
          quadEllipseSeg.basisFun (Fin.cast quadEllipseSeg_dim.symm j) t :=
      nurbsSegment_basisFun_eq (ellipsoid22SegT_apply 0) (hdim 0) quadEllipseSeg_dim j t
    rw [← hR_sum] at hR; rw [← hZ_sum] at hZ
    rw [hR, hZ, harg]
    simp_rw [hbf, quadEllipseSeg_basisFun_apply _ ht0, Fin.sum_univ_three]
    have hden : quadEllipseDenom t ≠ 0 := (quadEllipseDenom_pos ht0).ne'
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    field_simp [hden]
    rw [quadEllipseDenom_def]
    trans ((1 - t) ^ 2 + Real.sqrt 2 * t * (1 - t) + t ^ 2) ^ 2 +
        t ^ 2 * (1 - t) ^ 2 * (Real.sqrt 2 ^ 2 - 2)
    · ring
    · rw [hsq2]; ring
  · have ht1' : t ∈ Icc (1 : ℝ) 2 := ⟨ht1, ht.2⟩
    have hx : t ∈ Icc (segLeft ellipsoid22SegT 0 1) (segRight ellipsoid22SegT 0 1) := by
      simpa [ellipsoid22_segLeft_val, ellipsoid22_segRight_val, one_add_one_eq_two] using ht1'
    have hcol : ∀ (j : Fin 3) (hp : cumDim ellipsoid22SegT (1 : Fin 2).1 + j.1 < 6),
        (⟨cumDim ellipsoid22SegT (1 : Fin 2).1 + j.1, hp⟩ : Fin 6) = ⟨3 + j.1, by omega⟩ :=
      fun _ _ ↦ Fin.ext (by have hc := ellipsoid22_cumDim_val 1; dsimp at hc ⊢; rw [hc])
    have hR := mdbSplineComb_piece_eval ellipsoid22SegT (by decide) ellipsoid22SegT_isC1
      mdbDim_ellipsoid22SegT totalDim_ellipsoid22SegT extractMat_ellipsoid22SegT
      ![0, 1, 1, 0] 1 hx (hdim 1) ![1, 1, 0] fun j ↦ by
        rw [hcol j]
        fin_cases j <;> simp [Fin.sum_univ_four, ellipsoid22ExtractMatT_def]; norm_num
    have hZ := mdbSplineComb_piece_eval ellipsoid22SegT (by decide) ellipsoid22SegT_isC1
      mdbDim_ellipsoid22SegT totalDim_ellipsoid22SegT extractMat_ellipsoid22SegT
      ![1, 1, -1, -1] 1 hx (hdim 1) ![0, -1, -1] fun j ↦ by
        rw [hcol j]
        fin_cases j <;> simp [Fin.sum_univ_four, ellipsoid22ExtractMatT_def]
    have harg : t - segLeft ellipsoid22SegT 0 1 + (ellipsoid22SegT 1).a = t - 1 := by
      simp [ellipsoid22_segLeft_val, ellipsoid22SegT_apply, quadEllipseSeg_a]
    set u := t - 1
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht1'.1], by linarith [ht1'.2]⟩
    have hbf (j : Fin 3) :
        (ellipsoid22SegT 1).basisFun (Fin.cast (hdim 1).symm j) u =
          quadEllipseSeg.basisFun (Fin.cast quadEllipseSeg_dim.symm j) u :=
      nurbsSegment_basisFun_eq (ellipsoid22SegT_apply 1) (hdim 1) quadEllipseSeg_dim j u
    rw [← hR_sum] at hR; rw [← hZ_sum] at hZ
    rw [hR, hZ, harg]
    change (∑ j : Fin 3,
        (ellipsoid22SegT 1).basisFun (Fin.cast (hdim 1).symm j) u * ![1, 1, 0] j) ^ 2 +
      (∑ j : Fin 3,
        (ellipsoid22SegT 1).basisFun (Fin.cast (hdim 1).symm j) u * ![0, -1, -1] j) ^ 2 = 1
    simp_rw [hbf, quadEllipseSeg_basisFun_apply _ hu, Fin.sum_univ_three]
    have hden : quadEllipseDenom u ≠ 0 := (quadEllipseDenom_pos hu).ne'
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    field_simp [hden]
    rw [quadEllipseDenom_def]
    trans ((1 - u) ^ 2 + Real.sqrt 2 * u * (1 - u) + u ^ 2) ^ 2 +
        u ^ 2 * (1 - u) ^ 2 * (Real.sqrt 2 ^ 2 - 2)
    · ring
    · rw [hsq2]; ring

private lemma ell3_radial_decomp {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let R := 2 * (mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 1) t +
      mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 2) t)
    let Z := mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 0) t +
      mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 1) t -
      mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 2) t -
      mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 3) t
    R ^ 2 + Z ^ 2 = 1 := by
  intro R Z
  have hR_sum : R = 2 * ∑ j : Fin 4,
      mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm j) t *
        ![0, 1, 1, 0] j := by
    dsimp [R]; simp [Fin.sum_univ_four]
  have hZ_sum : Z = ∑ j : Fin 4,
      mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm j) t *
        ![1, 1, -1, -1] j := by
    dsimp [Z]; simp [Fin.sum_univ_four]; ring
  have hx : t ∈ Icc (segLeft ellipsoid3SegT 0 0) (segRight ellipsoid3SegT 0 0) := by
    simpa [ellipsoid3_segLeft_val, ellipsoid3_segRight_val] using ht
  have hdim : (ellipsoid3SegT 0).dim = 4 := by rw [ellipsoid3SegT_apply, cubicEllipseSeg_dim]
  have hR := mdbSplineComb_piece_eval ellipsoid3SegT (by decide) ellipsoid3SegT_isC1
    mdbDim_ellipsoid3SegT totalDim_ellipsoid3SegT extractMat_ellipsoid3SegT
    ![0, 1, 1, 0] 0 hx hdim ![0, 1, 1, 0] fun j ↦ by
      fin_cases j <;> simp [Matrix.one_apply]
  have hZ := mdbSplineComb_piece_eval ellipsoid3SegT (by decide) ellipsoid3SegT_isC1
    mdbDim_ellipsoid3SegT totalDim_ellipsoid3SegT extractMat_ellipsoid3SegT
    ![1, 1, -1, -1] 0 hx hdim ![1, 1, -1, -1] fun j ↦ by
      fin_cases j <;> simp [Matrix.one_apply]
  have harg : t - segLeft ellipsoid3SegT 0 0 + (ellipsoid3SegT 0).a = t := by
    simp [ellipsoid3_segLeft_val, ellipsoid3SegT_apply, cubicEllipseSeg_a]
  have hbf (j : Fin 4) :
      (ellipsoid3SegT 0).basisFun (Fin.cast hdim.symm j) t =
        (cubicEllipseSeg 1).basisFun (Fin.cast (cubicEllipseSeg_dim 1).symm j) t :=
    nurbsSegment_basisFun_eq (ellipsoid3SegT_apply 0) hdim (cubicEllipseSeg_dim 1) j t
  rw [hR_sum, hR, hZ_sum, hZ, harg]
  simp_rw [hbf]
  have hcb := fun j ↦ cubicEllipseSeg_basisFun_apply zero_lt_one j ht
  simp only [div_one] at hcb
  simp_rw [hcb, Fin.sum_univ_four]
  have hden : cubicEllipseDenom t ≠ 0 := (cubicEllipseDenom_pos t).ne'
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  field_simp [hden]
  rw [cubicEllipseDenom_def]; ring

private lemma ellipsoid_surface_factor_template {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hS : etaTotal segS = 4) (hT : mdbDim segT = 4)
    (hd6 : polarDoubleDim (etaTotal segS) (mdbDim segT) = 6) (hsegS : ∀ i, (segS i).IsC1)
    (mx my ax ay az : ℝ) (st : ℝ × ℝ) (hs : st.1 ∈ composedDomain segS 0) :
    let R := mdbSplineBasis segT 0 (Fin.cast hT.symm 1) st.2 +
      mdbSplineBasis segT 0 (Fin.cast hT.symm 2) st.2
    let Z := mdbSplineBasis segT 0 (Fin.cast hT.symm 0) st.2 +
      mdbSplineBasis segT 0 (Fin.cast hT.symm 1) st.2 -
      mdbSplineBasis segT 0 (Fin.cast hT.symm 2) st.2 -
      mdbSplineBasis segT 0 (Fin.cast hT.symm 3) st.2
    let C := splineCurve2D (mdbPeriodicBasis4 segS 0 hms hS) (ellipse2CtrlPts (mx * ax) (my * ay))
      st.1
    polarDoubleSurfacePullback segS segT hms
      (ellipsoidTemplateCtrlPts mx my ax ay az ∘ Fin.cast hd6) st =
      !₂[R * C 0, R * C 1, az * Z] := by
  intro R Z C
  have hs_pou : ∑ i : Fin 4, mdbPeriodicBasis4 segS 0 hms hS i st.1 = 1 := by
    have hpou := (thm_univariate_dta_compatibility_periodic segS 0 hms hsegS).2.2.2.1 st.1 hs
    rw [← hpou]
    refine Fintype.sum_equiv (M := ℝ) (finCongr hS).symm _ _ fun i ↦ ?_
    rw [mdbPeriodicBasis4_apply]
    have hcast : Fin.cast hS.symm i = (finCongr hS).symm i := by ext; simp
    rw [hcast]
  rw [polarDoubleSurfacePullback_four_four_eq segS segT hms hS hT hd6]
  ext r
  rw [sum_euclidean3_coord, Fin.sum_univ_four]
  simp only [ellipsoidTemplate_tpCtrl_eval]
  have hC0 : C 0 = ∑ i : Fin 4,
      mdbPeriodicBasis4 segS 0 hms hS i st.1 * ellipse2CtrlPts (mx * ax) (my * ay) i 0 := by
    dsimp [C]; rw [splineCurve2D_coord]
  have hC1 : C 1 = ∑ i : Fin 4,
      mdbPeriodicBasis4 segS 0 hms hS i st.1 * ellipse2CtrlPts (mx * ax) (my * ay) i 1 := by
    dsimp [C]; rw [splineCurve2D_coord]
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> tauto
  rcases hr3 with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · simp only [Matrix.cons_val_zero]
    rw [hC0, Fin.sum_univ_four]; dsimp only [R]; ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hC1, Fin.sum_univ_four]; dsimp only [R]; ring
  · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [Z]
    have hsum4 : mdbPeriodicBasis4 segS 0 hms hS 0 st.1 +
        mdbPeriodicBasis4 segS 0 hms hS 1 st.1 +
        mdbPeriodicBasis4 segS 0 hms hS 2 st.1 +
        mdbPeriodicBasis4 segS 0 hms hS 3 st.1 = 1 := by
      simpa only [Fin.sum_univ_four] using hs_pou
    calc
      _ = (mdbSplineBasis segT 0 (Fin.cast hT.symm 0) st.2 +
            mdbSplineBasis segT 0 (Fin.cast hT.symm 1) st.2 -
            mdbSplineBasis segT 0 (Fin.cast hT.symm 2) st.2 -
            mdbSplineBasis segT 0 (Fin.cast hT.symm 3) st.2) * az *
            (mdbPeriodicBasis4 segS 0 hms hS 0 st.1 +
              mdbPeriodicBasis4 segS 0 hms hS 1 st.1 +
              mdbPeriodicBasis4 segS 0 hms hS 2 st.1 +
              mdbPeriodicBasis4 segS 0 hms hS 3 st.1) := by ring
      _ = _ := by rw [hsum4]; ring

private lemma ellipsoid_properties_of_regular {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i : Fin ms, (segS i).IsC1) (hsegT : ∀ j : Fin mt, (segT j).IsC1)
    (hS : etaTotal segS = 4) (hT : mdbDim segT = 4)
    (hd6 : polarDoubleDim (etaTotal segS) (mdbDim segT) = 6)
    (hregBot : IsRegularPolarMap segS segT hms)
    (hregTop : IsRegularTopPolarMap segS segT hms)
    (f0 : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (hnc : ¬ Collinear ℝ ({f0 0, f0 1, f0 2} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ¬ Collinear ℝ ({f0 3, f0 4, f0 5} : Set (EuclideanSpace ℝ (Fin 3)))) :
    let d := polarDoubleDim (etaTotal segS) (mdbDim segT)
    let f : Fin d → EuclideanSpace ℝ (Fin 3) := f0 ∘ Fin.cast hd6
    let Ω := tpDomain segS segT
    let Ωbot := polarImage segS segT hms
    let Ωtop := topPolarImage segS segT hms
    let Sbot := polarDoubleSurfacePushBottom segS segT hms f
    let Stop := polarDoubleSurfacePushTop segS segT hms f
    (∀ l : Fin d, ContDiffOn ℝ 1 (polarDoubleBasis segS segT hms l) Ω) ∧
      (∀ l : Fin d, ContDiffOn ℝ 1 (polarDoublePushBasisBottom segS segT hms l) Ωbot) ∧
      (∀ l : Fin d, ContDiffOn ℝ 1 (polarDoublePushBasisTop segS segT hms l) Ωtop) ∧
      ContDiffOn ℝ 1 Sbot Ωbot ∧
      ContDiffOn ℝ 1 Stop Ωtop ∧
      (let L := fderivWithin ℝ Sbot Ωbot 0
       Function.Injective L ∧ Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
         Sbot 0 ∈ affineSpan ℝ ({f0 0, f0 1, f0 2} : Set (EuclideanSpace ℝ (Fin 3))) ∧
         AffineSubspace.mk' (Sbot 0) (LinearMap.range L.toLinearMap) =
           affineSpan ℝ ({f0 0, f0 1, f0 2} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (let L := fderivWithin ℝ Stop Ωtop 0
       Function.Injective L ∧ Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
         Stop 0 ∈ affineSpan ℝ ({f0 3, f0 4, f0 5} : Set (EuclideanSpace ℝ (Fin 3))) ∧
         AffineSubspace.mk' (Stop 0) (LinearMap.range L.toLinearMap) =
           affineSpan ℝ ({f0 3, f0 4, f0 5} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro d f Ω Ωbot Ωtop Sbot Stop
  have hcol := col_polarDouble_properties_pullback segS segT hms hmt hsegS hsegT
    (by rw [hS]; omega) (by rw [hT]) hregBot hregTop f
  have hf_bot : ({f ⟨0, by dsimp [d]; rw [hd6]; omega⟩,
      f ⟨1, by dsimp [d]; rw [hd6]; omega⟩,
      f ⟨2, by dsimp [d]; rw [hd6]; omega⟩} : Set _) = {f0 0, f0 1, f0 2} := by
    dsimp [f]
  have hf_top : ({f ⟨d - 3, by dsimp [d]; rw [hd6]; omega⟩,
      f ⟨d - 2, by dsimp [d]; rw [hd6]; omega⟩,
      f ⟨d - 1, by dsimp [d]; rw [hd6]; omega⟩} : Set _) = {f0 3, f0 4, f0 5} := by
    have hd6' : d = 6 := hd6
    dsimp [f]
    have h3 : (⟨d - 3, by rw [hd6']; omega⟩ : Fin 6) = 3 := by
      ext; change d - 3 = 3; rw [hd6']
    have h4 : (⟨d - 2, by rw [hd6']; omega⟩ : Fin 6) = 4 := by
      ext; change d - 2 = 4; rw [hd6']
    have h5 : (⟨d - 1, by rw [hd6']; omega⟩ : Fin 6) = 5 := by
      ext; change d - 1 = 5; rw [hd6']
    rw [h3, h4, h5]
  have hnc_bot : ¬ Collinear ℝ ({f ⟨0, by dsimp [d]; rw [hd6]; omega⟩,
      f ⟨1, by dsimp [d]; rw [hd6]; omega⟩,
      f ⟨2, by dsimp [d]; rw [hd6]; omega⟩} : Set _) := by
    rw [hf_bot]; exact hnc.1
  have hnc_top : ¬ Collinear ℝ ({f ⟨d - 3, by dsimp [d]; rw [hd6]; omega⟩,
      f ⟨d - 2, by dsimp [d]; rw [hd6]; omega⟩,
      f ⟨d - 1, by dsimp [d]; rw [hd6]; omega⟩} : Set _) := by
    rw [hf_top]; exact hnc.2
  obtain ⟨hi_b, _, hfin_b, hmem_b, hmk_b⟩ := hcol.2.2.2.2.2.2.2.2.2.1 hnc_bot
  obtain ⟨hi_t, _, hfin_t, hmem_t, hmk_t⟩ := hcol.2.2.2.2.2.2.2.2.2.2 hnc_top
  rw [hf_bot] at hmem_b hmk_b
  rw [hf_top] at hmem_t hmk_t
  exact ⟨hcol.1, hcol.2.2.2.2.2.1, hcol.2.2.2.2.2.2.1, hcol.2.2.2.2.2.2.2.1,
    hcol.2.2.2.2.2.2.2.2.1, ⟨hi_b, hfin_b, hmem_b, hmk_b⟩, ⟨hi_t, hfin_t, hmem_t, hmk_t⟩⟩

/-! ### 2. Bi-Degree `(2,2)` Exact Ellipsoid (`ssec:ellipsoid22`, `ex:ellipsoid_22`) -/

theorem hd6_ellipsoid22 :
    polarDoubleDim (etaTotal ellipse2Seg) (mdbDim ellipsoid22SegT) = 6 := by
  rw [polarDoubleDim_def, etaTotal_ellipse2Seg, mdbDim_ellipsoid22SegT]

theorem hd6_ellipsoid23 :
    polarDoubleDim (etaTotal ellipse2Seg) (mdbDim ellipsoid3SegT) = 6 := by
  rw [polarDoubleDim_def, etaTotal_ellipse2Seg, mdbDim_ellipsoid3SegT]

theorem hd6_ellipsoid33 :
    polarDoubleDim (etaTotal ellipse3Seg) (mdbDim ellipsoid3SegT) = 6 := by
  rw [polarDoubleDim_def, etaTotal_ellipse3Seg, mdbDim_ellipsoid3SegT]

/-- Exact ellipsoid identity (`eq:ellipsoid`) for the bi-degree `(2,2)` polar spline surface on
`tpDomain`, `polarImage`, and `topPolarImage` (`ssec:ellipsoid22`, `conics_3d.tex:517-594`). -/
theorem isExactEllipsoid_ellipsoid22 {ax ay az : ℝ} (hax : ax ≠ 0) (hay : ay ≠ 0) (haz : az ≠ 0) :
    let f := ellipsoid22CtrlPts ax ay az ∘ Fin.cast hd6_ellipsoid22
    IsExactEllipsoid (polarDoubleSurfacePullback ellipse2Seg ellipsoid22SegT (by decide) f)
        (tpDomain ellipse2Seg ellipsoid22SegT) ax ay az ∧
      IsExactEllipsoid (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid22SegT (by decide) f)
        (polarImage ellipse2Seg ellipsoid22SegT (by decide)) ax ay az ∧
      IsExactEllipsoid (polarDoubleSurfacePushTop ellipse2Seg ellipsoid22SegT (by decide) f)
        (topPolarImage ellipse2Seg ellipsoid22SegT (by decide)) ax ay az := by
  intro f
  have hpb : IsExactEllipsoid
      (polarDoubleSurfacePullback ellipse2Seg ellipsoid22SegT (by decide) f)
      (tpDomain ellipse2Seg ellipsoid22SegT) ax ay az := by
    rw [tpDomain_def, composedDomain_ellipse2Seg, composedDomain_ellipsoid22SegT]
    refine isExactEllipsoid_of_rad_ang_decomp (ax := ax) (ay := ay) (az := az)
      (R := fun t ↦
        mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 1) t +
        mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 2) t)
      (Z := fun t ↦
        mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 0) t +
        mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 1) t -
        mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 2) t -
        mdbSplineBasis ellipsoid22SegT 0 (Fin.cast mdbDim_ellipsoid22SegT.symm 3) t)
      (C := ellipse2Curve ax ay) (fun st hst ↦ ?_)
      ((isExactEllipse_iff _ _ _ _).mp (isExactEllipse_ellipse2Curve hax hay))
      (fun _ ht ↦ ell22_radial_decomp ht) haz
    simpa [f, ellipsoid22CtrlPts_eq_template, ellipse2Curve_def] using
      ellipsoid_surface_factor_template ellipse2Seg ellipsoid22SegT (by decide)
        etaTotal_ellipse2Seg mdbDim_ellipsoid22SegT hd6_ellipsoid22 ellipse2Seg_isC1 1 1 ax ay az
        st (by rw [composedDomain_ellipse2Seg]; exact hst.1)
  refine ⟨hpb, ?_, ?_⟩
  · rw [isExactEllipsoid_iff, polarImage_def]
    rintro _ ⟨st, hst, rfl⟩
    rw [polarDoubleSurfacePushBottom_comp_polarMap ellipse2Seg ellipsoid22SegT (by decide)
      (by decide) ellipse2Seg_isC1 ellipsoid22SegT_isC1 (by rw [mdbDim_ellipsoid22SegT])
      isRegularPolarMap_ellipsoid22 f hst]
    exact (isExactEllipsoid_iff _ _ _ _ _).mp hpb st hst
  · rw [isExactEllipsoid_iff, topPolarImage_def]
    rintro _ ⟨st, hst, rfl⟩
    rw [polarDoubleSurfacePushTop_comp_topPolarMap ellipse2Seg ellipsoid22SegT (by decide)
      (by decide) ellipse2Seg_isC1 ellipsoid22SegT_isC1 (by rw [mdbDim_ellipsoid22SegT])
      isRegularTopPolarMap_ellipsoid22 f hst]
    exact (isExactEllipsoid_iff _ _ _ _ _).mp hpb st hst

/-- Full double-pole $C^1$ regularity, basis properties, and 2D pole tangent planes for both the
exact and perturbed (`eq:conic3-perturb`) bi-degree `(2,2)` ellipsoids (`ssec:ellipsoid22`). -/
theorem ellipsoid22_properties {ax ay az : ℝ} (hax : ax ≠ 0) (hay : ay ≠ 0)
    (f0 : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (hf0 : f0 = ellipsoid22CtrlPts ax ay az ∨
      f0 = perturbedCtrlPts3D (ellipsoid22CtrlPts ax ay az) ax) :
    let d := polarDoubleDim (etaTotal ellipse2Seg) (mdbDim ellipsoid22SegT)
    let f : Fin d → EuclideanSpace ℝ (Fin 3) := f0 ∘ Fin.cast hd6_ellipsoid22
    d = 6 ∧
      tpDomain ellipse2Seg ellipsoid22SegT = Icc 0 4 ×ˢ Icc 0 2 ∧
      (∀ l : Fin d, ContDiffOn ℝ 1 (polarDoubleBasis ellipse2Seg ellipsoid22SegT (by decide) l)
        (tpDomain ellipse2Seg ellipsoid22SegT)) ∧
      (∀ l : Fin d, ContDiffOn ℝ 1
        (polarDoublePushBasisBottom ellipse2Seg ellipsoid22SegT (by decide) l)
        (polarImage ellipse2Seg ellipsoid22SegT (by decide))) ∧
      (∀ l : Fin d, ContDiffOn ℝ 1
        (polarDoublePushBasisTop ellipse2Seg ellipsoid22SegT (by decide) l)
        (topPolarImage ellipse2Seg ellipsoid22SegT (by decide))) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid22SegT (by decide) f)
        (polarImage ellipse2Seg ellipsoid22SegT (by decide)) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushTop ellipse2Seg ellipsoid22SegT (by decide) f)
        (topPolarImage ellipse2Seg ellipsoid22SegT (by decide)) ∧
      (let L := fderivWithin ℝ
          (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid22SegT (by decide) f)
          (polarImage ellipse2Seg ellipsoid22SegT (by decide)) 0
       Function.Injective L ∧ Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
         polarDoubleSurfacePushBottom ellipse2Seg ellipsoid22SegT (by decide) f 0 ∈
           affineSpan ℝ ({f0 0, f0 1, f0 2} : Set (EuclideanSpace ℝ (Fin 3))) ∧
         AffineSubspace.mk'
             (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid22SegT (by decide) f 0)
             (LinearMap.range L.toLinearMap) =
           affineSpan ℝ ({f0 0, f0 1, f0 2} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (let L := fderivWithin ℝ
          (polarDoubleSurfacePushTop ellipse2Seg ellipsoid22SegT (by decide) f)
          (topPolarImage ellipse2Seg ellipsoid22SegT (by decide)) 0
       Function.Injective L ∧ Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
         polarDoubleSurfacePushTop ellipse2Seg ellipsoid22SegT (by decide) f 0 ∈
           affineSpan ℝ ({f0 3, f0 4, f0 5} : Set (EuclideanSpace ℝ (Fin 3))) ∧
         AffineSubspace.mk'
             (polarDoubleSurfacePushTop ellipse2Seg ellipsoid22SegT (by decide) f 0)
             (LinearMap.range L.toLinearMap) =
           affineSpan ℝ ({f0 3, f0 4, f0 5} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro d f
  have hf0' : f0 = ellipsoidTemplateCtrlPts 1 1 ax ay az ∨
      f0 = perturbedCtrlPts3D (ellipsoidTemplateCtrlPts 1 1 ax ay az) ax := by
    simpa [ellipsoid22CtrlPts_eq_template] using hf0
  have hnc := ellipsoidTemplateCtrlPts_noncollinear (mx := 1) (my := 1)
    one_ne_zero one_ne_zero hax hay f0 hf0'
  have hp := ellipsoid_properties_of_regular ellipse2Seg ellipsoid22SegT (by decide) (by decide)
    ellipse2Seg_isC1 ellipsoid22SegT_isC1 etaTotal_ellipse2Seg mdbDim_ellipsoid22SegT
    hd6_ellipsoid22 isRegularPolarMap_ellipsoid22 isRegularTopPolarMap_ellipsoid22 f0 hnc
  exact ⟨hd6_ellipsoid22,
    by rw [tpDomain_def, composedDomain_ellipse2Seg, composedDomain_ellipsoid22SegT], hp⟩

/-- Local NURBS extraction identity (`eq:matH-ellipsoid`, `eq:matE-ellipsoid`,
`tab:conic-sections`): expressing the `6` polar splines via `16` intermediate splines and `72`
(`12 × 6`) degree `(2,2)` local tensor-product NURBS basis functions. -/
theorem ellipsoid22_nurbs_extraction
    (l : Fin (polarDoubleDim (etaTotal ellipse2Seg) (mdbDim ellipsoid22SegT))) (st : ℝ × ℝ) :
    totalDim ellipse2Seg * totalDim ellipsoid22SegT = 72 ∧
      polarDoubleBasis ellipse2Seg ellipsoid22SegT (by decide) l st =
        ∑ K : Fin (totalDim ellipse2Seg * totalDim ellipsoid22SegT),
          (polarDoubleE (etaTotal ellipse2Seg) (mdbDim ellipsoid22SegT) *
            tpKroneckerMat (extractMatPer ellipse2Seg (by decide))
              (extractMat ellipsoid22SegT)) l K *
            (piecewiseBasis ellipse2Seg 0
                ((tpPairToFin (totalDim ellipse2Seg) (totalDim ellipsoid22SegT)).symm K).1 st.1 *
              piecewiseBasis ellipsoid22SegT 0
                ((tpPairToFin (totalDim ellipse2Seg) (totalDim ellipsoid22SegT)).symm K).2 st.2) :=
  ⟨by rw [totalDim_ellipse2Seg, totalDim_ellipsoid22SegT],
   polarDoubleBasis_eq_tpExtractMat ellipse2Seg ellipsoid22SegT (by decide) l st⟩

/-- Example `ex:ellipsoid_22` (unit sphere `ax = ay = az = 1`, `conics_3d.tex:595-600`). -/
theorem ex_ellipsoid_22_sphere :
    IsExactEllipsoid (polarDoubleSurfacePullback ellipse2Seg ellipsoid22SegT (by decide)
      (ellipsoid22CtrlPts 1 1 1 ∘ Fin.cast hd6_ellipsoid22)) (Icc 0 4 ×ˢ Icc 0 2) 1 1 1 ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid22SegT (by decide)
        (ellipsoid22CtrlPts 1 1 1 ∘ Fin.cast hd6_ellipsoid22))
        (polarImage ellipse2Seg ellipsoid22SegT (by decide)) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid22SegT (by decide)
        (perturbedCtrlPts3D (ellipsoid22CtrlPts 1 1 1) 1 ∘ Fin.cast hd6_ellipsoid22))
        (polarImage ellipse2Seg ellipsoid22SegT (by decide)) := by
  have h1 := isExactEllipsoid_ellipsoid22 (ax := 1) (ay := 1) (az := 1)
    one_ne_zero one_ne_zero one_ne_zero
  have h2 := ellipsoid22_properties (ax := 1) (ay := 1) (az := 1)
    one_ne_zero one_ne_zero _ (Or.inl rfl)
  have h3 := ellipsoid22_properties (ax := 1) (ay := 1) (az := 1)
    one_ne_zero one_ne_zero _ (Or.inr rfl)
  rw [tpDomain_def, composedDomain_ellipse2Seg, composedDomain_ellipsoid22SegT] at h1
  exact ⟨h1.1, h2.2.2.2.2.2.1, h3.2.2.2.2.2.1⟩

/-- Example `ex:ellipsoid_22` (ellipsoid with axis lengths `(1, 1/2, 1/3)`,
`conics_3d.tex:596-600`). -/
theorem ex_ellipsoid_22_ellipsoid :
    IsExactEllipsoid (polarDoubleSurfacePullback ellipse2Seg ellipsoid22SegT (by decide)
      (ellipsoid22CtrlPts 1 (1 / 2) (1 / 3) ∘ Fin.cast hd6_ellipsoid22))
      (Icc 0 4 ×ˢ Icc 0 2) 1 (1 / 2) (1 / 3) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid22SegT (by decide)
        (ellipsoid22CtrlPts 1 (1 / 2) (1 / 3) ∘ Fin.cast hd6_ellipsoid22))
        (polarImage ellipse2Seg ellipsoid22SegT (by decide)) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid22SegT (by decide)
        (perturbedCtrlPts3D (ellipsoid22CtrlPts 1 (1 / 2) (1 / 3)) 1 ∘ Fin.cast hd6_ellipsoid22))
        (polarImage ellipse2Seg ellipsoid22SegT (by decide)) := by
  have h1 := isExactEllipsoid_ellipsoid22 (ax := 1) (ay := 1 / 2) (az := 1 / 3)
    one_ne_zero (by norm_num) (by norm_num)
  have h2 := ellipsoid22_properties (ax := 1) (ay := 1 / 2) (az := 1 / 3)
    one_ne_zero (by norm_num) _ (Or.inl rfl)
  have h3 := ellipsoid22_properties (ax := 1) (ay := 1 / 2) (az := 1 / 3)
    one_ne_zero (by norm_num) _ (Or.inr rfl)
  rw [tpDomain_def, composedDomain_ellipse2Seg, composedDomain_ellipsoid22SegT] at h1
  exact ⟨h1.1, h2.2.2.2.2.2.1, h3.2.2.2.2.2.1⟩

/-! ### 3. Bi-Degree `(2,3)` Exact Ellipsoid (`ssec:ellipsoid23`, `ex:ellipsoid_23`) -/

/-- Exact ellipsoid identity (`eq:ellipsoid`) for the bi-degree `(2,3)` polar spline surface on
`tpDomain`, `polarImage`, and `topPolarImage` (`ssec:ellipsoid23`, `conics_3d.tex:602-640`). -/
theorem isExactEllipsoid_ellipsoid23 {ax ay az : ℝ} (hax : ax ≠ 0) (hay : ay ≠ 0) (haz : az ≠ 0) :
    let f := ellipsoid23CtrlPts ax ay az ∘ Fin.cast hd6_ellipsoid23
    IsExactEllipsoid (polarDoubleSurfacePullback ellipse2Seg ellipsoid3SegT (by decide) f)
        (tpDomain ellipse2Seg ellipsoid3SegT) ax ay az ∧
      IsExactEllipsoid (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid3SegT (by decide) f)
        (polarImage ellipse2Seg ellipsoid3SegT (by decide)) ax ay az ∧
      IsExactEllipsoid (polarDoubleSurfacePushTop ellipse2Seg ellipsoid3SegT (by decide) f)
        (topPolarImage ellipse2Seg ellipsoid3SegT (by decide)) ax ay az := by
  intro f
  have hpb : IsExactEllipsoid
      (polarDoubleSurfacePullback ellipse2Seg ellipsoid3SegT (by decide) f)
      (tpDomain ellipse2Seg ellipsoid3SegT) ax ay az := by
    rw [tpDomain_def, composedDomain_ellipse2Seg, composedDomain_ellipsoid3SegT]
    refine isExactEllipsoid_of_rad_ang_decomp (ax := ax) (ay := ay) (az := az)
      (R := fun t ↦ 2 *
        (mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 1) t +
         mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 2) t))
      (Z := fun t ↦
        mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 0) t +
        mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 1) t -
        mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 2) t -
        mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 3) t)
      (C := ellipse2Curve ax ay) (fun st hst ↦ ?_)
      ((isExactEllipse_iff _ _ _ _).mp (isExactEllipse_ellipse2Curve hax hay))
      (fun _ ht ↦ ell3_radial_decomp ht) haz
    have hf := ellipsoid_surface_factor_template ellipse2Seg ellipsoid3SegT (by decide)
      etaTotal_ellipse2Seg mdbDim_ellipsoid3SegT hd6_ellipsoid23 ellipse2Seg_isC1 2 2 ax ay az st
      (by rw [composedDomain_ellipse2Seg]; exact hst.1)
    rw [← ellipsoid23CtrlPts_eq_template] at hf
    change polarDoubleSurfacePullback ellipse2Seg ellipsoid3SegT (by decide) f st = _
    rw [hf]
    have hC2 : splineCurve2D (mdbPeriodicBasis4 ellipse2Seg 0 (by decide) etaTotal_ellipse2Seg)
        (ellipse2CtrlPts (2 * ax) (2 * ay)) st.1 = (2 : ℝ) • ellipse2Curve ax ay st.1 := by
      rw [ellipse2Curve_apply, splineCurve2D_apply, splineCurve2D_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpt : ellipse2CtrlPts (2 * ax) (2 * ay) i = (2 : ℝ) • ellipse2CtrlPts ax ay i := by
        ext r; fin_cases i <;> fin_cases r <;> simp [ellipse2CtrlPts_def]
      rw [hpt, smul_smul, smul_smul, mul_comm]
    rw [hC2]
    ext r; fin_cases r <;> simp <;> ring
  refine ⟨hpb, ?_, ?_⟩
  · rw [isExactEllipsoid_iff, polarImage_def]
    rintro _ ⟨st, hst, rfl⟩
    rw [polarDoubleSurfacePushBottom_comp_polarMap ellipse2Seg ellipsoid3SegT (by decide)
      (by decide) ellipse2Seg_isC1 ellipsoid3SegT_isC1 (by rw [mdbDim_ellipsoid3SegT])
      isRegularPolarMap_ellipsoid23 f hst]
    exact (isExactEllipsoid_iff _ _ _ _ _).mp hpb st hst
  · rw [isExactEllipsoid_iff, topPolarImage_def]
    rintro _ ⟨st, hst, rfl⟩
    rw [polarDoubleSurfacePushTop_comp_topPolarMap ellipse2Seg ellipsoid3SegT (by decide)
      (by decide) ellipse2Seg_isC1 ellipsoid3SegT_isC1 (by rw [mdbDim_ellipsoid3SegT])
      isRegularTopPolarMap_ellipsoid23 f hst]
    exact (isExactEllipsoid_iff _ _ _ _ _).mp hpb st hst

/-- Full double-pole $C^1$ regularity, basis properties, and 2D pole tangent planes for both the
exact and perturbed (`eq:conic3-perturb`) bi-degree `(2,3)` ellipsoids (`ssec:ellipsoid23`). -/
theorem ellipsoid23_properties {ax ay az : ℝ} (hax : ax ≠ 0) (hay : ay ≠ 0)
    (f0 : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (hf0 : f0 = ellipsoid23CtrlPts ax ay az ∨
      f0 = perturbedCtrlPts3D (ellipsoid23CtrlPts ax ay az) ax) :
    let d := polarDoubleDim (etaTotal ellipse2Seg) (mdbDim ellipsoid3SegT)
    let f : Fin d → EuclideanSpace ℝ (Fin 3) := f0 ∘ Fin.cast hd6_ellipsoid23
    d = 6 ∧
      tpDomain ellipse2Seg ellipsoid3SegT = Icc 0 4 ×ˢ Icc 0 1 ∧
      (∀ l : Fin d, ContDiffOn ℝ 1 (polarDoubleBasis ellipse2Seg ellipsoid3SegT (by decide) l)
        (tpDomain ellipse2Seg ellipsoid3SegT)) ∧
      (∀ l : Fin d, ContDiffOn ℝ 1
        (polarDoublePushBasisBottom ellipse2Seg ellipsoid3SegT (by decide) l)
        (polarImage ellipse2Seg ellipsoid3SegT (by decide))) ∧
      (∀ l : Fin d, ContDiffOn ℝ 1
        (polarDoublePushBasisTop ellipse2Seg ellipsoid3SegT (by decide) l)
        (topPolarImage ellipse2Seg ellipsoid3SegT (by decide))) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid3SegT (by decide) f)
        (polarImage ellipse2Seg ellipsoid3SegT (by decide)) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushTop ellipse2Seg ellipsoid3SegT (by decide) f)
        (topPolarImage ellipse2Seg ellipsoid3SegT (by decide)) ∧
      (let L := fderivWithin ℝ
          (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid3SegT (by decide) f)
          (polarImage ellipse2Seg ellipsoid3SegT (by decide)) 0
       Function.Injective L ∧ Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
         polarDoubleSurfacePushBottom ellipse2Seg ellipsoid3SegT (by decide) f 0 ∈
           affineSpan ℝ ({f0 0, f0 1, f0 2} : Set (EuclideanSpace ℝ (Fin 3))) ∧
         AffineSubspace.mk'
             (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid3SegT (by decide) f 0)
             (LinearMap.range L.toLinearMap) =
           affineSpan ℝ ({f0 0, f0 1, f0 2} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (let L := fderivWithin ℝ
          (polarDoubleSurfacePushTop ellipse2Seg ellipsoid3SegT (by decide) f)
          (topPolarImage ellipse2Seg ellipsoid3SegT (by decide)) 0
       Function.Injective L ∧ Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
         polarDoubleSurfacePushTop ellipse2Seg ellipsoid3SegT (by decide) f 0 ∈
           affineSpan ℝ ({f0 3, f0 4, f0 5} : Set (EuclideanSpace ℝ (Fin 3))) ∧
         AffineSubspace.mk'
             (polarDoubleSurfacePushTop ellipse2Seg ellipsoid3SegT (by decide) f 0)
             (LinearMap.range L.toLinearMap) =
           affineSpan ℝ ({f0 3, f0 4, f0 5} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro d f
  have hf0' : f0 = ellipsoidTemplateCtrlPts 2 2 ax ay az ∨
      f0 = perturbedCtrlPts3D (ellipsoidTemplateCtrlPts 2 2 ax ay az) ax := by
    simpa [ellipsoid23CtrlPts_eq_template] using hf0
  have hnc := ellipsoidTemplateCtrlPts_noncollinear (mx := 2) (my := 2)
    (by norm_num) (by norm_num) hax hay f0 hf0'
  have hp := ellipsoid_properties_of_regular ellipse2Seg ellipsoid3SegT (by decide) (by decide)
    ellipse2Seg_isC1 ellipsoid3SegT_isC1 etaTotal_ellipse2Seg mdbDim_ellipsoid3SegT
    hd6_ellipsoid23 isRegularPolarMap_ellipsoid23 isRegularTopPolarMap_ellipsoid23 f0 hnc
  exact ⟨hd6_ellipsoid23,
    by rw [tpDomain_def, composedDomain_ellipse2Seg, composedDomain_ellipsoid3SegT], hp⟩

/-- Local NURBS extraction identity (`ssec:ellipsoid23`, `tab:conic-sections`): expressing the `6`
polar splines via `16` intermediate splines and `48` (`12 × 4`) degree `(2,3)` local tensor-product
NURBS basis functions. -/
theorem ellipsoid23_nurbs_extraction
    (l : Fin (polarDoubleDim (etaTotal ellipse2Seg) (mdbDim ellipsoid3SegT))) (st : ℝ × ℝ) :
    totalDim ellipse2Seg * totalDim ellipsoid3SegT = 48 ∧
      polarDoubleBasis ellipse2Seg ellipsoid3SegT (by decide) l st =
        ∑ K : Fin (totalDim ellipse2Seg * totalDim ellipsoid3SegT),
          (polarDoubleE (etaTotal ellipse2Seg) (mdbDim ellipsoid3SegT) *
            tpKroneckerMat (extractMatPer ellipse2Seg (by decide))
              (extractMat ellipsoid3SegT)) l K *
            (piecewiseBasis ellipse2Seg 0
                ((tpPairToFin (totalDim ellipse2Seg) (totalDim ellipsoid3SegT)).symm K).1 st.1 *
              piecewiseBasis ellipsoid3SegT 0
                ((tpPairToFin (totalDim ellipse2Seg) (totalDim ellipsoid3SegT)).symm K).2 st.2) :=
  ⟨by rw [totalDim_ellipse2Seg, totalDim_ellipsoid3SegT],
   polarDoubleBasis_eq_tpExtractMat ellipse2Seg ellipsoid3SegT (by decide) l st⟩

/-- Example `ex:ellipsoid_23` (unit sphere `ax = ay = az = 1`, `conics_3d.tex:642-647`). -/
theorem ex_ellipsoid_23_sphere :
    IsExactEllipsoid (polarDoubleSurfacePullback ellipse2Seg ellipsoid3SegT (by decide)
      (ellipsoid23CtrlPts 1 1 1 ∘ Fin.cast hd6_ellipsoid23)) (Icc 0 4 ×ˢ Icc 0 1) 1 1 1 ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid3SegT (by decide)
        (ellipsoid23CtrlPts 1 1 1 ∘ Fin.cast hd6_ellipsoid23))
        (polarImage ellipse2Seg ellipsoid3SegT (by decide)) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid3SegT (by decide)
        (perturbedCtrlPts3D (ellipsoid23CtrlPts 1 1 1) 1 ∘ Fin.cast hd6_ellipsoid23))
        (polarImage ellipse2Seg ellipsoid3SegT (by decide)) := by
  have h1 := isExactEllipsoid_ellipsoid23 (ax := 1) (ay := 1) (az := 1)
    one_ne_zero one_ne_zero one_ne_zero
  have h2 := ellipsoid23_properties (ax := 1) (ay := 1) (az := 1)
    one_ne_zero one_ne_zero _ (Or.inl rfl)
  have h3 := ellipsoid23_properties (ax := 1) (ay := 1) (az := 1)
    one_ne_zero one_ne_zero _ (Or.inr rfl)
  rw [tpDomain_def, composedDomain_ellipse2Seg, composedDomain_ellipsoid3SegT] at h1
  exact ⟨h1.1, h2.2.2.2.2.2.1, h3.2.2.2.2.2.1⟩

/-- Example `ex:ellipsoid_23` (ellipsoid with axis lengths `(1, 1/2, 1/3)`,
`conics_3d.tex:643-647`). -/
theorem ex_ellipsoid_23_ellipsoid :
    IsExactEllipsoid (polarDoubleSurfacePullback ellipse2Seg ellipsoid3SegT (by decide)
      (ellipsoid23CtrlPts 1 (1 / 2) (1 / 3) ∘ Fin.cast hd6_ellipsoid23))
      (Icc 0 4 ×ˢ Icc 0 1) 1 (1 / 2) (1 / 3) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid3SegT (by decide)
        (ellipsoid23CtrlPts 1 (1 / 2) (1 / 3) ∘ Fin.cast hd6_ellipsoid23))
        (polarImage ellipse2Seg ellipsoid3SegT (by decide)) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse2Seg ellipsoid3SegT (by decide)
        (perturbedCtrlPts3D (ellipsoid23CtrlPts 1 (1 / 2) (1 / 3)) 1 ∘ Fin.cast hd6_ellipsoid23))
        (polarImage ellipse2Seg ellipsoid3SegT (by decide)) := by
  have h1 := isExactEllipsoid_ellipsoid23 (ax := 1) (ay := 1 / 2) (az := 1 / 3)
    one_ne_zero (by norm_num) (by norm_num)
  have h2 := ellipsoid23_properties (ax := 1) (ay := 1 / 2) (az := 1 / 3)
    one_ne_zero (by norm_num) _ (Or.inl rfl)
  have h3 := ellipsoid23_properties (ax := 1) (ay := 1 / 2) (az := 1 / 3)
    one_ne_zero (by norm_num) _ (Or.inr rfl)
  rw [tpDomain_def, composedDomain_ellipse2Seg, composedDomain_ellipsoid3SegT] at h1
  exact ⟨h1.1, h2.2.2.2.2.2.1, h3.2.2.2.2.2.1⟩

/-! ### 4. Bi-Degree `(3,3)` Exact Ellipsoid (`ssec:ellipsoid33`, `ex:ellipsoid_33`) -/

/-- Exact ellipsoid identity (`eq:ellipsoid`) for the bi-degree `(3,3)` polar spline surface on
`tpDomain`, `polarImage`, and `topPolarImage` (`ssec:ellipsoid33`, `conics_3d.tex:650-688`). -/
theorem isExactEllipsoid_ellipsoid33 {ax ay az : ℝ} (hax : ax ≠ 0) (hay : ay ≠ 0) (haz : az ≠ 0) :
    let f := ellipsoid33CtrlPts ax ay az ∘ Fin.cast hd6_ellipsoid33
    IsExactEllipsoid (polarDoubleSurfacePullback ellipse3Seg ellipsoid3SegT (by decide) f)
        (tpDomain ellipse3Seg ellipsoid3SegT) ax ay az ∧
      IsExactEllipsoid (polarDoubleSurfacePushBottom ellipse3Seg ellipsoid3SegT (by decide) f)
        (polarImage ellipse3Seg ellipsoid3SegT (by decide)) ax ay az ∧
      IsExactEllipsoid (polarDoubleSurfacePushTop ellipse3Seg ellipsoid3SegT (by decide) f)
        (topPolarImage ellipse3Seg ellipsoid3SegT (by decide)) ax ay az := by
  intro f
  have hpb : IsExactEllipsoid
      (polarDoubleSurfacePullback ellipse3Seg ellipsoid3SegT (by decide) f)
      (tpDomain ellipse3Seg ellipsoid3SegT) ax ay az := by
    rw [tpDomain_def, composedDomain_ellipse3Seg, composedDomain_ellipsoid3SegT]
    refine isExactEllipsoid_of_rad_ang_decomp (ax := ax) (ay := ay) (az := az)
      (R := fun t ↦ 2 *
        (mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 1) t +
         mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 2) t))
      (Z := fun t ↦
        mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 0) t +
        mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 1) t -
        mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 2) t -
        mdbSplineBasis ellipsoid3SegT 0 (Fin.cast mdbDim_ellipsoid3SegT.symm 3) t)
      (C := ellipse3Curve ax ay) (fun st hst ↦ ?_)
      ((isExactEllipse_iff _ _ _ _).mp (isExactEllipse_ellipse3Curve hax hay))
      (fun _ ht ↦ ell3_radial_decomp ht) haz
    have hf := ellipsoid_surface_factor_template ellipse3Seg ellipsoid3SegT (by decide)
      etaTotal_ellipse3Seg mdbDim_ellipsoid3SegT hd6_ellipsoid33 ellipse3Seg_isC1 4 2 ax ay az st
      (by rw [composedDomain_ellipse3Seg]; exact hst.1)
    rw [← ellipsoid33CtrlPts_eq_template] at hf
    change polarDoubleSurfacePullback ellipse3Seg ellipsoid3SegT (by decide) f st = _
    rw [hf]
    have hC2 : splineCurve2D (mdbPeriodicBasis4 ellipse3Seg 0 (by decide) etaTotal_ellipse3Seg)
        (ellipse2CtrlPts (4 * ax) (2 * ay)) st.1 = (2 : ℝ) • ellipse3Curve ax ay st.1 := by
      rw [ellipse3Curve_apply, splineCurve2D_apply, splineCurve2D_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpt : ellipse2CtrlPts (4 * ax) (2 * ay) i = (2 : ℝ) • ellipse3CtrlPts ax ay i := by
        ext r; fin_cases i <;> fin_cases r <;>
          simp [ellipse2CtrlPts_def, ellipse3CtrlPts_def] <;> ring
      rw [hpt, smul_smul, smul_smul, mul_comm]
    rw [hC2]
    ext r; fin_cases r <;> simp <;> ring
  refine ⟨hpb, ?_, ?_⟩
  · rw [isExactEllipsoid_iff, polarImage_def]
    rintro _ ⟨st, hst, rfl⟩
    rw [polarDoubleSurfacePushBottom_comp_polarMap ellipse3Seg ellipsoid3SegT (by decide)
      (by decide) ellipse3Seg_isC1 ellipsoid3SegT_isC1 (by rw [mdbDim_ellipsoid3SegT])
      isRegularPolarMap_ellipsoid33 f hst]
    exact (isExactEllipsoid_iff _ _ _ _ _).mp hpb st hst
  · rw [isExactEllipsoid_iff, topPolarImage_def]
    rintro _ ⟨st, hst, rfl⟩
    rw [polarDoubleSurfacePushTop_comp_topPolarMap ellipse3Seg ellipsoid3SegT (by decide)
      (by decide) ellipse3Seg_isC1 ellipsoid3SegT_isC1 (by rw [mdbDim_ellipsoid3SegT])
      isRegularTopPolarMap_ellipsoid33 f hst]
    exact (isExactEllipsoid_iff _ _ _ _ _).mp hpb st hst

/-- Full double-pole $C^1$ regularity, basis properties, and 2D pole tangent planes for both the
exact and perturbed (`eq:conic3-perturb`) bi-degree `(3,3)` ellipsoids (`ssec:ellipsoid33`). -/
theorem ellipsoid33_properties {ax ay az : ℝ} (hax : ax ≠ 0) (hay : ay ≠ 0)
    (f0 : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (hf0 : f0 = ellipsoid33CtrlPts ax ay az ∨
      f0 = perturbedCtrlPts3D (ellipsoid33CtrlPts ax ay az) ax) :
    let d := polarDoubleDim (etaTotal ellipse3Seg) (mdbDim ellipsoid3SegT)
    let f : Fin d → EuclideanSpace ℝ (Fin 3) := f0 ∘ Fin.cast hd6_ellipsoid33
    d = 6 ∧
      tpDomain ellipse3Seg ellipsoid3SegT = Icc 0 2 ×ˢ Icc 0 1 ∧
      (∀ l : Fin d, ContDiffOn ℝ 1 (polarDoubleBasis ellipse3Seg ellipsoid3SegT (by decide) l)
        (tpDomain ellipse3Seg ellipsoid3SegT)) ∧
      (∀ l : Fin d, ContDiffOn ℝ 1
        (polarDoublePushBasisBottom ellipse3Seg ellipsoid3SegT (by decide) l)
        (polarImage ellipse3Seg ellipsoid3SegT (by decide))) ∧
      (∀ l : Fin d, ContDiffOn ℝ 1
        (polarDoublePushBasisTop ellipse3Seg ellipsoid3SegT (by decide) l)
        (topPolarImage ellipse3Seg ellipsoid3SegT (by decide))) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse3Seg ellipsoid3SegT (by decide) f)
        (polarImage ellipse3Seg ellipsoid3SegT (by decide)) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushTop ellipse3Seg ellipsoid3SegT (by decide) f)
        (topPolarImage ellipse3Seg ellipsoid3SegT (by decide)) ∧
      (let L := fderivWithin ℝ
          (polarDoubleSurfacePushBottom ellipse3Seg ellipsoid3SegT (by decide) f)
          (polarImage ellipse3Seg ellipsoid3SegT (by decide)) 0
       Function.Injective L ∧ Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
         polarDoubleSurfacePushBottom ellipse3Seg ellipsoid3SegT (by decide) f 0 ∈
           affineSpan ℝ ({f0 0, f0 1, f0 2} : Set (EuclideanSpace ℝ (Fin 3))) ∧
         AffineSubspace.mk'
             (polarDoubleSurfacePushBottom ellipse3Seg ellipsoid3SegT (by decide) f 0)
             (LinearMap.range L.toLinearMap) =
           affineSpan ℝ ({f0 0, f0 1, f0 2} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      (let L := fderivWithin ℝ
          (polarDoubleSurfacePushTop ellipse3Seg ellipsoid3SegT (by decide) f)
          (topPolarImage ellipse3Seg ellipsoid3SegT (by decide)) 0
       Function.Injective L ∧ Module.finrank ℝ (LinearMap.range L.toLinearMap) = 2 ∧
         polarDoubleSurfacePushTop ellipse3Seg ellipsoid3SegT (by decide) f 0 ∈
           affineSpan ℝ ({f0 3, f0 4, f0 5} : Set (EuclideanSpace ℝ (Fin 3))) ∧
         AffineSubspace.mk'
             (polarDoubleSurfacePushTop ellipse3Seg ellipsoid3SegT (by decide) f 0)
             (LinearMap.range L.toLinearMap) =
           affineSpan ℝ ({f0 3, f0 4, f0 5} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro d f
  have hf0' : f0 = ellipsoidTemplateCtrlPts 4 2 ax ay az ∨
      f0 = perturbedCtrlPts3D (ellipsoidTemplateCtrlPts 4 2 ax ay az) ax := by
    simpa [ellipsoid33CtrlPts_eq_template] using hf0
  have hnc := ellipsoidTemplateCtrlPts_noncollinear (mx := 4) (my := 2)
    (by norm_num) (by norm_num) hax hay f0 hf0'
  have hp := ellipsoid_properties_of_regular ellipse3Seg ellipsoid3SegT (by decide) (by decide)
    ellipse3Seg_isC1 ellipsoid3SegT_isC1 etaTotal_ellipse3Seg mdbDim_ellipsoid3SegT
    hd6_ellipsoid33 isRegularPolarMap_ellipsoid33 isRegularTopPolarMap_ellipsoid33 f0 hnc
  exact ⟨hd6_ellipsoid33,
    by rw [tpDomain_def, composedDomain_ellipse3Seg, composedDomain_ellipsoid3SegT], hp⟩

/-- Local NURBS extraction identity (`ssec:ellipsoid33`, `tab:conic-sections`): expressing the `6`
polar splines via `16` intermediate splines and `32` (`8 × 4`) degree `(3,3)` local tensor-product
NURBS basis functions. -/
theorem ellipsoid33_nurbs_extraction
    (l : Fin (polarDoubleDim (etaTotal ellipse3Seg) (mdbDim ellipsoid3SegT))) (st : ℝ × ℝ) :
    totalDim ellipse3Seg * totalDim ellipsoid3SegT = 32 ∧
      polarDoubleBasis ellipse3Seg ellipsoid3SegT (by decide) l st =
        ∑ K : Fin (totalDim ellipse3Seg * totalDim ellipsoid3SegT),
          (polarDoubleE (etaTotal ellipse3Seg) (mdbDim ellipsoid3SegT) *
            tpKroneckerMat (extractMatPer ellipse3Seg (by decide))
              (extractMat ellipsoid3SegT)) l K *
            (piecewiseBasis ellipse3Seg 0
                ((tpPairToFin (totalDim ellipse3Seg) (totalDim ellipsoid3SegT)).symm K).1 st.1 *
              piecewiseBasis ellipsoid3SegT 0
                ((tpPairToFin (totalDim ellipse3Seg) (totalDim ellipsoid3SegT)).symm K).2 st.2) :=
  ⟨by rw [totalDim_ellipse3Seg, totalDim_ellipsoid3SegT],
   polarDoubleBasis_eq_tpExtractMat ellipse3Seg ellipsoid3SegT (by decide) l st⟩

/-- Example `ex:ellipsoid_33` (unit sphere `ax = ay = az = 1`, `conics_3d.tex:690-695`). -/
theorem ex_ellipsoid_33_sphere :
    IsExactEllipsoid (polarDoubleSurfacePullback ellipse3Seg ellipsoid3SegT (by decide)
      (ellipsoid33CtrlPts 1 1 1 ∘ Fin.cast hd6_ellipsoid33)) (Icc 0 2 ×ˢ Icc 0 1) 1 1 1 ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse3Seg ellipsoid3SegT (by decide)
        (ellipsoid33CtrlPts 1 1 1 ∘ Fin.cast hd6_ellipsoid33))
        (polarImage ellipse3Seg ellipsoid3SegT (by decide)) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse3Seg ellipsoid3SegT (by decide)
        (perturbedCtrlPts3D (ellipsoid33CtrlPts 1 1 1) 1 ∘ Fin.cast hd6_ellipsoid33))
        (polarImage ellipse3Seg ellipsoid3SegT (by decide)) := by
  have h1 := isExactEllipsoid_ellipsoid33 (ax := 1) (ay := 1) (az := 1)
    one_ne_zero one_ne_zero one_ne_zero
  have h2 := ellipsoid33_properties (ax := 1) (ay := 1) (az := 1)
    one_ne_zero one_ne_zero _ (Or.inl rfl)
  have h3 := ellipsoid33_properties (ax := 1) (ay := 1) (az := 1)
    one_ne_zero one_ne_zero _ (Or.inr rfl)
  rw [tpDomain_def, composedDomain_ellipse3Seg, composedDomain_ellipsoid3SegT] at h1
  exact ⟨h1.1, h2.2.2.2.2.2.1, h3.2.2.2.2.2.1⟩

/-- Example `ex:ellipsoid_33` (ellipsoid with axis lengths `(1, 1/2, 1/3)`,
`conics_3d.tex:691-695`). -/
theorem ex_ellipsoid_33_ellipsoid :
    IsExactEllipsoid (polarDoubleSurfacePullback ellipse3Seg ellipsoid3SegT (by decide)
      (ellipsoid33CtrlPts 1 (1 / 2) (1 / 3) ∘ Fin.cast hd6_ellipsoid33))
      (Icc 0 2 ×ˢ Icc 0 1) 1 (1 / 2) (1 / 3) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse3Seg ellipsoid3SegT (by decide)
        (ellipsoid33CtrlPts 1 (1 / 2) (1 / 3) ∘ Fin.cast hd6_ellipsoid33))
        (polarImage ellipse3Seg ellipsoid3SegT (by decide)) ∧
      ContDiffOn ℝ 1 (polarDoubleSurfacePushBottom ellipse3Seg ellipsoid3SegT (by decide)
        (perturbedCtrlPts3D (ellipsoid33CtrlPts 1 (1 / 2) (1 / 3)) 1 ∘ Fin.cast hd6_ellipsoid33))
        (polarImage ellipse3Seg ellipsoid3SegT (by decide)) := by
  have h1 := isExactEllipsoid_ellipsoid33 (ax := 1) (ay := 1 / 2) (az := 1 / 3)
    one_ne_zero (by norm_num) (by norm_num)
  have h2 := ellipsoid33_properties (ax := 1) (ay := 1 / 2) (az := 1 / 3)
    one_ne_zero (by norm_num) _ (Or.inl rfl)
  have h3 := ellipsoid33_properties (ax := 1) (ay := 1 / 2) (az := 1 / 3)
    one_ne_zero (by norm_num) _ (Or.inr rfl)
  rw [tpDomain_def, composedDomain_ellipse3Seg, composedDomain_ellipsoid3SegT] at h1
  exact ⟨h1.1, h2.2.2.2.2.2.1, h3.2.2.2.2.2.1⟩

end Papers.arxiv_2012_03229
