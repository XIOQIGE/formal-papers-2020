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

public import Papers.arxiv_2012_03229.MultiSegmentDta

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Rational Multi-Degree B-Splines and Piecewise $C^1$ Gluing

Formalizes the multi-degree spline spaces, extracted bases, and piecewise-$C^1$ join
characterization of Section 2.2 of `arXiv:2012.03229` on top of
`Papers.arxiv-2012.03229.MultiSegmentDta`:

1. **Multi-degree spline spaces and bases (`conics_2d.tex:95-161`)**: `segNurbsSpace`,
   `mdbSplineSpace`, `mdbPeriodicSplineSpace`, `mdbSplineBasis`, and `mdbPeriodicBasis`.
2. **$C^1$ join conditions (`eq:C1-condition`) and piecewise gluing**: `IsC1JoinCoeffs`,
   `IsPeriodicSeamCoeffs`, `piecewiseComb_eq_segment_on_Icc`, `contDiffOn_piecewiseComb_of_join`,
   `piecewiseComb_endpoint_derivWithin`, and column dot-product reductions for `extractInterior`.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 2.2 (`conics_2d.tex:95-161`): `segNurbsSpace`,
  `mdbSplineSpace`, `mdbPeriodicSplineSpace`, `mdbSplineBasis`, `mdbPeriodicBasis`.
* Section 2.2 (`conics_2d.tex:223-240`): `IsC1JoinCoeffs`,
  `IsPeriodicSeamCoeffs`, `contDiffOn_piecewiseComb_of_join`, `piecewiseComb_endpoint_derivWithin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-! ### 1. Multi-Degree Spline Spaces and Extracted Basis Functions -/

/-- Local NURBS space `S[t, w]` on `[s.a, s.b]` (`conics_2d.tex:50-60`). -/
noncomputable def segNurbsSpace (s : NurbsSegment) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | ∃ c : Fin s.dim → ℝ,
    ∀ u ∈ Set.Icc s.a s.b, g u = ∑ j : Fin s.dim, c j * s.basisFun j u}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨c₁ + c₂, fun u hu ↦ ?_⟩
    simp [h₁ u hu, h₂ u hu, add_mul, Finset.sum_add_distrib]
  smul_mem' := by
    rintro a _ ⟨c, hc⟩
    refine ⟨fun j ↦ a * c j, fun u hu ↦ ?_⟩
    simp [hc u hu, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem mem_segNurbsSpace_iff (s : NurbsSegment) (g : ℝ → ℝ) :
    g ∈ segNurbsSpace s ↔ ∃ c : Fin s.dim → ℝ,
      ∀ u ∈ Set.Icc s.a s.b, g u = ∑ j : Fin s.dim, c j * s.basisFun j u := by
  exact Iff.rfl

/-- Multi-degree $C^1$ rational spline space `S[T, W]` on `composedDomain seg origin`
(`conics_2d.tex:96-102`). -/
noncomputable def mdbSplineSpace {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) :
    Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiffOn ℝ 1 f (composedDomain seg origin) ∧
    ∀ i : Fin m, (fun u ↦ f (segPhi seg origin i u)) ∈ segNurbsSpace (seg i)}
  zero_mem' := ⟨contDiffOn_const, fun _ ↦ (segNurbsSpace _).zero_mem⟩
  add_mem' := fun ⟨hf₁, hf₂⟩ ⟨hg₁, hg₂⟩ ↦
    ⟨hf₁.add hg₁, fun i ↦ (segNurbsSpace _).add_mem (hf₂ i) (hg₂ i)⟩
  smul_mem' := fun a _ ⟨hf₁, hf₂⟩ ↦
    ⟨contDiffOn_const.smul hf₁, fun i ↦ (segNurbsSpace _).smul_mem a (hf₂ i)⟩

@[simp, grind =]
theorem mem_mdbSplineSpace_iff {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (f : ℝ → ℝ) :
    f ∈ mdbSplineSpace seg origin ↔
      ContDiffOn ℝ 1 f (composedDomain seg origin) ∧
      ∀ i : Fin m, (fun u ↦ f (segPhi seg origin i u)) ∈ segNurbsSpace (seg i) := by
  exact Iff.rfl

/-- Periodic multi-degree $C^1$ rational spline space `S^{per}[T, W]` on `composedDomain seg origin`
(`conics_2d.tex:104-110`). -/
noncomputable def mdbPeriodicSplineSpace {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | f ∈ mdbSplineSpace seg origin ∧
    f origin = f (composedEnd seg origin) ∧
    derivWithin f (composedDomain seg origin) origin =
      derivWithin f (composedDomain seg origin) (composedEnd seg origin)}
  zero_mem' := ⟨(mdbSplineSpace seg origin).zero_mem, rfl, by simp⟩
  add_mem' := by
    have ho : origin ∈ composedDomain seg origin :=
      (mem_composedDomain_iff seg origin origin).mpr
        ⟨le_rfl, (origin_lt_composedEnd seg origin hm hseg).le⟩
    have he : composedEnd seg origin ∈ composedDomain seg origin :=
      (mem_composedDomain_iff seg origin _).mpr
        ⟨(origin_lt_composedEnd seg origin hm hseg).le, le_rfl⟩
    rintro f g ⟨hf, hf_eq, hf_d⟩ ⟨hg, hg_eq, hg_d⟩
    have hfd : ∀ x ∈ composedDomain seg origin, DifferentiableWithinAt ℝ f
        (composedDomain seg origin) x := fun x hx ↦
      ((mem_mdbSplineSpace_iff seg origin f).mp hf).1.differentiableOn one_ne_zero x hx
    have hgd : ∀ x ∈ composedDomain seg origin, DifferentiableWithinAt ℝ g
        (composedDomain seg origin) x := fun x hx ↦
      ((mem_mdbSplineSpace_iff seg origin g).mp hg).1.differentiableOn one_ne_zero x hx
    refine ⟨(mdbSplineSpace seg origin).add_mem hf hg, by simp [hf_eq, hg_eq], ?_⟩
    rw [derivWithin_add (hfd origin ho) (hgd origin ho),
      derivWithin_add (hfd _ he) (hgd _ he), hf_d, hg_d]
  smul_mem' := by
    have ho : origin ∈ composedDomain seg origin :=
      (mem_composedDomain_iff seg origin origin).mpr
        ⟨le_rfl, (origin_lt_composedEnd seg origin hm hseg).le⟩
    have he : composedEnd seg origin ∈ composedDomain seg origin :=
      (mem_composedDomain_iff seg origin _).mpr
        ⟨(origin_lt_composedEnd seg origin hm hseg).le, le_rfl⟩
    rintro a f ⟨hf, hf_eq, hf_d⟩
    have hfd : ∀ x ∈ composedDomain seg origin, DifferentiableWithinAt ℝ f
        (composedDomain seg origin) x := fun x hx ↦
      ((mem_mdbSplineSpace_iff seg origin f).mp hf).1.differentiableOn one_ne_zero x hx
    refine ⟨(mdbSplineSpace seg origin).smul_mem a hf, by simp [hf_eq], ?_⟩
    rw [derivWithin_const_smul a (hfd origin ho),
      derivWithin_const_smul a (hfd _ he), hf_d]

@[simp, grind =]
theorem mem_mdbPeriodicSplineSpace_iff {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) (f : ℝ → ℝ) :
    f ∈ mdbPeriodicSplineSpace seg origin hm hseg ↔
      f ∈ mdbSplineSpace seg origin ∧
      f origin = f (composedEnd seg origin) ∧
      derivWithin f (composedDomain seg origin) origin =
        derivWithin f (composedDomain seg origin) (composedEnd seg origin) := by
  exact Iff.rfl

/-- Smooth non-periodic multi-degree B-spline basis functions `N = H b` (`eq:mdbExtraction`). -/
noncomputable def mdbSplineBasis {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (i : Fin (mdbDim seg)) (x : ℝ) : ℝ :=
  basisExpansion (extractMat seg) (piecewiseBasis seg origin) i x

theorem mdbSplineBasis_def {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (i : Fin (mdbDim seg)) :
    mdbSplineBasis seg origin i =
      basisExpansion (extractMat seg) (piecewiseBasis seg origin) i := by rfl

@[simp, grind =]
theorem mdbSplineBasis_apply {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (i : Fin (mdbDim seg)) (x : ℝ) :
    mdbSplineBasis seg origin i x =
      ∑ K : Fin (totalDim seg), extractMat seg i K * piecewiseBasis seg origin K x := by
  rw [mdbSplineBasis_def, basisExpansion_apply]

/-- Smooth periodic multi-degree B-spline basis functions `N^{per} = H^{per} b`
(`eq:mdbExtraction`). -/
noncomputable def mdbPeriodicBasis {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (i : Fin (etaTotal seg)) (x : ℝ) : ℝ :=
  basisExpansion (extractMatPer seg hm) (piecewiseBasis seg origin) i x

theorem mdbPeriodicBasis_def {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (i : Fin (etaTotal seg)) :
    mdbPeriodicBasis seg origin hm i =
      basisExpansion (extractMatPer seg hm) (piecewiseBasis seg origin) i := by rfl

@[simp, grind =]
theorem mdbPeriodicBasis_apply {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (i : Fin (etaTotal seg)) (x : ℝ) :
    mdbPeriodicBasis seg origin hm i x =
      ∑ K : Fin (totalDim seg), extractMatPer seg hm i K * piecewiseBasis seg origin K x := by
  rw [mdbPeriodicBasis_def, basisExpansion_apply]

/-! ### 2. Piecewise $C^1$ Gluing and Join Characterization (`eq:C1-condition`) -/

/-- Segmentwise $C^1$ join conditions (`eq:C1-condition`) on global piecewise-NURBS coefficients
`g : Fin (totalDim seg) → ℝ`. -/
def IsC1JoinCoeffs {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1)
    (g : Fin (totalDim seg) → ℝ) : Prop :=
  ∀ i : Fin m, ∀ hi : i.1 + 1 < m,
    let iNext : Fin m := ⟨i.1 + 1, hi⟩
    let d := (seg i).dim
    let f₁ := g (globalCol seg i ⟨d - 2, by have := (hseg i).three_le_dim; omega⟩)
    let f₂ := g (globalCol seg i ⟨d - 1, by have := (hseg i).three_le_dim; omega⟩)
    let f₃ := g (globalCol seg iNext ⟨0, by have := (hseg iNext).three_le_dim; omega⟩)
    let f₄ := g (globalCol seg iNext ⟨1, by have := (hseg iNext).three_le_dim; omega⟩)
    f₂ = f₃ ∧ segAlpha seg i * (f₂ - f₁) = segBeta seg i * (f₄ - f₃)

theorem isC1JoinCoeffs_iff {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1)
    (g : Fin (totalDim seg) → ℝ) :
    IsC1JoinCoeffs seg hseg g ↔
      ∀ i : Fin m, ∀ hi : i.1 + 1 < m,
        let iNext : Fin m := ⟨i.1 + 1, hi⟩
        let d := (seg i).dim
        let f₁ := g (globalCol seg i ⟨d - 2, by have := (hseg i).three_le_dim; omega⟩)
        let f₂ := g (globalCol seg i ⟨d - 1, by have := (hseg i).three_le_dim; omega⟩)
        let f₃ := g (globalCol seg iNext ⟨0, by have := (hseg iNext).three_le_dim; omega⟩)
        let f₄ := g (globalCol seg iNext ⟨1, by have := (hseg iNext).three_le_dim; omega⟩)
        f₂ = f₃ ∧ segAlpha seg i * (f₂ - f₁) = segBeta seg i * (f₄ - f₃) := by
  exact Iff.rfl

/-- Periodic seam $C^1$ condition joining segment `m - 1` back to segment `0`. -/
def IsPeriodicSeamCoeffs {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (g : Fin (totalDim seg) → ℝ) : Prop :=
  let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  let iZero : Fin m := ⟨0, hm⟩
  let dLast := (seg iLast).dim
  let f₁ := g (globalCol seg iLast ⟨dLast - 2, by have := (hseg iLast).three_le_dim; omega⟩)
  let f₂ := g (globalCol seg iLast ⟨dLast - 1, by have := (hseg iLast).three_le_dim; omega⟩)
  let f₃ := g (globalCol seg iZero ⟨0, by have := (hseg iZero).three_le_dim; omega⟩)
  let f₄ := g (globalCol seg iZero ⟨1, by have := (hseg iZero).three_le_dim; omega⟩)
  f₂ = f₃ ∧ segAlpha seg iLast * (f₂ - f₁) = segBetaPer seg hm iLast * (f₄ - f₃)

theorem isPeriodicSeamCoeffs_iff {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (g : Fin (totalDim seg) → ℝ) :
    IsPeriodicSeamCoeffs seg hm hseg g ↔
      let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
      let iZero : Fin m := ⟨0, hm⟩
      let dLast := (seg iLast).dim
      let f₁ := g (globalCol seg iLast ⟨dLast - 2, by have := (hseg iLast).three_le_dim; omega⟩)
      let f₂ := g (globalCol seg iLast ⟨dLast - 1, by have := (hseg iLast).three_le_dim; omega⟩)
      let f₃ := g (globalCol seg iZero ⟨0, by have := (hseg iZero).three_le_dim; omega⟩)
      let f₄ := g (globalCol seg iZero ⟨1, by have := (hseg iZero).three_le_dim; omega⟩)
      f₂ = f₃ ∧ segAlpha seg iLast * (f₂ - f₁) = segBetaPer seg hm iLast * (f₄ - f₃) := by
  exact Iff.rfl

theorem piecewiseComb_eq_segment_on_Icc {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hseg : ∀ i, (seg i).IsC1) {g : Fin (totalDim seg) → ℝ}
    (hg : ∀ i : Fin m, ∀ hi : i.1 + 1 < m,
      g (globalCol seg i ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩) =
      g (globalCol seg ⟨i.1 + 1, hi⟩ ⟨0, by have := (hseg ⟨i.1 + 1, hi⟩).three_le_dim; omega⟩))
    (i : Fin m) {x : ℝ} (hx : x ∈ Set.Icc (segLeft seg origin i) (segRight seg origin i)) :
    (∑ K : Fin (totalDim seg), g K * piecewiseBasis seg origin K x) =
      ∑ j : Fin (seg i).dim,
        g (globalCol seg i j) * (seg i).basisFun j (x - segLeft seg origin i + (seg i).a) := by
  have hm : 0 < m := Fin.pos i
  rcases eq_or_lt_of_le hx.2 with hxr | hxr
  · rw [hxr]
    by_cases hil : i.1 + 1 < m
    · let iNext : Fin m := ⟨i.1 + 1, hil⟩
      have hjoin : segRight seg origin i = segLeft seg origin iNext :=
        segRight_eq_segLeft_succ seg origin hil
      have hmemNext : (segLeft seg origin iNext ≤ segRight seg origin i ∧
          segRight seg origin i < segRight seg origin iNext) ∨
          (iNext.1 + 1 = m ∧ segRight seg origin i = segRight seg origin iNext) := by
        left; exact ⟨hjoin.symm.le, hjoin.symm ▸ segLeft_lt_segRight seg origin hseg iNext⟩
      rw [sum_globalCol, Finset.sum_eq_single iNext _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp_rw [piecewiseBasis_globalCol, ite_eq_left hmemNext]
        have heq_zero : ∑ j : Fin (seg iNext).dim, g (globalCol seg iNext j) *
            (seg iNext).basisFun j (segRight seg origin i - segLeft seg origin iNext +
              (seg iNext).a) =
            g (globalCol seg iNext ⟨0, by have := (hseg iNext).three_le_dim; omega⟩) := by
          have ha : segRight seg origin i - segLeft seg origin iNext + (seg iNext).a =
              (seg iNext).a := by rw [hjoin]; ring
          simp_rw [ha, (hseg iNext).basisFun_left_eq]
          let j0 : Fin (seg iNext).dim := ⟨0, by have := (hseg iNext).three_le_dim; omega⟩
          rw [Finset.sum_eq_single j0]
          · simp [j0]
          · intro j _ hne
            have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
            simp [hj0]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hrhs : ∑ j : Fin (seg i).dim, g (globalCol seg i j) *
            (seg i).basisFun j (segRight seg origin i - segLeft seg origin i + (seg i).a) =
            g (globalCol seg i ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩) := by
          have hb : segRight seg origin i - segLeft seg origin i + (seg i).a = (seg i).b := by
            rw [segRight_def]; ring
          simp_rw [hb, (hseg i).basisFun_right_eq]
          let jL : Fin (seg i).dim := ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩
          rw [Finset.sum_eq_single jL]
          · have hjl : (jL : ℕ) + 1 = (seg i).dim := by
              dsimp [jL]; have := (hseg i).three_le_dim; omega
            rw [ite_eq_left hjl, mul_one]
          · intro j _ hne
            have hjL : (j : ℕ) + 1 ≠ (seg i).dim := fun h ↦
              hne (Fin.ext (by dsimp [jL]; omega))
            simp [hjL]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [heq_zero, hrhs]
        exact (hg i hil).symm
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ ((segLeft seg origin i' ≤ segRight seg origin i ∧
            segRight seg origin i < segRight seg origin i') ∨
            (i'.1 + 1 = m ∧ segRight seg origin i = segRight seg origin i')) := by
          rintro (h | h)
          · rcases lt_trichotomy i' iNext with hlt | heq | hgt
            · have := segLeft_lt_segLeft_of_lt seg origin hseg hlt
              linarith [h.2, hjoin]
            · exact hi' heq
            · have := segLeft_lt_segLeft_of_lt seg origin hseg hgt
              have := segLeft_lt_segRight seg origin hseg iNext
              linarith [h.1, hjoin]
          · have hlast : i' = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
            rw [hlast, segRight_last seg origin hm] at h
            have hle := segRight_le_composedEnd seg origin hseg iNext
            have hlt := segLeft_lt_segRight seg origin hseg iNext
            linarith [h.2, hjoin]
        rw [piecewiseBasis_globalCol, ite_eq_right hnot, mul_zero]
    · have him : i.1 + 1 = m := by omega
      have hmem : (segLeft seg origin i ≤ segRight seg origin i ∧
          segRight seg origin i < segRight seg origin i) ∨
          (i.1 + 1 = m ∧ segRight seg origin i = segRight seg origin i) := Or.inr ⟨him, rfl⟩
      rw [sum_globalCol, Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [piecewiseBasis_globalCol, ite_eq_left hmem]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ ((segLeft seg origin i' ≤ segRight seg origin i ∧
            segRight seg origin i < segRight seg origin i') ∨
            (i'.1 + 1 = m ∧ segRight seg origin i = segRight seg origin i')) := by
          rintro (h | h)
          · have hlt : i' < i := Nat.lt_of_le_of_ne (by omega) fun h0 ↦ hi' (Fin.ext h0)
            have := segLeft_lt_segLeft_of_lt seg origin hseg hlt
            have := segLeft_lt_segRight seg origin hseg i
            linarith [h.2]
          · exact hi' (Fin.ext (by omega))
        rw [piecewiseBasis_globalCol, ite_eq_right hnot, mul_zero]
  · have hmem : (segLeft seg origin i ≤ x ∧ x < segRight seg origin i) ∨
        (i.1 + 1 = m ∧ x = segRight seg origin i) := Or.inl ⟨hx.1, hxr⟩
    rw [sum_globalCol, Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [piecewiseBasis_globalCol, ite_eq_left hmem]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ ((segLeft seg origin i' ≤ x ∧ x < segRight seg origin i') ∨
          (i'.1 + 1 = m ∧ x = segRight seg origin i')) := by
        rintro (h | h)
        · rcases lt_or_gt_of_ne hi' with hlt | hgt
          · linarith [segLeft_lt_segLeft_of_lt seg origin hseg hlt, hx.1, h.2]
          · linarith [segLeft_lt_segLeft_of_lt seg origin hseg hgt, hxr, h.1]
        · have hlast : i' = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
          rw [hlast, segRight_last seg origin hm] at h
          linarith [segRight_le_composedEnd seg origin hseg i, hxr, h.2]
      rw [piecewiseBasis_globalCol, ite_eq_right hnot, mul_zero]

private lemma piecewiseComb_segment_contDiffOn {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hseg : ∀ i, (seg i).IsC1) (g : Fin (totalDim seg) → ℝ) (i : Fin m) :
    ContDiffOn ℝ 1
      (fun x ↦ ∑ j : Fin (seg i).dim,
        g (globalCol seg i j) * (seg i).basisFun j (x - segLeft seg origin i + (seg i).a))
      (Set.Icc (segLeft seg origin i) (segRight seg origin i)) := by
  refine ContDiffOn.sum fun j _ ↦ ContDiffOn.mul contDiffOn_const ?_
  have hphi : ContDiff ℝ 1 (fun x : ℝ ↦ x - segLeft seg origin i + (seg i).a) :=
    (contDiff_id.sub contDiff_const).add contDiff_const
  refine ((hseg i).contDiffOn_basisFun j).comp hphi.contDiffOn fun x hx ↦ ?_
  exact ⟨by linarith [hx.1], by linarith [hx.2, segRight_def seg origin i]⟩

private lemma piecewiseComb_segment_hasDerivWithinAt_left {m : ℕ} (seg : Fin m → NurbsSegment)
    (origin : ℝ) (hseg : ∀ i, (seg i).IsC1) (g : Fin (totalDim seg) → ℝ) (i : Fin m) :
    HasDerivWithinAt
      (fun x ↦ ∑ j : Fin (seg i).dim,
        g (globalCol seg i j) * (seg i).basisFun j (x - segLeft seg origin i + (seg i).a))
      ((seg i).leftDerivCoeff *
        (g (globalCol seg i ⟨1, by have := (hseg i).three_le_dim; omega⟩) -
          g (globalCol seg i ⟨0, by have := (hseg i).three_le_dim; omega⟩)))
      (Set.Icc (segLeft seg origin i) (segRight seg origin i)) (segLeft seg origin i) := by
  let h0 : ℝ → ℝ := fun u ↦ ∑ j : Fin (seg i).dim, (seg i).basisFun j u * g (globalCol seg i j)
  have hd := ((hseg i).linearComb_hasDerivWithinAt_left (fun j ↦ g (globalCol seg i j))).2
  change HasDerivWithinAt h0 _ (Set.Icc (seg i).a (seg i).b) (seg i).a at hd
  let τ : ℝ → ℝ := fun x ↦ x - segLeft seg origin i + (seg i).a
  have hτ : HasDerivWithinAt τ 1 (Set.Icc (segLeft seg origin i) (segRight seg origin i))
      (segLeft seg origin i) :=
    ((hasDerivWithinAt_id _ _).sub_const _).add_const _
  have hτ_val : τ (segLeft seg origin i) = (seg i).a := by dsimp [τ]; ring
  have hcomp : HasDerivWithinAt (h0 ∘ τ)
      (((seg i).leftDerivCoeff *
        (g (globalCol seg i ⟨1, by have := (hseg i).three_le_dim; omega⟩) -
          g (globalCol seg i ⟨0, by have := (hseg i).three_le_dim; omega⟩))) * 1)
      (Set.Icc (segLeft seg origin i) (segRight seg origin i)) (segLeft seg origin i) :=
    (hτ_val ▸ hd).comp (segLeft seg origin i) hτ fun x hx ↦
      ⟨by dsimp [τ]; linarith [hx.1], by dsimp [τ]; linarith [hx.2, segRight_def seg origin i]⟩
  rw [mul_one] at hcomp
  refine hcomp.congr (fun x _ ↦ ?_) ?_
  · dsimp only [Function.comp_apply, h0, τ]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · dsimp only [Function.comp_apply, h0, τ]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma piecewiseComb_segment_hasDerivWithinAt_right {m : ℕ} (seg : Fin m → NurbsSegment)
    (origin : ℝ) (hseg : ∀ i, (seg i).IsC1) (g : Fin (totalDim seg) → ℝ) (i : Fin m) :
    HasDerivWithinAt
      (fun x ↦ ∑ j : Fin (seg i).dim,
        g (globalCol seg i j) * (seg i).basisFun j (x - segLeft seg origin i + (seg i).a))
      ((seg i).rightDerivCoeff *
        (g (globalCol seg i ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩) -
          g (globalCol seg i ⟨(seg i).dim - 2, by have := (hseg i).three_le_dim; omega⟩)))
      (Set.Icc (segLeft seg origin i) (segRight seg origin i)) (segRight seg origin i) := by
  let h0 : ℝ → ℝ := fun u ↦ ∑ j : Fin (seg i).dim, (seg i).basisFun j u * g (globalCol seg i j)
  have hd := ((hseg i).linearComb_hasDerivWithinAt_right (fun j ↦ g (globalCol seg i j))).2
  change HasDerivWithinAt h0 _ (Set.Icc (seg i).a (seg i).b) (seg i).b at hd
  let τ : ℝ → ℝ := fun x ↦ x - segLeft seg origin i + (seg i).a
  have hτ : HasDerivWithinAt τ 1 (Set.Icc (segLeft seg origin i) (segRight seg origin i))
      (segRight seg origin i) :=
    ((hasDerivWithinAt_id _ _).sub_const _).add_const _
  have hτ_val : τ (segRight seg origin i) = (seg i).b := by
    dsimp [τ]; rw [segRight_def]; ring
  have hcomp : HasDerivWithinAt (h0 ∘ τ)
      (((seg i).rightDerivCoeff *
        (g (globalCol seg i ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩) -
          g (globalCol seg i ⟨(seg i).dim - 2, by have := (hseg i).three_le_dim; omega⟩))) * 1)
      (Set.Icc (segLeft seg origin i) (segRight seg origin i)) (segRight seg origin i) :=
    (hτ_val ▸ hd).comp (segRight seg origin i) hτ fun x hx ↦
      ⟨by dsimp [τ]; linarith [hx.1], by dsimp [τ]; linarith [hx.2, segRight_def seg origin i]⟩
  rw [mul_one] at hcomp
  refine hcomp.congr (fun x _ ↦ ?_) ?_
  · dsimp only [Function.comp_apply, h0, τ]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · dsimp only [Function.comp_apply, h0, τ]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Any piecewise-NURBS combination satisfying `IsC1JoinCoeffs` is `ContDiffOn ℝ 1` on
`composedDomain seg origin`. -/
theorem contDiffOn_piecewiseComb_of_join {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) {g : Fin (totalDim seg) → ℝ}
    (hg : IsC1JoinCoeffs seg hseg g) :
    ContDiffOn ℝ 1 (fun x ↦ ∑ K : Fin (totalDim seg), g K * piecewiseBasis seg origin K x)
      (composedDomain seg origin) := by
  let f : ℝ → ℝ := fun x ↦ ∑ K : Fin (totalDim seg), g K * piecewiseBasis seg origin K x
  have hval : ∀ i : Fin m, ∀ hi : i.1 + 1 < m,
      g (globalCol seg i ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩) =
      g (globalCol seg ⟨i.1 + 1, hi⟩ ⟨0, by have := (hseg ⟨i.1 + 1, hi⟩).three_le_dim; omega⟩) :=
    fun i hi ↦ (hg i hi).1
  have hsegCont : ∀ i : Fin m,
      ContDiffOn ℝ 1 f (Set.Icc (segLeft seg origin i) (segRight seg origin i)) := fun i ↦
    (piecewiseComb_segment_contDiffOn seg origin hseg g i).congr fun x hx ↦
      piecewiseComb_eq_segment_on_Icc seg origin hseg hval i hx
  have hprefix : ∀ k : ℕ, (hk : 0 < k) → (hkm : k ≤ m) →
      ContDiffOn ℝ 1 f (Set.Icc origin (segRight seg origin ⟨k - 1, by omega⟩)) := by
    intro k hk hkm
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with hk0 | hkpos
      · have hk' : k = 0 := hk0.symm
        subst hk'
        simpa [segLeft_zero seg origin hm] using hsegCont ⟨0, hkm⟩
      · have hprev := ih hkpos (Nat.le_of_lt hkm)
        let iPrev : Fin m := ⟨k - 1, by omega⟩
        let iCurr : Fin m := ⟨k, hkm⟩
        have hik : iPrev.1 + 1 < m := by dsimp [iPrev]; omega
        have hiCurr_eq : (⟨iPrev.1 + 1, hik⟩ : Fin m) = iCurr :=
          Fin.ext (by dsimp [iPrev, iCurr]; omega)
        have hiCurr' : (⟨k + 1 - 1, by omega⟩ : Fin m) = iCurr := rfl
        have hjoin : segRight seg origin iPrev = segLeft seg origin iCurr := by
          rw [segRight_eq_segLeft_succ seg origin hik, hiCurr_eq]
        have hab : origin < segRight seg origin iPrev :=
          (origin_le_segLeft seg origin hseg iPrev).trans_lt
            (segLeft_lt_segRight seg origin hseg iPrev)
        have hbc : segRight seg origin iPrev < segRight seg origin iCurr := by
          rw [hjoin]; exact segLeft_lt_segRight seg origin hseg iCurr
        have hcurr : ContDiffOn ℝ 1 f (Set.Icc (segRight seg origin iPrev)
            (segRight seg origin ⟨k + 1 - 1, by omega⟩)) := by
          rw [hiCurr', hjoin]; exact hsegCont iCurr
        refine BSpline.contDiffOn_Icc_union_of_derivWithin_eq hab hbc hprev hcurr ?_
        · have hleft_seg : HasDerivWithinAt f
              ((seg iPrev).rightDerivCoeff *
                (g (globalCol seg iPrev ⟨(seg iPrev).dim - 1,
                    by have := (hseg iPrev).three_le_dim; omega⟩) -
                  g (globalCol seg iPrev ⟨(seg iPrev).dim - 2,
                    by have := (hseg iPrev).three_le_dim; omega⟩)))
              (Set.Icc (segLeft seg origin iPrev) (segRight seg origin iPrev))
              (segRight seg origin iPrev) :=
            (piecewiseComb_segment_hasDerivWithinAt_right seg origin hseg g iPrev).congr
              (fun x hx ↦ piecewiseComb_eq_segment_on_Icc seg origin hseg hval iPrev hx)
              (piecewiseComb_eq_segment_on_Icc seg origin hseg hval iPrev
                ⟨(segLeft_lt_segRight seg origin hseg iPrev).le, le_rfl⟩)
          have hlt_prev : segLeft seg origin iPrev < segRight seg origin iPrev :=
            segLeft_lt_segRight seg origin hseg iPrev
          have hnhdL : Set.Icc (segLeft seg origin iPrev) (segRight seg origin iPrev) ∈
              nhdsWithin (segRight seg origin iPrev)
                (Set.Icc origin (segRight seg origin iPrev)) := by
            filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioi_mem_nhds hlt_prev)] with y hy1 hy2
            exact ⟨hy2.le, hy1.2⟩
          have hleft_pre : HasDerivWithinAt f _
              (Set.Icc origin (segRight seg origin iPrev)) (segRight seg origin iPrev) :=
            hleft_seg.mono_of_mem_nhdsWithin hnhdL
          have hright_seg : HasDerivWithinAt f
              ((seg iCurr).leftDerivCoeff *
                (g (globalCol seg iCurr ⟨1, by have := (hseg iCurr).three_le_dim; omega⟩) -
                  g (globalCol seg iCurr ⟨0, by have := (hseg iCurr).three_le_dim; omega⟩)))
              (Set.Icc (segRight seg origin iPrev) (segRight seg origin ⟨k + 1 - 1, by omega⟩))
              (segRight seg origin iPrev) := by
            rw [hiCurr', hjoin]
            exact (piecewiseComb_segment_hasDerivWithinAt_left seg origin hseg g iCurr).congr
              (fun x hx ↦ piecewiseComb_eq_segment_on_Icc seg origin hseg hval iCurr hx)
              (piecewiseComb_eq_segment_on_Icc seg origin hseg hval iCurr
                ⟨le_rfl, (segLeft_lt_segRight seg origin hseg iCurr).le⟩)
          have hbc' : segRight seg origin iPrev <
              segRight seg origin ⟨k + 1 - 1, by omega⟩ := by rwa [hiCurr']
          rw [hleft_pre.derivWithin (uniqueDiffOn_Icc hab _ ⟨hab.le, le_rfl⟩),
            hright_seg.derivWithin (uniqueDiffOn_Icc hbc' _ ⟨le_rfl, hbc'.le⟩)]
          have hcond := (hg iPrev hik).2
          have hα : segAlpha seg iPrev = (seg iPrev).rightDerivCoeff := segAlpha_def _ _
          have hβ : segBeta seg iPrev = (seg iCurr).leftDerivCoeff := by
            rw [segBeta_def, dite_eq_left hik, hiCurr_eq]
          rw [hα, hβ] at hcond
          have hiCurr_val : (⟨iPrev.1 + 1, hik⟩ : Fin m).1 = iCurr.1 := congrArg Fin.val hiCurr_eq
          have hc0 : globalCol seg ⟨iPrev.1 + 1, hik⟩
              ⟨0, by have := (hseg ⟨iPrev.1 + 1, hik⟩).three_le_dim; omega⟩ =
              globalCol seg iCurr ⟨0, by have := (hseg iCurr).three_le_dim; omega⟩ :=
            Fin.ext (by rw [globalCol_val, globalCol_val, hiCurr_val])
          have hc1 : globalCol seg ⟨iPrev.1 + 1, hik⟩
              ⟨1, by have := (hseg ⟨iPrev.1 + 1, hik⟩).three_le_dim; omega⟩ =
              globalCol seg iCurr ⟨1, by have := (hseg iCurr).three_le_dim; omega⟩ :=
            Fin.ext (by rw [globalCol_val, globalCol_val, hiCurr_val])
          rwa [hc0, hc1] at hcond
  have hm_last : (⟨m - 1, by omega⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := rfl
  have hres := hprefix m hm le_rfl
  rwa [hm_last, segRight_last seg origin hm, ← composedDomain_def] at hres

/-- Endpoint `derivWithin` values of a piecewise-NURBS function satisfying `IsC1JoinCoeffs`. -/
theorem piecewiseComb_endpoint_derivWithin {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) {g : Fin (totalDim seg) → ℝ}
    (hg : IsC1JoinCoeffs seg hseg g) :
    let f : ℝ → ℝ := fun x ↦ ∑ K : Fin (totalDim seg), g K * piecewiseBasis seg origin K x
    let i₀ : Fin m := ⟨0, hm⟩
    let iL : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    f origin = g (globalCol seg i₀ ⟨0, by have := (hseg i₀).three_le_dim; omega⟩) ∧
      f (composedEnd seg origin) =
        g (globalCol seg iL ⟨(seg iL).dim - 1, by have := (hseg iL).three_le_dim; omega⟩) ∧
      derivWithin f (composedDomain seg origin) origin =
        (seg i₀).leftDerivCoeff *
          (g (globalCol seg i₀ ⟨1, by have := (hseg i₀).three_le_dim; omega⟩) -
            g (globalCol seg i₀ ⟨0, by have := (hseg i₀).three_le_dim; omega⟩)) ∧
      derivWithin f (composedDomain seg origin) (composedEnd seg origin) =
        (seg iL).rightDerivCoeff *
          (g (globalCol seg iL ⟨(seg iL).dim - 1, by have := (hseg iL).three_le_dim; omega⟩) -
            g (globalCol seg iL ⟨(seg iL).dim - 2, by have := (hseg iL).three_le_dim; omega⟩)) := by
  intro f i₀ iL
  have hval : ∀ i : Fin m, ∀ hi : i.1 + 1 < m,
      g (globalCol seg i ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩) =
      g (globalCol seg ⟨i.1 + 1, hi⟩ ⟨0, by have := (hseg ⟨i.1 + 1, hi⟩).three_le_dim; omega⟩) :=
    fun i hi ↦ (hg i hi).1
  have h0_mem : origin ∈ Set.Icc (segLeft seg origin i₀) (segRight seg origin i₀) :=
    ⟨(segLeft_zero seg origin hm).le, by
      have h0 := segLeft_zero seg origin hm
      have hlt := segLeft_lt_segRight seg origin hseg i₀
      linarith⟩
  have hL_mem : composedEnd seg origin ∈
      Set.Icc (segLeft seg origin iL) (segRight seg origin iL) :=
    ⟨by
      have hL := segRight_last seg origin hm
      have hlt := segLeft_lt_segRight seg origin hseg iL
      linarith,
      (segRight_last seg origin hm).symm.le⟩
  have hf0 : f origin = g (globalCol seg i₀ ⟨0, by have := (hseg i₀).three_le_dim; omega⟩) := by
    rw [show f origin = _ from piecewiseComb_eq_segment_on_Icc seg origin hseg hval i₀ h0_mem]
    have hloc := ((hseg i₀).linearComb_hasDerivWithinAt_left (fun j ↦ g (globalCol seg i₀ j))).1
    have hphi0 : origin - segLeft seg origin i₀ + (seg i₀).a = (seg i₀).a := by
      rw [segLeft_zero seg origin hm]; ring
    rw [hphi0]
    simpa only [smul_eq_mul, mul_comm] using hloc
  have hfL : f (composedEnd seg origin) =
      g (globalCol seg iL ⟨(seg iL).dim - 1, by have := (hseg iL).three_le_dim; omega⟩) := by
    rw [show f (composedEnd seg origin) = _ from
      piecewiseComb_eq_segment_on_Icc seg origin hseg hval iL hL_mem]
    have hloc := ((hseg iL).linearComb_hasDerivWithinAt_right (fun j ↦ g (globalCol seg iL j))).1
    have hphiL : composedEnd seg origin - segLeft seg origin iL + (seg iL).a = (seg iL).b := by
      rw [← segRight_last seg origin hm, segRight_def]; ring
    rw [hphiL]
    simpa only [smul_eq_mul, mul_comm] using hloc
  have hd0 : derivWithin f (composedDomain seg origin) origin =
      (seg i₀).leftDerivCoeff *
        (g (globalCol seg i₀ ⟨1, by have := (hseg i₀).three_le_dim; omega⟩) -
          g (globalCol seg i₀ ⟨0, by have := (hseg i₀).three_le_dim; omega⟩)) := by
    have hd_seg : HasDerivWithinAt f
        ((seg i₀).leftDerivCoeff *
          (g (globalCol seg i₀ ⟨1, by have := (hseg i₀).three_le_dim; omega⟩) -
            g (globalCol seg i₀ ⟨0, by have := (hseg i₀).three_le_dim; omega⟩)))
        (Set.Icc origin (segRight seg origin i₀)) origin := by
      have hc := (piecewiseComb_segment_hasDerivWithinAt_left seg origin hseg g i₀).congr
        (fun x hx ↦ piecewiseComb_eq_segment_on_Icc seg origin hseg hval i₀ hx)
        (piecewiseComb_eq_segment_on_Icc seg origin hseg hval i₀
          ⟨le_rfl, (segLeft_lt_segRight seg origin hseg i₀).le⟩)
      rwa [segLeft_zero seg origin hm] at hc
    have hlt0 : origin < segRight seg origin i₀ :=
      (origin_le_segLeft seg origin hseg i₀).trans_lt (segLeft_lt_segRight seg origin hseg i₀)
    have hnhd : Set.Icc origin (segRight seg origin i₀) ∈
        nhdsWithin origin (composedDomain seg origin) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt0)] with y hy1 hy2
      exact ⟨((mem_composedDomain_iff seg origin y).mp hy1).1, hy2.le⟩
    have hd_dom : HasDerivWithinAt f
        ((seg i₀).leftDerivCoeff *
          (g (globalCol seg i₀ ⟨1, by have := (hseg i₀).three_le_dim; omega⟩) -
            g (globalCol seg i₀ ⟨0, by have := (hseg i₀).three_le_dim; omega⟩)))
        (composedDomain seg origin) origin :=
      hd_seg.mono_of_mem_nhdsWithin hnhd
    have hu : UniqueDiffWithinAt ℝ (composedDomain seg origin) origin := by
      rw [composedDomain_def]
      exact uniqueDiffOn_Icc (origin_lt_composedEnd seg origin hm hseg) _
        ⟨le_rfl, (origin_lt_composedEnd seg origin hm hseg).le⟩
    exact hd_dom.derivWithin hu
  have hdL : derivWithin f (composedDomain seg origin) (composedEnd seg origin) =
      (seg iL).rightDerivCoeff *
        (g (globalCol seg iL ⟨(seg iL).dim - 1, by have := (hseg iL).three_le_dim; omega⟩) -
          g (globalCol seg iL ⟨(seg iL).dim - 2, by have := (hseg iL).three_le_dim; omega⟩)) := by
    have hd_seg : HasDerivWithinAt f
        ((seg iL).rightDerivCoeff *
          (g (globalCol seg iL ⟨(seg iL).dim - 1, by have := (hseg iL).three_le_dim; omega⟩) -
            g (globalCol seg iL ⟨(seg iL).dim - 2, by have := (hseg iL).three_le_dim; omega⟩)))
        (Set.Icc (segLeft seg origin iL) (composedEnd seg origin)) (composedEnd seg origin) := by
      have hc := (piecewiseComb_segment_hasDerivWithinAt_right seg origin hseg g iL).congr
        (fun x hx ↦ piecewiseComb_eq_segment_on_Icc seg origin hseg hval iL hx)
        (piecewiseComb_eq_segment_on_Icc seg origin hseg hval iL
          ⟨(segLeft_lt_segRight seg origin hseg iL).le, le_rfl⟩)
      rwa [segRight_last seg origin hm] at hc
    have hltL : segLeft seg origin iL < composedEnd seg origin :=
      (segLeft_lt_segRight seg origin hseg iL).trans_le (segRight_le_composedEnd seg origin hseg iL)
    have hnhd : Set.Icc (segLeft seg origin iL) (composedEnd seg origin) ∈
        nhdsWithin (composedEnd seg origin) (composedDomain seg origin) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hltL)] with y hy1 hy2
      exact ⟨hy2.le, ((mem_composedDomain_iff seg origin y).mp hy1).2⟩
    have hd_dom : HasDerivWithinAt f
        ((seg iL).rightDerivCoeff *
          (g (globalCol seg iL ⟨(seg iL).dim - 1, by have := (hseg iL).three_le_dim; omega⟩) -
            g (globalCol seg iL ⟨(seg iL).dim - 2, by have := (hseg iL).three_le_dim; omega⟩)))
        (composedDomain seg origin) (composedEnd seg origin) :=
      hd_seg.mono_of_mem_nhdsWithin hnhd
    have hu : UniqueDiffWithinAt ℝ (composedDomain seg origin) (composedEnd seg origin) := by
      rw [composedDomain_def]
      exact uniqueDiffOn_Icc (origin_lt_composedEnd seg origin hm hseg) _
        ⟨(origin_lt_composedEnd seg origin hm hseg).le, le_rfl⟩
    exact hd_dom.derivWithin hu
  exact ⟨hf0, hfL, hd0, hdL⟩

theorem extractInterior_col_dot_interior {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) (v : Fin (etaTotal seg) → ℝ) (i : Fin m)
    (j : Fin ((seg i).dim - 2)) (c : Fin (totalDim seg - 2))
    (hc : c.1 = cumDim seg i.1 + j.1) :
    ∑ r : Fin (etaTotal seg), extractInterior seg r c * v r =
      v ⟨eta seg i.1 + j.1, by
        have h1 := eta_le_etaTotal seg (i.1 + 1); rw [eta_succ] at h1; omega⟩ := by
  simp_rw [extractInterior_col_interior seg hseg _ i j c hc]
  have hlt : eta seg i.1 + j.1 < etaTotal seg := by
    have h1 := eta_le_etaTotal seg (i.1 + 1); rw [eta_succ] at h1; omega
  let r0 : Fin (etaTotal seg) := ⟨eta seg i.1 + j.1, hlt⟩
  rw [Finset.sum_eq_single r0]
  · simp [r0]
  · intro r _ hne
    have hne' : r.1 ≠ eta seg i.1 + j.1 := fun h ↦ hne (Fin.ext (by simpa [r0] using h))
    rw [ite_eq_right hne', zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem extractInterior_col_dot_join {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) (v : Fin (etaTotal seg) → ℝ) {l : Fin m} (hl : l.1 + 1 < m)
    (c : Fin (totalDim seg - 2))
    (hc : c.1 + 1 = cumDim seg (l.1 + 1) - 1 ∨ c.1 + 1 = cumDim seg (l.1 + 1)) :
    ∑ r : Fin (etaTotal seg), extractInterior seg r c * v r =
      (segAlpha seg l / (segAlpha seg l + segBeta seg l)) *
          v ⟨eta seg (l.1 + 1) - 1, by
            have := (eta_lt_etaTotal_of_lt seg hseg hl).2; omega⟩ +
        (segBeta seg l / (segAlpha seg l + segBeta seg l)) *
          v ⟨eta seg (l.1 + 1), (eta_lt_etaTotal_of_lt seg hseg hl).2⟩ := by
  simp_rw [extractInterior_col_join seg hseg _ hl c hc]
  obtain ⟨h0, hlt⟩ := eta_lt_etaTotal_of_lt seg hseg hl
  let r1 : Fin (etaTotal seg) := ⟨eta seg (l.1 + 1) - 1, by omega⟩
  let r2 : Fin (etaTotal seg) := ⟨eta seg (l.1 + 1), hlt⟩
  have hr12 : r1 ≠ r2 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [r1, r2] at hv; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r2⟩)]
  have hzero : ∑ r ∈ (Finset.univ.erase r1).erase r2,
      (if r.1 + 1 = eta seg (l.1 + 1) then segAlpha seg l / (segAlpha seg l + segBeta seg l)
      else if r.1 = eta seg (l.1 + 1) then segBeta seg l / (segAlpha seg l + segBeta seg l)
      else 0) * v r = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hne2 := (Finset.mem_erase.mp hr).1
    have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have h1' : r.1 + 1 ≠ eta seg (l.1 + 1) := fun h ↦ hne1 (Fin.ext (by dsimp [r1]; omega))
    have h2' : r.1 ≠ eta seg (l.1 + 1) := fun h ↦ hne2 (Fin.ext (by dsimp [r2]; exact h))
    rw [ite_eq_right h1', ite_eq_right h2', zero_mul]
  rw [hzero, add_zero]
  have hr1v : r1.1 + 1 = eta seg (l.1 + 1) := by dsimp [r1]; omega
  have hr2v1 : r2.1 + 1 ≠ eta seg (l.1 + 1) := by dsimp [r2]; omega
  have hr2v2 : r2.1 = eta seg (l.1 + 1) := by dsimp [r2]
  rw [ite_eq_left hr1v, ite_eq_right hr2v1, ite_eq_left hr2v2]

theorem basisExpansion_eq_sum_transpose {d m : ℕ} (C : Matrix (Fin d) (Fin m) ℝ)
    (b : Fin m → ℝ → ℝ) (a : Fin d → ℝ) (x : ℝ) :
    ∑ i : Fin d, a i * basisExpansion C b i x = ∑ K : Fin m, (Cᵀ *ᵥ a) K * b K x := by
  simp_rw [basisExpansion_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

end Papers.arxiv_2012_03229
