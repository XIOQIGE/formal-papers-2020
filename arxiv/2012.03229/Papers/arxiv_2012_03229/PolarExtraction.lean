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

public import Papers.arxiv_2012_03229.PolarMaps

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Polar Extraction Matrices, $C^1$ Constraints, and Control-Point Coplanarity

Formalizes the polar extraction operators and algebraic/pullback properties from Section 3.2
(`sec:polar-b-splines`) of `arXiv:2012.03229`:

1. **Exchange matrix `J_k` (`conics_3d.tex:330-346`)**: `exchangeMat`, `exchangeMat_mul_self`,
   and conjugation of right-invertible matrices.
2. **Reduced polar extraction matrices `polarBarE` (`\bar{E}`, `eq:polarC1Extraction`) and
   `polarTopBarE` (`J_3 \bar{E} J_{2 n^s}`, `eq:polarC1Extraction-double-sub`)**:
   equivalence to `triBaryCoord` at both poles, nonnegativity, unit column sums, and full rank `3`.
3. **Global single and double polar extraction (`eq:polarC1Extraction-single`,
   `eq:polarC1Extraction-double`)**: `polarSingleE`, `polarDoubleE`, `IsDtaMatrix` proofs,
   `polarSingleBasis`, `polarDoubleBasis`, nonnegativity, partition of unity, local support,
   linear independence, `IsPolarC1Bottom` / `IsPolarC1Top` satisfaction,
   `eq:polarControlPointExtraction`, and convex-hull / affine-span coplanarity of polar rings 0, 1.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.2.1 (`conics_3d.tex:171-303`): `polarBarE`, `polarSingleDim`, `polarSingleE`,
  `isDtaMatrix_polarSingleE`, `polarSingleBasis`, `isPolarC1Bottom_polarSingleBasis`,
  `polarSingleCtrlPtExtraction`, `polarSingle_ring0_1_mem_convexHull`.
* Section 3.2.2 (`conics_3d.tex:313-353`): `exchangeMat`, `polarTopBarE`, `polarDoubleDim`,
  `polarDoubleE`, `isDtaMatrix_polarDoubleE`, `polarDoubleBasis`,
  `isPolarC1Bottom_polarDoubleBasis`, `isPolarC1Top_polarDoubleBasis`,
  `polarDoubleCtrlPtExtraction`, `polarDouble_bottom_rings_mem_convexHull`,
  `polarDouble_top_rings_mem_convexHull`.

## Formalization Notes

None (see `PolarRefinement.lean` and `PolarSplines.lean` for Sections 3.1 and 3.3 errata).
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-! ### 1. Exchange Matrix `J_k` and Dimension Arithmetic -/

/-- Exchange (anti-diagonal identity) matrix `J_k` of size `k × k` (`conics_3d.tex:332-346`). -/
def exchangeMat (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = k then 1 else 0

theorem exchangeMat_def (k : ℕ) :
    exchangeMat k = Matrix.of fun i j ↦ if i.1 + j.1 + 1 = k then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem exchangeMat_apply (k : ℕ) (i j : Fin k) :
    exchangeMat k i j = if i.1 + j.1 + 1 = k then 1 else 0 := by rfl

@[simp]
theorem exchangeMat_transpose (k : ℕ) : (exchangeMat k)ᵀ = exchangeMat k := by
  ext i j; simp only [Matrix.transpose_apply, exchangeMat_apply, add_comm j.1 i.1]

theorem exchangeMat_vecMul_apply (k : ℕ) (v : Fin k → ℝ) (j : Fin k) :
    ((exchangeMat k).vecMul v) j = v ⟨k - 1 - j.1, by omega⟩ := by
  rw [Matrix.vecMul, dotProduct]
  let i0 : Fin k := ⟨k - 1 - j.1, by omega⟩
  rw [Finset.sum_eq_single i0]
  · simp [i0, show k - 1 - j.1 + j.1 + 1 = k by omega]
  · intro i _ hne
    have hneq : i.1 + j.1 + 1 ≠ k := fun h ↦ hne (Fin.ext (by dsimp [i0]; omega))
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem exchangeMat_mulVec_apply (k : ℕ) (v : Fin k → ℝ) (i : Fin k) :
    ((exchangeMat k) *ᵥ v) i = v ⟨k - 1 - i.1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let j0 : Fin k := ⟨k - 1 - i.1, by omega⟩
  rw [Finset.sum_eq_single j0]
  · simp [j0, show i.1 + (k - 1 - i.1) + 1 = k by omega]
  · intro j _ hne
    have hneq : i.1 + j.1 + 1 ≠ k := fun h ↦ hne (Fin.ext (by dsimp [j0]; omega))
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem exchangeMat_mul_self (k : ℕ) : exchangeMat k * exchangeMat k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  let m0 : Fin k := ⟨k - 1 - i.1, by omega⟩
  rw [Finset.sum_eq_single m0]
  · simp only [exchangeMat_apply, m0]
    have h1 : i.1 + (k - 1 - i.1) + 1 = k := by omega
    rw [ite_eq_left h1, one_mul]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left (by omega), ite_eq_left rfl]
    · have hneq : k - 1 - i.1 + j.1 + 1 ≠ k := fun h ↦ hij (Fin.ext (by omega))
      rw [ite_eq_right hneq, ite_eq_right hij]
  · intro m _ hne
    have hneq : i.1 + m.1 + 1 ≠ k := fun h ↦ hne (Fin.ext (by dsimp [m0]; omega))
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem exchangeMat_mul_conjugate {p m : ℕ} {A : Matrix (Fin p) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin p) ℝ} (h : A * B = 1) :
    (exchangeMat p * A * exchangeMat m) * (exchangeMat m * B * exchangeMat p) = 1 := by
  calc
    (exchangeMat p * A * exchangeMat m) * (exchangeMat m * B * exchangeMat p)
        = exchangeMat p * A * (exchangeMat m * exchangeMat m) * B * exchangeMat p := by
      simp only [Matrix.mul_assoc]
    _ = exchangeMat p * (A * B) * exchangeMat p := by
      rw [exchangeMat_mul_self, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = exchangeMat p * exchangeMat p := by rw [h, Matrix.mul_one]
    _ = 1 := exchangeMat_mul_self p

theorem exchangeMat_mul_left_mul_right {p m : ℕ} (A : Matrix (Fin p) (Fin m) ℝ)
    (i : Fin p) (j : Fin m) :
    (exchangeMat p * A * exchangeMat m) i j =
      A ⟨p - 1 - i.1, by omega⟩ ⟨m - 1 - j.1, by omega⟩ := by
  rw [Matrix.mul_apply]
  let k0 : Fin m := ⟨m - 1 - j.1, by omega⟩
  rw [Finset.sum_eq_single k0]
  · rw [exchangeMat_apply, ite_eq_left (by dsimp [k0]; omega), mul_one, Matrix.mul_apply]
    let r0 : Fin p := ⟨p - 1 - i.1, by omega⟩
    rw [Finset.sum_eq_single r0]
    · rw [exchangeMat_apply, ite_eq_left (by dsimp [r0]; omega), one_mul]
    · intro r _ hne
      have hneq : i.1 + r.1 + 1 ≠ p := fun h ↦ hne (Fin.ext (by dsimp [r0]; omega))
      rw [exchangeMat_apply, ite_eq_right hneq, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hne
    have hneq : k.1 + j.1 + 1 ≠ m := fun h ↦ hne (Fin.ext (by dsimp [k0]; omega))
    rw [exchangeMat_apply, ite_eq_right hneq, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma nat_mul_sub_two_add (nS nT : ℕ) (h : 2 ≤ nT) :
    nS * (nT - 2) + 2 * nS = nS * nT := by
  calc
    nS * (nT - 2) + 2 * nS = nS * (nT - 2) + nS * 2 := by rw [Nat.mul_comm 2 nS]
    _ = nS * (nT - 2 + 2) := (Nat.mul_add nS (nT - 2) 2).symm
    _ = nS * nT := by rw [Nat.sub_add_cancel h]

private lemma nat_mul_sub_four_add (nS nT : ℕ) (h : 4 ≤ nT) :
    2 * nS + nS * (nT - 4) = nS * (nT - 2) ∧ nS * (nT - 2) + 2 * nS = nS * nT := by
  refine ⟨?_, nat_mul_sub_two_add nS nT (by omega)⟩
  calc
    2 * nS + nS * (nT - 4) = nS * 2 + nS * (nT - 4) := by rw [Nat.mul_comm 2 nS]
    _ = nS * (2 + (nT - 4)) := (Nat.mul_add nS 2 (nT - 4)).symm
    _ = nS * (nT - 2) := by rw [show 2 + (nT - 4) = nT - 2 by omega]

private lemma triGradU_fin (ρ : ℝ) (k : Fin 3) :
    triGradU ρ k = if k.1 = 0 then 1 / (3 * ρ) else -1 / (6 * ρ) := by
  fin_cases k
  · exact triGradU_zero ρ
  · exact triGradU_one ρ
  · exact triGradU_two ρ

private lemma triGradV_fin (ρ : ℝ) (k : Fin 3) :
    triGradV ρ k =
      if k.1 = 0 then 0 else if k.1 = 1 then Real.sqrt 3 / (6 * ρ) else -Real.sqrt 3 / (6 * ρ) := by
  fin_cases k
  · exact triGradV_zero ρ
  · exact triGradV_one ρ
  · exact triGradV_two ρ

/-! ### 2. Reduced Polar Extraction Matrices `polarBarE` and `polarTopBarE` -/

/-- Reduced `3 × 2 n^s` polar extraction matrix `\bar{E}` (`eq:polarC1Extraction`). -/
noncomputable def polarBarE (nS : ℕ) : Matrix (Fin 3) (Fin (2 * nS)) ℝ :=
  Matrix.of fun l k ↦
    if _ : k.1 < nS then 1 / 3
    else
      let i : Fin nS := ⟨k.1 - nS, by omega⟩
      1 / 3 + triGradU 1 l * Real.cos (polarAngle nS i) +
        triGradV 1 l * Real.sin (polarAngle nS i)

theorem polarBarE_def (nS : ℕ) :
    polarBarE nS = Matrix.of fun l k ↦
      if _ : k.1 < nS then 1 / 3
      else
        let i : Fin nS := ⟨k.1 - nS, by omega⟩
        1 / 3 + triGradU 1 l * Real.cos (polarAngle nS i) +
          triGradV 1 l * Real.sin (polarAngle nS i) := by rfl

theorem polarBarE_ring0 {nS : ℕ} (l : Fin 3) (i : Fin nS) :
    polarBarE nS l ⟨i.1, by omega⟩ = 1 / 3 := by
  rw [polarBarE_def, Matrix.of_apply, dite_eq_left i.2]

theorem polarBarE_ring1 {nS : ℕ} (l : Fin 3) (i : Fin nS) :
    polarBarE nS l ⟨nS + i.1, by omega⟩ =
      1 / 3 + triGradU 1 l * Real.cos (polarAngle nS i) +
        triGradV 1 l * Real.sin (polarAngle nS i) := by
  rw [polarBarE_def, Matrix.of_apply, dite_eq_right (by dsimp; omega)]
  have hi : (⟨nS + i.1 - nS, by omega⟩ : Fin nS) = i := Fin.ext (by simp)
  dsimp only
  rw [hi]

theorem polarBarE_ring0_eq_triBaryCoord {nS nT : ℕ} (hnT : 2 ≤ nT) (l : Fin 3) (i : Fin nS) :
    polarBarE nS l ⟨i.1, by omega⟩ =
      triBaryCoord (polarRadius_one_pos hnT) l (polarCtrlPt nS nT i ⟨0, by omega⟩) := by
  rw [polarBarE_ring0, polarCtrlPt_zero, triBaryCoord_zero]

theorem polarBarE_ring1_eq_triBaryCoord {nS nT : ℕ} (hnT : 2 ≤ nT) (l : Fin 3) (i : Fin nS) :
    polarBarE nS l ⟨nS + i.1, by omega⟩ =
      triBaryCoord (polarRadius_one_pos hnT) l (polarCtrlPt nS nT i ⟨1, by omega⟩) := by
  have hρ₂_ne : polarRadius nT ⟨1, by omega⟩ ≠ 0 := ne_of_gt (polarRadius_one_pos hnT)
  rw [polarBarE_ring1, triBaryCoord_eq (polarRadius_one_pos hnT) l, polarCtrlPt_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [triGradU_fin, triGradV_fin, triGradU_fin, triGradV_fin]
  fin_cases l
  · dsimp; field_simp [hρ₂_ne]; ring
  · dsimp; field_simp [hρ₂_ne]
  · dsimp; field_simp [hρ₂_ne]

theorem polarBarE_nonneg {nS : ℕ} (l : Fin 3) (k : Fin (2 * nS)) :
    0 ≤ polarBarE nS l k := by
  by_cases hk : k.1 < nS
  · have hkeq : k = ⟨k.1, by omega⟩ := rfl
    rw [hkeq, polarBarE_ring0 l ⟨k.1, hk⟩]; norm_num
  · let i : Fin nS := ⟨k.1 - nS, by omega⟩
    have hkeq : k = ⟨nS + i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hkeq, polarBarE_ring1]
    have heq : 1 / 3 + triGradU 1 l * Real.cos (polarAngle nS i) +
          triGradV 1 l * Real.sin (polarAngle nS i) =
        triBaryCoord (zero_lt_one' ℝ) l
          !₂[1 * Real.cos (polarAngle nS i), 1 * Real.sin (polarAngle nS i)] := by
      rw [triBaryCoord_eq (zero_lt_one' ℝ) l]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [heq]
    exact triBaryCoord_circle_nonneg (zero_lt_one' ℝ) l (polarAngle nS i)

theorem polarBarE_colSum {nS : ℕ} (k : Fin (2 * nS)) :
    ∑ l : Fin 3, polarBarE nS l k = 1 := by
  by_cases hk : k.1 < nS
  · have hkeq : k = ⟨k.1, by omega⟩ := rfl
    rw [hkeq]
    simp_rw [polarBarE_ring0 _ ⟨k.1, hk⟩]
    rw [Fin.sum_univ_three]; norm_num
  · let i : Fin nS := ⟨k.1 - nS, by omega⟩
    have hkeq : k = ⟨nS + i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hkeq]
    simp_rw [polarBarE_ring1_eq_triBaryCoord (nT := 2) le_rfl _ i]
    exact sum_triBaryCoord (polarRadius_one_pos (nT := 2) le_rfl) _

theorem polarBarE_vecMul_injective {nS : ℕ} (hnS : 3 ≤ nS) :
    Function.Injective (polarBarE nS).vecMul := by
  have h0n : 0 < nS := by omega
  have h1n : 1 < nS := by omega
  intro w₁ w₂ hw
  have hdiff : (polarBarE nS).vecMul (w₁ - w₂) = 0 := by
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr hw
  let w := w₁ - w₂
  change (polarBarE nS).vecMul w = 0 at hdiff
  have hcol0 := congr_fun hdiff ⟨0, by omega⟩
  have hcol1 := congr_fun hdiff ⟨nS + 0, by omega⟩
  have hcol2 := congr_fun hdiff ⟨nS + 1, by omega⟩
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hcol0 hcol1 hcol2
  have hs0 : w 0 + w 1 + w 2 = 0 := by
    have h0' : ∑ l : Fin 3, w l * (1 / 3 : ℝ) = 0 := by
      simpa only [polarBarE_ring0 _ ⟨0, h0n⟩] using hcol0
    rw [Fin.sum_univ_three] at h0'
    linarith
  let X := (1 / 3 : ℝ) * w 0 - (1 / 6 : ℝ) * w 1 - (1 / 6 : ℝ) * w 2
  let Y := (Real.sqrt 3 / 6 : ℝ) * w 1 - (Real.sqrt 3 / 6 : ℝ) * w 2
  have heq (i : Fin nS) (hc : ∑ l : Fin 3, w l * polarBarE nS l ⟨nS + i.1, by omega⟩ = 0) :
      X * Real.cos (polarAngle nS i) + Y * Real.sin (polarAngle nS i) = 0 := by
    simp_rw [polarBarE_ring1 _ i, Fin.sum_univ_three, triGradU_zero, triGradU_one, triGradU_two,
      triGradV_zero, triGradV_one, triGradV_two] at hc
    dsimp [X, Y]
    linarith [hs0]
  have e0 := heq ⟨0, h0n⟩ hcol1
  have e1 := heq ⟨1, h1n⟩ hcol2
  have hsin_pos : 0 < Real.sin (polarAngle nS ⟨0, h0n⟩ - polarAngle nS ⟨1, h1n⟩) := by
    have hne : (nS : ℝ) ≠ 0 := by positivity
    have hdiff_ang : polarAngle nS ⟨0, h0n⟩ - polarAngle nS ⟨1, h1n⟩ =
        2 * Real.pi / (nS : ℝ) := by
      rw [polarAngle_def, polarAngle_def]; dsimp; field_simp [hne]; ring
    rw [hdiff_ang]
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have h3 : (3 : ℝ) ≤ nS := by exact_mod_cast hnS
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hdet_ne : Real.cos (polarAngle nS ⟨0, h0n⟩) * Real.sin (polarAngle nS ⟨1, h1n⟩) -
      Real.sin (polarAngle nS ⟨0, h0n⟩) * Real.cos (polarAngle nS ⟨1, h1n⟩) ≠ 0 := by
    rw [← neg_ne_zero]
    have hsub : -(Real.cos (polarAngle nS ⟨0, h0n⟩) * Real.sin (polarAngle nS ⟨1, h1n⟩) -
          Real.sin (polarAngle nS ⟨0, h0n⟩) * Real.cos (polarAngle nS ⟨1, h1n⟩)) =
        Real.sin (polarAngle nS ⟨0, h0n⟩ - polarAngle nS ⟨1, h1n⟩) := by
      rw [Real.sin_sub]; ring
    rw [hsub]; exact ne_of_gt hsin_pos
  have hX : X = 0 := by
    have hmul : X * (Real.cos (polarAngle nS ⟨0, h0n⟩) * Real.sin (polarAngle nS ⟨1, h1n⟩) -
        Real.sin (polarAngle nS ⟨0, h0n⟩) * Real.cos (polarAngle nS ⟨1, h1n⟩)) = 0 := by
      linear_combination Real.sin (polarAngle nS ⟨1, h1n⟩) * e0 -
        Real.sin (polarAngle nS ⟨0, h0n⟩) * e1
    exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
  have hY : Y = 0 := by
    have hmul : Y * (Real.cos (polarAngle nS ⟨0, h0n⟩) * Real.sin (polarAngle nS ⟨1, h1n⟩) -
        Real.sin (polarAngle nS ⟨0, h0n⟩) * Real.cos (polarAngle nS ⟨1, h1n⟩)) = 0 := by
      linear_combination Real.cos (polarAngle nS ⟨0, h0n⟩) * e1 -
        Real.cos (polarAngle nS ⟨1, h1n⟩) * e0
    exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
  have hw0 : w 0 = 0 := by dsimp [X] at hX; linarith
  have hw12 : w 1 = w 2 := by
    have hsq3 : Real.sqrt 3 / 6 ≠ 0 := by
      have : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      positivity
    dsimp [Y] at hY
    have : (Real.sqrt 3 / 6) * (w 1 - w 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hsq3)
  have hw1 : w 1 = 0 := by linarith
  have hw2 : w 2 = 0 := by linarith
  ext l; fin_cases l <;> exact sub_eq_zero.mp (by assumption)

theorem polarBarE_rank {nS : ℕ} (hnS : 3 ≤ nS) : (polarBarE nS).rank = 3 := by
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective (polarBarE nS)).mpr
    (polarBarE_vecMul_injective hnS)

/-- Top reduced polar extraction matrix `J_3 \bar{E} J_{2 n^s}`
(`eq:polarC1Extraction-double-sub`). -/
noncomputable def polarTopBarE (nS : ℕ) : Matrix (Fin 3) (Fin (2 * nS)) ℝ :=
  exchangeMat 3 * polarBarE nS * exchangeMat (2 * nS)

theorem polarTopBarE_def (nS : ℕ) :
    polarTopBarE nS = exchangeMat 3 * polarBarE nS * exchangeMat (2 * nS) := by rfl

theorem polarTopBarE_apply (nS : ℕ) (l : Fin 3) (k : Fin (2 * nS)) :
    polarTopBarE nS l k =
      polarBarE nS ⟨2 - l.1, by omega⟩ ⟨2 * nS - 1 - k.1, by omega⟩ :=
  exchangeMat_mul_left_mul_right (polarBarE nS) l k

theorem polarTopBarE_ringL2 {nS : ℕ} (hnS : 0 < nS) (l : Fin 3) (i : Fin nS) :
    polarTopBarE nS l ⟨i.1, by omega⟩ =
      1 / 3 + triGradU 1 ⟨2 - l.1, by omega⟩ * Real.cos (topPolarAngle nS i) +
        triGradV 1 ⟨2 - l.1, by omega⟩ * Real.sin (topPolarAngle nS i) := by
  rw [polarTopBarE_apply]
  let iRev : Fin nS := ⟨nS - 1 - i.1, by omega⟩
  have hidx : (⟨2 * nS - 1 - i.1, by omega⟩ : Fin (2 * nS)) = ⟨nS + iRev.1, by omega⟩ :=
    Fin.ext (by dsimp [iRev]; omega)
  rw [hidx, polarBarE_ring1]
  have hang : polarAngle nS iRev = topPolarAngle nS i := polarAngle_rev hnS i
  rw [hang]

theorem polarTopBarE_ringL1 {nS : ℕ} (l : Fin 3) (i : Fin nS) :
    polarTopBarE nS l ⟨nS + i.1, by omega⟩ = 1 / 3 := by
  rw [polarTopBarE_apply]
  have hlt : 2 * nS - 1 - (nS + i.1) < nS := by omega
  have hidx : (⟨2 * nS - 1 - (nS + i.1), by omega⟩ : Fin (2 * nS)) =
      ⟨(⟨2 * nS - 1 - (nS + i.1), hlt⟩ : Fin nS).1, by omega⟩ := rfl
  rw [hidx, polarBarE_ring0]

theorem polarTopBarE_nonneg {nS : ℕ} (l : Fin 3) (k : Fin (2 * nS)) :
    0 ≤ polarTopBarE nS l k := by
  rw [polarTopBarE_apply]; exact polarBarE_nonneg _ _

theorem polarTopBarE_colSum {nS : ℕ} (k : Fin (2 * nS)) :
    ∑ l : Fin 3, polarTopBarE nS l k = 1 := by
  simp_rw [polarTopBarE_apply]
  have hbij : ∑ l : Fin 3,
        polarBarE nS ⟨2 - l.1, by omega⟩ ⟨2 * nS - 1 - k.1, by omega⟩ =
      ∑ l' : Fin 3, polarBarE nS l' ⟨2 * nS - 1 - k.1, by omega⟩ := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change polarBarE nS 2 ⟨2 * nS - 1 - k.1, by omega⟩ +
        polarBarE nS 1 ⟨2 * nS - 1 - k.1, by omega⟩ +
        polarBarE nS 0 ⟨2 * nS - 1 - k.1, by omega⟩ =
      polarBarE nS 0 ⟨2 * nS - 1 - k.1, by omega⟩ +
        polarBarE nS 1 ⟨2 * nS - 1 - k.1, by omega⟩ +
        polarBarE nS 2 ⟨2 * nS - 1 - k.1, by omega⟩
    ring
  rw [hbij]
  exact polarBarE_colSum _

theorem polarTopBarE_vecMul_injective {nS : ℕ} (hnS : 3 ≤ nS) :
    Function.Injective (polarTopBarE nS).vecMul := by
  intro w₁ w₂ hw
  have hdiff : (polarTopBarE nS).vecMul (w₁ - w₂) = 0 := by
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr hw
  change (w₁ - w₂) ᵥ* (exchangeMat 3 * polarBarE nS * exchangeMat (2 * nS)) = 0 at hdiff
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at hdiff
  have h1 : (w₁ - w₂) ᵥ* exchangeMat 3 ᵥ* polarBarE nS = 0 := by
    have h2 := congrArg (fun v ↦ v ᵥ* exchangeMat (2 * nS)) hdiff
    rwa [Matrix.vecMul_vecMul, exchangeMat_mul_self, Matrix.vecMul_one,
      Matrix.zero_vecMul] at h2
  have h3 : (w₁ - w₂) ᵥ* exchangeMat 3 = 0 :=
    polarBarE_vecMul_injective hnS (h1.trans (Matrix.zero_vecMul (polarBarE nS)).symm)
  have h4 : w₁ - w₂ = 0 := by
    have h5 := congrArg (fun v ↦ v ᵥ* exchangeMat 3) h3
    rwa [Matrix.vecMul_vecMul, exchangeMat_mul_self, Matrix.vecMul_one,
      Matrix.zero_vecMul] at h5
  exact sub_eq_zero.mp h4

theorem polarTopBarE_rank {nS : ℕ} (hnS : 3 ≤ nS) : (polarTopBarE nS).rank = 3 := by
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective (polarTopBarE nS)).mpr
    (polarTopBarE_vecMul_injective hnS)

/-! ### 3. Abstract Tensor-Product DTA Extraction Helpers -/

/-- Bivariate basis expansion `(C * b)_l(st) = ∑ p, C l (tpPairToFin p) * b p st`. -/
def tpBasisExpansion {d nS nT : ℕ} (C : Matrix (Fin d) (Fin (nS * nT)) ℝ)
    (b : Fin nS × Fin nT → ℝ × ℝ → ℝ) (l : Fin d) (st : ℝ × ℝ) : ℝ :=
  ∑ p : Fin nS × Fin nT, C l (tpPairToFin nS nT p) * b p st

theorem tpBasisExpansion_def {d nS nT : ℕ} (C : Matrix (Fin d) (Fin (nS * nT)) ℝ)
    (b : Fin nS × Fin nT → ℝ × ℝ → ℝ) (l : Fin d) :
    tpBasisExpansion C b l = fun st ↦
      ∑ p : Fin nS × Fin nT, C l (tpPairToFin nS nT p) * b p st := by rfl

@[simp, grind =]
theorem tpBasisExpansion_apply {d nS nT : ℕ} (C : Matrix (Fin d) (Fin (nS * nT)) ℝ)
    (b : Fin nS × Fin nT → ℝ × ℝ → ℝ) (l : Fin d) (st : ℝ × ℝ) :
    tpBasisExpansion C b l st =
      ∑ p : Fin nS × Fin nT, C l (tpPairToFin nS nT p) * b p st := by rfl

private lemma euclidean_sum_apply {ι : Type*} {E : ℕ} (s : Finset ι) (c : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin E)) (r : Fin E) :
    (∑ i ∈ s, c i • v i) r = ∑ i ∈ s, c i * v i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (c a • v a + ∑ i ∈ s, c i • v i).ofLp r = _
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact congrArg (c a * v a r + ·) ih

theorem tpDtaExtraction_properties {d nS nT maxRowNnz : ℕ}
    {C : Matrix (Fin d) (Fin (nS * nT)) ℝ} (hC : IsDtaMatrix C maxRowNnz)
    {b : Fin nS × Fin nT → ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hb_cont : ∀ p, ContDiffOn ℝ 1 (b p) Ω)
    (hb_nonneg : ∀ p, ∀ st ∈ Ω, 0 ≤ b p st)
    (hb_pou : ∀ st ∈ Ω, ∑ p, b p st = 1)
    (hb_li : LinearIndependent ℝ (fun p : Fin nS × Fin nT ↦ Set.domRestrict Ω (b p))) :
    (∀ l : Fin d, ContDiffOn ℝ 1 (tpBasisExpansion C b l) Ω) ∧
      (∀ l : Fin d, ∀ st ∈ Ω, 0 ≤ tpBasisExpansion C b l st) ∧
      (∀ st ∈ Ω, ∑ l : Fin d, tpBasisExpansion C b l st = 1) ∧
      (∀ l : Fin d, Function.support (tpBasisExpansion C b l) ⊆
        ⋃ p ∈ Finset.univ.filter (fun p : Fin nS × Fin nT ↦ C l (tpPairToFin nS nT p) ≠ 0),
          Function.support (b p)) ∧
      LinearIndependent ℝ (fun l : Fin d ↦ Set.domRestrict Ω (tpBasisExpansion C b l)) := by
  rw [isDtaMatrix_iff] at hC
  rcases hC with ⟨hRank, hColSum, hNonneg, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l
    refine ContDiffOn.sum fun p _ ↦ ContDiffOn.mul contDiffOn_const (hb_cont p)
  · intro l st hst
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hNonneg l _) (hb_nonneg p st hst)
  · intro st hst
    calc
      ∑ l : Fin d, tpBasisExpansion C b l st
          = ∑ l : Fin d, ∑ p : Fin nS × Fin nT, C l (tpPairToFin nS nT p) * b p st := rfl
      _ = ∑ p : Fin nS × Fin nT, ∑ l : Fin d, C l (tpPairToFin nS nT p) * b p st :=
        Finset.sum_comm
      _ = ∑ p : Fin nS × Fin nT, b p st * ∑ l : Fin d, C l (tpPairToFin nS nT p) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp_rw [← Finset.sum_mul, mul_comm]
      _ = ∑ p : Fin nS × Fin nT, b p st := by simp_rw [hColSum, mul_one]
      _ = 1 := hb_pou st hst
  · intro l st hst
    rw [Function.mem_support, tpBasisExpansion_apply] at hst
    by_contra hnone
    apply hst
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hClp : C l (tpPairToFin nS nT p) = 0
    · rw [hClp, zero_mul]
    · have hbp : b p st = 0 := by
        by_contra hne
        exact hnone (Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hClp⟩, hne⟩)
      rw [hbp, mul_zero]
  · classical
    rw [Fintype.linearIndependent_iff] at hb_li ⊢
    intro c hc
    have hcT : Cᵀ *ᵥ c = 0 := by
      ext k
      have h0 : (Cᵀ *ᵥ c) (tpPairToFin nS nT ((tpPairToFin nS nT).symm k)) = 0 := by
        refine hb_li (fun p ↦ (Cᵀ *ᵥ c) (tpPairToFin nS nT p)) ?_ ((tpPairToFin nS nT).symm k)
        ext ⟨st, hst⟩
        simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
          Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        have hcx := congr_fun hc ⟨st, hst⟩
        simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
          tpBasisExpansion_apply, Pi.zero_apply] at hcx
        calc
          ∑ p : Fin nS × Fin nT, (∑ l : Fin d, C l (tpPairToFin nS nT p) * c l) * b p st
              = ∑ p : Fin nS × Fin nT, ∑ l : Fin d,
                  c l * (C l (tpPairToFin nS nT p) * b p st) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = ∑ l : Fin d, c l * ∑ p : Fin nS × Fin nT, C l (tpPairToFin nS nT p) * b p st := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
          _ = 0 := hcx
      change (Cᵀ *ᵥ c) k = 0
      rwa [Equiv.apply_symm_apply] at h0
    have hinj := mulVec_transpose_injective_of_rank_eq hRank
    rw [← Matrix.mulVec_zero Cᵀ] at hcT
    exact fun l ↦ congr_fun (hinj hcT) l

theorem tpControlPointExtraction {d nS nT E : ℕ} (C : Matrix (Fin d) (Fin (nS * nT)) ℝ)
    {b : Fin nS × Fin nT → ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hb_li : LinearIndependent ℝ (fun p : Fin nS × Fin nT ↦ Set.domRestrict Ω (b p)))
    (f : Fin d → EuclideanSpace ℝ (Fin E)) (g : Fin nS × Fin nT → EuclideanSpace ℝ (Fin E))
    (heq : ∀ st ∈ Ω,
      (∑ p : Fin nS × Fin nT, b p st • g p) =
        ∑ l : Fin d, tpBasisExpansion C b l st • f l)
    (p : Fin nS × Fin nT) :
    g p = ∑ l : Fin d, C l (tpPairToFin nS nT p) • f l := by
  rw [Fintype.linearIndependent_iff] at hb_li
  ext r
  have hdiff : ∀ p' : Fin nS × Fin nT,
      g p' r - ∑ l : Fin d, C l (tpPairToFin nS nT p') * f l r = 0 := by
    refine hb_li (fun p' ↦ g p' r - ∑ l : Fin d, C l (tpPairToFin nS nT p') * f l r) ?_
    ext ⟨st, hst⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply]
    have hstr := congrArg (fun v : EuclideanSpace ℝ (Fin E) ↦ v r) (heq st hst)
    rw [euclidean_sum_apply, euclidean_sum_apply] at hstr
    have hswap : (∑ p' : Fin nS × Fin nT,
          (∑ l : Fin d, C l (tpPairToFin nS nT p') * f l r) * b p' st) =
        ∑ l : Fin d, tpBasisExpansion C b l st * f l r := by
      calc
        ∑ p' : Fin nS × Fin nT, (∑ l : Fin d, C l (tpPairToFin nS nT p') * f l r) * b p' st
            = ∑ p' : Fin nS × Fin nT, ∑ l : Fin d,
                f l r * (C l (tpPairToFin nS nT p') * b p' st) := by
          refine Finset.sum_congr rfl fun p' _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ l : Fin d, f l r *
              ∑ p' : Fin nS × Fin nT, C l (tpPairToFin nS nT p') * b p' st := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ l : Fin d, tpBasisExpansion C b l st * f l r := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← tpBasisExpansion_apply, mul_comm]
    have hsub : (∑ p' : Fin nS × Fin nT,
          (g p' r - ∑ l : Fin d, C l (tpPairToFin nS nT p') * f l r) * b p' st) =
        (∑ p' : Fin nS × Fin nT, b p' st * g p' r) -
          ∑ p' : Fin nS × Fin nT, (∑ l : Fin d, C l (tpPairToFin nS nT p') * f l r) * b p' st := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm]
    rw [hsub, hswap, hstr, sub_self]
  have hp := hdiff p
  change (g p).ofLp r = (∑ l : Fin d, C l (tpPairToFin nS nT p) • f l).ofLp r
  have hsum_r : (∑ l : Fin d, C l (tpPairToFin nS nT p) • f l).ofLp r =
      ∑ l : Fin d, C l (tpPairToFin nS nT p) * f l r :=
    euclidean_sum_apply Finset.univ (fun l ↦ C l (tpPairToFin nS nT p)) f r
  rw [hsum_r]
  linarith

/-! ### 4. Single Polar Extraction `polarSingleE` and Pullback $C^1$ / Coplanarity -/

/-- Dimension `n^s (n^t - 2) + 3` of the single-pole $C^1$ polar spline space
(`conics_3d.tex:180`). -/
def polarSingleDim (nS nT : ℕ) : ℕ :=
  nS * (nT - 2) + 3

theorem polarSingleDim_def (nS nT : ℕ) :
    polarSingleDim nS nT = nS * (nT - 2) + 3 := by rfl

/-- Single-pole block-diagonal extraction matrix `E` (`eq:polarC1Extraction-single`). -/
noncomputable def polarSingleE (nS nT : ℕ) :
    Matrix (Fin (polarSingleDim nS nT)) (Fin (nS * nT)) ℝ :=
  Matrix.of fun r c ↦
    if h : r.1 < 3 ∧ c.1 < 2 * nS then polarBarE nS ⟨r.1, h.1⟩ ⟨c.1, h.2⟩
    else if 3 ≤ r.1 ∧ 2 * nS ≤ c.1 ∧ r.1 - 3 = c.1 - 2 * nS then 1
    else 0

theorem polarSingleE_def (nS nT : ℕ) :
    polarSingleE nS nT = Matrix.of fun r c ↦
      if h : r.1 < 3 ∧ c.1 < 2 * nS then polarBarE nS ⟨r.1, h.1⟩ ⟨c.1, h.2⟩
      else if 3 ≤ r.1 ∧ 2 * nS ≤ c.1 ∧ r.1 - 3 = c.1 - 2 * nS then 1
      else 0 := by rfl

theorem polarSingleE_topLeft {nS nT : ℕ} (r : Fin (polarSingleDim nS nT)) (c : Fin (nS * nT))
    (hr : r.1 < 3) (hc : c.1 < 2 * nS) :
    polarSingleE nS nT r c = polarBarE nS ⟨r.1, hr⟩ ⟨c.1, hc⟩ := by
  rw [polarSingleE_def, Matrix.of_apply, dite_eq_left ⟨hr, hc⟩]

theorem polarSingleE_botRight {nS nT : ℕ} (r : Fin (polarSingleDim nS nT)) (c : Fin (nS * nT))
    (hr : 3 ≤ r.1) (hc : 2 * nS ≤ c.1) :
    polarSingleE nS nT r c = if r.1 - 3 = c.1 - 2 * nS then 1 else 0 := by
  rw [polarSingleE_def, Matrix.of_apply, dite_eq_right (by omega)]
  by_cases heq : r.1 - 3 = c.1 - 2 * nS
  · rw [ite_eq_left ⟨hr, hc, heq⟩, ite_eq_left heq]
  · rw [ite_eq_right (fun h ↦ heq h.2.2), ite_eq_right heq]

theorem polarSingleE_offDiag {nS nT : ℕ} (r : Fin (polarSingleDim nS nT)) (c : Fin (nS * nT))
    (h : (r.1 < 3 ∧ 2 * nS ≤ c.1) ∨ (3 ≤ r.1 ∧ c.1 < 2 * nS)) :
    polarSingleE nS nT r c = 0 := by
  rw [polarSingleE_def, Matrix.of_apply, dite_eq_right (by omega), ite_eq_right (by omega)]

theorem polarSingleE_nonneg {nS nT : ℕ} (r : Fin (polarSingleDim nS nT)) (c : Fin (nS * nT)) :
    0 ≤ polarSingleE nS nT r c := by
  rw [polarSingleE_def, Matrix.of_apply]
  split_ifs
  · exact polarBarE_nonneg _ _
  · exact zero_le_one
  · exact le_rfl

private lemma sum_fin_head_three {d : ℕ} (hd : 3 ≤ d) (f : Fin d → ℝ)
    (hf : ∀ r : Fin d, 3 ≤ r.1 → f r = 0) :
    ∑ r : Fin d, f r = ∑ l : Fin 3, f ⟨l.1, by omega⟩ := by
  let img : Finset (Fin d) :=
    Finset.image (fun l : Fin 3 ↦ (⟨l.1, by omega⟩ : Fin d)) Finset.univ
  rw [← Finset.sum_subset (Finset.subset_univ img)]
  · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))]
  · intro r _ hr
    apply hf
    by_contra hlt
    exact hr (Finset.mem_image.mpr ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

private lemma sum_fin_tail_three {d n : ℕ} (hd : d = n + 3) (f : Fin d → ℝ)
    (hf : ∀ r : Fin d, r.1 < n → f r = 0) :
    ∑ r : Fin d, f r = ∑ l : Fin 3, f ⟨n + l.1, by omega⟩ := by
  let img : Finset (Fin d) :=
    Finset.image (fun l : Fin 3 ↦ (⟨n + l.1, by omega⟩ : Fin d)) Finset.univ
  rw [← Finset.sum_subset (Finset.subset_univ img)]
  · rw [Finset.sum_image (fun a _ b _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
  · intro r _ hr
    apply hf
    by_contra hge
    exact hr (Finset.mem_image.mpr ⟨⟨r.1 - n, by omega⟩, Finset.mem_univ _,
      Fin.ext (by dsimp; omega)⟩)

theorem polarSingleE_colSum {nS nT : ℕ} (hnT : 2 ≤ nT) (c : Fin (nS * nT)) :
    ∑ r : Fin (polarSingleDim nS nT), polarSingleE nS nT r c = 1 := by
  have hdim := nat_mul_sub_two_add nS nT hnT
  have hd3 : 3 ≤ polarSingleDim nS nT := by rw [polarSingleDim_def]; omega
  by_cases hc : c.1 < 2 * nS
  · have hhead := sum_fin_head_three hd3 (fun r ↦ polarSingleE nS nT r c)
      (fun r hr ↦ polarSingleE_offDiag r c (Or.inr ⟨hr, hc⟩))
    rw [hhead]
    have hsum : ∑ l : Fin 3, polarSingleE nS nT ⟨l.1, by omega⟩ c =
        ∑ l : Fin 3, polarBarE nS l ⟨c.1, hc⟩ :=
      Finset.sum_congr rfl fun l _ ↦ polarSingleE_topLeft _ c l.2 hc
    rw [hsum]
    exact polarBarE_colSum ⟨c.1, hc⟩
  · let r0 : Fin (polarSingleDim nS nT) := ⟨c.1 - 2 * nS + 3, by rw [polarSingleDim_def]; omega⟩
    rw [Finset.sum_eq_single r0]
    · rw [polarSingleE_botRight r0 c (by dsimp [r0]; omega) (by omega),
        ite_eq_left (by dsimp [r0]; omega)]
    · intro r _ hne
      by_cases hr : r.1 < 3
      · exact polarSingleE_offDiag r c (Or.inl ⟨hr, by omega⟩)
      · rw [polarSingleE_botRight r c (by omega) (by omega),
          ite_eq_right fun h ↦ hne (Fin.ext (by dsimp [r0]; omega))]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem polarSingleE_vecMul_injective {nS nT : ℕ} (hnS : 3 ≤ nS) (hnT : 2 ≤ nT) :
    Function.Injective (polarSingleE nS nT).vecMul := by
  have hdim := nat_mul_sub_two_add nS nT hnT
  have hd3 : 3 ≤ polarSingleDim nS nT := by rw [polarSingleDim_def]; omega
  intro w₁ w₂ hw
  have hdiff : (polarSingleE nS nT).vecMul (w₁ - w₂) = 0 := by
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr hw
  let w := w₁ - w₂
  change (polarSingleE nS nT).vecMul w = 0 at hdiff
  have hbot : ∀ r : Fin (polarSingleDim nS nT), 3 ≤ r.1 → w r = 0 := by
    intro r hr
    have hr_lt : r.1 < nS * (nT - 2) + 3 := by rw [← polarSingleDim_def]; exact r.2
    let c0 : Fin (nS * nT) := ⟨r.1 - 3 + 2 * nS, by omega⟩
    have hc0 := congr_fun hdiff c0
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hc0
    rw [Finset.sum_eq_single r] at hc0
    · rw [polarSingleE_botRight r c0 hr (by dsimp [c0]; omega),
        ite_eq_left (by dsimp [c0]; omega), mul_one] at hc0
      exact hc0
    · intro r' _ hne
      by_cases hr' : r'.1 < 3
      · rw [polarSingleE_offDiag r' c0 (Or.inl ⟨hr', by dsimp [c0]; omega⟩), mul_zero]
      · rw [polarSingleE_botRight r' c0 (by omega) (by dsimp [c0]; omega),
          ite_eq_right fun h ↦ hne (Fin.ext (by dsimp [c0] at h; omega)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htop : ∀ l : Fin 3, w ⟨l.1, by rw [polarSingleDim_def]; omega⟩ = 0 := by
    let v : Fin 3 → ℝ := fun l ↦ w ⟨l.1, by rw [polarSingleDim_def]; omega⟩
    have hv : (polarBarE nS).vecMul v = 0 := by
      ext k
      have hk := congr_fun hdiff ⟨k.1, by omega⟩
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hk ⊢
      have hhead := sum_fin_head_three hd3
        (fun r ↦ w r * polarSingleE nS nT r ⟨k.1, by omega⟩)
        (fun r hr ↦ by rw [hbot r hr, zero_mul])
      rw [hhead] at hk
      have hsum_eq : ∑ l : Fin 3, v l * polarBarE nS l k =
          ∑ l : Fin 3, w ⟨l.1, by omega⟩ *
            polarSingleE nS nT ⟨l.1, by omega⟩ ⟨k.1, by omega⟩ :=
        Finset.sum_congr rfl fun l _ ↦ by
          dsimp [v]; rw [polarSingleE_topLeft _ _ l.2 k.2]
      exact hsum_eq.trans hk
    have hv0 : v = 0 := polarBarE_vecMul_injective hnS (hv.trans (Matrix.zero_vecMul _).symm)
    intro l; exact congr_fun hv0 l
  ext r
  by_cases hr : r.1 < 3
  · exact sub_eq_zero.mp (htop ⟨r.1, hr⟩)
  · exact sub_eq_zero.mp (hbot r (by omega))

theorem isDtaMatrix_polarSingleE {nS nT : ℕ} (hnS : 3 ≤ nS) (hnT : 2 ≤ nT) :
    IsDtaMatrix (polarSingleE nS nT) (2 * nS) := by
  rw [isDtaMatrix_iff]
  refine ⟨?_, polarSingleE_colSum hnT, polarSingleE_nonneg, ?_⟩
  · simpa using (Matrix.rank_eq_card_iff_vecMul_injective (polarSingleE nS nT)).mpr
      (polarSingleE_vecMul_injective hnS hnT)
  · intro r
    by_cases hr : r.1 < 3
    · have hsub : (Finset.univ.filter fun c : Fin (nS * nT) ↦ polarSingleE nS nT r c ≠ 0) ⊆
          Finset.univ.filter (fun c : Fin (nS * nT) ↦ c.1 < 2 * nS) := by
        intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        exact hc.2 (polarSingleE_offDiag r c (Or.inl ⟨hr, by omega⟩))
      refine (Finset.card_le_card hsub).trans ?_
      have hle : (Finset.univ.filter (fun c : Fin (nS * nT) ↦ c.1 < 2 * nS)).card ≤
          (Finset.range (2 * nS)).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun c hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
      simpa using hle
    · have hdim := nat_mul_sub_two_add nS nT hnT
      have hr_lt : r.1 < nS * (nT - 2) + 3 := by rw [← polarSingleDim_def]; exact r.2
      let c0 : Fin (nS * nT) := ⟨r.1 - 3 + 2 * nS, by omega⟩
      have hsub : (Finset.univ.filter fun c : Fin (nS * nT) ↦ polarSingleE nS nT r c ≠ 0) ⊆
          {c0} := by
        intro c hc
        rw [Finset.mem_filter] at hc
        rw [Finset.mem_singleton]
        by_cases hlt : c.1 < 2 * nS
        · exact absurd (polarSingleE_offDiag r c (Or.inr ⟨by omega, hlt⟩)) hc.2
        · have he := polarSingleE_botRight r c (by omega) (by omega)
          rw [he] at hc
          by_cases heq : r.1 - 3 = c.1 - 2 * nS
          · exact Fin.ext (by dsimp [c0]; omega)
          · exact absurd (ite_eq_right heq) hc.2
      exact (Finset.card_le_card hsub).trans (by simp; omega)

/-- Global single-pole smooth polar spline basis `N = E * b` (`eq:polarExtraction`). -/
noncomputable def polarSingleBasis {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT))) (st : ℝ × ℝ) : ℝ :=
  tpBasisExpansion (polarSingleE (etaTotal segS) (mdbDim segT)) (tpBasis segS segT hms) l st

theorem polarSingleBasis_def {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT))) :
    polarSingleBasis segS segT hms l = fun st ↦
      tpBasisExpansion (polarSingleE (etaTotal segS) (mdbDim segT)) (tpBasis segS segT hms) l st :=
  by rfl

@[simp, grind =]
theorem polarSingleBasis_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT))) (st : ℝ × ℝ) :
    polarSingleBasis segS segT hms l st =
      tpBasisExpansion (polarSingleE (etaTotal segS) (mdbDim segT)) (tpBasis segS segT hms) l
        st := by rfl

theorem polarSingleBasis_properties {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hnS : 3 ≤ etaTotal segS) :
    let d := polarSingleDim (etaTotal segS) (mdbDim segT)
    let Ω := tpDomain segS segT
    (∀ l : Fin d, ContDiffOn ℝ 1 (polarSingleBasis segS segT hms l) Ω) ∧
      (∀ l : Fin d, ∀ st ∈ Ω, 0 ≤ polarSingleBasis segS segT hms l st) ∧
      (∀ st ∈ Ω, ∑ l : Fin d, polarSingleBasis segS segT hms l st = 1) ∧
      (∀ l : Fin d, Function.support (polarSingleBasis segS segT hms l) ⊆
        ⋃ p ∈ Finset.univ.filter (fun p : Fin (etaTotal segS) × Fin (mdbDim segT) ↦
            polarSingleE (etaTotal segS) (mdbDim segT) l
              (tpPairToFin (etaTotal segS) (mdbDim segT) p) ≠ 0),
          Function.support (tpBasis segS segT hms p)) ∧
      LinearIndependent ℝ (fun l : Fin d ↦ Set.domRestrict Ω (polarSingleBasis segS segT hms l)) :=
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  tpDtaExtraction_properties (isDtaMatrix_polarSingleE hnS hmT)
    (contDiffOn_tpBasis segS segT hms hmt hsegS hsegT)
    (fun p _ hst ↦ tpBasis_nonneg segS segT hms hmt hsegS hsegT p hst)
    (fun _ hst ↦ sum_tpBasis_eq_one segS segT hms hmt hsegS hsegT hst)
    (linearIndependent_tpBasis segS segT hms hmt hsegS hsegT)

private lemma isPolarC1Bottom_of_eq_polarBarE {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) (l : Fin 3)
    (hf0 : ∀ i : Fin (etaTotal segS),
      f (i, ⟨0, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) =
        polarBarE (etaTotal segS) l ⟨i.1, by omega⟩)
    (hf1 : ∀ i : Fin (etaTotal segS),
      f (i, ⟨1, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) =
        polarBarE (etaTotal segS) l ⟨etaTotal segS + i.1, by omega⟩) :
    IsPolarC1Bottom segS segT hms hmt hsegT f := by
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  rw [isPolarC1Bottom_iff_ring segS segT hms hmt hsegS hsegT]
  let ρ₂ := polarRadius (mdbDim segT) ⟨1, hmT⟩
  have hρ₂ := polarRadius_one_pos hmT
  refine ⟨1 / 3, triGradU ρ₂ l, triGradV ρ₂ l, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [hf0 i, polarBarE_ring0]
  · rw [hf1 i, polarBarE_ring1_eq_triBaryCoord hmT l i, triBaryCoord_inner_repr hρ₂ l, add_comm]

private lemma isPolarC1Bottom_of_eq_zero {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ)
    (hf0 : ∀ i : Fin (etaTotal segS),
      f (i, ⟨0, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) = 0)
    (hf1 : ∀ i : Fin (etaTotal segS),
      f (i, ⟨1, by have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) = 0) :
    IsPolarC1Bottom segS segT hms hmt hsegT f := by
  rw [isPolarC1Bottom_iff_ring segS segT hms hmt hsegS hsegT]
  refine ⟨0, 0, 0, fun i ↦ ⟨hf0 i, ?_⟩⟩
  rw [hf1 i]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private lemma isPolarC1Top_of_eq_polarTopBarE {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) (l : Fin 3)
    (hfL2 : ∀ i : Fin (etaTotal segS),
      f (i, ⟨mdbDim segT - 2, by
        have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) =
        polarTopBarE (etaTotal segS) l ⟨i.1, by omega⟩)
    (hfL1 : ∀ i : Fin (etaTotal segS),
      f (i, ⟨mdbDim segT - 1, by
        have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) =
        polarTopBarE (etaTotal segS) l ⟨etaTotal segS + i.1, by omega⟩) :
    IsPolarC1Top segS segT hms hmt hsegT f := by
  have hetaS := etaTotal_pos segS hms hsegS
  have hetaT := etaTotal_pos segT hmt hsegT
  have hmT : 2 ≤ mdbDim segT := by rw [mdbDim_def]; omega
  rw [isPolarC1Top_iff_ring segS segT hms hmt hsegS hsegT]
  let ρ₂ := polarRadius (mdbDim segT) ⟨1, hmT⟩
  have hρ₂ := polarRadius_one_pos hmT
  have hρ₂_ne : ρ₂ ≠ 0 := ne_of_gt hρ₂
  let l' : Fin 3 := ⟨2 - l.1, by omega⟩
  refine ⟨1 / 3, triGradU ρ₂ l', triGradV ρ₂ l', fun i ↦ ⟨?_, ?_⟩⟩
  · rw [hfL1 i, polarTopBarE_ringL1]
  · rw [hfL2 i, polarTopBarE_ringL2 hetaS l i]
    have hrad : topPolarRadius (mdbDim segT) ⟨mdbDim segT - 2, by omega⟩ = ρ₂ := by
      rw [← polarRadius_rev hmT]
      congr 1; ext; dsimp; omega
    rw [topPolarCtrlPt_def, hrad, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [triGradU_fin, triGradV_fin, triGradU_fin, triGradV_fin]
    fin_cases l <;> dsimp [l'] <;> · field_simp [hρ₂_ne]; ring

private lemma isPolarC1Top_of_eq_zero {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (f : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ)
    (hfL2 : ∀ i : Fin (etaTotal segS),
      f (i, ⟨mdbDim segT - 2, by
        have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) = 0)
    (hfL1 : ∀ i : Fin (etaTotal segS),
      f (i, ⟨mdbDim segT - 1, by
        have := mdbDim_def segT; have := etaTotal_pos segT hmt hsegT; omega⟩) = 0) :
    IsPolarC1Top segS segT hms hmt hsegT f := by
  rw [isPolarC1Top_iff_ring segS segT hms hmt hsegS hsegT]
  refine ⟨0, 0, 0, fun i ↦ ⟨hfL1 i, ?_⟩⟩
  rw [hfL2 i]; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

theorem isPolarC1Bottom_polarSingleBasis {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT))) :
    IsPolarC1Bottom segS segT hms hmt hsegT fun p ↦
      polarSingleE (etaTotal segS) (mdbDim segT) l
        (tpPairToFin (etaTotal segS) (mdbDim segT) p) := by
  by_cases hl : l.1 < 3
  · refine isPolarC1Bottom_of_eq_polarBarE segS segT hms hmt hsegS hsegT _ ⟨l.1, hl⟩ ?_ ?_
    · intro i
      rw [polarSingleE_topLeft l _ hl (by simp; omega)]
      simp only [tpPairToFin_apply, zero_mul, add_zero]
    · intro i
      rw [polarSingleE_topLeft l _ hl (by simp; omega)]
      simp only [tpPairToFin_apply, one_mul, add_comm]
  · refine isPolarC1Bottom_of_eq_zero segS segT hms hmt hsegS hsegT _ ?_ ?_
    · intro i
      exact polarSingleE_offDiag l _ (Or.inr ⟨by omega, by simp; omega⟩)
    · intro i
      exact polarSingleE_offDiag l _ (Or.inr ⟨by omega, by simp; omega⟩)

theorem polarSingleCtrlPtExtraction {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (f : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E))
    (g : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin E))
    (heq : ∀ st ∈ tpDomain segS segT,
      (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT), tpBasis segS segT hms p st • g p) =
        ∑ l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)),
          polarSingleBasis segS segT hms l st • f l)
    (p : Fin (etaTotal segS) × Fin (mdbDim segT)) :
    g p = ∑ l : Fin (polarSingleDim (etaTotal segS) (mdbDim segT)),
      polarSingleE (etaTotal segS) (mdbDim segT) l
        (tpPairToFin (etaTotal segS) (mdbDim segT) p) • f l :=
  tpControlPointExtraction (polarSingleE (etaTotal segS) (mdbDim segT))
    (linearIndependent_tpBasis segS segT hms hmt hsegS hsegT) f g heq p

private lemma sum_weights_mem_convexHull_triple {d E : ℕ} (w : Fin d → ℝ)
    (f : Fin d → EuclideanSpace ℝ (Fin E)) {i₀ i₁ i₂ : Fin d}
    (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r : Fin d, w r = 1)
    (hw_supp : ∀ r, r ≠ i₀ → r ≠ i₁ → r ≠ i₂ → w r = 0) :
    (∑ r : Fin d, w r • f r) ∈ convexHull ℝ ({f i₀, f i₁, f i₂} : Set _) := by
  let S : Set (EuclideanSpace ℝ (Fin E)) := {f i₀, f i₁, f i₂}
  have hmem : ∀ r ∈ Finset.univ, w r ≠ 0 → f r ∈ S := by
    intro r _ hwr
    by_cases h0 : r = i₀
    · subst h0; simp [S]
    · by_cases h1 : r = i₁
      · subst h1; simp [S]
      · by_cases h2 : r = i₂
        · subst h2; simp [S]
        · exact absurd (hw_supp r h0 h1 h2) hwr
  have hsub : (Finset.univ.filter fun r : Fin d ↦ w r ≠ 0) ⊆ Finset.univ := Finset.filter_subset _ _
  have hsum_filt : ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ w r ≠ 0), w r = 1 := by
    rw [← hw_sum]
    exact Finset.sum_subset hsub fun r _ hr ↦ by
      by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have hcomb : ∑ r : Fin d, w r • f r =
      ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ w r ≠ 0), w r • f r := by
    symm
    exact Finset.sum_subset hsub fun r _ hr ↦ by
      have hw0 : w r = 0 := by
        by_contra hne; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hw0, zero_smul]
  rw [hcomb]
  exact (convex_convexHull ℝ S).sum_mem (fun r _ ↦ hw_nonneg r) hsum_filt
    (fun r hr ↦ subset_convexHull ℝ S (hmem r (Finset.mem_univ _) (Finset.mem_filter.mp hr).2))

theorem polarSingle_ring0_1_mem_convexHull {nS nT E : ℕ} (hnT : 2 ≤ nT)
    (f : Fin (polarSingleDim nS nT) → EuclideanSpace ℝ (Fin E))
    (g : Fin nS × Fin nT → EuclideanSpace ℝ (Fin E))
    (hg : ∀ p, g p = ∑ l : Fin (polarSingleDim nS nT),
      polarSingleE nS nT l (tpPairToFin nS nT p) • f l)
    (i : Fin nS) {j : Fin nT} (hj : j.1 < 2) :
    let i₀ : Fin (polarSingleDim nS nT) := ⟨0, by rw [polarSingleDim_def]; omega⟩
    let i₁ : Fin (polarSingleDim nS nT) := ⟨1, by rw [polarSingleDim_def]; omega⟩
    let i₂ : Fin (polarSingleDim nS nT) := ⟨2, by rw [polarSingleDim_def]; omega⟩
    g (i, j) ∈ convexHull ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E))) := by
  intro i₀ i₁ i₂
  rw [hg (i, j)]
  refine sum_weights_mem_convexHull_triple _ f
    (fun r ↦ polarSingleE_nonneg r _) (polarSingleE_colSum hnT _) fun r h0 h1 h2 ↦ ?_
  have hr3 : 3 ≤ r.1 := by
    have hr0 : r.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have hr1 : r.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
    have hr2 : r.1 ≠ 2 := fun h ↦ h2 (Fin.ext h)
    omega
  have hc : (tpPairToFin nS nT (i, j)).1 < 2 * nS := by
    rw [tpPairToFin_apply]
    have hj1 : j.1 ≤ 1 := by omega
    calc
      i.1 + j.1 * nS < nS + 1 * nS := Nat.add_lt_add_of_lt_of_le i.2 (Nat.mul_le_mul_right nS hj1)
      _ = 2 * nS := by ring
  exact polarSingleE_offDiag r _ (Or.inr ⟨hr3, hc⟩)

theorem polarSingle_ring0_1_mem_affineSpan {nS nT E : ℕ} (hnT : 2 ≤ nT)
    (f : Fin (polarSingleDim nS nT) → EuclideanSpace ℝ (Fin E))
    (g : Fin nS × Fin nT → EuclideanSpace ℝ (Fin E))
    (hg : ∀ p, g p = ∑ l : Fin (polarSingleDim nS nT),
      polarSingleE nS nT l (tpPairToFin nS nT p) • f l)
    (i : Fin nS) {j : Fin nT} (hj : j.1 < 2) :
    let i₀ : Fin (polarSingleDim nS nT) := ⟨0, by rw [polarSingleDim_def]; omega⟩
    let i₁ : Fin (polarSingleDim nS nT) := ⟨1, by rw [polarSingleDim_def]; omega⟩
    let i₂ : Fin (polarSingleDim nS nT) := ⟨2, by rw [polarSingleDim_def]; omega⟩
    g (i, j) ∈ affineSpan ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E))) := by
  intro i₀ i₁ i₂
  rw [← affineSpan_convexHull]
  exact subset_affineSpan ℝ _ (polarSingle_ring0_1_mem_convexHull hnT f g hg i hj)

/-! ### 5. Double Polar Extraction `polarDoubleE` and Double-Pole $C^1$ / Coplanarity -/

/-- Dimension `n^s (n^t - 4) + 6` of the double-pole $C^1$ polar spline space
(`conics_3d.tex:316`). -/
def polarDoubleDim (nS nT : ℕ) : ℕ :=
  nS * (nT - 4) + 6

theorem polarDoubleDim_def (nS nT : ℕ) :
    polarDoubleDim nS nT = nS * (nT - 4) + 6 := by rfl

theorem polarDoubleE_row_sub_lt {nS nT : ℕ} (r : Fin (polarDoubleDim nS nT))
    (hr : 3 + nS * (nT - 4) ≤ r.1) :
    r.1 - (3 + nS * (nT - 4)) < 3 := by
  have hr2 : r.1 < nS * (nT - 4) + 6 := by rw [← polarDoubleDim_def]; exact r.2
  omega

theorem polarDoubleE_col_sub_lt {nS nT : ℕ} (c : Fin (nS * nT))
    (hc : nS * (nT - 2) ≤ c.1) :
    c.1 - nS * (nT - 2) < 2 * nS := by
  have hc2 := c.2
  have hle : nS * nT ≤ nS * (nT - 2) + 2 * nS := by
    calc
      nS * nT ≤ nS * (nT - 2 + 2) := Nat.mul_le_mul_left nS (by omega)
      _ = nS * (nT - 2) + nS * 2 := Nat.mul_add _ _ _
      _ = nS * (nT - 2) + 2 * nS := by rw [Nat.mul_comm 2 nS]
  omega

/-- Double-pole block-diagonal extraction matrix `E` (`eq:polarC1Extraction-double`). -/
noncomputable def polarDoubleE (nS nT : ℕ) :
    Matrix (Fin (polarDoubleDim nS nT)) (Fin (nS * nT)) ℝ :=
  Matrix.of fun r c ↦
    if h₁ : r.1 < 3 ∧ c.1 < 2 * nS then polarBarE nS ⟨r.1, h₁.1⟩ ⟨c.1, h₁.2⟩
    else if (3 ≤ r.1 ∧ r.1 < 3 + nS * (nT - 4)) ∧
        (2 * nS ≤ c.1 ∧ c.1 < nS * (nT - 2)) ∧ r.1 - 3 = c.1 - 2 * nS then 1
    else if h₃ : 3 + nS * (nT - 4) ≤ r.1 ∧ nS * (nT - 2) ≤ c.1 then
      polarTopBarE nS ⟨r.1 - (3 + nS * (nT - 4)), polarDoubleE_row_sub_lt r h₃.1⟩
        ⟨c.1 - nS * (nT - 2), polarDoubleE_col_sub_lt c h₃.2⟩
    else 0

theorem polarDoubleE_def (nS nT : ℕ) :
    polarDoubleE nS nT = Matrix.of fun r c ↦
      if h₁ : r.1 < 3 ∧ c.1 < 2 * nS then polarBarE nS ⟨r.1, h₁.1⟩ ⟨c.1, h₁.2⟩
      else if (3 ≤ r.1 ∧ r.1 < 3 + nS * (nT - 4)) ∧
          (2 * nS ≤ c.1 ∧ c.1 < nS * (nT - 2)) ∧ r.1 - 3 = c.1 - 2 * nS then 1
      else if h₃ : 3 + nS * (nT - 4) ≤ r.1 ∧ nS * (nT - 2) ≤ c.1 then
        polarTopBarE nS ⟨r.1 - (3 + nS * (nT - 4)), polarDoubleE_row_sub_lt r h₃.1⟩
          ⟨c.1 - nS * (nT - 2), polarDoubleE_col_sub_lt c h₃.2⟩
      else 0 := by rfl

theorem polarDoubleE_botBlock {nS nT : ℕ} (r : Fin (polarDoubleDim nS nT)) (c : Fin (nS * nT))
    (hr : r.1 < 3) (hc : c.1 < 2 * nS) :
    polarDoubleE nS nT r c = polarBarE nS ⟨r.1, hr⟩ ⟨c.1, hc⟩ := by
  rw [polarDoubleE_def, Matrix.of_apply, dite_eq_left ⟨hr, hc⟩]

theorem polarDoubleE_midBlock {nS nT : ℕ} (r : Fin (polarDoubleDim nS nT)) (c : Fin (nS * nT))
    (hr : 3 ≤ r.1 ∧ r.1 < 3 + nS * (nT - 4)) (hc : 2 * nS ≤ c.1 ∧ c.1 < nS * (nT - 2)) :
    polarDoubleE nS nT r c = if r.1 - 3 = c.1 - 2 * nS then 1 else 0 := by
  rw [polarDoubleE_def, Matrix.of_apply, dite_eq_right (by omega)]
  by_cases heq : r.1 - 3 = c.1 - 2 * nS
  · rw [ite_eq_left ⟨hr, hc, heq⟩, ite_eq_left heq]
  · rw [ite_eq_right (fun h ↦ heq h.2.2), dite_eq_right (by omega), ite_eq_right heq]

theorem polarDoubleE_topBlock {nS nT : ℕ} (hnT : 4 ≤ nT) (r : Fin (polarDoubleDim nS nT))
    (c : Fin (nS * nT)) (hr : 3 + nS * (nT - 4) ≤ r.1) (hc : nS * (nT - 2) ≤ c.1) :
    polarDoubleE nS nT r c =
      polarTopBarE nS ⟨r.1 - (3 + nS * (nT - 4)), polarDoubleE_row_sub_lt r hr⟩
        ⟨c.1 - nS * (nT - 2), polarDoubleE_col_sub_lt c hc⟩ := by
  have hlt : 2 * nS ≤ nS * (nT - 2) := by
    rw [Nat.mul_comm 2 nS]; exact Nat.mul_le_mul_left nS (by omega)
  rw [polarDoubleE_def, Matrix.of_apply, dite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_left ⟨hr, hc⟩]

theorem polarDoubleE_eq_zero_of_outside {nS nT : ℕ}
    (r : Fin (polarDoubleDim nS nT)) (c : Fin (nS * nT))
    (h1 : ¬ (r.1 < 3 ∧ c.1 < 2 * nS))
    (h2 : ¬ ((3 ≤ r.1 ∧ r.1 < 3 + nS * (nT - 4)) ∧ (2 * nS ≤ c.1 ∧ c.1 < nS * (nT - 2))))
    (h3 : ¬ (3 + nS * (nT - 4) ≤ r.1 ∧ nS * (nT - 2) ≤ c.1)) :
    polarDoubleE nS nT r c = 0 := by
  rw [polarDoubleE_def, Matrix.of_apply, dite_eq_right h1, ite_eq_right (fun h ↦ h2 ⟨h.1, h.2.1⟩),
    dite_eq_right h3]

theorem polarDoubleE_nonneg {nS nT : ℕ} (r : Fin (polarDoubleDim nS nT)) (c : Fin (nS * nT)) :
    0 ≤ polarDoubleE nS nT r c := by
  rw [polarDoubleE_def, Matrix.of_apply]
  split_ifs
  · exact polarBarE_nonneg _ _
  · exact zero_le_one
  · exact polarTopBarE_nonneg _ _
  · exact le_rfl

theorem polarDoubleE_colSum {nS nT : ℕ} (hnT : 4 ≤ nT) (c : Fin (nS * nT)) :
    ∑ r : Fin (polarDoubleDim nS nT), polarDoubleE nS nT r c = 1 := by
  obtain ⟨hmid, htot⟩ := nat_mul_sub_four_add nS nT hnT
  have hd3 : 3 ≤ polarDoubleDim nS nT := by rw [polarDoubleDim_def]; omega
  have hdtail : polarDoubleDim nS nT = (3 + nS * (nT - 4)) + 3 := by
    rw [polarDoubleDim_def]; omega
  by_cases hc₁ : c.1 < 2 * nS
  · have hhead := sum_fin_head_three hd3 (fun r ↦ polarDoubleE nS nT r c)
      fun r hr ↦ polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega)
    rw [hhead]
    have hsum : ∑ l : Fin 3, polarDoubleE nS nT ⟨l.1, by omega⟩ c =
        ∑ l : Fin 3, polarBarE nS l ⟨c.1, hc₁⟩ :=
      Finset.sum_congr rfl fun l _ ↦ polarDoubleE_botBlock _ c l.2 hc₁
    rw [hsum]; exact polarBarE_colSum _
  · by_cases hc₂ : c.1 < nS * (nT - 2)
    · let r0 : Fin (polarDoubleDim nS nT) :=
        ⟨c.1 - 2 * nS + 3, by rw [polarDoubleDim_def]; omega⟩
      rw [Finset.sum_eq_single r0]
      · rw [polarDoubleE_midBlock r0 c (by dsimp [r0]; omega) (by omega),
          ite_eq_left (by dsimp [r0]; omega)]
      · intro r _ hne
        by_cases hr : 3 ≤ r.1 ∧ r.1 < 3 + nS * (nT - 4)
        · rw [polarDoubleE_midBlock r c hr (by omega),
            ite_eq_right fun h ↦ hne (Fin.ext (by dsimp [r0]; omega))]
        · exact polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    · have htail := sum_fin_tail_three hdtail (fun r ↦ polarDoubleE nS nT r c)
        fun r hr ↦ polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega)
      rw [htail]
      have hsum : ∑ l : Fin 3, polarDoubleE nS nT ⟨3 + nS * (nT - 4) + l.1, by omega⟩ c =
          ∑ l : Fin 3, polarTopBarE nS l ⟨c.1 - nS * (nT - 2), by omega⟩ :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [polarDoubleE_topBlock hnT _ c (by dsimp; omega) (by omega)]
          congr 1; ext; simp
      rw [hsum]; exact polarTopBarE_colSum _

theorem polarDoubleE_vecMul_injective {nS nT : ℕ} (hnS : 3 ≤ nS) (hnT : 4 ≤ nT) :
    Function.Injective (polarDoubleE nS nT).vecMul := by
  obtain ⟨hmid, htot⟩ := nat_mul_sub_four_add nS nT hnT
  have hd3 : 3 ≤ polarDoubleDim nS nT := by rw [polarDoubleDim_def]; omega
  have hdtail : polarDoubleDim nS nT = (3 + nS * (nT - 4)) + 3 := by
    rw [polarDoubleDim_def]; omega
  intro w₁ w₂ hw
  have hdiff : (polarDoubleE nS nT).vecMul (w₁ - w₂) = 0 := by
    rw [Matrix.sub_vecMul]
    exact sub_eq_zero.mpr hw
  let w := w₁ - w₂
  change (polarDoubleE nS nT).vecMul w = 0 at hdiff
  have hmid_zero : ∀ r : Fin (polarDoubleDim nS nT),
      3 ≤ r.1 → r.1 < 3 + nS * (nT - 4) → w r = 0 := by
    intro r hr1 hr2
    let c0 : Fin (nS * nT) := ⟨r.1 - 3 + 2 * nS, by omega⟩
    have hc0 := congr_fun hdiff c0
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hc0
    rw [Finset.sum_eq_single r] at hc0
    · rw [polarDoubleE_midBlock r c0 ⟨hr1, hr2⟩ (by dsimp [c0]; omega),
        ite_eq_left (by dsimp [c0]; omega), mul_one] at hc0
      exact hc0
    · intro r' _ hne
      by_cases hr' : 3 ≤ r'.1 ∧ r'.1 < 3 + nS * (nT - 4)
      · rw [polarDoubleE_midBlock r' c0 hr' (by dsimp [c0]; omega),
          ite_eq_right fun h ↦ hne (Fin.ext (by dsimp [c0] at h; omega)), mul_zero]
      · rw [polarDoubleE_eq_zero_of_outside r' c0 (by dsimp [c0]; omega) (by omega)
          (by dsimp [c0]; omega), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbot_zero : ∀ l : Fin 3, w ⟨l.1, by rw [polarDoubleDim_def]; omega⟩ = 0 := by
    let v : Fin 3 → ℝ := fun l ↦ w ⟨l.1, by rw [polarDoubleDim_def]; omega⟩
    have hv : (polarBarE nS).vecMul v = 0 := by
      ext k
      have hk := congr_fun hdiff ⟨k.1, by omega⟩
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hk ⊢
      have hhead := sum_fin_head_three hd3
        (fun r ↦ w r * polarDoubleE nS nT r ⟨k.1, by omega⟩)
        fun r hr ↦ by
          have hk_lt : k.1 < 2 * nS := k.2
          rw [polarDoubleE_eq_zero_of_outside r _ (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega), mul_zero]
      rw [hhead] at hk
      exact (Finset.sum_congr rfl fun l _ ↦ by
        dsimp [v]; rw [polarDoubleE_botBlock _ _ l.2 k.2]).trans hk
    have hv0 := polarBarE_vecMul_injective hnS (hv.trans (Matrix.zero_vecMul _).symm)
    intro l; exact congr_fun hv0 l
  have htop_zero : ∀ l : Fin 3,
      w ⟨3 + nS * (nT - 4) + l.1, by rw [polarDoubleDim_def]; omega⟩ = 0 := by
    let v : Fin 3 → ℝ := fun l ↦
      w ⟨3 + nS * (nT - 4) + l.1, by rw [polarDoubleDim_def]; omega⟩
    have hv : (polarTopBarE nS).vecMul v = 0 := by
      ext k
      have hk := congr_fun hdiff ⟨nS * (nT - 2) + k.1, by omega⟩
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hk ⊢
      have htail := sum_fin_tail_three hdtail
        (fun r ↦ w r * polarDoubleE nS nT r ⟨nS * (nT - 2) + k.1, by omega⟩)
        fun r hr ↦ by
          have hk_ge : nS * (nT - 2) ≤ nS * (nT - 2) + k.1 := Nat.le_add_right _ _
          rw [polarDoubleE_eq_zero_of_outside r _ (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega), mul_zero]
      rw [htail] at hk
      exact (Finset.sum_congr rfl fun l _ ↦ by
        dsimp [v]
        rw [polarDoubleE_topBlock hnT _ _ (by dsimp; omega) (by dsimp; omega)]
        congr 1
        · congr 1
          · ext; dsimp; omega
          · ext; dsimp; omega).trans hk
    have hv0 := polarTopBarE_vecMul_injective hnS (hv.trans (Matrix.zero_vecMul _).symm)
    intro l; exact congr_fun hv0 l
  ext r
  have hrl : r.1 < nS * (nT - 4) + 6 := by rw [← polarDoubleDim_def]; exact r.2
  by_cases hr1 : r.1 < 3
  · exact sub_eq_zero.mp (hbot_zero ⟨r.1, hr1⟩)
  · by_cases hr2 : r.1 < 3 + nS * (nT - 4)
    · exact sub_eq_zero.mp (hmid_zero r (by omega) hr2)
    · have h3 : 3 + nS * (nT - 4) + (r.1 - (3 + nS * (nT - 4))) = r.1 := by omega
      have hres := htop_zero ⟨r.1 - (3 + nS * (nT - 4)), by omega⟩
      have hreq : (⟨3 + nS * (nT - 4) + (r.1 - (3 + nS * (nT - 4))),
          by rw [h3]; exact r.2⟩ : Fin (polarDoubleDim nS nT)) = r := Fin.ext h3
      rw [hreq] at hres
      exact sub_eq_zero.mp hres

theorem isDtaMatrix_polarDoubleE {nS nT : ℕ} (hnS : 3 ≤ nS) (hnT : 4 ≤ nT) :
    IsDtaMatrix (polarDoubleE nS nT) (2 * nS) := by
  obtain ⟨hmid, htot⟩ := nat_mul_sub_four_add nS nT hnT
  rw [isDtaMatrix_iff]
  refine ⟨?_, polarDoubleE_colSum hnT, polarDoubleE_nonneg, ?_⟩
  · simpa using (Matrix.rank_eq_card_iff_vecMul_injective (polarDoubleE nS nT)).mpr
      (polarDoubleE_vecMul_injective hnS hnT)
  · intro r
    by_cases hr1 : r.1 < 3
    · have hsub : (Finset.univ.filter fun c : Fin (nS * nT) ↦ polarDoubleE nS nT r c ≠ 0) ⊆
          Finset.univ.filter (fun c : Fin (nS * nT) ↦ c.1 < 2 * nS) := by
        intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        exact hc.2 (polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega))
      refine (Finset.card_le_card hsub).trans ?_
      have hle : (Finset.univ.filter (fun c : Fin (nS * nT) ↦ c.1 < 2 * nS)).card ≤
          (Finset.range (2 * nS)).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun c hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
      simpa using hle
    · by_cases hr2 : r.1 < 3 + nS * (nT - 4)
      · let c0 : Fin (nS * nT) := ⟨r.1 - 3 + 2 * nS, by omega⟩
        have hsub : (Finset.univ.filter fun c : Fin (nS * nT) ↦ polarDoubleE nS nT r c ≠ 0) ⊆
            {c0} := by
          intro c hc
          rw [Finset.mem_filter] at hc
          rw [Finset.mem_singleton]
          by_cases hc' : 2 * nS ≤ c.1 ∧ c.1 < nS * (nT - 2)
          · rw [polarDoubleE_midBlock r c (by omega) hc'] at hc
            by_cases heq : r.1 - 3 = c.1 - 2 * nS
            · exact Fin.ext (by dsimp [c0]; omega)
            · exact absurd (ite_eq_right heq) hc.2
          · exact absurd (polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega)) hc.2
        exact (Finset.card_le_card hsub).trans (by simp; omega)
      · have hsub : (Finset.univ.filter fun c : Fin (nS * nT) ↦ polarDoubleE nS nT r c ≠ 0) ⊆
            Finset.univ.filter (fun c : Fin (nS * nT) ↦ nS * (nT - 2) ≤ c.1) := by
          intro c hc
          rw [Finset.mem_filter] at hc ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hlt
          exact hc.2 (polarDoubleE_eq_zero_of_outside r c (by omega) (by omega) (by omega))
        refine (Finset.card_le_card hsub).trans ?_
        have hle : (Finset.univ.filter (fun c : Fin (nS * nT) ↦ nS * (nT - 2) ≤ c.1)).card ≤
            (Finset.range (2 * nS)).card :=
          Finset.card_le_card_of_injOn (fun c : Fin (nS * nT) ↦ c.1 - nS * (nT - 2))
            (fun c hc ↦ Finset.mem_range.mpr
              (polarDoubleE_col_sub_lt c (Finset.mem_filter.mp hc).2))
            (fun a ha b hb h ↦ Fin.ext (by
              have ha1 := (Finset.mem_filter.mp ha).2
              have hb1 := (Finset.mem_filter.mp hb).2
              dsimp at h; omega))
        simpa using hle

/-- Global double-pole smooth polar spline basis `N = E * b` (`eq:polarExtraction`). -/
noncomputable def polarDoubleBasis {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) (st : ℝ × ℝ) : ℝ :=
  tpBasisExpansion (polarDoubleE (etaTotal segS) (mdbDim segT)) (tpBasis segS segT hms) l st

theorem polarDoubleBasis_def {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) :
    polarDoubleBasis segS segT hms l = fun st ↦
      tpBasisExpansion (polarDoubleE (etaTotal segS) (mdbDim segT)) (tpBasis segS segT hms) l st :=
  by rfl

@[simp, grind =]
theorem polarDoubleBasis_apply {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) (st : ℝ × ℝ) :
    polarDoubleBasis segS segT hms l st =
      tpBasisExpansion (polarDoubleE (etaTotal segS) (mdbDim segT)) (tpBasis segS segT hms) l
        st := by rfl

theorem polarDoubleBasis_properties {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hnS : 3 ≤ etaTotal segS) (hnT : 4 ≤ mdbDim segT) :
    let d := polarDoubleDim (etaTotal segS) (mdbDim segT)
    let Ω := tpDomain segS segT
    (∀ l : Fin d, ContDiffOn ℝ 1 (polarDoubleBasis segS segT hms l) Ω) ∧
      (∀ l : Fin d, ∀ st ∈ Ω, 0 ≤ polarDoubleBasis segS segT hms l st) ∧
      (∀ st ∈ Ω, ∑ l : Fin d, polarDoubleBasis segS segT hms l st = 1) ∧
      (∀ l : Fin d, Function.support (polarDoubleBasis segS segT hms l) ⊆
        ⋃ p ∈ Finset.univ.filter (fun p : Fin (etaTotal segS) × Fin (mdbDim segT) ↦
            polarDoubleE (etaTotal segS) (mdbDim segT) l
              (tpPairToFin (etaTotal segS) (mdbDim segT) p) ≠ 0),
          Function.support (tpBasis segS segT hms p)) ∧
      LinearIndependent ℝ (fun l : Fin d ↦ Set.domRestrict Ω (polarDoubleBasis segS segT hms l)) :=
  tpDtaExtraction_properties (isDtaMatrix_polarDoubleE hnS hnT)
    (contDiffOn_tpBasis segS segT hms hmt hsegS hsegT)
    (fun p _ hst ↦ tpBasis_nonneg segS segT hms hmt hsegS hsegT p hst)
    (fun _ hst ↦ sum_tpBasis_eq_one segS segT hms hmt hsegS hsegT hst)
    (linearIndependent_tpBasis segS segT hms hmt hsegS hsegT)

theorem isPolarC1Bottom_polarDoubleBasis {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hnT : 4 ≤ mdbDim segT)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) :
    IsPolarC1Bottom segS segT hms hmt hsegT fun p ↦
      polarDoubleE (etaTotal segS) (mdbDim segT) l
        (tpPairToFin (etaTotal segS) (mdbDim segT) p) := by
  have h2le : 2 * etaTotal segS ≤ etaTotal segS * (mdbDim segT - 2) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  by_cases hl : l.1 < 3
  · refine isPolarC1Bottom_of_eq_polarBarE segS segT hms hmt hsegS hsegT _ ⟨l.1, hl⟩ ?_ ?_
    · intro i
      rw [polarDoubleE_botBlock l _ hl (by simp; omega)]
      simp only [tpPairToFin_apply, zero_mul, add_zero]
    · intro i
      rw [polarDoubleE_botBlock l _ hl (by simp; omega)]
      simp only [tpPairToFin_apply, one_mul, add_comm]
  · refine isPolarC1Bottom_of_eq_zero segS segT hms hmt hsegS hsegT _ ?_ ?_
    · intro i
      have h0 : (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨0, by omega⟩)).1 = i.1 := by
        simp [tpPairToFin_apply]
      exact polarDoubleE_eq_zero_of_outside l _ (by omega) (by omega) (by omega)
    · intro i
      have h1 : (tpPairToFin (etaTotal segS) (mdbDim segT) (i, ⟨1, by omega⟩)).1 =
          i.1 + etaTotal segS := by simp [tpPairToFin_apply]
      exact polarDoubleE_eq_zero_of_outside l _ (by omega) (by omega) (by omega)

theorem isPolarC1Top_polarDoubleBasis {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (hnT : 4 ≤ mdbDim segT)
    (l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT))) :
    IsPolarC1Top segS segT hms hmt hsegT fun p ↦
      polarDoubleE (etaTotal segS) (mdbDim segT) l
        (tpPairToFin (etaTotal segS) (mdbDim segT) p) := by
  have hetaS := etaTotal_pos segS hms hsegS
  have h2le : 2 * etaTotal segS ≤ etaTotal segS * (mdbDim segT - 2) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  have hle1 : etaTotal segS * (mdbDim segT - 2) ≤ etaTotal segS * (mdbDim segT - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hstep : mdbDim segT - 1 = (mdbDim segT - 2) + 1 := by omega
  by_cases hl : 3 + etaTotal segS * (mdbDim segT - 4) ≤ l.1
  · let l' : Fin 3 := ⟨l.1 - (3 + etaTotal segS * (mdbDim segT - 4)),
      polarDoubleE_row_sub_lt l hl⟩
    refine isPolarC1Top_of_eq_polarTopBarE segS segT hms hmt hsegS hsegT _ l' ?_ ?_
    · intro i
      have hval2 : (tpPairToFin (etaTotal segS) (mdbDim segT)
          (i, ⟨mdbDim segT - 2, by omega⟩)).1 = i.1 + etaTotal segS * (mdbDim segT - 2) := by
        rw [tpPairToFin_apply]; dsimp; rw [mul_comm]
      rw [polarDoubleE_topBlock hnT l _ hl (by omega)]
      congr 1; ext; dsimp; omega
    · intro i
      have hval1 : (tpPairToFin (etaTotal segS) (mdbDim segT)
          (i, ⟨mdbDim segT - 1, by omega⟩)).1 =
          i.1 + etaTotal segS * (mdbDim segT - 2) + etaTotal segS := by
        rw [tpPairToFin_apply]; dsimp
        rw [hstep, Nat.add_mul, one_mul, mul_comm (mdbDim segT - 2)]
        omega
      rw [polarDoubleE_topBlock hnT l _ hl (by omega)]
      congr 1; ext; dsimp; omega
  · refine isPolarC1Top_of_eq_zero segS segT hms hmt hsegS hsegT _ ?_ ?_
    · intro i
      have hval2 : (tpPairToFin (etaTotal segS) (mdbDim segT)
          (i, ⟨mdbDim segT - 2, by omega⟩)).1 = i.1 + etaTotal segS * (mdbDim segT - 2) := by
        rw [tpPairToFin_apply]; dsimp; rw [mul_comm]
      exact polarDoubleE_eq_zero_of_outside l _ (by omega) (by omega) (by omega)
    · intro i
      have hval1 : (tpPairToFin (etaTotal segS) (mdbDim segT)
          (i, ⟨mdbDim segT - 1, by omega⟩)).1 = i.1 + etaTotal segS * (mdbDim segT - 1) := by
        rw [tpPairToFin_apply]; dsimp; rw [mul_comm]
      exact polarDoubleE_eq_zero_of_outside l _ (by omega) (by omega) (by omega)

theorem polarDoubleCtrlPtExtraction {ms mt E : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (f : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)) → EuclideanSpace ℝ (Fin E))
    (g : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin E))
    (heq : ∀ st ∈ tpDomain segS segT,
      (∑ p : Fin (etaTotal segS) × Fin (mdbDim segT), tpBasis segS segT hms p st • g p) =
        ∑ l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)),
          polarDoubleBasis segS segT hms l st • f l)
    (p : Fin (etaTotal segS) × Fin (mdbDim segT)) :
    g p = ∑ l : Fin (polarDoubleDim (etaTotal segS) (mdbDim segT)),
      polarDoubleE (etaTotal segS) (mdbDim segT) l
        (tpPairToFin (etaTotal segS) (mdbDim segT) p) • f l :=
  tpControlPointExtraction (polarDoubleE (etaTotal segS) (mdbDim segT))
    (linearIndependent_tpBasis segS segT hms hmt hsegS hsegT) f g heq p

theorem polarDouble_bottom_rings_mem_convexHull {nS nT E : ℕ} (hnT : 4 ≤ nT)
    (f : Fin (polarDoubleDim nS nT) → EuclideanSpace ℝ (Fin E))
    (g : Fin nS × Fin nT → EuclideanSpace ℝ (Fin E))
    (hg : ∀ p, g p = ∑ l : Fin (polarDoubleDim nS nT),
      polarDoubleE nS nT l (tpPairToFin nS nT p) • f l)
    (i : Fin nS) {j : Fin nT} (hj : j.1 < 2) :
    let i₀ : Fin (polarDoubleDim nS nT) := ⟨0, by rw [polarDoubleDim_def]; omega⟩
    let i₁ : Fin (polarDoubleDim nS nT) := ⟨1, by rw [polarDoubleDim_def]; omega⟩
    let i₂ : Fin (polarDoubleDim nS nT) := ⟨2, by rw [polarDoubleDim_def]; omega⟩
    g (i, j) ∈ convexHull ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E))) := by
  intro i₀ i₁ i₂
  rw [hg (i, j)]
  refine sum_weights_mem_convexHull_triple _ f
    (fun r ↦ polarDoubleE_nonneg r _) (polarDoubleE_colSum hnT _) fun r h0 h1 h2 ↦ ?_
  have hr3 : 3 ≤ r.1 := by
    have hr0 : r.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
    have hr1 : r.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
    have hr2 : r.1 ≠ 2 := fun h ↦ h2 (Fin.ext h)
    omega
  have hc : (tpPairToFin nS nT (i, j)).1 < 2 * nS := by
    rw [tpPairToFin_apply]
    have hj1 : j.1 ≤ 1 := by omega
    calc
      i.1 + j.1 * nS < nS + 1 * nS := Nat.add_lt_add_of_lt_of_le i.2 (Nat.mul_le_mul_right nS hj1)
      _ = 2 * nS := by ring
  have hc2 : 2 * nS ≤ nS * (nT - 2) := by
    rw [Nat.mul_comm 2 nS]; exact Nat.mul_le_mul_left nS (by omega)
  exact polarDoubleE_eq_zero_of_outside r _ (by omega) (by omega) (by omega)

theorem polarDouble_top_rings_mem_convexHull {nS nT E : ℕ} (hnT : 4 ≤ nT)
    (f : Fin (polarDoubleDim nS nT) → EuclideanSpace ℝ (Fin E))
    (g : Fin nS × Fin nT → EuclideanSpace ℝ (Fin E))
    (hg : ∀ p, g p = ∑ l : Fin (polarDoubleDim nS nT),
      polarDoubleE nS nT l (tpPairToFin nS nT p) • f l)
    (i : Fin nS) {j : Fin nT} (hj : nT - 2 ≤ j.1) :
    let d := polarDoubleDim nS nT
    let i₀ : Fin d := ⟨d - 3, show d - 3 < d by dsimp [d]; rw [polarDoubleDim_def]; omega⟩
    let i₁ : Fin d := ⟨d - 2, show d - 2 < d by dsimp [d]; rw [polarDoubleDim_def]; omega⟩
    let i₂ : Fin d := ⟨d - 1, show d - 1 < d by dsimp [d]; rw [polarDoubleDim_def]; omega⟩
    g (i, j) ∈ convexHull ℝ ({f i₀, f i₁, f i₂} : Set (EuclideanSpace ℝ (Fin E))) := by
  intro d i₀ i₁ i₂
  rw [hg (i, j)]
  refine sum_weights_mem_convexHull_triple _ f
    (fun r ↦ polarDoubleE_nonneg r _) (polarDoubleE_colSum hnT _) fun r h0 h1 h2 ↦ ?_
  have hrlt : r.1 < 3 + nS * (nT - 4) := by
    have hd : d = 3 + nS * (nT - 4) + 3 := by dsimp [d]; rw [polarDoubleDim_def]; omega
    have hr0 : r.1 ≠ d - 3 := fun h ↦ h0 (Fin.ext h)
    have hr1 : r.1 ≠ d - 2 := fun h ↦ h1 (Fin.ext h)
    have hr2 : r.1 ≠ d - 1 := fun h ↦ h2 (Fin.ext h)
    have hrl := r.2
    change r.1 < d at hrl
    omega
  have hcge : nS * (nT - 2) ≤ (tpPairToFin nS nT (i, j)).1 := by
    rw [tpPairToFin_apply]
    have hle : nS * (nT - 2) ≤ j.1 * nS := by
      rw [Nat.mul_comm nS]; exact Nat.mul_le_mul_right nS hj
    dsimp; omega
  have hc2 : 2 * nS ≤ nS * (nT - 2) := by
    rw [Nat.mul_comm 2 nS]; exact Nat.mul_le_mul_left nS (by omega)
  exact polarDoubleE_eq_zero_of_outside r _ (by omega) (by omega) (by omega)

end Papers.arxiv_2012_03229
