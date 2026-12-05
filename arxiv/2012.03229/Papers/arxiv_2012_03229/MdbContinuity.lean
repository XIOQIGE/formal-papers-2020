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

public import Papers.arxiv_2012_03229.MdbSplines

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Smoothness, Spanning, and DTA Compatibility of Multi-Degree Splines

Completes Section 2.2 of `arXiv:2012.03229` on top of `Papers.arxiv-2012.03229.MdbSplines`:

1. **Transpose join invariance (`eq:C1-condition`)**: `extractMat_transpose_mulVec_*`,
   `extractMatPer_transpose_mulVec_*`, `isC1JoinCoeffs_extractMat_transpose`,
   `isC1JoinCoeffs_extractMatPer_transpose`, and `isPeriodicSeamCoeffs_extractMatPer_transpose`.
2. **DTA compatibility & spanning (`thm:univariate_dta_compatibility`)**:
   `mdbSplineBasis_mem`, `mdbPeriodicBasis_mem`, `mdbSplineBasis_spans`,
   `mdbPeriodicBasis_spans`, `thm_univariate_dta_compatibility`, and
   `thm_univariate_dta_compatibility_periodic`.
3. **Symmetric weights & control-point extraction (`rmk:simple-betas`,
   `eq:mdbControlPointExtraction`)**: `rmk_simple_betas`, `mdbControlPointExtraction`, and
   `mdbControlPointExtractionPer`.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 2.2 (`conics_2d.tex:223-267`): `isC1JoinCoeffs_extractMat_transpose`,
  `mdbSplineBasis_spans`, `mdbPeriodicBasis_spans`, `thm_univariate_dta_compatibility`,
  `thm_univariate_dta_compatibility_periodic`.
* Section 2.2 (`conics_2d.tex:273-301`): `rmk_simple_betas`, `mdbControlPointExtraction`,
  `mdbControlPointExtractionPer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-! ### 1. Transpose Action of `extractMat` and `extractMatPer` -/

theorem extractMat_transpose_mulVec_left {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (a : Fin (mdbDim seg) → ℝ) :
    ((extractMat seg)ᵀ *ᵥ a) ⟨0, by have := three_le_totalDim seg hm hseg; omega⟩ =
      a ⟨0, by rw [mdbDim_def]; omega⟩ := by
  have heta := etaTotal_pos seg hm hseg
  rw [Matrix.mulVec, dotProduct]
  let r0 : Fin (mdbDim seg) := ⟨0, by rw [mdbDim_def]; omega⟩
  rw [Finset.sum_eq_single r0]
  · simp [extractMat_apply, r0]
  · intro r _ hne
    have hr0 : r.1 ≠ 0 := fun h ↦ hne (Fin.ext (by simpa [r0] using h))
    rw [Matrix.transpose_apply, extractMat_apply]
    have h1 : ¬ (r.1 = 0 ∧ (0 : ℕ) = 0) := by intro h; exact hr0 h.1
    have h2 : ¬ (r.1 = etaTotal seg + 1 ∧ (0 : ℕ) + 1 = totalDim seg) := by
      have := three_le_totalDim seg hm hseg; omega
    have h3 : ¬ (0 < (0 : ℕ) ∧ (0 : ℕ) + 1 < totalDim seg) := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases hrMid : 0 < r.1 ∧ r.1 ≤ etaTotal seg
    · rw [dite_eq_left hrMid, dite_eq_right h3, zero_mul]
    · rw [dite_eq_right hrMid, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem extractMat_transpose_mulVec_right {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (a : Fin (mdbDim seg) → ℝ) :
    ((extractMat seg)ᵀ *ᵥ a) ⟨totalDim seg - 1, by
        have := three_le_totalDim seg hm hseg; omega⟩ =
      a ⟨etaTotal seg + 1, by rw [mdbDim_def]; omega⟩ := by
  have h3 := three_le_totalDim seg hm hseg
  have heta := etaTotal_pos seg hm hseg
  rw [Matrix.mulVec, dotProduct]
  let rLast : Fin (mdbDim seg) := ⟨etaTotal seg + 1, by rw [mdbDim_def]; omega⟩
  rw [Finset.sum_eq_single rLast]
  · rw [Matrix.transpose_apply, extractMat_apply]
    have h1 : ¬ (rLast.1 = 0 ∧ totalDim seg - 1 = 0) := by dsimp [rLast]; omega
    have h2 : rLast.1 = etaTotal seg + 1 ∧ totalDim seg - 1 + 1 = totalDim seg := by
      dsimp [rLast]; omega
    rw [ite_eq_right h1, ite_eq_left h2, one_mul]
  · intro r _ hne
    have hrL : r.1 ≠ etaTotal seg + 1 := fun h ↦ hne (Fin.ext (by simpa [rLast] using h))
    rw [Matrix.transpose_apply, extractMat_apply]
    have h1 : ¬ (r.1 = 0 ∧ totalDim seg - 1 = 0) := by omega
    have h2 : ¬ (r.1 = etaTotal seg + 1 ∧ totalDim seg - 1 + 1 = totalDim seg) := by
      intro h; exact hrL h.1
    have h3' : ¬ (0 < totalDim seg - 1 ∧ totalDim seg - 1 + 1 < totalDim seg) := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases hrMid : 0 < r.1 ∧ r.1 ≤ etaTotal seg
    · rw [dite_eq_left hrMid, dite_eq_right h3', zero_mul]
    · rw [dite_eq_right hrMid, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem extractMat_transpose_mulVec_interior {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (a : Fin (mdbDim seg) → ℝ) (c : Fin (totalDim seg))
    (hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg) :
    ((extractMat seg)ᵀ *ᵥ a) c =
      ∑ r' : Fin (etaTotal seg),
        extractInterior seg r' ⟨c.1 - 1, by omega⟩ * a ⟨r'.1 + 1, by rw [mdbDim_def]; omega⟩ := by
  have heta := etaTotal_pos seg hm hseg
  rw [Matrix.mulVec, dotProduct]
  let r0 : Fin (mdbDim seg) := ⟨0, by rw [mdbDim_def]; omega⟩
  let rLast : Fin (mdbDim seg) := ⟨etaTotal seg + 1, by rw [mdbDim_def]; omega⟩
  have hr0_ne : r0 ≠ rLast := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [r0, rLast] at hv; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr0_ne.symm, Finset.mem_univ rLast⟩)]
  have hz0 : (extractMat seg)ᵀ c r0 * a r0 = 0 := by
    rw [Matrix.transpose_apply, extractMat_apply]
    have h1 : ¬ (r0.1 = 0 ∧ c.1 = 0) := by omega
    have h2 : ¬ (r0.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg) := by dsimp [r0]; omega
    have h3 : ¬ (0 < r0.1 ∧ r0.1 ≤ etaTotal seg) := by dsimp [r0]; omega
    rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right h3, zero_mul]
  have hzL : (extractMat seg)ᵀ c rLast * a rLast = 0 := by
    rw [Matrix.transpose_apply, extractMat_apply]
    have h1 : ¬ (rLast.1 = 0 ∧ c.1 = 0) := by dsimp [rLast]; omega
    have h2 : ¬ (rLast.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg) := by omega
    have h3 : ¬ (0 < rLast.1 ∧ rLast.1 ≤ etaTotal seg) := by dsimp [rLast]; omega
    rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right h3, zero_mul]
  rw [hz0, hzL, zero_add, zero_add]
  refine Finset.sum_bij (fun r hr ↦ ⟨r.1 - 1, by
    have hrL : r ≠ rLast := (Finset.mem_erase.mp hr).1
    have hr2 : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
    have : r.1 ≠ etaTotal seg + 1 := fun hL ↦ hrL (Fin.ext hL)
    omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      have ha₁0 : a₁ ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₁).2).1
      have ha₂0 : a₂ ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₂).2).1
      have h1 : 0 < a₁.1 := Nat.pos_of_ne_zero fun h0 ↦ ha₁0 (Fin.ext h0)
      have h2 : 0 < a₂.1 := Nat.pos_of_ne_zero fun h0 ↦ ha₂0 (Fin.ext h0)
      exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    (fun r' _ ↦ by
      refine ⟨⟨r'.1 + 1, by rw [mdbDim_def]; omega⟩,
        Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩, ?_⟩
      · intro h; have hv := congrArg Fin.val h; dsimp [rLast] at hv; omega
      · intro h; have hv := congrArg Fin.val h; dsimp [r0] at hv; omega
      · exact Fin.ext (by simp))
    (fun r hr ↦ ?_)
  have hr0' : r ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  have hrL' : r ≠ rLast := (Finset.mem_erase.mp hr).1
  have hrMid : 0 < r.1 ∧ r.1 ≤ etaTotal seg := by
    refine ⟨Nat.pos_of_ne_zero fun h0 ↦ hr0' (Fin.ext h0), ?_⟩
    have hr2 : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
    have : r.1 ≠ etaTotal seg + 1 := fun hL ↦ hrL' (Fin.ext hL)
    omega
  rw [Matrix.transpose_apply, extractMat_apply]
  have h1 : ¬ (r.1 = 0 ∧ c.1 = 0) := by omega
  have h2 : ¬ (r.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg) := by omega
  rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left hrMid, dite_eq_left hc]
  have hr_lt : r.1 - 1 + 1 < mdbDim seg := by
    have hm_eq : mdbDim seg = etaTotal seg + 2 := mdbDim_def seg
    have hr2 : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
    omega
  have hr_eq : (⟨r.1 - 1 + 1, hr_lt⟩ : Fin (mdbDim seg)) = r := Fin.ext (by dsimp; omega)
  rw [hr_eq]

theorem extractMatPer_transpose_mulVec_interior {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (a : Fin (etaTotal seg) → ℝ) (c : Fin (totalDim seg))
    (hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg) :
    ((extractMatPer seg hm)ᵀ *ᵥ a) c =
      ∑ r : Fin (etaTotal seg), extractInterior seg r ⟨c.1 - 1, by omega⟩ * a r := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_apply, extractMatPer_apply, dite_eq_left hc]

theorem extractMatPer_transpose_mulVec_boundary {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (a : Fin (etaTotal seg) → ℝ) (c : Fin (totalDim seg))
    (hc : ¬ (0 < c.1 ∧ c.1 + 1 < totalDim seg)) :
    ((extractMatPer seg hm)ᵀ *ᵥ a) c =
      let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
      let α := segAlpha seg iLast
      let β := segBetaPer seg hm iLast
      (β / (α + β)) * a ⟨0, etaTotal_pos seg hm hseg⟩ +
        (α / (α + β)) * a ⟨etaTotal seg - 1, by have := etaTotal_pos seg hm hseg; omega⟩ := by
  have heta := etaTotal_pos seg hm hseg
  let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  let α := segAlpha seg iLast
  let β := segBetaPer seg hm iLast
  let r0 : Fin (etaTotal seg) := ⟨0, heta⟩
  let rL : Fin (etaTotal seg) := ⟨etaTotal seg - 1, by omega⟩
  rw [Matrix.mulVec, dotProduct]
  simp_rw [Matrix.transpose_apply, extractMatPer_apply, dite_eq_right hc, add_mul,
    Finset.sum_add_distrib]
  have h1 : ∑ r : Fin (etaTotal seg), (if r.1 = 0 then β / (α + β) else 0) * a r =
      (β / (α + β)) * a r0 := by
    rw [Finset.sum_eq_single r0]
    · simp [r0, iLast, α, β]
    · intro r _ hne
      have hr0 : r.1 ≠ 0 := fun h ↦ hne (Fin.ext (by simpa [r0] using h))
      rw [ite_eq_right hr0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ r : Fin (etaTotal seg),
        (if r.1 + 1 = etaTotal seg then α / (α + β) else 0) * a r =
      (α / (α + β)) * a rL := by
    rw [Finset.sum_eq_single rL]
    · have hrL : rL.1 + 1 = etaTotal seg := by dsimp [rL]; omega
      rw [ite_eq_left hrL]
    · intro r _ hne
      have hrL : r.1 + 1 ≠ etaTotal seg := fun h ↦ hne (Fin.ext (by dsimp [rL]; omega))
      rw [ite_eq_right hrL, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]

private lemma c1_join_balance {α β u v : ℝ} (ha : 0 < α) (hb : 0 < β) :
    let m := (α / (α + β)) * u + (β / (α + β)) * v
    α * (m - u) = β * (v - m) := by
  have hab : α + β ≠ 0 := ne_of_gt (add_pos ha hb)
  dsimp only
  field_simp [hab]
  ring

private lemma globalCol_join_mid {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) {i : Fin m} (hi : i.1 + 1 < m) :
    let iNext : Fin m := ⟨i.1 + 1, hi⟩
    let d := (seg i).dim
    (0 < (globalCol seg i ⟨d - 2, by have := (hseg i).three_le_dim; omega⟩).1 ∧
      (globalCol seg i ⟨d - 2, by have := (hseg i).three_le_dim; omega⟩).1 + 1 <
        totalDim seg) ∧
    (0 < (globalCol seg i ⟨d - 1, by have := (hseg i).three_le_dim; omega⟩).1 ∧
      (globalCol seg i ⟨d - 1, by have := (hseg i).three_le_dim; omega⟩).1 + 1 <
        totalDim seg) ∧
    (0 < (globalCol seg iNext ⟨0, by have := (hseg iNext).three_le_dim; omega⟩).1 ∧
      (globalCol seg iNext ⟨0, by have := (hseg iNext).three_le_dim; omega⟩).1 + 1 <
        totalDim seg) ∧
    (0 < (globalCol seg iNext ⟨1, by have := (hseg iNext).three_le_dim; omega⟩).1 ∧
      (globalCol seg iNext ⟨1, by have := (hseg iNext).three_le_dim; omega⟩).1 + 1 <
        totalDim seg) := by
  intro iNext d
  have hi3 := (hseg i).three_le_dim
  have hiN3 := (hseg iNext).three_le_dim
  have hle : cumDim seg (iNext.1 + 1) ≤ totalDim seg := cumDim_le_totalDim seg _
  rw [cumDim_succ] at hle
  have hsucc : cumDim seg (i.1 + 1) = cumDim seg i.1 + d := cumDim_succ seg i
  have h1 : cumDim seg iNext.1 = cumDim seg (i.1 + 1) := rfl
  simp only [globalCol_val]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩⟩

private lemma extractInterior_transpose_join {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) (a : Fin (etaTotal seg) → ℝ) {i : Fin m} (hi : i.1 + 1 < m)
    {c₁ c₂ c₃ c₄ : Fin (totalDim seg - 2)}
    (hc1 : c₁.1 + 1 = cumDim seg i.1 + ((seg i).dim - 2))
    (hc2 : c₂.1 + 1 = cumDim seg (i.1 + 1) - 1)
    (hc3 : c₃.1 + 1 = cumDim seg (i.1 + 1))
    (hc4 : c₄.1 + 1 = cumDim seg (i.1 + 1) + 1) :
    let f₁ := ∑ r : Fin (etaTotal seg), extractInterior seg r c₁ * a r
    let f₂ := ∑ r : Fin (etaTotal seg), extractInterior seg r c₂ * a r
    let f₃ := ∑ r : Fin (etaTotal seg), extractInterior seg r c₃ * a r
    let f₄ := ∑ r : Fin (etaTotal seg), extractInterior seg r c₄ * a r
    f₂ = f₃ ∧ segAlpha seg i * (f₂ - f₁) = segBeta seg i * (f₄ - f₃) := by
  intro f₁ f₂ f₃ f₄
  let iNext : Fin m := ⟨i.1 + 1, hi⟩
  have hi3 := (hseg i).three_le_dim
  have hiN3 := (hseg iNext).three_le_dim
  let jLast : Fin ((seg i).dim - 2) := ⟨(seg i).dim - 3, by omega⟩
  let jZero : Fin ((seg iNext).dim - 2) := ⟨0, by omega⟩
  have hlt := (eta_lt_etaTotal_of_lt seg hseg hi).2
  have hf1_eq : f₁ = a ⟨eta seg (i.1 + 1) - 1, by omega⟩ := by
    have hc1' : c₁.1 = cumDim seg i.1 + jLast.1 := by dsimp [jLast]; omega
    have hdot := extractInterior_col_dot_interior seg hseg a i jLast c₁ hc1'
    dsimp only [f₁]; rw [hdot]
    congr 1; ext; dsimp [jLast]; rw [eta_succ]; omega
  have hf4_eq : f₄ = a ⟨eta seg (i.1 + 1), hlt⟩ := by
    have hc4' : c₄.1 = cumDim seg iNext.1 + jZero.1 := by
      dsimp [jZero]; change c₄.1 = cumDim seg (i.1 + 1) + 0; omega
    have hdot := extractInterior_col_dot_interior seg hseg a iNext jZero c₄ hc4'
    dsimp only [f₄]; rw [hdot]; congr 1
  have hf2_eq : f₂ =
      (segAlpha seg i / (segAlpha seg i + segBeta seg i)) * a ⟨eta seg (i.1 + 1) - 1, by omega⟩ +
        (segBeta seg i / (segAlpha seg i + segBeta seg i)) * a ⟨eta seg (i.1 + 1), hlt⟩ :=
    extractInterior_col_dot_join seg hseg a hi c₂ (Or.inl hc2)
  have hf3_eq : f₃ =
      (segAlpha seg i / (segAlpha seg i + segBeta seg i)) * a ⟨eta seg (i.1 + 1) - 1, by omega⟩ +
        (segBeta seg i / (segAlpha seg i + segBeta seg i)) * a ⟨eta seg (i.1 + 1), hlt⟩ :=
    extractInterior_col_dot_join seg hseg a hi c₃ (Or.inr hc3)
  refine ⟨hf2_eq.trans hf3_eq.symm, ?_⟩
  rw [hf1_eq, hf2_eq, hf3_eq, hf4_eq]
  exact c1_join_balance (segAlpha_pos seg hseg i) (segBeta_pos seg hseg hi)

/-- Every vector `(extractMat seg)ᵀ *ᵥ a` satisfies `IsC1JoinCoeffs`. -/
theorem isC1JoinCoeffs_extractMat_transpose {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (a : Fin (mdbDim seg) → ℝ) :
    IsC1JoinCoeffs seg hseg ((extractMat seg)ᵀ *ᵥ a) := by
  rw [isC1JoinCoeffs_iff]
  intro i hi
  dsimp only
  obtain ⟨hm1, hm2, hm3, hm4⟩ := globalCol_join_mid seg hseg hi
  rw [extractMat_transpose_mulVec_interior seg hm hseg a _ hm1,
    extractMat_transpose_mulVec_interior seg hm hseg a _ hm2,
    extractMat_transpose_mulVec_interior seg hm hseg a _ hm3,
    extractMat_transpose_mulVec_interior seg hm hseg a _ hm4]
  have hi3 := (hseg i).three_le_dim
  have hiN3 := (hseg ⟨i.1 + 1, hi⟩).three_le_dim
  have h1 := globalCol_val seg i ⟨(seg i).dim - 2, by omega⟩
  have h2 := globalCol_val seg i ⟨(seg i).dim - 1, by omega⟩
  have h3 := globalCol_val seg ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩
  have h4 := globalCol_val seg ⟨i.1 + 1, hi⟩ ⟨1, by omega⟩
  dsimp at h1 h2 h3 h4
  have hsucc := cumDim_succ seg i
  have hm1_val := hm1.1; have hm2_val := hm2.1; have hm3_val := hm3.1; have hm4_val := hm4.1
  exact extractInterior_transpose_join seg hseg
    (fun r' ↦ a ⟨r'.1 + 1, by rw [mdbDim_def]; have := r'.2; omega⟩) hi
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

/-- Every vector `(extractMatPer seg hm)ᵀ *ᵥ a` satisfies `IsC1JoinCoeffs`. -/
theorem isC1JoinCoeffs_extractMatPer_transpose {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (a : Fin (etaTotal seg) → ℝ) :
    IsC1JoinCoeffs seg hseg ((extractMatPer seg hm)ᵀ *ᵥ a) := by
  rw [isC1JoinCoeffs_iff]
  intro i hi
  dsimp only
  obtain ⟨hm1, hm2, hm3, hm4⟩ := globalCol_join_mid seg hseg hi
  rw [extractMatPer_transpose_mulVec_interior seg hm a _ hm1,
    extractMatPer_transpose_mulVec_interior seg hm a _ hm2,
    extractMatPer_transpose_mulVec_interior seg hm a _ hm3,
    extractMatPer_transpose_mulVec_interior seg hm a _ hm4]
  have hi3 := (hseg i).three_le_dim
  have hiN3 := (hseg ⟨i.1 + 1, hi⟩).three_le_dim
  have h1 := globalCol_val seg i ⟨(seg i).dim - 2, by omega⟩
  have h2 := globalCol_val seg i ⟨(seg i).dim - 1, by omega⟩
  have h3 := globalCol_val seg ⟨i.1 + 1, hi⟩ ⟨0, by omega⟩
  have h4 := globalCol_val seg ⟨i.1 + 1, hi⟩ ⟨1, by omega⟩
  dsimp at h1 h2 h3 h4
  have hsucc := cumDim_succ seg i
  have hm1_val := hm1.1; have hm2_val := hm2.1; have hm3_val := hm3.1; have hm4_val := hm4.1
  exact extractInterior_transpose_join seg hseg a hi
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

/-- Every vector `(extractMatPer seg hm)ᵀ *ᵥ a` satisfies the periodic seam condition. -/
theorem isPeriodicSeamCoeffs_extractMatPer_transpose {m : ℕ} (seg : Fin m → NurbsSegment)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) (a : Fin (etaTotal seg) → ℝ) :
    IsPeriodicSeamCoeffs seg hm hseg ((extractMatPer seg hm)ᵀ *ᵥ a) := by
  rw [isPeriodicSeamCoeffs_iff]
  intro iLast iZero dLast
  have h3 := three_le_totalDim seg hm hseg
  have heta := etaTotal_pos seg hm hseg
  have hdL3 : 3 ≤ dLast := (hseg iLast).three_le_dim
  have hdZ3 : 3 ≤ (seg iZero).dim := (hseg iZero).three_le_dim
  have hcumL : cumDim seg iLast.1 + dLast = totalDim seg := by
    have hsucc := cumDim_succ seg iLast
    have hm1 : iLast.1 + 1 = m := by dsimp [iLast]; omega
    rw [hm1, ← totalDim_def] at hsucc
    exact hsucc.symm
  have h0 : cumDim seg iZero.1 = 0 := cumDim_zero seg
  have hg1 : (globalCol seg iLast ⟨dLast - 2, by omega⟩).1 = cumDim seg iLast.1 + (dLast - 2) :=
    globalCol_val _ _ _
  have hg2 : (globalCol seg iLast ⟨dLast - 1, by omega⟩).1 = cumDim seg iLast.1 + (dLast - 1) :=
    globalCol_val _ _ _
  have hg3 : (globalCol seg iZero ⟨0, by omega⟩).1 = cumDim seg iZero.1 := by
    simpa only [add_zero] using globalCol_val seg iZero ⟨0, by omega⟩
  have hg4 : (globalCol seg iZero ⟨1, by omega⟩).1 = cumDim seg iZero.1 + 1 :=
    globalCol_val _ _ _
  have hm1 : 0 < (globalCol seg iLast ⟨dLast - 2, by omega⟩).1 ∧
      (globalCol seg iLast ⟨dLast - 2, by omega⟩).1 + 1 < totalDim seg := by omega
  have hm4 : 0 < (globalCol seg iZero ⟨1, by omega⟩).1 ∧
      (globalCol seg iZero ⟨1, by omega⟩).1 + 1 < totalDim seg := by omega
  have hnot2 : ¬ (0 < (globalCol seg iLast ⟨dLast - 1, by omega⟩).1 ∧
      (globalCol seg iLast ⟨dLast - 1, by omega⟩).1 + 1 < totalDim seg) := by omega
  have hnot3 : ¬ (0 < (globalCol seg iZero ⟨0, by omega⟩).1 ∧
      (globalCol seg iZero ⟨0, by omega⟩).1 + 1 < totalDim seg) := by omega
  rw [extractMatPer_transpose_mulVec_interior seg hm a _ hm1,
    extractMatPer_transpose_mulVec_boundary seg hm hseg a _ hnot2,
    extractMatPer_transpose_mulVec_boundary seg hm hseg a _ hnot3,
    extractMatPer_transpose_mulVec_interior seg hm a _ hm4]
  let jL : Fin ((seg iLast).dim - 2) := ⟨(seg iLast).dim - 3, by omega⟩
  have hc1 : (⟨(globalCol seg iLast ⟨dLast - 2, by omega⟩).1 - 1, by omega⟩ :
      Fin (totalDim seg - 2)).1 = cumDim seg iLast.1 + jL.1 := by dsimp [jL]; omega
  have hf1_eq : (∑ r : Fin (etaTotal seg), extractInterior seg r
      ⟨(globalCol seg iLast ⟨dLast - 2, by omega⟩).1 - 1, by omega⟩ * a r) =
      a ⟨etaTotal seg - 1, by omega⟩ := by
    rw [extractInterior_col_dot_interior seg hseg a iLast jL _ hc1]
    congr 1; ext
    have heta_succ := eta_succ seg iLast
    have him : iLast.1 + 1 = m := by dsimp [iLast]; omega
    rw [him, ← etaTotal_def] at heta_succ
    dsimp [jL]; omega
  let jZ : Fin ((seg iZero).dim - 2) := ⟨0, by omega⟩
  have hc4 : (⟨(globalCol seg iZero ⟨1, by omega⟩).1 - 1, by omega⟩ :
      Fin (totalDim seg - 2)).1 = cumDim seg iZero.1 + jZ.1 := by dsimp [jZ]; omega
  have hf4_eq : (∑ r : Fin (etaTotal seg), extractInterior seg r
      ⟨(globalCol seg iZero ⟨1, by omega⟩).1 - 1, by omega⟩ * a r) = a ⟨0, heta⟩ := by
    rw [extractInterior_col_dot_interior seg hseg a iZero jZ _ hc4]
    congr 1; ext; dsimp [jZ, iZero]; simp
  refine ⟨rfl, ?_⟩
  rw [hf1_eq, hf4_eq]
  have hbal := c1_join_balance (segAlpha_pos seg hseg iLast) (segBetaPer_pos seg hm hseg iLast)
    (u := a ⟨etaTotal seg - 1, by omega⟩) (v := a ⟨0, heta⟩)
  dsimp only at hbal
  linear_combination hbal

/-! ### 2. Basis Membership, Spanning, and `thm:univariate_dta_compatibility` -/

theorem mdbSplineBasis_mem {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (i : Fin (mdbDim seg)) :
    mdbSplineBasis seg origin i ∈ mdbSplineSpace seg origin := by
  rw [mem_mdbSplineSpace_iff]
  let a : Fin (mdbDim seg) → ℝ := fun k ↦ if k = i then 1 else 0
  have hfun : mdbSplineBasis seg origin i =
      fun x ↦ ∑ K : Fin (totalDim seg),
        ((extractMat seg)ᵀ *ᵥ a) K * piecewiseBasis seg origin K x := by
    ext x
    rw [← basisExpansion_eq_sum_transpose (extractMat seg) (piecewiseBasis seg origin) a x]
    rw [Finset.sum_eq_single i]
    · simp [a, mdbSplineBasis_apply]
    · intro k _ hne; simp [a, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfun]
  have hc1 : IsC1JoinCoeffs seg hseg ((extractMat seg)ᵀ *ᵥ a) :=
    isC1JoinCoeffs_extractMat_transpose seg hm hseg a
  refine ⟨contDiffOn_piecewiseComb_of_join seg origin hm hseg hc1, fun l ↦ ?_⟩
  rw [mem_segNurbsSpace_iff]
  refine ⟨fun j ↦ ((extractMat seg)ᵀ *ᵥ a) (globalCol seg l j), fun u hu ↦ ?_⟩
  have hphi : segPhi seg origin l u ∈ Set.Icc (segLeft seg origin l) (segRight seg origin l) := by
    rw [segPhi_apply, segRight_def]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hval : ∀ i' : Fin m, ∀ hi' : i'.1 + 1 < m,
      ((extractMat seg)ᵀ *ᵥ a) (globalCol seg i'
        ⟨(seg i').dim - 1, by have := (hseg i').three_le_dim; omega⟩) =
      ((extractMat seg)ᵀ *ᵥ a) (globalCol seg ⟨i'.1 + 1, hi'⟩
        ⟨0, by have := (hseg ⟨i'.1 + 1, hi'⟩).three_le_dim; omega⟩) :=
    fun i' hi' ↦ ((isC1JoinCoeffs_iff _ _ _).mp hc1 i' hi').1
  dsimp only
  rw [piecewiseComb_eq_segment_on_Icc seg origin hseg hval l hphi]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [segPhi_apply]; congr 2; ring

theorem mdbPeriodicBasis_mem {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (i : Fin (etaTotal seg)) :
    mdbPeriodicBasis seg origin hm i ∈ mdbPeriodicSplineSpace seg origin hm hseg := by
  rw [mem_mdbPeriodicSplineSpace_iff, mem_mdbSplineSpace_iff]
  let a : Fin (etaTotal seg) → ℝ := fun k ↦ if k = i then 1 else 0
  have hfun : mdbPeriodicBasis seg origin hm i =
      fun x ↦ ∑ K : Fin (totalDim seg),
        ((extractMatPer seg hm)ᵀ *ᵥ a) K * piecewiseBasis seg origin K x := by
    ext x
    rw [← basisExpansion_eq_sum_transpose (extractMatPer seg hm) (piecewiseBasis seg origin) a x]
    rw [Finset.sum_eq_single i]
    · simp [a, mdbPeriodicBasis_apply]
    · intro k _ hne; simp [a, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfun]
  have hc1 := isC1JoinCoeffs_extractMatPer_transpose seg hm hseg a
  have hseam := isPeriodicSeamCoeffs_extractMatPer_transpose seg hm hseg a
  have hcd := contDiffOn_piecewiseComb_of_join seg origin hm hseg hc1
  have hseg_mem : ∀ l : Fin m, (fun u ↦ ∑ K : Fin (totalDim seg),
      ((extractMatPer seg hm)ᵀ *ᵥ a) K * piecewiseBasis seg origin K (segPhi seg origin l u)) ∈
      segNurbsSpace (seg l) := by
    intro l
    rw [mem_segNurbsSpace_iff]
    refine ⟨fun j ↦ ((extractMatPer seg hm)ᵀ *ᵥ a) (globalCol seg l j), fun u hu ↦ ?_⟩
    have hphi : segPhi seg origin l u ∈ Set.Icc (segLeft seg origin l) (segRight seg origin l) := by
      rw [segPhi_apply, segRight_def]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hval : ∀ i' : Fin m, ∀ hi' : i'.1 + 1 < m,
        ((extractMatPer seg hm)ᵀ *ᵥ a) (globalCol seg i'
          ⟨(seg i').dim - 1, by have := (hseg i').three_le_dim; omega⟩) =
        ((extractMatPer seg hm)ᵀ *ᵥ a) (globalCol seg ⟨i'.1 + 1, hi'⟩
          ⟨0, by have := (hseg ⟨i'.1 + 1, hi'⟩).three_le_dim; omega⟩) :=
      fun i' hi' ↦ ((isC1JoinCoeffs_iff _ _ _).mp hc1 i' hi').1
    dsimp only
    rw [piecewiseComb_eq_segment_on_Icc seg origin hseg hval l hphi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [segPhi_apply]; congr 2; ring
  have hend := piecewiseComb_endpoint_derivWithin seg origin hm hseg hc1
  rw [isPeriodicSeamCoeffs_iff] at hseam
  dsimp only at hseam hend
  refine ⟨⟨hcd, hseg_mem⟩, ?_, ?_⟩
  · dsimp only; rw [hend.1, hend.2.1]; exact hseam.1.symm
  · rw [hend.2.2.1, hend.2.2.2]
    have hα : segAlpha seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ =
        (seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).rightDerivCoeff := segAlpha_def _ _
    have hβ : segBetaPer seg hm ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ =
        (seg ⟨0, hm⟩).leftDerivCoeff := by
      rw [segBetaPer_def, dite_eq_right (by dsimp; omega)]
    rw [← hα, ← hβ]; exact hseam.2.symm

/-- Every `f ∈ mdbSplineSpace seg origin` admits global piecewise-NURBS coefficients `g` matching
`f` on `composedDomain seg origin` and satisfying `IsC1JoinCoeffs seg hseg g`. -/
theorem local_coeffs_join_of_mem_mdbSplineSpace {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) {f : ℝ → ℝ}
    (hf : f ∈ mdbSplineSpace seg origin) :
    ∃ g : Fin (totalDim seg) → ℝ,
      (∀ x ∈ composedDomain seg origin,
        f x = ∑ K : Fin (totalDim seg), g K * piecewiseBasis seg origin K x) ∧
      IsC1JoinCoeffs seg hseg g := by
  rw [mem_mdbSplineSpace_iff] at hf
  obtain ⟨hfCont, hfSeg⟩ := hf
  choose c hc using fun i ↦ (mem_segNurbsSpace_iff (seg i) _).mp (hfSeg i)
  let g : Fin (totalDim seg) → ℝ := fun K ↦
    ∑ i : Fin m, ∑ j : Fin (seg i).dim, if cumDim seg i.1 + j.1 = K.1 then c i j else 0
  have hg_col : ∀ i : Fin m, ∀ j : Fin (seg i).dim, g (globalCol seg i j) = c i j := by
    intro i j
    dsimp only [g]
    rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · rw [Finset.sum_eq_single j _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp
      · intro j' _ hne
        have hne' : cumDim seg i.1 + j'.1 ≠ (globalCol seg i j).1 := by
          rw [globalCol_val]; intro h; apply hne; exact Fin.ext (by omega)
        rw [ite_eq_right hne']
    · intro i' _ hne
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have hne' : cumDim seg i'.1 + j'.1 ≠ (globalCol seg i j).1 := by
        intro h
        exact hne (globalCol_inj seg (i₁ := i') (j₁ := j') (i₂ := i) (j₂ := j)
          (Fin.ext (by rw [globalCol_val, globalCol_val]; exact h.trans (globalCol_val _ _ _)))).1
      rw [ite_eq_right hne']
  have hval : ∀ i : Fin m, ∀ hi : i.1 + 1 < m,
      g (globalCol seg i ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩) =
      g (globalCol seg ⟨i.1 + 1, hi⟩ ⟨0, by have := (hseg ⟨i.1 + 1, hi⟩).three_le_dim; omega⟩) := by
    intro i hi
    let iNext : Fin m := ⟨i.1 + 1, hi⟩
    have hjoin : segRight seg origin i = segLeft seg origin iNext :=
      segRight_eq_segLeft_succ seg origin hi
    have h1 := hc i (seg i).b ⟨(hseg i).lt_endpoints.le, le_rfl⟩
    have h2 := hc iNext (seg iNext).a ⟨le_rfl, (hseg iNext).lt_endpoints.le⟩
    rw [segPhi_right, hjoin] at h1
    rw [segPhi_left] at h2
    have hsum1 : (∑ j : Fin (seg i).dim, c i j * (seg i).basisFun j (seg i).b) =
        c i ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩ := by
      simpa only [smul_eq_mul, mul_comm] using
        ((hseg i).linearComb_hasDerivWithinAt_right (c i)).1
    have hsum2 : (∑ j : Fin (seg iNext).dim, c iNext j * (seg iNext).basisFun j (seg iNext).a) =
        c iNext ⟨0, by have := (hseg iNext).three_le_dim; omega⟩ := by
      simpa only [smul_eq_mul, mul_comm] using
        ((hseg iNext).linearComb_hasDerivWithinAt_left (c iNext)).1
    rw [hg_col, hg_col]
    linarith
  have hfx : ∀ x ∈ composedDomain seg origin,
      f x = ∑ K : Fin (totalDim seg), g K * piecewiseBasis seg origin K x := by
    intro x hx
    obtain ⟨i, hi, _⟩ := exists_unique_segment_of_mem_composedDomain seg origin hm hseg hx
    have hxIcc : x ∈ Set.Icc (segLeft seg origin i) (segRight seg origin i) := by
      rcases hi with h | h
      · exact ⟨h.1, h.2.le⟩
      · rw [h.2]; exact ⟨(segLeft_lt_segRight seg origin hseg i).le, le_rfl⟩
    rw [piecewiseComb_eq_segment_on_Icc seg origin hseg hval i hxIcc]
    have hu : x - segLeft seg origin i + (seg i).a ∈ Set.Icc (seg i).a (seg i).b := by
      rw [segRight_def] at hxIcc; exact ⟨by linarith [hxIcc.1], by linarith [hxIcc.2]⟩
    have hphi : segPhi seg origin i (x - segLeft seg origin i + (seg i).a) = x := by
      rw [segPhi_apply]; ring
    have hci := hc i (x - segLeft seg origin i + (seg i).a) hu
    rw [hphi] at hci
    rw [hci]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hg_col]
  refine ⟨g, hfx, ?_⟩
  rw [isC1JoinCoeffs_iff]
  intro i hi
  refine ⟨hval i hi, ?_⟩
  let iNext : Fin m := ⟨i.1 + 1, hi⟩
  let xjoin : ℝ := segRight seg origin i
  have hjoin : xjoin = segLeft seg origin iNext := segRight_eq_segLeft_succ seg origin hi
  have hxjoin : xjoin ∈ composedDomain seg origin := by
    rw [mem_composedDomain_iff]
    exact ⟨(origin_le_segLeft seg origin hseg i).trans
      (segLeft_lt_segRight seg origin hseg i).le, segRight_le_composedEnd seg origin hseg i⟩
  have hf_diff : DifferentiableWithinAt ℝ f (composedDomain seg origin) xjoin :=
    hfCont.differentiableOn one_ne_zero xjoin hxjoin
  have hD := hf_diff.hasDerivWithinAt
  have hD_left : HasDerivWithinAt f (derivWithin f (composedDomain seg origin) xjoin)
      (Set.Icc (segLeft seg origin i) (segRight seg origin i)) xjoin := by
    refine hD.mono fun y hy ↦ ?_
    rw [mem_composedDomain_iff]
    exact ⟨(origin_le_segLeft seg origin hseg i).trans hy.1,
      hy.2.trans (segRight_le_composedEnd seg origin hseg i)⟩
  have hD_right : HasDerivWithinAt f (derivWithin f (composedDomain seg origin) xjoin)
      (Set.Icc (segLeft seg origin iNext) (segRight seg origin iNext)) xjoin := by
    refine hD.mono fun y hy ↦ ?_
    rw [mem_composedDomain_iff]
    exact ⟨(origin_le_segLeft seg origin hseg iNext).trans hy.1,
      hy.2.trans (segRight_le_composedEnd seg origin hseg iNext)⟩
  have hseg_sub : ∀ l : Fin m, ∀ y ∈ Set.Icc (segLeft seg origin l) (segRight seg origin l),
      f y = ∑ K : Fin (totalDim seg), g K * piecewiseBasis seg origin K y := by
    intro l y hy
    refine hfx y ?_
    rw [mem_composedDomain_iff]
    exact ⟨(origin_le_segLeft seg origin hseg l).trans hy.1,
      hy.2.trans (segRight_le_composedEnd seg origin hseg l)⟩
  have hd_left_seg : HasDerivWithinAt f
      ((seg i).rightDerivCoeff *
        (g (globalCol seg i ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩) -
          g (globalCol seg i ⟨(seg i).dim - 2, by have := (hseg i).three_le_dim; omega⟩)))
      (Set.Icc (segLeft seg origin i) (segRight seg origin i)) xjoin := by
    let tau : ℝ → ℝ := fun x ↦ x - segLeft seg origin i + (seg i).a
    let h0 : ℝ → ℝ := fun u ↦
      ∑ j : Fin (seg i).dim, (seg i).basisFun j u * g (globalCol seg i j)
    have hd0 := ((hseg i).linearComb_hasDerivWithinAt_right (fun j ↦ g (globalCol seg i j))).2
    change HasDerivWithinAt h0 _ (Set.Icc (seg i).a (seg i).b) (seg i).b at hd0
    have htau : HasDerivWithinAt tau 1
        (Set.Icc (segLeft seg origin i) (segRight seg origin i)) xjoin :=
      ((hasDerivWithinAt_id xjoin _).sub_const _).add_const _
    have htau_val : tau xjoin = (seg i).b := by dsimp [tau, xjoin]; rw [segRight_def]; ring
    have hcomp := (htau_val ▸ hd0).comp xjoin htau fun y hy ↦
      ⟨by dsimp [tau]; linarith [hy.1], by dsimp [tau]; linarith [hy.2, segRight_def seg origin i]⟩
    rw [mul_one] at hcomp
    refine hcomp.congr (fun y hy ↦ ?_) ?_
    · rw [hseg_sub i y hy, piecewiseComb_eq_segment_on_Icc seg origin hseg hval i hy]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · have hxIcc : xjoin ∈ Set.Icc (segLeft seg origin i) (segRight seg origin i) :=
        ⟨(segLeft_lt_segRight seg origin hseg i).le, le_rfl⟩
      rw [hseg_sub i xjoin hxIcc, piecewiseComb_eq_segment_on_Icc seg origin hseg hval i hxIcc]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hxR_Icc : xjoin ∈ Set.Icc (segLeft seg origin iNext) (segRight seg origin iNext) :=
    ⟨hjoin.symm.le, hjoin.le.trans (segLeft_lt_segRight seg origin hseg iNext).le⟩
  have hd_right_seg : HasDerivWithinAt f
      ((seg iNext).leftDerivCoeff *
        (g (globalCol seg iNext ⟨1, by have := (hseg iNext).three_le_dim; omega⟩) -
          g (globalCol seg iNext ⟨0, by have := (hseg iNext).three_le_dim; omega⟩)))
      (Set.Icc (segLeft seg origin iNext) (segRight seg origin iNext)) xjoin := by
    let tau : ℝ → ℝ := fun x ↦ x - segLeft seg origin iNext + (seg iNext).a
    let h0 : ℝ → ℝ := fun u ↦
      ∑ j : Fin (seg iNext).dim, (seg iNext).basisFun j u * g (globalCol seg iNext j)
    have hd0 := ((hseg iNext).linearComb_hasDerivWithinAt_left
      (fun j ↦ g (globalCol seg iNext j))).2
    change HasDerivWithinAt h0 _ (Set.Icc (seg iNext).a (seg iNext).b) (seg iNext).a at hd0
    have htau : HasDerivWithinAt tau 1
        (Set.Icc (segLeft seg origin iNext) (segRight seg origin iNext)) xjoin :=
      ((hasDerivWithinAt_id xjoin _).sub_const _).add_const _
    have htau_val : tau xjoin = (seg iNext).a := by dsimp [tau]; rw [hjoin]; ring
    have hcomp := (htau_val ▸ hd0).comp xjoin htau fun y hy ↦
      ⟨by dsimp [tau]; linarith [hy.1],
       by dsimp [tau]; linarith [hy.2, segRight_def seg origin iNext]⟩
    rw [mul_one] at hcomp
    refine hcomp.congr (fun y hy ↦ ?_) ?_
    · rw [hseg_sub iNext y hy, piecewiseComb_eq_segment_on_Icc seg origin hseg hval iNext hy]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · rw [hseg_sub iNext xjoin hxR_Icc,
        piecewiseComb_eq_segment_on_Icc seg origin hseg hval iNext hxR_Icc]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have huL : UniqueDiffWithinAt ℝ
      (Set.Icc (segLeft seg origin i) (segRight seg origin i)) xjoin :=
    uniqueDiffOn_Icc (segLeft_lt_segRight seg origin hseg i) xjoin
      ⟨(segLeft_lt_segRight seg origin hseg i).le, le_rfl⟩
  have huR : UniqueDiffWithinAt ℝ
      (Set.Icc (segLeft seg origin iNext) (segRight seg origin iNext)) xjoin :=
    uniqueDiffOn_Icc (segLeft_lt_segRight seg origin hseg iNext) xjoin hxR_Icc
  have hD1 := (hd_left_seg.derivWithin huL).symm.trans (hD_left.derivWithin huL)
  have hD2 := (hd_right_seg.derivWithin huR).symm.trans (hD_right.derivWithin huR)
  have hα : segAlpha seg i = (seg i).rightDerivCoeff := segAlpha_def _ _
  have hβ : segBeta seg i = (seg iNext).leftDerivCoeff := by
    rw [segBeta_def, dite_eq_left hi]
  rw [hα, hβ]
  exact hD1.trans hD2.symm

private lemma c1_join_solve {α β f₁ f₂ f₃ f₄ : ℝ} (ha : 0 < α) (hb : 0 < β)
    (heq : f₂ = f₃) (hderiv : α * (f₂ - f₁) = β * (f₄ - f₃)) :
    (α / (α + β)) * f₁ + (β / (α + β)) * f₄ = f₂ := by
  have hab : α + β ≠ 0 := ne_of_gt (add_pos ha hb)
  subst heq
  field_simp [hab]
  linarith

private lemma extractInterior_col_reconstruct {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) {g : Fin (totalDim seg) → ℝ} (hg : IsC1JoinCoeffs seg hseg g)
    (a : Fin (etaTotal seg) → ℝ)
    (ha_int : ∀ i : Fin m, ∀ j : Fin ((seg i).dim - 2),
      a ⟨eta seg i.1 + j.1, by
        have h1 := eta_le_etaTotal seg (i.1 + 1); rw [eta_succ] at h1; omega⟩ =
        g (globalCol seg i ⟨j.1 + 1, by have := (hseg i).three_le_dim; omega⟩))
    (c : Fin (totalDim seg)) (hcMid : 0 < c.1 ∧ c.1 + 1 < totalDim seg) :
    (∑ r : Fin (etaTotal seg), extractInterior seg r ⟨c.1 - 1, by omega⟩ * a r) = g c := by
  have h3 := three_le_totalDim seg hm hseg
  rw [isC1JoinCoeffs_iff] at hg
  let c' : Fin (totalDim seg - 2) := ⟨c.1 - 1, by omega⟩
  rcases extractInterior_col_cases seg hseg c' with ⟨i, j, hc_int⟩ | ⟨l, hl, hc_join⟩
  · rw [extractInterior_col_dot_interior seg hseg a i j c' hc_int, ha_int i j]
    congr 1; ext; rw [globalCol_val]; dsimp [c'] at hc_int; dsimp; omega
  · rw [extractInterior_col_dot_join seg hseg a hl c' hc_join]
    obtain ⟨h0, hlt⟩ := eta_lt_etaTotal_of_lt seg hseg hl
    let lNext : Fin m := ⟨l.1 + 1, hl⟩
    have hl3 := (hseg l).three_le_dim
    have hlN3 := (hseg lNext).three_le_dim
    let jL : Fin ((seg l).dim - 2) := ⟨(seg l).dim - 3, by omega⟩
    let jZ : Fin ((seg lNext).dim - 2) := ⟨0, by omega⟩
    have he1 : a ⟨eta seg (l.1 + 1) - 1, by omega⟩ =
        g (globalCol seg l ⟨(seg l).dim - 2, by omega⟩) := by
      have hi1 := ha_int l jL
      have hidx : (⟨eta seg l.1 + jL.1, by
          have h1 := eta_le_etaTotal seg (l.1 + 1); rw [eta_succ] at h1; omega⟩ :
          Fin (etaTotal seg)) = ⟨eta seg (l.1 + 1) - 1, by omega⟩ := by
        ext; dsimp [jL]; rw [eta_succ]; omega
      have hcol : (⟨jL.1 + 1, by omega⟩ : Fin (seg l).dim) = ⟨(seg l).dim - 2, by omega⟩ := by
        ext; dsimp [jL]; omega
      rwa [hidx, hcol] at hi1
    have he4 : a ⟨eta seg (l.1 + 1), hlt⟩ = g (globalCol seg lNext ⟨1, by omega⟩) := by
      have hi4 := ha_int lNext jZ
      have hidx : (⟨eta seg lNext.1 + jZ.1, by
          have h1 := eta_le_etaTotal seg (lNext.1 + 1); rw [eta_succ] at h1; omega⟩ :
          Fin (etaTotal seg)) = ⟨eta seg (l.1 + 1), hlt⟩ := by
        ext; dsimp [jZ, lNext]
      have hcol : (⟨jZ.1 + 1, by omega⟩ : Fin (seg lNext).dim) = ⟨1, by omega⟩ := by
        ext; dsimp [jZ]
      rwa [hidx, hcol] at hi4
    rw [he1, he4]
    obtain ⟨hfeq, hderiv⟩ := hg l hl
    have hsolve := c1_join_solve (segAlpha_pos seg hseg l) (segBeta_pos seg hseg hl) hfeq hderiv
    rcases hc_join with hc_join | hc_join
    · have hc_col : c = globalCol seg l ⟨(seg l).dim - 1, by omega⟩ := by
        have hsucc := cumDim_succ seg l
        ext; rw [globalCol_val]; dsimp [c'] at hc_join; dsimp; omega
      rw [hc_col]; exact hsolve
    · have hc_col : c = globalCol seg lNext ⟨0, by omega⟩ := by
        ext; rw [globalCol_val]; dsimp [c'] at hc_join; dsimp [lNext]; omega
      rw [hc_col, ← hfeq]; exact hsolve

theorem extractMat_transpose_mulVec_eq_of_isC1JoinCoeffs {m : ℕ} (seg : Fin m → NurbsSegment)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) {g : Fin (totalDim seg) → ℝ}
    (hg : IsC1JoinCoeffs seg hseg g) :
    (extractMat seg)ᵀ *ᵥ ((extractMatInv seg)ᵀ *ᵥ g) = g := by
  let a : Fin (mdbDim seg) → ℝ := (extractMatInv seg)ᵀ *ᵥ g
  have h3 := three_le_totalDim seg hm hseg
  have heta := etaTotal_pos seg hm hseg
  have ha_left : a ⟨0, by rw [mdbDim_def]; omega⟩ = g ⟨0, by omega⟩ := by
    dsimp only [a]; rw [Matrix.mulVec, dotProduct]
    let k0 : Fin (totalDim seg) := ⟨0, by omega⟩
    rw [Finset.sum_eq_single k0]
    · simp [extractMatInv_apply, k0]
    · intro k _ hne
      have hk0 : k.1 ≠ 0 := fun h ↦ hne (Fin.ext (by simpa [k0] using h))
      rw [Matrix.transpose_apply, extractMatInv_apply]
      have h1 : ¬ (k.1 = 0 ∧ (0 : ℕ) = 0) := by intro h; exact hk0 h.1
      have h2 : ¬ (k.1 + 1 = totalDim seg ∧ (0 : ℕ) = etaTotal seg + 1) := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
      by_cases hkMid : 0 < k.1 ∧ k.1 + 1 < totalDim seg
      · rw [dite_eq_left hkMid, dite_eq_right (by omega : ¬ (0 < (0 : ℕ) ∧ 0 ≤ etaTotal seg)),
          zero_mul]
      · rw [dite_eq_right hkMid, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have ha_right : a ⟨etaTotal seg + 1, by rw [mdbDim_def]; omega⟩ =
      g ⟨totalDim seg - 1, by omega⟩ := by
    dsimp only [a]; rw [Matrix.mulVec, dotProduct]
    let kL : Fin (totalDim seg) := ⟨totalDim seg - 1, by omega⟩
    rw [Finset.sum_eq_single kL]
    · rw [Matrix.transpose_apply, extractMatInv_apply]
      have h1 : ¬ (kL.1 = 0 ∧ etaTotal seg + 1 = 0) := by dsimp [kL]; omega
      have h2 : kL.1 + 1 = totalDim seg ∧ etaTotal seg + 1 = etaTotal seg + 1 := by
        dsimp [kL]; omega
      rw [ite_eq_right h1, ite_eq_left h2, one_mul]
    · intro k _ hne
      have hkL : k.1 + 1 ≠ totalDim seg := fun h ↦ hne (Fin.ext (by dsimp [kL]; omega))
      rw [Matrix.transpose_apply, extractMatInv_apply]
      have h1 : ¬ (k.1 = 0 ∧ etaTotal seg + 1 = 0) := by omega
      have h2 : ¬ (k.1 + 1 = totalDim seg ∧ etaTotal seg + 1 = etaTotal seg + 1) := by
        intro h; exact hkL h.1
      rw [ite_eq_right h1, ite_eq_right h2]
      by_cases hkMid : 0 < k.1 ∧ k.1 + 1 < totalDim seg
      · rw [dite_eq_left hkMid,
          dite_eq_right (by omega : ¬ (0 < etaTotal seg + 1 ∧ etaTotal seg + 1 ≤ etaTotal seg)),
          zero_mul]
      · rw [dite_eq_right hkMid, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have ha_interior : ∀ i : Fin m, ∀ j : Fin ((seg i).dim - 2),
      a ⟨eta seg i.1 + j.1 + 1, by
          have h1 := eta_le_etaTotal seg (i.1 + 1); rw [eta_succ] at h1
          rw [mdbDim_def]; omega⟩ =
        g (globalCol seg i ⟨j.1 + 1, by have := (hseg i).three_le_dim; omega⟩) := by
    intro i j
    have hdim := (hseg i).three_le_dim
    have h1 := eta_le_etaTotal seg (i.1 + 1); rw [eta_succ] at h1
    have h2 := cumDim_le_totalDim seg (i.1 + 1); rw [cumDim_succ] at h2
    dsimp only [a]; rw [Matrix.mulVec, dotProduct]
    let k0 : Fin (totalDim seg) := globalCol seg i ⟨j.1 + 1, by omega⟩
    have hk0_val : k0.1 = cumDim seg i.1 + j.1 + 1 := by dsimp [k0]; rw [globalCol_val]; ring
    rw [Finset.sum_eq_single k0]
    · rw [Matrix.transpose_apply, extractMatInv_apply]
      have ha1 : ¬ (k0.1 = 0 ∧ eta seg i.1 + j.1 + 1 = 0) := by omega
      have ha2 : ¬ (k0.1 + 1 = totalDim seg ∧ eta seg i.1 + j.1 + 1 = etaTotal seg + 1) := by
        omega
      have hkMid : 0 < k0.1 ∧ k0.1 + 1 < totalDim seg := by omega
      have hcMid : 0 < eta seg i.1 + j.1 + 1 ∧ eta seg i.1 + j.1 + 1 ≤ etaTotal seg := by omega
      rw [ite_eq_right ha1, ite_eq_right ha2, dite_eq_left hkMid, dite_eq_left hcMid]
      have hinv := extractInteriorInv_col_eq seg ⟨k0.1 - 1, by omega⟩ i j
        ⟨eta seg i.1 + j.1 + 1 - 1, by omega⟩ rfl
      have hkr : (⟨k0.1 - 1, by omega⟩ : Fin (totalDim seg - 2)).1 = cumDim seg i.1 + j.1 := by
        dsimp; omega
      rw [hinv, ite_eq_left hkr, one_mul]
    · intro k _ hne
      rw [Matrix.transpose_apply, extractMatInv_apply]
      have ha1 : ¬ (k.1 = 0 ∧ eta seg i.1 + j.1 + 1 = 0) := by omega
      have ha2 : ¬ (k.1 + 1 = totalDim seg ∧ eta seg i.1 + j.1 + 1 = etaTotal seg + 1) := by
        omega
      rw [ite_eq_right ha1, ite_eq_right ha2]
      by_cases hkMid : 0 < k.1 ∧ k.1 + 1 < totalDim seg
      · have hcMid : 0 < eta seg i.1 + j.1 + 1 ∧ eta seg i.1 + j.1 + 1 ≤ etaTotal seg := by omega
        rw [dite_eq_left hkMid, dite_eq_left hcMid]
        have hinv := extractInteriorInv_col_eq seg ⟨k.1 - 1, by omega⟩ i j
          ⟨eta seg i.1 + j.1 + 1 - 1, by omega⟩ rfl
        have hkne : (⟨k.1 - 1, by omega⟩ : Fin (totalDim seg - 2)).1 ≠
            cumDim seg i.1 + j.1 := by
          intro heq; apply hne; exact Fin.ext (by dsimp at heq; omega)
        rw [hinv, ite_eq_right hkne, zero_mul]
      · rw [dite_eq_right hkMid, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext c
  by_cases hc0 : c.1 = 0
  · have hc_eq : c = ⟨0, by omega⟩ := Fin.ext hc0
    rw [hc_eq, extractMat_transpose_mulVec_left seg hm hseg a, ha_left]
  · by_cases hcLast : c.1 + 1 = totalDim seg
    · have hc_eq : c = ⟨totalDim seg - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hc_eq, extractMat_transpose_mulVec_right seg hm hseg a, ha_right]
    · have hcMid : 0 < c.1 ∧ c.1 + 1 < totalDim seg := by have := c.2; omega
      rw [extractMat_transpose_mulVec_interior seg hm hseg a c hcMid]
      exact extractInterior_col_reconstruct seg hm hseg hg
        (fun r' ↦ a ⟨r'.1 + 1, by rw [mdbDim_def]; have := r'.2; omega⟩) ha_interior c hcMid

theorem extractMatPer_transpose_mulVec_eq_of_isC1JoinCoeffs {m : ℕ} (seg : Fin m → NurbsSegment)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) {g : Fin (totalDim seg) → ℝ}
    (hg : IsC1JoinCoeffs seg hseg g) (hseam : IsPeriodicSeamCoeffs seg hm hseg g) :
    (extractMatPer seg hm)ᵀ *ᵥ ((extractMatPerInv seg)ᵀ *ᵥ g) = g := by
  rw [isPeriodicSeamCoeffs_iff] at hseam
  let a : Fin (etaTotal seg) → ℝ := (extractMatPerInv seg)ᵀ *ᵥ g
  have h3 := three_le_totalDim seg hm hseg
  have heta := etaTotal_pos seg hm hseg
  have ha_interior : ∀ i : Fin m, ∀ j : Fin ((seg i).dim - 2),
      a ⟨eta seg i.1 + j.1, by
          have h1 := eta_le_etaTotal seg (i.1 + 1); rw [eta_succ] at h1; omega⟩ =
        g (globalCol seg i ⟨j.1 + 1, by have := (hseg i).three_le_dim; omega⟩) := by
    intro i j
    have hdim := (hseg i).three_le_dim
    have h1 := eta_le_etaTotal seg (i.1 + 1); rw [eta_succ] at h1
    have h2 := cumDim_le_totalDim seg (i.1 + 1); rw [cumDim_succ] at h2
    dsimp only [a]; rw [Matrix.mulVec, dotProduct]
    let k0 : Fin (totalDim seg) := globalCol seg i ⟨j.1 + 1, by omega⟩
    have hk0_val : k0.1 = cumDim seg i.1 + j.1 + 1 := by dsimp [k0]; rw [globalCol_val]; ring
    rw [Finset.sum_eq_single k0]
    · rw [Matrix.transpose_apply, extractMatPerInv_apply]
      have hkMid : 0 < k0.1 ∧ k0.1 + 1 < totalDim seg := by omega
      rw [dite_eq_left hkMid]
      have hinv := extractInteriorInv_col_eq seg ⟨k0.1 - 1, by omega⟩ i j
        ⟨eta seg i.1 + j.1, by omega⟩ rfl
      have hkr : (⟨k0.1 - 1, by omega⟩ : Fin (totalDim seg - 2)).1 = cumDim seg i.1 + j.1 := by
        dsimp; omega
      rw [hinv, ite_eq_left hkr, one_mul]
    · intro k _ hne
      rw [Matrix.transpose_apply, extractMatPerInv_apply]
      by_cases hkMid : 0 < k.1 ∧ k.1 + 1 < totalDim seg
      · rw [dite_eq_left hkMid]
        have hinv := extractInteriorInv_col_eq seg ⟨k.1 - 1, by omega⟩ i j
          ⟨eta seg i.1 + j.1, by omega⟩ rfl
        have hkne : (⟨k.1 - 1, by omega⟩ : Fin (totalDim seg - 2)).1 ≠
            cumDim seg i.1 + j.1 := by
          intro heq; apply hne; exact Fin.ext (by dsimp at heq; omega)
        rw [hinv, ite_eq_right hkne, zero_mul]
      · rw [dite_eq_right hkMid, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext c
  by_cases hcMid : 0 < c.1 ∧ c.1 + 1 < totalDim seg
  · rw [extractMatPer_transpose_mulVec_interior seg hm a c hcMid]
    exact extractInterior_col_reconstruct seg hm hseg hg a ha_interior c hcMid
  · rw [extractMatPer_transpose_mulVec_boundary seg hm hseg a c hcMid]
    let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    let iZero : Fin m := ⟨0, hm⟩
    have hdL3 := (hseg iLast).three_le_dim
    have hdZ3 := (hseg iZero).three_le_dim
    let jL : Fin ((seg iLast).dim - 2) := ⟨(seg iLast).dim - 3, by omega⟩
    let jZ : Fin ((seg iZero).dim - 2) := ⟨0, by omega⟩
    have he1 : a ⟨etaTotal seg - 1, by omega⟩ =
        g (globalCol seg iLast ⟨(seg iLast).dim - 2, by omega⟩) := by
      have hi1 := ha_interior iLast jL
      have heta_succ := eta_succ seg iLast
      have him : iLast.1 + 1 = m := by dsimp [iLast]; omega
      rw [him, ← etaTotal_def] at heta_succ
      have hidx : (⟨eta seg iLast.1 + jL.1, by
          have h1 := eta_le_etaTotal seg (iLast.1 + 1); rw [eta_succ] at h1; omega⟩ :
          Fin (etaTotal seg)) = ⟨etaTotal seg - 1, by omega⟩ := by
        ext; dsimp [jL]; omega
      have hcol : (⟨jL.1 + 1, by omega⟩ : Fin (seg iLast).dim) =
          ⟨(seg iLast).dim - 2, by omega⟩ := by
        ext; dsimp [jL]; omega
      rwa [hidx, hcol] at hi1
    have he4 : a ⟨0, heta⟩ = g (globalCol seg iZero ⟨1, by omega⟩) := by
      have hi4 := ha_interior iZero jZ
      have hidx : (⟨eta seg iZero.1 + jZ.1, by
          have h1 := eta_le_etaTotal seg (iZero.1 + 1); rw [eta_succ] at h1; omega⟩ :
          Fin (etaTotal seg)) = ⟨0, heta⟩ := by
        ext; dsimp [jZ, iZero]; simp
      have hcol : (⟨jZ.1 + 1, by dsimp [jZ]; omega⟩ : Fin (seg iZero).dim) = ⟨1, by omega⟩ := by
        ext; dsimp [jZ]
      rwa [hidx, hcol] at hi4
    dsimp only at he1 he4 hseam
    rw [he4, he1]
    obtain ⟨hfeq, hderiv⟩ := hseam
    have hsolve := c1_join_solve (segAlpha_pos seg hseg iLast)
      (segBetaPer_pos seg hm hseg iLast) hfeq hderiv
    have hcases : c.1 = 0 ∨ c.1 = totalDim seg - 1 := by have := c.2; omega
    rcases hcases with hc0 | hcL
    · have hc_col : c = globalCol seg iZero ⟨0, by omega⟩ := by
        ext; rw [globalCol_val, cumDim_zero]; dsimp [iZero]; exact hc0
      rw [hc_col, ← hfeq]
      linarith [hsolve]
    · have hc_col : c = globalCol seg iLast ⟨(seg iLast).dim - 1, by omega⟩ := by
        ext; rw [globalCol_val]
        have hcum_succ := cumDim_succ seg iLast
        have him : iLast.1 + 1 = m := by dsimp [iLast]; omega
        rw [him, ← totalDim_def] at hcum_succ
        dsimp; omega
      rw [hc_col]
      linarith [hsolve]

/-- Spanning property for `mdbSplineBasis`: every `f ∈ mdbSplineSpace seg origin` is a linear
combination of `mdbSplineBasis seg origin` on `composedDomain seg origin`. -/
theorem mdbSplineBasis_spans {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) {f : ℝ → ℝ} (hf : f ∈ mdbSplineSpace seg origin) :
    ∃ a : Fin (mdbDim seg) → ℝ, ∀ x ∈ composedDomain seg origin,
      f x = ∑ i : Fin (mdbDim seg), a i * mdbSplineBasis seg origin i x := by
  obtain ⟨g, hfx, hg⟩ := local_coeffs_join_of_mem_mdbSplineSpace seg origin hm hseg hf
  refine ⟨(extractMatInv seg)ᵀ *ᵥ g, fun x hx ↦ ?_⟩
  simp_rw [mdbSplineBasis_def]
  rw [hfx x hx, basisExpansion_eq_sum_transpose (extractMat seg) (piecewiseBasis seg origin),
    extractMat_transpose_mulVec_eq_of_isC1JoinCoeffs seg hm hseg hg]

/-- Spanning property for `mdbPeriodicBasis`: every `f ∈ mdbPeriodicSplineSpace seg origin hm hseg`
is a linear combination of `mdbPeriodicBasis seg origin hm` on `composedDomain seg origin`. -/
theorem mdbPeriodicBasis_spans {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) {f : ℝ → ℝ}
    (hf : f ∈ mdbPeriodicSplineSpace seg origin hm hseg) :
    ∃ a : Fin (etaTotal seg) → ℝ, ∀ x ∈ composedDomain seg origin,
      f x = ∑ i : Fin (etaTotal seg), a i * mdbPeriodicBasis seg origin hm i x := by
  have hf_sp : f ∈ mdbSplineSpace seg origin :=
    ((mem_mdbPeriodicSplineSpace_iff seg origin hm hseg f).mp hf).1
  obtain ⟨g, hfx, hg⟩ := local_coeffs_join_of_mem_mdbSplineSpace seg origin hm hseg hf_sp
  have hcomb_eq : ∀ x ∈ composedDomain seg origin,
      f x = ∑ K : Fin (totalDim seg), g K * piecewiseBasis seg origin K x := hfx
  let p : ℝ → ℝ := fun x ↦ ∑ K : Fin (totalDim seg), g K * piecewiseBasis seg origin K x
  have ho : origin ∈ composedDomain seg origin :=
    (mem_composedDomain_iff seg origin origin).mpr
      ⟨le_rfl, (origin_lt_composedEnd seg origin hm hseg).le⟩
  have he : composedEnd seg origin ∈ composedDomain seg origin :=
    (mem_composedDomain_iff seg origin _).mpr
      ⟨(origin_lt_composedEnd seg origin hm hseg).le, le_rfl⟩
  have hend := piecewiseComb_endpoint_derivWithin seg origin hm hseg hg
  dsimp only at hend
  have hd_o : derivWithin f (composedDomain seg origin) origin =
      derivWithin p (composedDomain seg origin) origin :=
    derivWithin_congr (fun y hy ↦ hcomb_eq y hy) (hcomb_eq origin ho)
  have hd_e : derivWithin f (composedDomain seg origin) (composedEnd seg origin) =
      derivWithin p (composedDomain seg origin) (composedEnd seg origin) :=
    derivWithin_congr (fun y hy ↦ hcomb_eq y hy) (hcomb_eq _ he)
  obtain ⟨_, hfeq, hderiv⟩ := (mem_mdbPeriodicSplineSpace_iff seg origin hm hseg f).mp hf
  have hseam : IsPeriodicSeamCoeffs seg hm hseg g := by
    rw [isPeriodicSeamCoeffs_iff]
    dsimp only
    have hα : segAlpha seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ =
        (seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).rightDerivCoeff := segAlpha_def _ _
    have hβ : segBetaPer seg hm ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ =
        (seg ⟨0, hm⟩).leftDerivCoeff := by
      rw [segBetaPer_def, dite_eq_right (by dsimp; omega)]
    refine ⟨?_, ?_⟩
    · rw [← hend.2.1, ← hend.1, ← hcomb_eq origin ho, ← hcomb_eq _ he, hfeq]
    · rw [hα, hβ, ← hend.2.2.2, ← hend.2.2.1, ← hd_e, ← hd_o, hderiv]
  refine ⟨(extractMatPerInv seg)ᵀ *ᵥ g, fun x hx ↦ ?_⟩
  simp_rw [mdbPeriodicBasis_def]
  rw [hfx x hx, basisExpansion_eq_sum_transpose (extractMatPer seg hm) (piecewiseBasis seg origin),
    extractMatPer_transpose_mulVec_eq_of_isC1JoinCoeffs seg hm hseg hg hseam]

/-- Theorem (`thm:univariate_dta_compatibility`, non-periodic case, `conics_2d.tex:265-267`):
the extracted functions `mdbSplineBasis seg origin` belong to `mdbSplineSpace seg origin`,
are $C^1$ smooth, linearly independent, locally supported, form a convex partition of unity on
`composedDomain seg origin`, and span `mdbSplineSpace seg origin`. -/
theorem thm_univariate_dta_compatibility {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) :
    (∀ i : Fin (mdbDim seg), mdbSplineBasis seg origin i ∈ mdbSplineSpace seg origin) ∧
      (∀ i : Fin (mdbDim seg),
        ContDiffOn ℝ 1 (mdbSplineBasis seg origin i) (composedDomain seg origin)) ∧
      (∀ i : Fin (mdbDim seg), ∀ x ∈ composedDomain seg origin,
        0 ≤ mdbSplineBasis seg origin i x) ∧
      (∀ x ∈ composedDomain seg origin, ∑ i : Fin (mdbDim seg), mdbSplineBasis seg origin i x = 1) ∧
      (∀ i : Fin (mdbDim seg), Function.support (mdbSplineBasis seg origin i) ⊆
        ⋃ K ∈ Finset.univ.filter (fun K : Fin (totalDim seg) ↦ extractMat seg i K ≠ 0),
          Function.support (piecewiseBasis seg origin K)) ∧
      LinearIndependent ℝ (fun i : Fin (mdbDim seg) ↦
        Set.domRestrict (composedDomain seg origin) (mdbSplineBasis seg origin i)) ∧
      (∀ f ∈ mdbSplineSpace seg origin, ∃ a : Fin (mdbDim seg) → ℝ,
        ∀ x ∈ composedDomain seg origin,
          f x = ∑ i : Fin (mdbDim seg), a i * mdbSplineBasis seg origin i x) := by
  have hdta := dtaExtraction_properties (isDtaMatrix_extractMat seg hm hseg)
    (fun K x _ ↦ piecewiseBasis_nonneg seg origin hseg K x)
    (fun x hx ↦ sum_piecewiseBasis_eq_one seg origin hm hseg hx)
    (linearIndependent_piecewiseBasis seg origin hseg)
  refine ⟨fun i ↦ mdbSplineBasis_mem seg origin hm hseg i,
    fun i ↦ ((mem_mdbSplineSpace_iff seg origin _).mp
      (mdbSplineBasis_mem seg origin hm hseg i)).1,
    by simpa only [mdbSplineBasis_def] using hdta.1,
    by simpa only [mdbSplineBasis_def] using hdta.2.1,
    by simpa only [mdbSplineBasis_def] using hdta.2.2.1,
    by simpa only [mdbSplineBasis_def] using hdta.2.2.2,
    fun _ hf ↦ mdbSplineBasis_spans seg origin hm hseg hf⟩

/-- Theorem (`thm:univariate_dta_compatibility`, periodic case, `conics_2d.tex:265-267`):
the extracted functions `mdbPeriodicBasis seg origin hm` belong to
`mdbPeriodicSplineSpace seg origin hm hseg`, are $C^1$ smooth, linearly independent, locally
supported, form a convex partition of unity on `composedDomain seg origin`, and span
`mdbPeriodicSplineSpace seg origin hm hseg`. -/
theorem thm_univariate_dta_compatibility_periodic {m : ℕ} (seg : Fin m → NurbsSegment)
    (origin : ℝ) (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) :
    (∀ i : Fin (etaTotal seg),
        mdbPeriodicBasis seg origin hm i ∈ mdbPeriodicSplineSpace seg origin hm hseg) ∧
      (∀ i : Fin (etaTotal seg),
        ContDiffOn ℝ 1 (mdbPeriodicBasis seg origin hm i) (composedDomain seg origin)) ∧
      (∀ i : Fin (etaTotal seg), ∀ x ∈ composedDomain seg origin,
        0 ≤ mdbPeriodicBasis seg origin hm i x) ∧
      (∀ x ∈ composedDomain seg origin,
        ∑ i : Fin (etaTotal seg), mdbPeriodicBasis seg origin hm i x = 1) ∧
      (∀ i : Fin (etaTotal seg), Function.support (mdbPeriodicBasis seg origin hm i) ⊆
        ⋃ K ∈ Finset.univ.filter (fun K : Fin (totalDim seg) ↦ extractMatPer seg hm i K ≠ 0),
          Function.support (piecewiseBasis seg origin K)) ∧
      LinearIndependent ℝ (fun i : Fin (etaTotal seg) ↦
        Set.domRestrict (composedDomain seg origin) (mdbPeriodicBasis seg origin hm i)) ∧
      (∀ f ∈ mdbPeriodicSplineSpace seg origin hm hseg, ∃ a : Fin (etaTotal seg) → ℝ,
        ∀ x ∈ composedDomain seg origin,
          f x = ∑ i : Fin (etaTotal seg), a i * mdbPeriodicBasis seg origin hm i x) := by
  have hdta := dtaExtraction_properties (isDtaMatrix_extractMatPer seg hm hseg)
    (fun K x _ ↦ piecewiseBasis_nonneg seg origin hseg K x)
    (fun x hx ↦ sum_piecewiseBasis_eq_one seg origin hm hseg hx)
    (linearIndependent_piecewiseBasis seg origin hseg)
  refine ⟨fun i ↦ mdbPeriodicBasis_mem seg origin hm hseg i,
    fun i ↦ ((mem_mdbSplineSpace_iff seg origin _).mp
      ((mem_mdbPeriodicSplineSpace_iff seg origin hm hseg _).mp
        (mdbPeriodicBasis_mem seg origin hm hseg i)).1).1,
    by simpa only [mdbPeriodicBasis_def] using hdta.1,
    by simpa only [mdbPeriodicBasis_def] using hdta.2.1,
    by simpa only [mdbPeriodicBasis_def] using hdta.2.2.1,
    by simpa only [mdbPeriodicBasis_def] using hdta.2.2.2,
    fun _ hf ↦ mdbPeriodicBasis_spans seg origin hm hseg hf⟩

/-! ### 3. Simplified Symmetric Ratios (`rmk:simple-betas`) & Control-Point Extraction -/

/-- Remark `rmk:simple-betas` (`conics_2d.tex:273-288`): when two consecutive segments have equal
degree and boundary knot-span width (`p_i / (b_i - t_{n_i}) = p_{i+1} / (t_{p+2} - a_{i+1})`)
and unit boundary weights, `α_i / (α_i + β_i)` reduces to `w_L / (w_L + w_R)`, and when
`w_L = w_R` both weights equal `1 / 2`. -/
theorem rmk_simple_betas {m : ℕ} (seg : Fin m → NurbsSegment) {i : Fin m} (hi : i.1 + 1 < m)
    (hseg : ∀ l, (seg l).IsC1)
    (hstep : ((seg i).degree : ℝ) /
        ((seg i).b - (seg i).knots (((seg i).dim : ℤ) - ((seg i).degree : ℤ) - 1)) =
      ((seg ⟨i.1 + 1, hi⟩).degree : ℝ) / ((seg ⟨i.1 + 1, hi⟩).knots 1 - (seg ⟨i.1 + 1, hi⟩).a))
    (hw1 : (seg i).weights (((seg i).dim : ℤ) - ((seg i).degree : ℤ)) = 1)
    (hw2 : (seg ⟨i.1 + 1, hi⟩).weights (1 - ((seg ⟨i.1 + 1, hi⟩).degree : ℤ)) = 1) :
    let iNext : Fin m := ⟨i.1 + 1, hi⟩
    let wL := (seg i).weights (((seg i).dim : ℤ) - ((seg i).degree : ℤ) - 1)
    let wR := (seg iNext).weights (2 - ((seg iNext).degree : ℤ))
    (segAlpha seg i / (segAlpha seg i + segBeta seg i) = wL / (wL + wR) ∧
      segBeta seg i / (segAlpha seg i + segBeta seg i) = wR / (wL + wR)) ∧
      (wL = wR →
        segAlpha seg i / (segAlpha seg i + segBeta seg i) = 1 / 2 ∧
        segBeta seg i / (segAlpha seg i + segBeta seg i) = 1 / 2) := by
  intro iNext wL wR
  have hα : segAlpha seg i = ((seg i).degree : ℝ) /
      ((seg i).b - (seg i).knots (((seg i).dim : ℤ) - ((seg i).degree : ℤ) - 1)) * wL := by
    rw [segAlpha_def, NurbsSegment.rightDerivCoeff_def, hw1, div_one]
  have hβ : segBeta seg i = ((seg iNext).degree : ℝ) /
      ((seg iNext).knots 1 - (seg iNext).a) * wR := by
    rw [segBeta_def, dite_eq_left hi, NurbsSegment.leftDerivCoeff_def, hw2, div_one]
  have hdeg_pos : (0 : ℝ) < (seg i).degree := by
    exact_mod_cast (by have := (hseg i).two_le_degree; omega : 0 < (seg i).degree)
  have hw_span : (seg i).b - (seg i).knots (((seg i).dim : ℤ) - ((seg i).degree : ℤ) - 1) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (hseg i).clamped.sub_one_lt)
  have hstep_pos : 0 < ((seg i).degree : ℝ) /
      ((seg i).b - (seg i).knots (((seg i).dim : ℤ) - ((seg i).degree : ℤ) - 1)) :=
    div_pos hdeg_pos (sub_pos.mpr (hseg i).clamped.sub_one_lt)
  have hwL_pos : 0 < wL := (hseg i).weight_pos _ (Finset.mem_Icc.mpr
    ⟨by have := (hseg i).three_le_dim; omega, by omega⟩)
  have hwR_pos : 0 < wR := (hseg iNext).weight_pos _ (Finset.mem_Icc.mpr
    ⟨by omega, by have := (hseg iNext).three_le_dim; omega⟩)
  have hc_ne : ((seg i).degree : ℝ) /
      ((seg i).b - (seg i).knots (((seg i).dim : ℤ) - ((seg i).degree : ℤ) - 1)) ≠ 0 :=
    ne_of_gt hstep_pos
  have hw_ne : wL + wR ≠ 0 := ne_of_gt (add_pos hwL_pos hwR_pos)
  have hfirst : segAlpha seg i / (segAlpha seg i + segBeta seg i) = wL / (wL + wR) ∧
      segBeta seg i / (segAlpha seg i + segBeta seg i) = wR / (wL + wR) := by
    rw [hα, hβ, ← hstep]
    constructor <;> · field_simp [hc_ne, hw_ne, hw_span, ne_of_gt hdeg_pos]
  refine ⟨hfirst, fun hweq ↦ ?_⟩
  rw [hfirst.1, hfirst.2, hweq]
  have hwR_ne : wR ≠ 0 := ne_of_gt hwR_pos
  constructor <;> · field_simp [hwR_ne]; ring

private lemma euclidean_sum_coord {ι : Type*} {d : ℕ} (s : Finset ι) (c : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    (∑ i ∈ s, c i • v i) r = ∑ i ∈ s, c i * v i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (c a • v a + ∑ i ∈ s, c i • v i).ofLp r = _
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact congrArg (c a * v a r + ·) ih

private lemma controlPointExtraction_of_basisExpansion {n d m : ℕ} (seg : Fin m → NurbsSegment)
    (origin : ℝ) (hseg : ∀ i, (seg i).IsC1) (H : Matrix (Fin n) (Fin (totalDim seg)) ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d)) (g : Fin (totalDim seg) → EuclideanSpace ℝ (Fin d))
    (heq : ∀ x ∈ composedDomain seg origin,
      (∑ K : Fin (totalDim seg), piecewiseBasis seg origin K x • g K) =
        ∑ i : Fin n, basisExpansion H (piecewiseBasis seg origin) i x • f i)
    (K : Fin (totalDim seg)) :
    g K = ∑ i : Fin n, H i K • f i := by
  have hli := linearIndependent_piecewiseBasis seg origin hseg
  rw [Fintype.linearIndependent_iff] at hli
  ext r
  have hdiff : ∀ K' : Fin (totalDim seg),
      (g K' r - ∑ i : Fin n, H i K' * f i r) = 0 := by
    refine hli (fun K' ↦ g K' r - ∑ i : Fin n, H i K' * f i r) ?_
    ext ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
      Pi.zero_apply]
    have hxr := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) (heq x hx)
    rw [euclidean_sum_coord, euclidean_sum_coord] at hxr
    have hswap : (∑ K' : Fin (totalDim seg),
          (∑ i : Fin n, H i K' * f i r) * piecewiseBasis seg origin K' x) =
        ∑ i : Fin n, basisExpansion H (piecewiseBasis seg origin) i x * f i r := by
      calc
        ∑ K' : Fin (totalDim seg),
            (∑ i : Fin n, H i K' * f i r) * piecewiseBasis seg origin K' x
            = ∑ K' : Fin (totalDim seg), ∑ i : Fin n,
                f i r * (H i K' * piecewiseBasis seg origin K' x) := by
          refine Finset.sum_congr rfl fun K' _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin n, f i r *
            ∑ K' : Fin (totalDim seg), H i K' * piecewiseBasis seg origin K' x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin n, basisExpansion H (piecewiseBasis seg origin) i x * f i r := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← basisExpansion_apply, mul_comm]
    have hsub : (∑ K' : Fin (totalDim seg),
          (g K' r - ∑ i : Fin n, H i K' * f i r) * piecewiseBasis seg origin K' x) =
        (∑ K' : Fin (totalDim seg), piecewiseBasis seg origin K' x * g K' r) -
          ∑ K' : Fin (totalDim seg),
            (∑ i : Fin n, H i K' * f i r) * piecewiseBasis seg origin K' x := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm]
    rw [hsub, hswap, hxr, sub_self]
  have hK := hdiff K
  change (g K).ofLp r = (∑ i : Fin n, H i K • f i).ofLp r
  have hsum_r : (∑ i : Fin n, H i K • f i).ofLp r = ∑ i : Fin n, H i K * f i r :=
    euclidean_sum_coord Finset.univ (fun i ↦ H i K) f r
  rw [hsum_r]
  linarith

/-- Vector-valued control-point extraction (`eq:mdbControlPointExtraction`,
`conics_2d.tex:294-301`): if `∑ j, b_j(x) • g_j = ∑ i, N_i(x) • f_i` on `composedDomain`, then
`g_j = ∑ i, H_{ij} • f_i` for every `j`. -/
theorem mdbControlPointExtraction {d m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hseg : ∀ i, (seg i).IsC1) (f : Fin (mdbDim seg) → EuclideanSpace ℝ (Fin d))
    (g : Fin (totalDim seg) → EuclideanSpace ℝ (Fin d))
    (heq : ∀ x ∈ composedDomain seg origin,
      (∑ K : Fin (totalDim seg), piecewiseBasis seg origin K x • g K) =
        ∑ i : Fin (mdbDim seg), mdbSplineBasis seg origin i x • f i)
    (K : Fin (totalDim seg)) :
    g K = ∑ i : Fin (mdbDim seg), extractMat seg i K • f i :=
  controlPointExtraction_of_basisExpansion seg origin hseg (extractMat seg) f g
    (fun x hx ↦ by simpa only [mdbSplineBasis_def] using heq x hx) K

/-- Periodic control-point extraction (`eq:mdbControlPointExtraction`,
`conics_2d.tex:294-301`). -/
theorem mdbControlPointExtractionPer {d m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1)
    (f : Fin (etaTotal seg) → EuclideanSpace ℝ (Fin d))
    (g : Fin (totalDim seg) → EuclideanSpace ℝ (Fin d))
    (heq : ∀ x ∈ composedDomain seg origin,
      (∑ K : Fin (totalDim seg), piecewiseBasis seg origin K x • g K) =
        ∑ i : Fin (etaTotal seg), mdbPeriodicBasis seg origin hm i x • f i)
    (K : Fin (totalDim seg)) :
    g K = ∑ i : Fin (etaTotal seg), extractMatPer seg hm i K • f i :=
  controlPointExtraction_of_basisExpansion seg origin hseg (extractMatPer seg hm) f g
    (fun x hx ↦ by simpa only [mdbPeriodicBasis_def] using heq x hx) K

end Papers.arxiv_2012_03229
