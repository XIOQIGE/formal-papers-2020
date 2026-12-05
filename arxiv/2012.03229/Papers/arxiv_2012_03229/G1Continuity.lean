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

import Mathlib.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Geometric Continuity ($G^1$) Variant of Rational Multi-Degree Splines

Formalizes Remark `rem:geometric-continuity` (`conics_2d.tex:303-318`) of `arXiv:2012.03229`:

1. **$G^1$ extraction matrices**: `extractInteriorG1`, `extractMatG1`, and `extractMatG1Per`
   parametrized by positive geometric shape parameters `γ : Fin m → ℝ`, specializing to
   `extractInterior`, `extractMat`, and `extractMatPer` at `γ = fun _ ↦ 1`.
2. **DTA compatibility**: right-invertibility against `extractInteriorInv` / `extractMatInv` /
   `extractMatPerInv`, full row rank, column sums, nonnegativity, row sparsity `≤ 5`, and
   `isDtaMatrix_extractMatG1`, `isDtaMatrix_extractMatG1Per`.
3. **$G^1$ join characterization**: `IsG1JoinCoeffs`, `IsG1PeriodicSeamCoeffs`, and collinear
   left/right tangent derivative matching `f₂ = f₃` and `α (f₂ - f₁) = γ_i β (f₄ - f₃)`.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 2.2 (`conics_2d.tex:303-318`):
  `extractInteriorG1`, `extractMatG1`, `extractMatG1Per`, `IsG1JoinCoeffs`,
  `isDtaMatrix_extractMatG1`, `isDtaMatrix_extractMatG1Per`,
  `isG1JoinCoeffs_extractMatG1_transpose`, `g1Join_left_right_tangent_ratio`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-! ### 1. $G^1$ Extraction Matrices (`rem:geometric-continuity`) -/

/-- Interior $G^1$ extraction matrix parametrized by shape parameters `γ : Fin m → ℝ`
(`rem:geometric-continuity`, `conics_2d.tex:311-316`). -/
noncomputable def extractInteriorG1 {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ) :
    Matrix (Fin (etaTotal seg)) (Fin (totalDim seg - 2)) ℝ :=
  Matrix.of fun r c ↦
    (∑ i : Fin m, ∑ j : Fin ((seg i).dim - 2),
      if r.1 = eta seg i.1 + j.1 ∧ c.1 + 1 = cumDim seg i.1 + j.1 + 1 then (1 : ℝ) else 0) +
    ∑ i : Fin m,
      if _ : i.1 + 1 < m then
        let α := segAlpha seg i
        let β := γ i * segBeta seg i
        if c.1 + 1 = cumDim seg (i.1 + 1) - 1 ∨ c.1 + 1 = cumDim seg (i.1 + 1) then
          if r.1 + 1 = eta seg (i.1 + 1) then α / (α + β)
          else if r.1 = eta seg (i.1 + 1) then β / (α + β)
          else 0
        else 0
      else 0

theorem extractInteriorG1_apply {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ)
    (r : Fin (etaTotal seg)) (c : Fin (totalDim seg - 2)) :
    extractInteriorG1 seg γ r c =
      (∑ i : Fin m, ∑ j : Fin ((seg i).dim - 2),
        if r.1 = eta seg i.1 + j.1 ∧ c.1 + 1 = cumDim seg i.1 + j.1 + 1 then (1 : ℝ) else 0) +
      ∑ i : Fin m,
        if _ : i.1 + 1 < m then
          let α := segAlpha seg i
          let β := γ i * segBeta seg i
          if c.1 + 1 = cumDim seg (i.1 + 1) - 1 ∨ c.1 + 1 = cumDim seg (i.1 + 1) then
            if r.1 + 1 = eta seg (i.1 + 1) then α / (α + β)
            else if r.1 = eta seg (i.1 + 1) then β / (α + β)
            else 0
          else 0
        else 0 := by rfl

/-- Full non-periodic $G^1$ extraction matrix (`rem:geometric-continuity`). -/
noncomputable def extractMatG1 {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ) :
    Matrix (Fin (mdbDim seg)) (Fin (totalDim seg)) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 0 ∧ c.1 = 0 then 1
    else if r.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg then 1
    else if hr : 0 < r.1 ∧ r.1 ≤ etaTotal seg then
      if hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg then
        extractInteriorG1 seg γ ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
      else 0
    else 0

theorem extractMatG1_apply {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ)
    (r : Fin (mdbDim seg)) (c : Fin (totalDim seg)) :
    extractMatG1 seg γ r c =
      if r.1 = 0 ∧ c.1 = 0 then 1
      else if r.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg then 1
      else if hr : 0 < r.1 ∧ r.1 ≤ etaTotal seg then
        if hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg then
          extractInteriorG1 seg γ ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
        else 0
      else 0 := by rfl

/-- Full periodic $G^1$ extraction matrix (`rem:geometric-continuity`). -/
noncomputable def extractMatG1Per {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (γ : Fin m → ℝ) : Matrix (Fin (etaTotal seg)) (Fin (totalDim seg)) ℝ :=
  Matrix.of fun r c ↦
    if hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg then
      extractInteriorG1 seg γ r ⟨c.1 - 1, by omega⟩
    else
      let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
      let α := segAlpha seg iLast
      let β := γ iLast * segBetaPer seg hm iLast
      (if r.1 = 0 then β / (α + β) else 0) +
        (if r.1 + 1 = etaTotal seg then α / (α + β) else 0)

theorem extractMatG1Per_apply {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m) (γ : Fin m → ℝ)
    (r : Fin (etaTotal seg)) (c : Fin (totalDim seg)) :
    extractMatG1Per seg hm γ r c =
      if hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg then
        extractInteriorG1 seg γ r ⟨c.1 - 1, by omega⟩
      else
        let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
        let α := segAlpha seg iLast
        let β := γ iLast * segBetaPer seg hm iLast
        (if r.1 = 0 then β / (α + β) else 0) +
          (if r.1 + 1 = etaTotal seg then α / (α + β) else 0) := by rfl

theorem extractInteriorG1_one {m : ℕ} (seg : Fin m → NurbsSegment) :
    extractInteriorG1 seg (fun _ ↦ 1) = extractInterior seg := by
  ext r c; simp [extractInteriorG1_apply, extractInterior_apply]

theorem extractMatG1_one {m : ℕ} (seg : Fin m → NurbsSegment) :
    extractMatG1 seg (fun _ ↦ 1) = extractMat seg := by
  ext r c; simp [extractMatG1_apply, extractMat_apply, extractInteriorG1_one]

theorem extractMatG1Per_one {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m) :
    extractMatG1Per seg hm (fun _ ↦ 1) = extractMatPer seg hm := by
  ext r c; simp [extractMatG1Per_apply, extractMatPer_apply, extractInteriorG1_one]

/-! ### 2. Column Structure, Right Inverses, and DTA Compatibility -/

theorem extractInteriorG1_col_interior {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ)
    (hseg : ∀ i, (seg i).IsC1) (r : Fin (etaTotal seg)) (i : Fin m)
    (j : Fin ((seg i).dim - 2)) (c : Fin (totalDim seg - 2))
    (hc : c.1 = cumDim seg i.1 + j.1) :
    extractInteriorG1 seg γ r c = if r.1 = eta seg i.1 + j.1 then 1 else 0 := by
  rw [extractInteriorG1_apply]
  have hzero₂ : ∑ l : Fin m, (if _ : l.1 + 1 < m then
        let α := segAlpha seg l
        let β := γ l * segBeta seg l
        if c.1 + 1 = cumDim seg (l.1 + 1) - 1 ∨ c.1 + 1 = cumDim seg (l.1 + 1) then
          if r.1 + 1 = eta seg (l.1 + 1) then α / (α + β)
          else if r.1 = eta seg (l.1 + 1) then β / (α + β)
          else 0
        else 0
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l.1 + 1 < m
    · rw [dite_eq_left hl]
      dsimp only
      have hcol : ¬ (c.1 + 1 = cumDim seg (l.1 + 1) - 1 ∨ c.1 + 1 = cumDim seg (l.1 + 1)) := by
        have hne := cumDim_interior_ne_join seg hseg i j l
        rw [hc]
        rintro (h | h) <;> [exact hne.1 h; exact hne.2 h]
      rw [ite_eq_right hcol]
    · rw [dite_eq_right hl]
  rw [hzero₂, add_zero]
  rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
  · rw [Finset.sum_eq_single j _ (fun h ↦ absurd (Finset.mem_univ j) h)]
    · have hc' : c.1 + 1 = cumDim seg i.1 + j.1 + 1 := by omega
      simp [hc']
    · intro j' _ hne
      have hne' : c.1 + 1 ≠ cumDim seg i.1 + j'.1 + 1 := by
        intro h; apply hne; exact Fin.ext (by omega)
      exact ite_eq_right fun h ↦ hne' h.2
  · intro i' _ hne
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne' : c.1 + 1 ≠ cumDim seg i'.1 + j'.1 + 1 := by
      intro h
      have h' := cumDim_interior_inj seg hseg
        (by omega : cumDim seg i.1 + j.1 = cumDim seg i'.1 + j'.1)
      exact hne h'.1.symm
    exact ite_eq_right fun h ↦ hne' h.2

theorem extractInteriorG1_col_join {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ)
    (hseg : ∀ i, (seg i).IsC1) (r : Fin (etaTotal seg)) {l : Fin m} (hl : l.1 + 1 < m)
    (c : Fin (totalDim seg - 2))
    (hc : c.1 + 1 = cumDim seg (l.1 + 1) - 1 ∨ c.1 + 1 = cumDim seg (l.1 + 1)) :
    extractInteriorG1 seg γ r c =
      let α := segAlpha seg l
      let β := γ l * segBeta seg l
      if r.1 + 1 = eta seg (l.1 + 1) then α / (α + β)
      else if r.1 = eta seg (l.1 + 1) then β / (α + β)
      else 0 := by
  rw [extractInteriorG1_apply]
  have hzero₁ : ∑ i : Fin m, ∑ j : Fin ((seg i).dim - 2),
      (if r.1 = eta seg i.1 + j.1 ∧ c.1 + 1 = cumDim seg i.1 + j.1 + 1 then (1 : ℝ) else 0) =
      0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne := cumDim_interior_ne_join seg hseg i j l
    have hne' : ¬ (r.1 = eta seg i.1 + j.1 ∧ c.1 + 1 = cumDim seg i.1 + j.1 + 1) := by
      rintro ⟨_, hcol⟩; rcases hc with hc | hc <;> omega
    rw [ite_eq_right hne']
  rw [hzero₁, zero_add]
  rw [Finset.sum_eq_single l _ (fun h ↦ absurd (Finset.mem_univ l) h)]
  · simp [hl, hc]
  · intro l' _ hne
    by_cases hl' : l'.1 + 1 < m
    · rw [dite_eq_left hl']
      dsimp only
      have hcol' : ¬ (c.1 + 1 = cumDim seg (l'.1 + 1) - 1 ∨
          c.1 + 1 = cumDim seg (l'.1 + 1)) := fun h ↦ hne (join_col_inj seg hseg h hc)
      rw [ite_eq_right hcol']
    · rw [dite_eq_right hl']

theorem extractInteriorG1_mul_inv {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ)
    (hseg : ∀ i, (seg i).IsC1) :
    extractInteriorG1 seg γ * extractInteriorInv seg = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  obtain ⟨i, j, hc⟩ := exists_eta_pair seg c
  have hlt : cumDim seg i.1 + j.1 < totalDim seg - 2 := by
    have hle := cumDim_le_totalDim seg (i.1 + 1); rw [cumDim_succ] at hle
    have := (hseg i).three_le_dim; omega
  let k0 : Fin (totalDim seg - 2) := ⟨cumDim seg i.1 + j.1, hlt⟩
  simp_rw [extractInteriorInv_col_eq seg _ i j c hc]
  rw [Finset.sum_eq_single k0]
  · have hk0 : k0.1 = cumDim seg i.1 + j.1 := rfl
    rw [ite_eq_left hk0, mul_one, extractInteriorG1_col_interior seg γ hseg r i j k0 hk0]
    by_cases h1 : r.1 = eta seg i.1 + j.1
    · have hrc : r = c := Fin.ext (by rw [h1, hc])
      rw [ite_eq_left h1, ite_eq_left hrc]
    · have hrc : r ≠ c := fun h ↦ h1 (by rw [h, hc])
      rw [ite_eq_right h1, ite_eq_right hrc]
  · intro k _ hne
    have hne' : k.1 ≠ cumDim seg i.1 + j.1 := fun h ↦ hne (Fin.ext (by simpa [k0] using h))
    rw [ite_eq_right hne', mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem extractMatG1_mul_inv {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) :
    extractMatG1 seg γ * extractMatInv seg = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h3 := three_le_totalDim seg hm hseg
  have heta := etaTotal_pos seg hm hseg
  have hmul := extractInteriorG1_mul_inv seg γ hseg
  have hr_lt : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
  have hc_lt : c.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using c.2
  by_cases hc0 : c.1 = 0
  · let k0 : Fin (totalDim seg) := ⟨0, by omega⟩
    have hsum : ∑ k : Fin (totalDim seg), extractMatG1 seg γ r k * extractMatInv seg k c =
        extractMatG1 seg γ r k0 * extractMatInv seg k0 c := by
      refine Finset.sum_eq_single k0 (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hinv : extractMatInv seg k c = 0 := by
        rw [extractMatInv_apply]
        split_ifs with h1 h2 h3' h4' <;> first | exact absurd h1.1 hk0 | omega | rfl
      rw [hinv, mul_zero]
    rw [hsum, extractMatG1_apply, extractMatInv_apply]
    by_cases hr0 : r.1 = 0
    · have hrc : r = c := Fin.ext (by omega)
      simp [k0, hc0, hrc]
    · have hrc : r ≠ c := fun h ↦ hr0 (by simp [h, hc0])
      have hneL : ¬ (r.1 = etaTotal seg + 1 ∧ (k0.1 : ℕ) + 1 = totalDim seg) := by
        dsimp [k0]; omega
      simp [k0, hr0, hc0, hrc, hneL]
  · by_cases hcLast : c.1 = etaTotal seg + 1
    · let kLast : Fin (totalDim seg) := ⟨totalDim seg - 1, by omega⟩
      have hsum : ∑ k : Fin (totalDim seg), extractMatG1 seg γ r k * extractMatInv seg k c =
          extractMatG1 seg γ r kLast * extractMatInv seg kLast c := by
        refine Finset.sum_eq_single kLast (fun k _ hk ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ _) h)
        have hkN : k.1 + 1 ≠ totalDim seg := fun h ↦ hk (Fin.ext (by dsimp [kLast]; omega))
        have hinv : extractMatInv seg k c = 0 := by
          rw [extractMatInv_apply]
          split_ifs with h1 h2 h3' h4' <;> first | omega | rfl
        rw [hinv, mul_zero]
      rw [hsum, extractMatG1_apply, extractMatInv_apply]
      by_cases hrLast : r.1 = etaTotal seg + 1
      · have hkN : kLast.1 + 1 = totalDim seg := by dsimp [kLast]; omega
        have hk0 : kLast.1 ≠ 0 := by dsimp [kLast]; omega
        have hrc : r = c := Fin.ext (by omega)
        simp [hcLast, hkN, hk0, hrc]
      · have hrc : r ≠ c := fun h ↦ hrLast (by simp [h, hcLast])
        have hkN : kLast.1 + 1 = totalDim seg := by dsimp [kLast]; omega
        have hk0 : kLast.1 ≠ 0 := by dsimp [kLast]; omega
        simp [hrLast, hcLast, hkN, hk0, hrc]
    · have hcMid : 0 < c.1 ∧ c.1 ≤ etaTotal seg := by omega
      let k0 : Fin (totalDim seg) := ⟨0, by omega⟩
      let kLast : Fin (totalDim seg) := ⟨totalDim seg - 1, by omega⟩
      have hk0_ne : k0 ≠ kLast := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [k0, kLast] at hv; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk0_ne.symm, Finset.mem_univ kLast⟩)]
      have h0 : extractMatG1 seg γ r k0 * extractMatInv seg k0 c = 0 := by
        have hinv : extractMatInv seg k0 c = 0 := by
          rw [extractMatInv_apply]
          have h1 : ¬ (k0.1 = 0 ∧ c.1 = 0) := by omega
          have h2 : ¬ (k0.1 + 1 = totalDim seg ∧ c.1 = etaTotal seg + 1) := by dsimp [k0]; omega
          have h3' : ¬ (0 < k0.1 ∧ k0.1 + 1 < totalDim seg) := by dsimp [k0]; omega
          rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right h3']
        rw [hinv, mul_zero]
      have hL : extractMatG1 seg γ r kLast * extractMatInv seg kLast c = 0 := by
        have hinv : extractMatInv seg kLast c = 0 := by
          rw [extractMatInv_apply]
          have h1 : ¬ (kLast.1 = 0 ∧ c.1 = 0) := by dsimp [kLast]; omega
          have h2 : ¬ (kLast.1 + 1 = totalDim seg ∧ c.1 = etaTotal seg + 1) := by omega
          have h3' : ¬ (0 < kLast.1 ∧ kLast.1 + 1 < totalDim seg) := by dsimp [kLast]; omega
          rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right h3']
        rw [hinv, mul_zero]
      rw [h0, hL, zero_add, zero_add]
      by_cases hrMid : 0 < r.1 ∧ r.1 ≤ etaTotal seg
      · have hsum_eq : ∑ k ∈ (Finset.univ.erase k0).erase kLast,
            extractMatG1 seg γ r k * extractMatInv seg k c =
            ∑ k' : Fin (totalDim seg - 2),
              extractInteriorG1 seg γ ⟨r.1 - 1, by omega⟩ k' *
                extractInteriorInv seg k' ⟨c.1 - 1, by omega⟩ := by
          refine Finset.sum_bij (fun k hk ↦ ⟨k.1 - 1, by
            have hkL : k ≠ kLast := (Finset.mem_erase.mp hk).1
            have hk2 := k.2
            have : k.1 ≠ totalDim seg - 1 := fun hL' ↦ hkL (Fin.ext hL')
            omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a ha b hb h ↦ by
              have ha0 : a ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
              have hb0 : b ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
              have ha' : 0 < a.1 := Nat.pos_of_ne_zero fun h0' ↦ ha0 (Fin.ext h0')
              have hb' : 0 < b.1 := Nat.pos_of_ne_zero fun h0' ↦ hb0 (Fin.ext h0')
              exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
            (fun k' _ ↦ by
              refine ⟨⟨k'.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
                Finset.mem_univ _⟩⟩, ?_⟩
              · intro h; have hv := congrArg Fin.val h; dsimp [kLast] at hv; omega
              · intro h; have hv := congrArg Fin.val h; dsimp [k0] at hv; omega
              · exact Fin.ext (by simp))
            (fun k hk ↦ ?_)
          have hk0' : k ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hkL' : k ≠ kLast := (Finset.mem_erase.mp hk).1
          have hk_mid : 0 < k.1 ∧ k.1 + 1 < totalDim seg := by
            refine ⟨Nat.pos_of_ne_zero fun h0' ↦ hk0' (Fin.ext h0'), ?_⟩
            have := k.2; have : k.1 ≠ totalDim seg - 1 := fun hL' ↦ hkL' (Fin.ext hL'); omega
          rw [extractMatG1_apply, extractMatInv_apply]
          have ha1 : ¬ (r.1 = 0 ∧ k.1 = 0) := by omega
          have ha2 : ¬ (r.1 = etaTotal seg + 1 ∧ k.1 + 1 = totalDim seg) := by omega
          have hb1 : ¬ (k.1 = 0 ∧ c.1 = 0) := by omega
          have hb2 : ¬ (k.1 + 1 = totalDim seg ∧ c.1 = etaTotal seg + 1) := by omega
          rw [ite_eq_right ha1, ite_eq_right ha2, dite_eq_left hrMid, dite_eq_left hk_mid,
            ite_eq_right hb1, ite_eq_right hb2, dite_eq_left hk_mid, dite_eq_left hcMid]
        rw [hsum_eq, ← Matrix.mul_apply, hmul, Matrix.one_apply]
        by_cases hrc : r = c
        · rw [ite_eq_left (Fin.ext (by simp [hrc]) :
            (⟨r.1 - 1, by omega⟩ : Fin (etaTotal seg)) = ⟨c.1 - 1, by omega⟩), ite_eq_left hrc]
        · have hsub : (⟨r.1 - 1, by omega⟩ : Fin (etaTotal seg)) ≠ ⟨c.1 - 1, by omega⟩ := fun h ↦
            hrc (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
          rw [ite_eq_right hsub, ite_eq_right hrc]
      · have hrc : r ≠ c := fun h ↦ hrMid (by rw [h]; exact hcMid)
        rw [ite_eq_right hrc]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk0' : k ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkL' : k ≠ kLast := (Finset.mem_erase.mp hk).1
        have hk0_ne : k.1 ≠ 0 := fun h ↦ hk0' (Fin.ext h)
        have hkL_ne : k.1 + 1 ≠ totalDim seg := fun h ↦ hkL' (Fin.ext (by dsimp [kLast]; omega))
        have hmat : extractMatG1 seg γ r k = 0 := by
          rw [extractMatG1_apply]
          have h1 : ¬ (r.1 = 0 ∧ k.1 = 0) := by omega
          have h2 : ¬ (r.1 = etaTotal seg + 1 ∧ k.1 + 1 = totalDim seg) := by omega
          rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right hrMid]
        rw [hmat, zero_mul]

theorem extractMatG1Per_mul_inv {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (γ : Fin m → ℝ) (hseg : ∀ i, (seg i).IsC1) :
    extractMatG1Per seg hm γ * extractMatPerInv seg = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h3 := three_le_totalDim seg hm hseg
  have hmul := extractInteriorG1_mul_inv seg γ hseg
  let k0 : Fin (totalDim seg) := ⟨0, by omega⟩
  let kLast : Fin (totalDim seg) := ⟨totalDim seg - 1, by omega⟩
  have hk0_ne : k0 ≠ kLast := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [k0, kLast] at hv; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk0_ne.symm, Finset.mem_univ kLast⟩)]
  have h0 : extractMatG1Per seg hm γ r k0 * extractMatPerInv seg k0 c = 0 := by
    have hinv : extractMatPerInv seg k0 c = 0 := by rw [extractMatPerInv_apply]; simp [k0]
    rw [hinv, mul_zero]
  have hL : extractMatG1Per seg hm γ r kLast * extractMatPerInv seg kLast c = 0 := by
    have hinv : extractMatPerInv seg kLast c = 0 := by
      rw [extractMatPerInv_apply]
      have hkL : ¬ (0 < kLast.1 ∧ kLast.1 + 1 < totalDim seg) := by dsimp [kLast]; omega
      simp [hkL]
    rw [hinv, mul_zero]
  rw [h0, hL, zero_add, zero_add]
  have hsum_eq : ∑ k ∈ (Finset.univ.erase k0).erase kLast,
      extractMatG1Per seg hm γ r k * extractMatPerInv seg k c =
      ∑ k' : Fin (totalDim seg - 2),
        extractInteriorG1 seg γ r k' * extractInteriorInv seg k' c := by
    refine Finset.sum_bij (fun k hk ↦ ⟨k.1 - 1, by
      have hkL : k ≠ kLast := (Finset.mem_erase.mp hk).1
      have hk2 := k.2; have : k.1 ≠ totalDim seg - 1 := fun hL' ↦ hkL (Fin.ext hL'); omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have ha0 : a ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        have hb0 : b ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        have ha' : 0 < a.1 := Nat.pos_of_ne_zero fun h0' ↦ ha0 (Fin.ext h0')
        have hb' : 0 < b.1 := Nat.pos_of_ne_zero fun h0' ↦ hb0 (Fin.ext h0')
        exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun k' _ ↦ by
        refine ⟨⟨k'.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
          Finset.mem_univ _⟩⟩, ?_⟩
        · intro h; have hv := congrArg Fin.val h; dsimp [kLast] at hv; omega
        · intro h; have hv := congrArg Fin.val h; dsimp [k0] at hv; omega
        · exact Fin.ext (by simp))
      (fun k hk ↦ ?_)
    have hk0' : k ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkL' : k ≠ kLast := (Finset.mem_erase.mp hk).1
    have hk_mid : 0 < k.1 ∧ k.1 + 1 < totalDim seg := by
      refine ⟨Nat.pos_of_ne_zero fun h0' ↦ hk0' (Fin.ext h0'), ?_⟩
      have := k.2; have : k.1 ≠ totalDim seg - 1 := fun hL' ↦ hkL' (Fin.ext hL'); omega
    rw [extractMatG1Per_apply, extractMatPerInv_apply, dite_eq_left hk_mid, dite_eq_left hk_mid]
  rw [hsum_eq, ← Matrix.mul_apply, hmul, Matrix.one_apply]

private lemma rank_eq_of_mul_one {d m : ℕ} {H : Matrix (Fin d) (Fin m) ℝ}
    {G : Matrix (Fin m) (Fin d) ℝ} (h : H * G = 1) : H.rank = d := by
  rw [← Matrix.rank_transpose]
  conv_rhs => rw [← Fintype.card_fin d]
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  intro v₁ v₂ hv
  have h1 : Gᵀ *ᵥ (Hᵀ *ᵥ v₁) = Gᵀ *ᵥ (Hᵀ *ᵥ v₂) := congrArg Gᵀ.mulVec hv
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h,
    Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec] at h1

private lemma extractInteriorG1_nonneg {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ)
    (hγ : ∀ i, 0 < γ i) (hseg : ∀ i, (seg i).IsC1) (r : Fin (etaTotal seg))
    (c : Fin (totalDim seg - 2)) : 0 ≤ extractInteriorG1 seg γ r c := by
  rw [extractInteriorG1_apply]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ ?_)
  · split_ifs <;> norm_num
  · dsimp only
    split_ifs
    · have ha := segAlpha_pos seg hseg i
      have hb := mul_pos (hγ i) (segBeta_pos seg hseg (by assumption))
      exact div_nonneg ha.le (add_pos ha hb).le
    · have ha := segAlpha_pos seg hseg i
      have hb := mul_pos (hγ i) (segBeta_pos seg hseg (by assumption))
      exact div_nonneg hb.le (add_pos ha hb).le
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl

private lemma sum_extractInteriorG1_col {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ)
    (hγ : ∀ i, 0 < γ i) (hseg : ∀ i, (seg i).IsC1) (c : Fin (totalDim seg - 2)) :
    ∑ r : Fin (etaTotal seg), extractInteriorG1 seg γ r c = 1 := by
  rcases extractInterior_col_cases seg hseg c with ⟨i, j, hc⟩ | ⟨l, hl, hc⟩
  · simp_rw [extractInteriorG1_col_interior seg γ hseg _ i j c hc]
    have hlt : eta seg i.1 + j.1 < etaTotal seg := by
      have h1 := eta_le_etaTotal seg (i.1 + 1); rw [eta_succ] at h1; omega
    let r0 : Fin (etaTotal seg) := ⟨eta seg i.1 + j.1, hlt⟩
    rw [Finset.sum_eq_single r0]
    · simp [r0]
    · intro r _ hne
      exact ite_eq_right fun h ↦ hne (Fin.ext (by simpa [r0] using h))
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp_rw [extractInteriorG1_col_join seg γ hseg _ hl c hc]
    obtain ⟨h0, hlt⟩ := eta_lt_etaTotal_of_lt seg hseg hl
    let r1 : Fin (etaTotal seg) := ⟨eta seg (l.1 + 1) - 1, by omega⟩
    let r2 : Fin (etaTotal seg) := ⟨eta seg (l.1 + 1), hlt⟩
    have hr12 : r1 ≠ r2 := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [r1, r2] at hv; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r2⟩)]
    have hr1v : r1.1 + 1 = eta seg (l.1 + 1) := by dsimp [r1]; omega
    have hr2v1 : r2.1 + 1 ≠ eta seg (l.1 + 1) := by dsimp [r2]; omega
    have hr2v2 : r2.1 = eta seg (l.1 + 1) := by dsimp [r2]
    let α := segAlpha seg l
    let β := γ l * segBeta seg l
    have hzero : ∑ r ∈ (Finset.univ.erase r1).erase r2,
        (if r.1 + 1 = eta seg (l.1 + 1) then α / (α + β)
        else if r.1 = eta seg (l.1 + 1) then β / (α + β)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hne2 := (Finset.mem_erase.mp hr).1
      have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have h1' : r.1 + 1 ≠ eta seg (l.1 + 1) := fun h ↦ hne1 (Fin.ext (by dsimp [r1]; omega))
      have h2' : r.1 ≠ eta seg (l.1 + 1) := fun h ↦ hne2 (Fin.ext (by dsimp [r2]; exact h))
      rw [ite_eq_right h1', ite_eq_right h2']
    rw [ite_eq_left hr1v, ite_eq_right hr2v1, ite_eq_left hr2v2, hzero, add_zero]
    have ha := segAlpha_pos seg hseg l
    have hb := mul_pos (hγ l) (segBeta_pos seg hseg hl)
    have hsum_ne : α + β ≠ 0 := ne_of_gt (add_pos ha hb)
    field_simp [hsum_ne]

private lemma support_filter_le_of_mul_ne_zero {m : ℕ} {P Q : Fin m → Prop}
    [DecidablePred P] [DecidablePred Q] (hsub : ∀ j, P j → Q j) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card :=
  Finset.card_le_card fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub j (Finset.mem_filter.mp hj).2⟩

private lemma extractInteriorG1_ne_zero_imp {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ)
    (hseg : ∀ i, (seg i).IsC1) (r : Fin (etaTotal seg)) (c : Fin (totalDim seg - 2))
    (hne : extractInteriorG1 seg γ r c ≠ 0) :
    extractInterior seg r c ≠ 0 := by
  rcases extractInterior_col_cases seg hseg c with ⟨i, j, hc⟩ | ⟨l, hl, hc⟩
  · rw [extractInteriorG1_col_interior seg γ hseg r i j c hc] at hne
    rwa [extractInterior_col_interior seg hseg r i j c hc]
  · rw [extractInteriorG1_col_join seg γ hseg r hl c hc] at hne
    rw [extractInterior_col_join seg hseg r hl c hc]
    by_cases h1 : r.1 + 1 = eta seg (l.1 + 1)
    · rw [ite_eq_left h1]
      exact div_ne_zero (ne_of_gt (segAlpha_pos seg hseg l))
        (ne_of_gt (add_pos (segAlpha_pos seg hseg l) (segBeta_pos seg hseg hl)))
    · have h2 : r.1 = eta seg (l.1 + 1) := by
        by_contra h2'; exact hne (by dsimp only; rw [ite_eq_right h1, ite_eq_right h2'])
      rw [ite_eq_right h1, ite_eq_left h2]
      exact div_ne_zero (ne_of_gt (segBeta_pos seg hseg hl))
        (ne_of_gt (add_pos (segAlpha_pos seg hseg l) (segBeta_pos seg hseg hl)))

/-- Non-periodic $G^1$ extraction matrix `extractMatG1 seg γ` is DTA-compatible with row
sparsity `≤ 5` (`rem:geometric-continuity`, `conics_2d.tex:317`). -/
theorem isDtaMatrix_extractMatG1 {m : ℕ} (seg : Fin m → NurbsSegment) (γ : Fin m → ℝ)
    (hm : 0 < m) (hγ : ∀ i, 0 < γ i) (hseg : ∀ i, (seg i).IsC1) :
    IsDtaMatrix (extractMatG1 seg γ) 5 := by
  have hdta := isDtaMatrix_extractMat seg hm hseg
  rw [isDtaMatrix_iff] at hdta ⊢
  refine ⟨rank_eq_of_mul_one (extractMatG1_mul_inv seg γ hm hseg), ?_, ?_, ?_⟩
  · intro c
    have h3 := three_le_totalDim seg hm hseg
    have heta := etaTotal_pos seg hm hseg
    by_cases hc0 : c.1 = 0
    · let r0 : Fin (mdbDim seg) := ⟨0, by rw [mdbDim_def]; omega⟩
      rw [Finset.sum_eq_single r0]
      · simp [extractMatG1_apply, r0, hc0]
      · intro r _ hne
        have hr0 : r.1 ≠ 0 := fun h ↦ hne (Fin.ext (by simpa [r0] using h))
        rw [extractMatG1_apply]
        have h1 : ¬ (r.1 = 0 ∧ c.1 = 0) := by intro h; exact hr0 h.1
        have h2 : ¬ (r.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg) := by omega
        have h3' : ¬ (0 < c.1 ∧ c.1 + 1 < totalDim seg) := by omega
        rw [ite_eq_right h1, ite_eq_right h2]
        by_cases hrMid : 0 < r.1 ∧ r.1 ≤ etaTotal seg
        · rw [dite_eq_left hrMid, dite_eq_right h3']
        · rw [dite_eq_right hrMid]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hcLast : c.1 + 1 = totalDim seg
      · let rLast : Fin (mdbDim seg) := ⟨etaTotal seg + 1, by rw [mdbDim_def]; omega⟩
        rw [Finset.sum_eq_single rLast]
        · simp [extractMatG1_apply, rLast, hcLast]
        · intro r _ hne
          have hrL : r.1 ≠ etaTotal seg + 1 := fun h ↦ hne (Fin.ext (by simpa [rLast] using h))
          rw [extractMatG1_apply]; simp [hrL, hc0, hcLast]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hcMid : 0 < c.1 ∧ c.1 + 1 < totalDim seg := by have := c.2; omega
        let r0 : Fin (mdbDim seg) := ⟨0, by rw [mdbDim_def]; omega⟩
        let rLast : Fin (mdbDim seg) := ⟨etaTotal seg + 1, by rw [mdbDim_def]; omega⟩
        have hr0_ne : r0 ≠ rLast := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [r0, rLast] at hv; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr0_ne.symm, Finset.mem_univ rLast⟩)]
        have h0 : extractMatG1 seg γ r0 c = 0 := by
          rw [extractMatG1_apply]; simp [r0, hc0, hcLast]
        have hL : extractMatG1 seg γ rLast c = 0 := by
          rw [extractMatG1_apply]; simp [rLast, hcLast]
        rw [h0, hL, zero_add, zero_add]
        have hsum_eq : ∑ r ∈ (Finset.univ.erase r0).erase rLast, extractMatG1 seg γ r c =
            ∑ r' : Fin (etaTotal seg), extractInteriorG1 seg γ r' ⟨c.1 - 1, by omega⟩ := by
          refine Finset.sum_bij (fun r hr ↦ ⟨r.1 - 1, by
            have hrL : r ≠ rLast := (Finset.mem_erase.mp hr).1
            have hr2 : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
            have : r.1 ≠ etaTotal seg + 1 := fun hL' ↦ hrL (Fin.ext hL'); omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a ha b hb h ↦ by
              have ha0 : a ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
              have hb0 : b ≠ r0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
              have ha' : 0 < a.1 := Nat.pos_of_ne_zero fun h0' ↦ ha0 (Fin.ext h0')
              have hb' : 0 < b.1 := Nat.pos_of_ne_zero fun h0' ↦ hb0 (Fin.ext h0')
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
            refine ⟨Nat.pos_of_ne_zero fun h0' ↦ hr0' (Fin.ext h0'), ?_⟩
            have hr2 : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
            have : r.1 ≠ etaTotal seg + 1 := fun hL' ↦ hrL' (Fin.ext hL'); omega
          rw [extractMatG1_apply]
          have h1 : ¬ (r.1 = 0 ∧ c.1 = 0) := by omega
          have h2 : ¬ (r.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg) := by omega
          rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left hrMid, dite_eq_left hcMid]
        rw [hsum_eq, sum_extractInteriorG1_col seg γ hγ hseg]
  · intro r c
    rw [extractMatG1_apply]
    split_ifs
    · exact zero_le_one
    · exact zero_le_one
    · exact extractInteriorG1_nonneg seg γ hγ hseg _ _
    · exact le_rfl
    · exact le_rfl
  · intro r
    refine (support_filter_le_of_mul_ne_zero fun c hne ↦ ?_).trans (hdta.2.2.2 r)
    rw [extractMatG1_apply] at hne
    rw [extractMat_apply]
    split_ifs at hne ⊢
    · exact hne
    · exact hne
    · exact extractInteriorG1_ne_zero_imp seg γ hseg _ _ hne
    · exact hne
    · exact hne

/-- Periodic $G^1$ extraction matrix `extractMatG1Per seg hm γ` is DTA-compatible with row
sparsity `≤ 5` (`rem:geometric-continuity`). -/
theorem isDtaMatrix_extractMatG1Per {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (γ : Fin m → ℝ) (hγ : ∀ i, 0 < γ i) (hseg : ∀ i, (seg i).IsC1) :
    IsDtaMatrix (extractMatG1Per seg hm γ) 5 := by
  have hdta := isDtaMatrix_extractMatPer seg hm hseg
  rw [isDtaMatrix_iff] at hdta ⊢
  refine ⟨rank_eq_of_mul_one (extractMatG1Per_mul_inv seg hm γ hseg), ?_, ?_, ?_⟩
  · intro c
    have heta := etaTotal_pos seg hm hseg
    by_cases hcMid : 0 < c.1 ∧ c.1 + 1 < totalDim seg
    · have hsum : ∑ r : Fin (etaTotal seg), extractMatG1Per seg hm γ r c =
          ∑ r : Fin (etaTotal seg), extractInteriorG1 seg γ r ⟨c.1 - 1, by omega⟩ :=
        Finset.sum_congr rfl fun r _ ↦ by rw [extractMatG1Per_apply, dite_eq_left hcMid]
      rw [hsum, sum_extractInteriorG1_col seg γ hγ hseg]
    · simp_rw [extractMatG1Per_apply, dite_eq_right hcMid, Finset.sum_add_distrib]
      let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
      let α := segAlpha seg iLast
      let β := γ iLast * segBetaPer seg hm iLast
      let r0 : Fin (etaTotal seg) := ⟨0, heta⟩
      let rLast : Fin (etaTotal seg) := ⟨etaTotal seg - 1, by omega⟩
      have h1 : ∑ r : Fin (etaTotal seg), (if r.1 = 0 then β / (α + β) else 0) =
          β / (α + β) := by
        rw [Finset.sum_eq_single r0]
        · simp [r0, iLast, α, β]
        · intro r _ hne; exact ite_eq_right fun h ↦ hne (Fin.ext (by simpa [r0] using h))
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ r : Fin (etaTotal seg),
          (if r.1 + 1 = etaTotal seg then α / (α + β) else 0) = α / (α + β) := by
        rw [Finset.sum_eq_single rLast]
        · have hrL : rLast.1 + 1 = etaTotal seg := by dsimp [rLast]; omega
          rw [ite_eq_left hrL]
        · intro r _ hne; exact ite_eq_right fun h ↦ hne (Fin.ext (by dsimp [rLast]; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]
      have ha := segAlpha_pos seg hseg iLast
      have hb := mul_pos (hγ iLast) (segBetaPer_pos seg hm hseg iLast)
      have hne : α + β ≠ 0 := ne_of_gt (add_pos ha hb)
      field_simp [hne]; ring
  · intro r c
    rw [extractMatG1Per_apply]
    by_cases hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg
    · rw [dite_eq_left hc]; exact extractInteriorG1_nonneg seg γ hγ hseg _ _
    · rw [dite_eq_right hc]; dsimp only
      let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
      have ha := segAlpha_pos seg hseg iLast
      have hb := mul_pos (hγ iLast) (segBetaPer_pos seg hm hseg iLast)
      have hab := add_pos ha hb
      refine add_nonneg ?_ ?_
      · by_cases h0 : r.1 = 0
        · rw [ite_eq_left h0]; exact div_nonneg hb.le hab.le
        · rw [ite_eq_right h0]
      · by_cases hL : r.1 + 1 = etaTotal seg
        · rw [ite_eq_left hL]; exact div_nonneg ha.le hab.le
        · rw [ite_eq_right hL]
  · intro r
    refine (support_filter_le_of_mul_ne_zero fun c hne ↦ ?_).trans (hdta.2.2.2 r)
    rw [extractMatG1Per_apply] at hne
    rw [extractMatPer_apply]
    by_cases hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg
    · rw [dite_eq_left hc] at hne ⊢
      exact extractInteriorG1_ne_zero_imp seg γ hseg r _ hne
    · rw [dite_eq_right hc]; dsimp only
      let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
      have ha := segAlpha_pos seg hseg iLast
      have hb := segBetaPer_pos seg hm hseg iLast
      have hab := add_pos ha hb
      by_cases h0 : r.1 = 0
      · have hpos : 0 < segBetaPer seg hm iLast / (segAlpha seg iLast + segBetaPer seg hm iLast) :=
          div_pos hb hab
        have hnonneg : 0 ≤ if r.1 + 1 = etaTotal seg then
            segAlpha seg iLast / (segAlpha seg iLast + segBetaPer seg hm iLast) else 0 := by
          split_ifs
          · exact (div_pos ha hab).le
          · exact le_rfl
        rw [ite_eq_left h0]
        exact ne_of_gt (add_pos_of_pos_of_nonneg hpos hnonneg)
      · have hL : r.1 + 1 = etaTotal seg := by
          by_contra hL'; rw [dite_eq_right hc] at hne
          exact hne (by dsimp only; rw [ite_eq_right h0, ite_eq_right hL', add_zero])
        rw [ite_eq_right h0, ite_eq_left hL, zero_add]
        exact div_ne_zero (ne_of_gt ha) (ne_of_gt hab)

/-! ### 3. $G^1$ Join Conditions (`rem:geometric-continuity`) -/

/-- Segmentwise $G^1$ join condition (`conics_2d.tex:305-309`):
`f₂ = f₃` and `α_i (f₂ - f₁) = γ_i β_i (f₄ - f₃)`. -/
def IsG1JoinCoeffs {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1)
    (γ : Fin m → ℝ) (g : Fin (totalDim seg) → ℝ) : Prop :=
  ∀ i : Fin m, ∀ hi : i.1 + 1 < m,
    let iNext : Fin m := ⟨i.1 + 1, hi⟩
    let d := (seg i).dim
    let f₁ := g (globalCol seg i ⟨d - 2, by have := (hseg i).three_le_dim; omega⟩)
    let f₂ := g (globalCol seg i ⟨d - 1, by have := (hseg i).three_le_dim; omega⟩)
    let f₃ := g (globalCol seg iNext ⟨0, by have := (hseg iNext).three_le_dim; omega⟩)
    let f₄ := g (globalCol seg iNext ⟨1, by have := (hseg iNext).three_le_dim; omega⟩)
    f₂ = f₃ ∧ segAlpha seg i * (f₂ - f₁) = γ i * segBeta seg i * (f₄ - f₃)

theorem isG1JoinCoeffs_iff {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1)
    (γ : Fin m → ℝ) (g : Fin (totalDim seg) → ℝ) :
    IsG1JoinCoeffs seg hseg γ g ↔
      ∀ i : Fin m, ∀ hi : i.1 + 1 < m,
        let iNext : Fin m := ⟨i.1 + 1, hi⟩
        let d := (seg i).dim
        let f₁ := g (globalCol seg i ⟨d - 2, by have := (hseg i).three_le_dim; omega⟩)
        let f₂ := g (globalCol seg i ⟨d - 1, by have := (hseg i).three_le_dim; omega⟩)
        let f₃ := g (globalCol seg iNext ⟨0, by have := (hseg iNext).three_le_dim; omega⟩)
        let f₄ := g (globalCol seg iNext ⟨1, by have := (hseg iNext).three_le_dim; omega⟩)
        f₂ = f₃ ∧ segAlpha seg i * (f₂ - f₁) = γ i * segBeta seg i * (f₄ - f₃) := by
  exact Iff.rfl

private lemma g1_join_balance {α β u v : ℝ} (ha : 0 < α) (hb : 0 < β) :
    let m := (α / (α + β)) * u + (β / (α + β)) * v
    α * (m - u) = β * (v - m) := by
  have hab : α + β ≠ 0 := ne_of_gt (add_pos ha hb)
  dsimp only
  field_simp [hab]
  ring

/-- Every vector `(extractMatG1 seg γ)ᵀ *ᵥ a` satisfies `IsG1JoinCoeffs seg hseg γ`. -/
theorem isG1JoinCoeffs_extractMatG1_transpose {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (γ : Fin m → ℝ) (hγ : ∀ i, 0 < γ i) (hseg : ∀ i, (seg i).IsC1)
    (a : Fin (mdbDim seg) → ℝ) :
    IsG1JoinCoeffs seg hseg γ ((extractMatG1 seg γ)ᵀ *ᵥ a) := by
  rw [isG1JoinCoeffs_iff]
  intro i hi
  let iNext : Fin m := ⟨i.1 + 1, hi⟩
  have h3 := three_le_totalDim seg hm hseg
  have heta := etaTotal_pos seg hm hseg
  have hi3 := (hseg i).three_le_dim
  have hiN3 := (hseg iNext).three_le_dim
  have hle : cumDim seg (iNext.1 + 1) ≤ totalDim seg := cumDim_le_totalDim seg _
  rw [cumDim_succ] at hle
  have hsucc : cumDim seg (i.1 + 1) = cumDim seg i.1 + (seg i).dim := cumDim_succ seg i
  have hm_mid : ∀ j : Fin (totalDim seg), (hj0 : 0 < j.1) → (hjL : j.1 + 1 < totalDim seg) →
      ((extractMatG1 seg γ)ᵀ *ᵥ a) j =
        ∑ r' : Fin (etaTotal seg),
          extractInteriorG1 seg γ r' ⟨j.1 - 1, by omega⟩ *
            a ⟨r'.1 + 1, by rw [mdbDim_def]; omega⟩ := by
    intro c hc0 hcL
    rw [Matrix.mulVec, dotProduct]
    let r0 : Fin (mdbDim seg) := ⟨0, by rw [mdbDim_def]; omega⟩
    let rLast : Fin (mdbDim seg) := ⟨etaTotal seg + 1, by rw [mdbDim_def]; omega⟩
    have hr0_ne : r0 ≠ rLast := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [r0, rLast] at hv; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr0_ne.symm, Finset.mem_univ rLast⟩)]
    have hz0 : (extractMatG1 seg γ)ᵀ c r0 * a r0 = 0 := by
      rw [Matrix.transpose_apply, extractMatG1_apply]
      have h1 : ¬ (r0.1 = 0 ∧ c.1 = 0) := by omega
      have h2 : ¬ (r0.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg) := by dsimp [r0]; omega
      have h3' : ¬ (0 < r0.1 ∧ r0.1 ≤ etaTotal seg) := by dsimp [r0]; omega
      rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right h3', zero_mul]
    have hzL : (extractMatG1 seg γ)ᵀ c rLast * a rLast = 0 := by
      rw [Matrix.transpose_apply, extractMatG1_apply]
      have h1 : ¬ (rLast.1 = 0 ∧ c.1 = 0) := by dsimp [rLast]; omega
      have h2 : ¬ (rLast.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg) := by omega
      have h3' : ¬ (0 < rLast.1 ∧ rLast.1 ≤ etaTotal seg) := by dsimp [rLast]; omega
      rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right h3', zero_mul]
    rw [hz0, hzL, zero_add, zero_add]
    refine Finset.sum_bij (fun r hr ↦ ⟨r.1 - 1, by
      have hrL : r ≠ rLast := (Finset.mem_erase.mp hr).1
      have hr2 : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
      have : r.1 ≠ etaTotal seg + 1 := fun hL ↦ hrL (Fin.ext hL); omega⟩)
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
      have : r.1 ≠ etaTotal seg + 1 := fun hL ↦ hrL' (Fin.ext hL); omega
    rw [Matrix.transpose_apply, extractMatG1_apply]
    have h1 : ¬ (r.1 = 0 ∧ c.1 = 0) := by omega
    have h2 : ¬ (r.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg) := by omega
    rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left hrMid, dite_eq_left ⟨hc0, hcL⟩]
    have hr_lt : r.1 - 1 + 1 < mdbDim seg := by
      have hm_eq : mdbDim seg = etaTotal seg + 2 := mdbDim_def seg
      have hr2 : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
      omega
    have hr_eq : (⟨r.1 - 1 + 1, hr_lt⟩ : Fin (mdbDim seg)) = r := Fin.ext (by dsimp; omega)
    rw [hr_eq]
  let a' : Fin (etaTotal seg) → ℝ := fun r' ↦ a ⟨r'.1 + 1, by rw [mdbDim_def]; omega⟩
  dsimp only
  have hg1 : (globalCol seg i ⟨(seg i).dim - 2, by omega⟩).1 = cumDim seg i.1 + ((seg i).dim - 2) :=
    globalCol_val _ _ _
  have hg2 : (globalCol seg i ⟨(seg i).dim - 1, by omega⟩).1 = cumDim seg i.1 + ((seg i).dim - 1) :=
    globalCol_val _ _ _
  have hg3 : (globalCol seg iNext ⟨0, by omega⟩).1 = cumDim seg iNext.1 + 0 :=
    globalCol_val _ _ _
  have hg4 : (globalCol seg iNext ⟨1, by omega⟩).1 = cumDim seg iNext.1 + 1 :=
    globalCol_val _ _ _
  have hc3_val : cumDim seg iNext.1 = cumDim seg (i.1 + 1) := rfl
  have hm1_0 : 0 < (globalCol seg i ⟨(seg i).dim - 2, by omega⟩).1 := by omega
  have hm1_L : (globalCol seg i ⟨(seg i).dim - 2, by omega⟩).1 + 1 < totalDim seg := by omega
  have hm2_0 : 0 < (globalCol seg i ⟨(seg i).dim - 1, by omega⟩).1 := by omega
  have hm2_L : (globalCol seg i ⟨(seg i).dim - 1, by omega⟩).1 + 1 < totalDim seg := by omega
  have hm3_0 : 0 < (globalCol seg iNext ⟨0, by omega⟩).1 := by omega
  have hm3_L : (globalCol seg iNext ⟨0, by omega⟩).1 + 1 < totalDim seg := by omega
  have hm4_0 : 0 < (globalCol seg iNext ⟨1, by omega⟩).1 := by omega
  have hm4_L : (globalCol seg iNext ⟨1, by omega⟩).1 + 1 < totalDim seg := by omega
  rw [hm_mid (globalCol seg i ⟨(seg i).dim - 2, by omega⟩) hm1_0 hm1_L,
    hm_mid (globalCol seg i ⟨(seg i).dim - 1, by omega⟩) hm2_0 hm2_L,
    hm_mid (globalCol seg iNext ⟨0, by omega⟩) hm3_0 hm3_L,
    hm_mid (globalCol seg iNext ⟨1, by omega⟩) hm4_0 hm4_L]
  let jLast : Fin ((seg i).dim - 2) := ⟨(seg i).dim - 3, by omega⟩
  let jZero : Fin ((seg iNext).dim - 2) := ⟨0, by omega⟩
  obtain ⟨_, hlt⟩ := eta_lt_etaTotal_of_lt seg hseg hi
  let r1 : Fin (etaTotal seg) := ⟨eta seg (i.1 + 1) - 1, by omega⟩
  let r2 : Fin (etaTotal seg) := ⟨eta seg (i.1 + 1), hlt⟩
  let c₁ : Fin (totalDim seg - 2) :=
    ⟨(globalCol seg i ⟨(seg i).dim - 2, by omega⟩).1 - 1, by omega⟩
  let c₂ : Fin (totalDim seg - 2) :=
    ⟨(globalCol seg i ⟨(seg i).dim - 1, by omega⟩).1 - 1, by omega⟩
  let c₃ : Fin (totalDim seg - 2) :=
    ⟨(globalCol seg iNext ⟨0, by omega⟩).1 - 1, by omega⟩
  let c₄ : Fin (totalDim seg - 2) :=
    ⟨(globalCol seg iNext ⟨1, by omega⟩).1 - 1, by omega⟩
  have h1 : (∑ r' : Fin (etaTotal seg), extractInteriorG1 seg γ r' c₁ * a' r') = a' r1 := by
    have hc1 : c₁.1 = cumDim seg i.1 + jLast.1 := by dsimp [c₁, jLast]; omega
    simp_rw [extractInteriorG1_col_interior seg γ hseg _ i jLast c₁ hc1]
    rw [Finset.sum_eq_single r1]
    · have hr1 : r1.1 = eta seg i.1 + jLast.1 := by dsimp [r1, jLast]; rw [eta_succ]; omega
      rw [ite_eq_left hr1, one_mul]
    · intro r' _ hne
      have hne' : r'.1 ≠ eta seg i.1 + jLast.1 := fun h ↦
        hne (Fin.ext (by dsimp [r1]; dsimp [jLast] at h; rw [eta_succ]; omega))
      rw [ite_eq_right hne', zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : (∑ r' : Fin (etaTotal seg), extractInteriorG1 seg γ r' c₄ * a' r') = a' r2 := by
    have hc4 : c₄.1 = cumDim seg iNext.1 + jZero.1 := by dsimp [c₄, jZero]; omega
    simp_rw [extractInteriorG1_col_interior seg γ hseg _ iNext jZero c₄ hc4]
    rw [Finset.sum_eq_single r2]
    · have hr2 : r2.1 = eta seg iNext.1 + jZero.1 := by dsimp [r2, jZero, iNext]
      rw [ite_eq_left hr2, one_mul]
    · intro r' _ hne
      have hne' : r'.1 ≠ eta seg iNext.1 + jZero.1 := fun h ↦
        hne (Fin.ext (by dsimp [r2, jZero, iNext] at *; omega))
      rw [ite_eq_right hne', zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hjoin_dot : ∀ c' : Fin (totalDim seg - 2),
      (c'.1 + 1 = cumDim seg (i.1 + 1) - 1 ∨ c'.1 + 1 = cumDim seg (i.1 + 1)) →
      (∑ r' : Fin (etaTotal seg), extractInteriorG1 seg γ r' c' * a' r') =
        (segAlpha seg i / (segAlpha seg i + γ i * segBeta seg i)) * a' r1 +
          ((γ i * segBeta seg i) / (segAlpha seg i + γ i * segBeta seg i)) * a' r2 := by
    intro c' hc'
    simp_rw [extractInteriorG1_col_join seg γ hseg _ hi c' hc']
    have hr12 : r1 ≠ r2 := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [r1, r2] at hv; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r2⟩)]
    have hzero : ∑ r' ∈ (Finset.univ.erase r1).erase r2,
        (if r'.1 + 1 = eta seg (i.1 + 1) then
          segAlpha seg i / (segAlpha seg i + γ i * segBeta seg i)
        else if r'.1 = eta seg (i.1 + 1) then
          (γ i * segBeta seg i) / (segAlpha seg i + γ i * segBeta seg i)
        else 0) * a' r' = 0 := by
      refine Finset.sum_eq_zero fun r' hr' ↦ ?_
      have hne2 := (Finset.mem_erase.mp hr').1
      have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr').2).1
      have h1' : r'.1 + 1 ≠ eta seg (i.1 + 1) := fun h ↦ hne1 (Fin.ext (by dsimp [r1]; omega))
      have h2' : r'.1 ≠ eta seg (i.1 + 1) := fun h ↦ hne2 (Fin.ext (by dsimp [r2]; exact h))
      rw [ite_eq_right h1', ite_eq_right h2', zero_mul]
    rw [hzero, add_zero]
    have hr1v : r1.1 + 1 = eta seg (i.1 + 1) := by dsimp [r1]; omega
    have hr2v1 : r2.1 + 1 ≠ eta seg (i.1 + 1) := by dsimp [r2]; omega
    have hr2v2 : r2.1 = eta seg (i.1 + 1) := by dsimp [r2]
    rw [ite_eq_left hr1v, ite_eq_right hr2v1, ite_eq_left hr2v2]
  have h2 := hjoin_dot c₂ (Or.inl (by dsimp [c₂]; omega))
  have h3 := hjoin_dot c₃ (Or.inr (by dsimp [c₃]; omega))
  refine ⟨h2.trans h3.symm, ?_⟩
  rw [h1, h2, h3, h4]
  exact g1_join_balance (segAlpha_pos seg hseg i) (mul_pos (hγ i) (segBeta_pos seg hseg hi))

/-- Left and right one-sided derivatives of any piecewise-NURBS function satisfying `IsG1JoinCoeffs`
have tangent ratio `f'_left = γ_i • f'_right` at segment join `i`. -/
theorem g1Join_left_right_tangent_ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1) (γ : Fin m → ℝ)
    {i : Fin m} {hi : i.1 + 1 < m}
    (cL : Fin (seg i).dim → E) (cR : Fin (seg ⟨i.1 + 1, hi⟩).dim → E)
    (hderiv : segAlpha seg i •
        (cL ⟨(seg i).dim - 1, by have := (hseg i).three_le_dim; omega⟩ -
          cL ⟨(seg i).dim - 2, by have := (hseg i).three_le_dim; omega⟩) =
      γ i • (segBeta seg i •
        (cR ⟨1, by have := (hseg ⟨i.1 + 1, hi⟩).three_le_dim; omega⟩ -
          cR ⟨0, by have := (hseg ⟨i.1 + 1, hi⟩).three_le_dim; omega⟩))) :
    let iNext : Fin m := ⟨i.1 + 1, hi⟩
    derivWithin (fun u ↦ ∑ j : Fin (seg i).dim, (seg i).basisFun j u • cL j)
        (Set.Icc (seg i).a (seg i).b) (seg i).b =
      γ i • derivWithin (fun u ↦ ∑ j : Fin (seg iNext).dim, (seg iNext).basisFun j u • cR j)
        (Set.Icc (seg iNext).a (seg iNext).b) (seg iNext).a := by
  intro iNext
  have hdL := ((hseg i).linearComb_hasDerivWithinAt_right cL).2.derivWithin
    (uniqueDiffOn_Icc (hseg i).lt_endpoints _ ⟨(hseg i).lt_endpoints.le, le_rfl⟩)
  have hdR := ((hseg iNext).linearComb_hasDerivWithinAt_left cR).2.derivWithin
    (uniqueDiffOn_Icc (hseg iNext).lt_endpoints _ ⟨le_rfl, (hseg iNext).lt_endpoints.le⟩)
  rw [hdL, hdR]
  have hα : segAlpha seg i = (seg i).rightDerivCoeff := segAlpha_def _ _
  have hβ : segBeta seg i = (seg iNext).leftDerivCoeff := by rw [segBeta_def, dite_eq_left hi]
  rwa [hα, hβ] at hderiv

end Papers.arxiv_2012_03229
