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

public import Papers.arxiv_2012_03229.PiecewiseNurbs

import Mathlib.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# DTA Extraction Properties and Right Inverses for Multi-Segment Splines

Proves the extraction-matrix structure, right inverses, full row rank, column-sum, nonnegativity,
and row-sparsity (`≤ 5`) DTA properties for `extractInterior`, `extractMat`, and `extractMatPer`
from Sections 2.2–2.3 of `arXiv:2012.03229`:

1. **Index decomposition**: exact bijection `Fin (etaTotal seg) ≃ Σ i, Fin ((seg i).dim - 2)` and
   disjoint column classification of `extractInterior` into unit interior columns and `C^1` join
   columns.
2. **Explicit right inverses (`eq:mdbC1Extraction-inv`)**: `extractInteriorInv` (`G^c`),
   `extractMatInv` (`G`), and `extractMatPerInv` (`G^{per}`), proving `H^c * G^c = 1`,
   `H * G = 1`, and `H^{per} * G^{per} = 1`.
3. **DTA compatibility**: full row rank via right-invertibility, unit column sums, entrywise
   nonnegativity, and row sparsity `≤ 5` (`isDtaMatrix_extractMat`, `isDtaMatrix_extractMatPer`).

## Source correspondence (`arXiv:2012.03229v1`)

* Section 2.2 (`conics_2d.tex:181-222`): `extractInterior_mul_inv`,
  `isDtaMatrix_extractMat`, `isDtaMatrix_extractMatPer`.
* Section 2.3 (`conics_2d.tex:325-351`):
  `extractInteriorInv`, `extractMatInv`, `extractMatPerInv`, `extractMat_mul_inv`,
  `extractMatPer_mul_inv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-! ### 1. Segment Index Arithmetic and Interior Matrix Structure -/

theorem seg_dim_sub_two_pos {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1)
    (i : Fin m) : 0 < (seg i).dim - 2 := by
  have := (hseg i).three_le_dim; omega

theorem etaTotal_pos {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) : 0 < etaTotal seg := by
  rw [etaTotal_eq_sum]
  have h0 : (seg ⟨0, hm⟩).dim - 2 ≤ ∑ l : Fin m, ((seg l).dim - 2) :=
    Finset.single_le_sum (f := fun l ↦ (seg l).dim - 2) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hm⟩ : Fin m))
  have hpos := seg_dim_sub_two_pos seg hseg ⟨0, hm⟩
  omega

theorem three_le_totalDim {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) : 3 ≤ totalDim seg := by
  rw [cumDim_m_eq_sum]
  have h0 : (seg ⟨0, hm⟩).dim ≤ ∑ l : Fin m, (seg l).dim :=
    Finset.single_le_sum (f := fun l ↦ (seg l).dim) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hm⟩ : Fin m))
  have hdim := (hseg ⟨0, hm⟩).three_le_dim
  omega

theorem eta_lt_etaTotal_of_lt {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1)
    {i : Fin m} (hi : i.1 + 1 < m) : 0 < eta seg (i.1 + 1) ∧ eta seg (i.1 + 1) < etaTotal seg := by
  have h0 : 0 < eta seg (i.1 + 1) := by
    rw [eta_succ]
    have := seg_dim_sub_two_pos seg hseg i
    omega
  have hlt : eta seg (i.1 + 1) < etaTotal seg := by
    let iNext : Fin m := ⟨i.1 + 1, hi⟩
    have hle : eta seg (iNext.1 + 1) ≤ etaTotal seg := eta_le_etaTotal seg _
    have hsucc : eta seg (iNext.1 + 1) = eta seg iNext.1 + ((seg iNext).dim - 2) :=
      eta_succ seg iNext
    have hpos := seg_dim_sub_two_pos seg hseg iNext
    have heq : eta seg iNext.1 = eta seg (i.1 + 1) := rfl
    rw [heq] at hsucc
    omega
  exact ⟨h0, hlt⟩

theorem eta_pair_inj {m : ℕ} (seg : Fin m → NurbsSegment) {i₁ i₂ : Fin m}
    {j₁ : Fin ((seg i₁).dim - 2)} {j₂ : Fin ((seg i₂).dim - 2)}
    (h : eta seg i₁.1 + j₁.1 = eta seg i₂.1 + j₂.1) :
    i₁ = i₂ ∧ (j₁ : ℕ) = (j₂ : ℕ) := by
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
  · have hle : eta seg (i₁.1 + 1) ≤ eta seg i₂.1 := eta_monotone seg hlt
    rw [eta_succ] at hle; omega
  · have hi : i₁ = i₂ := Fin.ext heq
    subst hi; exact ⟨rfl, by omega⟩
  · have hle : eta seg (i₂.1 + 1) ≤ eta seg i₁.1 := eta_monotone seg hgt
    rw [eta_succ] at hle; omega

theorem exists_eta_pair {m : ℕ} (seg : Fin m → NurbsSegment) (r : Fin (etaTotal seg)) :
    ∃ i : Fin m, ∃ j : Fin ((seg i).dim - 2), r.1 = eta seg i.1 + j.1 := by
  have hr : r.1 < eta seg m := by simpa only [etaTotal_def] using r.2
  have hpos : ∃ i : Fin m, eta seg i.1 ≤ r.1 ∧ r.1 < eta seg (i.1 + 1) := by
    suffices ∀ k ≤ m, r.1 < eta seg k →
        ∃ i : Fin m, eta seg i.1 ≤ r.1 ∧ r.1 < eta seg (i.1 + 1) from
      this m le_rfl hr
    intro k hk hrk
    induction k with
    | zero => simp at hrk
    | succ k ih =>
      by_cases hlt : r.1 < eta seg k
      · exact ih (Nat.le_of_lt hk) hlt
      · exact ⟨⟨k, hk⟩, le_of_not_gt hlt, hrk⟩
  obtain ⟨i, hi_lo, hi_hi⟩ := hpos
  rw [eta_succ] at hi_hi
  exact ⟨i, ⟨r.1 - eta seg i.1, by omega⟩, by dsimp; omega⟩

theorem cumDim_interior_inj {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1)
    {i₁ i₂ : Fin m} {j₁ : Fin ((seg i₁).dim - 2)} {j₂ : Fin ((seg i₂).dim - 2)}
    (h : cumDim seg i₁.1 + j₁.1 = cumDim seg i₂.1 + j₂.1) :
    i₁ = i₂ ∧ (j₁ : ℕ) = (j₂ : ℕ) := by
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
  · have hle : cumDim seg (i₁.1 + 1) ≤ cumDim seg i₂.1 := cumDim_monotone seg hlt
    rw [cumDim_succ] at hle
    have := (hseg i₁).three_le_dim
    omega
  · have hi : i₁ = i₂ := Fin.ext heq
    subst hi; exact ⟨rfl, by omega⟩
  · have hle : cumDim seg (i₂.1 + 1) ≤ cumDim seg i₁.1 := cumDim_monotone seg hgt
    rw [cumDim_succ] at hle
    have := (hseg i₂).three_le_dim
    omega

theorem cumDim_interior_ne_join {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) (i : Fin m) (j : Fin ((seg i).dim - 2)) (l : Fin m) :
    cumDim seg i.1 + j.1 + 1 ≠ cumDim seg (l.1 + 1) - 1 ∧
      cumDim seg i.1 + j.1 + 1 ≠ cumDim seg (l.1 + 1) := by
  have hi3 := (hseg i).three_le_dim
  have hl3 := (hseg l).three_le_dim
  rcases lt_trichotomy i.1 l.1 with hlt | heq | hgt
  · have hle : cumDim seg (i.1 + 1) ≤ cumDim seg l.1 := cumDim_monotone seg hlt
    rw [cumDim_succ] at hle
    rw [cumDim_succ]
    omega
  · have hil : i = l := Fin.ext heq
    subst hil
    rw [cumDim_succ]
    omega
  · have hle : cumDim seg (l.1 + 1) ≤ cumDim seg i.1 := cumDim_monotone seg hgt
    omega

theorem join_col_inj {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1)
    {l₁ l₂ : Fin m} {k : ℕ}
    (h1 : k = cumDim seg (l₁.1 + 1) - 1 ∨ k = cumDim seg (l₁.1 + 1))
    (h2 : k = cumDim seg (l₂.1 + 1) - 1 ∨ k = cumDim seg (l₂.1 + 1)) :
    l₁ = l₂ := by
  rcases lt_trichotomy l₁.1 l₂.1 with hlt | heq | hgt
  · have hle : cumDim seg (l₁.1 + 1) ≤ cumDim seg l₂.1 := cumDim_monotone seg hlt
    have hsucc := cumDim_succ seg l₂
    have := (hseg l₂).three_le_dim
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> omega
  · exact Fin.ext heq
  · have hle : cumDim seg (l₂.1 + 1) ≤ cumDim seg l₁.1 := cumDim_monotone seg hgt
    have hsucc := cumDim_succ seg l₁
    have := (hseg l₁).three_le_dim
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> omega

theorem extractInterior_nonneg {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) (r : Fin (etaTotal seg)) (c : Fin (totalDim seg - 2)) :
    0 ≤ extractInterior seg r c := by
  rw [extractInterior_apply]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ ?_)
  · split_ifs <;> norm_num
  · dsimp only
    split_ifs
    · have ha := segAlpha_pos seg hseg i
      have hb := segBeta_pos seg hseg (by assumption)
      exact div_nonneg ha.le (add_pos ha hb).le
    · have ha := segAlpha_pos seg hseg i
      have hb := segBeta_pos seg hseg (by assumption)
      exact div_nonneg hb.le (add_pos ha hb).le
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl

theorem extractInterior_col_interior {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) (r : Fin (etaTotal seg)) (i : Fin m)
    (j : Fin ((seg i).dim - 2)) (c : Fin (totalDim seg - 2))
    (hc : c.1 = cumDim seg i.1 + j.1) :
    extractInterior seg r c = if r.1 = eta seg i.1 + j.1 then 1 else 0 := by
  rw [extractInterior_apply]
  have hzero₂ : ∑ l : Fin m, (if _ : l.1 + 1 < m then
        let α := segAlpha seg l
        let β := segBeta seg l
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
      have h' := cumDim_interior_inj seg hseg (by omega : cumDim seg i.1 + j.1 =
        cumDim seg i'.1 + j'.1)
      exact hne h'.1.symm
    exact ite_eq_right fun h ↦ hne' h.2

theorem extractInterior_col_join {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) (r : Fin (etaTotal seg)) {l : Fin m} (hl : l.1 + 1 < m)
    (c : Fin (totalDim seg - 2))
    (hc : c.1 + 1 = cumDim seg (l.1 + 1) - 1 ∨ c.1 + 1 = cumDim seg (l.1 + 1)) :
    extractInterior seg r c =
      let α := segAlpha seg l
      let β := segBeta seg l
      if r.1 + 1 = eta seg (l.1 + 1) then α / (α + β)
      else if r.1 = eta seg (l.1 + 1) then β / (α + β)
      else 0 := by
  rw [extractInterior_apply]
  have hzero₁ : ∑ i : Fin m, ∑ j : Fin ((seg i).dim - 2),
      (if r.1 = eta seg i.1 + j.1 ∧ c.1 + 1 = cumDim seg i.1 + j.1 + 1 then (1 : ℝ) else 0) =
      0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne := cumDim_interior_ne_join seg hseg i j l
    have hne' : ¬ (r.1 = eta seg i.1 + j.1 ∧ c.1 + 1 = cumDim seg i.1 + j.1 + 1) := by
      rintro ⟨_, hcol⟩
      rcases hc with hc | hc <;> omega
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

theorem extractInterior_col_cases {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) (c : Fin (totalDim seg - 2)) :
    (∃ i : Fin m, ∃ j : Fin ((seg i).dim - 2), c.1 = cumDim seg i.1 + j.1) ∨
      (∃ l : Fin m, l.1 + 1 < m ∧
        (c.1 + 1 = cumDim seg (l.1 + 1) - 1 ∨ c.1 + 1 = cumDim seg (l.1 + 1))) := by
  have hm : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    subst h0
    have htot : totalDim seg = 0 := by rw [cumDim_m_eq_sum]; simp
    have hc2 := c.2
    omega
  have hdim3 := three_le_totalDim seg hm hseg
  let K : Fin (totalDim seg) := ⟨c.1 + 1, by omega⟩
  obtain ⟨i, j, hK⟩ := exists_globalCol_eq seg K
  have hval : c.1 + 1 = cumDim seg i.1 + j.1 := by
    simpa only [globalCol_val] using (congrArg Fin.val hK).symm
  by_cases hj0 : j.1 = 0
  · right
    have hi0 : 0 < i.1 := by
      by_contra hle
      have hi_eq : i.1 = 0 := by omega
      rw [hi_eq, cumDim_zero, hj0] at hval
      omega
    refine ⟨⟨i.1 - 1, by omega⟩, by dsimp; omega, Or.inr ?_⟩
    have hsub : i.1 - 1 + 1 = i.1 := by omega
    dsimp; rw [hsub]; omega
  · by_cases hj_last : j.1 + 1 = (seg i).dim
    · right
      have hil : i.1 + 1 < m := by
        by_contra hge
        have him : i.1 + 1 = m := by omega
        have htot : cumDim seg (i.1 + 1) = totalDim seg := by rw [him, totalDim_def]
        rw [cumDim_succ] at htot
        have hc2 := c.2
        omega
      refine ⟨i, hil, Or.inl ?_⟩
      rw [cumDim_succ]
      omega
    · left
      have hj_sub : j.1 - 1 < (seg i).dim - 2 := by omega
      exact ⟨i, ⟨j.1 - 1, hj_sub⟩, by dsimp; omega⟩

theorem sum_extractInterior_col {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) (c : Fin (totalDim seg - 2)) :
    ∑ r : Fin (etaTotal seg), extractInterior seg r c = 1 := by
  rcases extractInterior_col_cases seg hseg c with ⟨i, j, hc⟩ | ⟨l, hl, hc⟩
  · simp_rw [extractInterior_col_interior seg hseg _ i j c hc]
    have hlt : eta seg i.1 + j.1 < etaTotal seg := by
      have h1 : eta seg (i.1 + 1) ≤ etaTotal seg := eta_le_etaTotal seg _
      rw [eta_succ] at h1
      omega
    let r0 : Fin (etaTotal seg) := ⟨eta seg i.1 + j.1, hlt⟩
    rw [Finset.sum_eq_single r0]
    · simp [r0]
    · intro r _ hne
      have hne' : r.1 ≠ eta seg i.1 + j.1 := fun h ↦ hne (Fin.ext (by simpa [r0] using h))
      exact ite_eq_right hne'
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp_rw [extractInterior_col_join seg hseg _ hl c hc]
    obtain ⟨h0, hlt⟩ := eta_lt_etaTotal_of_lt seg hseg hl
    let r1 : Fin (etaTotal seg) := ⟨eta seg (l.1 + 1) - 1, by omega⟩
    let r2 : Fin (etaTotal seg) := ⟨eta seg (l.1 + 1), hlt⟩
    have hr12 : r1 ≠ r2 := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp [r1, r2] at hv
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r1),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r2⟩)]
    have hr1v : r1.1 + 1 = eta seg (l.1 + 1) := by dsimp [r1]; omega
    have hr2v1 : r2.1 + 1 ≠ eta seg (l.1 + 1) := by dsimp [r2]; omega
    have hr2v2 : r2.1 = eta seg (l.1 + 1) := by dsimp [r2]
    have hzero : ∑ r ∈ (Finset.univ.erase r1).erase r2,
        (if r.1 + 1 = eta seg (l.1 + 1) then segAlpha seg l / (segAlpha seg l + segBeta seg l)
        else if r.1 = eta seg (l.1 + 1) then segBeta seg l / (segAlpha seg l + segBeta seg l)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hne2 := (Finset.mem_erase.mp hr).1
      have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have h1' : r.1 + 1 ≠ eta seg (l.1 + 1) := fun h ↦
        hne1 (Fin.ext (by dsimp [r1]; omega))
      have h2' : r.1 ≠ eta seg (l.1 + 1) := fun h ↦
        hne2 (Fin.ext (by dsimp [r2]; exact h))
      rw [ite_eq_right h1', ite_eq_right h2']
    rw [ite_eq_left hr1v, ite_eq_right hr2v1, ite_eq_left hr2v2, hzero, add_zero]
    have ha := segAlpha_pos seg hseg l
    have hb := segBeta_pos seg hseg hl
    have hsum_ne : segAlpha seg l + segBeta seg l ≠ 0 := ne_of_gt (add_pos ha hb)
    field_simp [hsum_ne]

/-! ### 2. Explicit Right Inverses and Full Row Rank (`eq:mdbC1Extraction-inv`) -/

/-- Sparse right inverse `G^c` of `extractInterior` (`eq:mdbC1Extraction-inv`). -/
def extractInteriorInv {m : ℕ} (seg : Fin m → NurbsSegment) :
    Matrix (Fin (totalDim seg - 2)) (Fin (etaTotal seg)) ℝ :=
  Matrix.of fun r c ↦
    ∑ i : Fin m, ∑ j : Fin ((seg i).dim - 2),
      if r.1 = cumDim seg i.1 + j.1 ∧ c.1 = eta seg i.1 + j.1 then (1 : ℝ) else 0

theorem extractInteriorInv_apply {m : ℕ} (seg : Fin m → NurbsSegment)
    (r : Fin (totalDim seg - 2)) (c : Fin (etaTotal seg)) :
    extractInteriorInv seg r c =
      ∑ i : Fin m, ∑ j : Fin ((seg i).dim - 2),
        if r.1 = cumDim seg i.1 + j.1 ∧ c.1 = eta seg i.1 + j.1 then (1 : ℝ) else 0 := by rfl

/-- Explicit right inverse `G` of `extractMat` (`eq:mdbC1Extraction-inv`). -/
def extractMatInv {m : ℕ} (seg : Fin m → NurbsSegment) :
    Matrix (Fin (totalDim seg)) (Fin (mdbDim seg)) ℝ :=
  Matrix.of fun r c ↦
    if r.1 = 0 ∧ c.1 = 0 then 1
    else if r.1 + 1 = totalDim seg ∧ c.1 = etaTotal seg + 1 then 1
    else if hr : 0 < r.1 ∧ r.1 + 1 < totalDim seg then
      if hc : 0 < c.1 ∧ c.1 ≤ etaTotal seg then
        extractInteriorInv seg ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
      else 0
    else 0

theorem extractMatInv_apply {m : ℕ} (seg : Fin m → NurbsSegment)
    (r : Fin (totalDim seg)) (c : Fin (mdbDim seg)) :
    extractMatInv seg r c =
      if r.1 = 0 ∧ c.1 = 0 then 1
      else if r.1 + 1 = totalDim seg ∧ c.1 = etaTotal seg + 1 then 1
      else if hr : 0 < r.1 ∧ r.1 + 1 < totalDim seg then
        if hc : 0 < c.1 ∧ c.1 ≤ etaTotal seg then
          extractInteriorInv seg ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
        else 0
      else 0 := by rfl

/-- Explicit right inverse `G^{per}` of `extractMatPer` (`eq:mdbC1Extraction-inv`). -/
def extractMatPerInv {m : ℕ} (seg : Fin m → NurbsSegment) :
    Matrix (Fin (totalDim seg)) (Fin (etaTotal seg)) ℝ :=
  Matrix.of fun r c ↦
    if hr : 0 < r.1 ∧ r.1 + 1 < totalDim seg then
      extractInteriorInv seg ⟨r.1 - 1, by omega⟩ c
    else 0

theorem extractMatPerInv_apply {m : ℕ} (seg : Fin m → NurbsSegment)
    (r : Fin (totalDim seg)) (c : Fin (etaTotal seg)) :
    extractMatPerInv seg r c =
      if hr : 0 < r.1 ∧ r.1 + 1 < totalDim seg then
        extractInteriorInv seg ⟨r.1 - 1, by omega⟩ c
      else 0 := by rfl

theorem extractInteriorInv_col_eq {m : ℕ} (seg : Fin m → NurbsSegment)
    (r : Fin (totalDim seg - 2)) (i : Fin m) (j : Fin ((seg i).dim - 2))
    (c : Fin (etaTotal seg)) (hc : c.1 = eta seg i.1 + j.1) :
    extractInteriorInv seg r c = if r.1 = cumDim seg i.1 + j.1 then 1 else 0 := by
  rw [extractInteriorInv_apply]
  rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
  · rw [Finset.sum_eq_single j _ (fun h ↦ absurd (Finset.mem_univ j) h)]
    · simp [hc]
    · intro j' _ hne
      have hne' : c.1 ≠ eta seg i.1 + j'.1 := by
        intro h; apply hne; exact Fin.ext (by omega)
      exact ite_eq_right fun h ↦ hne' h.2
  · intro i' _ hne
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne' : c.1 ≠ eta seg i'.1 + j'.1 := by
      intro h
      have h' := eta_pair_inj seg (by omega : eta seg i.1 + j.1 = eta seg i'.1 + j'.1)
      exact hne h'.1.symm
    exact ite_eq_right fun h ↦ hne' h.2

theorem extractInterior_mul_inv {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) :
    extractInterior seg * extractInteriorInv seg = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  obtain ⟨i, j, hc⟩ := exists_eta_pair seg c
  have hlt : cumDim seg i.1 + j.1 < totalDim seg - 2 := by
    have hle : cumDim seg (i.1 + 1) ≤ totalDim seg := cumDim_le_totalDim seg _
    rw [cumDim_succ] at hle
    have := (hseg i).three_le_dim
    omega
  let k0 : Fin (totalDim seg - 2) := ⟨cumDim seg i.1 + j.1, hlt⟩
  simp_rw [extractInteriorInv_col_eq seg _ i j c hc]
  rw [Finset.sum_eq_single k0]
  · have hk0 : k0.1 = cumDim seg i.1 + j.1 := rfl
    rw [ite_eq_left hk0, mul_one, extractInterior_col_interior seg hseg r i j k0 hk0]
    by_cases h1 : r.1 = eta seg i.1 + j.1
    · have hrc : r = c := Fin.ext (by rw [h1, hc])
      rw [ite_eq_left h1, ite_eq_left hrc]
    · have hrc : r ≠ c := fun h ↦ h1 (by rw [h, hc])
      rw [ite_eq_right h1, ite_eq_right hrc]
  · intro k _ hne
    have hne' : k.1 ≠ cumDim seg i.1 + j.1 := fun h ↦ hne (Fin.ext (by simpa [k0] using h))
    rw [ite_eq_right hne', mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem extractMat_mul_inv {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) :
    extractMat seg * extractMatInv seg = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h3 := three_le_totalDim seg hm hseg
  have heta := etaTotal_pos seg hm hseg
  have hmul := extractInterior_mul_inv seg hseg
  have hr_lt : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
  have hc_lt : c.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using c.2
  by_cases hc0 : c.1 = 0
  · let k0 : Fin (totalDim seg) := ⟨0, by omega⟩
    have hsum : ∑ k : Fin (totalDim seg), extractMat seg r k * extractMatInv seg k c =
        extractMat seg r k0 * extractMatInv seg k0 c := by
      refine Finset.sum_eq_single k0 (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hinv : extractMatInv seg k c = 0 := by
        rw [extractMatInv_apply]
        split_ifs with h1 h2 h3' h4' <;> first | exact absurd h1.1 hk0 | omega | rfl
      rw [hinv, mul_zero]
    rw [hsum, extractMat_apply, extractMatInv_apply]
    by_cases hr0 : r.1 = 0
    · have hrc : r = c := Fin.ext (by omega)
      simp [k0, hc0, hrc]
    · have hrc : r ≠ c := fun h ↦ hr0 (by simp [h, hc0])
      have hneL : ¬ (r.1 = etaTotal seg + 1 ∧ (k0.1 : ℕ) + 1 = totalDim seg) := by
        dsimp [k0]; omega
      simp [k0, hr0, hc0, hrc, hneL]
  · by_cases hcLast : c.1 = etaTotal seg + 1
    · let kLast : Fin (totalDim seg) := ⟨totalDim seg - 1, by omega⟩
      have hsum : ∑ k : Fin (totalDim seg), extractMat seg r k * extractMatInv seg k c =
          extractMat seg r kLast * extractMatInv seg kLast c := by
        refine Finset.sum_eq_single kLast (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        have hkN : k.1 + 1 ≠ totalDim seg := fun h ↦
          hk (Fin.ext (by dsimp [kLast]; omega))
        have hinv : extractMatInv seg k c = 0 := by
          rw [extractMatInv_apply]
          split_ifs with h1 h2 h3' h4' <;> first | omega | rfl
        rw [hinv, mul_zero]
      rw [hsum, extractMat_apply, extractMatInv_apply]
      by_cases hrLast : r.1 = etaTotal seg + 1
      · have hrc : r = c := Fin.ext (by omega)
        have hkN : kLast.1 + 1 = totalDim seg := by dsimp [kLast]; omega
        have hk0 : kLast.1 ≠ 0 := by dsimp [kLast]; omega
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
      have h0 : extractMat seg r k0 * extractMatInv seg k0 c = 0 := by
        have hinv : extractMatInv seg k0 c = 0 := by
          rw [extractMatInv_apply]
          have h1 : ¬ (k0.1 = 0 ∧ c.1 = 0) := by omega
          have h2 : ¬ (k0.1 + 1 = totalDim seg ∧ c.1 = etaTotal seg + 1) := by dsimp [k0]; omega
          have h3' : ¬ (0 < k0.1 ∧ k0.1 + 1 < totalDim seg) := by dsimp [k0]; omega
          rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right h3']
        rw [hinv, mul_zero]
      have hL : extractMat seg r kLast * extractMatInv seg kLast c = 0 := by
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
            extractMat seg r k * extractMatInv seg k c =
            ∑ k' : Fin (totalDim seg - 2),
              extractInterior seg ⟨r.1 - 1, by omega⟩ k' *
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
              have hv := congrArg Fin.val h; dsimp at hv
              exact Fin.ext (by omega))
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
            have := k.2
            have : k.1 ≠ totalDim seg - 1 := fun hL' ↦ hkL' (Fin.ext hL')
            omega
          rw [extractMat_apply, extractMatInv_apply]
          have ha1 : ¬ (r.1 = 0 ∧ k.1 = 0) := by omega
          have ha2 : ¬ (r.1 = etaTotal seg + 1 ∧ k.1 + 1 = totalDim seg) := by omega
          have hb1 : ¬ (k.1 = 0 ∧ c.1 = 0) := by omega
          have hb2 : ¬ (k.1 + 1 = totalDim seg ∧ c.1 = etaTotal seg + 1) := by omega
          rw [ite_eq_right ha1, ite_eq_right ha2, dite_eq_left hrMid, dite_eq_left hk_mid,
            ite_eq_right hb1, ite_eq_right hb2, dite_eq_left hk_mid, dite_eq_left hcMid]
        rw [hsum_eq, ← Matrix.mul_apply, hmul, Matrix.one_apply]
        by_cases hrc : r = c
        · have hsub : (⟨r.1 - 1, by omega⟩ : Fin (etaTotal seg)) = ⟨c.1 - 1, by omega⟩ :=
            Fin.ext (by simp [hrc])
          rw [ite_eq_left hsub, ite_eq_left hrc]
        · have hsub : (⟨r.1 - 1, by omega⟩ : Fin (etaTotal seg)) ≠ ⟨c.1 - 1, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h; dsimp at hv
            exact hrc (Fin.ext (by omega))
          rw [ite_eq_right hsub, ite_eq_right hrc]
      · have hrc : r ≠ c := fun h ↦ hrMid (by rw [h]; exact hcMid)
        rw [ite_eq_right hrc]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk0' : k ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkL' : k ≠ kLast := (Finset.mem_erase.mp hk).1
        have hk0_ne : k.1 ≠ 0 := fun h ↦ hk0' (Fin.ext h)
        have hkL_ne : k.1 + 1 ≠ totalDim seg := fun h ↦
          hkL' (Fin.ext (by dsimp [kLast]; omega))
        have hmat : extractMat seg r k = 0 := by
          rw [extractMat_apply]
          have hr_cases : r.1 = 0 ∨ r.1 = etaTotal seg + 1 := by omega
          rcases hr_cases with hr0 | hrLast
          · simp [hr0, hk0_ne]
          · simp [hrLast, hkL_ne]
        rw [hmat, zero_mul]

theorem extractMatPer_mul_inv {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) :
    extractMatPer seg hm * extractMatPerInv seg = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h3 := three_le_totalDim seg hm hseg
  have hmul := extractInterior_mul_inv seg hseg
  let k0 : Fin (totalDim seg) := ⟨0, by omega⟩
  let kLast : Fin (totalDim seg) := ⟨totalDim seg - 1, by omega⟩
  have hk0_ne : k0 ≠ kLast := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [k0, kLast] at hv; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk0_ne.symm, Finset.mem_univ kLast⟩)]
  have h0 : extractMatPer seg hm r k0 * extractMatPerInv seg k0 c = 0 := by
    have hinv : extractMatPerInv seg k0 c = 0 := by
      rw [extractMatPerInv_apply]; simp [k0]
    rw [hinv, mul_zero]
  have hL : extractMatPer seg hm r kLast * extractMatPerInv seg kLast c = 0 := by
    have hinv : extractMatPerInv seg kLast c = 0 := by
      rw [extractMatPerInv_apply]
      have hkL : ¬ (0 < kLast.1 ∧ kLast.1 + 1 < totalDim seg) := by dsimp [kLast]; omega
      simp [hkL]
    rw [hinv, mul_zero]
  rw [h0, hL, zero_add, zero_add]
  have hsum_eq : ∑ k ∈ (Finset.univ.erase k0).erase kLast,
      extractMatPer seg hm r k * extractMatPerInv seg k c =
      ∑ k' : Fin (totalDim seg - 2), extractInterior seg r k' * extractInteriorInv seg k' c := by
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
        have hv := congrArg Fin.val h; dsimp at hv
        exact Fin.ext (by omega))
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
      have := k.2
      have : k.1 ≠ totalDim seg - 1 := fun hL' ↦ hkL' (Fin.ext hL')
      omega
    rw [extractMatPer_apply, extractMatPerInv_apply, dite_eq_left hk_mid, dite_eq_left hk_mid]
  rw [hsum_eq, ← Matrix.mul_apply, hmul, Matrix.one_apply]

/-! ### 3. Full Row Rank, Column Sums, Nonnegativity, Sparsity, and DTA Theorems -/

private lemma rank_eq_of_mul_eq_one {d m : ℕ} {H : Matrix (Fin d) (Fin m) ℝ}
    {G : Matrix (Fin m) (Fin d) ℝ} (h : H * G = 1) : H.rank = d := by
  rw [← Matrix.rank_transpose]
  conv_rhs => rw [← Fintype.card_fin d]
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  intro v₁ v₂ hv
  have h1 : Gᵀ *ᵥ (Hᵀ *ᵥ v₁) = Gᵀ *ᵥ (Hᵀ *ᵥ v₂) := congrArg Gᵀ.mulVec hv
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h,
    Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec] at h1

theorem extractMat_rank {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) : (extractMat seg).rank = mdbDim seg :=
  rank_eq_of_mul_eq_one (extractMat_mul_inv seg hm hseg)

theorem extractMatPer_rank {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) : (extractMatPer seg hm).rank = etaTotal seg :=
  rank_eq_of_mul_eq_one (extractMatPer_mul_inv seg hm hseg)

theorem extractMat_nonneg {m : ℕ} (seg : Fin m → NurbsSegment) (hseg : ∀ i, (seg i).IsC1)
    (r : Fin (mdbDim seg)) (c : Fin (totalDim seg)) : 0 ≤ extractMat seg r c := by
  rw [extractMat_apply]
  split_ifs
  · exact zero_le_one
  · exact zero_le_one
  · exact extractInterior_nonneg seg hseg _ _
  · exact le_rfl
  · exact le_rfl

theorem extractMatPer_nonneg {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (r : Fin (etaTotal seg)) (c : Fin (totalDim seg)) :
    0 ≤ extractMatPer seg hm r c := by
  rw [extractMatPer_apply]
  by_cases hc : 0 < c.1 ∧ c.1 + 1 < totalDim seg
  · rw [dite_eq_left hc]
    exact extractInterior_nonneg seg hseg _ _
  · rw [dite_eq_right hc]
    dsimp only
    have ha := segAlpha_pos seg hseg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    have hb := segBetaPer_pos seg hm hseg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    have hab := add_pos ha hb
    refine add_nonneg ?_ ?_
    · by_cases h0 : r.1 = 0
      · rw [ite_eq_left h0]; exact div_nonneg hb.le hab.le
      · rw [ite_eq_right h0]
    · by_cases hL : r.1 + 1 = etaTotal seg
      · rw [ite_eq_left hL]; exact div_nonneg ha.le hab.le
      · rw [ite_eq_right hL]

theorem sum_extractMat_col {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (c : Fin (totalDim seg)) :
    ∑ r : Fin (mdbDim seg), extractMat seg r c = 1 := by
  have h3 := three_le_totalDim seg hm hseg
  have heta := etaTotal_pos seg hm hseg
  by_cases hc0 : c.1 = 0
  · let r0 : Fin (mdbDim seg) := ⟨0, by rw [mdbDim_def]; omega⟩
    rw [Finset.sum_eq_single r0]
    · rw [extractMat_apply]; simp [r0, hc0]
    · intro r _ hne
      have hr0 : r.1 ≠ 0 := fun h ↦ hne (Fin.ext (by simpa [r0] using h))
      have hr_lt : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
      rw [extractMat_apply]
      have h1 : ¬ (r.1 = 0 ∧ c.1 = 0) := by omega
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
      · rw [extractMat_apply]; simp [rLast, hcLast]
      · intro r _ hne
        have hrLast : r.1 ≠ etaTotal seg + 1 := fun h ↦ hne (Fin.ext (by simpa [rLast] using h))
        rw [extractMat_apply]; simp [hrLast, hc0, hcLast]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hcMid : 0 < c.1 ∧ c.1 + 1 < totalDim seg := by have := c.2; omega
      let r0 : Fin (mdbDim seg) := ⟨0, by rw [mdbDim_def]; omega⟩
      let rLast : Fin (mdbDim seg) := ⟨etaTotal seg + 1, by rw [mdbDim_def]; omega⟩
      have hr0_ne : r0 ≠ rLast := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [r0, rLast] at hv; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr0_ne.symm, Finset.mem_univ rLast⟩)]
      have h0 : extractMat seg r0 c = 0 := by rw [extractMat_apply]; simp [r0, hc0, hcLast]
      have hL : extractMat seg rLast c = 0 := by rw [extractMat_apply]; simp [rLast, hcLast]
      rw [h0, hL, zero_add, zero_add]
      have hsum_eq : ∑ r ∈ (Finset.univ.erase r0).erase rLast, extractMat seg r c =
          ∑ r' : Fin (etaTotal seg), extractInterior seg r' ⟨c.1 - 1, by omega⟩ := by
        refine Finset.sum_bij (fun r hr ↦ ⟨r.1 - 1, by
          have hrL : r ≠ rLast := (Finset.mem_erase.mp hr).1
          have hr2 : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
          have : r.1 ≠ etaTotal seg + 1 := fun hL' ↦ hrL (Fin.ext hL')
          omega⟩)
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
        have hr_mid : 0 < r.1 ∧ r.1 ≤ etaTotal seg := by
          refine ⟨Nat.pos_of_ne_zero fun h0' ↦ hr0' (Fin.ext h0'), ?_⟩
          have hr2 : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
          have : r.1 ≠ etaTotal seg + 1 := fun hL' ↦ hrL' (Fin.ext hL')
          omega
        rw [extractMat_apply]
        have h1 : ¬ (r.1 = 0 ∧ c.1 = 0) := by omega
        have h2 : ¬ (r.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left hr_mid, dite_eq_left hcMid]
      rw [hsum_eq, sum_extractInterior_col seg hseg]

theorem sum_extractMatPer_col {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (c : Fin (totalDim seg)) :
    ∑ r : Fin (etaTotal seg), extractMatPer seg hm r c = 1 := by
  have heta := etaTotal_pos seg hm hseg
  by_cases hcMid : 0 < c.1 ∧ c.1 + 1 < totalDim seg
  · have hsum : ∑ r : Fin (etaTotal seg), extractMatPer seg hm r c =
        ∑ r : Fin (etaTotal seg), extractInterior seg r ⟨c.1 - 1, by omega⟩ :=
      Finset.sum_congr rfl fun r _ ↦ by rw [extractMatPer_apply, dite_eq_left hcMid]
    rw [hsum, sum_extractInterior_col seg hseg]
  · simp_rw [extractMatPer_apply, dite_eq_right hcMid, Finset.sum_add_distrib]
    let r0 : Fin (etaTotal seg) := ⟨0, heta⟩
    let rLast : Fin (etaTotal seg) := ⟨etaTotal seg - 1, by omega⟩
    have h1 : ∑ r : Fin (etaTotal seg), (if r.1 = 0 then
          segBetaPer seg hm ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ /
            (segAlpha seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ +
              segBetaPer seg hm ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) else 0) =
        segBetaPer seg hm ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ /
          (segAlpha seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ +
            segBetaPer seg hm ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) := by
      rw [Finset.sum_eq_single r0]
      · simp [r0]
      · intro r _ hne
        exact ite_eq_right fun h ↦ hne (Fin.ext (by simpa [r0] using h))
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ r : Fin (etaTotal seg), (if r.1 + 1 = etaTotal seg then
          segAlpha seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ /
            (segAlpha seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ +
              segBetaPer seg hm ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) else 0) =
        segAlpha seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ /
          (segAlpha seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ +
            segBetaPer seg hm ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) := by
      rw [Finset.sum_eq_single rLast]
      · have hrv : rLast.1 + 1 = etaTotal seg := by dsimp [rLast]; omega
        rw [ite_eq_left hrv]
      · intro r _ hne
        exact ite_eq_right fun h ↦ hne (Fin.ext (by dsimp [rLast]; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    have ha := segAlpha_pos seg hseg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    have hb := segBetaPer_pos seg hm hseg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    have hsum_ne : segAlpha seg ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ +
        segBetaPer seg hm ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ≠ 0 := ne_of_gt (add_pos ha hb)
    field_simp [hsum_ne]
    ring

private lemma extractInterior_row_nnz_mem {m : ℕ} (seg : Fin m → NurbsSegment)
    (hseg : ∀ i, (seg i).IsC1) (r : Fin (etaTotal seg)) (i0 : Fin m)
    (j0 : Fin ((seg i0).dim - 2)) (hr_eq : r.1 = eta seg i0.1 + j0.1)
    (c : Fin (totalDim seg - 2)) (hne : extractInterior seg r c ≠ 0) :
    c.1 + 1 = cumDim seg i0.1 + j0.1 + 1 ∨
      (r.1 + 1 = eta seg (i0.1 + 1) ∧ i0.1 + 1 < m ∧
        (c.1 + 1 = cumDim seg (i0.1 + 1) - 1 ∨ c.1 + 1 = cumDim seg (i0.1 + 1))) ∨
      (0 < i0.1 ∧ r.1 = eta seg i0.1 ∧
        (c.1 + 1 = cumDim seg i0.1 - 1 ∨ c.1 + 1 = cumDim seg i0.1)) := by
  rcases extractInterior_col_cases seg hseg c with ⟨i, j, hc⟩ | ⟨l, hl, hc⟩
  · rw [extractInterior_col_interior seg hseg r i j c hc] at hne
    have hrij : r.1 = eta seg i.1 + j.1 := by
      by_contra h
      exact hne (ite_eq_right h)
    obtain ⟨rfl, hj⟩ := eta_pair_inj seg (hr_eq.symm.trans hrij)
    left; omega
  · rw [extractInterior_col_join seg hseg r hl c hc] at hne
    by_cases h1 : r.1 + 1 = eta seg (l.1 + 1)
    · have hl_eq : l = i0 := by
        rcases lt_trichotomy l.1 i0.1 with hlt | heq | hgt
        · have hle : eta seg (l.1 + 1) ≤ eta seg i0.1 := eta_monotone seg hlt
          omega
        · exact Fin.ext heq
        · have hle : eta seg (i0.1 + 1) ≤ eta seg l.1 := eta_monotone seg hgt
          have hi0_s := eta_succ seg i0
          have hl_s := eta_succ seg l
          have := seg_dim_sub_two_pos seg hseg l
          omega
      subst hl_eq
      right; left; exact ⟨h1, hl, hc⟩
    · have h2 : r.1 = eta seg (l.1 + 1) := by
        by_contra hne2
        exact hne (by dsimp only; rw [ite_eq_right h1, ite_eq_right hne2])
      have hl_eq : l.1 + 1 = i0.1 := by
        rcases lt_trichotomy (l.1 + 1) i0.1 with hlt | heq | hgt
        · have hle : eta seg (l.1 + 1 + 1) ≤ eta seg i0.1 := eta_monotone seg hlt
          let lNext : Fin m := ⟨l.1 + 1, hl⟩
          have hsucc : eta seg (lNext.1 + 1) = eta seg lNext.1 + ((seg lNext).dim - 2) :=
            eta_succ seg lNext
          have heq' : eta seg lNext.1 = eta seg (l.1 + 1) := rfl
          have heq2 : eta seg (lNext.1 + 1) = eta seg (l.1 + 1 + 1) := rfl
          rw [heq', heq2] at hsucc
          have := seg_dim_sub_two_pos seg hseg lNext
          omega
        · exact heq
        · have hle : eta seg (i0.1 + 1) ≤ eta seg (l.1 + 1) := eta_monotone seg hgt
          have hi0_s := eta_succ seg i0
          omega
      right; right; refine ⟨by omega, by rwa [← hl_eq], ?_⟩
      rwa [← hl_eq]

private lemma card_filter_le_five_of_image_subset {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (a b c d e : ℕ)
    (hsub : ∀ x : Fin n, P x → x.1 ∈ ({a, b, c, d, e} : Finset ℕ)) :
    (Finset.univ.filter P).card ≤ 5 := by
  have himg : (Finset.univ.filter P).image Fin.val ⊆ {a, b, c, d, e} := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hsub x (Finset.mem_filter.mp hx).2
  rw [← Finset.card_image_of_injective (Finset.univ.filter P) Fin.val_injective]
  have h0 := Finset.card_le_card himg
  have h1 := Finset.card_insert_le a ({b, c, d, e} : Finset ℕ)
  have h2 := Finset.card_insert_le b ({c, d, e} : Finset ℕ)
  have h3 := Finset.card_insert_le c ({d, e} : Finset ℕ)
  have h4 := Finset.card_insert_le d ({e} : Finset ℕ)
  have h5 : ({e} : Finset ℕ).card = 1 := Finset.card_singleton e
  omega

theorem extractMat_row_nnz {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (r : Fin (mdbDim seg)) :
    (Finset.univ.filter fun c : Fin (totalDim seg) ↦ extractMat seg r c ≠ 0).card ≤ 5 := by
  have heta := etaTotal_pos seg hm hseg
  have hr_lt : r.1 < etaTotal seg + 2 := by simpa only [mdbDim_def] using r.2
  by_cases hr0 : r.1 = 0
  · refine card_filter_le_five_of_image_subset _ 0 0 0 0 0 fun c hne ↦ ?_
    rw [extractMat_apply] at hne
    by_cases hc0 : c.1 = 0
    · simp [hc0]
    · exfalso; apply hne
      simp [hr0, hc0]
  · by_cases hrLast : r.1 = etaTotal seg + 1
    · refine card_filter_le_five_of_image_subset _ (totalDim seg - 1) (totalDim seg - 1)
          (totalDim seg - 1) (totalDim seg - 1) (totalDim seg - 1) fun c hne ↦ ?_
      rw [extractMat_apply] at hne
      by_cases hcL : c.1 + 1 = totalDim seg
      · have hceq : c.1 = totalDim seg - 1 := by omega
        simp [hceq]
      · exfalso; apply hne
        simp [hrLast, hcL]
    · have hrMid : 0 < r.1 ∧ r.1 ≤ etaTotal seg := by omega
      let r' : Fin (etaTotal seg) := ⟨r.1 - 1, by omega⟩
      obtain ⟨i0, j0, hr_eq⟩ := exists_eta_pair seg r'
      refine card_filter_le_five_of_image_subset _
        (cumDim seg i0.1 + j0.1 + 1) (cumDim seg (i0.1 + 1) - 1) (cumDim seg (i0.1 + 1))
        (cumDim seg i0.1 - 1) (cumDim seg i0.1) fun c hne ↦ ?_
      rw [extractMat_apply] at hne
      have hcMid : 0 < c.1 ∧ c.1 + 1 < totalDim seg := by
        by_contra hnot
        apply hne
        simp [hr0, hrLast, hrMid, hnot]
      have hne' : extractInterior seg r' ⟨c.1 - 1, by omega⟩ ≠ 0 := by
        intro hzero
        apply hne
        have h1 : ¬ (r.1 = 0 ∧ c.1 = 0) := by omega
        have h2 : ¬ (r.1 = etaTotal seg + 1 ∧ c.1 + 1 = totalDim seg) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, dite_eq_left hrMid, dite_eq_left hcMid]
        exact hzero
      have hmem := extractInterior_row_nnz_mem seg hseg r' i0 j0 hr_eq ⟨c.1 - 1, by omega⟩ hne'
      have hc1 : (⟨c.1 - 1, by omega⟩ : Fin (totalDim seg - 2)).1 + 1 = c.1 := by dsimp; omega
      rw [hc1] at hmem
      rcases hmem with h | ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩ <;> simp [h]

theorem extractMatPer_row_nnz {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) (r : Fin (etaTotal seg)) :
    (Finset.univ.filter fun c : Fin (totalDim seg) ↦ extractMatPer seg hm r c ≠ 0).card ≤ 5 := by
  obtain ⟨i0, j0, hr_eq⟩ := exists_eta_pair seg r
  by_cases hr0 : r.1 = 0
  · refine card_filter_le_five_of_image_subset _
      0 (totalDim seg - 1) (cumDim seg i0.1 + j0.1 + 1)
      (cumDim seg (i0.1 + 1) - 1) (cumDim seg (i0.1 + 1)) fun c hne ↦ ?_
    rw [extractMatPer_apply] at hne
    by_cases hcMid : 0 < c.1 ∧ c.1 + 1 < totalDim seg
    · rw [dite_eq_left hcMid] at hne
      have hmem := extractInterior_row_nnz_mem seg hseg r i0 j0 hr_eq ⟨c.1 - 1, by omega⟩ hne
      have hc1 : (⟨c.1 - 1, by omega⟩ : Fin (totalDim seg - 2)).1 + 1 = c.1 := by dsimp; omega
      rw [hc1] at hmem
      rcases hmem with h | ⟨_, _, h | h⟩ | ⟨hi0, hr_i0, _⟩
      · simp [h]
      · simp [h]
      · simp [h]
      · exfalso
        have hpos : 0 < eta seg i0.1 := by
          have : 0 < (seg ⟨0, hm⟩).dim - 2 := seg_dim_sub_two_pos seg hseg ⟨0, hm⟩
          have hle : eta seg 1 ≤ eta seg i0.1 := eta_monotone seg hi0
          have hsucc := eta_succ seg ⟨0, hm⟩
          dsimp at hsucc
          rw [eta_zero, zero_add] at hsucc
          omega
        omega
    · have hbound : c.1 = 0 ∨ c.1 = totalDim seg - 1 := by have := c.2; omega
      rcases hbound with h | h <;> simp [h]
  · by_cases hrLast : r.1 + 1 = etaTotal seg
    · refine card_filter_le_five_of_image_subset _
        0 (totalDim seg - 1) (cumDim seg i0.1 + j0.1 + 1)
        (cumDim seg i0.1 - 1) (cumDim seg i0.1) fun c hne ↦ ?_
      rw [extractMatPer_apply] at hne
      by_cases hcMid : 0 < c.1 ∧ c.1 + 1 < totalDim seg
      · rw [dite_eq_left hcMid] at hne
        have hmem := extractInterior_row_nnz_mem seg hseg r i0 j0 hr_eq ⟨c.1 - 1, by omega⟩ hne
        have hc1 : (⟨c.1 - 1, by omega⟩ : Fin (totalDim seg - 2)).1 + 1 = c.1 := by dsimp; omega
        rw [hc1] at hmem
        rcases hmem with h | ⟨hr_top, hi0, _⟩ | ⟨_, _, h | h⟩
        · simp [h]
        · exfalso
          have hlt := (eta_lt_etaTotal_of_lt seg hseg hi0).2
          omega
        · simp [h]
        · simp [h]
      · have hbound : c.1 = 0 ∨ c.1 = totalDim seg - 1 := by have := c.2; omega
        rcases hbound with h | h <;> simp [h]
    · refine card_filter_le_five_of_image_subset _
        (cumDim seg i0.1 + j0.1 + 1) (cumDim seg (i0.1 + 1) - 1) (cumDim seg (i0.1 + 1))
        (cumDim seg i0.1 - 1) (cumDim seg i0.1) fun c hne ↦ ?_
      rw [extractMatPer_apply] at hne
      have hcMid : 0 < c.1 ∧ c.1 + 1 < totalDim seg := by
        by_contra hnot
        apply hne
        rw [dite_eq_right hnot]; dsimp only
        rw [ite_eq_right hr0, ite_eq_right hrLast, add_zero]
      rw [dite_eq_left hcMid] at hne
      have hmem := extractInterior_row_nnz_mem seg hseg r i0 j0 hr_eq ⟨c.1 - 1, by omega⟩ hne
      have hc1 : (⟨c.1 - 1, by omega⟩ : Fin (totalDim seg - 2)).1 + 1 = c.1 := by dsimp; omega
      rw [hc1] at hmem
      rcases hmem with h | ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩ <;> simp [h]

/-- Non-periodic extraction matrix `extractMat seg` is DTA-compatible with row sparsity `≤ 5`. -/
theorem isDtaMatrix_extractMat {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) : IsDtaMatrix (extractMat seg) 5 :=
  (isDtaMatrix_iff _ _).mpr ⟨extractMat_rank seg hm hseg, sum_extractMat_col seg hm hseg,
    extractMat_nonneg seg hseg, extractMat_row_nnz seg hm hseg⟩

/-- Periodic extraction matrix `extractMatPer seg hm` is DTA-compatible with row sparsity `≤ 5`. -/
theorem isDtaMatrix_extractMatPer {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) : IsDtaMatrix (extractMatPer seg hm) 5 :=
  (isDtaMatrix_iff _ _).mpr ⟨extractMatPer_rank seg hm hseg, sum_extractMatPer_col seg hm hseg,
    extractMatPer_nonneg seg hm hseg, extractMatPer_row_nnz seg hm hseg⟩

end Papers.arxiv_2012_03229
