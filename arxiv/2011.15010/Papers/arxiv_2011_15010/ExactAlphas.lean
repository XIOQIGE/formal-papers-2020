module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcheng Yang, "A Problem of Erd\"{o}s
   Concerning Lattice Cubes", arXiv:2011.15010, https://arxiv.org/abs/2011.15010. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_15010.MinorDefs

import Mathlib.Tactic.Linarith

/-!
# Uniqueness for the Middle Even Case $\alpha(k, 2k) = 3k + 1$

This module completes Section 3.1 (Theorem 3.2) of Chengcheng Yang's preprint
*A Problem of Erd\"{o}s Concerning Lattice Cubes* (`arXiv:2011.15010`): any
`(2 * k) × (2 * k)` $\{0, 1\}$-matrix ($k \ge 2$) with no $k \times k$ zero minor and exactly
`3 * k + 1` ones is equivalent to `evenMidMatrix k` up to permutations of rows and columns.

## Main declarations

* `Papers.arxiv_2011_15010.rowColEquiv_evenMidMatrix_of_onesCount_eq`: uniqueness of
  `evenMidMatrix k` up to row and column permutations.

## Source correspondence

* `part1.tex` (lines 145--173): uniqueness of the
  extremal matrix in Theorem 3.2 ($n = 2k$, $k \ge 2$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2011_15010

open scoped Finset Matrix

/-! ## Uniqueness in the Middle Even Case $n = 2k$, $k \ge 2$ -/

section EvenMiddleUniqueness

private lemma exists_two_eq_one_of_rowSum_eq_two {n : ℕ} {C : Matrix (Fin n) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix C) {i : Fin n} (hi : rowSum C i = 2) :
    ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ C i j₁ = 1 ∧ C i j₂ = 1 ∧
      ∀ j : Fin n, C i j = 1 → j = j₁ ∨ j = j₂ := by
  have hcard : #(Finset.univ.filter fun j : Fin n ↦ C i j = 1) = 2 := by
    rw [← rowSum_eq_card_filter h01 i, hi]
  obtain ⟨j₁, j₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
  refine ⟨j₁, j₂, hne, ?_, ?_, ?_⟩
  · have : j₁ ∈ Finset.univ.filter (fun j : Fin n ↦ C i j = 1) := by
      rw [hset]; exact Finset.mem_insert_self j₁ {j₂}
    exact (Finset.mem_filter.mp this).2
  · have : j₂ ∈ Finset.univ.filter (fun j : Fin n ↦ C i j = 1) := by
      rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
    exact (Finset.mem_filter.mp this).2
  · intro j hj
    have : j ∈ Finset.univ.filter (fun x : Fin n ↦ C i x = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at this
    exact this

private lemma exists_two_eq_one_of_colSum_eq_two {n : ℕ} {C : Matrix (Fin n) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix C) {j : Fin n} (hj : colSum C j = 2) :
    ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ C i₁ j = 1 ∧ C i₂ j = 1 ∧
      ∀ i : Fin n, C i j = 1 → i = i₁ ∨ i = i₂ := by
  have hcard : #(Finset.univ.filter fun i : Fin n ↦ C i j = 1) = 2 := by
    rw [← colSum_eq_card_filter h01 j, hj]
  obtain ⟨i₁, i₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
  refine ⟨i₁, i₂, hne, ?_, ?_, ?_⟩
  · have : i₁ ∈ Finset.univ.filter (fun i : Fin n ↦ C i j = 1) := by
      rw [hset]; exact Finset.mem_insert_self i₁ {i₂}
    exact (Finset.mem_filter.mp this).2
  · have : i₂ ∈ Finset.univ.filter (fun i : Fin n ↦ C i j = 1) := by
      rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
    exact (Finset.mem_filter.mp this).2
  · intro i hi
    have : i ∈ Finset.univ.filter (fun x : Fin n ↦ C x j = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at this
    exact this

private lemma exists_other_col_of_rowSum_eq_two {n : ℕ} {C : Matrix (Fin n) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix C) {i c₁ : Fin n} (hi : rowSum C i = 2) (hc₁ : C i c₁ = 1) :
    ∃ c₂ : Fin n, c₂ ≠ c₁ ∧ C i c₂ = 1 ∧ ∀ j : Fin n, C i j = 1 → j = c₁ ∨ j = c₂ := by
  obtain ⟨j₁, j₂, hne, hj₁, hj₂, huniv⟩ := exists_two_eq_one_of_rowSum_eq_two h01 hi
  rcases huniv c₁ hc₁ with rfl | rfl
  · exact ⟨j₂, hne.symm, hj₂, huniv⟩
  · exact ⟨j₁, hne, hj₁, fun j hj ↦ (huniv j hj).symm⟩

private lemma exists_other_row_of_colSum_eq_two {n : ℕ} {C : Matrix (Fin n) (Fin n) ℕ}
    (h01 : IsZeroOneMatrix C) {j r₁ : Fin n} (hj : colSum C j = 2) (hr₁ : C r₁ j = 1) :
    ∃ r₂ : Fin n, r₂ ≠ r₁ ∧ C r₂ j = 1 ∧ ∀ i : Fin n, C i j = 1 → i = r₁ ∨ i = r₂ := by
  obtain ⟨i₁, i₂, hne, hi₁, hi₂, huniv⟩ := exists_two_eq_one_of_colSum_eq_two h01 hj
  rcases huniv r₁ hr₁ with rfl | rfl
  · exact ⟨i₂, hne.symm, hi₂, huniv⟩
  · exact ⟨i₁, hne, hi₁, fun i hi ↦ (huniv i hi).symm⟩

private structure MidChain {k : ℕ} (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) (m : ℕ) where
  hm1 : 1 ≤ m
  hmk : m ≤ k
  r : Fin m → Fin (k + 1)
  c : Fin (m + 1) → Fin (k + 1)
  r_inj : Function.Injective r
  c_inj : Function.Injective c
  row_zero : ∀ h0 : 0 < m, C (r ⟨0, h0⟩) (c ⟨0, by omega⟩) = 1 ∧
    C (r ⟨0, h0⟩) (c ⟨1, by omega⟩) = 1
  row_step : ∀ t (ht : 1 ≤ t) (htm : t < m),
    C (r ⟨t, htm⟩) (c ⟨t - 1, by omega⟩) = 1 ∧
    C (r ⟨t, htm⟩) (c ⟨t + 1, by omega⟩) = 1

private lemma midChain_base {k : ℕ} (hk : 2 ≤ k) {C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ}
    (h01 : IsZeroOneMatrix C) (hrow : ∀ i : Fin (k + 1), rowSum C i = 2) :
    Nonempty (MidChain C 1) := by
  let r₀ : Fin (k + 1) := ⟨0, by omega⟩
  obtain ⟨c₀, c₁, hne, hc₀, hc₁, _⟩ := exists_two_eq_one_of_rowSum_eq_two h01 (hrow r₀)
  refine ⟨{
    hm1 := le_rfl
    hmk := by omega
    r := fun _ ↦ r₀
    c := fun u ↦ if u.1 = 0 then c₀ else c₁
    r_inj := fun a b _ ↦ Fin.ext (by omega)
    c_inj := fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · rfl
    row_zero := fun _ ↦ ⟨hc₀, hc₁⟩
    row_step := fun t ht htm ↦ by omega }⟩

private lemma midChain_step {k : ℕ} {C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ}
    (h01 : IsZeroOneMatrix C) (hrow : ∀ i : Fin (k + 1), rowSum C i = 2)
    (hcol : ∀ j : Fin (k + 1), colSum C j = 2)
    (hspan : ∀ R : Finset (Fin (k + 1)), 1 ≤ #R → #R ≤ k →
      #R + 1 ≤ #(Finset.univ.filter fun j ↦ ∃ i ∈ R, C i j = 1))
    {m : ℕ} (hm : m < k) (ch : MidChain C m) :
    Nonempty (MidChain C (m + 1)) := by
  classical
  have hm1 : 1 ≤ m := ch.hm1
  let pivotCol : Fin (k + 1) := ch.c ⟨m - 1, by omega⟩
  let anchorRow : Fin (k + 1) :=
    if h : m = 1 then ch.r ⟨0, by omega⟩ else ch.r ⟨m - 2, by omega⟩
  have hanchor_mem : ∃ t₀ : Fin m, ch.r t₀ = anchorRow ∧ C anchorRow pivotCol = 1 := by
    by_cases hm_eq : m = 1
    · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · dsimp [anchorRow]; rw [dite_eq_left hm_eq]
      · dsimp [anchorRow]; rw [dite_eq_left hm_eq]
        have h0 := (ch.row_zero (by omega)).1
        have hceq : pivotCol = ch.c ⟨0, by omega⟩ := congrArg ch.c (Fin.ext (by simp [hm_eq]))
        rw [hceq]; exact h0
    · refine ⟨⟨m - 2, by omega⟩, ?_, ?_⟩
      · dsimp [anchorRow]; rw [dite_eq_right hm_eq]
      · dsimp [anchorRow]; rw [dite_eq_right hm_eq]
        by_cases hm_eq2 : m = 2
        · have h0 := (ch.row_zero (by omega)).2
          have hpeq2 : ch.r ⟨m - 2, by omega⟩ = ch.r ⟨0, by omega⟩ :=
            congrArg ch.r (Fin.ext (by simp [hm_eq2]))
          have hceq2 : pivotCol = ch.c ⟨1, by omega⟩ :=
            congrArg ch.c (Fin.ext (by simp [hm_eq2]))
          rw [hpeq2, hceq2]; exact h0
        · have hs2 := (ch.row_step (m - 2) (by omega) (by omega)).2
          have hceq2 : ch.c ⟨(m - 2) + 1, by omega⟩ = pivotCol :=
            congrArg ch.c (Fin.ext (by change (m - 2) + 1 = m - 1; omega))
          rw [← hceq2]; exact hs2
  obtain ⟨t_anchor, ht_anchor_eq, hanchor_one⟩ := hanchor_mem
  obtain ⟨r_new, hr_new_ne, hr_new_one, hr_other⟩ :=
    exists_other_row_of_colSum_eq_two h01 (hcol pivotCol) hanchor_one
  have hr_new_fresh : ∀ t : Fin m, r_new ≠ ch.r t := by
    intro t ht_eq
    rcases eq_or_ne t t_anchor with rfl | hne_t
    · exact hr_new_ne (ht_eq.trans ht_anchor_eq)
    · have ht_one : C (ch.r t) pivotCol = 1 := ht_eq ▸ hr_new_one
      by_cases ht0 : t.1 = 0
      · have h0 := ch.row_zero (by omega)
        have hteq : ch.r t = ch.r ⟨0, by omega⟩ := congrArg ch.r (Fin.ext ht0)
        rw [hteq] at ht_one
        obtain ⟨j₁, j₂, _, hj₁, hj₂, huniv⟩ :=
          exists_two_eq_one_of_rowSum_eq_two h01 (hrow (ch.r ⟨0, by omega⟩))
        have hc0_eq : ch.c ⟨0, by omega⟩ = j₁ ∨ ch.c ⟨0, by omega⟩ = j₂ := huniv _ h0.1
        have hc1_eq : ch.c ⟨1, by omega⟩ = j₁ ∨ ch.c ⟨1, by omega⟩ = j₂ := huniv _ h0.2
        have hne_c01 : ch.c ⟨0, by omega⟩ ≠ ch.c ⟨1, by omega⟩ :=
          fun h ↦ by
            have hv := Fin.val_eq_of_eq (ch.c_inj h)
            change 0 = 1 at hv
            omega
        have hpiv_eq : pivotCol = ch.c ⟨0, by omega⟩ ∨ pivotCol = ch.c ⟨1, by omega⟩ := by
          rcases huniv pivotCol ht_one with rfl | rfl
          · rcases hc0_eq with h1 | h1 <;> rcases hc1_eq with h2 | h2
            · exact absurd (h1.trans h2.symm) hne_c01
            · exact Or.inl h1.symm
            · exact Or.inr h2.symm
            · exact absurd (h1.trans h2.symm) hne_c01
          · rcases hc0_eq with h1 | h1 <;> rcases hc1_eq with h2 | h2
            · exact absurd (h1.trans h2.symm) hne_c01
            · exact Or.inr h2.symm
            · exact Or.inl h1.symm
            · exact absurd (h1.trans h2.symm) hne_c01
        rcases hpiv_eq with hp | hp
        · have hv := Fin.val_eq_of_eq (ch.c_inj hp)
          have hm_e1 : m = 1 := by change m - 1 = 0 at hv; omega
          apply hne_t
          ext
          have htanch_eq : ch.r t_anchor = ch.r ⟨0, by omega⟩ := by
            rw [ht_anchor_eq]; dsimp [anchorRow]; rw [dite_eq_left hm_e1]
          have := Fin.val_eq_of_eq (ch.r_inj htanch_eq)
          change t_anchor.1 = 0 at this
          omega
        · have hv := Fin.val_eq_of_eq (ch.c_inj hp)
          have hm_e2 : m = 2 := by change m - 1 = 1 at hv; omega
          apply hne_t
          ext
          have htanch_eq : ch.r t_anchor = ch.r ⟨m - 2, by omega⟩ := by
            rw [ht_anchor_eq]; dsimp [anchorRow]; rw [dite_eq_right (by omega)]
          have := Fin.val_eq_of_eq (ch.r_inj htanch_eq)
          change t_anchor.1 = m - 2 at this
          omega
      · have hs := ch.row_step t.1 (by omega) t.2
        have hteq : ch.r t = ch.r ⟨t.1, t.2⟩ := rfl
        rw [hteq] at ht_one
        obtain ⟨j₁, j₂, _, _, _, huniv⟩ :=
          exists_two_eq_one_of_rowSum_eq_two h01 (hrow (ch.r ⟨t.1, t.2⟩))
        have hcm1_eq : ch.c ⟨t.1 - 1, by omega⟩ = j₁ ∨ ch.c ⟨t.1 - 1, by omega⟩ = j₂ :=
          huniv _ hs.1
        have hcp1_eq : ch.c ⟨t.1 + 1, by omega⟩ = j₁ ∨ ch.c ⟨t.1 + 1, by omega⟩ = j₂ :=
          huniv _ hs.2
        have hne_c : ch.c ⟨t.1 - 1, by omega⟩ ≠ ch.c ⟨t.1 + 1, by omega⟩ :=
          fun h ↦ by
            have hv := Fin.val_eq_of_eq (ch.c_inj h)
            change t.1 - 1 = t.1 + 1 at hv
            omega
        have hpiv_eq : pivotCol = ch.c ⟨t.1 - 1, by omega⟩ ∨
            pivotCol = ch.c ⟨t.1 + 1, by omega⟩ := by
          rcases huniv pivotCol ht_one with rfl | rfl
          · rcases hcm1_eq with h1 | h1 <;> rcases hcp1_eq with h2 | h2
            · exact absurd (h1.trans h2.symm) hne_c
            · exact Or.inl h1.symm
            · exact Or.inr h2.symm
            · exact absurd (h1.trans h2.symm) hne_c
          · rcases hcm1_eq with h1 | h1 <;> rcases hcp1_eq with h2 | h2
            · exact absurd (h1.trans h2.symm) hne_c
            · exact Or.inr h2.symm
            · exact Or.inl h1.symm
            · exact absurd (h1.trans h2.symm) hne_c
        rcases hpiv_eq with hp | hp
        · have hv := Fin.val_eq_of_eq (ch.c_inj hp)
          change m - 1 = t.1 - 1 at hv
          have : m = t.1 := by omega
          omega
        · have hv := Fin.val_eq_of_eq (ch.c_inj hp)
          change m - 1 = t.1 + 1 at hv
          have : t.1 = m - 2 := by omega
          apply hne_t
          ext
          have htanch_eq : ch.r t_anchor = ch.r ⟨m - 2, by omega⟩ := by
            rw [ht_anchor_eq]; dsimp [anchorRow]; rw [dite_eq_right (by omega)]
          have := Fin.val_eq_of_eq (ch.r_inj htanch_eq)
          change t_anchor.1 = m - 2 at this
          omega
  obtain ⟨c_new, hc_new_ne, hc_new_one, hc_other⟩ :=
    exists_other_col_of_rowSum_eq_two h01 (hrow r_new) hr_new_one
  have hc_new_fresh : ∀ u : Fin (m + 1), c_new ≠ ch.c u := by
    intro u hu_eq
    by_cases hu_lt : u.1 < m - 1
    · have htwo : ∃ t₁ t₂ : Fin m, t₁ ≠ t₂ ∧ C (ch.r t₁) (ch.c u) = 1 ∧
          C (ch.r t₂) (ch.c u) = 1 := by
        by_cases hu0 : u.1 = 0
        · have h0 := (ch.row_zero (by omega)).1
          have h1 := (ch.row_step 1 le_rfl (by omega)).1
          refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp), ?_, ?_⟩
          · have hueq : ch.c u = ch.c ⟨0, by omega⟩ := congrArg ch.c (Fin.ext hu0)
            rw [hueq]; exact h0
          · have hueq : ch.c u = ch.c ⟨0, by omega⟩ := congrArg ch.c (Fin.ext hu0)
            rw [hueq]; exact h1
        · by_cases hu1 : u.1 = 1
          · have h0 := (ch.row_zero (by omega)).2
            have h2 := (ch.row_step 2 (by omega) (by omega)).1
            refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, Fin.ne_of_val_ne (by simp), ?_, ?_⟩
            · have hueq : ch.c u = ch.c ⟨1, by omega⟩ := congrArg ch.c (Fin.ext hu1)
              rw [hueq]; exact h0
            · have hueq : ch.c u = ch.c ⟨2 - 1, by omega⟩ := congrArg ch.c (Fin.ext hu1)
              rw [hueq]; exact h2
          · have hs1 := (ch.row_step (u.1 - 1) (by omega) (by omega)).2
            have hs2 := (ch.row_step (u.1 + 1) (by omega) (by omega)).1
            refine ⟨⟨u.1 - 1, by omega⟩, ⟨u.1 + 1, by omega⟩,
              Fin.ne_of_val_ne (by change u.1 - 1 ≠ u.1 + 1; omega), ?_, ?_⟩
            · have hueq : ch.c u = ch.c ⟨u.1 - 1 + 1, by omega⟩ :=
                congrArg ch.c (Fin.ext (by change u.1 = (u.1 - 1) + 1; omega))
              rw [hueq]; exact hs1
            · have hueq : ch.c u = ch.c ⟨u.1 + 1 - 1, by omega⟩ :=
                congrArg ch.c (Fin.ext (by change u.1 = (u.1 + 1) - 1; omega))
              rw [hueq]; exact hs2
      obtain ⟨t₁, t₂, ht₁₂, h1, h2⟩ := htwo
      obtain ⟨i₁, i₂, hne_i, _, _, huniv⟩ :=
        exists_two_eq_one_of_colSum_eq_two h01 (hcol (ch.c u))
      have hsub_t : ({ch.r t₁, ch.r t₂, r_new} : Finset (Fin (k + 1))) ⊆ {i₁, i₂} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact huniv _ h1
        · exact huniv _ h2
        · exact huniv _ (hu_eq ▸ hc_new_one)
      have hne12 : ch.r t₁ ≠ ch.r t₂ := fun h ↦ ht₁₂ (ch.r_inj h)
      have hne13 : ch.r t₁ ≠ r_new := (hr_new_fresh t₁).symm
      have hne23 : ch.r t₂ ≠ r_new := (hr_new_fresh t₂).symm
      have hcard3 : #({ch.r t₁, ch.r t₂, r_new} : Finset (Fin (k + 1))) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
      have hle2 : #({i₁, i₂} : Finset (Fin (k + 1))) ≤ 2 := Finset.card_le_two
      have hle := (Finset.card_le_card hsub_t).trans hle2
      omega
    · by_cases hu_eqm1 : u.1 = m - 1
      · apply hc_new_ne
        rw [hu_eq]
        exact congrArg ch.c (Fin.ext hu_eqm1)
      · have hu_eqm : u.1 = m := by omega
        let r' : Fin (m + 1) → Fin (k + 1) := fun t ↦
          if ht : t.1 < m then ch.r ⟨t.1, ht⟩ else r_new
        have hr'_inj : Function.Injective r' := by
          intro a b hab
          dsimp [r'] at hab
          by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
          · rw [dite_eq_left ha, dite_eq_left hb] at hab
            have heq := Fin.val_eq_of_eq (ch.r_inj hab)
            change a.1 = b.1 at heq
            exact Fin.ext heq
          · rw [dite_eq_left ha, dite_eq_right hb] at hab
            exact absurd hab.symm (hr_new_fresh ⟨a.1, ha⟩)
          · rw [dite_eq_right ha, dite_eq_left hb] at hab
            exact absurd hab (hr_new_fresh ⟨b.1, hb⟩)
          · exact Fin.ext (by omega)
        let R := Finset.univ.image r'
        have hRcard : #R = m + 1 := by
          rw [Finset.card_image_of_injective _ hr'_inj, Finset.card_fin]
        let Ccols := Finset.univ.image ch.c
        have hCcard : #Ccols ≤ m + 1 := by
          calc #Ccols ≤ #(Finset.univ : Finset (Fin (m + 1))) := Finset.card_image_le
            _ = m + 1 := Finset.card_fin (m + 1)
        have hsub : (Finset.univ.filter fun j ↦ ∃ i ∈ R, C i j = 1) ⊆ Ccols := by
          intro j hj
          rw [Finset.mem_filter] at hj
          obtain ⟨_, i, hiR, hij⟩ := hj
          rw [Finset.mem_image] at hiR ⊢
          obtain ⟨t, _, rfl⟩ := hiR
          dsimp [r'] at hij
          split_ifs at hij with ht
          · by_cases ht0 : t.1 = 0
            · have h0 := ch.row_zero (by omega)
              have hteq : ch.r ⟨t.1, ht⟩ = ch.r ⟨0, by omega⟩ := congrArg ch.r (Fin.ext ht0)
              rw [hteq] at hij
              obtain ⟨j₁, j₂, _, _, _, huniv⟩ :=
                exists_two_eq_one_of_rowSum_eq_two h01 (hrow (ch.r ⟨0, by omega⟩))
              have hne_c01 : ch.c ⟨0, by omega⟩ ≠ ch.c ⟨1, by omega⟩ :=
                fun h ↦ by
                  have hv := Fin.val_eq_of_eq (ch.c_inj h)
                  change 0 = 1 at hv; omega
              have h0eq := huniv _ h0.1
              have h1eq := huniv _ h0.2
              rcases huniv j hij with rfl | rfl
              · rcases h0eq with h0a | h0a <;> rcases h1eq with h1a | h1a
                · exact absurd (h0a.trans h1a.symm) hne_c01
                · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, h0a⟩
                · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, h1a⟩
                · exact absurd (h0a.trans h1a.symm) hne_c01
              · rcases h0eq with h0a | h0a <;> rcases h1eq with h1a | h1a
                · exact absurd (h0a.trans h1a.symm) hne_c01
                · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, h1a⟩
                · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, h0a⟩
                · exact absurd (h0a.trans h1a.symm) hne_c01
            · have hs := ch.row_step t.1 (by omega) ht
              obtain ⟨j₁, j₂, _, _, _, huniv⟩ :=
                exists_two_eq_one_of_rowSum_eq_two h01 (hrow (ch.r ⟨t.1, ht⟩))
              have hne_c : ch.c ⟨t.1 - 1, by omega⟩ ≠ ch.c ⟨t.1 + 1, by omega⟩ :=
                fun h ↦ by
                  have hv := Fin.val_eq_of_eq (ch.c_inj h)
                  change t.1 - 1 = t.1 + 1 at hv; omega
              have h0eq := huniv _ hs.1
              have h1eq := huniv _ hs.2
              rcases huniv j hij with rfl | rfl
              · rcases h0eq with h0a | h0a <;> rcases h1eq with h1a | h1a
                · exact absurd (h0a.trans h1a.symm) hne_c
                · exact ⟨⟨t.1 - 1, by omega⟩, Finset.mem_univ _, h0a⟩
                · exact ⟨⟨t.1 + 1, by omega⟩, Finset.mem_univ _, h1a⟩
                · exact absurd (h0a.trans h1a.symm) hne_c
              · rcases h0eq with h0a | h0a <;> rcases h1eq with h1a | h1a
                · exact absurd (h0a.trans h1a.symm) hne_c
                · exact ⟨⟨t.1 + 1, by omega⟩, Finset.mem_univ _, h1a⟩
                · exact ⟨⟨t.1 - 1, by omega⟩, Finset.mem_univ _, h0a⟩
                · exact absurd (h0a.trans h1a.symm) hne_c
          · rcases hc_other j hij with rfl | rfl
            · exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, rfl⟩
            · exact ⟨u, Finset.mem_univ _, hu_eq.symm⟩
        have hsp := hspan R (by omega) (by omega)
        have hle := (Finset.card_le_card hsub).trans hCcard
        omega
  refine ⟨{
    hm1 := by omega
    hmk := by omega
    r := fun t ↦ if ht : t.1 < m then ch.r ⟨t.1, ht⟩ else r_new
    c := fun u ↦ if hu : u.1 < m + 1 then ch.c ⟨u.1, hu⟩ else c_new
    r_inj := fun a b hab ↦ by
      dsimp at hab
      by_cases ha : a.1 < m <;> by_cases hb : b.1 < m
      · rw [dite_eq_left ha, dite_eq_left hb] at hab
        have heq := Fin.val_eq_of_eq (ch.r_inj hab)
        change a.1 = b.1 at heq
        exact Fin.ext heq
      · rw [dite_eq_left ha, dite_eq_right hb] at hab
        exact absurd hab.symm (hr_new_fresh ⟨a.1, ha⟩)
      · rw [dite_eq_right ha, dite_eq_left hb] at hab
        exact absurd hab (hr_new_fresh ⟨b.1, hb⟩)
      · exact Fin.ext (by omega)
    c_inj := fun a b hab ↦ by
      dsimp at hab
      by_cases ha : a.1 < m + 1 <;> by_cases hb : b.1 < m + 1
      · rw [dite_eq_left ha, dite_eq_left hb] at hab
        have heq := Fin.val_eq_of_eq (ch.c_inj hab)
        change a.1 = b.1 at heq
        exact Fin.ext heq
      · rw [dite_eq_left ha, dite_eq_right hb] at hab
        exact absurd hab.symm (hc_new_fresh ⟨a.1, ha⟩)
      · rw [dite_eq_right ha, dite_eq_left hb] at hab
        exact absurd hab (hc_new_fresh ⟨b.1, hb⟩)
      · exact Fin.ext (by omega)
    row_zero := fun h0 ↦ by
      have hm_pos : 0 < m := by omega
      have h0p := ch.row_zero hm_pos
      have h1 : (⟨0, h0⟩ : Fin (m + 1)).1 < m := by simp; omega
      have h2 : (⟨0, by omega⟩ : Fin (m + 1 + 1)).1 < m + 1 := by simp
      have h3 : (⟨1, by omega⟩ : Fin (m + 1 + 1)).1 < m + 1 := by simp; omega
      change C (if h : (⟨0, h0⟩ : Fin (m + 1)).1 < m then ch.r ⟨(⟨0, h0⟩ : Fin (m + 1)).1, h⟩
          else r_new)
        (if h : (⟨0, by omega⟩ : Fin (m + 1 + 1)).1 < m + 1 then
          ch.c ⟨(⟨0, by omega⟩ : Fin (m + 1 + 1)).1, h⟩ else c_new) = 1 ∧
        C (if h : (⟨0, h0⟩ : Fin (m + 1)).1 < m then ch.r ⟨(⟨0, h0⟩ : Fin (m + 1)).1, h⟩
          else r_new)
        (if h : (⟨1, by omega⟩ : Fin (m + 1 + 1)).1 < m + 1 then
          ch.c ⟨(⟨1, by omega⟩ : Fin (m + 1 + 1)).1, h⟩ else c_new) = 1
      rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
      exact h0p
    row_step := fun t ht htm ↦ by
      dsimp
      by_cases ht_lt : t < m
      · rw [dite_eq_left ht_lt, dite_eq_left (by omega), dite_eq_left (by omega)]
        exact ch.row_step t ht ht_lt
      · have hteq : t = m := by omega
        subst hteq
        rw [dite_eq_right (lt_irrefl t), dite_eq_left (by omega),
          dite_eq_right (lt_irrefl (t + 1))]
        exact ⟨hr_new_one, hc_new_one⟩ }⟩

private lemma exists_midChain_k {k : ℕ} (hk : 2 ≤ k) {C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ}
    (h01 : IsZeroOneMatrix C) (hrow : ∀ i : Fin (k + 1), rowSum C i = 2)
    (hcol : ∀ j : Fin (k + 1), colSum C j = 2)
    (hspan : ∀ R : Finset (Fin (k + 1)), 1 ≤ #R → #R ≤ k →
      #R + 1 ≤ #(Finset.univ.filter fun j ↦ ∃ i ∈ R, C i j = 1)) :
    Nonempty (MidChain C k) := by
  have hrec : ∀ m : ℕ, 1 ≤ m → m ≤ k → Nonempty (MidChain C m) := by
    intro m hm1 hmk
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact midChain_base hk h01 hrow
      · obtain ⟨ch⟩ := ih (by omega) (by omega)
        exact midChain_step h01 hrow hcol hspan (by omega) ch
  exact hrec k (by omega) le_rfl

/-- Uniqueness for a `(k + 1) × (k + 1)` 2-regular $\{0, 1\}$-matrix whose every `m` rows
(`1 ≤ m ≤ k`) span at least `m + 1` columns: it is row-and-column equivalent to `evenMidBlock k`.
-/
private lemma rowColEquiv_evenMidBlock {k : ℕ} (hk : 2 ≤ k)
    {C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ} (h01 : IsZeroOneMatrix C)
    (hrow : ∀ i : Fin (k + 1), rowSum C i = 2)
    (hcol : ∀ j : Fin (k + 1), colSum C j = 2)
    (hspan : ∀ R : Finset (Fin (k + 1)), 1 ≤ #R → #R ≤ k →
      #R + 1 ≤ #(Finset.univ.filter fun j ↦ ∃ i ∈ R, C i j = 1)) :
    RowColEquiv C (evenMidBlock k) := by
  classical
  obtain ⟨ch⟩ := exists_midChain_k hk h01 hrow hcol hspan
  let Rset : Finset (Fin (k + 1)) := Finset.univ.image ch.r
  have hRcard : #Rset = k := by
    rw [Finset.card_image_of_injective _ ch.r_inj, Finset.card_fin]
  have hcomp : #(Finset.univ \ Rset) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hRcard]; omega
  obtain ⟨r_last, hr_last_eq⟩ := Finset.card_eq_one.mp hcomp
  have hr_last_fresh : ∀ t : Fin k, r_last ≠ ch.r t := by
    intro t ht
    have hmem1 : r_last ∈ Finset.univ \ Rset := by
      rw [hr_last_eq]; exact Finset.mem_singleton_self r_last
    have hnot : r_last ∉ Rset := (Finset.mem_sdiff.mp hmem1).2
    apply hnot
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht.symm⟩
  let r_fn : Fin (k + 1) → Fin (k + 1) := fun i ↦
    if hi : i.1 < k then ch.r ⟨i.1, hi⟩ else r_last
  have hr_inj : Function.Injective r_fn := by
    intro a b hab
    dsimp [r_fn] at hab
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      have heq := Fin.val_eq_of_eq (ch.r_inj hab)
      change a.1 = b.1 at heq
      exact Fin.ext heq
    · rw [dite_eq_left ha, dite_eq_right hb] at hab
      exact absurd hab.symm (hr_last_fresh ⟨a.1, ha⟩)
    · rw [dite_eq_right ha, dite_eq_left hb] at hab
      exact absurd hab (hr_last_fresh ⟨b.1, hb⟩)
    · exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin (k + 1)) :=
    Equiv.ofBijective r_fn (Finite.injective_iff_bijective.mp hr_inj)
  let τ : Equiv.Perm (Fin (k + 1)) :=
    Equiv.ofBijective ch.c (Finite.injective_iff_bijective.mp ch.c_inj)
  have hr_last_cols : C r_last (ch.c ⟨k - 1, by omega⟩) = 1 ∧
      C r_last (ch.c ⟨k, by omega⟩) = 1 := by
    have hnot_prev : ∀ u : Fin (k + 1), u.1 < k - 1 → C r_last (ch.c u) = 0 := by
      intro u hu
      have htwo : ∃ t₁ t₂ : Fin k, t₁ ≠ t₂ ∧ C (ch.r t₁) (ch.c u) = 1 ∧
          C (ch.r t₂) (ch.c u) = 1 := by
        by_cases hu0 : u.1 = 0
        · have h0 := (ch.row_zero (by omega)).1
          have h1 := (ch.row_step 1 le_rfl (by omega)).1
          refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp), ?_, ?_⟩
          · have hueq : ch.c u = ch.c ⟨0, by omega⟩ := congrArg ch.c (Fin.ext hu0)
            rw [hueq]; exact h0
          · have hueq : ch.c u = ch.c ⟨0, by omega⟩ := congrArg ch.c (Fin.ext hu0)
            rw [hueq]; exact h1
        · by_cases hu1 : u.1 = 1
          · have h0 := (ch.row_zero (by omega)).2
            have h2 := (ch.row_step 2 (by omega) (by omega)).1
            refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, Fin.ne_of_val_ne (by simp), ?_, ?_⟩
            · have hueq : ch.c u = ch.c ⟨1, by omega⟩ := congrArg ch.c (Fin.ext hu1)
              rw [hueq]; exact h0
            · have hueq : ch.c u = ch.c ⟨2 - 1, by omega⟩ := congrArg ch.c (Fin.ext hu1)
              rw [hueq]; exact h2
          · have hs1 := (ch.row_step (u.1 - 1) (by omega) (by omega)).2
            have hs2 := (ch.row_step (u.1 + 1) (by omega) (by omega)).1
            refine ⟨⟨u.1 - 1, by omega⟩, ⟨u.1 + 1, by omega⟩,
              Fin.ne_of_val_ne (by change u.1 - 1 ≠ u.1 + 1; omega), ?_, ?_⟩
            · have hueq : ch.c u = ch.c ⟨u.1 - 1 + 1, by omega⟩ :=
                congrArg ch.c (Fin.ext (by change u.1 = (u.1 - 1) + 1; omega))
              rw [hueq]; exact hs1
            · have hueq : ch.c u = ch.c ⟨u.1 + 1 - 1, by omega⟩ :=
                congrArg ch.c (Fin.ext (by change u.1 = (u.1 + 1) - 1; omega))
              rw [hueq]; exact hs2
      obtain ⟨t₁, t₂, ht₁₂, h1, h2⟩ := htwo
      obtain ⟨i₁, i₂, _, _, _, huniv⟩ := exists_two_eq_one_of_colSum_eq_two h01 (hcol (ch.c u))
      by_contra hne0
      have hone : C r_last (ch.c u) = 1 := (h01.ne_zero_iff_eq_one r_last (ch.c u)).mp hne0
      have hsub_t : ({ch.r t₁, ch.r t₂, r_last} : Finset (Fin (k + 1))) ⊆ {i₁, i₂} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact huniv _ h1
        · exact huniv _ h2
        · exact huniv _ hone
      have hne12 : ch.r t₁ ≠ ch.r t₂ := fun h ↦ ht₁₂ (ch.r_inj h)
      have hne13 : ch.r t₁ ≠ r_last := (hr_last_fresh t₁).symm
      have hne23 : ch.r t₂ ≠ r_last := (hr_last_fresh t₂).symm
      have hcard3 : #({ch.r t₁, ch.r t₂, r_last} : Finset (Fin (k + 1))) = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
      have hle2 : #({i₁, i₂} : Finset (Fin (k + 1))) ≤ 2 := Finset.card_le_two
      have hle := (Finset.card_le_card hsub_t).trans hle2
      omega
    obtain ⟨j₁, j₂, hne12, hj₁, hj₂, _⟩ := exists_two_eq_one_of_rowSum_eq_two h01 (hrow r_last)
    obtain ⟨u₁, hu₁⟩ := τ.surjective j₁
    obtain ⟨u₂, hu₂⟩ := τ.surjective j₂
    have hτ1 : ch.c u₁ = j₁ := hu₁
    have hτ2 : ch.c u₂ = j₂ := hu₂
    have hu1_ge : k - 1 ≤ u₁.1 := by
      by_contra! hlt
      have h0 := hnot_prev u₁ hlt
      rw [hτ1, hj₁] at h0
      exact Nat.one_ne_zero h0
    have hu2_ge : k - 1 ≤ u₂.1 := by
      by_contra! hlt
      have h0 := hnot_prev u₂ hlt
      rw [hτ2, hj₂] at h0
      exact Nat.one_ne_zero h0
    have hune : u₁ ≠ u₂ := fun h ↦ hne12 (by rw [← hτ1, ← hτ2, h])
    have hcases : (u₁.1 = k - 1 ∧ u₂.1 = k) ∨ (u₁.1 = k ∧ u₂.1 = k - 1) := by
      have := Fin.val_ne_of_ne hune
      omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hc1 : ch.c ⟨k - 1, by omega⟩ = j₁ := by
        rw [← hτ1]; exact congrArg ch.c (Fin.ext ha.symm)
      have hc2 : ch.c ⟨k, by omega⟩ = j₂ := by
        rw [← hτ2]; exact congrArg ch.c (Fin.ext hb.symm)
      exact ⟨hc1 ▸ hj₁, hc2 ▸ hj₂⟩
    · have hc1 : ch.c ⟨k - 1, by omega⟩ = j₂ := by
        rw [← hτ2]; exact congrArg ch.c (Fin.ext hb.symm)
      have hc2 : ch.c ⟨k, by omega⟩ = j₁ := by
        rw [← hτ1]; exact congrArg ch.c (Fin.ext ha.symm)
      exact ⟨hc1 ▸ hj₂, hc2 ▸ hj₁⟩
  refine ⟨σ, τ, ?_⟩
  ext i j
  change evenMidBlock k i j = C (σ i) (τ j)
  have hσ : σ i = r_fn i := rfl
  have hτ : τ j = ch.c j := rfl
  rw [hσ, hτ]
  have hpair : ∀ i : Fin (k + 1), ∃ j₁ j₂ : Fin (k + 1), j₁ ≠ j₂ ∧
      C (r_fn i) (ch.c j₁) = 1 ∧ C (r_fn i) (ch.c j₂) = 1 ∧
      evenMidBlock k i j₁ = 1 ∧ evenMidBlock k i j₂ = 1 := by
    intro i
    by_cases hi0 : i.1 = 0
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp), ?_, ?_, ?_, ?_⟩
      · dsimp [r_fn]; rw [dite_eq_left (by omega)]
        have h0 := (ch.row_zero (by omega)).1
        have hreq : ch.r ⟨i.1, by omega⟩ = ch.r ⟨0, by omega⟩ := congrArg ch.r (Fin.ext hi0)
        rw [hreq]; exact h0
      · dsimp [r_fn]; rw [dite_eq_left (by omega)]
        have h0 := (ch.row_zero (by omega)).2
        have hreq : ch.r ⟨i.1, by omega⟩ = ch.r ⟨0, by omega⟩ := congrArg ch.r (Fin.ext hi0)
        rw [hreq]; exact h0
      · simp [evenMidBlock_apply, hi0]
      · simp [evenMidBlock_apply, hi0]
    · by_cases hik : i.1 = k
      · refine ⟨⟨k - 1, by omega⟩, ⟨k, by omega⟩,
          Fin.ne_of_val_ne (by change k - 1 ≠ k; omega), ?_, ?_, ?_, ?_⟩
        · dsimp [r_fn]; rw [dite_eq_right (by omega)]; exact hr_last_cols.1
        · dsimp [r_fn]; rw [dite_eq_right (by omega)]; exact hr_last_cols.2
        · simp [evenMidBlock_apply, hik, show k ≠ 0 by omega]
        · simp [evenMidBlock_apply, hik, show k ≠ 0 by omega]
      · refine ⟨⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩,
          Fin.ne_of_val_ne (by change i.1 - 1 ≠ i.1 + 1; omega), ?_, ?_, ?_, ?_⟩
        · dsimp [r_fn]; rw [dite_eq_left (by omega)]
          exact (ch.row_step i.1 (by omega) (by omega)).1
        · dsimp [r_fn]; rw [dite_eq_left (by omega)]
          exact (ch.row_step i.1 (by omega) (by omega)).2
        · simp [evenMidBlock_apply, hi0, hik]; omega
        · simp [evenMidBlock_apply, hi0, hik]
  obtain ⟨j₁, j₂, hjne, hC1, hC2, hE1, hE2⟩ := hpair i
  obtain ⟨x₁, x₂, _, _, _, hCuniv⟩ := exists_two_eq_one_of_rowSum_eq_two h01 (hrow (r_fn i))
  have hE01 : IsZeroOneMatrix (evenMidBlock k) := isZeroOneMatrix_evenMidBlock k
  have hErow : rowSum (evenMidBlock k) i = 2 := by
    rw [rowSum_def]
    by_cases hi0 : i.1 = 0
    · let c0 : Fin (k + 1) := ⟨0, by omega⟩
      let c1 : Fin (k + 1) := ⟨1, by omega⟩
      have hc01 : c0 ≠ c1 := Fin.ne_of_val_ne (by simp [c0, c1])
      rw [Finset.sum_eq_add c0 c1 hc01]
      · simp [evenMidBlock_apply, hi0, c0, c1]
      · intro x _ hx
        have h0 : x.1 ≠ 0 := fun h ↦ hx.1 (Fin.ext h)
        have h1 : x.1 ≠ 1 := fun h ↦ hx.2 (Fin.ext h)
        simp [evenMidBlock_apply, hi0, h0, h1]
      · simp
      · simp
    · by_cases hik : i.1 = k
      · let c0 : Fin (k + 1) := ⟨k - 1, by omega⟩
        let c1 : Fin (k + 1) := ⟨k, by omega⟩
        have hc01 : c0 ≠ c1 := Fin.ne_of_val_ne (by change k - 1 ≠ k; omega)
        have hkne : k ≠ 0 := by omega
        rw [Finset.sum_eq_add c0 c1 hc01]
        · simp [evenMidBlock_apply, hik, c0, c1, hkne]
        · intro x _ hx
          have h0 : x.1 ≠ k - 1 := fun h ↦ hx.1 (Fin.ext h)
          have h1 : x.1 ≠ k := fun h ↦ hx.2 (Fin.ext h)
          simp [evenMidBlock_apply, hik, h0, h1, hkne]
        · simp
        · simp
      · let c0 : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
        let c1 : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
        have hc01 : c0 ≠ c1 := Fin.ne_of_val_ne (by change i.1 - 1 ≠ i.1 + 1; omega)
        rw [Finset.sum_eq_add c0 c1 hc01]
        · simp [evenMidBlock_apply, hi0, hik, c0, c1]; omega
        · intro x _ hx
          have h0 : x.1 + 1 ≠ i.1 := fun h ↦ hx.1 (Fin.ext (by change x.1 = i.1 - 1; omega))
          have h1 : x.1 ≠ i.1 + 1 := fun h ↦ hx.2 (Fin.ext h)
          simp [evenMidBlock_apply, hi0, hik, h0, h1]
        · simp
        · simp
  obtain ⟨y₁, y₂, _, _, _, hEuniv⟩ := exists_two_eq_one_of_rowSum_eq_two hE01 hErow
  have hmemC : ∀ x : Fin (k + 1), C (r_fn i) (ch.c x) = 1 → x = j₁ ∨ x = j₂ := by
    intro x hx
    have hcj1 := hCuniv (ch.c j₁) hC1
    have hcj2 := hCuniv (ch.c j₂) hC2
    have hcjne : ch.c j₁ ≠ ch.c j₂ := fun h ↦ hjne (ch.c_inj h)
    rcases hCuniv (ch.c x) hx with h | h
    · rcases hcj1 with h1 | h1 <;> rcases hcj2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hcjne
      · exact Or.inl (ch.c_inj (h.trans h1.symm))
      · exact Or.inr (ch.c_inj (h.trans h2.symm))
      · exact absurd (h1.trans h2.symm) hcjne
    · rcases hcj1 with h1 | h1 <;> rcases hcj2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hcjne
      · exact Or.inr (ch.c_inj (h.trans h2.symm))
      · exact Or.inl (ch.c_inj (h.trans h1.symm))
      · exact absurd (h1.trans h2.symm) hcjne
  have hmemE : ∀ x : Fin (k + 1), evenMidBlock k i x = 1 → x = j₁ ∨ x = j₂ := by
    intro x hx
    have he1 := hEuniv j₁ hE1
    have he2 := hEuniv j₂ hE2
    rcases hEuniv x hx with rfl | rfl
    · rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hjne
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
      · exact absurd (h1.trans h2.symm) hjne
    · rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hjne
      · exact Or.inr h2.symm
      · exact Or.inl h1.symm
      · exact absurd (h1.trans h2.symm) hjne
  rcases hE01 i j with h0 | h1
  · rw [h0]
    by_contra! hne0
    have hCeq : C (r_fn i) (ch.c j) = 1 := (h01.ne_zero_iff_eq_one _ _).mp hne0.symm
    rcases hmemC j hCeq with rfl | rfl <;> simp [hE1, hE2] at h0
  · rw [h1]
    rcases hmemE j h1 with rfl | rfl
    · exact hC1.symm
    · exact hC2.symm

/-- Extremal uniqueness for the middle even case: any `(2 * k) × (2 * k)` $\{0, 1\}$-matrix
($k \ge 2$) with no $k \times k$ zero minor and exactly `3 * k + 1` ones is equivalent to
`evenMidMatrix k` up to permutations of rows and columns. -/
theorem rowColEquiv_evenMidMatrix_of_onesCount_eq {k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℕ}
    (h01 : IsZeroOneMatrix A) (hA : HasNoZeroMinor k A)
    (hcnt : onesCount A = 3 * k + 1) :
    RowColEquiv A (evenMidMatrix k) := by
  classical
  let σ₀ : Equiv.Perm (Fin (2 * k)) := Tuple.sort (rowSum A)
  let A₁ := A.submatrix σ₀ (Equiv.refl (Fin (2 * k)))
  have h01₁ : IsZeroOneMatrix A₁ := h01.submatrix σ₀ (Equiv.refl _)
  have hA₁ : HasNoZeroMinor k A₁ := (hasNoZeroMinor_submatrix_perm_iff A σ₀ (Equiv.refl _)).mpr hA
  have hcnt₁ : onesCount A₁ = 3 * k + 1 := by
    rw [onesCount_submatrix_perm, hcnt]
  have hmono₁ : Monotone (rowSum A₁) := by
    intro i j hij
    change rowSum (A.submatrix σ₀ (Equiv.refl _)) i ≤ rowSum (A.submatrix σ₀ (Equiv.refl _)) j
    rw [rowSum_submatrix_perm, rowSum_submatrix_perm]
    exact Tuple.monotone_sort (rowSum A) hij
  have hrow_k : ∀ R : Finset (Fin (2 * k)), #R = k → k + 1 ≤ ∑ i ∈ R, rowSum A₁ i := by
    intro R hR
    have hnonnull :=
      (hasNoZeroMinor_iff_card_nonnull_cols (by omega) (by omega) A₁).mp hA₁ R hR
    have hnk : 2 * k - k + 1 = k + 1 := by omega
    rw [hnk] at hnonnull
    exact hnonnull.trans (card_nonnull_cols_le_sum_rowSum h01₁ R)
  let P : Finset (Fin (2 * k)) := Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < k - 1)
  let Q : Finset (Fin (2 * k)) := Finset.univ.filter (fun i : Fin (2 * k) ↦ k - 1 ≤ i.1)
  have hPcard : #P = k - 1 := by
    have hbij : P.image Fin.val = Finset.range (k - 1) := by
      ext y
      simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨i, hi, hy⟩ ↦ hy ▸ hi, fun hy ↦ ⟨⟨y, by omega⟩, hy, rfl⟩⟩
    rw [← Finset.card_image_of_injective P Fin.val_injective, hbij, Finset.card_range]
  have hQcard : #Q = k + 1 := by
    have hpart := Finset.card_filter_add_card_filter_not (fun i : Fin (2 * k) ↦ i.1 < k - 1)
      (s := (Finset.univ : Finset (Fin (2 * k))))
    have hQeq : Q = Finset.univ.filter (fun i : Fin (2 * k) ↦ ¬ (i.1 < k - 1)) := by
      ext i; simp [Q]
    rw [← hQeq] at hpart
    change #P + #Q = #(Finset.univ : Finset (Fin (2 * k))) at hpart
    rw [hPcard, Finset.card_fin] at hpart
    omega
  have hdisjPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i hiP hiQ
    have h1 := (Finset.mem_filter.mp hiP).2
    have h2 := (Finset.mem_filter.mp hiQ).2
    omega
  have hunionPQ : P ∪ Q = Finset.univ := by
    ext i
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge i.1 (k - 1)
  have hsplit : onesCount A₁ = ∑ i ∈ P, rowSum A₁ i + ∑ j ∈ Q, rowSum A₁ j := by
    rw [onesCount_eq_sum_rowSum h01₁, ← Finset.sum_union hdisjPQ, hunionPQ]
  let S := ∑ i ∈ P, rowSum A₁ i
  have hS_bound : ∀ j ∈ Q, k + 1 ≤ S + rowSum A₁ j := by
    intro j hjQ
    have hjnotP : j ∉ P := fun hjP ↦ Finset.disjoint_left.mp hdisjPQ hjP hjQ
    have hcard : #(insert j P) = k := by
      rw [Finset.card_insert_of_notMem hjnotP, hPcard]; omega
    have hle := hrow_k (insert j P) hcard
    rw [Finset.sum_insert hjnotP] at hle
    omega
  have hSeq : S = k - 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj3 : ∀ j ∈ Q, 3 ≤ rowSum A₁ j := fun j hjQ ↦ by
        have := hS_bound j hjQ; omega
      have hQsum : 3 * (k + 1) ≤ ∑ j ∈ Q, rowSum A₁ j := by
        calc 3 * (k + 1) = ∑ _j ∈ Q, 3 := by simp [hQcard, mul_comm]
          _ ≤ ∑ j ∈ Q, rowSum A₁ j := Finset.sum_le_sum fun j hj ↦ hj3 j hj
      omega
    · have hmaxP : ∃ i₀ ∈ P, 2 ≤ rowSum A₁ i₀ := by
        by_contra! hall
        have hS_le : S ≤ k - 1 := by
          calc S = ∑ i ∈ P, rowSum A₁ i := rfl
            _ ≤ ∑ _i ∈ P, 1 := Finset.sum_le_sum fun i hi ↦ Nat.lt_succ_iff.mp (hall i hi)
            _ = k - 1 := by simp [hPcard]
        omega
      obtain ⟨i₀, hi₀P, hi₀2⟩ := hmaxP
      have hj2 : ∀ j ∈ Q, 2 ≤ rowSum A₁ j := by
        intro j hjQ
        have hi₀lt : i₀ < j := Fin.mk_lt_mk.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hi₀P).2
          (Finset.mem_filter.mp hjQ).2)
        exact hi₀2.trans (hmono₁ hi₀lt.le)
      have hQsum : 2 * (k + 1) ≤ ∑ j ∈ Q, rowSum A₁ j := by
        calc 2 * (k + 1) = ∑ _j ∈ Q, 2 := by simp [hQcard, mul_comm]
          _ ≤ ∑ j ∈ Q, rowSum A₁ j := Finset.sum_le_sum fun j hj ↦ hj2 j hj
      omega
  have hQ_eq2 : ∀ j ∈ Q, rowSum A₁ j = 2 := by
    have hge2 : ∀ j ∈ Q, 2 ≤ rowSum A₁ j := fun j hjQ ↦ by
      have := hS_bound j hjQ; omega
    have hQsum_eq : ∑ j ∈ Q, rowSum A₁ j = 2 * (k + 1) := by
      have : onesCount A₁ = 3 * k + 1 := hcnt₁
      omega
    intro j hjQ
    by_contra hne2
    have hge3 : 3 ≤ rowSum A₁ j := by have := hge2 j hjQ; omega
    have hsum_gt : 2 * (k + 1) < ∑ x ∈ Q, rowSum A₁ x := by
      calc 2 * (k + 1) = ∑ _x ∈ Q, 2 := by simp [hQcard, mul_comm]
        _ < ∑ x ∈ Q, rowSum A₁ x :=
          Finset.sum_lt_sum (fun x hx ↦ hge2 x hx) ⟨j, hjQ, by omega⟩
    omega
  have hP_pos : ∀ i ∈ P, 1 ≤ rowSum A₁ i := by
    intro i hiP
    by_contra! h0
    have h0' : rowSum A₁ i = 0 := by omega
    let P₀ := P.filter fun x ↦ rowSum A₁ x = 0
    let P₁ := P.filter fun x ↦ rowSum A₁ x = 1
    let P₂ := P.filter fun x ↦ rowSum A₁ x = 2
    have hPle2 : ∀ x ∈ P, rowSum A₁ x ≤ 2 := fun x hxP ↦ by
      let qk : Fin (2 * k) := ⟨k - 1, by omega⟩
      have hqk : qk ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      have hle : x ≤ qk := Fin.mk_le_mk.mpr (le_of_lt (Finset.mem_filter.mp hxP).2)
      exact (hmono₁ hle).trans (hQ_eq2 qk hqk).le
    have hPpart : P₀ ∪ P₁ ∪ P₂ = P := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, P₀, P₁, P₂]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hle := hPle2 x hx
        by_cases h0x : rowSum A₁ x = 0
        · exact Or.inl (Or.inl ⟨hx, h0x⟩)
        · by_cases h1x : rowSum A₁ x = 1
          · exact Or.inl (Or.inr ⟨hx, h1x⟩)
          · exact Or.inr ⟨hx, by omega⟩
    have hdisj01 : Disjoint P₀ P₁ := Finset.disjoint_left.mpr fun x h0 h1 ↦ by
      have a := (Finset.mem_filter.mp h0).2
      have b := (Finset.mem_filter.mp h1).2
      omega
    have hdisj012 : Disjoint (P₀ ∪ P₁) P₂ := Finset.disjoint_left.mpr fun x h01 h2 ↦ by
      have b := (Finset.mem_filter.mp h2).2
      rw [Finset.mem_union] at h01
      rcases h01 with h0 | h1
      · have a := (Finset.mem_filter.mp h0).2; omega
      · have a := (Finset.mem_filter.mp h1).2; omega
    have hPcards : #P₀ + #P₁ + #P₂ = k - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj01,
        ← Finset.card_union_of_disjoint hdisj012, hPpart, hPcard]
    have hPsum_eq : #P₁ + 2 * #P₂ = k - 1 := by
      have h1 : ∑ x ∈ P₀, rowSum A₁ x = 0 := Finset.sum_eq_zero fun x hx ↦
        (Finset.mem_filter.mp hx).2
      have h2 : ∑ x ∈ P₁, rowSum A₁ x = #P₁ := by
        calc ∑ x ∈ P₁, rowSum A₁ x = ∑ _x ∈ P₁, 1 := Finset.sum_congr rfl fun x hx ↦
              (Finset.mem_filter.mp hx).2
          _ = #P₁ := by simp
      have h3 : ∑ x ∈ P₂, rowSum A₁ x = 2 * #P₂ := by
        calc ∑ x ∈ P₂, rowSum A₁ x = ∑ _x ∈ P₂, 2 := Finset.sum_congr rfl fun x hx ↦
              (Finset.mem_filter.mp hx).2
          _ = 2 * #P₂ := by simp [mul_comm]
      have htot : S = ∑ x ∈ P₀, rowSum A₁ x + ∑ x ∈ P₁, rowSum A₁ x + ∑ x ∈ P₂, rowSum A₁ x := by
        dsimp [S]
        rw [← hPpart, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
      rw [htot, h1, h2, h3, zero_add] at hSeq
      exact hSeq
    have hP0pos : 1 ≤ #P₀ := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiP, h0'⟩⟩
    have hP2eq : #P₂ = #P₀ := by omega
    have hdisjP2Q : Disjoint P₂ Q := Finset.disjoint_left.mpr fun x hxP2 hxQ ↦
      Finset.disjoint_left.mp hdisjPQ (Finset.mem_filter.mp hxP2).1 hxQ
    let U := P₂ ∪ Q
    have hUcard : #U = #P₀ + k + 1 := by
      rw [Finset.card_union_of_disjoint hdisjP2Q, hP2eq, hQcard]; omega
    have hU_disj : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
        Disjoint (Finset.univ.filter fun j : Fin (2 * k) ↦ A₁ x j = 1)
                 (Finset.univ.filter fun j : Fin (2 * k) ↦ A₁ y j = 1) := by
      intro x hxU y hyU hxy
      have hleU : #P₀ + 1 ≤ #(U \ {x, y}) + 2 := by
        have hsub : ({x, y} : Finset (Fin (2 * k))) ⊆ U := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hxy, hUcard]
        omega
      have hleU' : #P₀ - 1 ≤ #(U \ {x, y}) := by omega
      obtain ⟨T₀, hT₀sub, hT₀card⟩ := Finset.exists_subset_card_eq hleU'
      let T := insert x (insert y T₀)
      have hxnotT₀ : x ∉ T₀ := fun hx ↦
        (Finset.mem_sdiff.mp (hT₀sub hx)).2 (Finset.mem_insert_self x _)
      have hynotT₀ : y ∉ T₀ := fun hy ↦ (Finset.mem_sdiff.mp (hT₀sub hy)).2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hxnot : x ∉ insert y T₀ := by
        rw [Finset.mem_insert]
        exact not_or.mpr ⟨hxy, hxnotT₀⟩
      have hTcard : #T = #P₀ + 1 := by
        dsimp [T]
        rw [Finset.card_insert_of_notMem hxnot, Finset.card_insert_of_notMem hynotT₀, hT₀card]
        omega
      have hTsubU : T ⊆ U := by
        intro z hz
        dsimp [T] at hz
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | rfl | hz
        · exact hxU
        · exact hyU
        · exact (Finset.mem_sdiff.mp (hT₀sub hz)).1
      have hdisj01T : Disjoint (P₀ ∪ P₁) T := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        have hzU := hTsubU hz2
        rw [Finset.mem_union] at hzU
        rcases hzU with hzP2 | hzQ
        · exact Finset.disjoint_left.mp hdisj012 hz1 hzP2
        · rw [Finset.mem_union] at hz1
          rcases hz1 with hz0 | hz1
          · exact Finset.disjoint_left.mp hdisjPQ (Finset.mem_filter.mp hz0).1 hzQ
          · exact Finset.disjoint_left.mp hdisjPQ (Finset.mem_filter.mp hz1).1 hzQ
      let R := (P₀ ∪ P₁) ∪ T
      have hRcard : #R = k := by
        dsimp [R]
        rw [Finset.card_union_of_disjoint hdisj01T, Finset.card_union_of_disjoint hdisj01, hTcard]
        omega
      have hRsum : ∑ r ∈ R, rowSum A₁ r = k + 1 := by
        dsimp [R]
        rw [Finset.sum_union hdisj01T, Finset.sum_union hdisj01]
        have h1 : ∑ r ∈ P₀, rowSum A₁ r = 0 := Finset.sum_eq_zero fun r hr ↦
          (Finset.mem_filter.mp hr).2
        have h2 : ∑ r ∈ P₁, rowSum A₁ r = #P₁ := by
          calc ∑ r ∈ P₁, rowSum A₁ r = ∑ _r ∈ P₁, 1 := Finset.sum_congr rfl fun r hr ↦
                (Finset.mem_filter.mp hr).2
            _ = #P₁ := by simp
        have h3 : ∑ r ∈ T, rowSum A₁ r = 2 * #T := by
          calc ∑ r ∈ T, rowSum A₁ r = ∑ _r ∈ T, 2 := Finset.sum_congr rfl fun r hr ↦ by
                have hrU := hTsubU hr
                rw [Finset.mem_union] at hrU
                rcases hrU with hrP2 | hrQ
                · exact (Finset.mem_filter.mp hrP2).2
                · exact hQ_eq2 r hrQ
            _ = 2 * #T := by simp [mul_comm]
        rw [h1, h2, h3, hTcard]
        omega
      have hnonnull :=
        (hasNoZeroMinor_iff_card_nonnull_cols (by omega) (by omega) A₁).mp hA₁ R hRcard
      have hnk : 2 * k - k + 1 = k + 1 := by omega
      rw [hnk] at hnonnull
      let supp : Fin (2 * k) → Finset (Fin (2 * k)) := fun r ↦
        Finset.univ.filter fun j ↦ A₁ r j = 1
      have hN_eq : (Finset.univ.filter fun j : Fin (2 * k) ↦ ∃ r ∈ R, A₁ r j ≠ 0) =
          R.biUnion supp := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, supp]
        constructor
        · rintro ⟨r, hrR, hrj⟩
          exact ⟨r, hrR, (h01₁.ne_zero_iff_eq_one r j).mp hrj⟩
        · rintro ⟨r, hrR, hrj⟩
          exact ⟨r, hrR, by simp [hrj]⟩
      rw [hN_eq] at hnonnull
      rw [Finset.disjoint_left]
      intro j hjx hjy
      have hcard_lt : #(R.biUnion supp) < ∑ r ∈ R, #(supp r) := by
        have hmemxy : x ∈ R ∧ y ∈ R :=
          ⟨Finset.mem_union_right _ (Finset.mem_insert_self x _),
           Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self y _))⟩
        have hne_R : R.erase x |>.Nonempty := ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, hmemxy.2⟩⟩
        have hpair_le : #((R.erase x).biUnion supp) ≤ ∑ r ∈ R.erase x, #(supp r) :=
          Finset.card_biUnion_le
        have hsub_u : supp x ∪ (R.erase x).biUnion supp = R.biUnion supp := by
          rw [← Finset.biUnion_insert, Finset.insert_erase hmemxy.1]
        have hinter_ne : (supp x ∩ (R.erase x).biUnion supp).Nonempty := by
          refine ⟨j, Finset.mem_inter.mpr ⟨hjx, Finset.mem_biUnion.mpr ⟨y, ?_, hjy⟩⟩⟩
          exact Finset.mem_erase.mpr ⟨hxy.symm, hmemxy.2⟩
        have hcard_inter : 0 < #(supp x ∩ (R.erase x).biUnion supp) := Finset.card_pos.mpr hinter_ne
        have hucard := Finset.card_union_add_card_inter (supp x) ((R.erase x).biUnion supp)
        rw [hsub_u] at hucard
        have hsum_er := Finset.add_sum_erase R (fun r ↦ #(supp r)) hmemxy.1
        omega
      have hsum_supp : ∑ r ∈ R, #(supp r) = k + 1 := by
        calc ∑ r ∈ R, #(supp r) = ∑ r ∈ R, rowSum A₁ r :=
              Finset.sum_congr rfl fun r _ ↦ (rowSum_eq_card_filter h01₁ r).symm
          _ = k + 1 := hRsum
      omega
    let supp : Fin (2 * k) → Finset (Fin (2 * k)) := fun r ↦
      Finset.univ.filter fun j ↦ A₁ r j = 1
    have hcard_U : #(U.biUnion supp) = ∑ r ∈ U, #(supp r) :=
      Finset.card_biUnion fun x hx y hy hxy ↦ hU_disj x hx y hy hxy
    have hsum_U : ∑ r ∈ U, #(supp r) = 2 * #U := by
      calc ∑ r ∈ U, #(supp r) = ∑ r ∈ U, rowSum A₁ r :=
            Finset.sum_congr rfl fun r _ ↦ (rowSum_eq_card_filter h01₁ r).symm
        _ = ∑ _r ∈ U, 2 := Finset.sum_congr rfl fun r hr ↦ by
            rw [Finset.mem_union] at hr
            rcases hr with hrP2 | hrQ
            · exact (Finset.mem_filter.mp hrP2).2
            · exact hQ_eq2 r hrQ
        _ = 2 * #U := by simp [mul_comm]
    have hle_univ : #(U.biUnion supp) ≤ 2 * k := by
      simpa using Finset.card_le_univ (U.biUnion supp)
    rw [hcard_U, hsum_U, hUcard] at hle_univ
    omega
  have hP_eq1 : ∀ i ∈ P, rowSum A₁ i = 1 := by
    intro i hiP
    have h1 : 1 ≤ rowSum A₁ i := hP_pos i hiP
    by_contra hne1
    have hge2 : 2 ≤ rowSum A₁ i := by omega
    have hsum_gt : k - 1 < S := by
      calc k - 1 = ∑ _x ∈ P, 1 := by simp [hPcard]
        _ < ∑ x ∈ P, rowSum A₁ x :=
          Finset.sum_lt_sum (fun x hx ↦ hP_pos x hx) ⟨i, hiP, by omega⟩
    omega
  have hex_col : ∀ i ∈ P, ∃ c : Fin (2 * k), A₁ i c = 1 ∧
      ∀ j : Fin (2 * k), A₁ i j = 1 → j = c := by
    intro i hiP
    have hcard : #(Finset.univ.filter fun j : Fin (2 * k) ↦ A₁ i j = 1) = 1 := by
      rw [← rowSum_eq_card_filter h01₁ i, hP_eq1 i hiP]
    obtain ⟨c, hset⟩ := Finset.card_eq_one.mp hcard
    refine ⟨c, ?_, ?_⟩
    · have : c ∈ Finset.univ.filter (fun j : Fin (2 * k) ↦ A₁ i j = 1) := by
        rw [hset]; exact Finset.mem_singleton_self c
      exact (Finset.mem_filter.mp this).2
    · intro j hj
      have : j ∈ Finset.univ.filter (fun x : Fin (2 * k) ↦ A₁ i x = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hset, Finset.mem_singleton] at this
      exact this
  have hP_col_disj_and_Q_zero :
      (∀ i₁ ∈ P, ∀ i₂ ∈ P, i₁ ≠ i₂ → ∀ c : Fin (2 * k), A₁ i₁ c = 1 → A₁ i₂ c = 1 → False) ∧
      (∀ i ∈ P, ∀ j ∈ Q, ∀ c : Fin (2 * k), A₁ i c = 1 → A₁ j c = 0) := by
    constructor
    · intro i₁ hi₁ i₂ hi₂ hne c h1 h2
      obtain ⟨j₀, hj₀Q⟩ : ∃ j₀, j₀ ∈ Q := ⟨⟨k - 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      let R := insert j₀ P
      have hj₀notP : j₀ ∉ P := fun h ↦ Finset.disjoint_left.mp hdisjPQ h hj₀Q
      have hRcard : #R = k := by
        rw [Finset.card_insert_of_notMem hj₀notP, hPcard]; omega
      have hnonnull :=
        (hasNoZeroMinor_iff_card_nonnull_cols (by omega) (by omega) A₁).mp hA₁ R hRcard
      have hnk : 2 * k - k + 1 = k + 1 := by omega
      rw [hnk] at hnonnull
      let supp : Fin (2 * k) → Finset (Fin (2 * k)) := fun r ↦
        Finset.univ.filter fun j ↦ A₁ r j = 1
      have hN_eq : (Finset.univ.filter fun j : Fin (2 * k) ↦ ∃ r ∈ R, A₁ r j ≠ 0) =
          R.biUnion supp := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, supp]
        exact ⟨fun ⟨r, hr, hrj⟩ ↦ ⟨r, hr, (h01₁.ne_zero_iff_eq_one r j).mp hrj⟩,
          fun ⟨r, hr, hrj⟩ ↦ ⟨r, hr, by simp [hrj]⟩⟩
      rw [hN_eq] at hnonnull
      have hi₁R : i₁ ∈ R := Finset.mem_insert_of_mem hi₁
      have hi₂R : i₂ ∈ R := Finset.mem_insert_of_mem hi₂
      have hlt : #(R.biUnion supp) < ∑ r ∈ R, #(supp r) := by
        have hsub_u : supp i₁ ∪ (R.erase i₁).biUnion supp = R.biUnion supp := by
          rw [← Finset.biUnion_insert, Finset.insert_erase hi₁R]
        have hinter_ne : (supp i₁ ∩ (R.erase i₁).biUnion supp).Nonempty := by
          refine ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, h1⟩,
            Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_erase.mpr ⟨hne.symm, hi₂R⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ c, h2⟩⟩⟩⟩
        have hcard_inter : 0 < #(supp i₁ ∩ (R.erase i₁).biUnion supp) :=
          Finset.card_pos.mpr hinter_ne
        have hpair_le : #((R.erase i₁).biUnion supp) ≤ ∑ r ∈ R.erase i₁, #(supp r) :=
          Finset.card_biUnion_le
        have hucard := Finset.card_union_add_card_inter (supp i₁) ((R.erase i₁).biUnion supp)
        rw [hsub_u] at hucard
        have hsum_er := Finset.add_sum_erase R (fun r ↦ #(supp r)) hi₁R
        omega
      have hsum_supp : ∑ r ∈ R, #(supp r) = k + 1 := by
        calc ∑ r ∈ R, #(supp r) = ∑ r ∈ R, rowSum A₁ r :=
              Finset.sum_congr rfl fun r _ ↦ (rowSum_eq_card_filter h01₁ r).symm
          _ = rowSum A₁ j₀ + S := Finset.sum_insert hj₀notP
          _ = k + 1 := by rw [hQ_eq2 j₀ hj₀Q, hSeq]; omega
      omega
    · intro i hiP j hjQ c hic
      rcases h01₁ j c with hc0 | hc1
      · exact hc0
      · exfalso
        let R := insert j P
        have hjnotP : j ∉ P := fun h ↦ Finset.disjoint_left.mp hdisjPQ h hjQ
        have hRcard : #R = k := by
          rw [Finset.card_insert_of_notMem hjnotP, hPcard]; omega
        have hnonnull :=
          (hasNoZeroMinor_iff_card_nonnull_cols (by omega) (by omega) A₁).mp hA₁ R hRcard
        have hnk : 2 * k - k + 1 = k + 1 := by omega
        rw [hnk] at hnonnull
        let supp : Fin (2 * k) → Finset (Fin (2 * k)) := fun r ↦
          Finset.univ.filter fun l ↦ A₁ r l = 1
        have hN_eq : (Finset.univ.filter fun l : Fin (2 * k) ↦ ∃ r ∈ R, A₁ r l ≠ 0) =
            R.biUnion supp := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, supp]
          exact ⟨fun ⟨r, hr, hrl⟩ ↦ ⟨r, hr, (h01₁.ne_zero_iff_eq_one r l).mp hrl⟩,
            fun ⟨r, hr, hrl⟩ ↦ ⟨r, hr, by simp [hrl]⟩⟩
        rw [hN_eq] at hnonnull
        have hjR : j ∈ R := Finset.mem_insert_self j P
        have hiR : i ∈ R := Finset.mem_insert_of_mem hiP
        have hne : j ≠ i := fun h ↦ hjnotP (h ▸ hiP)
        have hlt : #(R.biUnion supp) < ∑ r ∈ R, #(supp r) := by
          have hsub_u : supp j ∪ (R.erase j).biUnion supp = R.biUnion supp := by
            rw [← Finset.biUnion_insert, Finset.insert_erase hjR]
          have hinter_ne : (supp j ∩ (R.erase j).biUnion supp).Nonempty := by
            refine ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc1⟩,
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hne.symm, hiR⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ c, hic⟩⟩⟩⟩
          have hcard_inter : 0 < #(supp j ∩ (R.erase j).biUnion supp) :=
            Finset.card_pos.mpr hinter_ne
          have hpair_le : #((R.erase j).biUnion supp) ≤ ∑ r ∈ R.erase j, #(supp r) :=
            Finset.card_biUnion_le
          have hucard := Finset.card_union_add_card_inter (supp j) ((R.erase j).biUnion supp)
          rw [hsub_u] at hucard
          have hsum_er := Finset.add_sum_erase R (fun r ↦ #(supp r)) hjR
          omega
        have hsum_supp : ∑ r ∈ R, #(supp r) = k + 1 := by
          calc ∑ r ∈ R, #(supp r) = ∑ r ∈ R, rowSum A₁ r :=
                Finset.sum_congr rfl fun r _ ↦ (rowSum_eq_card_filter h01₁ r).symm
            _ = rowSum A₁ j + S := Finset.sum_insert hjnotP
            _ = k + 1 := by rw [hQ_eq2 j hjQ, hSeq]; omega
        omega
  let cP : Fin (k - 1) → Fin (2 * k) := fun t ↦
    (hex_col ⟨t.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)).choose
  have hcP_one : ∀ t : Fin (k - 1), A₁ ⟨t.1, by omega⟩ (cP t) = 1 := fun t ↦
    (hex_col ⟨t.1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)).choose_spec.1
  have hcP_inj : Function.Injective cP := by
    intro a b hab
    by_contra hne
    have haP : (⟨a.1, by omega⟩ : Fin (2 * k)) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
    have hbP : (⟨b.1, by omega⟩ : Fin (2 * k)) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
    have hne' : (⟨a.1, by omega⟩ : Fin (2 * k)) ≠ ⟨b.1, by omega⟩ :=
      fun h ↦ hne (Fin.ext (by have hv := Fin.val_eq_of_eq h; exact hv))
    exact hP_col_disj_and_Q_zero.1 _ haP _ hbP hne' (cP a) (hcP_one a) (hab ▸ hcP_one b)
  let CPset : Finset (Fin (2 * k)) := Finset.univ.image cP
  have hCPcard : #CPset = k - 1 := by
    rw [Finset.card_image_of_injective _ hcP_inj, Finset.card_fin]
  have hcomp_card : #(Finset.univ \ CPset) = k + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hCPcard]
    omega
  let cQemb : Fin (k + 1) ↪o Fin (2 * k) :=
    (Finset.univ \ CPset).orderEmbOfFin hcomp_card
  let τ₁_fn : Fin (2 * k) → Fin (2 * k) := fun j ↦
    if hj : j.1 < k - 1 then cP ⟨j.1, hj⟩ else cQemb ⟨j.1 - (k - 1), by omega⟩
  have hτ₁_inj : Function.Injective τ₁_fn := by
    intro a b hab
    dsimp [τ₁_fn] at hab
    by_cases ha : a.1 < k - 1 <;> by_cases hb : b.1 < k - 1
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      have heq := Fin.val_eq_of_eq (hcP_inj hab)
      change a.1 = b.1 at heq
      exact Fin.ext heq
    · rw [dite_eq_left ha, dite_eq_right hb] at hab
      exfalso
      have hmem1 : cP ⟨a.1, ha⟩ ∈ CPset := Finset.mem_image_of_mem cP (Finset.mem_univ _)
      have hmem2 : cQemb ⟨b.1 - (k - 1), by omega⟩ ∈ Finset.univ \ CPset :=
        Finset.orderEmbOfFin_mem _ hcomp_card _
      rw [← hab] at hmem2
      exact (Finset.mem_sdiff.mp hmem2).2 hmem1
    · rw [dite_eq_right ha, dite_eq_left hb] at hab
      exfalso
      have hmem1 : cP ⟨b.1, hb⟩ ∈ CPset := Finset.mem_image_of_mem cP (Finset.mem_univ _)
      have hmem2 : cQemb ⟨a.1 - (k - 1), by omega⟩ ∈ Finset.univ \ CPset :=
        Finset.orderEmbOfFin_mem _ hcomp_card _
      rw [hab] at hmem2
      exact (Finset.mem_sdiff.mp hmem2).2 hmem1
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have heq := Fin.val_eq_of_eq (cQemb.injective hab)
      change a.1 - (k - 1) = b.1 - (k - 1) at heq
      exact Fin.ext (by omega)
  let τ₁ : Equiv.Perm (Fin (2 * k)) :=
    Equiv.ofBijective τ₁_fn (Finite.injective_iff_bijective.mp hτ₁_inj)
  let A₂ := A₁.submatrix (Equiv.refl (Fin (2 * k))) τ₁
  have h01₂ : IsZeroOneMatrix A₂ := h01₁.submatrix (Equiv.refl _) τ₁
  have hA₂ : HasNoZeroMinor k A₂ :=
    (hasNoZeroMinor_submatrix_perm_iff A₁ (Equiv.refl _) τ₁).mpr hA₁
  have htop : ∀ i j : Fin (2 * k), i.1 < k - 1 → A₂ i j = if i.1 = j.1 then 1 else 0 := by
    intro i j hi
    have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    by_cases hij : i.1 = j.1
    · rw [ite_eq_left hij]
      change A₁ i (τ₁_fn j) = 1
      have hj : j.1 < k - 1 := by omega
      dsimp [τ₁_fn]
      rw [dite_eq_left hj]
      have hieq : (⟨j.1, hj⟩ : Fin (k - 1)) = ⟨i.1, hi⟩ := Fin.ext hij.symm
      rw [hieq]
      exact hcP_one ⟨i.1, hi⟩
    · rw [ite_eq_right hij]
      change A₁ i (τ₁_fn j) = 0
      rcases h01₁ i (τ₁_fn j) with h0 | h1
      · exact h0
      · exfalso
        have hun := (hex_col i hiP).choose_spec.2 (τ₁_fn j) h1
        have hcieq : (hex_col i hiP).choose = cP ⟨i.1, hi⟩ := rfl
        rw [hcieq] at hun
        have hmem_i : cP ⟨i.1, hi⟩ ∈ CPset := Finset.mem_image_of_mem cP (Finset.mem_univ _)
        dsimp [τ₁_fn] at hun
        by_cases hj : j.1 < k - 1
        · rw [dite_eq_left hj] at hun
          have heq := Fin.val_eq_of_eq (hcP_inj hun)
          change j.1 = i.1 at heq
          omega
        · rw [dite_eq_right hj] at hun
          have hmem2 : cQemb ⟨j.1 - (k - 1), by omega⟩ ∈ Finset.univ \ CPset :=
            Finset.orderEmbOfFin_mem _ hcomp_card _
          rw [hun] at hmem2
          exact (Finset.mem_sdiff.mp hmem2).2 hmem_i
  have hbot_left : ∀ i j : Fin (2 * k), ¬ i.1 < k - 1 → j.1 < k - 1 → A₂ i j = 0 := by
    intro i j hi hj
    change A₁ i (τ₁_fn j) = 0
    dsimp [τ₁_fn]
    rw [dite_eq_left hj]
    have hjP : (⟨j.1, by omega⟩ : Fin (2 * k)) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hiQ : i ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    exact hP_col_disj_and_Q_zero.2 _ hjP i hiQ (cP ⟨j.1, hj⟩) (hcP_one ⟨j.1, hj⟩)
  let C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ := Matrix.of fun u v ↦
    A₂ ⟨k - 1 + u.1, by omega⟩ ⟨k - 1 + v.1, by omega⟩
  have hC01 : IsZeroOneMatrix C := fun u v ↦ h01₂ _ _
  have hCrow : ∀ u : Fin (k + 1), rowSum C u = 2 := by
    intro u
    let iu : Fin (2 * k) := ⟨k - 1 + u.1, by omega⟩
    have hQiu : iu ∈ Q := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by change k - 1 ≤ k - 1 + u.1; omega⟩
    have hrow_iu : rowSum A₂ iu = 2 := by
      have : rowSum A₂ iu = rowSum A₁ iu := rowSum_submatrix_perm A₁ (Equiv.refl _) τ₁ iu
      rw [this, hQ_eq2 iu hQiu]
    rw [← hrow_iu, rowSum_def, rowSum_def]
    let e : Fin (2 * k) ≃ Fin (k - 1) ⊕ Fin (k + 1) :=
      { toFun := fun x ↦ if h : x.1 < k - 1 then Sum.inl ⟨x.1, h⟩
          else Sum.inr ⟨x.1 - (k - 1), by omega⟩
        invFun := fun s ↦ match s with
          | Sum.inl t => ⟨t.1, by omega⟩
          | Sum.inr v => ⟨k - 1 + v.1, by omega⟩
        left_inv := fun x ↦ by
          dsimp; split_ifs with h <;> ext <;> simp; omega
        right_inv := fun s ↦ by
          rcases s with t | v
          · dsimp; rw [dite_eq_left_iff.mpr (fun h ↦ absurd t.2 h)]
          · dsimp; rw [dite_eq_right (by omega)]; congr 1; ext; simp }
    rw [← Equiv.sum_comp e.symm (fun x ↦ A₂ iu x), Fintype.sum_sum_type]
    have hl : (∑ t : Fin (k - 1), A₂ iu (e.symm (Sum.inl t))) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      exact hbot_left iu (e.symm (Sum.inl t)) (by change ¬ (k - 1 + u.1 < k - 1); omega) t.2
    rw [hl, zero_add]
    rfl
  have hCspan : ∀ R' : Finset (Fin (k + 1)), 1 ≤ #R' → #R' ≤ k →
      #R' + 1 ≤ #(Finset.univ.filter fun v : Fin (k + 1) ↦ ∃ u ∈ R', C u v = 1) := by
    intro R' hR'pos hR'le
    let liftR : Fin (k + 1) → Fin (2 * k) := fun u ↦ ⟨k - 1 + u.1, by omega⟩
    have hlift_inj : Function.Injective liftR := fun a b hab ↦
      Fin.ext (by have := Fin.val_eq_of_eq hab; dsimp [liftR] at this; omega)
    let R₂ : Finset (Fin (2 * k)) := R'.image liftR
    have hR₂card : #R₂ = #R' := Finset.card_image_of_injective R' hlift_inj
    have hrem : k - #R' ≤ k - 1 := by omega
    let R₁ : Finset (Fin (2 * k)) :=
      (Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k - #R')
    have hR₁card : #R₁ = k - #R' := by
      have hbij : R₁.image Fin.val = Finset.range (k - #R') := by
        ext y
        simp only [R₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨i, hi, hy⟩ ↦ hy ▸ hi, fun hy ↦ ⟨⟨y, by omega⟩, hy, rfl⟩⟩
      rw [← Finset.card_image_of_injective R₁ Fin.val_injective, hbij, Finset.card_range]
    have hdisjR : Disjoint R₁ R₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      rw [Finset.mem_image] at hx2
      obtain ⟨u, _, rfl⟩ := hx2
      dsimp [liftR] at h1
      omega
    let R := R₁ ∪ R₂
    have hRcard : #R = k := by
      rw [Finset.card_union_of_disjoint hdisjR, hR₁card, hR₂card]; omega
    have hnonnull :=
      (hasNoZeroMinor_iff_card_nonnull_cols (by omega) (by omega) A₂).mp hA₂ R hRcard
    have hnk : 2 * k - k + 1 = k + 1 := by omega
    rw [hnk] at hnonnull
    let N := Finset.univ.filter (fun j : Fin (2 * k) ↦ ∃ i ∈ R, A₂ i j ≠ 0)
    let N₂ := (Finset.univ.filter fun v : Fin (k + 1) ↦ ∃ u ∈ R', C u v = 1).image liftR
    have hN_sub : N ⊆ R₁ ∪ N₂ := by
      intro j hjN
      rw [Finset.mem_filter] at hjN
      obtain ⟨_, i, hiR, hij⟩ := hjN
      rw [Finset.mem_union] at hiR
      rcases hiR with hi1 | hi2
      · have hlt : i.1 < k - 1 := by
          have := (Finset.mem_filter.mp hi1).2; omega
        rw [htop i j hlt] at hij
        split_ifs at hij with heq
        · exact Finset.mem_union_left _ (by
            have : i.1 < k - #R' := (Finset.mem_filter.mp hi1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
        · exact absurd rfl hij
      · rw [Finset.mem_image] at hi2
        obtain ⟨u, huR', rfl⟩ := hi2
        by_cases hjlt : j.1 < k - 1
        · exfalso
          exact hij (hbot_left (liftR u) j (by dsimp [liftR]; omega) hjlt)
        · refine Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨j.1 - (k - 1), by omega⟩, ?_, ?_⟩)
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huR', ?_⟩
            have h1 := IsZeroOneMatrix.ne_zero_iff_eq_one h01₂ (liftR u) j |>.mp hij
            dsimp [C]
            convert h1 using 2
            ext; simp; omega
          · ext; dsimp [liftR]; omega
    have hN₂card : #N₂ = #(Finset.univ.filter fun v : Fin (k + 1) ↦ ∃ u ∈ R', C u v = 1) :=
      Finset.card_image_of_injective _ hlift_inj
    have hle := hnonnull.trans (Finset.card_le_card hN_sub)
    have hle2 := hle.trans (Finset.card_union_le R₁ N₂)
    rw [hR₁card, hN₂card] at hle2
    omega
  have hCcol : ∀ v : Fin (k + 1), colSum C v = 2 := by
    have hcol_ge2 : ∀ v : Fin (k + 1), 2 ≤ colSum C v := by
      intro v
      by_contra! hlt
      let R' := Finset.univ.filter fun u : Fin (k + 1) ↦ C u v = 1
      have hR'le1 : #R' ≤ 1 := by
        rw [← colSum_eq_card_filter hC01 v]; omega
      let S' := Finset.univ \ R'
      have hS'ge : k ≤ #S' := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]; omega
      obtain ⟨R₀, hR₀sub, hR₀card⟩ := Finset.exists_subset_card_eq hS'ge
      have hsp := hCspan R₀ (by omega) (by omega)
      have hsub : (Finset.univ.filter fun w : Fin (k + 1) ↦ ∃ u ∈ R₀, C u w = 1) ⊆
          Finset.univ.erase v := by
        intro w hw
        rw [Finset.mem_filter] at hw
        obtain ⟨_, u, huR₀, huw⟩ := hw
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
        rintro rfl
        have huS' : u ∈ S' := hR₀sub huR₀
        have huR' : u ∈ R' := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw⟩
        exact (Finset.mem_sdiff.mp huS').2 huR'
      have hcard_er : #(Finset.univ.erase v : Finset (Fin (k + 1))) = k := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]; omega
      have hle := hsp.trans (Finset.card_le_card hsub)
      omega
    have hCsum : ∑ v : Fin (k + 1), colSum C v = 2 * (k + 1) := by
      calc ∑ v : Fin (k + 1), colSum C v = onesCount C := (onesCount_eq_sum_colSum hC01).symm
        _ = ∑ u : Fin (k + 1), rowSum C u := onesCount_eq_sum_rowSum hC01
        _ = ∑ _u : Fin (k + 1), 2 := Finset.sum_congr rfl fun u _ ↦ hCrow u
        _ = 2 * (k + 1) := by simp [mul_comm]
    intro v
    by_contra hne2
    have hgt : 2 < colSum C v := by have := hcol_ge2 v; omega
    have hsum_gt : 2 * (k + 1) < ∑ w : Fin (k + 1), colSum C w := by
      calc 2 * (k + 1) = ∑ _w : Fin (k + 1), 2 := by simp [mul_comm]
        _ < ∑ w : Fin (k + 1), colSum C w :=
          Finset.sum_lt_sum (fun w _ ↦ hcol_ge2 w) ⟨v, Finset.mem_univ v, hgt⟩
    omega
  obtain ⟨σC, τC, hCeq⟩ := rowColEquiv_evenMidBlock hk hC01 hCrow hCcol hCspan
  let σ₂_fn : Fin (2 * k) → Fin (2 * k) := fun i ↦
    if hi : i.1 < k - 1 then i else ⟨k - 1 + (σC ⟨i.1 - (k - 1), by omega⟩).1, by
      have := (σC ⟨i.1 - (k - 1), by omega⟩).2; omega⟩
  let τ₂_fn : Fin (2 * k) → Fin (2 * k) := fun j ↦
    if hj : j.1 < k - 1 then j else ⟨k - 1 + (τC ⟨j.1 - (k - 1), by omega⟩).1, by
      have := (τC ⟨j.1 - (k - 1), by omega⟩).2; omega⟩
  have hσ₂_inj : Function.Injective σ₂_fn := by
    intro a b hab
    dsimp [σ₂_fn] at hab
    by_cases ha : a.1 < k - 1 <;> by_cases hb : b.1 < k - 1
    · rw [dite_eq_left ha, dite_eq_left hb] at hab; exact hab
    · rw [dite_eq_left ha, dite_eq_right hb] at hab
      exfalso; have := Fin.val_eq_of_eq hab; dsimp at this; omega
    · rw [dite_eq_right ha, dite_eq_left hb] at hab
      exfalso; have := Fin.val_eq_of_eq hab; dsimp at this; omega
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have h1 : (σC ⟨a.1 - (k - 1), by omega⟩).1 = (σC ⟨b.1 - (k - 1), by omega⟩).1 := by
        have := Fin.val_eq_of_eq hab; dsimp at this; omega
      have h2 := σC.injective (Fin.ext h1)
      have h3 := Fin.val_eq_of_eq h2
      change a.1 - (k - 1) = b.1 - (k - 1) at h3
      exact Fin.ext (by omega)
  have hτ₂_inj : Function.Injective τ₂_fn := by
    intro a b hab
    dsimp [τ₂_fn] at hab
    by_cases ha : a.1 < k - 1 <;> by_cases hb : b.1 < k - 1
    · rw [dite_eq_left ha, dite_eq_left hb] at hab; exact hab
    · rw [dite_eq_left ha, dite_eq_right hb] at hab
      exfalso; have := Fin.val_eq_of_eq hab; dsimp at this; omega
    · rw [dite_eq_right ha, dite_eq_left hb] at hab
      exfalso; have := Fin.val_eq_of_eq hab; dsimp at this; omega
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have h1 : (τC ⟨a.1 - (k - 1), by omega⟩).1 = (τC ⟨b.1 - (k - 1), by omega⟩).1 := by
        have := Fin.val_eq_of_eq hab; dsimp at this; omega
      have h2 := τC.injective (Fin.ext h1)
      have h3 := Fin.val_eq_of_eq h2
      change a.1 - (k - 1) = b.1 - (k - 1) at h3
      exact Fin.ext (by omega)
  let σ₂ : Equiv.Perm (Fin (2 * k)) :=
    Equiv.ofBijective σ₂_fn (Finite.injective_iff_bijective.mp hσ₂_inj)
  let τ₂ : Equiv.Perm (Fin (2 * k)) :=
    Equiv.ofBijective τ₂_fn (Finite.injective_iff_bijective.mp hτ₂_inj)
  have hA₂_eq : RowColEquiv A₂ (evenMidMatrix k) := by
    refine ⟨σ₂, τ₂, ?_⟩
    ext i j
    change evenMidMatrix k i j = A₂ (σ₂ i) (τ₂ j)
    have hσ₂ : σ₂ i = σ₂_fn i := rfl
    have hτ₂ : τ₂ j = τ₂_fn j := rfl
    rw [hσ₂, hτ₂]
    by_cases hi : i.1 < k - 1
    · rw [evenMidMatrix_apply_top_left hi]
      dsimp [σ₂_fn, τ₂_fn]
      rw [dite_eq_left hi]
      by_cases hj : j.1 < k - 1
      · rw [dite_eq_left hj, htop i j hi]
      · rw [dite_eq_right hj, htop i _ hi]
        have h1 : i.1 ≠ (k - 1 + (τC ⟨j.1 - (k - 1), by omega⟩).1) := by omega
        have h2 : i.1 ≠ j.1 := by omega
        change (if i.1 = j.1 then 1 else 0) =
          if i.1 = k - 1 + (τC ⟨j.1 - (k - 1), by omega⟩).1 then 1 else 0
        rw [ite_eq_right h2, ite_eq_right h1]
    · by_cases hj : j.1 < k - 1
      · rw [evenMidMatrix_apply_bot_left hi hj]
        dsimp [σ₂_fn, τ₂_fn]
        rw [dite_eq_right hi, dite_eq_left hj]
        exact (hbot_left _ j (by dsimp; omega) hj).symm
      · rw [evenMidMatrix_apply_bot_right (by omega) hi hj]
        dsimp [σ₂_fn, τ₂_fn]
        have h3 : i.1 - (k - 1) < k + 1 ∧ j.1 - (k - 1) < k + 1 := by
          have := i.2; have := j.2; omega
        rw [dite_eq_right hi, dite_eq_right hj]
        have hce : evenMidBlock k ⟨i.1 - (k - 1), h3.1⟩ ⟨j.1 - (k - 1), h3.2⟩ =
            C (σC ⟨i.1 - (k - 1), h3.1⟩) (τC ⟨j.1 - (k - 1), h3.2⟩) :=
          congrFun (congrFun hCeq _) _
        rw [hce]
        rfl
  exact (RowColEquiv.trans ⟨σ₀, Equiv.refl _, rfl⟩
    (RowColEquiv.trans ⟨Equiv.refl _, τ₁, rfl⟩ hA₂_eq))

end EvenMiddleUniqueness

end Papers.arxiv_2011_15010
