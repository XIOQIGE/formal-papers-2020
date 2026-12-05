module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robi Bhattacharjee, Michal Moshkovitz,
   "No-substitution k-means Clustering with Adversarial Order", arXiv:2012.14512,
   https://arxiv.org/abs/2012.14512. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14512.AlphaKSeq
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Literal Constant in Lemma `lem:seq_requirement`

This module constructs an explicit counterexample (`counterexample_lem_seq_requirement`) in
`EuclideanSpace ℝ (Fin 3)` with `n = 99`, `k = 4`, `α = 1` showing that the literal factor
`(1 / 2) * √(n * α)` in Lemma `lem:seq_requirement` (`main.tex:629-639`) does not suffice in
dimensions `d ≥ 2`: a `((1 / 2) * √(99 * 1), 4)`-sequence exists on which a globally valid
`1`-approximation online no-substitution streaming algorithm selects only `0.9 * 98 < 0.9 * 99`
centers in expectation. (By Jung's theorem, an equilateral triangle of diameter `D` has
circumradius `D / √3 > D / 2` and 1-means cost up to `(|S| / 3) * D ^ 2` rather than
`(|S| / 4) * D ^ 2`.)

See `Papers.arxiv_2012_14512.LowerBounds` for both the repaired general-dimension statement
(`streaming_expected_centers_ge`, factor `√(n * α / 2)`) and the exact 1D statement
(`streaming_expected_centers_ge_dim_one`, literal factor `(1 / 2) * √(n * α)`).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2012_14512

section CounterexampleSeqReq

private noncomputable def pt3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private theorem dist_sq_pt3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    dist (pt3 a₁ b₁ c₁) (pt3 a₂ b₂ c₂) ^ 2 =
      (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + (c₁ - c₂) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [pt3, Real.dist_eq]

/-- The 99-point sequence in `ℝ³` witnessing the failure of the literal `(1/2)√(nα)` constant in
Lemma `lem:seq_requirement`: 32 points each within `10⁻⁸` of the standard basis triangle
`(1,0,0), (0,1,0), (0,0,1)`, two far outliers `(100,0,0)` and `(10000,0,0)`, and final point
`(22/5, 22/5, 22/5)`. -/
private noncomputable def ceSeq : Fin 99 → EuclideanSpace ℝ (Fin 3) := fun j ↦
  let v := j.val
  if v < 96 then
    let r : ℝ := if v < 3 then 0 else (1 / 100 : ℝ) ^ (99 - v)
    if v % 3 = 0 then pt3 (1 + r) 0 0
    else if v % 3 = 1 then pt3 r 1 0
    else pt3 r 0 1
  else if v = 96 then pt3 100 0 0
  else if v = 97 then pt3 10000 0 0
  else pt3 (22 / 5) (22 / 5) (22 / 5)

private theorem ceSeq_val_96 {j : Fin 99} (hj : j.val = 96) : ceSeq j = pt3 100 0 0 := by
  simp [ceSeq, hj]

private theorem ceSeq_val_97 {j : Fin 99} (hj : j.val = 97) : ceSeq j = pt3 10000 0 0 := by
  simp [ceSeq, hj]

private theorem ceSeq_val_98 {j : Fin 99} (hj : j.val = 98) :
    ceSeq j = pt3 (22 / 5) (22 / 5) (22 / 5) := by
  simp [ceSeq, hj]

private theorem ceSeq_r_nonneg (v : ℕ) :
    0 ≤ (if v < 3 then (0 : ℝ) else (1 / 100 : ℝ) ^ (99 - v)) := by
  split_ifs <;> positivity

private theorem ceSeq_r_le (v : ℕ) (hv : v < 96) :
    (if v < 3 then (0 : ℝ) else (1 / 100 : ℝ) ^ (99 - v)) ≤ (1 / 100 : ℝ) ^ 4 := by
  split_ifs with h3
  · positivity
  · exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)

private theorem ceSeq_dist_sq_diff_class {i j : Fin 99} (hi : i.val < 96) (hj : j.val < 96)
    (hne : i.val % 3 ≠ j.val % 3) :
    (19 / 10 : ℝ) ≤ dist (ceSeq i) (ceSeq j) ^ 2 ∧
      dist (ceSeq i) (ceSeq j) ^ 2 ≤ (201 / 100 : ℝ) := by
  set ri : ℝ := if i.val < 3 then 0 else (1 / 100 : ℝ) ^ (99 - i.val)
  set rj : ℝ := if j.val < 3 then 0 else (1 / 100 : ℝ) ^ (99 - j.val)
  have hri0 : 0 ≤ ri := ceSeq_r_nonneg i.val
  have hrj0 : 0 ≤ rj := ceSeq_r_nonneg j.val
  have hri1 : ri ≤ (1 / 100 : ℝ) ^ 4 := ceSeq_r_le i.val hi
  have hrj1 : rj ≤ (1 / 100 : ℝ) ^ 4 := ceSeq_r_le j.val hj
  have hmod_i : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  have hmod_j : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
  rcases hmod_i with hi0 | hi1 | hi2 <;> rcases hmod_j with hj0 | hj1 | hj2
  · exact absurd (hi0.trans hj0.symm) hne
  · simp only [ceSeq, hi, hj, hi0, hj1, ↓reduceIte, Nat.one_ne_zero, dist_sq_pt3]
    constructor <;> nlinarith
  · simp only [ceSeq, hi, hj, hi0, hj2, ↓reduceIte, Nat.reduceEqDiff, dist_sq_pt3]
    constructor <;> nlinarith
  · simp only [ceSeq, hi, hj, hi1, hj0, ↓reduceIte, Nat.one_ne_zero, dist_sq_pt3]
    constructor <;> nlinarith
  · exact absurd (hi1.trans hj1.symm) hne
  · simp only [ceSeq, hi, hj, hi1, hj2, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, dist_sq_pt3]
    constructor <;> nlinarith
  · simp only [ceSeq, hi, hj, hi2, hj0, ↓reduceIte, Nat.reduceEqDiff, dist_sq_pt3]
    constructor <;> nlinarith
  · simp only [ceSeq, hi, hj, hi2, hj1, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff, dist_sq_pt3]
    constructor <;> nlinarith
  · exact absurd (hi2.trans hj2.symm) hne

private theorem ceSeq_dist_sq_same_class {i j : Fin 99} (hi : i.val < 96) (hj : j.val < 96)
    (heq : i.val % 3 = j.val % 3) :
    dist (ceSeq i) (ceSeq j) ^ 2 =
      ((if i.val < 3 then (0 : ℝ) else (1 / 100 : ℝ) ^ (99 - i.val)) -
        (if j.val < 3 then (0 : ℝ) else (1 / 100 : ℝ) ^ (99 - j.val))) ^ 2 := by
  have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hj0 : j.val % 3 = 0 := heq.symm.trans h0
    simp only [ceSeq, hi, hj, h0, hj0, ↓reduceIte, dist_sq_pt3]
    ring
  · have hj1 : j.val % 3 = 1 := heq.symm.trans h1
    simp only [ceSeq, hi, hj, h1, hj1, ↓reduceIte, Nat.one_ne_zero, dist_sq_pt3]
    ring
  · have hj2 : j.val % 3 = 2 := heq.symm.trans h2
    simp only [ceSeq, hi, hj, h2, hj2, ↓reduceIte, Nat.reduceEqDiff, dist_sq_pt3]
    ring

private theorem ceSeq_dist_sq_pt3_cases {i : Fin 99} (hi : i.val < 96) (a b c : ℝ) :
    ∃ ri : ℝ, 0 ≤ ri ∧ ri ≤ (1 / 100 : ℝ) ^ 4 ∧
      (dist (ceSeq i) (pt3 a b c) ^ 2 = (1 + ri - a) ^ 2 + (0 - b) ^ 2 + (0 - c) ^ 2 ∨
       dist (ceSeq i) (pt3 a b c) ^ 2 = (ri - a) ^ 2 + (1 - b) ^ 2 + (0 - c) ^ 2 ∨
       dist (ceSeq i) (pt3 a b c) ^ 2 = (ri - a) ^ 2 + (0 - b) ^ 2 + (1 - c) ^ 2) := by
  refine ⟨if i.val < 3 then 0 else (1 / 100 : ℝ) ^ (99 - i.val),
    ceSeq_r_nonneg i.val, ceSeq_r_le i.val hi, ?_⟩
  have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · left; simp only [ceSeq, hi, h0, ↓reduceIte, dist_sq_pt3]
  · right; left; simp only [ceSeq, hi, h1, ↓reduceIte, Nat.one_ne_zero, dist_sq_pt3]
  · right; right; simp only [ceSeq, hi, h2, ↓reduceIte, Nat.reduceEqDiff, dist_sq_pt3]

private theorem ceSeq_dist_sq_96 {i : Fin 99} (hi : i.val < 96) :
    (90 : ℝ) ^ 2 ≤ dist (ceSeq i) (pt3 100 0 0) ^ 2 := by
  obtain ⟨ri, hri0, hri1, h | h | h⟩ := ceSeq_dist_sq_pt3_cases hi 100 0 0 <;> nlinarith

private theorem ceSeq_dist_sq_97 {i : Fin 99} (hi : i.val < 96) :
    (9000 : ℝ) ^ 2 ≤ dist (ceSeq i) (pt3 10000 0 0) ^ 2 := by
  obtain ⟨ri, hri0, hri1, h | h | h⟩ := ceSeq_dist_sq_pt3_cases hi 10000 0 0 <;> nlinarith

private theorem ceSeq_dist_sq_last {i : Fin 99} (hi : i.val < 96) :
    (502 / 10 : ℝ) ≤ dist (ceSeq i) (ceSeq ⟨98, by omega⟩) ^ 2 := by
  rw [ceSeq_val_98 (j := ⟨98, by omega⟩) rfl]
  obtain ⟨ri, hri0, hri1, h | h | h⟩ := ceSeq_dist_sq_pt3_cases hi (22 / 5) (22 / 5) (22 / 5) <;>
    nlinarith

private theorem ceSeq_isAlphaKSeq :
    IsAlphaKSeq ((1 / 2 : ℝ) * Real.sqrt ((99 : ℝ) * 1)) 4 ceSeq := by
  classical
  rw [isAlphaKSeq_iff]
  have hβ_lt5 : (1 / 2 : ℝ) * Real.sqrt ((99 : ℝ) * 1) < 5 := by
    have h1 : Real.sqrt ((99 : ℝ) * 1) < 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2 : (1 / 2 : ℝ) * Real.sqrt ((99 : ℝ) * 1) < (1 / 2 : ℝ) * 10 :=
      mul_lt_mul_of_pos_left h1 (by norm_num)
    exact lt_of_lt_of_eq h2 (by norm_num)
  have hβ_nonneg : 0 ≤ (1 / 2 : ℝ) * Real.sqrt ((99 : ℝ) * 1) := by positivity
  intro j hj i hij
  by_cases hj3 : j.val < 4
  · -- First 4 points (`j ≤ 3`): `seqPrefix ceSeq j` has `≤ 3 = 4 - 1` points, so `ellDiam 3 = 0`.
    have hcard : (seqPrefix ceSeq j).card ≤ 4 - 1 := (card_seqPrefix_le ceSeq j).trans (by omega)
    rw [ellDiam_eq_zero_of_card_le hcard, mul_zero]
    have hi96 : i.val < 96 := by omega
    have hj96 : j.val < 96 := by omega
    by_cases hmod : i.val % 3 = j.val % 3
    · have hsq := ceSeq_dist_sq_same_class hi96 hj96 hmod
      have hi3 : i.val < 3 := by omega
      have hj3' : ¬ j.val < 3 := by omega
      simp only [hi3, hj3', ↓reduceIte, zero_sub, neg_sq] at hsq
      have hpos_sq : 0 < dist (ceSeq i) (ceSeq j) ^ 2 := by rw [hsq]; positivity
      by_contra hle
      have hd0 : dist (ceSeq i) (ceSeq j) = 0 := le_antisymm (not_lt.1 hle) dist_nonneg
      rw [hd0] at hpos_sq
      norm_num at hpos_sq
    · have hsq := (ceSeq_dist_sq_diff_class hi96 hj96 hmod).1
      by_contra hle
      have hd0 : dist (ceSeq i) (ceSeq j) = 0 := le_antisymm (not_lt.1 hle) dist_nonneg
      rw [hd0] at hsq
      norm_num at hsq
  · by_cases hj96 : j.val < 96
    · -- `4 ≤ j < 96`: `ellDiam 3 ≤ (1/100)^(99 - (j - 1))`, `dist ≥ 99 * rprev > 5 * ellDiam`.
      set rprev : ℝ := (1 / 100 : ℝ) ^ (99 - (j.val - 1))
      have hrprev_pos : 0 < rprev := by positivity
      have hdiam_le : ellDiam 3 (seqPrefix ceSeq j) ≤ rprev := by
        let cov (c : Fin 3) : Finset (EuclideanSpace ℝ (Fin 3)) :=
          (Finset.univ.filter fun a : Fin 99 ↦ a.val < j.val ∧ a.val % 3 = c.val).image ceSeq
        refine ellDiam_le_of_cover hrprev_pos.le cov ?_ ?_
        · intro y hy
          rw [mem_seqPrefix_iff] at hy
          rcases hy with ⟨a, ha, rfl⟩
          exact ⟨⟨a.val % 3, Nat.mod_lt _ (by omega)⟩,
            Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, rfl⟩, rfl⟩⟩
        · intro c
          apply Metric.diam_le_of_forall_dist_le hrprev_pos.le
          intro u hu v hv
          rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.1 (Finset.mem_coe.1 hv) with ⟨b, hb, rfl⟩
          have ha' := (Finset.mem_filter.1 ha).2
          have hb' := (Finset.mem_filter.1 hb).2
          have hsq := ceSeq_dist_sq_same_class (by omega) (by omega) (ha'.2.trans hb'.2.symm)
          have hra : (if a.val < 3 then (0 : ℝ) else (1 / 100 : ℝ) ^ (99 - a.val)) ≤ rprev := by
            split_ifs with h3
            · exact hrprev_pos.le
            · exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          have hrb : (if b.val < 3 then (0 : ℝ) else (1 / 100 : ℝ) ^ (99 - b.val)) ≤ rprev := by
            split_ifs with h3
            · exact hrprev_pos.le
            · exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          have hra0 := ceSeq_r_nonneg a.val
          have hrb0 := ceSeq_r_nonneg b.val
          have hsq_le : dist (ceSeq a) (ceSeq b) ^ 2 ≤ rprev ^ 2 := by rw [hsq]; nlinarith
          nlinarith [dist_nonneg (x := ceSeq a) (y := ceSeq b)]
      have hdist_ge : 5 * rprev < dist (ceSeq i) (ceSeq j) := by
        by_cases hmod : i.val % 3 = j.val % 3
        · have hsq := ceSeq_dist_sq_same_class (by omega) hj96 hmod
          have hj3' : ¬ j.val < 3 := by omega
          simp only [hj3', ↓reduceIte] at hsq
          have hri_le : (if i.val < 3 then (0 : ℝ) else (1 / 100 : ℝ) ^ (99 - i.val)) ≤ rprev := by
            split_ifs with h3
            · exact hrprev_pos.le
            · exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          have hrj_eq : (1 / 100 : ℝ) ^ (99 - j.val) = 100 * rprev := by
            have hexp : 99 - (j.val - 1) = (99 - j.val) + 1 := by omega
            simp only [rprev, hexp, pow_succ]
            ring
          have hdiff : 99 * rprev ≤ (1 / 100 : ℝ) ^ (99 - j.val) -
              (if i.val < 3 then (0 : ℝ) else (1 / 100 : ℝ) ^ (99 - i.val)) := by linarith
          have hsq_ge : (99 * rprev) ^ 2 ≤ dist (ceSeq i) (ceSeq j) ^ 2 := by rw [hsq]; nlinarith
          nlinarith [dist_nonneg (x := ceSeq i) (y := ceSeq j)]
        · have hsq := (ceSeq_dist_sq_diff_class (by omega) hj96 hmod).1
          have hrprev_tiny : rprev ≤ (1 / 100 : ℝ) ^ 4 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          have h5sq : (5 * rprev) ^ 2 < 19 / 10 := by nlinarith
          nlinarith [dist_nonneg (x := ceSeq i) (y := ceSeq j)]
      calc (1 / 2 : ℝ) * Real.sqrt ((99 : ℝ) * 1) * ellDiam 3 (seqPrefix ceSeq j)
          ≤ 5 * ellDiam 3 (seqPrefix ceSeq j) :=
            mul_le_mul_of_nonneg_right hβ_lt5.le (ellDiam_nonneg _ _)
        _ ≤ 5 * rprev := by linarith
        _ < dist (ceSeq i) (ceSeq j) := hdist_ge
    · by_cases hj96_eq : j.val = 96
      · -- `j = 96`: `ellDiam 3 (seqPrefix ceSeq 96) ≤ (1/100)^4`, `dist ≥ 90`.
        have hdiam_le : ellDiam 3 (seqPrefix ceSeq j) ≤ (1 / 100 : ℝ) ^ 4 := by
          let cov (c : Fin 3) : Finset (EuclideanSpace ℝ (Fin 3)) :=
            (Finset.univ.filter fun a : Fin 99 ↦ a.val < 96 ∧ a.val % 3 = c.val).image ceSeq
          refine ellDiam_le_of_cover (by positivity) cov ?_ ?_
          · intro y hy
            rw [mem_seqPrefix_iff] at hy
            rcases hy with ⟨a, ha, rfl⟩
            exact ⟨⟨a.val % 3, Nat.mod_lt _ (by omega)⟩,
              Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, rfl⟩, rfl⟩⟩
          · intro c
            apply Metric.diam_le_of_forall_dist_le (by positivity)
            intro u hu v hv
            rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.1 (Finset.mem_coe.1 hv) with ⟨b, hb, rfl⟩
            have ha' := (Finset.mem_filter.1 ha).2
            have hb' := (Finset.mem_filter.1 hb).2
            have hsq := ceSeq_dist_sq_same_class ha'.1 hb'.1 (ha'.2.trans hb'.2.symm)
            have hra0 := ceSeq_r_nonneg a.val
            have hrb0 := ceSeq_r_nonneg b.val
            have hra1 := ceSeq_r_le a.val ha'.1
            have hrb1 := ceSeq_r_le b.val hb'.1
            have hsq_le : dist (ceSeq a) (ceSeq b) ^ 2 ≤ ((1 / 100 : ℝ) ^ 4) ^ 2 := by
              rw [hsq]; nlinarith
            nlinarith [dist_nonneg (x := ceSeq a) (y := ceSeq b)]
        have hi96 : i.val < 96 := by omega
        have hdist_sq : (90 : ℝ) ^ 2 ≤ dist (ceSeq i) (ceSeq j) ^ 2 := by
          rw [ceSeq_val_96 hj96_eq]
          exact ceSeq_dist_sq_96 hi96
        have hdist_ge : (90 : ℝ) ≤ dist (ceSeq i) (ceSeq j) := by
          nlinarith [dist_nonneg (x := ceSeq i) (y := ceSeq j)]
        calc (1 / 2 : ℝ) * Real.sqrt ((99 : ℝ) * 1) * ellDiam 3 (seqPrefix ceSeq j)
            ≤ 5 * ellDiam 3 (seqPrefix ceSeq j) :=
              mul_le_mul_of_nonneg_right hβ_lt5.le (ellDiam_nonneg _ _)
          _ ≤ 5 * (1 / 100 : ℝ) ^ 4 := by linarith
          _ < 90 := by norm_num
          _ ≤ dist (ceSeq i) (ceSeq j) := hdist_ge
      · by_cases hj97_eq : j.val = 97
        · -- `j = 97`: `ellDiam 3 (seqPrefix ceSeq 97) ≤ 2`, `dist ≥ 9000`.
          have hdiam_le : ellDiam 3 (seqPrefix ceSeq j) ≤ 2 := by
            let cov : Fin 3 → Finset (EuclideanSpace ℝ (Fin 3)) := fun c ↦
              if c.val = 0 then (Finset.univ.filter fun a : Fin 99 ↦ a.val < 96).image ceSeq
              else if c.val = 1 then {pt3 100 0 0}
              else ∅
            refine ellDiam_le_of_cover (by norm_num) cov ?_ ?_
            · intro y hy
              rw [mem_seqPrefix_iff] at hy
              rcases hy with ⟨a, ha, rfl⟩
              have ha_lt : a.val < 97 := lt_of_lt_of_eq ha hj97_eq
              by_cases ha96 : a.val < 96
              · refine ⟨⟨0, by omega⟩, ?_⟩
                simp only [cov, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and]
                exact ⟨a, ha96, rfl⟩
              · have ha96_eq : a.val = 96 := by omega
                refine ⟨⟨1, by omega⟩, ?_⟩
                simp only [cov, Nat.one_ne_zero, ↓reduceIte, Finset.mem_singleton]
                exact ceSeq_val_96 ha96_eq
            · intro c
              by_cases hc0 : c.val = 0
              · simp only [cov, hc0, ↓reduceIte]
                apply Metric.diam_le_of_forall_dist_le (by norm_num)
                intro u hu v hv
                rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨a, ha, rfl⟩
                rcases Finset.mem_image.1 (Finset.mem_coe.1 hv) with ⟨b, hb, rfl⟩
                have ha96 : a.val < 96 := (Finset.mem_filter.1 ha).2
                have hb96 : b.val < 96 := (Finset.mem_filter.1 hb).2
                by_cases hmod : a.val % 3 = b.val % 3
                · have hsq := ceSeq_dist_sq_same_class ha96 hb96 hmod
                  have hra0 := ceSeq_r_nonneg a.val
                  have hrb0 := ceSeq_r_nonneg b.val
                  have hra1 := ceSeq_r_le a.val ha96
                  have hrb1 := ceSeq_r_le b.val hb96
                  have hsq_le : dist (ceSeq a) (ceSeq b) ^ 2 ≤ 4 := by rw [hsq]; nlinarith
                  nlinarith [dist_nonneg (x := ceSeq a) (y := ceSeq b)]
                · have hsq := (ceSeq_dist_sq_diff_class ha96 hb96 hmod).2
                  nlinarith [dist_nonneg (x := ceSeq a) (y := ceSeq b)]
              · by_cases hc1 : c.val = 1
                · simp only [cov, hc1, Nat.one_ne_zero, ↓reduceIte, Finset.coe_singleton,
                    Metric.diam_singleton]
                  norm_num
                · simp only [cov, hc0, hc1, ↓reduceIte, Finset.coe_empty, Metric.diam_empty]
                  norm_num
          have hdist_sq : (9000 : ℝ) ^ 2 ≤ dist (ceSeq i) (ceSeq j) ^ 2 := by
            rw [ceSeq_val_97 hj97_eq]
            have hi_lt : i.val < 97 := lt_of_lt_of_eq hij hj97_eq
            by_cases hi96 : i.val < 96
            · exact ceSeq_dist_sq_97 hi96
            · have hi_eq : i.val = 96 := by omega
              rw [ceSeq_val_96 hi_eq, dist_sq_pt3]
              norm_num
          have hdist_ge : (9000 : ℝ) ≤ dist (ceSeq i) (ceSeq j) := by
            nlinarith [dist_nonneg (x := ceSeq i) (y := ceSeq j)]
          calc (1 / 2 : ℝ) * Real.sqrt ((99 : ℝ) * 1) * ellDiam 3 (seqPrefix ceSeq j)
              ≤ 5 * ellDiam 3 (seqPrefix ceSeq j) :=
                mul_le_mul_of_nonneg_right hβ_lt5.le (ellDiam_nonneg _ _)
            _ ≤ 5 * 2 := by linarith
            _ < 9000 := by norm_num
            _ ≤ dist (ceSeq i) (ceSeq j) := hdist_ge
        · -- `j = 98`: `ellDiam 3 (seqPrefix ceSeq 98) ≤ √(201/100)`, so
          -- `((1/2)√99 * ellDiam)^2 ≤ (99/4)*(201/100) = 49.7475 < 50.2 ≤ dist^2`.
          have hj98_val : j.val = 98 := by omega
          have hdiam_le : ellDiam 3 (seqPrefix ceSeq j) ≤ Real.sqrt (201 / 100) := by
            let cov : Fin 3 → Finset (EuclideanSpace ℝ (Fin 3)) := fun c ↦
              if c.val = 0 then (Finset.univ.filter fun a : Fin 99 ↦ a.val < 96).image ceSeq
              else if c.val = 1 then {pt3 100 0 0}
              else {pt3 10000 0 0}
            refine ellDiam_le_of_cover (Real.sqrt_nonneg _) cov ?_ ?_
            · intro y hy
              rw [mem_seqPrefix_iff] at hy
              rcases hy with ⟨a, ha, rfl⟩
              have ha_lt : a.val < 98 := lt_of_lt_of_eq ha hj98_val
              by_cases ha96 : a.val < 96
              · refine ⟨⟨0, by omega⟩, ?_⟩
                simp only [cov, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and]
                exact ⟨a, ha96, rfl⟩
              · by_cases ha96_eq : a.val = 96
                · refine ⟨⟨1, by omega⟩, ?_⟩
                  simp only [cov, Nat.one_ne_zero, ↓reduceIte, Finset.mem_singleton]
                  exact ceSeq_val_96 ha96_eq
                · have ha97_eq : a.val = 97 := by omega
                  refine ⟨⟨2, by omega⟩, ?_⟩
                  simp only [cov, Nat.reduceEqDiff, ↓reduceIte, Finset.mem_singleton]
                  exact ceSeq_val_97 ha97_eq
            · intro c
              by_cases hc0 : c.val = 0
              · simp only [cov, hc0, ↓reduceIte]
                apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
                intro u hu v hv
                rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨a, ha, rfl⟩
                rcases Finset.mem_image.1 (Finset.mem_coe.1 hv) with ⟨b, hb, rfl⟩
                have ha96 : a.val < 96 := (Finset.mem_filter.1 ha).2
                have hb96 : b.val < 96 := (Finset.mem_filter.1 hb).2
                rw [Real.le_sqrt dist_nonneg (by norm_num)]
                by_cases hmod : a.val % 3 = b.val % 3
                · have hsq := ceSeq_dist_sq_same_class ha96 hb96 hmod
                  have hra0 := ceSeq_r_nonneg a.val
                  have hrb0 := ceSeq_r_nonneg b.val
                  have hra1 := ceSeq_r_le a.val ha96
                  have hrb1 := ceSeq_r_le b.val hb96
                  rw [hsq]; nlinarith
                · exact (ceSeq_dist_sq_diff_class ha96 hb96 hmod).2
              · by_cases hc1 : c.val = 1
                · simp only [cov, hc1, Nat.one_ne_zero, ↓reduceIte, Finset.coe_singleton,
                    Metric.diam_singleton]
                  exact Real.sqrt_nonneg _
                · simp only [cov, hc0, hc1, ↓reduceIte, Finset.coe_singleton, Metric.diam_singleton]
                  exact Real.sqrt_nonneg _
          have hdist_sq : (502 / 10 : ℝ) ≤ dist (ceSeq i) (ceSeq j) ^ 2 := by
            have hj_eq : j = ⟨98, by omega⟩ := Fin.ext hj98_val
            rw [hj_eq]
            have hi_lt : i.val < 98 := lt_of_lt_of_eq hij hj98_val
            by_cases hi96 : i.val < 96
            · exact ceSeq_dist_sq_last hi96
            · rw [ceSeq_val_98 (j := ⟨98, by omega⟩) rfl]
              by_cases hi96_eq : i.val = 96
              · rw [ceSeq_val_96 hi96_eq, dist_sq_pt3]; norm_num
              · have hi97_eq : i.val = 97 := by omega
                rw [ceSeq_val_97 hi97_eq, dist_sq_pt3]; norm_num
          have hlhs_sq :
              ((1 / 2 : ℝ) * Real.sqrt ((99 : ℝ) * 1) *
                ellDiam 3 (seqPrefix ceSeq j)) ^ 2 < 502 / 10 := by
            have h1 : ellDiam 3 (seqPrefix ceSeq j) ^ 2 ≤ 201 / 100 := by
              have hpow := pow_le_pow_left₀ (ellDiam_nonneg _ _) hdiam_le 2
              rwa [Real.sq_sqrt (by norm_num)] at hpow
            rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
            nlinarith
          have hlhs_nonneg : 0 ≤ (1 / 2 : ℝ) * Real.sqrt ((99 : ℝ) * 1) *
              ellDiam 3 (seqPrefix ceSeq j) :=
            mul_nonneg hβ_nonneg (ellDiam_nonneg _ _)
          nlinarith [dist_nonneg (x := ceSeq i) (y := ceSeq j)]

/-- Lower bound `51 ≤ optKMeansCost 4 (listToFinset (List.ofFn ceSeq))`. -/
private theorem ceSeq_opt_ge :
    (51 : ℝ) ≤ optKMeansCost 4 (listToFinset (List.ofFn ceSeq)) := by
  classical
  have hinj : Function.Injective ceSeq := ceSeq_isAlphaKSeq.injective (by positivity)
  let X := listToFinset (List.ofFn ceSeq)
  let baseIdx : Finset (Fin 99) := Finset.univ.filter fun j : Fin 99 ↦ j.val < 96
  let basePts : Finset (EuclideanSpace ℝ (Fin 3)) := baseIdx.image ceSeq
  have hbase_card : basePts.card = 96 := by
    rw [Finset.card_image_of_injective _ hinj]
    decide
  -- For any `S ⊆ basePts`, `2 * |S| * oneMeansCost S ≥ (19/10) * |S| * (|S| - 32)`.
  have hbase_pair_sum : ∀ S : Finset (EuclideanSpace ℝ (Fin 3)), S ⊆ basePts →
      (19 / 10 : ℝ) * (S.card : ℝ) * ((S.card : ℝ) - 32) ≤
        ∑ u ∈ S, ∑ v ∈ S, dist u v ^ 2 := by
    intro S hS
    let cls (c : Fin 3) : Finset (EuclideanSpace ℝ (Fin 3)) :=
      S.filter fun u ↦ ∃ a : Fin 99, a.val < 96 ∧ a.val % 3 = c.val ∧ ceSeq a = u
    have hcls_card_le : ∀ c : Fin 3, (cls c).card ≤ 32 := by
      intro c
      have hsub : cls c ⊆
          (Finset.univ.filter fun a : Fin 99 ↦ a.val < 96 ∧ a.val % 3 = c.val).image ceSeq := by
        intro u hu
        rcases (Finset.mem_filter.1 hu).2 with ⟨a, ha1, ha2, rfl⟩
        exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha1, ha2⟩, rfl⟩
      calc (cls c).card
          ≤ ((Finset.univ.filter fun a : Fin 99 ↦
              a.val < 96 ∧ a.val % 3 = c.val).image ceSeq).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter fun a : Fin 99 ↦ a.val < 96 ∧ a.val % 3 = c.val).card :=
            Finset.card_image_le
        _ = 32 := by fin_cases c <;> decide
    have hcls_disj : Pairwise fun c₁ c₂ : Fin 3 ↦ Disjoint (cls c₁) (cls c₂) := by
      intro c₁ c₂ hne
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases (Finset.mem_filter.1 hu1).2 with ⟨a, _, ha2, rfl⟩
      rcases (Finset.mem_filter.1 hu2).2 with ⟨b, _, hb2, hab⟩
      have heq := hinj hab
      exact hne (Fin.ext (by rw [← ha2, ← hb2, heq]))
    have hcls_union : Finset.univ.biUnion cls = S := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_filter]
      constructor
      · rintro ⟨_, hu, _⟩; exact hu
      · intro hu
        rcases Finset.mem_image.1 (hS hu) with ⟨a, ha, rfl⟩
        have ha96 : a.val < 96 := (Finset.mem_filter.1 ha).2
        exact ⟨⟨a.val % 3, Nat.mod_lt _ (by omega)⟩, hu, a, ha96, rfl, rfl⟩
    have hsum_cls : ∑ c : Fin 3, (cls c).card = S.card := by
      rw [← hcls_union, Finset.card_biUnion (fun a _ b _ hab ↦ hcls_disj hab)]
    let crossPairs : Finset (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
      (S ×ˢ S).filter fun p ↦ ∀ c : Fin 3, ¬ (p.1 ∈ cls c ∧ p.2 ∈ cls c)
    have hcross_card : S.card ^ 2 ≤ crossPairs.card + ∑ c : Fin 3, (cls c).card ^ 2 := by
      have hcov : S ×ˢ S ⊆ crossPairs ∪ Finset.univ.biUnion fun c : Fin 3 ↦ cls c ×ˢ cls c := by
        intro p hp
        by_cases hc : ∃ c : Fin 3, p.1 ∈ cls c ∧ p.2 ∈ cls c
        · rcases hc with ⟨c, h1, h2⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _,
            Finset.mem_product.2 ⟨h1, h2⟩⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨hp, fun c h12 ↦ hc ⟨c, h12⟩⟩)
      have hbi_eq : ∑ c : Fin 3, (cls c ×ˢ cls c).card = ∑ c : Fin 3, (cls c).card ^ 2 :=
        Finset.sum_congr rfl fun c _ ↦ by rw [Finset.card_product, sq]
      calc S.card ^ 2 = (S ×ˢ S).card := by rw [Finset.card_product, sq]
        _ ≤ (crossPairs ∪ Finset.univ.biUnion fun c : Fin 3 ↦ cls c ×ˢ cls c).card :=
            Finset.card_le_card hcov
        _ ≤ crossPairs.card + (Finset.univ.biUnion fun c : Fin 3 ↦ cls c ×ˢ cls c).card :=
            Finset.card_union_le _ _
        _ ≤ crossPairs.card + ∑ c : Fin 3, (cls c ×ˢ cls c).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ = crossPairs.card + ∑ c : Fin 3, (cls c).card ^ 2 := by rw [hbi_eq]
    have hsq_le32 : ∑ c : Fin 3, (cls c).card ^ 2 ≤ 32 * S.card := by
      calc ∑ c : Fin 3, (cls c).card ^ 2
          ≤ ∑ c : Fin 3, 32 * (cls c).card := by
            apply Finset.sum_le_sum
            intro c _
            have h32 := hcls_card_le c
            rw [sq]
            exact Nat.mul_le_mul_right _ h32
        _ = 32 * ∑ c : Fin 3, (cls c).card := (Finset.mul_sum _ _ _).symm
        _ = 32 * S.card := by rw [hsum_cls]
    have hcross_geR : (S.card : ℝ) * ((S.card : ℝ) - 32) ≤ (crossPairs.card : ℝ) := by
      have hnat : S.card ^ 2 ≤ crossPairs.card + 32 * S.card :=
        hcross_card.trans (Nat.add_le_add_left hsq_le32 _)
      have h1 : (S.card : ℝ) ^ 2 ≤ (crossPairs.card : ℝ) + 32 * (S.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hmul19 : (19 / 10 : ℝ) * (S.card : ℝ) * ((S.card : ℝ) - 32) ≤
        (crossPairs.card : ℝ) * (19 / 10 : ℝ) := by
      have h0 : (0 : ℝ) ≤ 19 / 10 := by norm_num
      have h1 := mul_le_mul_of_nonneg_left hcross_geR h0
      linarith
    calc (19 / 10 : ℝ) * (S.card : ℝ) * ((S.card : ℝ) - 32)
        ≤ (crossPairs.card : ℝ) * (19 / 10 : ℝ) := hmul19
      _ = ∑ _p ∈ crossPairs, (19 / 10 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ crossPairs, dist p.1 p.2 ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hp_mem := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
          have hp_diff := (Finset.mem_filter.1 hp).2
          rcases Finset.mem_image.1 (hS hp_mem.1) with ⟨a, ha, haeq⟩
          rcases Finset.mem_image.1 (hS hp_mem.2) with ⟨b, hb, hbeq⟩
          have ha96 : a.val < 96 := (Finset.mem_filter.1 ha).2
          have hb96 : b.val < 96 := (Finset.mem_filter.1 hb).2
          have hmod_ne : a.val % 3 ≠ b.val % 3 := by
            intro hmod
            let c : Fin 3 := ⟨a.val % 3, Nat.mod_lt _ (by omega)⟩
            have h1 : p.1 ∈ cls c := Finset.mem_filter.2 ⟨hp_mem.1, a, ha96, rfl, haeq⟩
            have h2 : p.2 ∈ cls c := Finset.mem_filter.2 ⟨hp_mem.2, b, hb96, hmod.symm, hbeq⟩
            exact hp_diff c ⟨h1, h2⟩
          rw [← haeq, ← hbeq]
          exact (ceSeq_dist_sq_diff_class ha96 hb96 hmod_ne).1
      _ ≤ ∑ p ∈ S ×ˢ S, dist p.1 p.2 ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ = ∑ u ∈ S, ∑ v ∈ S, dist u v ^ 2 := Finset.sum_product S S _
  -- Lower bound on `oneMeansCost S` for `S ⊆ basePts`.
  have hone_base : ∀ S : Finset (EuclideanSpace ℝ (Fin 3)), S ⊆ basePts →
      (19 / 20 : ℝ) * ((S.card : ℝ) - 32) ≤ oneMeansCost S := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · have hvar := two_mul_card_mul_oneMeansCost S
      have hpair := hbase_pair_sum S hS
      have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hSne.card_pos
      have h2pos : (0 : ℝ) < 2 * (S.card : ℝ) := by linarith
      have hprod : (2 * (S.card : ℝ)) * ((19 / 20 : ℝ) * ((S.card : ℝ) - 32)) ≤
          (2 * (S.card : ℝ)) * oneMeansCost S := by
        have hEq : (2 * (S.card : ℝ)) * ((19 / 20 : ℝ) * ((S.card : ℝ) - 32)) =
            (19 / 10 : ℝ) * (S.card : ℝ) * ((S.card : ℝ) - 32) := by ring
        linarith
      exact le_of_mul_le_mul_left hprod h2pos
  -- Lower bound on `oneMeansCost (insert (ceSeq 98) S)` for `S ⊆ basePts`.
  have hone_with_last : ∀ S : Finset (EuclideanSpace ℝ (Fin 3)), S ⊆ basePts →
      ((S.card : ℝ) / ((S.card : ℝ) + 1)) * (50 + max 0 ((19 / 20 : ℝ) * ((S.card : ℝ) - 32))) ≤
        oneMeansCost (insert (ceSeq ⟨98, by omega⟩) S) := by
    intro S hS
    let x98 := ceSeq ⟨98, by omega⟩
    have hx98_not : x98 ∉ S := by
      intro hmem
      rcases Finset.mem_image.1 (hS hmem) with ⟨a, ha, haeq⟩
      have ha96 : a.val < 96 := (Finset.mem_filter.1 ha).2
      have hval : a.val = 98 := congrArg Fin.val (hinj haeq)
      omega
    have hcard_ins : (insert x98 S).card = S.card + 1 := Finset.card_insert_of_notMem hx98_not
    have hvar := two_mul_card_mul_oneMeansCost (insert x98 S)
    rw [hcard_ins, Nat.cast_add, Nat.cast_one] at hvar
    have hsplit : ∑ u ∈ insert x98 S, ∑ v ∈ insert x98 S, dist u v ^ 2 =
        (∑ u ∈ S, ∑ v ∈ S, dist u v ^ 2) + 2 * ∑ u ∈ S, dist u x98 ^ 2 := by
      rw [Finset.sum_insert hx98_not, Finset.sum_insert hx98_not, dist_self,
        zero_pow two_ne_zero, zero_add]
      have hinner : ∀ u ∈ S, ∑ v ∈ insert x98 S, dist u v ^ 2 =
          dist u x98 ^ 2 + ∑ v ∈ S, dist u v ^ 2 := fun u _ ↦ Finset.sum_insert hx98_not
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hcomm : ∑ v ∈ S, dist x98 v ^ 2 = ∑ u ∈ S, dist u x98 ^ 2 :=
        Finset.sum_congr rfl fun u _ ↦ by rw [dist_comm]
      linarith
    have hdist_sum : (50 : ℝ) * (S.card : ℝ) ≤ ∑ u ∈ S, dist u x98 ^ 2 := by
      calc (50 : ℝ) * (S.card : ℝ)
          = ∑ _u ∈ S, (50 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ S, dist u x98 ^ 2 := by
            apply Finset.sum_le_sum
            intro u hu
            rcases Finset.mem_image.1 (hS hu) with ⟨a, ha, rfl⟩
            have h1 := ceSeq_dist_sq_last (Finset.mem_filter.1 ha).2
            linarith
    have hpair_ge : 2 * (S.card : ℝ) * max 0 ((19 / 20 : ℝ) * ((S.card : ℝ) - 32)) ≤
        ∑ u ∈ S, ∑ v ∈ S, dist u v ^ 2 := by
      by_cases h32 : 32 ≤ S.card
      · have h32R : (32 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h32
        rw [max_eq_right (by linarith)]
        have h1 := hbase_pair_sum S hS
        linarith
      · have h32R : (S.card : ℝ) ≤ 32 := by exact_mod_cast (show S.card ≤ 32 by omega)
        rw [max_eq_left (by linarith), mul_zero]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith
  -- Obtain an optimal `4`-clustering `Cl` of `X` and prove `51 ≤ clusteringCost Cl`.
  obtain ⟨Cl, hCl_opt, _⟩ := exists_opt_kClustering (by omega : 1 ≤ 4) X
  change (51 : ℝ) ≤ optKMeansCost 4 X
  rw [← hCl_opt]
  have hcost_ge_sum : ∑ c : Fin 4, oneMeansCost (Cl.clusters c) ≤ clusteringCost Cl := by
    rw [clusteringCost_eq_sum]
    exact Finset.sum_le_sum fun c _ ↦ oneMeansCost_le_pointCost _ _
  have hmemX : ∀ j : Fin 99, ceSeq j ∈ X := fun j ↦ by
    rw [mem_listToFinset_iff, List.mem_ofFn]
    exact ⟨j, rfl⟩
  obtain ⟨c96, hc96⟩ := (Cl.mem_iff (ceSeq ⟨96, by omega⟩)).1 (hmemX ⟨96, by omega⟩)
  obtain ⟨c97, hc97⟩ := (Cl.mem_iff (ceSeq ⟨97, by omega⟩)).1 (hmemX ⟨97, by omega⟩)
  obtain ⟨c98, hc98⟩ := (Cl.mem_iff (ceSeq ⟨98, by omega⟩)).1 (hmemX ⟨98, by omega⟩)
  have hbig_pair : ∀ (c : Fin 4) (u v : EuclideanSpace ℝ (Fin 3)),
      u ∈ Cl.clusters c → v ∈ Cl.clusters c → (1000 : ℝ) ≤ dist u v ^ 2 →
        (51 : ℝ) ≤ clusteringCost Cl := by
    intro c u v hu hv hdv
    have h1 : dist u v ^ 2 / 2 ≤ oneMeansCost (Cl.clusters c) := by
      have htri : dist u v ≤ dist u (clusterMean (Cl.clusters c)) +
          dist v (clusterMean (Cl.clusters c)) := by
        rw [dist_comm v]
        exact dist_triangle _ _ _
      have hsq : dist u v ^ 2 ≤ 2 * (dist u (clusterMean (Cl.clusters c)) ^ 2 +
          dist v (clusterMean (Cl.clusters c)) ^ 2) := by
        let du := dist u (clusterMean (Cl.clusters c))
        let dv := dist v (clusterMean (Cl.clusters c))
        have h1' : dist u v ^ 2 ≤ (du + dv) ^ 2 := pow_le_pow_left₀ dist_nonneg htri 2
        have h2' : (du + dv) ^ 2 ≤ 2 * (du ^ 2 + dv ^ 2) := by
          have : 0 ≤ (du - dv) ^ 2 := sq_nonneg _
          linarith
        exact h1'.trans h2'
      have hne_uv : u ≠ v := by
        intro h; rw [h, dist_self] at hdv; norm_num at hdv
      have hsub : ({u, v} : Finset _) ⊆ Cl.clusters c := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hsum2 : dist u (clusterMean (Cl.clusters c)) ^ 2 +
          dist v (clusterMean (Cl.clusters c)) ^ 2 ≤ oneMeansCost (Cl.clusters c) := by
        rw [oneMeansCost_eq_pointCost, pointCost_eq_sum]
        calc dist u (clusterMean (Cl.clusters c)) ^ 2 +
              dist v (clusterMean (Cl.clusters c)) ^ 2
            = ∑ w ∈ ({u, v} : Finset _), dist w (clusterMean (Cl.clusters c)) ^ 2 := by
              rw [Finset.sum_pair hne_uv]
          _ ≤ ∑ w ∈ Cl.clusters c, dist w (clusterMean (Cl.clusters c)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      linarith
    have hsingle : oneMeansCost (Cl.clusters c) ≤ ∑ r : Fin 4, oneMeansCost (Cl.clusters r) :=
      Finset.single_le_sum (fun r _ ↦ oneMeansCost_nonneg _) (Finset.mem_univ c)
    linarith
  by_cases h96_other : ∃ j : Fin 99, j.val ≠ 96 ∧ ceSeq j ∈ Cl.clusters c96
  · rcases h96_other with ⟨j, hjne, hjmem⟩
    apply hbig_pair c96 (ceSeq j) (ceSeq ⟨96, by omega⟩) hjmem hc96
    rw [ceSeq_val_96 (j := ⟨96, by omega⟩) rfl]
    by_cases hj96 : j.val < 96
    · have h1 := ceSeq_dist_sq_96 hj96; linarith
    · by_cases hj97 : j.val = 97
      · rw [ceSeq_val_97 hj97, dist_sq_pt3]; norm_num
      · have hj98 : j.val = 98 := by omega
        rw [ceSeq_val_98 hj98, dist_sq_pt3]; norm_num
  · by_cases h97_other : ∃ j : Fin 99, j.val ≠ 97 ∧ ceSeq j ∈ Cl.clusters c97
    · rcases h97_other with ⟨j, hjne, hjmem⟩
      apply hbig_pair c97 (ceSeq j) (ceSeq ⟨97, by omega⟩) hjmem hc97
      rw [ceSeq_val_97 (j := ⟨97, by omega⟩) rfl]
      by_cases hj96 : j.val < 96
      · have h1 := ceSeq_dist_sq_97 hj96; linarith
      · by_cases hj96_eq : j.val = 96
        · rw [ceSeq_val_96 hj96_eq, dist_sq_pt3]; norm_num
        · have hj98 : j.val = 98 := by omega
          rw [ceSeq_val_98 hj98, dist_sq_pt3]; norm_num
    · push Not at h96_other h97_other
      have hc96_ne_97 : c96 ≠ c97 := fun h ↦ h96_other ⟨97, by omega⟩ (by norm_num) (h ▸ hc97)
      have hc96_ne_98 : c96 ≠ c98 := fun h ↦ h96_other ⟨98, by omega⟩ (by norm_num) (h ▸ hc98)
      have hc97_ne_98 : c97 ≠ c98 := fun h ↦ h97_other ⟨98, by omega⟩ (by norm_num) (h ▸ hc98)
      have hex_c4 : ∃ c4 : Fin 4, c4 ≠ c96 ∧ c4 ≠ c97 ∧ c4 ≠ c98 := by
        have hcard3 :
            ({c96, c97, c98} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
          have hle3 : ({c96, c97, c98} : Finset (Fin 4)).card ≤ 3 := by
            calc ({c96, c97, c98} : Finset (Fin 4)).card
                ≤ ({c97, c98} : Finset (Fin 4)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({c98} : Finset (Fin 4)).card + 1 + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨c4, _, hc4_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard3
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc4_not
        exact ⟨c4, hc4_not.1, hc4_not.2.1, hc4_not.2.2⟩
      obtain ⟨c4, hc4_96, hc4_97, hc4_98⟩ := hex_c4
      set S3 : Finset (EuclideanSpace ℝ (Fin 3)) := Cl.clusters c98 ∩ basePts
      set S4 : Finset (EuclideanSpace ℝ (Fin 3)) := Cl.clusters c4 ∩ basePts
      have hS3_sub : S3 ⊆ basePts := Finset.inter_subset_right
      have hS4_sub : S4 ⊆ basePts := Finset.inter_subset_right
      have hS3_ins_sub : insert (ceSeq ⟨98, by omega⟩) S3 ⊆ Cl.clusters c98 := by
        intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu'
        · exact hc98
        · exact (Finset.mem_inter.1 hu').1
      have hS4_sub_c4 : S4 ⊆ Cl.clusters c4 := Finset.inter_subset_left
      have hcard_sum : S3.card + S4.card = 96 := by
        have hunion : S3 ∪ S4 = basePts := by
          ext u
          simp only [S3, S4, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (⟨_, hu⟩ | ⟨_, hu⟩) <;> exact hu
          · intro hu
            rcases Finset.mem_image.1 hu with ⟨j, hj, rfl⟩
            have hj96 : j.val < 96 := (Finset.mem_filter.1 hj).2
            obtain ⟨c, hc⟩ := (Cl.mem_iff (ceSeq j)).1 (hmemX j)
            have hc_ne_96 : c ≠ c96 := fun h ↦ h96_other j (by omega) (h ▸ hc)
            have hc_ne_97 : c ≠ c97 := fun h ↦ h97_other j (by omega) (h ▸ hc)
            have hc_eq : c = c98 ∨ c = c4 := by
              by_contra hneither
              push Not at hneither
              have hcard_sub : ({c, c96, c97, c98, c4} : Finset (Fin 4)).card ≤ 4 :=
                (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
              have h5 : ({c, c96, c97, c98, c4} : Finset (Fin 4)).card = 5 := by
                rw [Finset.card_insert_of_notMem
                      (by simp [hc_ne_96, hc_ne_97, hneither.1, hneither.2]),
                  Finset.card_insert_of_notMem (by simp [hc96_ne_97, hc96_ne_98, hc4_96.symm]),
                  Finset.card_insert_of_notMem (by simp [hc97_ne_98, hc4_97.symm]),
                  Finset.card_pair hc4_98.symm]
              omega
            rcases hc_eq with rfl | rfl
            · exact Or.inl ⟨hc, hu⟩
            · exact Or.inr ⟨hc, hu⟩
        have hdisj : Disjoint S3 S4 :=
          (Cl.pairwise_disjoint hc4_98.symm).mono
            Finset.inter_subset_left Finset.inter_subset_left
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hbase_card]
      have htwo_sum : oneMeansCost (Cl.clusters c98) + oneMeansCost (Cl.clusters c4) ≤
          clusteringCost Cl := by
        have hpair_sum : oneMeansCost (Cl.clusters c98) + oneMeansCost (Cl.clusters c4) =
            ∑ c ∈ ({c98, c4} : Finset (Fin 4)), oneMeansCost (Cl.clusters c) :=
          (Finset.sum_pair (f := fun c : Fin 4 ↦ oneMeansCost (Cl.clusters c)) hc4_98.symm).symm
        rw [hpair_sum]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ oneMeansCost_nonneg _).trans hcost_ge_sum
      have hc98_ge := (hone_with_last S3 hS3_sub).trans (oneMeansCost_mono hS3_ins_sub)
      have hc4_ge := (hone_base S4 hS4_sub).trans (oneMeansCost_mono hS4_sub_c4)
      have hS4_cast : (S4.card : ℝ) = 96 - (S3.card : ℝ) := by
        have : (S3.card : ℝ) + (S4.card : ℝ) = 96 := by exact_mod_cast hcard_sum
        linarith
      rw [hS4_cast] at hc4_ge
      by_cases hm0 : S3.card = 0
      · rw [hm0, Nat.cast_zero] at hc4_ge
        have : 0 ≤ oneMeansCost (Cl.clusters c98) := oneMeansCost_nonneg _
        linarith
      · by_cases hm35 : S3.card ≤ 35
        · have hm1 : (1 : ℝ) ≤ (S3.card : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
          have hm35R : (S3.card : ℝ) ≤ 35 := by exact_mod_cast hm35
          have hhalf : (1 / 2 : ℝ) ≤ (S3.card : ℝ) / ((S3.card : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
          have hc98_25 : (25 : ℝ) ≤ oneMeansCost (Cl.clusters c98) := by
            have hmax0 : 0 ≤ max 0 ((19 / 20 : ℝ) * ((S3.card : ℝ) - 32)) := le_max_left _ _
            have hmul : (1 / 2 : ℝ) * 50 ≤ ((S3.card : ℝ) / ((S3.card : ℝ) + 1)) *
                (50 + max 0 ((19 / 20 : ℝ) * ((S3.card : ℝ) - 32))) :=
              mul_le_mul hhalf (by linarith) (by norm_num) (by positivity)
            linarith
          linarith
        · have hm36 : (36 : ℝ) ≤ (S3.card : ℝ) := by
            exact_mod_cast (show 36 ≤ S3.card by omega)
          have hfrac : (36 / 37 : ℝ) ≤ (S3.card : ℝ) / ((S3.card : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            linarith
          have hmax_ge : (19 / 5 : ℝ) ≤ max 0 ((19 / 20 : ℝ) * ((S3.card : ℝ) - 32)) :=
            le_trans (by linarith) (le_max_right _ _)
          have hc98_51 : (51 : ℝ) ≤ oneMeansCost (Cl.clusters c98) := by
            have hmul : (36 / 37 : ℝ) * (50 + 19 / 5) ≤ ((S3.card : ℝ) / ((S3.card : ℝ) + 1)) *
                (50 + max 0 ((19 / 20 : ℝ) * ((S3.card : ℝ) - 32))) :=
              mul_le_mul hfrac (by linarith) (by norm_num) (by positivity)
            linarith
          have : 0 ≤ oneMeansCost (Cl.clusters c4) := oneMeansCost_nonneg _
          linarith

/-- **Counterexample to the literal statement of Lemma `lem:seq_requirement` in $\mathbb{R}^3$**
(`main.tex:629-631`):
there exist a `((1 / 2) * √(99 * 1), 4)`-sequence `x : Fin 99 → EuclideanSpace ℝ (Fin 3)` and a
globally valid `1`-approximation online no-substitution streaming algorithm `alg`
(`IsAlphaApproxAlg alg 4 1`) whose expected number of selected centers on `List.ofFn x` is
`0.9 * 98 < 0.9 * 99`. -/
theorem counterexample_lem_seq_requirement :
    ∃ (x : Fin 99 → EuclideanSpace ℝ (Fin 3))
      (alg : OnlineClusteringAlg (EuclideanSpace ℝ (Fin 3))),
      IsAlphaKSeq ((1 / 2 : ℝ) * Real.sqrt ((99 : ℝ) * 1)) 4 x ∧
      IsAlphaApproxAlg alg 4 1 ∧
      ∫ ω, ((alg.selectedCenters ω (List.ofFn x)).card : ℝ) ∂alg.μ <
        (9 / 10 : ℝ) * (99 : ℝ) := by
  classical
  let target : List (EuclideanSpace ℝ (Fin 3)) := List.ofFn ceSeq
  have htarget_len : target.length = 99 := List.length_ofFn
  have hinj : Function.Injective ceSeq := ceSeq_isAlphaKSeq.injective (by positivity)
  have htarget_nodup : target.Nodup := (List.nodup_ofFn).2 hinj
  let μ10 : Measure (Fin 10) := (1 / 10 : ℝ≥0∞) • Measure.count
  have hprob10 : IsProbabilityMeasure μ10 := by
    constructor
    simp only [μ10, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    have h10 : (((10 : ℕ) : ENat).toENNReal) = (10 : ℝ≥0∞) := by simp
    rw [h10, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  let alg : OnlineClusteringAlg (EuclideanSpace ℝ (Fin 3)) :=
    { Ω := Fin 10
      instMeas := ⊤
      μ := μ10
      instProb := hprob10
      select := fun ω l ↦ if ω.val = 0 then false else decide (l ≠ target)
      measurable_select := fun _ ↦ measurable_of_finite _ }
  refine ⟨ceSeq, alg, ceSeq_isAlphaKSeq, ?_, ?_⟩
  · -- Verify `IsAlphaApproxAlg alg 4 1` on EVERY nonempty `Nodup` stream `l`.
    rw [isAlphaApproxAlg_iff]
    intro l hl_ne hl_nodup
    have hsub : {ω : Fin 10 | ω.val ≠ 0} ⊆
        {ω : alg.Ω | (alg.selectedCenters ω l).Nonempty ∧
          centersCost (listToFinset l) (alg.selectedCenters ω l) ≤
            1 * optKMeansCost 4 (listToFinset l)} := by
      intro ω hω
      have hω0 : ω.val ≠ 0 := hω
      by_cases hpref : ∃ t : Fin l.length, l.take (t.val + 1) = target
      · rcases hpref with ⟨tstar, htstar⟩
        have htstar_val : tstar.val = 98 := by
          have hlen := congrArg List.length htstar
          rw [List.length_take, htarget_len] at hlen
          omega
        have hx0_sel : ceSeq ⟨0, by omega⟩ ∈ alg.selectedCenters ω l := by
          rw [alg.mem_selectedCenters_iff]
          have h0_lt : 0 < l.length := List.length_pos_of_ne_nil hl_ne
          refine ⟨⟨0, h0_lt⟩, ?_, ?_⟩
          · have hne_t : l.take 1 ≠ target := by
              intro h
              have := congrArg List.length h
              rw [List.length_take, htarget_len] at this
              omega
            simp [alg, hω0, hne_t]
          · have hget : (l.take (tstar.val + 1))[0]'(by rw [htstar, htarget_len]; omega) =
                target[0]'(by rw [htarget_len]; omega) := by
              simp only [htstar]
            rw [List.getElem_take] at hget
            exact hget.trans (List.getElem_ofFn (f := ceSeq) (by rw [List.length_ofFn]; omega))
        refine ⟨⟨ceSeq ⟨0, by omega⟩, hx0_sel⟩, ?_⟩
        have hcost_le : centersCost (listToFinset l) (alg.selectedCenters ω l) ≤ 1257 / 25 := by
          rw [centersCost_eq_sum]
          have hzero : ∀ y ∈ listToFinset l, y ≠ ceSeq ⟨98, by omega⟩ →
              sInf ((fun c ↦ dist y c ^ 2) '' (alg.selectedCenters ω l : Set _)) = 0 := by
            intro y hy hne98
            have hy_mem : y ∈ l := (mem_listToFinset_iff l y).1 hy
            rcases List.mem_iff_getElem.1 hy_mem with ⟨idx, hidx, rfl⟩
            have hidx_ne : idx ≠ 98 := by
              intro h98
              subst h98
              have hget : (l.take (tstar.val + 1))[98]'(by rw [htstar, htarget_len]; omega) =
                  target[98]'(by rw [htarget_len]; omega) := by
                simp only [htstar]
              rw [List.getElem_take] at hget
              have hval : l[98]'hidx = ceSeq ⟨98, by omega⟩ :=
                hget.trans (List.getElem_ofFn (f := ceSeq) (by rw [List.length_ofFn]; omega))
              exact hne98 hval
            have hysel : l[idx]'hidx ∈ alg.selectedCenters ω l := by
              rw [alg.mem_selectedCenters_iff]
              refine ⟨⟨idx, hidx⟩, ?_, rfl⟩
              have hne_t : l.take (idx + 1) ≠ target := by
                intro h
                have := congrArg List.length h
                rw [List.length_take, htarget_len] at this
                omega
              simp [alg, hω0, hne_t]
            apply le_antisymm
            · exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _⟩
                ⟨l[idx]'hidx, hysel, by simp⟩
            · exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
          have h98_le : sInf ((fun c ↦ dist (ceSeq ⟨98, by omega⟩) c ^ 2) ''
              (alg.selectedCenters ω l : Set _)) ≤ 1257 / 25 := by
            calc sInf ((fun c ↦ dist (ceSeq ⟨98, by omega⟩) c ^ 2) ''
                    (alg.selectedCenters ω l : Set _))
                ≤ dist (ceSeq ⟨98, by omega⟩) (ceSeq ⟨0, by omega⟩) ^ 2 :=
                  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _⟩
                    ⟨ceSeq ⟨0, by omega⟩, hx0_sel, rfl⟩
              _ = 1257 / 25 := by
                  rw [ceSeq_val_98 rfl]
                  have h0eq : ceSeq ⟨0, by omega⟩ = pt3 1 0 0 := by simp [ceSeq]
                  rw [h0eq, dist_sq_pt3]
                  norm_num
          have h98_mem : ceSeq ⟨98, by omega⟩ ∈ listToFinset l := by
            rw [mem_listToFinset_iff]
            have hmem_t : ceSeq ⟨98, by omega⟩ ∈ target := by
              rw [List.mem_ofFn]; exact ⟨⟨98, by omega⟩, rfl⟩
            rw [← htstar] at hmem_t
            exact List.mem_of_mem_take hmem_t
          rw [← Finset.add_sum_erase _ _ h98_mem]
          have hrest0 : ∑ y ∈ (listToFinset l).erase (ceSeq ⟨98, by omega⟩),
              sInf ((fun c ↦ dist y c ^ 2) '' (alg.selectedCenters ω l : Set _)) = 0 :=
            Finset.sum_eq_zero fun y hy ↦
              hzero y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
          linarith
        have hsub_X : listToFinset target ⊆ listToFinset l := by
          intro y hy
          rw [mem_listToFinset_iff] at hy ⊢
          rw [← htstar] at hy
          exact List.mem_of_mem_take hy
        have hopt_ge : (51 : ℝ) ≤ optKMeansCost 4 (listToFinset l) :=
          ceSeq_opt_ge.trans (optKMeansCost_mono hsub_X (by omega))
        linarith
      · push Not at hpref
        have hall_sel : ∀ y ∈ listToFinset l, y ∈ alg.selectedCenters ω l := by
          intro y hy
          rcases List.mem_iff_getElem.1 ((mem_listToFinset_iff l y).1 hy) with ⟨idx, hidx, rfl⟩
          rw [alg.mem_selectedCenters_iff]
          exact ⟨⟨idx, hidx⟩, by simp [alg, hω0, hpref ⟨idx, hidx⟩], rfl⟩
        have hx0 : l[0]'(List.length_pos_of_ne_nil hl_ne) ∈ listToFinset l :=
          (mem_listToFinset_iff l _).2 (List.getElem_mem _)
        refine ⟨⟨_, hall_sel _ hx0⟩, ?_⟩
        have hcost0 : centersCost (listToFinset l) (alg.selectedCenters ω l) = 0 := by
          rw [centersCost_eq_sum]
          apply Finset.sum_eq_zero
          intro y hy
          apply le_antisymm
          · exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _⟩ ⟨y, hall_sel y hy, by simp⟩
          · exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _
        rw [hcost0, one_mul]
        exact optKMeansCost_nonneg 4 _
    have hmeas9 : (9 / 10 : ℝ≥0∞) ≤ μ10 {ω : Fin 10 | ω.val ≠ 0} := by
      let S9 : Finset (Fin 10) := Finset.univ.filter fun ω : Fin 10 ↦ ω.val ≠ 0
      have hfin : ({ω : Fin 10 | ω.val ≠ 0} : Set (Fin 10)) = (S9 : Set (Fin 10)) := by
        ext ω; simp [S9]
      rw [hfin]
      simp only [μ10, smul_apply, smul_eq_mul, Measure.count_apply_finset]
      have hcard9 : S9.card = 9 := by decide
      rw [hcard9, Nat.cast_ofNat, div_eq_mul_inv, one_div, mul_comm]
    exact hmeas9.trans (measure_mono hsub)
  · -- Compute `∫ ω, (alg.selectedCenters ω target).card ∂μ10 = (9 / 10) * 98 < (9 / 10) * 99`.
    have hcard_fn : ∀ ω : Fin 10,
        ((alg.selectedCenters ω target).card : ℝ) = if ω.val = 0 then 0 else 98 := by
      intro ω
      rw [alg.card_selectedCenters_eq_of_nodup ω htarget_nodup]
      by_cases hω0 : ω.val = 0
      · simp [alg, hω0]
      · simp only [hω0, ↓reduceIte]
        have hfilt : (Finset.univ.filter fun t : Fin target.length ↦
            alg.select ω (target.take (t.val + 1)) = true) =
            Finset.univ.filter fun t : Fin target.length ↦ t.val < 98 := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, alg, hω0, ↓reduceIte,
            decide_eq_true_eq]
          constructor
          · intro hne
            by_contra hge
            have ht98 : t.val = 98 := by omega
            have htake : target.take (t.val + 1) = target := by
              rw [ht98, List.take_of_length_le (by omega)]
            exact hne htake
          · intro hlt heq
            have hlen_t := congrArg List.length heq
            rw [List.length_take] at hlen_t
            omega
        rw [hfilt]
        have hcard98 : (Finset.univ.filter fun t : Fin target.length ↦ t.val < 98).card = 98 := by
          have heq : (Finset.univ.filter fun t : Fin target.length ↦ t.val < 98).card =
              (Finset.univ.filter fun t : Fin 99 ↦ t.val < 98).card := by
            let e : Fin target.length ≃ Fin 99 := finCongr htarget_len
            refine Finset.card_equiv e fun t ↦ ?_
            simp [e, finCongr]
          rw [heq]
          decide
        rw [hcard98]
        norm_num
    change ∫ ω : Fin 10, ((alg.selectedCenters ω target).card : ℝ) ∂μ10 < (9 / 10 : ℝ) * 99
    simp_rw [hcard_fn]
    rw [integral_fintype Integrable.of_finite]
    have hmeas_single : ∀ ω : Fin 10, (μ10.real {ω}) = (1 / 10 : ℝ) := by
      intro ω
      simp [Measure.real, μ10]
    simp_rw [smul_eq_mul, hmeas_single]
    have hsum : ∑ ω : Fin 10, (1 / 10 : ℝ) * (if ω.val = 0 then (0 : ℝ) else 98) =
        (9 / 10 : ℝ) * 98 := by
      rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul]
      have hcard9 : (Finset.univ.filter fun ω : Fin 10 ↦ ¬ ω.val = 0).card = 9 := by decide
      rw [hcard9]
      norm_num
    linarith

end CounterexampleSeqReq

end Papers.arxiv_2012_14512
