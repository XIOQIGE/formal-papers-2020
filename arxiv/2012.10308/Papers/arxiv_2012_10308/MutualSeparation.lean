module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Quang Nguyen, Ya-Chi Chu, Ruey-Lin
   Sheu, "On Separation of level sets for a pair of quadratic functions", arXiv:2012.10308,
   https://arxiv.org/abs/2012.10308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10308.CheckableCriteria
public import Papers.arxiv_2012_10308.Examples

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mutual Separation and Linear-Combination Invariance

Formalizes Theorem  (`mutual_separation_of_quad`) and Corollary
 (`two_sides_linear_comb_quad`,
`two_sides_linear_comb_affine_left`, `two_sides_linear_comb_affine_right`,
`two_sides_linear_comb`) from Section 2 of H.-Q. Nguyen, Y.-C. Chu, and R.-L. Sheu,
"On Separation of level sets for a pair of quadratic functions" (`arXiv:2012.10308`), together with
concrete non-vacuity witnesses for Corollaries  and
, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_10308.mutual_separation_of_quad`: Theorem  — if
  `{g = 0}` separates `{f = 0}` for symmetric non-affine quadratic functions `f, g` (`B ≠ 0`),
  then `{f = 0}` separates `{g = 0}`.
- `Papers.arxiv_2012_10308.two_sides_linear_comb_quad`: Corollary
  (a).
- `Papers.arxiv_2012_10308.two_sides_linear_comb_affine_left`,
  `Papers.arxiv_2012_10308.two_sides_linear_comb_affine_right`: Corollary
  (b) (left or right function affine).
- `Papers.arxiv_2012_10308.two_sides_linear_comb`: combined Corollary
  .
- `Papers.arxiv_2012_10308.checkable_nonvacuity_witness`,
  `Papers.arxiv_2012_10308.two_sides_linear_comb_quad_witness`,
  `Papers.arxiv_2012_10308.two_sides_linear_comb_affine_witness`: explicit non-vacuity
  witnesses for Corollaries  and .

## Source correspondence

- `Sep-level_20210105.tex` (`arXiv:2012.10308`):
  - Theorem  (lines 637–652): `mutual_separation_of_quad`.
  - Corollary  (lines 656–662): `two_sides_linear_comb_quad`,
    `two_sides_linear_comb_affine_left`, `two_sides_linear_comb_affine_right`,
    `two_sides_linear_comb`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2012_10308

section RayRootHelpers

private lemma exists_roots_straddling_unit {q : ℝ → ℝ} {c₂ c₁ c₀ : ℝ}
    (hq : ∀ t : ℝ, q t = c₂ * t ^ 2 + c₁ * t + c₀) (hc₂ : c₂ ≠ 0)
    (hsign : q (-1) * q 1 < 0) :
    ∃ t₁ t₂ : ℝ, q t₁ = 0 ∧ q t₂ = 0 ∧ (1 - t₁ ^ 2) * (1 - t₂ ^ 2) < 0 := by
  have hcont : Continuous q := by
    have heq : q = fun t : ℝ ↦ c₂ * t ^ 2 + c₁ * t + c₀ := funext hq
    rw [heq]; fun_prop
  have hqm1_ne : q (-1) ≠ 0 := fun h ↦ by simp [h] at hsign
  have hq1_ne : q 1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have h1 : ∃ t₁ : ℝ, q t₁ = 0 ∧ 0 < 1 - t₁ ^ 2 := by
    obtain ⟨t₁, ht₁, hqt₁⟩ : ∃ t₁ ∈ Icc (-1 : ℝ) 1, q t₁ = 0 := by
      rcases lt_or_gt_of_ne hqm1_ne with hneg | hpos
      · have hpos1 : 0 < q 1 := pos_of_mul_neg_right hsign hneg.le
        exact intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨hneg.le, hpos1.le⟩
      · have hneg1 : q 1 < 0 := neg_of_mul_neg_right hsign hpos.le
        exact intermediate_value_Icc' (by norm_num) hcont.continuousOn ⟨hneg1.le, hpos.le⟩
    have hm1_lt : -1 < t₁ := lt_of_le_of_ne ht₁.1 fun h ↦ hqm1_ne (by rw [← h] at hqt₁; exact hqt₁)
    have hlt_1 : t₁ < 1 := lt_of_le_of_ne ht₁.2 fun h ↦ hq1_ne (by rw [h] at hqt₁; exact hqt₁)
    exact ⟨t₁, hqt₁, by nlinarith⟩
  let R : ℝ := max 2 ((|c₁| + |c₀| + 1) / |c₂|)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hR_bound : (|c₁| + |c₀| + 1) * R ≤ |c₂| * R ^ 2 := by
    have h1' : |c₁| + |c₀| + 1 ≤ |c₂| * R := by
      simpa [mul_comm] using (div_le_iff₀ (abs_pos.mpr hc₂)).mp (le_max_right 2 _)
    nlinarith
  have hlin_bound (s : ℝ) (hs : s = 1 ∨ s = -1) :
      |c₁ * (s * R) + c₀| < |c₂| * R ^ 2 := by
    have hsabs : |s * R| = R := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (by linarith : 0 < R)]
    calc |c₁ * (s * R) + c₀|
        ≤ |c₁ * (s * R)| + |c₀| := abs_add_le _ _
      _ = |c₁| * R + |c₀| := by rw [abs_mul, hsabs]
      _ ≤ (|c₁| + |c₀|) * R := by
          have h0 : |c₀| ≤ |c₀| * R := le_mul_of_one_le_right (abs_nonneg _) hR1
          nlinarith [abs_nonneg c₁]
      _ < (|c₁| + |c₀| + 1) * R := by nlinarith
      _ ≤ |c₂| * R ^ 2 := hR_bound
  have h2 : ∃ t₂ : ℝ, q t₂ = 0 ∧ 1 - t₂ ^ 2 < 0 := by
    rcases lt_or_gt_of_ne hc₂ with hc₂_neg | hc₂_pos
    · have hqR : q R < 0 := by
        have hb := hlin_bound 1 (Or.inl rfl)
        rw [abs_of_neg hc₂_neg, one_mul] at hb
        have hlt := (abs_lt.mp hb).2
        rw [hq R]; linarith
      have hqmR : q (-R) < 0 := by
        have hb := hlin_bound (-1) (Or.inr rfl)
        rw [abs_of_neg hc₂_neg, neg_one_mul] at hb
        have hlt := (abs_lt.mp hb).2
        rw [hq (-R)]; linarith [show (-R) ^ 2 = R ^ 2 by ring]
      rcases lt_or_gt_of_ne hq1_ne with hq1_neg | hq1_pos
      · have hqm1_pos : 0 < q (-1) := pos_of_mul_neg_left hsign hq1_neg.le
        obtain ⟨t₂, ht₂, hqt₂⟩ := intermediate_value_Icc (by linarith : -R ≤ (-1 : ℝ))
          hcont.continuousOn ⟨hqmR.le, hqm1_pos.le⟩
        have ht₂_lt : t₂ < -1 :=
          lt_of_le_of_ne ht₂.2 fun h ↦ hqm1_ne (by rw [h] at hqt₂; exact hqt₂)
        exact ⟨t₂, hqt₂, by nlinarith⟩
      · obtain ⟨t₂, ht₂, hqt₂⟩ := intermediate_value_Icc' hR1 hcont.continuousOn
          ⟨hqR.le, hq1_pos.le⟩
        have ht₂_gt : 1 < t₂ :=
          lt_of_le_of_ne ht₂.1 fun h ↦ hq1_ne (by rw [← h] at hqt₂; exact hqt₂)
        exact ⟨t₂, hqt₂, by nlinarith⟩
    · have hqR : 0 < q R := by
        have hb := hlin_bound 1 (Or.inl rfl)
        rw [abs_of_pos hc₂_pos, one_mul] at hb
        have hgt := (abs_lt.mp hb).1
        rw [hq R]; linarith
      have hqmR : 0 < q (-R) := by
        have hb := hlin_bound (-1) (Or.inr rfl)
        rw [abs_of_pos hc₂_pos, neg_one_mul] at hb
        have hgt := (abs_lt.mp hb).1
        rw [hq (-R)]; linarith [show (-R) ^ 2 = R ^ 2 by ring]
      rcases lt_or_gt_of_ne hq1_ne with hq1_neg | hq1_pos
      · obtain ⟨t₂, ht₂, hqt₂⟩ := intermediate_value_Icc hR1 hcont.continuousOn
          ⟨hq1_neg.le, hqR.le⟩
        have ht₂_gt : 1 < t₂ :=
          lt_of_le_of_ne ht₂.1 fun h ↦ hq1_ne (by rw [← h] at hqt₂; exact hqt₂)
        exact ⟨t₂, hqt₂, by nlinarith⟩
      · have hqm1_neg : q (-1) < 0 := neg_of_mul_neg_left hsign hq1_pos.le
        obtain ⟨t₂, ht₂, hqt₂⟩ := intermediate_value_Icc' (by linarith : -R ≤ (-1 : ℝ))
          hcont.continuousOn ⟨hqm1_neg.le, hqmR.le⟩
        have ht₂_lt : t₂ < -1 :=
          lt_of_le_of_ne ht₂.2 fun h ↦ hqm1_ne (by rw [h] at hqt₂; exact hqt₂)
        exact ⟨t₂, hqt₂, by nlinarith⟩
  obtain ⟨t₁, hqt₁, hpos1⟩ := h1
  obtain ⟨t₂, hqt₂, hneg2⟩ := h2
  exact ⟨t₁, t₂, hqt₁, hqt₂, mul_neg_of_pos_of_neg hpos1 hneg2⟩

private lemma exists_roots_downward_parabola {φ : ℝ → ℝ} {α B C t₀ : ℝ}
    (hφ : ∀ t : ℝ, φ t = -α * t ^ 2 + B * t + C) (hα : 0 < α) (ht₀ : 0 < φ t₀) :
    ∃ t₁ t₂ : ℝ, φ t₁ = 0 ∧ φ t₂ = 0 ∧ t₁ < t₀ ∧ t₀ < t₂ := by
  have hcont : Continuous φ := by
    have heq : φ = fun t : ℝ ↦ -α * t ^ 2 + B * t + C := funext hφ
    rw [heq]; fun_prop
  let B' : ℝ := -2 * α * t₀ + B
  have hshift (s : ℝ) : φ (t₀ + s) = -α * s ^ 2 + B' * s + φ t₀ := by
    rw [hφ (t₀ + s), hφ t₀]; dsimp [B']; ring
  let R : ℝ := max 1 ((|B'| + φ t₀ + 1) / α)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hbound : |B'| + φ t₀ + 1 ≤ α * R := by
    simpa [mul_comm] using (div_le_iff₀ hα).mp (le_max_right 1 _)
  have hRsq : (|B'| + φ t₀ + 1) * R ≤ α * R ^ 2 := by nlinarith
  have hneg_val (s : ℝ) (hs : s = R ∨ s = -R) : φ (t₀ + s) < 0 := by
    have hsabs : |s| = R := by rcases hs with rfl | rfl <;> simp [abs_of_pos hRpos]
    have hssq : s ^ 2 = R ^ 2 := by rcases hs with rfl | rfl <;> ring
    have hBs : B' * s ≤ |B'| * R := by
      calc B' * s ≤ |B' * s| := le_abs_self _
        _ = |B'| * R := by rw [abs_mul, hsabs]
    have hC_le : φ t₀ ≤ φ t₀ * R := le_mul_of_one_le_right ht₀.le hR1
    rw [hshift s, hssq]
    nlinarith
  have hneg_left : φ (t₀ - R) < 0 := by simpa [sub_eq_add_neg] using hneg_val (-R) (Or.inr rfl)
  have hneg_right : φ (t₀ + R) < 0 := hneg_val R (Or.inl rfl)
  obtain ⟨t₁, ht₁, hφt₁⟩ := intermediate_value_Icc (by linarith : t₀ - R ≤ t₀)
    hcont.continuousOn ⟨hneg_left.le, ht₀.le⟩
  obtain ⟨t₂, ht₂, hφt₂⟩ := intermediate_value_Icc' (by linarith : t₀ ≤ t₀ + R)
    hcont.continuousOn ⟨hneg_right.le, ht₀.le⟩
  have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁.2 fun h ↦ ht₀.ne' (by rw [h] at hφt₁; exact hφt₁)
  have ht₀_lt : t₀ < t₂ := lt_of_le_of_ne ht₂.1 fun h ↦ ht₀.ne' (by rw [← h] at hφt₂; exact hφt₂)
  exact ⟨t₁, t₂, hφt₁, hφt₂, ht₁_lt, ht₀_lt⟩

private lemma exists_roots_of_sepLQCond {n : ℕ} {F H : (Fin n → ℝ) → ℝ}
    (hLQ : SepLQCond F H) (u : ℝ) :
    ∃ x₁ x₂ : Fin n → ℝ, F x₁ + u * H x₁ = 0 ∧ F x₂ + u * H x₂ = 0 ∧ H x₁ * H x₂ < 0 := by
  classical
  rw [sepLQCond_iff] at hLQ
  obtain ⟨m, δ, α, T, c', c₀', hn, _, _, _, _, hα, hc0, hfT, hhT, hpos⟩ := hLQ
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℝ := Pi.single i₀ 1
  let γ : ℝ → Fin n → ℝ := fun t ↦ T (t • e₀)
  have hF_eval (t : ℝ) : F (γ t) = -α * t ^ 2 + α := by
    have hs0 : (∑ i : Fin n, if (i : ℕ) < 1 then (t • e₀) i ^ 2 else 0) = t ^ 2 := by
      rw [sum_ite_lt_one hn]; simp [e₀, i₀]
    have hs1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (t • e₀) i ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m
        · have hii0 : i ≠ i₀ := fun h ↦ by
            have := congrArg Fin.val h; change (i : ℕ) = 0 at this; omega
          simp [hi, e₀, hii0]
        · simp [hi]
    dsimp only [γ]
    rw [hfT (t • e₀), canonicalForm1_apply, hs0, hs1, mul_zero, add_zero]
    ring
  have hH_eval (t : ℝ) : H (γ t) = c' i₀ * t + c₀' := by
    have hs1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then c' i * (t • e₀) i else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m
        · have hii0 : i ≠ i₀ := fun h ↦ by
            have := congrArg Fin.val h; change (i : ℕ) = 0 at this; omega
          simp [hi, e₀, hii0]
        · simp [hi]
    dsimp only [γ]
    rw [hhT (t • e₀), hs1, mul_zero, add_zero]
    simp [e₀, i₀]
  let φ : ℝ → ℝ := fun t ↦ F (γ t) + u * H (γ t)
  have hφ (t : ℝ) : φ t = -α * t ^ 2 + (u * c' i₀) * t + (α + u * c₀') := by
    dsimp only [φ]; rw [hF_eval t, hH_eval t]; ring
  let t₀ : ℝ := -c₀' / c' i₀
  have hc0' : c' i₀ ≠ 0 := hc0
  have hHt₀ : H (γ t₀) = 0 := by
    rw [hH_eval t₀]
    dsimp only [t₀]
    rw [mul_div_cancel₀ _ hc0', neg_add_cancel]
  have hφt₀ : 0 < φ t₀ := by
    have h0 : -(c₀' / c' i₀) ^ 2 + 1 > 0 := by simpa [i₀] using hpos 0
    have hval : φ t₀ = α * (-(c₀' / c' i₀) ^ 2 + 1) := by
      dsimp only [φ]; rw [hF_eval t₀, hHt₀, mul_zero, add_zero]; dsimp [t₀]; ring
    rw [hval]
    exact mul_pos hα h0
  obtain ⟨t₁, t₂, hφ1, hφ2, ht1_lt, ht2_gt⟩ := exists_roots_downward_parabola hφ hα hφt₀
  refine ⟨γ t₁, γ t₂, hφ1, hφ2, ?_⟩
  have hHprod : H (γ t₁) * H (γ t₂) = c' i₀ ^ 2 * ((t₁ - t₀) * (t₂ - t₀)) := by
    have hc₀_eq : c₀' = -(c' i₀ * t₀) := by
      dsimp only [t₀]
      rw [mul_div_cancel₀ _ hc0', neg_neg]
    rw [hH_eval t₁, hH_eval t₂, hc₀_eq]
    ring
  rw [hHprod]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc0)
    (mul_neg_of_neg_of_pos (sub_neg.mpr ht1_lt) (sub_pos.mpr ht2_gt))

private lemma separates_affine_perturbation {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {a : Fin n → ℝ} {a₀ : ℝ} {c : Fin n → ℝ} {c₀ : ℝ}
    (hsep : Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0}
      (fun x ↦ c ⬝ᵥ x + c₀))
    {r s : ℝ} (hr : r ≠ 0) :
    Separates {x : Fin n → ℝ | r * Matrix.inhomogQuad A a a₀ x + s * (c ⬝ᵥ x + c₀) = 0}
      (fun x ↦ c ⬝ᵥ x + c₀) := by
  let F := Matrix.inhomogQuad A a a₀
  let H : (Fin n → ℝ) → ℝ := fun x ↦ c ⬝ᵥ x + c₀
  change Separates {x : Fin n → ℝ | r * F x + s * H x = 0} H
  rw [separates_zeroSet_iff]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hK hH
    have hrF : r * F x = 0 := by rw [hH, mul_zero, add_zero] at hK; exact hK
    have hF : F x = 0 := (mul_eq_zero.mp hrF).resolve_left hr
    have hmem : x ∈ {y : Fin n → ℝ | F y = 0} ∩ {y : Fin n → ℝ | H y = 0} := ⟨hF, hH⟩
    rw [hsep.disjoint_zeroSet] at hmem
    exact hmem
  · have hiff := separation_LQ_condition_iff hA a a₀ c c₀
    dsimp only at hiff
    rcases hiff.mp hsep with hLQ | hLQ
    · obtain ⟨x₁, x₂, hx1, hx2, hprod⟩ := exists_roots_of_sepLQCond hLQ (s / r)
      refine ⟨x₁, ?_, x₂, ?_, hprod⟩
      · change r * F x₁ + s * H x₁ = 0
        have heq : r * F x₁ + s * H x₁ = r * (F x₁ + s / r * H x₁) := by field_simp [hr]
        rw [heq, hx1, mul_zero]
      · change r * F x₂ + s * H x₂ = 0
        have heq : r * F x₂ + s * H x₂ = r * (F x₂ + s / r * H x₂) := by field_simp [hr]
        rw [heq, hx2, mul_zero]
    · obtain ⟨x₁, x₂, hx1, hx2, hprod⟩ := exists_roots_of_sepLQCond hLQ (-s / r)
      refine ⟨x₁, ?_, x₂, ?_, hprod⟩
      · change r * F x₁ + s * H x₁ = 0
        have heq : r * F x₁ + s * H x₁ = -r * ((-F) x₁ + -s / r * H x₁) := by
          simp only [Pi.neg_apply]; field_simp [hr]; ring
        rw [heq, hx1, mul_zero]
      · change r * F x₂ + s * H x₂ = 0
        have heq : r * F x₂ + s * H x₂ = -r * ((-F) x₂ + -s / r * H x₂) := by
          simp only [Pi.neg_apply]; field_simp [hr]; ring
        rw [heq, hx2, mul_zero]

end RayRootHelpers

/-! ### Mutual Separation -/

section MutualSeparation

/-- Mutual zero-level separation of quadratic functions: if both `f` and `g` are symmetric
quadratic functions with `g` non-affine (`B ≠ 0`), and `{g = 0}` separates `{f = 0}`, then
`{f = 0}` separates `{g = 0}`. -/
theorem mutual_separation_of_quad {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hBne : B ≠ 0) (a b : Fin n → ℝ) (a₀ b₀ : ℝ)
    (hsep : Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0}
      (Matrix.inhomogQuad B b b₀)) :
    Separates {x : Fin n → ℝ | Matrix.inhomogQuad B b b₀ x = 0}
      (Matrix.inhomogQuad A a a₀) := by
  classical
  let f := Matrix.inhomogQuad A a a₀
  let g := Matrix.inhomogQuad B b b₀
  have hred := separation_reduce_linear hA hB a b a₀ b₀
  dsimp only at hred
  obtain ⟨lam, hB_eq, _⟩ := hred.mp hsep
  have hlam : lam ≠ 0 := by
    intro h0
    apply hBne
    rw [hB_eq, h0, zero_smul]
  have hg_cont : Continuous g := continuous_inhomogQuad B b b₀
  have hne : IsNonConstantQuad A a := hsep.isNonConstantQuad_of_zeroSet hg_cont
  have hdis : ¬ IsPreconnected {x : Fin n → ℝ | f x = 0} :=
    hsep.not_isPreconnected hg_cont.continuousOn
  obtain ⟨m, δ, α, s, T, hn, _, _, _, _, hα, hs, hT, hC₁, hC₂, _, hunion, _⟩ :=
    exists_two_components_eq_of_not_isPreconnected hA hne a₀ hdis
  have hsign := hsep.sign_components hg_cont.continuousOn hC₁ hC₂ hunion.symm
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℝ := Pi.single i₀ 1
  let L := T.linear
  let x₀ := T 0
  let v := L e₀
  have hT_ray (t : ℝ) : T (t • e₀) = x₀ + t • v := by
    have h1 : T (t • e₀) = L (t • e₀) + x₀ := by simpa [L, x₀] using T.map_vadd 0 (t • e₀)
    rw [h1, map_smul, add_comm]
  have hf_ray (t : ℝ) : f (T (t • e₀)) = s * α * (1 - t ^ 2) := by
    have hs0 : (∑ i : Fin n, if (i : ℕ) < 1 then (t • e₀) i ^ 2 else 0) = t ^ 2 := by
      rw [sum_ite_lt_one hn]; simp [e₀, i₀]
    have hs1 : (∑ i : Fin n, if 1 ≤ (i : ℕ) ∧ (i : ℕ) < m then (t • e₀) i ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : 1 ≤ (i : ℕ) ∧ (i : ℕ) < m
        · have hii0 : i ≠ i₀ := fun h ↦ by
            have := congrArg Fin.val h; change (i : ℕ) = 0 at this; omega
          simp [hi, e₀, hii0]
        · simp [hi]
    have hsf := hT (t • e₀)
    rw [canonicalForm1_apply, hs0, hs1, mul_zero, add_zero] at hsf
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    calc f (T (t • e₀))
        = s * (s * f (T (t • e₀))) := by
            rw [← mul_assoc, ← sq, hs2, one_mul]
      _ = s * (α * (-t ^ 2 + 1)) := by rw [hsf]
      _ = s * α * (1 - t ^ 2) := by ring
  have hfx₀ : f x₀ = s * α := by simpa [x₀] using hf_ray 0
  have hvAv : v ⬝ᵥ A *ᵥ v = -(s * α) := by
    have hp := inhomogQuad_linear_expansion hA a a₀ x₀ v
    have hn' := inhomogQuad_linear_expansion hA a a₀ x₀ (-v)
    have hfp : f (v + x₀) = 0 := by
      have heq : v + x₀ = T ((1 : ℝ) • e₀) := by rw [hT_ray 1, one_smul, add_comm]
      rw [heq, hf_ray 1]; ring
    have hfn : f (-v + x₀) = 0 := by
      have heq : -v + x₀ = T ((-1 : ℝ) • e₀) := by rw [hT_ray (-1), neg_one_smul, add_comm]
      rw [heq, hf_ray (-1)]; ring
    change f (v + x₀) = v ⬝ᵥ A *ᵥ v + 2 * (A *ᵥ x₀ + a) ⬝ᵥ v + f x₀ at hp
    change f (-v + x₀) = -v ⬝ᵥ A *ᵥ -v + 2 * (A *ᵥ x₀ + a) ⬝ᵥ -v + f x₀ at hn'
    rw [hfp, hfx₀] at hp
    rw [hfn, hfx₀, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_neg,
      neg_neg] at hn'
    linarith
  have hq_quad (t : ℝ) :
      g (T (t • e₀)) = (-(lam * s * α)) * t ^ 2 + (2 * ((B *ᵥ x₀ + b) ⬝ᵥ v)) * t + g x₀ := by
    rw [hT_ray t]
    dsimp [g]
    rw [inhomogQuad_ray_expansion hB b b₀ x₀ v t, hB_eq, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, hvAv]
    ring
  have hc₂_ne : -(lam * s * α) ≠ 0 := by
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hlam hs_ne) hα.ne')
  have hsign_ray : g (T ((-1 : ℝ) • e₀)) * g (T ((1 : ℝ) • e₀)) < 0 := by
    have hm1_eq : f (T ((-1 : ℝ) • e₀)) = 0 := by rw [hf_ray (-1)]; ring
    have hp1_eq : f (T ((1 : ℝ) • e₀)) = 0 := by rw [hf_ray 1]; ring
    have hm1_C1 : T ((-1 : ℝ) • e₀) ∈
        {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0 ∧ T.symm x i₀ < 0} :=
      ⟨hm1_eq, by simp [e₀, i₀]⟩
    have hp1_C2 : T ((1 : ℝ) • e₀) ∈
        {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0 ∧ 0 < T.symm x i₀} :=
      ⟨hp1_eq, by simp [e₀, i₀]⟩
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_neg_of_neg_of_pos (h1 _ hm1_C1) (h2 _ hp1_C2)
    · exact mul_neg_of_pos_of_neg (h1 _ hm1_C1) (h2 _ hp1_C2)
  obtain ⟨t₁, t₂, hqt₁, hqt₂, htprod⟩ :=
    exists_roots_straddling_unit hq_quad hc₂_ne hsign_ray
  rw [separates_zeroSet_iff]
  refine ⟨?_, T (t₁ • e₀), hqt₁, T (t₂ • e₀), hqt₂, ?_⟩
  · rw [inter_comm]; exact hsep.disjoint_zeroSet
  · change f (T (t₁ • e₀)) * f (T (t₂ • e₀)) < 0
    rw [hf_ray t₁, hf_ray t₂]
    have hprod_eq : (s * α * (1 - t₁ ^ 2)) * (s * α * (1 - t₂ ^ 2)) =
        (s * α) ^ 2 * ((1 - t₁ ^ 2) * (1 - t₂ ^ 2)) := by ring
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    rw [hprod_eq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (mul_ne_zero hs_ne hα.ne')) htprod

end MutualSeparation

/-! ### Linear Combination Separation -/

section LinearCombinations

private lemma smul_inhomogQuad_add {n : Type*} [Fintype n] (α β : ℝ)
    (A B : Matrix n n ℝ) (a b : n → ℝ) (a₀ b₀ : ℝ) (x : n → ℝ) :
    α * Matrix.inhomogQuad A a a₀ x + β * Matrix.inhomogQuad B b b₀ x =
      Matrix.inhomogQuad (α • A + β • B) (α • a + β • b) (α * a₀ + β * b₀) x := by
  simp only [Matrix.inhomogQuad_apply, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private lemma isSymm_smul_add {n : Type*} {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (α β : ℝ) : (α • A + β • B).IsSymm :=
  (hA.smul α).add (hB.smul β)

private lemma isPreconnected_affine_zeroSet {n : Type*} [Fintype n] (a : n → ℝ) (a₀ : ℝ) :
    IsPreconnected {x : n → ℝ | Matrix.inhomogQuad (0 : Matrix n n ℝ) a a₀ x = 0} := by
  have hconv : Convex ℝ {x : n → ℝ | Matrix.inhomogQuad (0 : Matrix n n ℝ) a a₀ x = 0} := by
    intro x hx y hy r s hr hs hrs
    simp only [mem_ofPred_eq, Matrix.inhomogQuad_apply, Matrix.zero_mulVec, dotProduct_zero,
      zero_add] at hx hy ⊢
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc 2 * (r * (a ⬝ᵥ x) + s * (a ⬝ᵥ y)) + a₀
        = r * (2 * (a ⬝ᵥ x) + a₀) + s * (2 * (a ⬝ᵥ y) + a₀) + (1 - (r + s)) * a₀ := by ring
      _ = 0 := by rw [hx, hy, hrs]; ring
  exact hconv.isPreconnected

private lemma linear_comb_reduce_affine {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (a b : Fin n → ℝ) (a₀ b₀ : ℝ)
    {α β γ δ : ℝ}
    (hsep : Separates
      {x : Fin n → ℝ | α * Matrix.inhomogQuad A a a₀ x + β * Matrix.inhomogQuad B b b₀ x = 0}
      (fun x ↦ γ * Matrix.inhomogQuad A a a₀ x + δ * Matrix.inhomogQuad B b b₀ x)) :
    let A_F := α • A + β • B
    let a_F := α • a + β • b
    let a_F0 := α * a₀ + β * b₀
    ∃ γ' δ' : ℝ,
      A_F ≠ 0 ∧
      α * δ' - β * γ' = α * δ - β * γ ∧
      γ' • A + δ' • B = 0 ∧
      Separates {x : Fin n → ℝ | Matrix.inhomogQuad A_F a_F a_F0 x = 0}
        (fun x ↦ ((2 : ℝ) • (γ' • a + δ' • b)) ⬝ᵥ x + (γ' * a₀ + δ' * b₀)) ∧
      ∀ x : Fin n → ℝ,
        γ' * Matrix.inhomogQuad A a a₀ x + δ' * Matrix.inhomogQuad B b b₀ x =
          ((2 : ℝ) • (γ' • a + δ' • b)) ⬝ᵥ x + (γ' * a₀ + δ' * b₀) := by
  intro A_F a_F a_F0
  let B_G := γ • A + δ • B
  let b_G := γ • a + δ • b
  let b_G0 := γ * a₀ + δ * b₀
  have hAF : A_F.IsSymm := isSymm_smul_add hA hB α β
  have hBG : B_G.IsSymm := isSymm_smul_add hA hB γ δ
  have hF_eq : (fun x ↦ α * Matrix.inhomogQuad A a a₀ x + β * Matrix.inhomogQuad B b b₀ x) =
      Matrix.inhomogQuad A_F a_F a_F0 :=
    funext (smul_inhomogQuad_add α β A B a b a₀ b₀)
  have hG_eq : (fun x ↦ γ * Matrix.inhomogQuad A a a₀ x + δ * Matrix.inhomogQuad B b b₀ x) =
      Matrix.inhomogQuad B_G b_G b_G0 :=
    funext (smul_inhomogQuad_add γ δ A B a b a₀ b₀)
  have hsep' : Separates {x : Fin n → ℝ | Matrix.inhomogQuad A_F a_F a_F0 x = 0}
      (Matrix.inhomogQuad B_G b_G b_G0) := by
    rw [← hF_eq, ← hG_eq]
    exact hsep
  have hred := separation_reduce_linear hAF hBG a_F b_G a_F0 b_G0
  dsimp only at hred
  obtain ⟨lam, hB_eq, hsep_H⟩ := hred.mp hsep'
  let γ' := γ - lam * α
  let δ' := δ - lam * β
  have hmat0 : γ' • A + δ' • B = 0 := by
    calc γ' • A + δ' • B
        = (γ • A + δ • B) - lam • (α • A + β • B) := by
            ext i j; simp [γ', δ']; ring
      _ = B_G - lam • A_F := rfl
      _ = 0 := sub_eq_zero.mpr hB_eq
  have hH_id (x : Fin n → ℝ) :
      -lam * Matrix.inhomogQuad A_F a_F a_F0 x + Matrix.inhomogQuad B_G b_G b_G0 x =
        ((2 : ℝ) • (γ' • a + δ' • b)) ⬝ᵥ x + (γ' * a₀ + δ' * b₀) := by
    rw [neg_smul_add_eq_affine_of_eq_smul hB_eq]
    have hb_eq : b_G - lam • a_F = γ' • a + δ' • b := by ext i; simp [b_G, a_F, γ', δ']; ring
    have hb0_eq : b_G0 - lam * a_F0 = γ' * a₀ + δ' * b₀ := by dsimp [b_G0, a_F0, γ', δ']; ring
    rw [hb_eq, hb0_eq, Matrix.inhomogQuad_apply, Matrix.zero_mulVec, dotProduct_zero, zero_add,
      smul_dotProduct, smul_eq_mul]
  have hcomb_eq (x : Fin n → ℝ) :
      γ' * Matrix.inhomogQuad A a a₀ x + δ' * Matrix.inhomogQuad B b b₀ x =
        ((2 : ℝ) • (γ' • a + δ' • b)) ⬝ᵥ x + (γ' * a₀ + δ' * b₀) := by
    rw [smul_inhomogQuad_add, hmat0, Matrix.inhomogQuad_apply, Matrix.zero_mulVec, dotProduct_zero,
      zero_add, smul_dotProduct, smul_eq_mul]
  have hH_fun :
      (fun x : Fin n → ℝ ↦ -lam * Matrix.inhomogQuad A_F a_F a_F0 x +
          Matrix.inhomogQuad B_G b_G b_G0 x) =
        fun x ↦ ((2 : ℝ) • (γ' • a + δ' • b)) ⬝ᵥ x + (γ' * a₀ + δ' * b₀) :=
    funext hH_id
  have hsep_H' : Separates {x : Fin n → ℝ | Matrix.inhomogQuad A_F a_F a_F0 x = 0}
      (fun x ↦ ((2 : ℝ) • (γ' • a + δ' • b)) ⬝ᵥ x + (γ' * a₀ + δ' * b₀)) :=
    hH_fun ▸ hsep_H
  have hAF_ne : A_F ≠ 0 := by
    intro h0
    have hcont : Continuous (fun x : Fin n → ℝ ↦
        ((2 : ℝ) • (γ' • a + δ' • b)) ⬝ᵥ x + (γ' * a₀ + δ' * b₀)) := by
      simp only [dotProduct]; fun_prop
    have hdis := hsep_H'.not_isPreconnected hcont.continuousOn
    have hpre : IsPreconnected {x : Fin n → ℝ | Matrix.inhomogQuad A_F a_F a_F0 x = 0} := by
      rw [h0]; exact isPreconnected_affine_zeroSet a_F a_F0
    exact hdis hpre
  exact ⟨γ', δ', hAF_ne, by dsimp [γ', δ']; ring, hmat0, hsep_H', hcomb_eq⟩

/-- Linear-combination separation invariance for two non-affine quadratics: if both `f` and `g`
are non-affine quadratic functions (`A ≠ 0` and `B ≠ 0`), and a non-degenerate linear combination
`{γ f + δ g = 0}` separates `{α f + β g = 0}`, then `{f = 0}` and `{g = 0}` mutually separate
each other. -/
theorem two_sides_linear_comb_quad {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hAne : A ≠ 0) (hBne : B ≠ 0)
    (a b : Fin n → ℝ) (a₀ b₀ : ℝ) {α β γ δ : ℝ} (hdet : α * δ - β * γ ≠ 0)
    (hsep : Separates
      {x : Fin n → ℝ | α * Matrix.inhomogQuad A a a₀ x + β * Matrix.inhomogQuad B b b₀ x = 0}
      (fun x ↦ γ * Matrix.inhomogQuad A a a₀ x + δ * Matrix.inhomogQuad B b b₀ x)) :
    Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} (Matrix.inhomogQuad B b b₀) ∧
      Separates {x : Fin n → ℝ | Matrix.inhomogQuad B b b₀ x = 0} (Matrix.inhomogQuad A a a₀) := by
  let f := Matrix.inhomogQuad A a a₀
  let g := Matrix.inhomogQuad B b b₀
  let A_F := α • A + β • B
  let a_F := α • a + β • b
  let a_F0 := α * a₀ + β * b₀
  have hAF : A_F.IsSymm := isSymm_smul_add hA hB α β
  obtain ⟨γ', δ', _, hdet', hmat0, hsep_H, hcomb⟩ :=
    linear_comb_reduce_affine hA hB a b a₀ b₀ hsep
  let H : (Fin n → ℝ) → ℝ := fun x ↦ ((2 : ℝ) • (γ' • a + δ' • b)) ⬝ᵥ x + (γ' * a₀ + δ' * b₀)
  have hδ' : δ' ≠ 0 := by
    intro h0
    have hγ' : γ' = 0 := by
      have h' : γ' • A = 0 := by simpa [h0] using hmat0
      exact (smul_eq_zero.mp h').resolve_right hAne
    rw [h0, hγ'] at hdet'
    exact hdet (by linarith)
  have hdet_nz : α * δ' - β * γ' ≠ 0 := by rw [hdet']; exact hdet
  have hpert := separates_affine_perturbation hAF hsep_H (r := δ') (s := -β) hδ'
  have hfg_eq (x : Fin n → ℝ) :
      δ' * Matrix.inhomogQuad A_F a_F a_F0 x + (-β) * H x = (α * δ' - β * γ') * f x := by
    dsimp only [H]
    rw [← smul_inhomogQuad_add, ← hcomb x]
    change δ' * (α * f x + β * g x) + (-β) * (γ' * f x + δ' * g x) = _
    ring
  have hsep_f_H : Separates {x : Fin n → ℝ | f x = 0} H := by
    have hset : {x : Fin n → ℝ | δ' * Matrix.inhomogQuad A_F a_F a_F0 x + (-β) * H x = 0} =
        {x : Fin n → ℝ | f x = 0} := by
      ext x
      simp only [mem_ofPred_eq, hfg_eq x, mul_eq_zero, hdet_nz, false_or]
    rwa [hset] at hpert
  have hsep_fg : Separates {x : Fin n → ℝ | f x = 0} g := by
    have hg_comb (x : Fin n → ℝ) : g x = (-γ' / δ') * f x + δ'⁻¹ * H x := by
      dsimp only [H]
      rw [← hcomb x]
      change g x = (-γ' / δ') * f x + δ'⁻¹ * (γ' * f x + δ' * g x)
      field_simp [hδ']; ring
    have h1 := separates_linear_comb hsep_f_H (α := -γ' / δ') (β := δ'⁻¹) (γ := 1)
      (inv_ne_zero hδ') one_ne_zero
    simpa [hg_comb] using h1
  exact ⟨hsep_fg, mutual_separation_of_quad hA hB hBne a b a₀ b₀ hsep_fg⟩

/-- Linear-combination separation invariance when the first function is affine: if `f` is affine
(`A = 0`) and `{γ f + δ g = 0}` separates `{α f + β g = 0}` (`α δ - β γ ≠ 0`), then `g` must
be genuinely quadratic (`B ≠ 0`), `f` must be non-constant (`a ≠ 0`), and `{f = 0}` separates
`{g = 0}`. -/
theorem two_sides_linear_comb_affine_left {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hA0 : A = 0) (a b : Fin n → ℝ) (a₀ b₀ : ℝ)
    {α β γ δ : ℝ} (hdet : α * δ - β * γ ≠ 0)
    (hsep : Separates
      {x : Fin n → ℝ | α * Matrix.inhomogQuad A a a₀ x + β * Matrix.inhomogQuad B b b₀ x = 0}
      (fun x ↦ γ * Matrix.inhomogQuad A a a₀ x + δ * Matrix.inhomogQuad B b b₀ x)) :
    B ≠ 0 ∧ a ≠ 0 ∧
      Separates {x : Fin n → ℝ | Matrix.inhomogQuad B b b₀ x = 0} (Matrix.inhomogQuad A a a₀) := by
  have hA : A.IsSymm := hA0 ▸ Matrix.isSymm_zero
  let f := Matrix.inhomogQuad A a a₀
  let g := Matrix.inhomogQuad B b b₀
  let A_F := α • A + β • B
  let a_F := α • a + β • b
  let a_F0 := α * a₀ + β * b₀
  have hAF : A_F.IsSymm := isSymm_smul_add hA hB α β
  obtain ⟨γ', δ', hAF_ne, hdet', hmat0, hsep_H, hcomb⟩ :=
    linear_comb_reduce_affine hA hB a b a₀ b₀ hsep
  let H : (Fin n → ℝ) → ℝ := fun x ↦ ((2 : ℝ) • (γ' • a + δ' • b)) ⬝ᵥ x + (γ' * a₀ + δ' * b₀)
  have hBne : B ≠ 0 := by
    intro h0
    apply hAF_ne
    simp [hA0, h0]
  have hδ' : δ' = 0 := by
    have h' : δ' • B = 0 := by simpa [hA0] using hmat0
    exact (smul_eq_zero.mp h').resolve_right hBne
  have hβγ' : β * γ' ≠ 0 := by
    have heq : -(β * γ') = α * δ - β * γ := by simpa [hδ'] using hdet'
    intro h0
    apply hdet
    rw [← heq, h0, neg_zero]
  have hβ : β ≠ 0 := left_ne_zero_of_mul hβγ'
  have hγ' : γ' ≠ 0 := right_ne_zero_of_mul hβγ'
  have hH_f (x : Fin n → ℝ) : H x = γ' * f x := by
    dsimp only [H]
    rw [← hcomb x, hδ', zero_mul, add_zero]
  have ha_ne : a ≠ 0 := by
    intro ha0
    obtain ⟨⟨x, _, hx_pos⟩, ⟨y, _, hy_neg⟩⟩ := hsep_H.twoSidedSlater
    change 0 < H x at hx_pos
    change H y < 0 at hy_neg
    rw [hH_f x] at hx_pos
    rw [hH_f y] at hy_neg
    have hfx : f x = a₀ := by simp [f, hA0, ha0, Matrix.inhomogQuad_apply]
    have hfy : f y = a₀ := by simp [f, hA0, ha0, Matrix.inhomogQuad_apply]
    rw [hfx] at hx_pos
    rw [hfy] at hy_neg
    linarith
  have hpert := separates_affine_perturbation hAF hsep_H (r := γ') (s := -α) hγ'
  have hfg_eq (x : Fin n → ℝ) :
      γ' * Matrix.inhomogQuad A_F a_F a_F0 x + (-α) * H x = (β * γ') * g x := by
    rw [← smul_inhomogQuad_add, hH_f x]
    change γ' * (α * f x + β * g x) + (-α) * (γ' * f x) = _
    ring
  have hsep_g_H : Separates {x : Fin n → ℝ | g x = 0} H := by
    have hset : {x : Fin n → ℝ | γ' * Matrix.inhomogQuad A_F a_F a_F0 x + (-α) * H x = 0} =
        {x : Fin n → ℝ | g x = 0} := by
      ext x
      simp only [mem_ofPred_eq, hfg_eq x, mul_eq_zero, hβγ', false_or]
    rwa [hset] at hpert
  have hsep_gf : Separates {x : Fin n → ℝ | g x = 0} f := by
    have hf_comb (x : Fin n → ℝ) : f x = 0 * g x + γ'⁻¹ * H x := by
      rw [hH_f x, zero_mul, zero_add, inv_mul_cancel_left₀ hγ']
    have h1 := separates_linear_comb hsep_g_H (α := 0) (β := γ'⁻¹) (γ := 1)
      (inv_ne_zero hγ') one_ne_zero
    simpa [hf_comb] using h1
  exact ⟨hBne, ha_ne, hsep_gf⟩

/-- Linear-combination separation invariance when the second function is affine: if `g` is affine
(`B = 0`) and `{γ f + δ g = 0}` separates `{α f + β g = 0}` (`α δ - β γ ≠ 0`), then `f` must
be genuinely quadratic (`A ≠ 0`), `g` must be non-constant (`b ≠ 0`), and `{g = 0}` separates
`{f = 0}`. -/
theorem two_sides_linear_comb_affine_right {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB0 : B = 0) (a b : Fin n → ℝ) (a₀ b₀ : ℝ)
    {α β γ δ : ℝ} (hdet : α * δ - β * γ ≠ 0)
    (hsep : Separates
      {x : Fin n → ℝ | α * Matrix.inhomogQuad A a a₀ x + β * Matrix.inhomogQuad B b b₀ x = 0}
      (fun x ↦ γ * Matrix.inhomogQuad A a a₀ x + δ * Matrix.inhomogQuad B b b₀ x)) :
    A ≠ 0 ∧ b ≠ 0 ∧
      Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} (Matrix.inhomogQuad B b b₀) := by
  have hdet' : β * γ - α * δ ≠ 0 := fun h ↦ hdet (by linarith)
  have hsep' : Separates
      {x : Fin n → ℝ | β * Matrix.inhomogQuad B b b₀ x + α * Matrix.inhomogQuad A a a₀ x = 0}
      (fun x ↦ δ * Matrix.inhomogQuad B b b₀ x + γ * Matrix.inhomogQuad A a a₀ x) := by
    simpa only [add_comm] using hsep
  exact two_sides_linear_comb_affine_left hA hB0 b a b₀ a₀ hdet' hsep'

/-- Combined linear-combination separation invariance: whenever a non-degenerate linear
combination `{γ f + δ g = 0}` separates `{α f + β g = 0}` (`α δ - β γ ≠ 0`), both parts hold:
if both `f, g` are quadratic (`A ≠ 0, B ≠ 0`), then `{f = 0}` and `{g = 0}` mutually separate each
other; if one is affine (`A = 0` or `B = 0`), the other is non-affine quadratic and the affine
zero-level set separates the quadratic zero-level set. -/
theorem two_sides_linear_comb {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (a b : Fin n → ℝ) (a₀ b₀ : ℝ)
    {α β γ δ : ℝ} (hdet : α * δ - β * γ ≠ 0)
    (hsep : Separates
      {x : Fin n → ℝ | α * Matrix.inhomogQuad A a a₀ x + β * Matrix.inhomogQuad B b b₀ x = 0}
      (fun x ↦ γ * Matrix.inhomogQuad A a a₀ x + δ * Matrix.inhomogQuad B b b₀ x)) :
    (A ≠ 0 → B ≠ 0 →
      Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0} (Matrix.inhomogQuad B b b₀) ∧
      Separates {x : Fin n → ℝ | Matrix.inhomogQuad B b b₀ x = 0} (Matrix.inhomogQuad A a a₀)) ∧
    (A = 0 → B ≠ 0 ∧ a ≠ 0 ∧
      Separates {x : Fin n → ℝ | Matrix.inhomogQuad B b b₀ x = 0} (Matrix.inhomogQuad A a a₀)) ∧
    (B = 0 → A ≠ 0 ∧ b ≠ 0 ∧
      Separates {x : Fin n → ℝ | Matrix.inhomogQuad A a a₀ x = 0}
        (Matrix.inhomogQuad B b b₀)) :=
  ⟨fun hAne hBne ↦ two_sides_linear_comb_quad hA hB hAne hBne a b a₀ b₀ hdet hsep,
   fun hA0 ↦ two_sides_linear_comb_affine_left hB hA0 a b a₀ b₀ hdet hsep,
   fun hB0 ↦ two_sides_linear_comb_affine_right hA hB0 a b a₀ b₀ hdet hsep⟩

end LinearCombinations

/-! ### Non-Vacuity Witnesses for Corollaries  and
 -/

section NonVacuityWitnesses

/-- Non-vacuity witness for `separates_affine_iff_checkable`: on the 2D hyperbola
`example2F(x, y) = -x^2 + y^2 + 1` and separating hyperplane `{x = 0}` with nullspace matrix
`V = ![![0], ![1]]`, the checkable conditions `(a)–(c)` (and universal `∀ V` characterization)
are non-vacuously satisfied. -/
theorem checkable_nonvacuity_witness :
    let c : Fin 2 → ℝ := ![1, 0]
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let hAh := Matrix.isHermitian_iff_isSymm.mpr example2F_isSymm
    let w : Fin 1 → ℝ := Vᵀ *ᵥ (example2FMat *ᵥ (0 : Fin 2 → ℝ) + 0)
    c ≠ 0 ∧
      Matrix.IsNullspaceMatrix (Matrix.replicateRow (Fin 1) c) V ∧
      Function.Injective V.mulVec ∧
      Separates {p : Fin 2 → ℝ | Matrix.inhomogQuad example2FMat 0 1 p = 0}
        (fun p ↦ c ⬝ᵥ p + 0) ∧
      (Fintype.card {i : Fin 2 // hAh.eigenvalues i < 0} = 1 ∧
        (0 : Fin 2 → ℝ) ∈ Set.range example2FMat.mulVec ∧
        c ∈ Set.range example2FMat.mulVec ∧
        0 ≤ Vᵀ * example2FMat * V ∧
        w ∈ Set.range (Vᵀ * example2FMat * V).mulVec ∧
        0 < Matrix.inhomogQuad example2FMat 0 1 0 -
          w ⬝ᵥ (Vᵀ * example2FMat * V).pinv *ᵥ w) := by
  intro c V hAh w
  have hc : c ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [c] at this
  have hV : Matrix.IsNullspaceMatrix (Matrix.replicateRow (Fin 1) c) V := by
    rw [Matrix.isNullspaceMatrix_iff]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Fin.sum_univ_two, c, V]
    · have hx0 : x 0 = 0 := by
        have := congrFun hx 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c] using this
      refine ⟨![x 1], ?_⟩
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, V, hx0]
      · simp [Matrix.mulVec, dotProduct, V]
  have hVinj : Function.Injective V.mulVec := by
    intro u₁ u₂ hu
    ext j
    fin_cases j
    simpa [Matrix.mulVec, dotProduct, V] using congrFun hu 1
  have hsep : Separates {p : Fin 2 → ℝ | Matrix.inhomogQuad example2FMat 0 1 p = 0}
      (fun p ↦ c ⬝ᵥ p + 0) := by
    rw [separates_zeroSet_iff]
    refine ⟨?_, ![-1, 0], ?_, ![1, 0], ?_, ?_⟩
    · ext p
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hf hc0
      have hp0 : p 0 = 0 := by simpa [c, dotProduct, Fin.sum_univ_two] using hc0
      have hf' : -(p 0) ^ 2 + (p 1) ^ 2 + 1 = 0 := by
        rwa [← example2F_def, example2F_apply] at hf
      rw [hp0] at hf'
      nlinarith [sq_nonneg (p 1)]
    · rw [mem_ofPred_eq, ← example2F_def, example2F_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · rw [mem_ofPred_eq, ← example2F_def, example2F_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · simp only [c, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hchk := (separates_affine_iff_checkable_of_basis example2F_isSymm 0 1 hc 0 hV).mp hsep
  have hw0 : w = 0 := by
    ext j; fin_cases j
    simp [w]
  have hbranch : Fintype.card {i : Fin 2 // hAh.eigenvalues i < 0} = 1 ∧
      (0 : Fin 2 → ℝ) ∈ Set.range example2FMat.mulVec ∧
      c ∈ Set.range example2FMat.mulVec ∧
      0 ≤ Vᵀ * example2FMat * V ∧
      w ∈ Set.range (Vᵀ * example2FMat * V).mulVec ∧
      0 < Matrix.inhomogQuad example2FMat 0 1 0 -
        w ⬝ᵥ (Vᵀ * example2FMat * V).pinv *ᵥ w := by
    rcases hchk with hpos_branch | hneg_branch
    · refine ⟨hpos_branch.1, hpos_branch.2.1, hpos_branch.2.2.1, hpos_branch.2.2.2.1,
        ?_, ?_⟩
      · simpa [w] using hpos_branch.2.2.2.2.1
      · simp [hw0, Matrix.inhomogQuad_apply]
    · exfalso
      have hlt := hneg_branch.2.2.2.2.2
      simp only [neg_zero, zero_div, zero_smul] at hlt
      change Matrix.inhomogQuad example2FMat 0 1 0 -
        w ⬝ᵥ (Vᵀ * example2FMat * V).pinv *ᵥ w < 0 at hlt
      rw [hw0, Matrix.mulVec_zero, dotProduct_zero, sub_zero] at hlt
      simp only [Matrix.inhomogQuad_apply, Matrix.mulVec_zero, dotProduct_zero, zero_add] at hlt
      norm_num at hlt
  exact ⟨hc, hV, hVinj, hsep, hbranch⟩

/-- Non-vacuity witness for `two_sides_linear_comb_quad`: taking `f = example2F`,
`g = example2G`, and coefficients `(1, 1, 1, -1)` (`1 * (-1) - 1 * 1 = -2 ≠ 0`), `{f - g = 0}`
separates `{f + g = 0}`, satisfying all hypotheses of `two_sides_linear_comb_quad` with
`A ≠ 0` and `B ≠ 0`. -/
theorem two_sides_linear_comb_quad_witness :
    ((1 : ℝ) * (-1) - 1 * 1 ≠ 0) ∧
      example2FMat ≠ 0 ∧ example2GMat ≠ 0 ∧
      Separates {p : Fin 2 → ℝ | 1 * example2F p + 1 * example2G p = 0}
        (fun p ↦ 1 * example2F p + (-1) * example2G p) := by
  refine ⟨by norm_num, example2F_mat_ne_zero, example2G_mat_ne_zero, ?_⟩
  rw [separates_zeroSet_iff]
  have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ![(1 + Real.sqrt 5) / 2, 0], ?_, ![(1 - Real.sqrt 5) / 2, 0], ?_, ?_⟩
  · ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
      example2F_apply, example2G_apply]
    intro hsum hdiff
    have hp0 : p 0 = 0 := by linarith
    rw [hp0] at hsum
    nlinarith [sq_nonneg (p 1)]
  · simp only [mem_ofPred_eq, example2F_apply, example2G_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith [hsqrt5]
  · simp only [mem_ofPred_eq, example2F_apply, example2G_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith [hsqrt5]
  · simp only [example2F_apply, example2G_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hprod :
        (1 * (-((1 + Real.sqrt 5) / 2) ^ 2 + 0 ^ 2 + 1) +
          -1 * (-((1 + Real.sqrt 5) / 2) ^ 2 + 0 ^ 2 + 2 * ((1 + Real.sqrt 5) / 2) + 1)) *
        (1 * (-((1 - Real.sqrt 5) / 2) ^ 2 + 0 ^ 2 + 1) +
          -1 * (-((1 - Real.sqrt 5) / 2) ^ 2 + 0 ^ 2 + 2 * ((1 - Real.sqrt 5) / 2) + 1)) =
        -4 := by
      have h1 : (-(1 + Real.sqrt 5)) * (-(1 - Real.sqrt 5)) = 1 - Real.sqrt 5 ^ 2 := by ring
      rw [hsqrt5] at h1
      linarith
    rw [hprod]
    norm_num

/-- Non-vacuity witness for `two_sides_linear_comb_affine_left`: for the affine function
`f(x, y) = x` (`A = 0`) and quadratic `g = example2F` (`B ≠ 0`), `{2 f + g = 0}` separates
`{f + g = 0}` (`1 * 1 - 1 * 2 = -1 ≠ 0`), exercising `two_sides_linear_comb_affine_left` to
conclude `{f = 0}` separates `{g = 0}`. -/
theorem two_sides_linear_comb_affine_witness :
    let f : (Fin 2 → ℝ) → ℝ := Matrix.inhomogQuad (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 0] 0
    let g : (Fin 2 → ℝ) → ℝ := Matrix.inhomogQuad example2FMat 0 1
    ((1 : ℝ) * 1 - 1 * 2 ≠ 0) ∧
      Separates {p : Fin 2 → ℝ | 1 * f p + 1 * g p = 0} (fun p ↦ 2 * f p + 1 * g p) ∧
      Separates {p : Fin 2 → ℝ | g p = 0} f := by
  intro f g
  have hf_eval (p : Fin 2 → ℝ) : f p = p 0 := by
    simp [f, Matrix.inhomogQuad_apply, dotProduct, Fin.sum_univ_two]
  have hg_eval (p : Fin 2 → ℝ) : g p = -(p 0) ^ 2 + (p 1) ^ 2 + 1 := by
    dsimp only [g]
    rw [← example2F_def, example2F_apply]
  have hsep : Separates {p : Fin 2 → ℝ | 1 * f p + 1 * g p = 0} (fun p ↦ 2 * f p + 1 * g p) := by
    rw [separates_zeroSet_iff]
    have hsqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    refine ⟨?_, ![(1 + Real.sqrt 5) / 2, 0], ?_, ![(1 - Real.sqrt 5) / 2, 0], ?_, ?_⟩
    · ext p
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
        hf_eval, hg_eval]
      intro hF hG
      have hp0 : p 0 = 0 := by linarith
      rw [hp0] at hF
      nlinarith [sq_nonneg (p 1)]
    · simp only [mem_ofPred_eq, hf_eval, hg_eval, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hsqrt5]
    · simp only [mem_ofPred_eq, hf_eval, hg_eval, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [hsqrt5]
    · simp only [hf_eval, hg_eval, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hprod :
          (2 * ((1 + Real.sqrt 5) / 2) + 1 * (-((1 + Real.sqrt 5) / 2) ^ 2 + 0 ^ 2 + 1)) *
          (2 * ((1 - Real.sqrt 5) / 2) + 1 * (-((1 - Real.sqrt 5) / 2) ^ 2 + 0 ^ 2 + 1)) =
          -1 := by
        nlinarith [hsqrt5]
      rw [hprod]
      norm_num
  have hres := two_sides_linear_comb_affine_left example2F_isSymm rfl ![1 / 2, 0] 0 0 1
    (by norm_num : (1 : ℝ) * 1 - 1 * 2 ≠ 0) hsep
  exact ⟨by norm_num, hsep, hres.2.2⟩

end NonVacuityWitnesses

end Papers.arxiv_2012_10308
