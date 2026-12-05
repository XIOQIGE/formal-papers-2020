module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Hua Sun, Mingyue Ji, Daniela
   Tuninetti, Giuseppe Caire, "Cache-aided General Linear Function Retrieval", arXiv:2012.14394
   (v1), https://arxiv.org/abs/2012.14394v1, DOI: https://doi.org/10.3390/e23010025. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14394.ComparisonsAndExample
public import Papers.arxiv_2012_14394.GroupingAndDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Achievability Theorem and Joint Non-Vacuity Instantiation

Lifts the finite-length caching protocols from `GroupingAndDivision` to exact rational normalized
memory-load achievability (`IsNormalizedAchievable`) and arbitrary real asymptotic normalized
memory-load achievability (`IsAsymptoticNormalizedAchievable`) for both memory regimes of Theorem 1
in Kai Wan, Hua Sun, Mingyue Ji, Daniela Tuninetti, and Giuseppe Caire, *Cache-aided General Linear
Function Retrieval* (`arXiv:2012.14394v1`), and verifies joint non-vacuity on the binary field
`ZMod 2`.

## Main declarations

- `Papers.arxiv_2012_14394.main_achievable_case1_rat`: exact rational Theorem 1, first memory
  regime (`μ = α (g - 1) / g + (1 - α) g / (g + 1)`).
- `Papers.arxiv_2012_14394.main_achievable_case2_rat`: exact rational Theorem 1, second memory
  regime (`μ = α (K - 1) / K + (1 - α)`).
- `Papers.arxiv_2012_14394.main_achievable_scheme_rat`: combined exact rational Theorem 1.
- `Papers.arxiv_2012_14394.main_achievable_case1`,
  `Papers.arxiv_2012_14394.main_achievable_case2`,
  `Papers.arxiv_2012_14394.main_achievable_scheme`: asymptotic real Theorem 1 for all
  `α ∈ [0, 1]` and `λ ≥ 0`.
- `Papers.arxiv_2012_14394.joint_nonvacuity_example1_zmod2`: concrete non-vacuity check on
  `ZMod 2` linking Theorem 1, Remark 5 strict baseline improvement, and zero conditional entropy.

## Source correspondence

- `arxiv_revised_manuscript_entropy_cachefunction_v5.tex`:
  Section III (`thm:main achievable scheme`, eqs. `(18)`–`(21)`), Remark 5
  (`rem:better than baseline`), and Appendix A (`app:achieve`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_14394

section RationalMainTheorem

private lemma mul_den_eq_num_rat {q : ℚ} (hq : 0 ≤ q) :
    let q' : ℚ≥0 := ⟨q, hq⟩
    q * (q'.den : ℚ) = (q'.num : ℚ) := by
  intro q'
  have h1 : (q' : ℚ≥0) * (q'.den : ℚ≥0) = (q'.num : ℚ≥0) := NNRat.mul_den_eq_num q'
  have h2 : ((q' : ℚ≥0) : ℚ) * (q'.den : ℚ) = (q'.num : ℚ) := by exact_mod_cast h1
  simpa [q'] using h2

/-- Exact rational Theorem 1, first memory regime: for `1 ≤ g`, rational `α ∈ [0, 1]`,
rational `λ ≥ 0`, and `μ = α (g - 1) / g + (1 - α) g / (g + 1)`, `rhoAchCase1 K g α λ` is
normalized-achievable over any field `F`. -/
theorem main_achievable_case1_rat {K g : ℕ} (hg : 1 ≤ g)
    {α lam : ℚ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam)
    {F : Type*} [Field F] :
    let μ : ℝ := (α : ℝ) * ((g : ℝ) - 1) / (g : ℝ) +
      (1 - (α : ℝ)) * (g : ℝ) / ((g + 1 : ℕ) : ℝ)
    IsNormalizedAchievable K μ (lam : ℝ) (rhoAchCase1 K g (α : ℝ) (lam : ℝ)) F := by
  intro μ
  let α' : ℚ≥0 := ⟨α, hα0⟩
  let β' : ℚ≥0 := ⟨1 - α, sub_nonneg.mpr hα1⟩
  let lam' : ℚ≥0 := ⟨lam, hlam⟩
  let D : ℕ := α'.den * β'.den * lam'.den * g * (g + 1)
  have hD_pos : 0 < D := by
    have h1 := α'.den_pos
    have h2 := β'.den_pos
    have h3 := lam'.den_pos
    have h4 : 0 < g + 1 := Nat.succ_pos g
    positivity
  let b₁ : ℕ := α'.num * β'.den * lam'.den * (g + 1)
  let b₂ : ℕ := β'.num * α'.den * lam'.den * g
  let L : ℕ := lam'.num * α'.den * β'.den * g * (g + 1)
  let F_len : ℕ := g * b₁ + (g + 1) * b₂
  let M : ℕ := (g - 1) * b₁ + g * b₂
  have hα_den : α * (α'.den : ℚ) = (α'.num : ℚ) := mul_den_eq_num_rat hα0
  have hβ_den : (1 - α) * (β'.den : ℚ) = (β'.num : ℚ) :=
    mul_den_eq_num_rat (sub_nonneg.mpr hα1)
  have hlam_den : lam * (lam'.den : ℚ) = (lam'.num : ℚ) := mul_den_eq_num_rat hlam
  have hg_pos_q : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg
  have hg1_pos_q : (0 : ℚ) < ((g + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos g)
  have hb1_q : (b₁ : ℚ) = (α / (g : ℚ)) * (D : ℚ) := by
    dsimp [b₁, D]
    push_cast
    rw [← hα_den]
    field_simp [hg_pos_q.ne']
  have hb2_q : (b₂ : ℚ) = ((1 - α) / ((g + 1 : ℕ) : ℚ)) * (D : ℚ) := by
    dsimp [b₂, D]
    push_cast
    rw [← hβ_den]
    field_simp [hg1_pos_q.ne']
  have hF_eq_D : F_len = D := by
    have hFq : (F_len : ℚ) = (D : ℚ) := by
      dsimp [F_len]
      push_cast
      rw [hb1_q, hb2_q]
      field_simp [hg_pos_q.ne', hg1_pos_q.ne']
      push_cast
      ring
    exact_mod_cast hFq
  have hF_pos : 0 < F_len := hF_eq_D ▸ hD_pos
  have hb1_r : (b₁ : ℝ) = ((α : ℝ) / (g : ℝ)) * (F_len : ℝ) := by
    rw [hF_eq_D]
    exact_mod_cast hb1_q
  have hb2_r : (b₂ : ℝ) = ((1 - (α : ℝ)) / ((g + 1 : ℕ) : ℝ)) * (F_len : ℝ) := by
    rw [hF_eq_D]
    exact_mod_cast hb2_q
  have hL_q : (L : ℚ) = lam * (D : ℚ) := by
    dsimp [L, D]
    push_cast
    rw [← hlam_den]
    ring
  have hL_r : (L : ℝ) = (lam : ℝ) * (F_len : ℝ) := by
    rw [hF_eq_D]
    exact_mod_cast hL_q
  have hM_r : (M : ℝ) = μ * (F_len : ℝ) := by
    dsimp [M, μ]
    have hg1 : 1 ≤ g := hg
    rw [Nat.cast_add, Nat.cast_mul (g - 1) b₁, Nat.cast_mul g b₂, hb1_r, hb2_r,
      Nat.cast_sub hg1, Nat.cast_one]
    have hg0 : (g : ℝ) ≠ 0 := by positivity
    have hg1_ne : ((g + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hg0, hg1_ne]
  have hF_nonneg : (0 : ℝ) ≤ (F_len : ℝ) := Nat.cast_nonneg F_len
  rw [rhoAchCase1_def]
  by_cases hcond : (ceilDiv K g : ℝ) * (lam : ℝ) ≤ (α : ℝ) / (g : ℝ)
  · simp only [hcond, ↓reduceIte]
    have hle : ceilDiv K g * L ≤ b₁ := by
      have hle_r : ((ceilDiv K g * L : ℕ) : ℝ) ≤ (b₁ : ℝ) := by
        push_cast
        rw [hL_r, hb1_r]
        nlinarith [mul_le_mul_of_nonneg_right hcond hF_nonneg]
      exact_mod_cast hle_r
    let R : ℕ := ceilDiv K g * L
    have hR_r : (R : ℝ) = ((ceilDiv K g : ℝ) * (lam : ℝ)) * (F_len : ℝ) := by
      dsimp [R]
      push_cast
      rw [hL_r]
      ring
    exact ⟨F_len, M, L, R, hF_pos, hM_r, hL_r, hR_r, case1_ge_achievable hg hle⟩
  · simp only [hcond, ↓reduceIte]
    have hrho1_r : ((b₁ + min (ceilDiv K (g + 1) * L) b₂ : ℕ) : ℝ) =
        rho1 K g (α : ℝ) (lam : ℝ) * (F_len : ℝ) := by
      rw [Nat.cast_add, Nat.cast_min, Nat.cast_mul (ceilDiv K (g + 1)) L,
        hb1_r, hb2_r, hL_r, rho1_def]
      have hmin : min ((ceilDiv K (g + 1) : ℝ) * ((lam : ℝ) * (F_len : ℝ)))
          (((1 - (α : ℝ)) / ((g + 1 : ℕ) : ℝ)) * (F_len : ℝ)) =
          min ((ceilDiv K (g + 1) : ℝ) * (lam : ℝ))
            ((1 - (α : ℝ)) / ((g + 1 : ℕ) : ℝ)) * (F_len : ℝ) := by
        rw [← mul_assoc ((ceilDiv K (g + 1) : ℝ)) (lam : ℝ) (F_len : ℝ)]
        exact (min_mul_of_nonneg _ _ hF_nonneg).symm
      rw [hmin]
      ring
    have hrho2_r :
        ((ceilDiv K g * min b₁ L + min (ceilDiv K (g + 1) * (L - b₁)) b₂ : ℕ) : ℝ) =
          rho2 K g (α : ℝ) (lam : ℝ) * (F_len : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul (ceilDiv K g) (min b₁ L), Nat.cast_min, Nat.cast_min,
        Nat.cast_mul (ceilDiv K (g + 1)) (L - b₁), rho2_def]
      have hsub_r : ((L - b₁ : ℕ) : ℝ) = max ((lam : ℝ) - (α : ℝ) / (g : ℝ)) 0 * (F_len : ℝ) := by
        by_cases hLb : b₁ ≤ L
        · rw [Nat.cast_sub hLb, hL_r, hb1_r]
          have hsub_nn : 0 ≤ (lam : ℝ) - (α : ℝ) / (g : ℝ) := by
            have hle_r : (b₁ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLb
            rw [hb1_r, hL_r] at hle_r
            have hF_pos_r : (0 : ℝ) < (F_len : ℝ) := Nat.cast_pos.mpr hF_pos
            linarith [le_of_mul_le_mul_right hle_r hF_pos_r]
          rw [max_eq_left hsub_nn]
          ring
        · have hLb' : L ≤ b₁ := Nat.le_of_not_ge hLb
          rw [Nat.sub_eq_zero_of_le hLb', Nat.cast_zero]
          have hsub_np : (lam : ℝ) - (α : ℝ) / (g : ℝ) ≤ 0 := by
            have hle_r : (L : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hLb'
            rw [hb1_r, hL_r] at hle_r
            have hF_pos_r : (0 : ℝ) < (F_len : ℝ) := Nat.cast_pos.mpr hF_pos
            linarith [le_of_mul_le_mul_right hle_r hF_pos_r]
          rw [max_eq_right hsub_np, zero_mul]
      rw [hb1_r, hb2_r, hL_r, hsub_r]
      have hmin1 : min (((α : ℝ) / (g : ℝ)) * (F_len : ℝ)) ((lam : ℝ) * (F_len : ℝ)) =
          min ((α : ℝ) / (g : ℝ)) (lam : ℝ) * (F_len : ℝ) :=
        (min_mul_of_nonneg _ _ hF_nonneg).symm
      have hmin2 : min ((ceilDiv K (g + 1) : ℝ) * (max ((lam : ℝ) - (α : ℝ) / (g : ℝ)) 0 *
          (F_len : ℝ))) (((1 - (α : ℝ)) / ((g + 1 : ℕ) : ℝ)) * (F_len : ℝ)) =
          min ((ceilDiv K (g + 1) : ℝ) * max ((lam : ℝ) - (α : ℝ) / (g : ℝ)) 0)
            ((1 - (α : ℝ)) / ((g + 1 : ℕ) : ℝ)) * (F_len : ℝ) := by
        rw [← mul_assoc (ceilDiv K (g + 1) : ℝ) _ (F_len : ℝ)]
        exact (min_mul_of_nonneg _ _ hF_nonneg).symm
      rw [hmin1, hmin2]
      ring
    rcases le_total (rho1 K g (α : ℝ) (lam : ℝ)) (rho2 K g (α : ℝ) (lam : ℝ)) with h12 | h21
    · rw [min_eq_left h12]
      exact ⟨F_len, M, L, b₁ + min (ceilDiv K (g + 1) * L) b₂, hF_pos, hM_r, hL_r, hrho1_r,
        case1_rho1_achievable hg⟩
    · rw [min_eq_right h21]
      exact ⟨F_len, M, L, ceilDiv K g * min b₁ L + min (ceilDiv K (g + 1) * (L - b₁)) b₂,
        hF_pos, hM_r, hL_r, hrho2_r, case1_rho2_achievable hg⟩

/-- Exact rational Theorem 1, second memory regime: for `0 < K`, rational `α ∈ [0, 1]`,
rational `λ ≥ 0`, and `μ = α (K - 1) / K + (1 - α)`, `rhoAchCase2 K α λ` is normalized-achievable
over any ring `F`. -/
theorem main_achievable_case2_rat {K : ℕ} (hK : 0 < K)
    {α lam : ℚ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam)
    {F : Type*} [Ring F] :
    let μ : ℝ := (α : ℝ) * ((K : ℝ) - 1) / (K : ℝ) + (1 - (α : ℝ))
    IsNormalizedAchievable K μ (lam : ℝ) (rhoAchCase2 K (α : ℝ) (lam : ℝ)) F := by
  intro μ
  let α' : ℚ≥0 := ⟨α, hα0⟩
  let β' : ℚ≥0 := ⟨1 - α, sub_nonneg.mpr hα1⟩
  let lam' : ℚ≥0 := ⟨lam, hlam⟩
  let D : ℕ := α'.den * β'.den * lam'.den * K
  have hD_pos : 0 < D := by
    have h1 := α'.den_pos
    have h2 := β'.den_pos
    have h3 := lam'.den_pos
    positivity
  let b₁ : ℕ := α'.num * β'.den * lam'.den
  let b₂ : ℕ := β'.num * α'.den * lam'.den * K
  let L : ℕ := lam'.num * α'.den * β'.den * K
  let F_len : ℕ := K * b₁ + b₂
  let M : ℕ := (K - 1) * b₁ + b₂
  have hα_den : α * (α'.den : ℚ) = (α'.num : ℚ) := mul_den_eq_num_rat hα0
  have hβ_den : (1 - α) * (β'.den : ℚ) = (β'.num : ℚ) :=
    mul_den_eq_num_rat (sub_nonneg.mpr hα1)
  have hlam_den : lam * (lam'.den : ℚ) = (lam'.num : ℚ) := mul_den_eq_num_rat hlam
  have hK_pos_q : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK
  have hb1_q : (b₁ : ℚ) = (α / (K : ℚ)) * (D : ℚ) := by
    dsimp [b₁, D]
    push_cast
    rw [← hα_den]
    field_simp [hK_pos_q.ne']
  have hb2_q : (b₂ : ℚ) = (1 - α) * (D : ℚ) := by
    dsimp [b₂, D]
    push_cast
    rw [← hβ_den]
    ring
  have hF_eq_D : F_len = D := by
    have hFq : (F_len : ℚ) = (D : ℚ) := by
      dsimp [F_len]
      push_cast
      rw [hb1_q, hb2_q]
      field_simp [hK_pos_q.ne']
      ring
    exact_mod_cast hFq
  have hF_pos : 0 < F_len := hF_eq_D ▸ hD_pos
  have hb1_r : (b₁ : ℝ) = ((α : ℝ) / (K : ℝ)) * (F_len : ℝ) := by
    rw [hF_eq_D]
    exact_mod_cast hb1_q
  have hb2_r : (b₂ : ℝ) = (1 - (α : ℝ)) * (F_len : ℝ) := by
    rw [hF_eq_D]
    exact_mod_cast hb2_q
  have hL_r : (L : ℝ) = (lam : ℝ) * (F_len : ℝ) := by
    rw [hF_eq_D]
    have hLq : (L : ℚ) = lam * (D : ℚ) := by
      dsimp [L, D]
      push_cast
      rw [← hlam_den]
      ring
    exact_mod_cast hLq
  have hM_r : (M : ℝ) = μ * (F_len : ℝ) := by
    dsimp [M, μ]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hK, Nat.cast_one, hb1_r, hb2_r]
    have hK0 : (K : ℝ) ≠ 0 := by positivity
    field_simp [hK0]
  have hR_r : ((min b₁ L : ℕ) : ℝ) = rhoAchCase2 K (α : ℝ) (lam : ℝ) * (F_len : ℝ) := by
    rw [Nat.cast_min, rhoAchCase2_def, hb1_r, hL_r]
    exact (min_mul_of_nonneg _ _ (Nat.cast_nonneg F_len)).symm
  exact ⟨F_len, M, L, min b₁ L, hF_pos, hM_r, hL_r, hR_r, case2_achievable⟩

/-- Combined exact rational Theorem 1 (`thm:main achievable scheme`). -/
theorem main_achievable_scheme_rat {K : ℕ} (hK : 0 < K)
    {α lam : ℚ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam)
    {F : Type*} [Field F] :
    (∀ g : ℕ, 1 ≤ g → g < K →
      IsNormalizedAchievable K
        ((α : ℝ) * ((g : ℝ) - 1) / (g : ℝ) + (1 - (α : ℝ)) * (g : ℝ) / ((g + 1 : ℕ) : ℝ))
        (lam : ℝ) (rhoAchCase1 K g (α : ℝ) (lam : ℝ)) F) ∧
    IsNormalizedAchievable K
      ((α : ℝ) * ((K : ℝ) - 1) / (K : ℝ) + (1 - (α : ℝ)))
      (lam : ℝ) (rhoAchCase2 K (α : ℝ) (lam : ℝ)) F :=
  ⟨fun _ hg _ ↦ main_achievable_case1_rat hg hα0 hα1 hlam,
    main_achievable_case2_rat hK hα0 hα1 hlam⟩

end RationalMainTheorem

section RealMainTheorem

private lemma exists_rat_between_le_one {α δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ αq : ℚ, α ≤ (αq : ℝ) ∧ (αq : ℝ) ≤ 1 ∧ (αq : ℝ) ≤ α + δ := by
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · exact ⟨(1 : ℚ), by norm_num, by norm_num, by norm_num; linarith⟩
  · obtain ⟨αq, hlo, hhi⟩ := exists_rat_btwn (lt_min hlt (lt_add_of_pos_right α hδ))
    exact ⟨αq, le_of_lt hlo, le_of_lt (lt_of_lt_of_le hhi (min_le_left _ _)),
      le_of_lt (lt_of_lt_of_le hhi (min_le_right _ _))⟩

private lemma exists_rat_above {x δ : ℝ} (hδ : 0 < δ) :
    ∃ xq : ℚ, x ≤ (xq : ℝ) ∧ (xq : ℝ) ≤ x + δ := by
  obtain ⟨xq, hlo, hhi⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
  exact ⟨xq, le_of_lt hlo, le_of_lt hhi⟩

private lemma mu_case1_anti {g : ℕ} (hg : 1 ≤ g) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    α₂ * ((g : ℝ) - 1) / (g : ℝ) + (1 - α₂) * (g : ℝ) / ((g + 1 : ℕ) : ℝ) ≤
      α₁ * ((g : ℝ) - 1) / (g : ℝ) + (1 - α₁) * (g : ℝ) / ((g + 1 : ℕ) : ℝ) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hg1_pos : (0 : ℝ) < ((g + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos g)
  have hcast : ((g + 1 : ℕ) : ℝ) = (g : ℝ) + 1 := by push_cast; ring
  have hdiff :
      (α₁ * ((g : ℝ) - 1) / (g : ℝ) + (1 - α₁) * (g : ℝ) / ((g + 1 : ℕ) : ℝ)) -
        (α₂ * ((g : ℝ) - 1) / (g : ℝ) + (1 - α₂) * (g : ℝ) / ((g + 1 : ℕ) : ℝ)) =
        (α₂ - α₁) / ((g : ℝ) * ((g : ℝ) + 1)) := by
    rw [hcast]
    field_simp [hg_pos.ne', (by linarith : (g : ℝ) + 1 ≠ 0)]
    ring
  have hnn : 0 ≤ (α₂ - α₁) / ((g : ℝ) * ((g : ℝ) + 1)) :=
    div_nonneg (sub_nonneg.mpr hα) (by positivity)
  linarith

private lemma mu_case2_anti {K : ℕ} (hK : 0 < K) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    α₂ * ((K : ℝ) - 1) / (K : ℝ) + (1 - α₂) ≤
      α₁ * ((K : ℝ) - 1) / (K : ℝ) + (1 - α₁) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdiff :
      (α₁ * ((K : ℝ) - 1) / (K : ℝ) + (1 - α₁)) -
        (α₂ * ((K : ℝ) - 1) / (K : ℝ) + (1 - α₂)) =
        (α₂ - α₁) / (K : ℝ) := by
    field_simp [hK_pos.ne']
    ring
  have hnn : 0 ≤ (α₂ - α₁) / (K : ℝ) := div_nonneg (sub_nonneg.mpr hα) hK_pos.le
  linarith

/-- Real asymptotic Theorem 1 (`thm:main achievable scheme`, Case 1): for any `0 < K`, `1 ≤ g`, real
`α ∈ [0, 1]`, real `λ ≥ 0`, and `μ = α (g - 1) / g + (1 - α) g / (g + 1)`, `rhoAchCase1 K g α λ`
is asymptotically normalized-achievable over any field `F`. -/
theorem main_achievable_case1 {K g : ℕ} (hK : 0 < K) (hg : 1 ≤ g)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam)
    {F : Type*} [Field F] :
    let μ : ℝ := α * ((g : ℝ) - 1) / (g : ℝ) + (1 - α) * (g : ℝ) / ((g + 1 : ℕ) : ℝ)
    IsAsymptoticNormalizedAchievable K μ lam (rhoAchCase1 K g α lam) F := by
  intro μ ε hε
  let M_K : ℕ := max 1 (ceilDiv K g + ceilDiv K (g + 1) + 1)
  have hMK_pos : (0 : ℝ) < (M_K : ℝ) := by positivity
  let δ : ℝ := ε / (2 * (M_K : ℝ))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hceil_g_le : (ceilDiv K g : ℝ) ≤ (M_K : ℝ) := by
    have : ceilDiv K g ≤ M_K := le_trans (by omega) (le_max_right 1 _)
    exact_mod_cast this
  have hceil_g1_le : (ceilDiv K (g + 1) : ℝ) ≤ (M_K : ℝ) := by
    have : ceilDiv K (g + 1) ≤ M_K := le_trans (by omega) (le_max_right 1 _)
    exact_mod_cast this
  have hceils_sum : ((ceilDiv K g : ℝ) + (ceilDiv K (g + 1) : ℝ)) * δ ≤ ε / 2 := by
    have h1 : (ceilDiv K g : ℝ) + (ceilDiv K (g + 1) : ℝ) ≤ (M_K : ℝ) := by
      have : ceilDiv K g + ceilDiv K (g + 1) ≤ M_K := le_trans (by omega) (le_max_right 1 _)
      exact_mod_cast this
    calc
      ((ceilDiv K g : ℝ) + (ceilDiv K (g + 1) : ℝ)) * δ
        ≤ (M_K : ℝ) * (ε / (2 * (M_K : ℝ))) := mul_le_mul_of_nonneg_right h1 hδ_pos.le
      _ = ε / 2 := by field_simp [hMK_pos.ne']
  obtain ⟨αq, hαq_ge, hαq_le1, hαq_ub⟩ := exists_rat_between_le_one hα0 hα1 hδ_pos
  obtain ⟨lamq, hlamq_ge, hlamq_ub⟩ := exists_rat_above hδ_pos
  have hαq0 : (0 : ℚ) ≤ αq := by exact_mod_cast le_trans hα0 hαq_ge
  have hαq1 : αq ≤ 1 := by exact_mod_cast hαq_le1
  have hlamq0 : (0 : ℚ) ≤ lamq := by exact_mod_cast le_trans hlam hlamq_ge
  obtain ⟨F_len, M, L, R, hF_pos, hM_eq, hL_eq, hR_eq, hAch⟩ :=
    main_achievable_case1_rat (K := K) (g := g) hg hαq0 hαq1 hlamq0 (F := F)
  have hF_nonneg : (0 : ℝ) ≤ (F_len : ℝ) := Nat.cast_nonneg F_len
  have hM_le : (M : ℝ) ≤ μ * (F_len : ℝ) := by
    rw [hM_eq]
    exact mul_le_mul_of_nonneg_right (mu_case1_anti hg hαq_ge) hF_nonneg
  have hL_ge : lam * (F_len : ℝ) ≤ (L : ℝ) := by
    rw [hL_eq]
    exact mul_le_mul_of_nonneg_right hlamq_ge hF_nonneg
  have hrho_bound : rhoAchCase1 K g (αq : ℝ) (lamq : ℝ) ≤ rhoAchCase1 K g α lam + ε := by
    by_cases hcond : (ceilDiv K g : ℝ) * lam ≤ α / (g : ℝ)
    · have hrhs : rhoAchCase1 K g α lam = (ceilDiv K g : ℝ) * lam := by
        simp only [rhoAchCase1_def, hcond, ↓reduceIte]
      rw [hrhs]
      have h1 := rhoAchCase1_le_ceilDiv_mul_lam K hg (αq : ℝ) (lamq : ℝ)
      have h2 : (ceilDiv K g : ℝ) * (lamq : ℝ) ≤ (ceilDiv K g : ℝ) * (lam + δ) :=
        mul_le_mul_of_nonneg_left hlamq_ub (Nat.cast_nonneg _)
      have h3 : (ceilDiv K g : ℝ) * δ ≤ ε / 2 := by
        have hnn : 0 ≤ (ceilDiv K (g + 1) : ℝ) * δ := by positivity
        linarith
      linarith
    · have hrhs : rhoAchCase1 K g α lam = min (rho1 K g α lam) (rho2 K g α lam) := by
        simp only [rhoAchCase1_def, hcond, ↓reduceIte]
      rw [hrhs]
      have hdiff_α : (αq : ℝ) / (g : ℝ) - α / (g : ℝ) ≤ δ := by
        have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
        have : (αq : ℝ) - α ≤ δ := by linarith
        calc
          (αq : ℝ) / (g : ℝ) - α / (g : ℝ) = ((αq : ℝ) - α) / (g : ℝ) := by ring
          _ ≤ δ / (g : ℝ) := div_le_div_of_nonneg_right this (by positivity)
          _ ≤ δ / 1 := div_le_div_of_nonneg_left hδ_pos.le zero_lt_one hg_ge1
          _ = δ := div_one δ
      have hdiff_one_α : (1 - (αq : ℝ)) / ((g + 1 : ℕ) : ℝ) ≤
          (1 - α) / ((g + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hδ_le_half : δ ≤ ε / 2 := by
        have h1 : (1 : ℝ) ≤ (M_K : ℝ) := by exact_mod_cast le_max_left 1 _
        calc
          δ = ε / (2 * (M_K : ℝ)) := rfl
          _ ≤ ε / (2 * 1) := div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
          _ = ε / 2 := by ring
      have hrho1_le : rho1 K g (αq : ℝ) (lamq : ℝ) ≤ rho1 K g α lam + ε := by
        rw [rho1_def, rho1_def]
        have hm1 : min ((ceilDiv K (g + 1) : ℝ) * (lamq : ℝ)) ((1 - (αq : ℝ)) / ((g + 1 : ℕ) : ℝ)) ≤
            min ((ceilDiv K (g + 1) : ℝ) * lam + (ceilDiv K (g + 1) : ℝ) * δ)
              ((1 - α) / ((g + 1 : ℕ) : ℝ) + (ceilDiv K (g + 1) : ℝ) * δ) := by
          refine min_le_min ?_ ?_
          · have hmul : (ceilDiv K (g + 1) : ℝ) * (lamq : ℝ) ≤
                (ceilDiv K (g + 1) : ℝ) * (lam + δ) :=
              mul_le_mul_of_nonneg_left hlamq_ub (Nat.cast_nonneg _)
            linarith
          · have hnn : 0 ≤ (ceilDiv K (g + 1) : ℝ) * δ := by positivity
            linarith
        have hm2 : min ((ceilDiv K (g + 1) : ℝ) * lam + (ceilDiv K (g + 1) : ℝ) * δ)
              ((1 - α) / ((g + 1 : ℕ) : ℝ) + (ceilDiv K (g + 1) : ℝ) * δ) =
            min ((ceilDiv K (g + 1) : ℝ) * lam) ((1 - α) / ((g + 1 : ℕ) : ℝ)) +
              (ceilDiv K (g + 1) : ℝ) * δ :=
          min_add_add_right _ _ _
        have hce1 : (ceilDiv K (g + 1) : ℝ) * δ ≤ ε / 2 := by
          have hnn : 0 ≤ (ceilDiv K g : ℝ) * δ := by positivity
          linarith
        linarith
      have hrho2_le : rho2 K g (αq : ℝ) (lamq : ℝ) ≤ rho2 K g α lam + ε := by
        rw [rho2_def, rho2_def]
        have hmin_α : min ((αq : ℝ) / (g : ℝ)) (lamq : ℝ) ≤ min (α / (g : ℝ)) lam + δ := by
          rw [← min_add_add_right (α / (g : ℝ)) lam δ]
          exact min_le_min (by linarith) hlamq_ub
        have hterm1 : (ceilDiv K g : ℝ) * min ((αq : ℝ) / (g : ℝ)) (lamq : ℝ) ≤
            (ceilDiv K g : ℝ) * min (α / (g : ℝ)) lam + (ceilDiv K g : ℝ) * δ := by
          have h1 := mul_le_mul_of_nonneg_left hmin_α (Nat.cast_nonneg (ceilDiv K g))
          linarith
        have hdiff_sub : max ((lamq : ℝ) - (αq : ℝ) / (g : ℝ)) 0 ≤
            max (lam - α / (g : ℝ)) 0 + δ := by
          rw [← max_add_add_right (lam - α / (g : ℝ)) 0 δ]
          refine max_le_max ?_ (by linarith)
          have hα_le : α / (g : ℝ) ≤ (αq : ℝ) / (g : ℝ) :=
            div_le_div_of_nonneg_right hαq_ge (by positivity)
          linarith
        have hterm2 : min ((ceilDiv K (g + 1) : ℝ) * max ((lamq : ℝ) - (αq : ℝ) / (g : ℝ)) 0)
              ((1 - (αq : ℝ)) / ((g + 1 : ℕ) : ℝ)) ≤
            min ((ceilDiv K (g + 1) : ℝ) * max (lam - α / (g : ℝ)) 0)
              ((1 - α) / ((g + 1 : ℕ) : ℝ)) + (ceilDiv K (g + 1) : ℝ) * δ := by
          rw [← min_add_add_right ((ceilDiv K (g + 1) : ℝ) * max (lam - α / (g : ℝ)) 0)
            ((1 - α) / ((g + 1 : ℕ) : ℝ)) ((ceilDiv K (g + 1) : ℝ) * δ)]
          refine min_le_min ?_ ?_
          · have h1 := mul_le_mul_of_nonneg_left hdiff_sub (Nat.cast_nonneg (ceilDiv K (g + 1)))
            linarith
          · have hnn : 0 ≤ (ceilDiv K (g + 1) : ℝ) * δ := by positivity
            linarith
        linarith
      by_cases hcond_q : (ceilDiv K g : ℝ) * (lamq : ℝ) ≤ (αq : ℝ) / (g : ℝ)
      · rw [rhoAchCase1_def]
        simp only [hcond_q, ↓reduceIte]
        have hle_rho2 : (ceilDiv K g : ℝ) * (lamq : ℝ) ≤ rho2 K g (αq : ℝ) (lamq : ℝ) := by
          rw [rho2_def]
          have hmin : min ((αq : ℝ) / (g : ℝ)) (lamq : ℝ) = (lamq : ℝ) :=
            min_eq_right (le_trans (le_mul_of_one_le_left (by exact_mod_cast hlamq0) (by
              have : 1 ≤ ceilDiv K g := by
                rw [ceilDiv_def]
                simp only [Nat.pos_iff_ne_zero.mp hg, ↓reduceIte]
                exact Nat.div_pos (by omega) hg
              exact_mod_cast this)) hcond_q)
          have hmax : max ((lamq : ℝ) - (αq : ℝ) / (g : ℝ)) 0 = 0 := by
            refine max_eq_right ?_
            have h1 : (lamq : ℝ) ≤ (ceilDiv K g : ℝ) * (lamq : ℝ) :=
              le_mul_of_one_le_left (by exact_mod_cast hlamq0) (by
                have : 1 ≤ ceilDiv K g := by
                  rw [ceilDiv_def]
                  simp only [Nat.pos_iff_ne_zero.mp hg, ↓reduceIte]
                  exact Nat.div_pos (by omega) hg
                exact_mod_cast this)
            linarith
          rw [hmin, hmax, mul_zero]
          have h0 : 0 ≤ (1 - (αq : ℝ)) / ((g + 1 : ℕ) : ℝ) :=
            div_nonneg (by linarith) (by positivity)
          rw [min_eq_left h0, add_zero]
        have hle_rho1 : (ceilDiv K g : ℝ) * (lamq : ℝ) ≤ rho1 K g (αq : ℝ) (lamq : ℝ) := by
          rw [rho1_def]
          have h0 : 0 ≤ min ((ceilDiv K (g + 1) : ℝ) * (lamq : ℝ))
              (((1 - (αq : ℝ)) / ((g + 1 : ℕ) : ℝ))) :=
            le_min (by positivity) (div_nonneg (by linarith) (by positivity))
          linarith
        exact le_trans (le_min hle_rho1 hle_rho2)
          ((min_le_min hrho1_le hrho2_le).trans_eq (min_add_add_right _ _ _))
      · rw [rhoAchCase1_def]
        simp only [hcond_q, ↓reduceIte]
        exact (min_le_min hrho1_le hrho2_le).trans_eq (min_add_add_right _ _ _)
  refine ⟨F_len, M, L, R, hF_pos, hM_le, hL_ge, ?_, hAch⟩
  rw [hR_eq]
  exact mul_le_mul_of_nonneg_right hrho_bound hF_nonneg

/-- Real asymptotic Theorem 1 (`thm:main achievable scheme`, Case 2): for `0 < K`, real
`α ∈ [0, 1]`, real `λ ≥ 0`, and `μ = α (K - 1) / K + (1 - α)`, `rhoAchCase2 K α λ` is
asymptotically normalized-achievable over any ring `F`. -/
theorem main_achievable_case2 {K : ℕ} (hK : 0 < K)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam)
    {F : Type*} [Ring F] :
    let μ : ℝ := α * ((K : ℝ) - 1) / (K : ℝ) + (1 - α)
    IsAsymptoticNormalizedAchievable K μ lam (rhoAchCase2 K α lam) F := by
  intro μ ε hε
  let δ : ℝ := ε
  have hδ_pos : 0 < δ := hε
  obtain ⟨αq, hαq_ge, hαq_le1, hαq_ub⟩ := exists_rat_between_le_one hα0 hα1 hδ_pos
  obtain ⟨lamq, hlamq_ge, hlamq_ub⟩ := exists_rat_above hδ_pos
  have hαq0 : (0 : ℚ) ≤ αq := by exact_mod_cast le_trans hα0 hαq_ge
  have hαq1 : αq ≤ 1 := by exact_mod_cast hαq_le1
  have hlamq0 : (0 : ℚ) ≤ lamq := by exact_mod_cast le_trans hlam hlamq_ge
  obtain ⟨F_len, M, L, R, hF_pos, hM_eq, hL_eq, hR_eq, hAch⟩ :=
    main_achievable_case2_rat (K := K) hK hαq0 hαq1 hlamq0 (F := F)
  have hF_nonneg : (0 : ℝ) ≤ (F_len : ℝ) := Nat.cast_nonneg F_len
  have hM_le : (M : ℝ) ≤ μ * (F_len : ℝ) := by
    rw [hM_eq]
    exact mul_le_mul_of_nonneg_right (mu_case2_anti hK hαq_ge) hF_nonneg
  have hL_ge : lam * (F_len : ℝ) ≤ (L : ℝ) := by
    rw [hL_eq]
    exact mul_le_mul_of_nonneg_right hlamq_ge hF_nonneg
  have hrho_bound : rhoAchCase2 K (αq : ℝ) (lamq : ℝ) ≤ rhoAchCase2 K α lam + ε := by
    rw [rhoAchCase2_def, rhoAchCase2_def, ← min_add_add_right (α / (K : ℝ)) lam ε]
    refine min_le_min ?_ hlamq_ub
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    calc
      (αq : ℝ) / (K : ℝ) = α / (K : ℝ) + ((αq : ℝ) - α) / (K : ℝ) := by ring
      _ ≤ α / (K : ℝ) + δ / (K : ℝ) := by
        linarith [div_le_div_of_nonneg_right (by linarith : (αq : ℝ) - α ≤ δ)
          (by positivity : (0 : ℝ) ≤ (K : ℝ))]
      _ ≤ α / (K : ℝ) + δ / 1 := by
        linarith [div_le_div_of_nonneg_left hδ_pos.le zero_lt_one hK_ge1]
      _ = α / (K : ℝ) + ε := by rw [div_one]
  refine ⟨F_len, M, L, R, hF_pos, hM_le, hL_ge, ?_, hAch⟩
  rw [hR_eq]
  exact mul_le_mul_of_nonneg_right hrho_bound hF_nonneg

/-- Combined asymptotic real Theorem 1 (`thm:main achievable scheme`). -/
theorem main_achievable_scheme {K : ℕ} (hK : 0 < K)
    {α lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam)
    {F : Type*} [Field F] :
    (∀ g : ℕ, 1 ≤ g → g < K →
      IsAsymptoticNormalizedAchievable K
        (α * ((g : ℝ) - 1) / (g : ℝ) + (1 - α) * (g : ℝ) / ((g + 1 : ℕ) : ℝ))
        lam (rhoAchCase1 K g α lam) F) ∧
    IsAsymptoticNormalizedAchievable K
      (α * ((K : ℝ) - 1) / (K : ℝ) + (1 - α))
      lam (rhoAchCase2 K α lam) F :=
  ⟨fun _ hg _ ↦ main_achievable_case1 hK hg hα0 hα1 hlam,
    main_achievable_case2 hK hα0 hα1 hlam⟩

end RealMainTheorem

section JointNonVacuity

/-- Joint non-vacuity check on `F = ZMod 2` for `K = 6, g = 2, α = 1 / 12, λ = 1 / 12`:
simultaneously exhibits a concrete uncoded retrieval code achieving `μ = 47 / 72` and
`ρ = 5 / 24 < 25 / 72 = ρ_baseline`, zero conditional entropy under the uniform library
distribution, and exact normalized achievability from `main_achievable_scheme_rat`. -/
theorem joint_nonvacuity_example1_zmod2 :
    (∃ c : LinearRetrievalCode 6 72 6 47 15 (ZMod 2),
      c.IsUncoded ∧ c.DecodesAll ∧
      (∀ (D : Fin 6 → Matrix (Fin 6) (Fin 72) (ZMod 2)) (k : Fin 6),
        @InformationTheory.condEntropyRVReal
          (Fin 72 → ZMod 2) (Fin 6 → ZMod 2)
          ((Fin 6 → Matrix (Fin 6) (Fin 72) (ZMod 2)) × (Fin 47 → ZMod 2) × (Fin 15 → ZMod 2))
          ⊤ _ _ ⊤ ⊤
          (fun w ↦ (D k).mulVec w)
          (fun w ↦ (D, c.place k w, c.encode D w))
          (uniformLibraryMeasure 72 (ZMod 2)) = 0)) ∧
    IsNormalizedAchievable 6 (47 / 72) (1 / 12) (rhoAchCase1 6 2 (1 / 12) (1 / 12)) (ZMod 2) ∧
    rhoAchCase1 6 2 (1 / 12) (1 / 12) < normalizedBaselineLoad 6 (47 / 72) (1 / 12) := by
  refine ⟨⟨example1CodeRho2 (ZMod 2), example1CodeRho2_isUncoded (ZMod 2),
    example1CodeRho2_decodesAll (ZMod 2), fun D k ↦
      (example1CodeRho2_decodesAll (ZMod 2)).uniform_condEntropy_eq_zero D k⟩, ?_,
    example1_rhoAchCase1_lt_baseline⟩
  have hthm := main_achievable_case1_rat (K := 6) (g := 2) (by omega)
    (α := 1 / 12) (lam := 1 / 12) (by norm_num) (by norm_num) (by norm_num) (F := ZMod 2)
  dsimp only at hthm
  have hμ : ((1 / 12 : ℚ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) +
      (1 - ((1 / 12 : ℚ) : ℝ)) * ((2 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ) = (47 / 72 : ℝ) := by
    norm_num
  have hlam : ((1 / 12 : ℚ) : ℝ) = (1 / 12 : ℝ) := by norm_num
  rw [hμ, hlam] at hthm
  exact hthm

end JointNonVacuity

end Papers.arxiv_2012_14394
