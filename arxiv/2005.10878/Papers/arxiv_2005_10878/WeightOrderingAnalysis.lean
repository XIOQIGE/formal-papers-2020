module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamideh Sadat Fazael Ardakani, Sajad Daei,
   Farzan Haddadi, "Multi-weight Nuclear Norm Minimization for Low-rank Matrix Recovery in
   Presence of Subspace Prior Information", arXiv:2005.10878 (v2),
   https://arxiv.org/abs/2005.10878, DOI: https://doi.org/10.1109/TSP.2022.3169896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_10878.NullSpaceProperty

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Optimal Weight Ordering Analysis and Refutation of Remark 3

This module formalizes Remark 3 (`multiweight_main.tex`, L366–368) from Hamideh Sadat Fazael
Ardakani, Sajad Daei, and Farzan Haddadi, *Multi-weight Nuclear Norm Minimization for Low-rank
Matrix Recovery in Presence of Subspace Prior Information* (`arXiv:2005.10878v2`), all under
standard Lean axioms:

1. **Zero-angle values and weight monotonicity of `d1Term`**:
   pointwise zero-angle values (`alpha3Term_zero_angle`, `d1Term_zero_angle`) and exact algebraic
   proof (`d1Term_antitoneOn_weight`) that `a ↦ d1Term a θ` is antitone on `[0, 1]`.
2. **True partial characterizations**:
   - `remark3_trailing_weights_one_optimal`: for `r ≤ r'`, setting the trailing weights `λ_2, γ_2`
     to `1` preserves `α_3`, reduces `α_4` and `ρ`, weakens `multiWeightRIPBound`, and lowers
     `recoveryC0` and `recoveryC1` (connecting `d2_eq_zero_iff`).
   - `remark3_extreme_angle_antitone_optimal`: at the extreme non-increasing principal angles
     `θ = ![π / 2, 0]` (`r = r' = 2`), the antitone assignment `![1, 0]` achieves the global minimum
     `α_3^2 + α_4^2 = 4`, maximizes `multiWeightRIPBound`, minimizes `recoveryC0` and `recoveryC1`,
     and every global minimizer in `[0, 1]^2` is forced to satisfy `λ(0) = γ(0) = 1` (hence is
     antitone).
3. **Counterexamples refuting Remark 3's global weight-ordering claim**:
   - `not_remark3_antitone_weights_r_lt_r'` (`r = 1, r' = 2, θ = ![0]`): strictly increasing
     weights `![1/4, 1]` yield `α_3^2 + α_4^2 = 1/4`, strictly outperforming **every** independent
     pair `(λ_ant, γ_ant)` of antitone weights in `[0, 1]` (`α_3^2 + α_4^2 ≥ 2`) on
     `multiWeightRIPBound`, `recoveryC0`, and `recoveryC1`.
   - `not_remark3_antitone_weights_eq_rank` (`r = r' = 2`, equal rank, `cos^2 θ = (1/8, 2/5)`):
     strictly increasing weights `![37/40, 19/20]` strictly outperform **every** independent pair
     `(λ_ant, γ_ant)` of antitone weights in `[0, 1]` on `α_3^2 + α_4^2`, `multiWeightRIPBound`,
     `recoveryC0`, and `recoveryC1`.

## Main declarations

- `Papers.arxiv_2005_10878.alpha3Term_zero_angle`
- `Papers.arxiv_2005_10878.d1Term_zero_angle`
- `Papers.arxiv_2005_10878.d1Term_antitoneOn_weight`
- `Papers.arxiv_2005_10878.remark3_trailing_weights_one_optimal`
- `Papers.arxiv_2005_10878.remark3_extreme_angle_antitone_optimal`
- `Papers.arxiv_2005_10878.not_remark3_antitone_weights_r_lt_r'`
- `Papers.arxiv_2005_10878.not_remark3_antitone_weights_eq_rank`

## Source correspondence

- `multiweight_main.tex` (`arXiv:2005.10878v2`):
  - Section III, Remark 3 (L366–368) and Eqs. (13)–(17), (19) (L338–358).

## Formalization notes

- Remark 3 (`multiweight_main.tex`, L367) asserts that *"For non-increasing principal angles, the
  weights should also be non-increasing."* This global monotonicity rule fails both when `r < r'`
  (`not_remark3_antitone_weights_r_lt_r'`) and when `r = r'`
  (`not_remark3_antitone_weights_eq_rank`) because `w ↦ alpha3Term w θ` is not monotone on
  `[0, 1]` for intermediate angles (`cos^2 θ = 1/8` has an interior minimum at
  `w^2 = 2 √14 - 7`), and trailing weights (`r' > r`) enter only via `d_2 = max_k (b(k) - 1)^2`
  and are always minimized at `1`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_10878

/-! ### 1. Zero-Angle Values, Weight Monotonicity of `d1Term`, and Strict Ratio Monotonicity -/

section WeightOrderingHelpers

/-- At principal angle `0` and nonnegative weight `w`, `alpha3Term w 0 = w`. -/
@[simp]
theorem alpha3Term_zero_angle {w : ℝ} (hw : 0 ≤ w) : alpha3Term w 0 = w := by
  rw [alpha3Term_def, Real.cos_zero, Real.sin_zero]
  by_cases hw0 : w = 0
  · subst hw0
    simp
  · have hsq : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
    simp only [one_pow, mul_one, zero_pow two_ne_zero, add_zero, hsq, ↓reduceIte]
    rw [show w ^ 4 / w ^ 2 = w ^ 2 by field_simp [hw0], Real.sqrt_sq hw]

/-- At principal angle `0` and nonnegative weight `a`, `d1Term a 0 = 0`. -/
@[simp]
theorem d1Term_zero_angle {a : ℝ} (ha : 0 ≤ a) : d1Term a 0 = 0 := by
  rw [d1Term_def, Real.cos_zero, Real.sin_zero]
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · have hsq : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
    simp only [one_pow, mul_one, zero_pow two_ne_zero, add_zero, mul_zero, zero_div, hsq,
      ↓reduceIte]
    rw [Real.sqrt_sq ha, div_self ha0, sub_self, zero_pow two_ne_zero]

private lemma d1Term_eq_two_sub {a θ : ℝ}
    (hD : a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0) :
    d1Term a θ =
      2 - (1 - a ^ 2) * Real.sin θ ^ 2 -
        2 * a / Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
  rw [d1Term_def]
  split_ifs with h0
  · exact absurd h0 hD
  · set D := a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2
    set s := Real.sqrt D
    have hD_pos : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
    have hs2 : s ^ 2 = D := Real.sq_sqrt hD_pos.le
    have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
    change (a / s - 1) ^ 2 + (1 - a ^ 2) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 / D =
      2 - (1 - a ^ 2) * Real.sin θ ^ 2 - 2 * a / s
    rw [← hs2]
    field_simp [hs_pos.ne']
    calc (a - s) ^ 2 + (1 - a ^ 2) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2
        = a ^ 2 - 2 * a * s + s ^ 2 +
            (1 - a ^ 2) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by ring
      _ = a ^ 2 - 2 * a * s + D +
            (1 - a ^ 2) ^ 2 * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by rw [hs2]
      _ = D * (2 - (1 - a ^ 2) * Real.sin θ ^ 2) - 2 * a * s := by
            dsimp [D]
            rw [hcs]
            ring
      _ = s ^ 2 * (2 - (1 - a ^ 2) * Real.sin θ ^ 2) - 2 * a * s := by rw [hs2]
      _ = s * (s * (2 - (1 - a ^ 2) * Real.sin θ ^ 2) - a * 2) := by ring

private lemma d1Term_of_sin_eq_zero {a θ : ℝ} (ha : 0 ≤ a) (hs : Real.sin θ = 0) :
    d1Term a θ = 0 := by
  have hs2 : Real.sin θ ^ 2 = 0 := by rw [hs, zero_pow two_ne_zero]
  have hc : Real.cos θ ^ 2 = 1 := by linarith [Real.cos_sq_add_sin_sq θ, hs2]
  rw [d1Term_def, hs, zero_pow two_ne_zero, hc, mul_one, add_zero]
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · have hsq : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
    simp only [hsq, ↓reduceIte, mul_zero, zero_div, add_zero]
    rw [Real.sqrt_sq ha, div_self ha0, sub_self, zero_pow two_ne_zero]

/-- For every fixed principal angle `\theta`, the function `a \mapsto d_1(a, \theta)` is antitone on
`[0, 1]`. -/
theorem d1Term_antitoneOn_weight (θ : ℝ) : AntitoneOn (fun a ↦ d1Term a θ) (Set.Icc 0 1) := by
  intro a₁ ha₁ a₂ ha₂ h₁₂
  by_cases hs : Real.sin θ = 0
  · dsimp only
    rw [d1Term_of_sin_eq_zero ha₂.1 hs, d1Term_of_sin_eq_zero ha₁.1 hs]
  · by_cases ha₂0 : a₂ = 0
    · have ha₁0 : a₁ = 0 := le_antisymm (h₁₂.trans ha₂0.le) ha₁.1
      dsimp only
      rw [ha₁0, ha₂0]
    · have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂.1 (Ne.symm ha₂0)
      have hs2_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hs
      set D₁ := a₁ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2
      set D₂ := a₂ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2
      have hD₁_pos : 0 < D₁ := by positivity
      have hD₂_pos : 0 < D₂ := by positivity
      set s₁ := Real.sqrt D₁
      set s₂ := Real.sqrt D₂
      have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hD₁_pos
      have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hD₂_pos
      have hD₁_le : D₁ ≤ 1 := by
        have h1 : a₁ ^ 2 ≤ 1 := by nlinarith [ha₁.1, ha₁.2]
        nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
      have hD₂_le : D₂ ≤ 1 := by
        have h2 : a₂ ^ 2 ≤ 1 := by nlinarith [ha₂.1, ha₂.2]
        nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
      have hs₁_le : s₁ ≤ 1 := Real.sqrt_le_one.mpr hD₁_le
      have hs₂_le : s₂ ≤ 1 := Real.sqrt_le_one.mpr hD₂_le
      have hlin_pos : 0 < a₂ * s₁ + a₁ * s₂ :=
        add_pos_of_pos_of_nonneg (mul_pos ha₂_pos hs₁_pos) (mul_nonneg ha₁.1 hs₂_pos.le)
      have hden_pos : 0 < s₁ * s₂ * (a₂ * s₁ + a₁ * s₂) :=
        mul_pos (mul_pos hs₁_pos hs₂_pos) hlin_pos
      have hden_le : s₁ * s₂ * (a₂ * s₁ + a₁ * s₂) ≤ 2 := by
        have hss : s₁ * s₂ ≤ 1 := by nlinarith [hs₁_pos, hs₂_pos]
        have hlin : a₂ * s₁ + a₁ * s₂ ≤ 2 := by nlinarith [ha₁.2, ha₂.2, hs₁_pos, hs₂_pos]
        calc s₁ * s₂ * (a₂ * s₁ + a₁ * s₂)
            ≤ 1 * 2 := mul_le_mul hss hlin hlin_pos.le zero_le_one
          _ = 2 := one_mul 2
      have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
      have hid : (d1Term a₁ θ - d1Term a₂ θ) * (s₁ * s₂ * (a₂ * s₁ + a₁ * s₂)) =
          Real.sin θ ^ 2 * (a₂ ^ 2 - a₁ ^ 2) * (2 - s₁ * s₂ * (a₂ * s₁ + a₁ * s₂)) := by
        rw [d1Term_eq_two_sub hD₁_pos.ne', d1Term_eq_two_sub hD₂_pos.ne']
        change (2 - (1 - a₁ ^ 2) * Real.sin θ ^ 2 - 2 * a₁ / s₁ -
            (2 - (1 - a₂ ^ 2) * Real.sin θ ^ 2 - 2 * a₂ / s₂)) *
            (s₁ * s₂ * (a₂ * s₁ + a₁ * s₂)) = _
        have hsq₁ : s₁ ^ 2 = D₁ := Real.sq_sqrt hD₁_pos.le
        have hsq₂ : s₂ ^ 2 = D₂ := Real.sq_sqrt hD₂_pos.le
        field_simp [hs₁_pos.ne', hs₂_pos.ne']
        nlinarith [hsq₁, hsq₂, hcs]
      have hprod_nn : 0 ≤ (d1Term a₁ θ - d1Term a₂ θ) * (s₁ * s₂ * (a₂ * s₁ + a₁ * s₂)) := by
        rw [hid]
        have ha_sq : 0 ≤ a₂ ^ 2 - a₁ ^ 2 := by nlinarith [ha₁.1, ha₂.1, h₁₂]
        exact mul_nonneg (mul_nonneg hs2_pos.le ha_sq) (sub_nonneg.mpr hden_le)
      have hsub_nn : 0 ≤ d1Term a₁ θ - d1Term a₂ θ :=
        nonneg_of_mul_nonneg_left hprod_nn hden_pos
      linarith

private lemma finMaxNonneg_fin_one (f : Fin 1 → ℝ) (hf : 0 ≤ f 0) :
    finMaxNonneg f = f 0 := by
  refine le_antisymm ?_ (le_finMaxNonneg f 0)
  rw [finMaxNonneg_le_iff]
  exact ⟨hf, fun i ↦ by fin_cases i; exact le_rfl⟩

private lemma finMaxNonneg_fin_two (f : Fin 2 → ℝ) (hf0 : 0 ≤ f 0) :
    finMaxNonneg f = max (f 0) (f 1) := by
  refine le_antisymm ?_ (max_le (le_finMaxNonneg f 0) (le_finMaxNonneg f 1))
  rw [finMaxNonneg_le_iff]
  refine ⟨le_max_of_le_left hf0, fun i ↦ ?_⟩
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma d2_fin_zero (f : Fin (2 - 2) → ℝ) : d2 f = 0 := by
  rw [d2_def]
  exact finMaxNonneg_zero_rank _

private lemma d2_fin_one (c : ℝ) : d2 (fun _ : Fin 1 ↦ c) = (c - 1) ^ 2 := by
  rw [d2_def, finMaxNonneg_fin_one _ (sq_nonneg _)]

private lemma alpha3_nonneg {r : ℕ} (θ_u θ_v lam1 gam1 : Fin r → ℝ) :
    0 ≤ alpha3 θ_u θ_v lam1 gam1 := by
  rw [alpha3_def]
  exact add_nonneg (finMaxNonneg_nonneg _) (finMaxNonneg_nonneg _)

private lemma alpha4_nonneg {r k : ℕ} (θ_u θ_v lam1 gam1 : Fin r → ℝ) (lam2 gam2 : Fin k → ℝ) :
    0 ≤ alpha4 θ_u θ_v lam1 gam1 lam2 gam2 := by
  rw [alpha4_def]
  exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma ripRatio_nonneg (a3 a4 : ℝ) : 0 ≤ ripRatio a3 a4 := by
  rw [ripRatio_def]
  exact Real.sqrt_nonneg _

private lemma ripRatioGeneral_nonneg (r r_aux r_hat : ℕ) (a3 a4 : ℝ) :
    0 ≤ ripRatioGeneral r r_aux r_hat a3 a4 := by
  rw [ripRatioGeneral_def]
  exact Real.sqrt_nonneg _

private lemma multiWeightRIPBound_strictAnti {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hlt : ρ₁ < ρ₂) :
    multiWeightRIPBound ρ₂ < multiWeightRIPBound ρ₁ := by
  rw [multiWeightRIPBound_def, multiWeightRIPBound_def,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma lt_one_and_denom_pos_of_lt_ripBound {δ ρ : ℝ}
    (hρ : 0 ≤ ρ) (hδ : δ < multiWeightRIPBound ρ) :
    δ < 1 ∧ ((1 + δ) / (1 - δ)) * ρ < 1 := by
  have hbd_le : multiWeightRIPBound ρ ≤ 1 := by
    rw [multiWeightRIPBound_def, div_le_one (by linarith)]
    linarith
  have hδ1 : δ < 1 := hδ.trans_le hbd_le
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  have hmul : (1 + δ) * ρ < 1 - δ := (lt_multiWeightRIPBound_iff (by linarith)).mp hδ
  have hden : ((1 + δ) / (1 - δ)) * ρ < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one h1d]
    exact hmul
  exact ⟨hδ1, hden⟩

private lemma recoveryC0_strictMono {r : ℕ} (hr : 0 < r) {δ ρ₁ ρ₂ : ℝ}
    (hδ0 : 0 ≤ δ) (hρ₁ : 0 ≤ ρ₁) (hlt : ρ₁ < ρ₂) (hδ : δ < multiWeightRIPBound ρ₂) :
    recoveryC0 r δ ρ₁ < recoveryC0 r δ ρ₂ := by
  obtain ⟨hδ1, hden₂⟩ := lt_one_and_denom_pos_of_lt_ripBound (hρ₁.trans hlt.le) hδ
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  have hfac : 0 < (1 + δ) / (1 - δ) := div_pos (by linarith) h1d
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hnum : 0 < 4 / ((1 - δ) * Real.sqrt (30 * (r : ℝ))) := by positivity
  have hd₂ : 0 < 1 - ((1 + δ) / (1 - δ)) * ρ₂ := sub_pos.mpr hden₂
  have hd_lt : 1 - ((1 + δ) / (1 - δ)) * ρ₂ < 1 - ((1 + δ) / (1 - δ)) * ρ₁ := by
    nlinarith [mul_lt_mul_of_pos_left hlt hfac]
  rw [recoveryC0_def, recoveryC0_def]
  exact div_lt_div_of_pos_left hnum hd₂ hd_lt

private lemma recoveryC0General_strictMono {r_hat : ℕ} (hr : 0 < r_hat) {δ ρ₁ ρ₂ : ℝ}
    (hδ0 : 0 ≤ δ) (hρ₁ : 0 ≤ ρ₁) (hlt : ρ₁ < ρ₂) (hδ : δ < multiWeightRIPBound ρ₂) :
    recoveryC0General r_hat δ ρ₁ < recoveryC0General r_hat δ ρ₂ := by
  obtain ⟨hδ1, hden₂⟩ := lt_one_and_denom_pos_of_lt_ripBound (hρ₁.trans hlt.le) hδ
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  have hfac : 0 < (1 + δ) / (1 - δ) := div_pos (by linarith) h1d
  have hr_pos : 0 < (r_hat : ℝ) := Nat.cast_pos.mpr hr
  have hnum : 0 < 4 / ((1 - δ) * Real.sqrt (r_hat : ℝ)) := by positivity
  have hd₂ : 0 < 1 - ((1 + δ) / (1 - δ)) * ρ₂ := sub_pos.mpr hden₂
  have hd_lt : 1 - ((1 + δ) / (1 - δ)) * ρ₂ < 1 - ((1 + δ) / (1 - δ)) * ρ₁ := by
    nlinarith [mul_lt_mul_of_pos_left hlt hfac]
  rw [recoveryC0General_def, recoveryC0General_def]
  exact div_lt_div_of_pos_left hnum hd₂ hd_lt

private lemma recoveryC1_strictMono {δ ρ₁ ρ₂ : ℝ}
    (hδ0 : 0 ≤ δ) (hρ₁ : 0 ≤ ρ₁) (hlt : ρ₁ < ρ₂) (hδ : δ < multiWeightRIPBound ρ₂) :
    recoveryC1 δ ρ₁ < recoveryC1 δ ρ₂ := by
  obtain ⟨hδ1, hden₂⟩ := lt_one_and_denom_pos_of_lt_ripBound (hρ₁.trans hlt.le) hδ
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  have hfac : 0 < (1 + δ) / (1 - δ) := div_pos (by linarith) h1d
  have hd₂ : 0 < 1 - ((1 + δ) / (1 - δ)) * ρ₂ := sub_pos.mpr hden₂
  have hd_lt : 1 - ((1 + δ) / (1 - δ)) * ρ₂ < 1 - ((1 + δ) / (1 - δ)) * ρ₁ := by
    nlinarith [mul_lt_mul_of_pos_left hlt hfac]
  have hd₁ : 0 < 1 - ((1 + δ) / (1 - δ)) * ρ₁ := hd₂.trans hd_lt
  rw [recoveryC1_def, recoveryC1_def, div_lt_div_iff₀ hd₁ hd₂]
  have hnum_lt : (2 / (1 - δ)) * (1 + ρ₁) < (2 / (1 - δ)) * (1 + ρ₂) :=
    mul_lt_mul_of_pos_left (by linarith) (div_pos zero_lt_two h1d)
  have hnum2_nn : 0 ≤ (2 / (1 - δ)) * (1 + ρ₂) := by
    have hρ₂_nn : 0 ≤ ρ₂ := hρ₁.trans hlt.le
    positivity
  exact (mul_lt_mul_of_pos_right hnum_lt hd₂).trans_le
    (mul_le_mul_of_nonneg_left hd_lt.le hnum2_nn)

end WeightOrderingHelpers

/-! ### 2. True Partial Characterizations for Remark 3 -/

section PartialCharacterizations

/-- **Remark 3 (trailing weights for `r ≤ r'`)** (`multiweight_main.tex`, L366–368): setting the
trailing weights `\lambda_2, \gamma_2` on the extra `r' - r` directions to `1` preserves `\alpha_3`,
zeros `d_2` (which vanishes iff every trailing weight equals `1` by `d2_eq_zero_iff`), decreases
`\alpha_4` and `\rho`, weakens `multiWeightRIPBound`, and lowers `recoveryC0`,
`recoveryC0General`, and `recoveryC1`. -/
theorem remark3_trailing_weights_one_optimal {r r' : ℕ} (hr : r ≤ r')
    (θ_u θ_v : Fin r → ℝ) (lam gam : Fin r' → ℝ) :
    let lam1 := splitWeights1 hr lam
    let gam1 := splitWeights1 hr gam
    let lam2 := splitWeights2 r lam
    let gam2 := splitWeights2 r gam
    let ones2 : Fin (r' - r) → ℝ := fun _ ↦ 1
    let lam_opt := combineWeights lam1 ones2
    let gam_opt := combineWeights gam1 ones2
    let α₃ := alpha3 θ_u θ_v lam1 gam1
    let α₄ := alpha4 θ_u θ_v lam1 gam1 lam2 gam2
    let α₄_opt := alpha4 θ_u θ_v lam1 gam1 ones2 ones2
    let ρ := ripRatio α₃ α₄
    let ρ_opt := ripRatio α₃ α₄_opt
    alpha3 θ_u θ_v (splitWeights1 hr lam_opt) (splitWeights1 hr gam_opt) = α₃ ∧
    d2 (splitWeights2 r lam_opt) = 0 ∧
    d2 (splitWeights2 r gam_opt) = 0 ∧
    (d2 lam2 = 0 ↔ ∀ k, lam2 k = 1) ∧
    α₄_opt ≤ α₄ ∧
    ρ_opt ≤ ρ ∧
    multiWeightRIPBound ρ ≤ multiWeightRIPBound ρ_opt ∧
    (∀ r_aux r_hat : ℕ,
      ripRatioGeneral r r_aux r_hat α₃ α₄_opt ≤ ripRatioGeneral r r_aux r_hat α₃ α₄ ∧
      multiWeightRIPBound (ripRatioGeneral r r_aux r_hat α₃ α₄) ≤
        multiWeightRIPBound (ripRatioGeneral r r_aux r_hat α₃ α₄_opt)) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < multiWeightRIPBound ρ →
      recoveryC0 r δ ρ_opt ≤ recoveryC0 r δ ρ ∧
      recoveryC1 δ ρ_opt ≤ recoveryC1 δ ρ) ∧
    (∀ (r_aux r_hat : ℕ) (δ : ℝ), 0 ≤ δ →
      δ < multiWeightRIPBound (ripRatioGeneral r r_aux r_hat α₃ α₄) →
      recoveryC0General r_hat δ (ripRatioGeneral r r_aux r_hat α₃ α₄_opt) ≤
        recoveryC0General r_hat δ (ripRatioGeneral r r_aux r_hat α₃ α₄) ∧
      recoveryC1 δ (ripRatioGeneral r r_aux r_hat α₃ α₄_opt) ≤
        recoveryC1 δ (ripRatioGeneral r r_aux r_hat α₃ α₄)) := by
  intro lam1 gam1 lam2 gam2 ones2 lam_opt gam_opt α₃ α₄ α₄_opt ρ ρ_opt
  have hlam1_opt : splitWeights1 hr lam_opt = lam1 := splitWeights1_combineWeights hr lam1 ones2
  have hgam1_opt : splitWeights1 hr gam_opt = gam1 := splitWeights1_combineWeights hr gam1 ones2
  have hlam2_opt : splitWeights2 r lam_opt = ones2 := splitWeights2_combineWeights lam1 ones2
  have hgam2_opt : splitWeights2 r gam_opt = ones2 := splitWeights2_combineWeights gam1 ones2
  have hd2_ones : d2 ones2 = 0 := (d2_eq_zero_iff ones2).mpr fun _ ↦ rfl
  have hd2_lam2_nn : 0 ≤ d2 lam2 := by rw [d2_def]; exact finMaxNonneg_nonneg _
  have hd2_gam2_nn : 0 ≤ d2 gam2 := by rw [d2_def]; exact finMaxNonneg_nonneg _
  have hα₄_le : α₄_opt ≤ α₄ := by
    dsimp [α₄_opt, α₄]
    simp only [alpha4_def, dMax_def, hd2_ones]
    exact add_le_add (Real.sqrt_le_sqrt (max_le_max_left _ hd2_lam2_nn))
      (Real.sqrt_le_sqrt (max_le_max_left _ hd2_gam2_nn))
  have hα₄_opt_nn : 0 ≤ α₄_opt := alpha4_nonneg _ _ _ _ _ _
  have hρ_le : ρ_opt ≤ ρ := by
    dsimp [ρ_opt, ρ]
    rw [ripRatio_def, ripRatio_def]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))
    gcongr
  have hρ_opt_nn : 0 ≤ ρ_opt := ripRatio_nonneg _ _
  have hrip_ge : multiWeightRIPBound ρ ≤ multiWeightRIPBound ρ_opt :=
    multiWeightRIPBound_anti hρ_opt_nn hρ_le
  have hgen_le : ∀ r_aux r_hat : ℕ,
      ripRatioGeneral r r_aux r_hat α₃ α₄_opt ≤ ripRatioGeneral r r_aux r_hat α₃ α₄ ∧
      multiWeightRIPBound (ripRatioGeneral r r_aux r_hat α₃ α₄) ≤
        multiWeightRIPBound (ripRatioGeneral r r_aux r_hat α₃ α₄_opt) := by
    intro r_aux r_hat
    have hr_le : ripRatioGeneral r r_aux r_hat α₃ α₄_opt ≤
        ripRatioGeneral r r_aux r_hat α₃ α₄ := by
      rw [ripRatioGeneral_def, ripRatioGeneral_def]
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      gcongr
    exact ⟨hr_le, multiWeightRIPBound_anti (ripRatioGeneral_nonneg _ _ _ _ _) hr_le⟩
  refine ⟨by rw [hlam1_opt, hgam1_opt], by rw [hlam2_opt, hd2_ones],
    by rw [hgam2_opt, hd2_ones], d2_eq_zero_iff lam2, hα₄_le, hρ_le, hrip_ge, hgen_le, ?_, ?_⟩
  · intro δ hδ0 hδ
    obtain ⟨hδ1, hden⟩ := lt_one_and_denom_pos_of_lt_ripBound (hρ_opt_nn.trans hρ_le) hδ
    exact ⟨recoveryC0_mono r hδ0 hδ1 hρ_le hden,
      recoveryC1_mono hδ0 hδ1 hρ_opt_nn hρ_le hden⟩
  · intro r_aux r_hat δ hδ0 hδ
    have hρg_nn : 0 ≤ ripRatioGeneral r r_aux r_hat α₃ α₄_opt :=
      ripRatioGeneral_nonneg _ _ _ _ _
    have hρg_le := (hgen_le r_aux r_hat).1
    obtain ⟨hδ1, hden⟩ := lt_one_and_denom_pos_of_lt_ripBound (hρg_nn.trans hρg_le) hδ
    have hc0 : recoveryC0General r_hat δ (ripRatioGeneral r r_aux r_hat α₃ α₄_opt) ≤
        recoveryC0General r_hat δ (ripRatioGeneral r r_aux r_hat α₃ α₄) := by
      have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
      have hfac : 0 < (1 + δ) / (1 - δ) := div_pos (by linarith) h1d
      have hnum : 0 ≤ 4 / ((1 - δ) * Real.sqrt (r_hat : ℝ)) := by positivity
      have hd₂ : 0 < 1 - ((1 + δ) / (1 - δ)) * ripRatioGeneral r r_aux r_hat α₃ α₄ :=
        sub_pos.mpr hden
      have hd_le : 1 - ((1 + δ) / (1 - δ)) * ripRatioGeneral r r_aux r_hat α₃ α₄ ≤
          1 - ((1 + δ) / (1 - δ)) * ripRatioGeneral r r_aux r_hat α₃ α₄_opt := by
        nlinarith [mul_le_mul_of_nonneg_left hρg_le hfac.le]
      rw [recoveryC0General_def, recoveryC0General_def]
      exact div_le_div_of_nonneg_left hnum hd₂ hd_le
    exact ⟨hc0, recoveryC1_mono hδ0 hδ1 hρg_nn hρg_le hden⟩

/-- **Remark 3 (extreme-angle optimality)** (`multiweight_main.tex`, L366–368): at `r = r' = 2`
and extreme non-increasing principal angles `\theta = ![\pi / 2, 0]`, the antitone weights
`\lambda_{\mathrm{opt}} = ![1, 0]` achieve the global minimum `\alpha_3^2 + \alpha_4^2 = 4`,
maximize `multiWeightRIPBound`, minimize `recoveryC0` and `recoveryC1` over all weights in
`[0, 1]`, and every minimizer satisfies `\lambda(0) = \gamma(0) = 1` (hence is necessarily
antitone). -/
theorem remark3_extreme_angle_antitone_optimal :
    let θ : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let lam_opt : Fin 2 → ℝ := ![1, 0]
    let empty2 : Fin (2 - 2) → ℝ := fun k ↦ Fin.elim0 k
    let α₃_opt := alpha3 θ θ lam_opt lam_opt
    let α₄_opt := alpha4 θ θ lam_opt lam_opt empty2 empty2
    let ρ_opt := ripRatio α₃_opt α₄_opt
    Antitone θ ∧ (∀ i, θ i ∈ Set.Icc 0 (Real.pi / 2)) ∧
    (∀ j, lam_opt j ∈ Set.Icc 0 1) ∧ Antitone lam_opt ∧
    α₃_opt = 2 ∧ α₄_opt = 0 ∧ α₃_opt ^ 2 + α₄_opt ^ 2 = 4 ∧
    ∀ lam gam : Fin 2 → ℝ,
      (∀ j, lam j ∈ Set.Icc 0 1) → (∀ j, gam j ∈ Set.Icc 0 1) →
      let lam1 := splitWeights1 le_rfl lam
      let gam1 := splitWeights1 le_rfl gam
      let lam2 := splitWeights2 2 lam
      let gam2 := splitWeights2 2 gam
      let α₃ := alpha3 θ θ lam1 gam1
      let α₄ := alpha4 θ θ lam1 gam1 lam2 gam2
      let ρ := ripRatio α₃ α₄
      α₃ = 2 ∧ α₄ = (1 - lam 0) + (1 - gam 0) ∧
      α₃_opt ^ 2 + α₄_opt ^ 2 ≤ α₃ ^ 2 + α₄ ^ 2 ∧
      multiWeightRIPBound ρ ≤ multiWeightRIPBound ρ_opt ∧
      (∀ δ : ℝ, 0 ≤ δ → δ < multiWeightRIPBound ρ →
        recoveryC0 2 δ ρ_opt ≤ recoveryC0 2 δ ρ ∧
        recoveryC1 δ ρ_opt ≤ recoveryC1 δ ρ) ∧
      (α₃ ^ 2 + α₄ ^ 2 ≤ α₃_opt ^ 2 + α₄_opt ^ 2 →
        lam 0 = 1 ∧ gam 0 = 1 ∧ Antitone lam ∧ Antitone gam) := by
  intro θ lam_opt empty2 α₃_opt α₄_opt ρ_opt
  have hθ_anti : Antitone θ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · dsimp [θ]
      positivity
    · exact absurd hij (by decide)
    · exact le_rfl
  have hθ_mem : ∀ i : Fin 2, θ i ∈ Set.Icc 0 (Real.pi / 2) := fun i ↦ by
    fin_cases i
    · dsimp [θ]
      exact ⟨by positivity, le_rfl⟩
    · dsimp [θ]
      exact ⟨le_rfl, by positivity⟩
  have hopt_mem : ∀ j : Fin 2, lam_opt j ∈ Set.Icc 0 1 := fun j ↦ by
    fin_cases j
    · dsimp [lam_opt]
      exact ⟨zero_le_one, le_rfl⟩
    · dsimp [lam_opt]
      exact ⟨le_rfl, zero_le_one⟩
  have hopt_anti : Antitone lam_opt := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · dsimp [lam_opt]
      exact zero_le_one
    · exact absurd hij (by decide)
    · exact le_rfl
  have hbranch : ∀ w : Fin 2 → ℝ, (∀ j, w j ∈ Set.Icc 0 1) →
      finMaxNonneg (fun i ↦ alpha3Term (w i) (θ i)) = 1 ∧
      Real.sqrt (dMax θ w empty2) = 1 - w 0 := by
    intro w hw
    have hθ0 : θ 0 = Real.pi / 2 := rfl
    have hθ1 : θ 1 = 0 := rfl
    have ha3 : finMaxNonneg (fun i ↦ alpha3Term (w i) (θ i)) = 1 := by
      rw [finMaxNonneg_fin_two _ (alpha3Term_nonneg _ _),
        hθ0, hθ1, alpha3Term_pi_div_two, alpha3Term_zero_angle (hw 1).1,
        max_eq_left (hw 1).2]
    have hd1 : d1 θ w = (w 0 - 1) ^ 2 := by
      rw [d1_def, finMaxNonneg_fin_two _ (d1Term_nonneg _ _),
        hθ0, hθ1, d1Term_pi_div_two, d1Term_zero_angle (hw 1).1,
        max_eq_left (sq_nonneg _)]
    have hdMax : dMax θ w empty2 = (1 - w 0) ^ 2 := by
      rw [dMax_def, hd1, d2_fin_zero, max_eq_left (sq_nonneg _)]
      ring
    have hsqrt : Real.sqrt (dMax θ w empty2) = 1 - w 0 := by
      rw [hdMax, Real.sqrt_sq (sub_nonneg.mpr (hw 0).2)]
    exact ⟨ha3, hsqrt⟩
  have hopt_b := hbranch lam_opt hopt_mem
  have hα₃_opt : α₃_opt = 2 := by
    dsimp [α₃_opt]
    rw [alpha3_def, hopt_b.1]
    norm_num
  have hα₄_opt : α₄_opt = 0 := by
    dsimp [α₄_opt]
    rw [alpha4_def, hopt_b.2]
    simp [lam_opt]
  have hobj_opt : α₃_opt ^ 2 + α₄_opt ^ 2 = 4 := by
    rw [hα₃_opt, hα₄_opt]
    norm_num
  refine ⟨hθ_anti, hθ_mem, hopt_mem, hopt_anti, hα₃_opt, hα₄_opt, hobj_opt, ?_⟩
  intro lam gam hlam hgam lam1 gam1 lam2 gam2 α₃ α₄ ρ
  have hlam1 : lam1 = lam := by ext i; simp [lam1]
  have hgam1 : gam1 = gam := by ext i; simp [gam1]
  have hlam2 : lam2 = empty2 := by ext k; exact Fin.elim0 k
  have hgam2 : gam2 = empty2 := by ext k; exact Fin.elim0 k
  have hb_l := hbranch lam hlam
  have hb_g := hbranch gam hgam
  have hα₃ : α₃ = 2 := by
    dsimp [α₃]
    rw [hlam1, hgam1, alpha3_def, hb_l.1, hb_g.1]
    norm_num
  have hα₄ : α₄ = (1 - lam 0) + (1 - gam 0) := by
    dsimp [α₄]
    rw [hlam1, hgam1, hlam2, hgam2, alpha4_def, hb_l.2, hb_g.2]
  have hobj_le : α₃_opt ^ 2 + α₄_opt ^ 2 ≤ α₃ ^ 2 + α₄ ^ 2 := by
    rw [hobj_opt, hα₃]
    nlinarith [sq_nonneg α₄]
  have hρ_opt : ρ_opt = Real.sqrt (4 / 15) := by
    dsimp [ρ_opt]
    rw [ripRatio_def, hobj_opt]
  have hρ_le : ρ_opt ≤ ρ := by
    dsimp [ρ_opt, ρ]
    rw [ripRatio_def, ripRatio_def]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hobj_le (by norm_num))
  have hρ_opt_nn : 0 ≤ ρ_opt := ripRatio_nonneg _ _
  have hrip_ge : multiWeightRIPBound ρ ≤ multiWeightRIPBound ρ_opt :=
    multiWeightRIPBound_anti hρ_opt_nn hρ_le
  have hrec : ∀ δ : ℝ, 0 ≤ δ → δ < multiWeightRIPBound ρ →
      recoveryC0 2 δ ρ_opt ≤ recoveryC0 2 δ ρ ∧
      recoveryC1 δ ρ_opt ≤ recoveryC1 δ ρ := by
    intro δ hδ0 hδ
    obtain ⟨hδ1, hden⟩ := lt_one_and_denom_pos_of_lt_ripBound (hρ_opt_nn.trans hρ_le) hδ
    exact ⟨recoveryC0_mono 2 hδ0 hδ1 hρ_le hden,
      recoveryC1_mono hδ0 hδ1 hρ_opt_nn hρ_le hden⟩
  have hmin : α₃ ^ 2 + α₄ ^ 2 ≤ α₃_opt ^ 2 + α₄_opt ^ 2 →
      lam 0 = 1 ∧ gam 0 = 1 ∧ Antitone lam ∧ Antitone gam := by
    intro hle
    rw [hobj_opt, hα₃] at hle
    have hα₄0 : α₄ = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    rw [hα₄] at hα₄0
    have hl0 : lam 0 = 1 := by linarith [(hlam 0).2, (hgam 0).2]
    have hg0 : gam 0 = 1 := by linarith [(hlam 0).2, (hgam 0).2]
    have hl_anti : Antitone lam := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact (hlam 1).2.trans hl0.symm.le
      · exact absurd hij (by decide)
      · exact le_rfl
    have hg_anti : Antitone gam := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact (hgam 1).2.trans hg0.symm.le
      · exact absurd hij (by decide)
      · exact le_rfl
    exact ⟨hl0, hg0, hl_anti, hg_anti⟩
  exact ⟨hα₃, hα₄, hobj_le, hrip_ge, hrec, hmin⟩

end PartialCharacterizations

/-! ### 3. Counterexample 1: Strictly Increasing Weights Beat All Antitone Weights (`r < r'`) -/

section CounterexampleRankStrictLt

/-- **Refutation of Remark 3 for `r < r'`** (`multiweight_main.tex`, L367): at `r = 1, r' = 2` and
principal angle `\theta = ![0]`, the strictly increasing positive weights `\lambda_{\mathrm{inc}} =
![1 / 4, 1]` yield `\alpha_3^2 + \alpha_4^2 = 1 / 4`, strictly outperforming **every** pair of
antitone weights `(\lambda_{\mathrm{ant}}, \gamma_{\mathrm{ant}})` in `[0, 1]^2`
(`\alpha_3^2 + \alpha_4^2 \ge 2`) on `multiWeightRIPBound`, `recoveryC0`, `recoveryC0General`, and
`recoveryC1`. -/
theorem not_remark3_antitone_weights_r_lt_r' :
    let θ : Fin 1 → ℝ := ![0]
    let lam_inc : Fin 2 → ℝ := ![1 / 4, 1]
    let lam1_inc : Fin 1 → ℝ := splitWeights1 (by omega : 1 ≤ 2) lam_inc
    let lam2_inc : Fin (2 - 1) → ℝ := splitWeights2 1 lam_inc
    let α₃_inc := alpha3 θ θ lam1_inc lam1_inc
    let α₄_inc := alpha4 θ θ lam1_inc lam1_inc lam2_inc lam2_inc
    let ρ_inc := ripRatio α₃_inc α₄_inc
    let ρ_gen_inc := ripRatioGeneral 1 2 60 α₃_inc α₄_inc
    Antitone θ ∧ (∀ i, θ i ∈ Set.Icc 0 (Real.pi / 2)) ∧
    (∀ j, lam_inc j ∈ Set.Icc 0 1) ∧ 0 < lam_inc 0 ∧ lam_inc 0 < lam_inc 1 ∧
    ¬ Antitone lam_inc ∧
    α₃_inc = 1 / 2 ∧ α₄_inc = 0 ∧
    α₃_inc ^ 2 + α₄_inc ^ 2 = 1 / 4 ∧ ρ_inc = Real.sqrt (1 / 60) ∧
    ∀ lam_ant gam_ant : Fin 2 → ℝ,
      (∀ j, lam_ant j ∈ Set.Icc 0 1) → (∀ j, gam_ant j ∈ Set.Icc 0 1) →
      Antitone lam_ant → Antitone gam_ant →
      let lam1_ant : Fin 1 → ℝ := splitWeights1 (by omega : 1 ≤ 2) lam_ant
      let gam1_ant : Fin 1 → ℝ := splitWeights1 (by omega : 1 ≤ 2) gam_ant
      let lam2_ant : Fin (2 - 1) → ℝ := splitWeights2 1 lam_ant
      let gam2_ant : Fin (2 - 1) → ℝ := splitWeights2 1 gam_ant
      let α₃_ant := alpha3 θ θ lam1_ant gam1_ant
      let α₄_ant := alpha4 θ θ lam1_ant gam1_ant lam2_ant gam2_ant
      let ρ_ant := ripRatio α₃_ant α₄_ant
      let ρ_gen_ant := ripRatioGeneral 1 2 60 α₃_ant α₄_ant
      2 ≤ α₃_ant ^ 2 + α₄_ant ^ 2 ∧
      α₃_inc ^ 2 + α₄_inc ^ 2 < α₃_ant ^ 2 + α₄_ant ^ 2 ∧
      multiWeightRIPBound ρ_ant < multiWeightRIPBound ρ_inc ∧
      multiWeightRIPBound ρ_gen_ant < multiWeightRIPBound ρ_gen_inc ∧
      (∀ δ : ℝ, 0 ≤ δ → δ < multiWeightRIPBound ρ_ant →
        recoveryC0 1 δ ρ_inc < recoveryC0 1 δ ρ_ant ∧
        recoveryC1 δ ρ_inc < recoveryC1 δ ρ_ant) ∧
      (∀ δ : ℝ, 0 ≤ δ → δ < multiWeightRIPBound ρ_gen_ant →
        recoveryC0General 60 δ ρ_gen_inc < recoveryC0General 60 δ ρ_gen_ant ∧
        recoveryC1 δ ρ_gen_inc < recoveryC1 δ ρ_gen_ant) := by
  intro θ lam_inc lam1_inc lam2_inc α₃_inc α₄_inc ρ_inc ρ_gen_inc
  have hθ_anti : Antitone θ := by
    intro i j hij
    fin_cases i; fin_cases j; exact le_rfl
  have hθ_mem : ∀ i : Fin 1, θ i ∈ Set.Icc 0 (Real.pi / 2) := fun i ↦ by
    fin_cases i; exact ⟨le_rfl, by positivity⟩
  have hinc_mem : ∀ j : Fin 2, lam_inc j ∈ Set.Icc 0 1 := fun j ↦ by
    fin_cases j
    · dsimp [lam_inc]
      exact ⟨by norm_num, by norm_num⟩
    · dsimp [lam_inc]
      exact ⟨zero_le_one, le_rfl⟩
  have hinc_pos : 0 < lam_inc 0 := by dsimp [lam_inc]; norm_num
  have hinc_lt : lam_inc 0 < lam_inc 1 := by dsimp [lam_inc]; norm_num
  have hnot_anti : ¬ Antitone lam_inc := fun h ↦ by linarith [h (by decide : (0 : Fin 2) ≤ 1)]
  have heval : ∀ lam gam : Fin 2 → ℝ,
      (∀ j, lam j ∈ Set.Icc 0 1) → (∀ j, gam j ∈ Set.Icc 0 1) →
      let lam1 := splitWeights1 (by omega : 1 ≤ 2) lam
      let gam1 := splitWeights1 (by omega : 1 ≤ 2) gam
      let lam2 := splitWeights2 1 lam
      let gam2 := splitWeights2 1 gam
      alpha3 θ θ lam1 gam1 = lam 0 + gam 0 ∧
      alpha4 θ θ lam1 gam1 lam2 gam2 = (1 - lam 1) + (1 - gam 1) := by
    intro lam gam hlam hgam lam1 gam1 lam2 gam2
    have hθ0 : θ 0 = 0 := rfl
    have hl1 : lam1 0 = lam 0 := by simp [lam1]
    have hg1 : gam1 0 = gam 0 := by simp [gam1]
    have hl2 : lam2 0 = lam 1 := by simp [lam2]
    have hg2 : gam2 0 = gam 1 := by simp [gam2]
    have ha3 : alpha3 θ θ lam1 gam1 = lam 0 + gam 0 := by
      rw [alpha3_def, finMaxNonneg_fin_one _ (alpha3Term_nonneg _ _),
        finMaxNonneg_fin_one _ (alpha3Term_nonneg _ _), hθ0, hl1, hg1,
        alpha3Term_zero_angle (hlam 0).1, alpha3Term_zero_angle (hgam 0).1]
    have hd1_l : d1 θ lam1 = 0 := by
      rw [d1_def, finMaxNonneg_fin_one _ (d1Term_nonneg _ _), hθ0, hl1,
        d1Term_zero_angle (hlam 0).1]
    have hd1_g : d1 θ gam1 = 0 := by
      rw [d1_def, finMaxNonneg_fin_one _ (d1Term_nonneg _ _), hθ0, hg1,
        d1Term_zero_angle (hgam 0).1]
    have hd2_l : d2 lam2 = (1 - lam 1) ^ 2 := by
      rw [d2_def, finMaxNonneg_fin_one _ (sq_nonneg _), hl2]
      ring
    have hd2_g : d2 gam2 = (1 - gam 1) ^ 2 := by
      rw [d2_def, finMaxNonneg_fin_one _ (sq_nonneg _), hg2]
      ring
    have ha4 : alpha4 θ θ lam1 gam1 lam2 gam2 = (1 - lam 1) + (1 - gam 1) := by
      rw [alpha4_def, dMax_def, dMax_def, hd1_l, hd1_g, hd2_l, hd2_g,
        max_eq_right (sq_nonneg _), max_eq_right (sq_nonneg _),
        Real.sqrt_sq (sub_nonneg.mpr (hlam 1).2), Real.sqrt_sq (sub_nonneg.mpr (hgam 1).2)]
    exact ⟨ha3, ha4⟩
  have hinc_ev := heval lam_inc lam_inc hinc_mem hinc_mem
  have hα₃_inc : α₃_inc = 1 / 2 := by
    dsimp [α₃_inc]
    rw [hinc_ev.1]
    simp [lam_inc]
    norm_num
  have hα₄_inc : α₄_inc = 0 := by
    dsimp [α₄_inc]
    rw [hinc_ev.2]
    simp [lam_inc]
  have hobj_inc : α₃_inc ^ 2 + α₄_inc ^ 2 = 1 / 4 := by
    rw [hα₃_inc, hα₄_inc]
    norm_num
  have hρ_inc : ρ_inc = Real.sqrt (1 / 60) := by
    dsimp [ρ_inc]
    rw [ripRatio_def, hobj_inc]
    norm_num
  refine ⟨hθ_anti, hθ_mem, hinc_mem, hinc_pos, hinc_lt, hnot_anti,
    hα₃_inc, hα₄_inc, hobj_inc, hρ_inc, ?_⟩
  intro lam_ant gam_ant hlam_ant hgam_ant hanti_l hanti_g
    lam1_ant gam1_ant lam2_ant gam2_ant α₃_ant α₄_ant ρ_ant ρ_gen_ant
  have hant_ev := heval lam_ant gam_ant hlam_ant hgam_ant
  have hl_ord : lam_ant 1 ≤ lam_ant 0 := hanti_l (by decide : (0 : Fin 2) ≤ 1)
  have hg_ord : gam_ant 1 ≤ gam_ant 0 := hanti_g (by decide : (0 : Fin 2) ≤ 1)
  have hsum_ge : 2 ≤ α₃_ant + α₄_ant := by
    dsimp [α₃_ant, α₄_ant]
    rw [hant_ev.1, hant_ev.2]
    linarith
  have hobj_ge : 2 ≤ α₃_ant ^ 2 + α₄_ant ^ 2 := by
    have h1 : 4 ≤ (α₃_ant + α₄_ant) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (α₃_ant - α₄_ant)]
  have hobj_lt : α₃_inc ^ 2 + α₄_inc ^ 2 < α₃_ant ^ 2 + α₄_ant ^ 2 := by linarith
  have hρ_inc_nn : 0 ≤ ρ_inc := ripRatio_nonneg _ _
  have hρ_lt : ρ_inc < ρ_ant := by
    dsimp [ρ_inc, ρ_ant]
    rw [ripRatio_def, ripRatio_def]
    exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right hobj_lt (by norm_num))
  have hρ_gen_inc_nn : 0 ≤ ρ_gen_inc := ripRatioGeneral_nonneg _ _ _ _ _
  have hρ_gen_lt : ρ_gen_inc < ρ_gen_ant := by
    dsimp [ρ_gen_inc, ρ_gen_ant]
    rw [ripRatioGeneral_def, ripRatioGeneral_def, hα₃_inc, hα₄_inc]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hα₃_sq : 0 ≤ α₃_ant ^ 2 := sq_nonneg _
    have hα₄_sq : 0 ≤ α₄_ant ^ 2 := sq_nonneg _
    norm_num
    nlinarith
  refine ⟨hobj_ge, hobj_lt, multiWeightRIPBound_strictAnti hρ_inc_nn hρ_lt,
    multiWeightRIPBound_strictAnti hρ_gen_inc_nn hρ_gen_lt, ?_, ?_⟩
  · intro δ hδ0 hδ
    exact ⟨recoveryC0_strictMono (by norm_num) hδ0 hρ_inc_nn hρ_lt hδ,
      recoveryC1_strictMono hδ0 hρ_inc_nn hρ_lt hδ⟩
  · intro δ hδ0 hδ
    exact ⟨recoveryC0General_strictMono (by norm_num) hδ0 hρ_gen_inc_nn hρ_gen_lt hδ,
      recoveryC1_strictMono hδ0 hρ_gen_inc_nn hρ_gen_lt hδ⟩

end CounterexampleRankStrictLt

/-! ### 4. Counterexample 2: Strictly Increasing Weights Beat All Antitone Weights (`r = r' = 2`) -/

section CounterexampleEqualRank

private def weightStepOk (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let a : ℤ := t.1
  let b : ℤ := t.2.1
  let s : ℤ := t.2.2.1
  let d : ℤ := t.2.2.2.1
  let a3 : ℤ := t.2.2.2.2
  decide (7000 ≤ a ∧ a ≤ b ∧ b ≤ 10000 ∧ b ≤ s ∧
    5 * s ^ 2 ≤ 2 * b ^ 2 + 3 * 10000 ^ 2 ∧
    5 * d ^ 2 * s ^ 2 * (2 * b ^ 2 + 3 * 10000 ^ 2) ≤
      5 * 10000 ^ 2 * (s - b) ^ 2 * (2 * b ^ 2 + 3 * 10000 ^ 2) +
        6 * s ^ 2 * (10000 ^ 2 - b ^ 2) ^ 2 ∧
    a3 ^ 2 * (a ^ 2 + 7 * 10000 ^ 2) ≤ a ^ 4 + 7 * 10000 ^ 4 ∧
    129800 ≤ 13 * a3 + d)

private def checkWeightCover (lo : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | [t] => decide (t.1 = lo ∧ t.2.1 = 10000) && weightStepOk t
  | t :: u :: ts =>
      decide (t.1 = lo ∧ t.1 ≤ t.2.1) && weightStepOk t && checkWeightCover t.2.1 (u :: ts)

private def weightCoverList : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (8200, 8550, 9446, 1686, 9855), (8550, 8730, 9512, 1475, 9872),
    (8730, 8850, 9556, 1334, 9882), (8850, 8930, 9586, 1240, 9890),
    (8930, 8990, 9608, 1170, 9895), (8990, 9050, 9631, 1100, 9900),
    (9050, 9090, 9646, 1053, 9904), (9090, 9120, 9657, 1018, 9907),
    (9120, 9160, 9672, 971, 9910),  (9160, 9190, 9684, 937, 9913),
    (9190, 9210, 9691, 913, 9915),  (9210, 9240, 9703, 879, 9917),
    (9240, 9270, 9714, 843, 9920),  (9270, 9290, 9722, 820, 9922),
    (9290, 9310, 9729, 797, 9924),  (9310, 9340, 9741, 762, 9926),
    (9340, 9370, 9752, 727, 9929),  (9370, 9390, 9760, 704, 9931),
    (9390, 9410, 9768, 681, 9933),  (9410, 9440, 9779, 646, 9935),
    (9440, 9470, 9791, 611, 9938),  (9470, 9500, 9803, 577, 9941),
    (9500, 9540, 9818, 530, 9944),  (9540, 9580, 9834, 484, 9948),
    (9580, 9630, 9853, 426, 9952),  (9630, 9680, 9873, 368, 9957),
    (9680, 9740, 9896, 298, 9962),  (9740, 9820, 9928, 206, 9969),
    (9820, 9920, 9968, 91, 9978),   (9920, 10000, 10000, 0, 9990) ]

private lemma checkWeightCover_valid :
    checkWeightCover 8200 weightCoverList = true := by
  decide

private lemma checkWeightCover_mem (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (lo : ℕ) (w : ℝ)
    (hc : checkWeightCover lo L = true) (hlo : (lo : ℝ) / 10000 ≤ w) (hw1 : w ≤ 1) :
    ∃ t ∈ L, weightStepOk t = true ∧ (t.1 : ℝ) / 10000 ≤ w ∧ w ≤ (t.2.1 : ℝ) / 10000 := by
  induction L generalizing lo with
  | nil => simp [checkWeightCover] at hc
  | cons t ts ih =>
    cases ts with
    | nil =>
      simp only [checkWeightCover, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨ht1, ht2⟩, hstep⟩
      refine ⟨t, List.Mem.head _, hstep, ?_, ?_⟩
      · rw [ht1]
        exact hlo
      · rw [ht2]
        norm_num
        exact hw1
    | cons u us =>
      simp only [checkWeightCover, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨ht1, _⟩, hstep⟩, htail⟩
      by_cases hw_le : w ≤ (t.2.1 : ℝ) / 10000
      · refine ⟨t, List.Mem.head _, hstep, ?_, hw_le⟩
        rw [ht1]
        exact hlo
      · push Not at hw_le
        obtain ⟨s, hs_mem, hs_ok, hs1, hs2⟩ := ih t.2.1 htail hw_le.le
        exact ⟨s, List.Mem.tail t hs_mem, hs_ok, hs1, hs2⟩

private lemma cos_sq_arccos_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.cos (Real.arccos (Real.sqrt p)) ^ 2 = p := by
  have hs0 : -1 ≤ Real.sqrt p := by linarith [Real.sqrt_nonneg p]
  have hs1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1
  rw [Real.cos_arccos hs0 hs1, Real.sq_sqrt hp0]

private lemma sin_sq_arccos_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.sin (Real.arccos (Real.sqrt p)) ^ 2 = 1 - p := by
  linarith [Real.cos_sq_add_sin_sq (Real.arccos (Real.sqrt p)), cos_sq_arccos_sqrt hp0 hp1]

private lemma alpha3Term_theta0_sq (w : ℝ) :
    alpha3Term w (Real.arccos (Real.sqrt (1 / 8))) ^ 2 = (w ^ 4 + 7) / (w ^ 2 + 7) := by
  have hc : Real.cos (Real.arccos (Real.sqrt (1 / 8))) ^ 2 = 1 / 8 :=
    cos_sq_arccos_sqrt (by norm_num) (by norm_num)
  have hs : Real.sin (Real.arccos (Real.sqrt (1 / 8))) ^ 2 = 7 / 8 := by
    rw [sin_sq_arccos_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [alpha3Term_def, hc, hs]
  have hd : w ^ 2 * (1 / 8) + 7 / 8 ≠ 0 := by positivity
  simp only [hd, ↓reduceIte]
  rw [Real.sq_sqrt (by positivity)]
  field_simp

private lemma alpha3Term_theta0_ge_lb (w : ℝ) :
    (9831 : ℝ) / 10000 ≤ alpha3Term w (Real.arccos (Real.sqrt (1 / 8))) := by
  refine (sq_le_sq₀ (by norm_num) (alpha3Term_nonneg _ _)).mp ?_
  rw [alpha3Term_theta0_sq, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (200 * w ^ 2 - 9665 / 100)]

private lemma alpha3Term_theta0_monoOn :
    MonotoneOn (fun w ↦ alpha3Term w (Real.arccos (Real.sqrt (1 / 8)))) (Set.Icc (7 / 10) 1) := by
  intro w₁ hw₁ w₂ hw₂ h₁₂
  refine (sq_le_sq₀ (alpha3Term_nonneg _ _) (alpha3Term_nonneg _ _)).mp ?_
  rw [alpha3Term_theta0_sq, alpha3Term_theta0_sq, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1sq : (49 : ℝ) / 100 ≤ w₁ ^ 2 := by nlinarith [hw₁.1]
  have h2sq : w₁ ^ 2 ≤ w₂ ^ 2 := by nlinarith [hw₁.1, hw₂.1]
  have hfac : 0 ≤ w₁ ^ 2 * w₂ ^ 2 + 7 * (w₁ ^ 2 + w₂ ^ 2) - 7 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h2sq) hfac]

private lemma alpha3Term_theta1_sq (w : ℝ) :
    alpha3Term w (Real.arccos (Real.sqrt (2 / 5))) ^ 2 = (2 * w ^ 4 + 3) / (2 * w ^ 2 + 3) := by
  have hc : Real.cos (Real.arccos (Real.sqrt (2 / 5))) ^ 2 = 2 / 5 :=
    cos_sq_arccos_sqrt (by norm_num) (by norm_num)
  have hs : Real.sin (Real.arccos (Real.sqrt (2 / 5))) ^ 2 = 3 / 5 := by
    rw [sin_sq_arccos_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [alpha3Term_def, hc, hs]
  have hd : w ^ 2 * (2 / 5) + 3 / 5 ≠ 0 := by positivity
  simp only [hd, ↓reduceIte]
  rw [Real.sq_sqrt (by positivity)]
  field_simp

private lemma d1Term_theta0_eq (w : ℝ) :
    let D := (w ^ 2 + 7) / 8
    d1Term w (Real.arccos (Real.sqrt (1 / 8))) =
      (w / Real.sqrt D - 1) ^ 2 + 7 * (1 - w ^ 2) ^ 2 / (8 * (w ^ 2 + 7)) := by
  have hc : Real.cos (Real.arccos (Real.sqrt (1 / 8))) ^ 2 = 1 / 8 :=
    cos_sq_arccos_sqrt (by norm_num) (by norm_num)
  have hs : Real.sin (Real.arccos (Real.sqrt (1 / 8))) ^ 2 = 7 / 8 := by
    rw [sin_sq_arccos_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [d1Term_def, hc, hs]
  have hd : w ^ 2 * (1 / 8) + 7 / 8 ≠ 0 := by positivity
  simp only [hd, ↓reduceIte]
  have heqD : w ^ 2 * (1 / 8) + 7 / 8 = (w ^ 2 + 7) / 8 := by ring
  rw [heqD]
  congr 1
  field_simp

private lemma d1Term_theta1_eq (w : ℝ) :
    let D := (2 * w ^ 2 + 3) / 5
    d1Term w (Real.arccos (Real.sqrt (2 / 5))) =
      (w / Real.sqrt D - 1) ^ 2 + 6 * (1 - w ^ 2) ^ 2 / (5 * (2 * w ^ 2 + 3)) := by
  have hc : Real.cos (Real.arccos (Real.sqrt (2 / 5))) ^ 2 = 2 / 5 :=
    cos_sq_arccos_sqrt (by norm_num) (by norm_num)
  have hs : Real.sin (Real.arccos (Real.sqrt (2 / 5))) ^ 2 = 3 / 5 := by
    rw [sin_sq_arccos_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [d1Term_def, hc, hs]
  have hd : w ^ 2 * (2 / 5) + 3 / 5 ≠ 0 := by positivity
  simp only [hd, ↓reduceIte]
  have heqD : w ^ 2 * (2 / 5) + 3 / 5 = (2 * w ^ 2 + 3) / 5 := by ring
  rw [heqD]
  congr 1
  field_simp
  ring

private lemma d1Term_theta1_ge_of_rat (b sLo : ℝ) (hb0 : 0 ≤ b) (hs_pos : 0 < sLo)
    (hbs : b ≤ sLo) (hs_sq : sLo ^ 2 ≤ (2 * b ^ 2 + 3) / 5) :
    (1 - b / sLo) ^ 2 + 6 * (1 - b ^ 2) ^ 2 / (5 * (2 * b ^ 2 + 3)) ≤
      d1Term b (Real.arccos (Real.sqrt (2 / 5))) := by
  rw [d1Term_theta1_eq]
  set D := (2 * b ^ 2 + 3) / 5
  have hD_pos : 0 < D := by positivity
  have hs_le_sqrt : sLo ≤ Real.sqrt D := Real.le_sqrt_of_sq_le hs_sq
  have hsqrt_pos : 0 < Real.sqrt D := hs_pos.trans_le hs_le_sqrt
  have hdiv_le : b / Real.sqrt D ≤ b / sLo :=
    div_le_div_of_nonneg_left hb0 hs_pos hs_le_sqrt
  have hb_le_s : b / sLo ≤ 1 := (div_le_one hs_pos).mpr hbs
  have hsub_nn : 0 ≤ 1 - b / sLo := sub_nonneg.mpr hb_le_s
  have hsub_le : 1 - b / sLo ≤ 1 - b / Real.sqrt D := by linarith
  have hsq : (1 - b / sLo) ^ 2 ≤ (b / Real.sqrt D - 1) ^ 2 := by
    have h1 : (b / Real.sqrt D - 1) ^ 2 = (1 - b / Real.sqrt D) ^ 2 := by ring
    rw [h1]
    exact pow_le_pow_left₀ hsub_nn hsub_le 2
  linarith

private lemma d1Term_theta0_le_of_rat (w sHi : ℝ) (hw0 : 0 ≤ w) (hs_pos : 0 < sHi)
    (hw_D : w ^ 2 ≤ (w ^ 2 + 7) / 8) (hs_sq : (w ^ 2 + 7) / 8 ≤ sHi ^ 2) :
    d1Term w (Real.arccos (Real.sqrt (1 / 8))) ≤
      (1 - w / sHi) ^ 2 + 7 * (1 - w ^ 2) ^ 2 / (8 * (w ^ 2 + 7)) := by
  rw [d1Term_theta0_eq]
  set D := (w ^ 2 + 7) / 8
  have hD_pos : 0 < D := by positivity
  have hsqrt_le : Real.sqrt D ≤ sHi := Real.sqrt_le_iff.mpr ⟨hs_pos.le, hs_sq⟩
  have hw_le_sqrt : w ≤ Real.sqrt D := Real.le_sqrt_of_sq_le hw_D
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hw_le_1 : w / Real.sqrt D ≤ 1 := (div_le_one hsqrt_pos).mpr hw_le_sqrt
  have hdiv_le : w / sHi ≤ w / Real.sqrt D :=
    div_le_div_of_nonneg_left hw0 hsqrt_pos hsqrt_le
  have hsq : (w / Real.sqrt D - 1) ^ 2 ≤ (1 - w / sHi) ^ 2 := by
    have h1 : (w / Real.sqrt D - 1) ^ 2 = (1 - w / Real.sqrt D) ^ 2 := by ring
    rw [h1]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hw_le_1) (by linarith) 2
  linarith

private lemma d1Term_theta1_le_of_rat (w sHi : ℝ) (hw0 : 0 ≤ w) (hs_pos : 0 < sHi)
    (hw_D : w ^ 2 ≤ (2 * w ^ 2 + 3) / 5) (hs_sq : (2 * w ^ 2 + 3) / 5 ≤ sHi ^ 2) :
    d1Term w (Real.arccos (Real.sqrt (2 / 5))) ≤
      (1 - w / sHi) ^ 2 + 6 * (1 - w ^ 2) ^ 2 / (5 * (2 * w ^ 2 + 3)) := by
  rw [d1Term_theta1_eq]
  set D := (2 * w ^ 2 + 3) / 5
  have hD_pos : 0 < D := by positivity
  have hsqrt_le : Real.sqrt D ≤ sHi := Real.sqrt_le_iff.mpr ⟨hs_pos.le, hs_sq⟩
  have hw_le_sqrt : w ≤ Real.sqrt D := Real.le_sqrt_of_sq_le hw_D
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hw_le_1 : w / Real.sqrt D ≤ 1 := (div_le_one hsqrt_pos).mpr hw_le_sqrt
  have hdiv_le : w / sHi ≤ w / Real.sqrt D :=
    div_le_div_of_nonneg_left hw0 hsqrt_pos hsqrt_le
  have hsq : (w / Real.sqrt D - 1) ^ 2 ≤ (1 - w / sHi) ^ 2 := by
    have h1 : (w / Real.sqrt D - 1) ^ 2 = (1 - w / Real.sqrt D) ^ 2 := by ring
    rw [h1]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hw_le_1) (by linarith) 2
  linarith

private lemma sLo_sq_le_of_int {bN sN : ℕ}
    (h : (5 : ℤ) * (sN : ℤ) ^ 2 ≤ 2 * (bN : ℤ) ^ 2 + 3 * 10000 ^ 2) :
    ((sN : ℝ) / 10000) ^ 2 ≤ (2 * ((bN : ℝ) / 10000) ^ 2 + 3) / 5 := by
  have hR : (5 : ℝ) * (sN : ℝ) ^ 2 ≤ 2 * (bN : ℝ) ^ 2 + 3 * 10000 ^ 2 := by exact_mod_cast h
  rw [le_div_iff₀ (by norm_num)]
  have hfac : ((sN : ℝ) / 10000) ^ 2 * 5 * 10000 ^ 2 = (5 : ℝ) * (sN : ℝ) ^ 2 := by ring
  have hfacR : (2 * ((bN : ℝ) / 10000) ^ 2 + 3) * 10000 ^ 2 =
      2 * (bN : ℝ) ^ 2 + 3 * 10000 ^ 2 := by ring
  have hmul : ((sN : ℝ) / 10000) ^ 2 * 5 * 10000 ^ 2 ≤
      (2 * ((bN : ℝ) / 10000) ^ 2 + 3) * 10000 ^ 2 := by
    linarith only [hR, hfac, hfacR]
  exact le_of_mul_le_mul_right hmul (by norm_num)

private lemma dLo_sq_le_scaled {b s d c : ℝ} (hc : 0 < c) (hs : 0 < s)
    (h : 5 * d ^ 2 * s ^ 2 * (2 * b ^ 2 + 3 * c ^ 2) ≤
      5 * c ^ 2 * (s - b) ^ 2 * (2 * b ^ 2 + 3 * c ^ 2) + 6 * s ^ 2 * (c ^ 2 - b ^ 2) ^ 2) :
    (d / c) ^ 2 ≤
      (1 - (b / c) / (s / c)) ^ 2 +
        6 * (1 - (b / c) ^ 2) ^ 2 / (5 * (2 * (b / c) ^ 2 + 3)) := by
  have hbc_pos : 0 < 2 * b ^ 2 + 3 * c ^ 2 := by positivity
  have hden_pos : 0 < c ^ 2 * s ^ 2 * 5 * (2 * b ^ 2 + 3 * c ^ 2) := by positivity
  have hlhs : (d / c) ^ 2 =
      (5 * d ^ 2 * s ^ 2 * (2 * b ^ 2 + 3 * c ^ 2)) /
        (c ^ 2 * s ^ 2 * 5 * (2 * b ^ 2 + 3 * c ^ 2)) := by
    field_simp [hc.ne', hs.ne', hbc_pos.ne']
  have h1 : (1 - (b / c) / (s / c)) ^ 2 = (s - b) ^ 2 / s ^ 2 := by
    field_simp [hc.ne', hs.ne']
  have h2 : 6 * (1 - (b / c) ^ 2) ^ 2 / (5 * (2 * (b / c) ^ 2 + 3)) =
      6 * (c ^ 2 - b ^ 2) ^ 2 / (5 * c ^ 2 * (2 * b ^ 2 + 3 * c ^ 2)) := by
    have hnum : 1 - (b / c) ^ 2 = (c ^ 2 - b ^ 2) / c ^ 2 := by field_simp [hc.ne']
    have hden : 2 * (b / c) ^ 2 + 3 = (2 * b ^ 2 + 3 * c ^ 2) / c ^ 2 := by field_simp [hc.ne']
    rw [hnum, hden]
    field_simp [hc.ne', hbc_pos.ne']
  have hrhs : (1 - (b / c) / (s / c)) ^ 2 +
        6 * (1 - (b / c) ^ 2) ^ 2 / (5 * (2 * (b / c) ^ 2 + 3)) =
      (5 * c ^ 2 * (s - b) ^ 2 * (2 * b ^ 2 + 3 * c ^ 2) +
        6 * s ^ 2 * (c ^ 2 - b ^ 2) ^ 2) /
        (c ^ 2 * s ^ 2 * 5 * (2 * b ^ 2 + 3 * c ^ 2)) := by
    rw [h1, h2]
    field_simp [hc.ne', hs.ne', hbc_pos.ne']
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_right h hden_pos.le

private lemma dLo_sq_le_of_int {bN sN dN : ℕ} (hs_pos : 0 < (sN : ℝ) / 10000)
    (h : (5 : ℤ) * (dN : ℤ) ^ 2 * (sN : ℤ) ^ 2 * (2 * (bN : ℤ) ^ 2 + 3 * 10000 ^ 2) ≤
      5 * 10000 ^ 2 * ((sN : ℤ) - (bN : ℤ)) ^ 2 * (2 * (bN : ℤ) ^ 2 + 3 * 10000 ^ 2) +
        6 * (sN : ℤ) ^ 2 * (10000 ^ 2 - (bN : ℤ) ^ 2) ^ 2) :
    ((dN : ℝ) / 10000) ^ 2 ≤
      (1 - ((bN : ℝ) / 10000) / ((sN : ℝ) / 10000)) ^ 2 +
        6 * (1 - ((bN : ℝ) / 10000) ^ 2) ^ 2 / (5 * (2 * ((bN : ℝ) / 10000) ^ 2 + 3)) := by
  have hsN : (0 : ℝ) < sN := by linarith only [hs_pos]
  have hR := (Int.cast_le (R := ℝ)).mpr h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat] at hR
  exact dLo_sq_le_scaled (by norm_num) hsN hR

private lemma a3Lo_sq_le_of_int {aN a3N : ℕ}
    (h : (a3N : ℤ) ^ 2 * ((aN : ℤ) ^ 2 + 7 * 10000 ^ 2) ≤ (aN : ℤ) ^ 4 + 7 * 10000 ^ 4) :
    ((a3N : ℝ) / 10000) ^ 2 ≤ (((aN : ℝ) / 10000) ^ 4 + 7) / (((aN : ℝ) / 10000) ^ 2 + 7) := by
  have hR : (a3N : ℝ) ^ 2 * ((aN : ℝ) ^ 2 + 7 * 10000 ^ 2) ≤
      (aN : ℝ) ^ 4 + 7 * 10000 ^ 4 := by exact_mod_cast h
  rw [le_div_iff₀ (by positivity)]
  have hL : ((a3N : ℝ) / 10000) ^ 2 * (((aN : ℝ) / 10000) ^ 2 + 7) * 10000 ^ 4 =
      (a3N : ℝ) ^ 2 * ((aN : ℝ) ^ 2 + 7 * 10000 ^ 2) := by ring
  have hRHS : (((aN : ℝ) / 10000) ^ 4 + 7) * 10000 ^ 4 =
      (aN : ℝ) ^ 4 + 7 * 10000 ^ 4 := by ring
  have hmul : ((a3N : ℝ) / 10000) ^ 2 * (((aN : ℝ) / 10000) ^ 2 + 7) * 10000 ^ 4 ≤
      (((aN : ℝ) / 10000) ^ 4 + 7) * 10000 ^ 4 := by
    linarith only [hR, hL, hRHS]
  exact le_of_mul_le_mul_right hmul (by norm_num)

private lemma single_branch_linear_lb (w : Fin 2 → ℝ) (g : Fin (2 - 2) → ℝ)
    (hw : ∀ j, w j ∈ Set.Icc 0 1) (hanti : Antitone w) :
    (649 : ℝ) / 50 ≤
      13 * finMaxNonneg
          (fun i ↦ alpha3Term (w i)
            (![Real.arccos (Real.sqrt (1 / 8)), Real.arccos (Real.sqrt (2 / 5))] i)) +
        Real.sqrt
          (dMax ![Real.arccos (Real.sqrt (1 / 8)), Real.arccos (Real.sqrt (2 / 5))] w g) := by
  let θ : Fin 2 → ℝ := ![Real.arccos (Real.sqrt (1 / 8)), Real.arccos (Real.sqrt (2 / 5))]
  have hθ0 : θ 0 = Real.arccos (Real.sqrt (1 / 8)) := rfl
  have hθ1 : θ 1 = Real.arccos (Real.sqrt (2 / 5)) := rfl
  have hw10 : w 1 ≤ w 0 := hanti (by decide : (0 : Fin 2) ≤ 1)
  have ha3_le : alpha3Term (w 0) (θ 0) ≤ finMaxNonneg (fun i ↦ alpha3Term (w i) (θ i)) :=
    le_finMaxNonneg (fun i ↦ alpha3Term (w i) (θ i)) 0
  have hd1_le : d1Term (w 1) (θ 1) ≤ dMax θ w g := by
    rw [dMax_def, d1_def]
    exact le_max_of_le_left (le_finMaxNonneg (fun i ↦ d1Term (w i) (θ i)) 1)
  have hd1_sqrt : Real.sqrt (d1Term (w 1) (θ 1)) ≤ Real.sqrt (dMax θ w g) :=
    Real.sqrt_le_sqrt hd1_le
  by_cases hcut : w 0 ≤ 41 / 50
  · have hw1_le : w 1 ≤ 41 / 50 := hw10.trans hcut
    have ha3_ge : (9831 : ℝ) / 10000 ≤ alpha3Term (w 0) (θ 0) := by
      rw [hθ0]
      exact alpha3Term_theta0_ge_lb (w 0)
    have hd1_ge_cut : d1Term (41 / 50) (θ 1) ≤ d1Term (w 1) (θ 1) :=
      d1Term_antitoneOn_weight (θ 1) (hw 1) ⟨by norm_num, by norm_num⟩ hw1_le
    have hsqrt_cut : (1997 : ℝ) / 10000 ≤ Real.sqrt (d1Term (41 / 50) (θ 1)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hθ1]
      have hrat := d1Term_theta1_ge_of_rat (41 / 50) (233 / 250) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hnum : ((1997 : ℝ) / 10000) ^ 2 ≤
          (1 - (41 / 50 : ℝ) / (233 / 250)) ^ 2 +
            6 * (1 - (41 / 50 : ℝ) ^ 2) ^ 2 / (5 * (2 * (41 / 50 : ℝ) ^ 2 + 3)) := by
        norm_num
      exact hnum.trans hrat
    have hd_ge : (1997 : ℝ) / 10000 ≤ Real.sqrt (dMax θ w g) :=
      hsqrt_cut.trans ((Real.sqrt_le_sqrt hd1_ge_cut).trans hd1_sqrt)
    linarith only [ha3_ge, ha3_le, hd_ge]
  · push Not at hcut
    obtain ⟨t, _, ht_ok, hta, htb⟩ :=
      checkWeightCover_mem weightCoverList 8200 (w 0) checkWeightCover_valid
        (by linarith only [hcut]) (hw 0).2
    simp only [weightStepOk, decide_eq_true_eq] at ht_ok
    rcases ht_ok with ⟨h7, hab, hb1, hbs, hs_sq, hd_sq, ha3_sq, hcomb⟩
    have ha_7 : (7 : ℝ) / 10 ≤ (t.1 : ℝ) / 10000 := by
      have hZ : (7000 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast h7
      linarith only [hZ]
    have hab_r : (t.1 : ℝ) / 10000 ≤ (t.2.1 : ℝ) / 10000 := by
      have hZ : (t.1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hab
      linarith only [hZ]
    have hb1_r : (t.2.1 : ℝ) / 10000 ≤ 1 := by
      have hZ : (t.2.1 : ℝ) ≤ 10000 := by exact_mod_cast hb1
      linarith only [hZ]
    have ha_le_1 : (t.1 : ℝ) / 10000 ≤ 1 := hab_r.trans hb1_r
    have hbs_r : (t.2.1 : ℝ) / 10000 ≤ (t.2.2.1 : ℝ) / 10000 := by
      have hZ : (t.2.1 : ℝ) ≤ (t.2.2.1 : ℝ) := by exact_mod_cast hbs
      linarith only [hZ]
    have hb_pos : 0 < (t.2.1 : ℝ) / 10000 := by linarith only [ha_7, hab_r]
    have hs_pos : 0 < (t.2.2.1 : ℝ) / 10000 := hb_pos.trans_le hbs_r
    have hs_sq_r := sLo_sq_le_of_int hs_sq
    have hd_sq_r := dLo_sq_le_of_int hs_pos hd_sq
    have ha3_sq_r := a3Lo_sq_le_of_int ha3_sq
    have hcomb_r : (649 : ℝ) / 50 ≤ 13 * ((t.2.2.2.2 : ℝ) / 10000) + (t.2.2.2.1 : ℝ) / 10000 := by
      have hZ : (129800 : ℝ) ≤ 13 * (t.2.2.2.2 : ℝ) + (t.2.2.2.1 : ℝ) := by exact_mod_cast hcomb
      linarith only [hZ]
    have ha3_a_le : (t.2.2.2.2 : ℝ) / 10000 ≤ alpha3Term ((t.1 : ℝ) / 10000) (θ 0) := by
      rw [hθ0]
      refine (sq_le_sq₀ (by positivity) (alpha3Term_nonneg _ _)).mp ?_
      rw [alpha3Term_theta0_sq]
      exact ha3_sq_r
    have ha3_w0_le : alpha3Term ((t.1 : ℝ) / 10000) (θ 0) ≤ alpha3Term (w 0) (θ 0) := by
      rw [hθ0]
      exact alpha3Term_theta0_monoOn ⟨ha_7, ha_le_1⟩ ⟨ha_7.trans hta, (hw 0).2⟩ hta
    have hd_b_le : (t.2.2.2.1 : ℝ) / 10000 ≤ Real.sqrt (d1Term ((t.2.1 : ℝ) / 10000) (θ 1)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hθ1]
      exact hd_sq_r.trans
        (d1Term_theta1_ge_of_rat ((t.2.1 : ℝ) / 10000) ((t.2.2.1 : ℝ) / 10000)
          hb_pos.le hs_pos hbs_r hs_sq_r)
    have hd_w1_le : d1Term ((t.2.1 : ℝ) / 10000) (θ 1) ≤ d1Term (w 1) (θ 1) :=
      d1Term_antitoneOn_weight (θ 1) (hw 1) ⟨hb_pos.le, hb1_r⟩ (hw10.trans htb)
    have hd_sqrt_le : Real.sqrt (d1Term ((t.2.1 : ℝ) / 10000) (θ 1)) ≤
        Real.sqrt (d1Term (w 1) (θ 1)) :=
      Real.sqrt_le_sqrt hd_w1_le
    linarith only [ha3_le, hd1_sqrt, hcomb_r, ha3_a_le, ha3_w0_le, hd_b_le, hd_sqrt_le]

/-- **Refutation of Remark 3 for equal rank `r = r' = 2`** (`multiweight_main.tex`, L367): for
non-increasing principal angles `\theta = ![\arccos\sqrt{1/8}, \arccos\sqrt{2/5}]`, the strictly
increasing weights `\lambda_{\mathrm{inc}} = ![37/40, 19/20]` strictly outperform **every**
independent pair of antitone weights `(\lambda_{\mathrm{ant}}, \gamma_{\mathrm{ant}})` in
`[0, 1]^2` on `\alpha_3^2 + \alpha_4^2`, `multiWeightRIPBound`, `recoveryC0`, and `recoveryC1`. -/
theorem not_remark3_antitone_weights_eq_rank :
    let θ : Fin 2 → ℝ :=
      ![Real.arccos (Real.sqrt (1 / 8)), Real.arccos (Real.sqrt (2 / 5))]
    let lam_inc : Fin 2 → ℝ := ![37 / 40, 19 / 20]
    let lam1_inc : Fin 2 → ℝ := splitWeights1 le_rfl lam_inc
    let lam2_inc : Fin (2 - 2) → ℝ := splitWeights2 2 lam_inc
    let α₃_inc := alpha3 θ θ lam1_inc lam1_inc
    let α₄_inc := alpha4 θ θ lam1_inc lam1_inc lam2_inc lam2_inc
    let ρ_inc := ripRatio α₃_inc α₄_inc
    Antitone θ ∧ θ 1 < θ 0 ∧ (∀ i, θ i ∈ Set.Icc 0 (Real.pi / 2)) ∧
    (∀ j, lam_inc j ∈ Set.Icc 0 1) ∧ 0 < lam_inc 0 ∧ lam_inc 0 < lam_inc 1 ∧
    ¬ Antitone lam_inc ∧
    ∀ lam_ant gam_ant : Fin 2 → ℝ,
      (∀ j, lam_ant j ∈ Set.Icc 0 1) → (∀ j, gam_ant j ∈ Set.Icc 0 1) →
      Antitone lam_ant → Antitone gam_ant →
      let lam1_ant : Fin 2 → ℝ := splitWeights1 le_rfl lam_ant
      let gam1_ant : Fin 2 → ℝ := splitWeights1 le_rfl gam_ant
      let lam2_ant : Fin (2 - 2) → ℝ := splitWeights2 2 lam_ant
      let gam2_ant : Fin (2 - 2) → ℝ := splitWeights2 2 gam_ant
      let α₃_ant := alpha3 θ θ lam1_ant gam1_ant
      let α₄_ant := alpha4 θ θ lam1_ant gam1_ant lam2_ant gam2_ant
      let ρ_ant := ripRatio α₃_ant α₄_ant
      α₃_inc ^ 2 + α₄_inc ^ 2 < α₃_ant ^ 2 + α₄_ant ^ 2 ∧
      multiWeightRIPBound ρ_ant < multiWeightRIPBound ρ_inc ∧
      (∀ δ : ℝ, 0 ≤ δ → δ < multiWeightRIPBound ρ_ant →
        recoveryC0 2 δ ρ_inc < recoveryC0 2 δ ρ_ant ∧
        recoveryC1 δ ρ_inc < recoveryC1 δ ρ_ant) := by
  intro θ lam_inc lam1_inc lam2_inc α₃_inc α₄_inc ρ_inc
  have hθ0 : θ 0 = Real.arccos (Real.sqrt (1 / 8)) := rfl
  have hθ1 : θ 1 = Real.arccos (Real.sqrt (2 / 5)) := rfl
  have hθ10 : θ 1 < θ 0 := by
    rw [hθ0, hθ1]
    have hs_lt : Real.sqrt (1 / 8) < Real.sqrt (2 / 5) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hmem0 : Real.sqrt (1 / 8) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg (1 / 8 : ℝ)], Real.sqrt_le_one.mpr (by norm_num)⟩
    have hmem1 : Real.sqrt (2 / 5) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg (2 / 5 : ℝ)], Real.sqrt_le_one.mpr (by norm_num)⟩
    exact Real.strictAntiOn_arccos hmem0 hmem1 hs_lt
  have hθ_anti : Antitone θ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hθ10.le
    · exact absurd hij (by decide)
    · exact le_rfl
  have hθ_mem : ∀ i : Fin 2, θ i ∈ Set.Icc 0 (Real.pi / 2) := fun i ↦ by
    fin_cases i <;>
      exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg _)⟩
  have hinc_mem : ∀ j : Fin 2, lam_inc j ∈ Set.Icc 0 1 := fun j ↦ by
    fin_cases j
    · dsimp [lam_inc]
      exact ⟨by norm_num, by norm_num⟩
    · dsimp [lam_inc]
      exact ⟨by norm_num, by norm_num⟩
  have hinc_pos : 0 < lam_inc 0 := by dsimp [lam_inc]; norm_num
  have hinc_lt : lam_inc 0 < lam_inc 1 := by dsimp [lam_inc]; norm_num
  have hnot_anti : ¬ Antitone lam_inc := fun h ↦ by linarith [h (by decide : (0 : Fin 2) ≤ 1)]
  let empty2 : Fin (2 - 2) → ℝ := fun k ↦ Fin.elim0 k
  have hlam1_inc : lam1_inc = lam_inc := by ext i; simp [lam1_inc]
  have hlam2_inc : lam2_inc = empty2 := by ext k; exact Fin.elim0 k
  let u3 : ℝ := 19794161 / 20110400
  let u4 : ℝ := (1 - (37 / 40 : ℝ) / (991 / 1000)) ^ 2 +
    7 * (1 - (37 / 40 : ℝ) ^ 2) ^ 2 / (8 * ((37 / 40 : ℝ) ^ 2 + 7))
  have ha3_inc_branch :
      finMaxNonneg (fun i ↦ alpha3Term (lam_inc i) (θ i)) ≤ Real.sqrt u3 := by
    rw [finMaxNonneg_le_iff]
    refine ⟨Real.sqrt_nonneg _, fun i ↦ ?_⟩
    fin_cases i
    · change alpha3Term (37 / 40) (Real.arccos (Real.sqrt (1 / 8))) ≤ Real.sqrt u3
      refine (sq_le_sq₀ (alpha3Term_nonneg _ _) (Real.sqrt_nonneg _)).mp ?_
      rw [alpha3Term_theta0_sq, Real.sq_sqrt (by norm_num [u3])]
      norm_num [u3]
    · change alpha3Term (19 / 20) (Real.arccos (Real.sqrt (2 / 5))) ≤ Real.sqrt u3
      refine (sq_le_sq₀ (alpha3Term_nonneg _ _) (Real.sqrt_nonneg _)).mp ?_
      rw [alpha3Term_theta1_sq, Real.sq_sqrt (by norm_num [u3])]
      norm_num [u3]
  have hα₃_inc_sq : α₃_inc ^ 2 ≤ 4 * u3 := by
    have hle : α₃_inc ≤ 2 * Real.sqrt u3 := by
      dsimp [α₃_inc]
      rw [hlam1_inc, alpha3_def]
      linarith only [ha3_inc_branch]
    have hsq : α₃_inc ^ 2 ≤ (2 * Real.sqrt u3) ^ 2 :=
      pow_le_pow_left₀ (alpha3_nonneg _ _ _ _) hle 2
    have h2 : (2 * Real.sqrt u3) ^ 2 = 4 * u3 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num [u3])]
      norm_num
    linarith only [hsq, h2]
  have hd1_inc_branch : dMax θ lam_inc empty2 ≤ u4 := by
    rw [dMax_def, d2_fin_zero, max_le_iff]
    refine ⟨?_, by norm_num [u4]⟩
    rw [d1_def, finMaxNonneg_le_iff]
    refine ⟨by norm_num [u4], fun i ↦ ?_⟩
    fin_cases i
    · change d1Term (37 / 40) (Real.arccos (Real.sqrt (1 / 8))) ≤ u4
      exact d1Term_theta0_le_of_rat (37 / 40) (991 / 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · change d1Term (19 / 20) (Real.arccos (Real.sqrt (2 / 5))) ≤ u4
      have h1 := d1Term_theta1_le_of_rat (19 / 20) (981 / 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h12 : (1 - (19 / 20 : ℝ) / (981 / 1000)) ^ 2 +
          6 * (1 - (19 / 20 : ℝ) ^ 2) ^ 2 / (5 * (2 * (19 / 20 : ℝ) ^ 2 + 3)) ≤ u4 := by
        norm_num [u4]
      exact h1.trans h12
  have hα₄_inc_sq : α₄_inc ^ 2 ≤ 4 * u4 := by
    have hsqrt_le : Real.sqrt (dMax θ lam_inc empty2) ≤ Real.sqrt u4 :=
      Real.sqrt_le_sqrt hd1_inc_branch
    have hle : α₄_inc ≤ 2 * Real.sqrt u4 := by
      dsimp [α₄_inc]
      rw [hlam1_inc, hlam2_inc, alpha4_def]
      linarith only [hsqrt_le]
    have hsq : α₄_inc ^ 2 ≤ (2 * Real.sqrt u4) ^ 2 :=
      pow_le_pow_left₀ (alpha4_nonneg _ _ _ _ _ _) hle 2
    have h2 : (2 * Real.sqrt u4) ^ 2 = 4 * u4 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num [u4])]
      norm_num
    linarith only [hsq, h2]
  have hinc_lt_gap : α₃_inc ^ 2 + α₄_inc ^ 2 < 4 * ((649 : ℝ) / 50) ^ 2 / 170 := by
    have hgap : 4 * u3 + 4 * u4 < 4 * ((649 : ℝ) / 50) ^ 2 / 170 := by norm_num [u3, u4]
    exact (add_le_add hα₃_inc_sq hα₄_inc_sq).trans_lt hgap
  refine ⟨hθ_anti, hθ10, hθ_mem, hinc_mem, hinc_pos, hinc_lt, hnot_anti, ?_⟩
  intro lam_ant gam_ant hlam_ant hgam_ant hanti_l hanti_g
    lam1_ant gam1_ant lam2_ant gam2_ant α₃_ant α₄_ant ρ_ant
  have hlam1_ant : lam1_ant = lam_ant := by ext i; simp [lam1_ant]
  have hgam1_ant : gam1_ant = gam_ant := by ext i; simp [gam1_ant]
  have hlb_l := single_branch_linear_lb lam_ant lam2_ant hlam_ant hanti_l
  have hlb_g := single_branch_linear_lb gam_ant gam2_ant hgam_ant hanti_g
  have hlin_ge : (649 : ℝ) / 25 ≤ 13 * α₃_ant + α₄_ant := by
    dsimp [α₃_ant, α₄_ant]
    rw [hlam1_ant, hgam1_ant, alpha3_def, alpha4_def]
    linarith only [hlb_l, hlb_g]
  have hcs : (13 * α₃_ant + α₄_ant) ^ 2 ≤ 170 * (α₃_ant ^ 2 + α₄_ant ^ 2) := by
    nlinarith [sq_nonneg (α₃_ant - 13 * α₄_ant)]
  have hsq_ge : ((649 : ℝ) / 25) ^ 2 ≤ (13 * α₃_ant + α₄_ant) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hlin_ge 2
  have h170 : 4 * ((649 : ℝ) / 50) ^ 2 / 170 = ((649 : ℝ) / 25) ^ 2 / 170 := by norm_num
  have hant_ge : 4 * ((649 : ℝ) / 50) ^ 2 / 170 ≤ α₃_ant ^ 2 + α₄_ant ^ 2 := by
    linarith only [hsq_ge, hcs, h170]
  have hobj_lt : α₃_inc ^ 2 + α₄_inc ^ 2 < α₃_ant ^ 2 + α₄_ant ^ 2 :=
    hinc_lt_gap.trans_le hant_ge
  have hρ_inc_nn : 0 ≤ ρ_inc := ripRatio_nonneg _ _
  have hρ_lt : ρ_inc < ρ_ant := by
    dsimp [ρ_inc, ρ_ant]
    rw [ripRatio_def, ripRatio_def]
    exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right hobj_lt (by norm_num))
  refine ⟨hobj_lt, multiWeightRIPBound_strictAnti hρ_inc_nn hρ_lt, ?_⟩
  intro δ hδ0 hδ
  exact ⟨recoveryC0_strictMono (by norm_num) hδ0 hρ_inc_nn hρ_lt hδ,
    recoveryC1_strictMono hδ0 hρ_inc_nn hρ_lt hδ⟩

end CounterexampleEqualRank

end Papers.arxiv_2005_10878

end
