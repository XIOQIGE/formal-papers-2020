module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fanny Dufossé, Christoph Dürr, Noël Nadal,
   Denis Trystram, Óscar C. Vásquez, "Scheduling with a processing time oracle",
   arXiv:2005.03394, https://arxiv.org/abs/2005.03394. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_03394.Defs
public import Papers.arxiv_2005_03394.NonAdaptive
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic Non-Adaptive Competitive Ratio (Theorem 2, Section 5)

This module formalizes Theorem 2 (`main.tex:788-1026`) of
*Scheduling with a processing time oracle* (`arXiv:2005.03394`), establishing both the exact
continuous saddle-point value and the limit of the discrete non-adaptive competitive ratio as
`n → ∞`.

## Main definitions

* `deltaPrime`: discriminant `Δ' = 8 p (x - 1) x² + (1 + p x - x²)²` (`main.tex:797`).
* `asymptoticNonAdaptiveRatio`: closed-form asymptotic competitive ratio (`main.tex:790-797`):
  `√(1 + x / p)` when `0 ≤ x < 2 + 1 / p`, and
  `1 + (x² - p x - 1 + √Δ') / (2 p x²)` when `x ≥ 2 + 1 / p`.
* `twoAlgCont`, `twoOptCont`, `GCont`: dominant quadratic cost functions and reformulated game
  objective `G = (1 + r) · 2 OPT - 2 ALG` (`main.tex:822-855`).

## Main results

* `asymptotic_saddle_point`: exact minimax saddle point of `twoAlgCont / twoOptCont` over
  `α ∈ [0, 1]`, `β ∈ [0, α]`, `γ ∈ [0, 1 - α]`.
* `thm_asymptotic_nonAdaptive_ratio` (Theorem 2, `main.tex:788-798`):
  `Filter.Tendsto (fun n => nonAdaptiveTwoPhaseOptRatio p x n) Filter.atTop
    (nhds (asymptoticNonAdaptiveRatio p x))` for all `p > 0` and `0 ≤ x`.
* `thm_asymptotic_nonAdaptive_ratio_of_conjecture`: same limit for `nonAdaptivePostponingOptRatio`
  under `TwoPhaseConjectureNonAdaptive`.
-/

public section

namespace Papers.arxiv_2005_03394

/-- Discriminant `Δ' = 8 p (x - 1) x² + (1 + p x - x²)²` (`main.tex:797`, Eq. `(9)`). -/
noncomputable def deltaPrime (p x : ℝ) : ℝ :=
  8 * p * (x - 1) * x ^ 2 + (1 + p * x - x ^ 2) ^ 2

/-- Closed-form asymptotic competitive ratio for non-adaptive algorithms (Theorem 2,
`main.tex:790-797`). -/
noncomputable def asymptoticNonAdaptiveRatio (p x : ℝ) : ℝ :=
  if x < 2 + 1 / p then Real.sqrt (1 + x / p)
  else 1 + (x ^ 2 - p * x - 1 + Real.sqrt (deltaPrime p x)) / (2 * p * x ^ 2)

/-- Twice the dominant `n²`-coefficient of the algorithm cost (`main.tex:822-830`). -/
noncomputable def twoAlgCont (p x α β γ : ℝ) : ℝ :=
  2 * β
    + (1 + p) * (α - β) ^ 2
    + 2 * (1 + p) * (α - β) * (1 - α + β)
    + (p + x) * γ ^ 2
    + 2 * (p + x) * γ * (1 - α + β - γ)
    + p * (1 - α - γ) ^ 2
    + 2 * p * (1 - α - γ) * β
    + (p + x) * β ^ 2

/-- Twice the dominant `n²`-coefficient of the optimal cost (`main.tex:844`). -/
noncomputable def twoOptCont (p x β γ : ℝ) : ℝ :=
  p + x * (β + γ) ^ 2

/-- Reformulated game function `G = (1 + r) · 2 OPT - 2 ALG` (`main.tex:851-854`). -/
noncomputable def GCont (p x α β γ r : ℝ) : ℝ :=
  (1 + r) * twoOptCont p x β γ - twoAlgCont p x α β γ

/-- Exact polynomial identity for `G` (`main.tex:853-854`). -/
theorem GCont_eq (p x α β γ r : ℝ) :
    GCont p x α β γ r =
      p * r + α ^ 2 + β ^ 2 - 2 * α * (1 + β) +
        2 * x * γ * (α + γ - 1) + r * x * (β + γ) ^ 2 := by
  unfold GCont twoOptCont twoAlgCont
  ring

/-- Positivity of the continuous optimal cost `twoOptCont p x β γ` for `p > 0, x ≥ 0`. -/
theorem twoOptCont_pos {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (β γ : ℝ) :
    0 < twoOptCont p x β γ := by
  unfold twoOptCont
  have h1 : 0 ≤ x * (β + γ) ^ 2 := by positivity
  linarith

/-- Equivalence between `twoAlgCont / twoOptCont ≤ 1 + r` and `0 ≤ GCont`. -/
theorem twoAlgCont_div_le_iff {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (α β γ r : ℝ) :
    twoAlgCont p x α β γ / twoOptCont p x β γ ≤ 1 + r ↔ 0 ≤ GCont p x α β γ r := by
  have hpos := twoOptCont_pos hp hx β γ
  rw [div_le_iff₀ hpos]
  unfold GCont
  constructor <;> intro h <;> linarith

/-- Equivalence between `1 + r ≤ twoAlgCont / twoOptCont` and `GCont ≤ 0`. -/
theorem le_twoAlgCont_div_iff {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (α β γ r : ℝ) :
    1 + r ≤ twoAlgCont p x α β γ / twoOptCont p x β γ ↔ GCont p x α β γ r ≤ 0 := by
  have hpos := twoOptCont_pos hp hx β γ
  rw [le_div_iff₀ hpos]
  unfold GCont
  constructor <;> intro h <;> linarith

/-! ### Regime 1: `0 ≤ x < 2 + 1 / p` (`main.tex:990-1026`) -/

private theorem saddle_small_x {p x : ℝ} (hp : 0 < p) (hx0 : 0 ≤ x) (hx : x < 2 + 1 / p) :
    let R := Real.sqrt (1 + x / p)
    (∀ β γ : ℝ, 0 ≤ β → β ≤ 0 → 0 ≤ γ → γ ≤ 1 →
      twoAlgCont p x 0 β γ / twoOptCont p x β γ ≤ R) ∧
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      ∃ β γ : ℝ, 0 ≤ β ∧ β ≤ α ∧ 0 ≤ γ ∧ γ ≤ 1 - α ∧
        R ≤ twoAlgCont p x α β γ / twoOptCont p x β γ) := by
  set R := Real.sqrt (1 + x / p)
  set r := R - 1
  have h1xp_ge : 1 ≤ 1 + x / p := by
    have : 0 ≤ x / p := div_nonneg hx0 hp.le
    linarith
  have hR_ge_one : 1 ≤ R := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt h1xp_ge
  have hr_nn : 0 ≤ r := by linarith
  have hR_sq : R ^ 2 = 1 + x / p := Real.sq_sqrt (by linarith)
  have hpr : p * r * (2 + r) = x := by
    have h1 : (1 + r) ^ 2 = 1 + x / p := by
      have : 1 + r = R := by ring
      rw [this, hR_sq]
    have h2 : r * (2 + r) = x / p := by nlinarith
    have h3 : p * (r * (2 + r)) = p * (x / p) := by rw [h2]
    rw [mul_div_cancel₀ x hp.ne'] at h3
    linarith
  have hx_lt_2r : x < 2 + r := by
    by_cases hx1 : x ≤ 1
    · linarith
    · push Not at hx1
      have hsq : (x - 1) ^ 2 < 1 + x / p := by
        have hdiff : 1 + x / p - (x - 1) ^ 2 = x * (2 + 1 / p - x) := by
          field_simp; ring
        have hpos : 0 < x * (2 + 1 / p - x) := mul_pos (by linarith) (by linarith)
        linarith
      have hlt : x - 1 < R := by
        have hR_pos : 0 ≤ R := by linarith
        nlinarith [hR_sq]
      linarith
  have h2r_pos : 0 < 2 + r := by linarith
  have hR_eq : R = 1 + r := by ring
  refine ⟨?_, ?_⟩
  · intro β γ hβ0 hβ1 _ _
    have hβeq : β = 0 := le_antisymm hβ1 hβ0
    subst hβeq
    rw [hR_eq, twoAlgCont_div_le_iff hp hx0]
    have hmul : (2 + r) * GCont p x 0 0 γ r = x * ((2 + r) * γ - 1) ^ 2 := by
      rw [GCont_eq]
      have : p * r * (2 + r) = x := hpr
      nlinarith
    have hnn : 0 ≤ x * ((2 + r) * γ - 1) ^ 2 := by positivity
    nlinarith
  · intro α hα0 hα1
    refine ⟨0, (1 - α) / (2 + r), le_rfl, hα0, by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ h2r_pos]
      nlinarith
    · rw [hR_eq, le_twoAlgCont_div_iff hp hx0]
      have hmul : (2 + r) * GCont p x α 0 ((1 - α) / (2 + r)) r =
          α * (2 - α) * (x - (2 + r)) := by
        rw [GCont_eq]
        have h2r_ne : 2 + r ≠ 0 := h2r_pos.ne'
        field_simp
        nlinarith [hpr]
      have hprod : α * (2 - α) * (x - (2 + r)) ≤ 0 := by
        have h1 : 0 ≤ α * (2 - α) := by nlinarith
        nlinarith
      nlinarith

/-! ### Regime 2: `x ≥ 2 + 1 / p` (`main.tex:875-989`) -/

private theorem saddle_large_x_of_root {p x r : ℝ} (hp : 0 < p)
    (hr_pos : 0 < r)
    (hr_quad : p * x ^ 2 * r ^ 2 + (1 + p * x - x ^ 2) * r + (2 - 2 * x) = 0)
    (hr_le_xm2 : r ≤ x - 2) :
    ∃ αStar : ℝ, 0 ≤ αStar ∧ αStar ≤ 1 ∧
      (∀ β γ : ℝ, 0 ≤ β → β ≤ αStar → 0 ≤ γ → γ ≤ 1 - αStar →
        twoAlgCont p x αStar β γ / twoOptCont p x β γ ≤ 1 + r) ∧
      (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        ∃ β γ : ℝ, 0 ≤ β ∧ β ≤ α ∧ 0 ≤ γ ∧ γ ≤ 1 - α ∧
          1 + r ≤ twoAlgCont p x α β γ / twoOptCont p x β γ) := by
  have hx_gt2 : 2 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have h1rx_pos : 0 < 1 + r * x := by positivity
  have hx1rx_pos : 0 < x * (1 + r * x) := by positivity
  have hD_pos : 0 < 2 + r + 2 * r * x := by positivity
  have hp_r : p * r = (x ^ 2 * r - r + 2 * x - 2) / (x * (1 + r * x)) := by
    rw [eq_div_iff hx1rx_pos.ne']
    linarith
  set αStar := 1 - (r * x + r + 2) / (x * (1 + r * x))
  set βStar := (x - r - 2) / (x * (1 + r * x))
  set γStar := (r + 1) / (x * (1 + r * x))
  have hβStar_nn : 0 ≤ βStar := div_nonneg (by linarith) hx1rx_pos.le
  have hα_sub_β : αStar - βStar = r * (x - 1) / (1 + r * x) := by
    dsimp only [αStar, βStar]; field_simp; ring
  have hα_gt_β : βStar < αStar := by
    have : 0 < r * (x - 1) / (1 + r * x) := div_pos (by nlinarith) h1rx_pos
    linarith
  have hαStar_nn : 0 ≤ αStar := by linarith
  have hαStar_le1 : αStar ≤ 1 := by
    dsimp only [αStar]
    have : 0 < (r * x + r + 2) / (x * (1 + r * x)) := by positivity
    linarith
  set γOpt : ℝ → ℝ := fun α => ((1 + r * x) * (1 - α) - r * α) / (2 + r + 2 * r * x)
  set βOpt : ℝ → ℝ := fun α => (α - r * x * γOpt α) / (1 + r * x)
  have hG_interior : ∀ α : ℝ,
      (2 + r + 2 * r * x) * GCont p x α (βOpt α) (γOpt α) r =
        -(x + r * x ^ 2) * (α - αStar) ^ 2 := by
    intro α
    rw [GCont_eq, hp_r]
    dsimp only [βOpt, γOpt, αStar]
    have hD_ne : 2 + r + 2 * r * x ≠ 0 := hD_pos.ne'
    have h1rx_ne : 1 + r * x ≠ 0 := h1rx_pos.ne'
    have hx_ne : x ≠ 0 := hx_pos.ne'
    field_simp
    ring
  refine ⟨αStar, hαStar_nn, hαStar_le1, ?_, ?_⟩
  · intro β γ _ _ _ _
    rw [twoAlgCont_div_le_iff hp hx_pos.le]
    have hsq_id :
        (1 + r * x) * GCont p x αStar β γ r =
          ((1 + r * x) * β - (αStar - r * x * γ)) ^ 2 +
            x * (2 + r + 2 * r * x) * (γ - γStar) ^ 2 := by
      rw [GCont_eq, hp_r]
      dsimp only [αStar, γStar]
      have h1rx_ne : 1 + r * x ≠ 0 := h1rx_pos.ne'
      have hx_ne : x ≠ 0 := hx_pos.ne'
      field_simp
      ring
    have hnn : 0 ≤ ((1 + r * x) * β - (αStar - r * x * γ)) ^ 2 +
        x * (2 + r + 2 * r * x) * (γ - γStar) ^ 2 := by positivity
    nlinarith
  · intro α hα0 hα1
    by_cases hβ : 0 ≤ βOpt α
    · by_cases hγ : 0 ≤ γOpt α
      · refine ⟨βOpt α, γOpt α, hβ, ?_, hγ, ?_, ?_⟩
        · dsimp only [βOpt]
          rw [div_le_iff₀ h1rx_pos]
          have h1 : 0 ≤ r * x * α := by positivity
          have h2 : 0 ≤ r * x * γOpt α := by positivity
          linarith
        · dsimp only [γOpt]
          rw [div_le_iff₀ hD_pos]
          have h1 : 0 ≤ (1 + r + r * x) * (1 - α) := by
            have : 0 ≤ 1 - α := by linarith
            positivity
          have h2 : 0 ≤ r * α := by positivity
          linarith
        · rw [le_twoAlgCont_div_iff hp hx_pos.le]
          have h1 := hG_interior α
          have hneg : -(x + r * x ^ 2) * (α - αStar) ^ 2 ≤ 0 := by
            have : 0 ≤ (x + r * x ^ 2) * (α - αStar) ^ 2 := by positivity
            linarith
          exact nonpos_of_mul_nonpos_right (by linarith) hD_pos
      · push Not at hγ
        refine ⟨α / (1 + r * x), 0, by positivity, ?_, le_rfl, by linarith, ?_⟩
        · rw [div_le_iff₀ h1rx_pos]
          have : 0 ≤ r * x * α := by positivity
          linarith
        · rw [le_twoAlgCont_div_iff hp hx_pos.le]
          set αg := (1 + r * x) / (1 + r + r * x)
          have h1rrx_pos : 0 < 1 + r + r * x := by positivity
          have hαg_lt : αg < α := by
            dsimp only [γOpt] at hγ
            have hnum : (1 + r * x) * (1 - α) - r * α < 0 :=
              ((div_neg_iff.mp hγ).resolve_left (by intro hc; linarith [hc.2])).1
            dsimp only [αg]
            rw [div_lt_iff₀ h1rrx_pos]
            linarith
          have hαg_lt1 : αg < 1 := by
            dsimp only [αg]; rw [div_lt_iff₀ h1rrx_pos]; linarith
          have hγ_αg : γOpt αg = 0 := by
            dsimp only [γOpt, αg]; field_simp; ring
          have hβ_αg : βOpt αg = αg / (1 + r * x) := by
            dsimp only [βOpt]; rw [hγ_αg]; ring
          have hG_αg : GCont p x αg (αg / (1 + r * x)) 0 r ≤ 0 := by
            conv_lhs => rw [← hβ_αg, ← hγ_αg]
            have h1 := hG_interior αg
            have hneg : -(x + r * x ^ 2) * (αg - αStar) ^ 2 ≤ 0 := by
              have : 0 ≤ (x + r * x ^ 2) * (αg - αStar) ^ 2 := by positivity
              linarith
            exact nonpos_of_mul_nonpos_right (by linarith) hD_pos
          have hG_one : GCont p x 1 (1 / (1 + r * x)) 0 r ≤ 0 := by
            have hid : x * (1 + r * x) * GCont p x 1 (1 / (1 + r * x)) 0 r = -(r + 2) := by
              rw [GCont_eq, hp_r]
              have h1rx_ne : 1 + r * x ≠ 0 := h1rx_pos.ne'
              have hx_ne : x ≠ 0 := hx_pos.ne'
              field_simp
              ring
            exact nonpos_of_mul_nonpos_right (by linarith) hx1rx_pos
          have hf_eq : ∀ u : ℝ,
              GCont p x u (u / (1 + r * x)) 0 r =
                p * r + (r * x / (1 + r * x)) * u ^ 2 - 2 * u := by
            intro u
            rw [GCont_eq]
            have h1rx_ne : 1 + r * x ≠ 0 := h1rx_pos.ne'
            field_simp
            ring
          set t := (α - αg) / (1 - αg)
          have h1m_pos : 0 < 1 - αg := by linarith
          have ht0 : 0 ≤ t := div_nonneg (by linarith) h1m_pos.le
          have ht1 : t ≤ 1 := by
            dsimp only [t]; rw [div_le_iff₀ h1m_pos]; linarith
          have hα_comb : α = (1 - t) * αg + t * 1 := by
            dsimp only [t]; field_simp; ring
          have hconv : GCont p x α (α / (1 + r * x)) 0 r =
              (1 - t) * GCont p x αg (αg / (1 + r * x)) 0 r +
                t * GCont p x 1 (1 / (1 + r * x)) 0 r -
                (r * x / (1 + r * x)) * t * (1 - t) * (1 - αg) ^ 2 := by
            rw [hf_eq α, hf_eq αg, hf_eq 1, hα_comb]
            ring
          have hquad_nn : 0 ≤ (r * x / (1 + r * x)) * t * (1 - t) * (1 - αg) ^ 2 := by
            have : 0 ≤ 1 - t := by linarith
            positivity
          have ht1_le : (1 - t) * GCont p x αg (αg / (1 + r * x)) 0 r ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) hG_αg
          have ht2_le : t * GCont p x 1 (1 / (1 + r * x)) 0 r ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ht0 hG_one
          linarith
    · push Not at hβ
      have h2r_pos : 0 < 2 + r := by linarith
      refine ⟨0, (1 - α) / (2 + r), le_rfl, hα0, by positivity, ?_, ?_⟩
      · rw [div_le_iff₀ h2r_pos]
        have : 0 ≤ (1 + r) * (1 - α) := by
          have : 0 ≤ 1 - α := by linarith
          positivity
        linarith
      · rw [le_twoAlgCont_div_iff hp hx_pos.le]
        set αb := r * x / (2 + r + r * x)
        have hdenb_pos : 0 < 2 + r + r * x := by positivity
        have hα_lt_αb : α < αb := by
          dsimp only [βOpt, γOpt] at hβ
          have hnum : α - r * x * (((1 + r * x) * (1 - α) - r * α) /
              (2 + r + 2 * r * x)) < 0 :=
            ((div_neg_iff.mp hβ).resolve_left (by intro hc; linarith [hc.2])).1
          have hmul : α * (2 + r + 2 * r * x) -
              r * x * ((1 + r * x) * (1 - α) - r * α) < 0 := by
            have h1 := mul_lt_mul_of_pos_right hnum hD_pos
            have hcancel : (α - r * x * (((1 + r * x) * (1 - α) - r * α) /
                (2 + r + 2 * r * x))) * (2 + r + 2 * r * x) =
                α * (2 + r + 2 * r * x) - r * x * ((1 + r * x) * (1 - α) - r * α) := by
              have hD_ne : 2 + r + 2 * r * x ≠ 0 := hD_pos.ne'
              field_simp
            linarith
          have hfac : α * (2 + r + 2 * r * x) - r * x * ((1 + r * x) * (1 - α) - r * α) =
              (1 + r * x) * (α * (2 + r + r * x) - r * x) := by ring
          rw [hfac] at hmul
          have hlt2 : α * (2 + r + r * x) < r * x := by
            have := neg_of_mul_neg_right hmul h1rx_pos.le
            linarith
          dsimp only [αb]
          rwa [lt_div_iff₀ hdenb_pos]
        have hαb_lt1 : αb < 1 := by
          dsimp only [αb]; rw [div_lt_iff₀ hdenb_pos]; linarith
        have hβ_αb : βOpt αb = 0 := by
          dsimp only [βOpt, γOpt, αb]
          have h1 : 2 + r + r * x ≠ 0 := hdenb_pos.ne'
          have h2 : 2 + r + 2 * r * x ≠ 0 := hD_pos.ne'
          have h3 : 1 + r * x ≠ 0 := h1rx_pos.ne'
          field_simp
          ring
        have hγ_αb : γOpt αb = (1 - αb) / (2 + r) := by
          dsimp only [γOpt, αb]
          have h1 : 2 + r + r * x ≠ 0 := hdenb_pos.ne'
          have h2 : 2 + r + 2 * r * x ≠ 0 := hD_pos.ne'
          have h3 : 2 + r ≠ 0 := h2r_pos.ne'
          field_simp
          ring
        have hG_αb : GCont p x αb 0 ((1 - αb) / (2 + r)) r ≤ 0 := by
          conv_lhs => rw [← hβ_αb, ← hγ_αb]
          have h1 := hG_interior αb
          have hneg : -(x + r * x ^ 2) * (αb - αStar) ^ 2 ≤ 0 := by
            have : 0 ≤ (x + r * x ^ 2) * (αb - αStar) ^ 2 := by positivity
            linarith
          exact nonpos_of_mul_nonpos_right (by linarith) hD_pos
        have hdiff_mono :
            (2 + r) * (GCont p x αb 0 ((1 - αb) / (2 + r)) r -
              GCont p x α 0 ((1 - α) / (2 + r)) r) =
            (αb - α) * (2 - α - αb) * (x - (2 + r)) := by
          rw [GCont_eq, GCont_eq]
          have h2r_ne : 2 + r ≠ 0 := h2r_pos.ne'
          field_simp
          ring
        have hmono_nn : 0 ≤ (αb - α) * (2 - α - αb) * (x - (2 + r)) := by
          have h1 : 0 < αb - α := by linarith
          have h2 : 0 < 2 - α - αb := by linarith
          have h3 : 0 ≤ x - (2 + r) := by linarith
          positivity
        have hsub_nn : 0 ≤ GCont p x αb 0 ((1 - αb) / (2 + r)) r -
            GCont p x α 0 ((1 - α) / (2 + r)) r :=
          nonneg_of_mul_nonneg_right (by rw [hdiff_mono]; exact hmono_nn) h2r_pos
        linarith

private theorem saddle_large_x {p x : ℝ} (hp : 0 < p) (hx : 2 + 1 / p ≤ x) :
    let R := 1 + (x ^ 2 - p * x - 1 + Real.sqrt (deltaPrime p x)) / (2 * p * x ^ 2)
    ∃ αStar : ℝ, 0 ≤ αStar ∧ αStar ≤ 1 ∧
      (∀ β γ : ℝ, 0 ≤ β → β ≤ αStar → 0 ≤ γ → γ ≤ 1 - αStar →
        twoAlgCont p x αStar β γ / twoOptCont p x β γ ≤ R) ∧
      (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        ∃ β γ : ℝ, 0 ≤ β ∧ β ≤ α ∧ 0 ≤ γ ∧ γ ≤ 1 - α ∧
          R ≤ twoAlgCont p x α β γ / twoOptCont p x β γ) := by
  have h1p_pos : 0 < 1 / p := div_pos one_pos hp
  have hx_gt2 : 2 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hpx2 : 1 ≤ p * (x - 2) := by
    have : 1 / p ≤ x - 2 := by linarith
    have hmul := (div_le_iff₀ hp).mp this
    linarith
  set Δ := deltaPrime p x
  have hΔ_pos : 0 < Δ := by
    unfold Δ deltaPrime
    have h1 : 0 < 8 * p * (x - 1) * x ^ 2 := by positivity
    have h2 : 0 ≤ (1 + p * x - x ^ 2) ^ 2 := sq_nonneg _
    linarith
  set s := Real.sqrt Δ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  set r := (x ^ 2 - p * x - 1 + s) / (2 * p * x ^ 2)
  set r1 := (x ^ 2 - p * x - 1 - s) / (2 * p * x ^ 2)
  have hden_pos : 0 < 2 * p * x ^ 2 := by positivity
  have hr_quad : p * x ^ 2 * r ^ 2 + (1 + p * x - x ^ 2) * r + (2 - 2 * x) = 0 := by
    have h1 : 2 * p * x ^ 2 * r - (x ^ 2 - p * x - 1) = s := by
      dsimp only [r]
      field_simp
      ring
    have h2 : (2 * p * x ^ 2 * r - (x ^ 2 - p * x - 1)) ^ 2 = Δ := by
      rw [h1, hs_sq]
    unfold Δ deltaPrime at h2
    have h3 : 4 * p * x ^ 2 *
        (p * x ^ 2 * r ^ 2 + (1 + p * x - x ^ 2) * r + (2 - 2 * x)) = 0 := by
      linarith
    have h4 : 4 * p * x ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp h3).resolve_left h4
  have hr_pos : 0 < r := by
    have hlt : -(x ^ 2 - p * x - 1) < s := by
      have hsq : (-(x ^ 2 - p * x - 1)) ^ 2 < s ^ 2 := by
        rw [hs_sq]; unfold Δ deltaPrime
        have : 0 < 8 * p * (x - 1) * x ^ 2 := by positivity
        nlinarith
      nlinarith [hs_pos]
    dsimp only [r]
    exact div_pos (by linarith) hden_pos
  have hr1_neg : r1 < 0 := by
    have hlt : x ^ 2 - p * x - 1 < s := by
      have hsq : (x ^ 2 - p * x - 1) ^ 2 < s ^ 2 := by
        rw [hs_sq]; unfold Δ deltaPrime
        have : 0 < 8 * p * (x - 1) * x ^ 2 := by positivity
        nlinarith
      nlinarith [hs_pos]
    dsimp only [r1]
    exact div_neg_of_neg_of_pos (by linarith) hden_pos
  have hQ_fac : ∀ t : ℝ,
      p * x ^ 2 * t ^ 2 + (1 + p * x - x ^ 2) * t + (2 - 2 * x) =
        p * x ^ 2 * (t - r) * (t - r1) := by
    intro t
    have hsum : r + r1 = (x ^ 2 - p * x - 1) / (p * x ^ 2) := by
      dsimp only [r, r1]; field_simp; ring
    have hprod : r * r1 = (2 - 2 * x) / (p * x ^ 2) := by
      dsimp only [r, r1]
      have hpx_ne : p * x ^ 2 ≠ 0 := by positivity
      field_simp
      have hdiff : (x * (x - p) - 1 + s) * (x * (x - p) - 1 - s) =
          (x ^ 2 - p * x - 1) ^ 2 - s ^ 2 := by ring
      rw [hdiff, hs_sq]
      unfold Δ deltaPrime
      ring
    have hsum' : p * x ^ 2 * (r + r1) = x ^ 2 - p * x - 1 := by
      rw [hsum, mul_div_cancel₀ _ (by positivity)]
    have hprod' : p * x ^ 2 * (r * r1) = 2 - 2 * x := by
      rw [hprod, mul_div_cancel₀ _ (by positivity)]
    linear_combination t * hsum' - hprod'
  have hr_le_xm2 : r ≤ x - 2 := by
    have hQ_xm2 : 0 ≤ p * x ^ 2 * (x - 2) ^ 2 + (1 + p * x - x ^ 2) * (x - 2) + (2 - 2 * x) := by
      have hid : p * x ^ 2 * (x - 2) ^ 2 + (1 + p * x - x ^ 2) * (x - 2) + (2 - 2 * x) =
          x * (x - 1) ^ 2 * (p * (x - 2) - 1) := by ring
      rw [hid]
      have : 0 ≤ p * (x - 2) - 1 := by linarith
      positivity
    rw [hQ_fac] at hQ_xm2
    by_contra hlt
    push Not at hlt
    have h1 : 0 < p * x ^ 2 := by positivity
    have h2 : x - 2 - r < 0 := by linarith
    have h3 : 0 < x - 2 - r1 := by linarith
    have hneg : p * x ^ 2 * (x - 2 - r) * (x - 2 - r1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) h3
    linarith
  exact saddle_large_x_of_root hp hr_pos hr_quad hr_le_xm2

/-- Complete continuous minimax saddle-point theorem covering both regimes `0 ≤ x < 2 + 1 / p`
and `x ≥ 2 + 1 / p`. -/
theorem asymptotic_saddle_point {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    ∃ αStar : ℝ, 0 ≤ αStar ∧ αStar ≤ 1 ∧
      (∀ β γ : ℝ, 0 ≤ β → β ≤ αStar → 0 ≤ γ → γ ≤ 1 - αStar →
        twoAlgCont p x αStar β γ / twoOptCont p x β γ ≤ asymptoticNonAdaptiveRatio p x) ∧
      (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        ∃ β γ : ℝ, 0 ≤ β ∧ β ≤ α ∧ 0 ≤ γ ∧ γ ≤ 1 - α ∧
          asymptoticNonAdaptiveRatio p x ≤ twoAlgCont p x α β γ / twoOptCont p x β γ) := by
  unfold asymptoticNonAdaptiveRatio
  split_ifs with hlt
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    simpa only [sub_zero] using saddle_small_x hp hx hlt
  · push Not at hlt
    exact saddle_large_x hp hlt

/-! ### Exact Discretization Error & Limit as `n → ∞` (Theorem 2, `main.tex:788-798`) -/

private theorem two_nonAdaptiveBlockAlg_eq (p x : ℝ) {n a d f : ℕ} (hn : 0 < n) :
    let α : ℝ := (a : ℝ) / (n : ℝ)
    let β : ℝ := (d : ℝ) / (n : ℝ)
    let γ : ℝ := ((f : ℝ) - (d : ℝ)) / (n : ℝ)
    2 * nonAdaptiveBlockAlg p x n a d f / ((n : ℝ) ^ 2) =
      twoAlgCont p x α β γ + (p + (α - β) + x * (β + γ)) / (n : ℝ) := by
  dsimp only
  rw [nonAdaptiveBlockAlg_eq, baseCost_eq]
  unfold twoAlgCont
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private theorem two_optCostOfLong_eq (p x : ℝ) {n d f : ℕ} (hn : 0 < n) :
    let β : ℝ := (d : ℝ) / (n : ℝ)
    let γ : ℝ := ((f : ℝ) - (d : ℝ)) / (n : ℝ)
    2 * optCostOfLong p x n f / ((n : ℝ) ^ 2) =
      twoOptCont p x β γ + (p + x * (β + γ)) / (n : ℝ) := by
  dsimp only
  rw [optCostOfLong_eq, baseCost_eq]
  unfold twoOptCont
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private theorem twoAlgCont_lipschitz_α {p x : ℝ} (hx : 0 ≤ x)
    {α₁ α₂ β γ : ℝ} (hα1 : 0 ≤ α₁ ∧ α₁ ≤ 1) (hα2 : 0 ≤ α₂ ∧ α₂ ≤ 1)
    (hβ : 0 ≤ β ∧ β ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) :
    |twoAlgCont p x α₁ β γ - twoAlgCont p x α₂ β γ| ≤
      (4 + 2 * x) * |α₁ - α₂| := by
  have hdiff : twoAlgCont p x α₁ β γ - twoAlgCont p x α₂ β γ =
      (α₁ - α₂) * (2 - α₁ - α₂ + 2 * β - 2 * x * γ) := by
    unfold twoAlgCont; ring
  rw [hdiff, abs_mul]
  have hbd : |2 - α₁ - α₂ + 2 * β - 2 * x * γ| ≤ 4 + 2 * x := by
    rw [abs_le]
    constructor <;> nlinarith
  have habs_nn : 0 ≤ |α₁ - α₂| := abs_nonneg _
  nlinarith

private theorem twoAlgCont_lipschitz_βγ {p x : ℝ} (hx : 0 ≤ x)
    {α β₁ β₂ γ₁ γ₂ : ℝ} (hα : 0 ≤ α ∧ α ≤ 1)
    (hβ1 : 0 ≤ β₁ ∧ β₁ ≤ 1) (hβ2 : 0 ≤ β₂ ∧ β₂ ≤ 1)
    (hγ1 : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (hγ2 : 0 ≤ γ₂ ∧ γ₂ ≤ 1) :
    |twoAlgCont p x α β₁ γ₁ - twoAlgCont p x α β₂ γ₂| ≤
      (4 + 4 * x) * |β₁ - β₂| + (6 * x) * |γ₁ - γ₂| := by
  have hdiff : twoAlgCont p x α β₁ γ₁ - twoAlgCont p x α β₂ γ₂ =
      (β₁ - β₂) * (2 * α - β₁ - β₂ + x * (β₁ + β₂ + 2 * γ₁)) +
        (γ₁ - γ₂) * (x * (2 - 2 * α + 2 * β₂ - γ₁ - γ₂)) := by
    unfold twoAlgCont; ring
  rw [hdiff]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  have hb1 : |2 * α - β₁ - β₂ + x * (β₁ + β₂ + 2 * γ₁)| ≤ 4 + 4 * x := by
    rw [abs_le]; constructor <;> nlinarith
  have hg1 : |x * (2 - 2 * α + 2 * β₂ - γ₁ - γ₂)| ≤ 6 * x := by
    rw [abs_le]; constructor <;> nlinarith
  have h1 : 0 ≤ |β₁ - β₂| := abs_nonneg _
  have h2 : 0 ≤ |γ₁ - γ₂| := abs_nonneg _
  nlinarith

private theorem twoOptCont_lipschitz_βγ {p x : ℝ} (hx : 0 ≤ x)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ1 : 0 ≤ β₁ ∧ β₁ ≤ 1) (hβ2 : 0 ≤ β₂ ∧ β₂ ≤ 1)
    (hγ1 : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (hγ2 : 0 ≤ γ₂ ∧ γ₂ ≤ 1) :
    |twoOptCont p x β₁ γ₁ - twoOptCont p x β₂ γ₂| ≤
      (4 * x) * |β₁ - β₂| + (4 * x) * |γ₁ - γ₂| := by
  have hdiff : twoOptCont p x β₁ γ₁ - twoOptCont p x β₂ γ₂ =
      x * (β₁ + γ₁ + β₂ + γ₂) * ((β₁ - β₂) + (γ₁ - γ₂)) := by
    unfold twoOptCont; ring
  rw [hdiff, abs_mul]
  have h1 : |x * (β₁ + γ₁ + β₂ + γ₂)| ≤ 4 * x := by
    rw [abs_le]; constructor <;> nlinarith
  have h2 : |(β₁ - β₂) + (γ₁ - γ₂)| ≤ |β₁ - β₂| + |γ₁ - γ₂| := abs_add_le _ _
  have hnn : 0 ≤ |(β₁ - β₂) + (γ₁ - γ₂)| := abs_nonneg _
  nlinarith

private theorem twoAlgCont_nonneg_le {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    {α β γ : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ α) (hγ : 0 ≤ γ ∧ γ ≤ 1 - α) :
    0 ≤ twoAlgCont p x α β γ ∧ twoAlgCont p x α β γ ≤ 2 + p + 4 * x := by
  have h1 : twoAlgCont p x α β γ =
      p + 2 * α - α ^ 2 - β ^ 2 + 2 * α * β + x * (β + γ) ^ 2 + 2 * x * γ * (1 - α - γ) := by
    unfold twoAlgCont; ring
  constructor
  · rw [h1]
    have h2 : 0 ≤ 2 * α - α ^ 2 - β ^ 2 + 2 * α * β := by nlinarith
    have h3 : 0 ≤ x * (β + γ) ^ 2 := by positivity
    have h4 : 0 ≤ 2 * x * γ * (1 - α - γ) := by
      have h1m : 0 ≤ 1 - α - γ := by linarith [hγ.2]
      have h2x : 0 ≤ 2 * x * γ := by have := hγ.1; positivity
      exact mul_nonneg h2x h1m
    linarith
  · rw [h1]
    have h2 : 2 * α - α ^ 2 - β ^ 2 + 2 * α * β ≤ 2 := by nlinarith
    have h3 : (β + γ) ^ 2 ≤ 1 := by nlinarith
    have h4 : γ * (1 - α - γ) ≤ 1 := by nlinarith
    nlinarith

private theorem ratio_perturb_bound {a₁ a₂ o₁ o₂ : ℝ} {p M : ℝ}
    (hp : 0 < p) (ho1 : p ≤ o₁) (ho2 : p ≤ o₂) (ha1_nn : 0 ≤ a₁) (ha1_le : a₁ ≤ M) :
    |a₁ / o₁ - a₂ / o₂| ≤ (|a₁ - a₂| * o₁ + M * |o₁ - o₂|) / (p * o₁) := by
  have ho1_pos : 0 < o₁ := lt_of_lt_of_le hp ho1
  have ho2_pos : 0 < o₂ := lt_of_lt_of_le hp ho2
  have hdiff : a₁ / o₁ - a₂ / o₂ = ((a₁ - a₂) * o₁ + a₁ * (o₂ - o₁)) / (o₁ * o₂) := by
    field_simp; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos ho1_pos ho2_pos)]
  have hnum : |(a₁ - a₂) * o₁ + a₁ * (o₂ - o₁)| ≤ |a₁ - a₂| * o₁ + M * |o₁ - o₂| := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_pos ho1_pos, abs_of_nonneg ha1_nn, abs_sub_comm o₂ o₁]
    have : 0 ≤ |o₁ - o₂| := abs_nonneg _
    nlinarith
  have hden : p * o₁ ≤ o₁ * o₂ := by nlinarith
  have hnum_nn : 0 ≤ |a₁ - a₂| * o₁ + M * |o₁ - o₂| := by
    have : 0 ≤ M := le_trans ha1_nn ha1_le
    positivity
  refine le_trans (div_le_div_of_nonneg_right hnum (mul_pos ho1_pos ho2_pos).le) ?_
  exact div_le_div_of_nonneg_left hnum_nn (mul_pos hp ho1_pos) hden

private theorem discrete_ratio_close {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    {n a d f : ℕ} (hn : 0 < n) (ha : a ≤ n) (hda : d ≤ a) (hdf : d ≤ f) (hfd : f - d ≤ n - a) :
    let α : ℝ := (a : ℝ) / (n : ℝ)
    let β : ℝ := (d : ℝ) / (n : ℝ)
    let γ : ℝ := ((f : ℝ) - (d : ℝ)) / (n : ℝ)
    |nonAdaptiveBlockRatio p x n a d f - twoAlgCont p x α β γ / twoOptCont p x β γ| ≤
      ((p + 1 + x) + (2 + p + 4 * x) * (p + x) / p) / (p * (n : ℝ)) := by
  dsimp only
  set α : ℝ := (a : ℝ) / (n : ℝ)
  set β : ℝ := (d : ℝ) / (n : ℝ)
  set γ : ℝ := ((f : ℝ) - (d : ℝ)) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα : 0 ≤ α ∧ α ≤ 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
    rw [div_le_one hn_pos]; exact Nat.cast_le.mpr ha
  have hβ : 0 ≤ β ∧ β ≤ α := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hda) hn_pos.le
  have hγ : 0 ≤ γ ∧ γ ≤ 1 - α := by
    have hfd_r : (f : ℝ) - (d : ℝ) ≤ (n : ℝ) - (a : ℝ) := by
      have : f - d ≤ n - a := hfd
      have h1 : (d : ℝ) ≤ (f : ℝ) := Nat.cast_le.mpr hdf
      have h2 : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ha
      have h3 : ((f - d : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) := Nat.cast_le.mpr hfd
      rw [Nat.cast_sub hdf, Nat.cast_sub ha] at h3
      exact h3
    refine ⟨div_nonneg (by have : (d : ℝ) ≤ (f : ℝ) := Nat.cast_le.mpr hdf; linarith) hn_pos.le, ?_⟩
    have h1a : 1 - α = ((n : ℝ) - (a : ℝ)) / (n : ℝ) := by dsimp only [α]; field_simp
    rw [h1a]
    exact div_le_div_of_nonneg_right hfd_r hn_pos.le
  have hratio_eq : nonAdaptiveBlockRatio p x n a d f =
      (2 * nonAdaptiveBlockAlg p x n a d f / ((n : ℝ) ^ 2)) /
        (2 * optCostOfLong p x n f / ((n : ℝ) ^ 2)) := by
    rw [nonAdaptiveBlockRatio_eq]
    have hc : 2 / ((n : ℝ) ^ 2) ≠ 0 := by positivity
    field_simp
  rw [hratio_eq, two_nonAdaptiveBlockAlg_eq p x hn, two_optCostOfLong_eq p x (d := d) hn]
  set A := twoAlgCont p x α β γ
  set O := twoOptCont p x β γ
  set dA := (p + (α - β) + x * (β + γ)) / (n : ℝ)
  set dO := (p + x * (β + γ)) / (n : ℝ)
  have hO_ge : p ≤ O := by
    dsimp only [O]; unfold twoOptCont
    have : 0 ≤ x * (β + γ) ^ 2 := by positivity
    linarith
  have hdO_nn : 0 ≤ dO := by
    dsimp only [dO]
    have hbg : 0 ≤ β + γ := by linarith [hβ.1, hγ.1]
    have hxbg : 0 ≤ x * (β + γ) := mul_nonneg hx hbg
    exact div_nonneg (by linarith) hn_pos.le
  have hdA_nn : 0 ≤ dA := by
    dsimp only [dA]
    have hab : 0 ≤ α - β := by linarith [hβ.2]
    have hbg : 0 ≤ β + γ := by linarith [hβ.1, hγ.1]
    have hxbg : 0 ≤ x * (β + γ) := mul_nonneg hx hbg
    exact div_nonneg (by linarith) hn_pos.le
  have hA_bounds := twoAlgCont_nonneg_le hp hx hα hβ hγ
  have hdA_le : dA ≤ (p + 1 + x) / (n : ℝ) := by
    dsimp only [dA]
    apply div_le_div_of_nonneg_right _ hn_pos.le
    have : α - β ≤ 1 := by linarith
    have : β + γ ≤ 1 := by linarith
    nlinarith
  have hdO_le : dO ≤ (p + x) / (n : ℝ) := by
    dsimp only [dO]
    apply div_le_div_of_nonneg_right _ hn_pos.le
    have : β + γ ≤ 1 := by linarith
    nlinarith
  have hO_pos : 0 < O := lt_of_lt_of_le hp hO_ge
  have hOdO_pos : 0 < O + dO := by linarith
  have hdiff : (A + dA) / (O + dO) - A / O = (dA * O - A * dO) / ((O + dO) * O) := by
    field_simp; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hOdO_pos hO_pos)]
  have hnum : |dA * O - A * dO| ≤ dA * O + A * dO := by
    rw [abs_le]; constructor <;> nlinarith
  have hstep1 : |dA * O - A * dO| / ((O + dO) * O) ≤ dA / O + A * dO / (O * O) := by
    have hden : O * O ≤ (O + dO) * O := by nlinarith
    have h1 : |dA * O - A * dO| / ((O + dO) * O) ≤ (dA * O + A * dO) / (O * O) := by
      refine le_trans (div_le_div_of_nonneg_right hnum (mul_pos hOdO_pos hO_pos).le) ?_
      exact div_le_div_of_nonneg_left (by nlinarith) (mul_pos hO_pos hO_pos) hden
    have h2 : (dA * O + A * dO) / (O * O) = dA / O + A * dO / (O * O) := by
      field_simp
    linarith
  refine le_trans hstep1 ?_
  have ht1 : dA / O ≤ (p + 1 + x) / (p * (n : ℝ)) := by
    have : dA / O ≤ ((p + 1 + x) / (n : ℝ)) / p := by
      refine le_trans (div_le_div_of_nonneg_right hdA_le hO_pos.le) ?_
      exact div_le_div_of_nonneg_left (by positivity) hp hO_ge
    simpa [div_div, mul_comm] using this
  have ht2 : A * dO / (O * O) ≤ ((2 + p + 4 * x) * (p + x) / p) / (p * (n : ℝ)) := by
    have hnum2 : A * dO ≤ (2 + p + 4 * x) * ((p + x) / (n : ℝ)) := by
      have : 0 ≤ 2 + p + 4 * x := by positivity
      nlinarith [hA_bounds.1, hA_bounds.2]
    have hden2 : p * p ≤ O * O := by nlinarith
    have hle2 : A * dO / (O * O) ≤ ((2 + p + 4 * x) * ((p + x) / (n : ℝ))) / (p * p) := by
      refine le_trans (div_le_div_of_nonneg_right hnum2 (mul_pos hO_pos hO_pos).le) ?_
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hp hp) hden2
    have hrew : ((2 + p + 4 * x) * ((p + x) / (n : ℝ))) / (p * p) =
        ((2 + p + 4 * x) * (p + x) / p) / (p * (n : ℝ)) := by
      field_simp
    linarith
  have hadd : (p + 1 + x) / (p * (n : ℝ)) + ((2 + p + 4 * x) * (p + x) / p) / (p * (n : ℝ)) =
      ((p + 1 + x) + (2 + p + 4 * x) * (p + x) / p) / (p * (n : ℝ)) := by
    ring
  linarith

/-- Uniform `O(1 / n)` convergence rate of `nonAdaptiveTwoPhaseOptRatio p x n` to
`asymptoticNonAdaptiveRatio p x`. -/
theorem nonAdaptiveTwoPhaseOptRatio_close {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      |nonAdaptiveTwoPhaseOptRatio p x n - asymptoticNonAdaptiveRatio p x| ≤ C / (n : ℝ) := by
  obtain ⟨αStar, hαS0, hαS1, hupper, hlower⟩ := asymptotic_saddle_point hp hx
  set R := asymptoticNonAdaptiveRatio p x
  set Cdisc := ((p + 1 + x) + (2 + p + 4 * x) * (p + x) / p) / p
  set M := 2 + p + 4 * x
  set Clip := (12 + 18 * x) / p + M * (8 * x) / (p * p)
  refine ⟨Cdisc + Clip, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [abs_sub_le_iff]
  constructor
  · -- Upper bound: choose a = ⌊αStar * n⌋ ≤ n
    set a := Int.toNat ⌊αStar * (n : ℝ)⌋
    have ha_le : a ≤ n := by
      have h1 : αStar * (n : ℝ) ≤ (n : ℝ) := by nlinarith
      have h2 : ⌊αStar * (n : ℝ)⌋ ≤ (n : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
      have h3 : 0 ≤ ⌊αStar * (n : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
      dsimp only [a]; omega
    have hα_close : |(a : ℝ) / (n : ℝ) - αStar| ≤ 1 / (n : ℝ) := by
      have h3 : 0 ≤ ⌊αStar * (n : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
      have ha_eq : (a : ℝ) = (⌊αStar * (n : ℝ)⌋ : ℝ) := by
        dsimp only [a]; exact_mod_cast Int.toNat_of_nonneg h3
      have hfl1 : (a : ℝ) ≤ αStar * (n : ℝ) := by rw [ha_eq]; exact Int.floor_le _
      have hfl2 : αStar * (n : ℝ) < (a : ℝ) + 1 := by rw [ha_eq]; exact Int.lt_floor_add_one _
      rw [abs_le]
      constructor
      · have hneg : -(1 / (n : ℝ)) = (-1) / (n : ℝ) := by ring
        rw [hneg]
        have heq : (a : ℝ) / (n : ℝ) - αStar = ((a : ℝ) - αStar * (n : ℝ)) / (n : ℝ) := by
          field_simp
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      · have : (a : ℝ) / (n : ℝ) - αStar = ((a : ℝ) - αStar * (n : ℝ)) / (n : ℝ) := by field_simp
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hopt_le_a : nonAdaptiveTwoPhaseOptRatio p x n ≤
        postponingWorstRatio p x (twoPhaseStrategy n a) := by
      rw [nonAdaptiveTwoPhaseOptRatio_eq]
      exact Finset.inf'_le (fun b : Fin (n + 1) =>
        postponingWorstRatio p x (twoPhaseStrategy n b.val))
        (Finset.mem_univ ⟨a, Nat.lt_succ_of_le ha_le⟩)
    have hworst_le : postponingWorstRatio p x (twoPhaseStrategy n a) ≤
        R + (Cdisc + Clip) / (n : ℝ) := by
      rw [postponingWorstRatio_twoPhase_eq_sup hp hx hn ha_le]
      apply Finset.sup'_le
      intro fFin _
      set f := fFin.val
      have hf : f ≤ n := Nat.lt_succ_iff.mp fFin.isLt
      set d := optTestedLong x n a f
      obtain ⟨hlo, hda, hdf⟩ := optTestedLong_bounds x ha_le hf
      have hfd : f - d ≤ n - a := by omega
      set α := (a : ℝ) / (n : ℝ)
      set β := (d : ℝ) / (n : ℝ)
      set γ := ((f : ℝ) - (d : ℝ)) / (n : ℝ)
      have hα_le_S : α ≤ αStar := by
        have h3 : 0 ≤ ⌊αStar * (n : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
        have ha_eq : (a : ℝ) = (⌊αStar * (n : ℝ)⌋ : ℝ) := by
          dsimp only [a]; exact_mod_cast Int.toNat_of_nonneg h3
        dsimp only [α]; rw [div_le_iff₀ hn_pos, ha_eq]; exact Int.floor_le _
      have hdisc := discrete_ratio_close hp hx hn ha_le hda hdf hfd
      have hdisc' : nonAdaptiveBlockRatio p x n a d f ≤
          twoAlgCont p x α β γ / twoOptCont p x β γ + Cdisc / (n : ℝ) := by
        have := (abs_sub_le_iff.mp hdisc).1
        have heq : ((p + 1 + x) + (2 + p + 4 * x) * (p + x) / p) / (p * (n : ℝ)) =
            Cdisc / (n : ℝ) := by dsimp only [Cdisc]; rw [div_div]
        linarith
      -- Clamp γ to γ' = min γ (1 - αStar) ∈ [0, 1 - αStar]; notice β ≤ α ≤ αStar!
      set γ' := min γ (1 - αStar)
      have hβ0 : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hβ_le_α : β ≤ α := div_le_div_of_nonneg_right (Nat.cast_le.mpr hda) hn_pos.le
      have hβ_le_S : β ≤ αStar := le_trans hβ_le_α hα_le_S
      have hγ0 : 0 ≤ γ :=
        div_nonneg (by have : (d : ℝ) ≤ (f : ℝ) := Nat.cast_le.mpr hdf; linarith) hn_pos.le
      have hγ_le_1a : γ ≤ 1 - α := by
        have h3 : ((f - d : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) := Nat.cast_le.mpr hfd
        rw [Nat.cast_sub hdf, Nat.cast_sub ha_le] at h3
        have h1a : 1 - α = ((n : ℝ) - (a : ℝ)) / (n : ℝ) := by dsimp only [α]; field_simp
        rw [h1a]; exact div_le_div_of_nonneg_right h3 hn_pos.le
      have hγ'0 : 0 ≤ γ' := le_min hγ0 (by linarith)
      have hγ'_le : γ' ≤ 1 - αStar := min_le_right _ _
      have hγ_close : |γ - γ'| ≤ 1 / (n : ℝ) := by
        have h1 : γ' ≤ γ := min_le_left _ _
        have h2 : γ - γ' ≤ αStar - α := by
          dsimp only [γ']
          rcases min_cases γ (1 - αStar) with ⟨hm, _⟩ | ⟨hm, _⟩
          · linarith
          · linarith
        rw [abs_of_nonneg (by linarith)]
        have := (abs_sub_le_iff.mp hα_close).2
        linarith
      have hR_le : twoAlgCont p x αStar β γ' / twoOptCont p x β γ' ≤ R :=
        hupper β γ' hβ0 hβ_le_S hγ'0 hγ'_le
      -- Bound |twoAlgCont(α,β,γ)/twoOptCont(β,γ) - twoAlgCont(αStar,β,γ')/twoOptCont(β,γ')|
      have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hA_lip1 := twoAlgCont_lipschitz_α (p := p) (α₁ := α) hx
        ⟨hα0, by linarith⟩ ⟨hαS0, hαS1⟩
        ⟨hβ0, by linarith⟩ ⟨hγ0, by linarith⟩
      have hA_lip2 := twoAlgCont_lipschitz_βγ (p := p) hx ⟨hαS0, hαS1⟩
        ⟨hβ0, by linarith⟩ ⟨hβ0, by linarith⟩ ⟨hγ0, by linarith⟩ ⟨hγ'0, by linarith⟩
      have hA_tot : |twoAlgCont p x α β γ - twoAlgCont p x αStar β γ'| ≤
          (4 + 8 * x) / (n : ℝ) := by
        have htri := abs_sub_le (twoAlgCont p x α β γ) (twoAlgCont p x αStar β γ)
          (twoAlgCont p x αStar β γ')
        simp only [sub_self, abs_zero, mul_zero, zero_add] at hA_lip2
        have h1 : (4 + 2 * x) * |α - αStar| ≤ (4 + 2 * x) * (1 / (n : ℝ)) := by nlinarith
        have h2 : 6 * x * |γ - γ'| ≤ 6 * x * (1 / (n : ℝ)) := by nlinarith
        have h3 : (4 + 2 * x) * (1 / (n : ℝ)) + 6 * x * (1 / (n : ℝ)) = (4 + 8 * x) / (n : ℝ) := by
          ring
        linarith
      have hO_lip := twoOptCont_lipschitz_βγ (p := p) hx
        ⟨hβ0, by linarith⟩ ⟨hβ0, by linarith⟩ ⟨hγ0, by linarith⟩ ⟨hγ'0, by linarith⟩
      simp only [sub_self, abs_zero, mul_zero, zero_add] at hO_lip
      have hO1_ge : p ≤ twoOptCont p x β γ := by
        unfold twoOptCont
        have : 0 ≤ x * (β + γ) ^ 2 := by positivity
        linarith
      have hO2_ge : p ≤ twoOptCont p x β γ' := by
        unfold twoOptCont
        have : 0 ≤ x * (β + γ') ^ 2 := by positivity
        linarith
      have hA1_bd := twoAlgCont_nonneg_le hp hx
        ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, by linarith⟩ ⟨hβ0, hβ_le_α⟩ ⟨hγ0, hγ_le_1a⟩
      have hpert := ratio_perturb_bound (a₂ := twoAlgCont p x αStar β γ') hp hO1_ge hO2_ge
        hA1_bd.1 hA1_bd.2
      have hpert_le : (|twoAlgCont p x α β γ - twoAlgCont p x αStar β γ'| * twoOptCont p x β γ +
          M * |twoOptCont p x β γ - twoOptCont p x β γ'|) / (p * twoOptCont p x β γ) ≤
          Clip / (n : ℝ) := by
        have hO1_pos : 0 < twoOptCont p x β γ := lt_of_lt_of_le hp hO1_ge
        have hsplit : (|twoAlgCont p x α β γ - twoAlgCont p x αStar β γ'| * twoOptCont p x β γ +
            M * |twoOptCont p x β γ - twoOptCont p x β γ'|) / (p * twoOptCont p x β γ) =
            |twoAlgCont p x α β γ - twoAlgCont p x αStar β γ'| / p +
              M * |twoOptCont p x β γ - twoOptCont p x β γ'| / (p * twoOptCont p x β γ) := by
          field_simp
        rw [hsplit]
        have hterm1 : |twoAlgCont p x α β γ - twoAlgCont p x αStar β γ'| / p ≤
            ((12 + 18 * x) / p) / (n : ℝ) := by
          have : (4 + 8 * x) / (n : ℝ) ≤ (12 + 18 * x) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hn_pos.le
          have h1 := div_le_div_of_nonneg_right (le_trans hA_tot this) hp.le
          have h2 : ((12 + 18 * x) / (n : ℝ)) / p = ((12 + 18 * x) / p) / (n : ℝ) := by ring
          linarith
        have hterm2 : M * |twoOptCont p x β γ - twoOptCont p x β γ'| / (p * twoOptCont p x β γ) ≤
            (M * (8 * x) / (p * p)) / (n : ℝ) := by
          have hO_bd : |twoOptCont p x β γ - twoOptCont p x β γ'| ≤ 8 * x / (n : ℝ) := by
            have h1 : 4 * x * |γ - γ'| ≤ 4 * x * (1 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hγ_close (by positivity)
            have h2 : 4 * x * (1 / (n : ℝ)) ≤ 8 * x / (n : ℝ) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
            linarith
          have hnum : M * |twoOptCont p x β γ - twoOptCont p x β γ'| ≤ M * (8 * x / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hO_bd (by positivity)
          have hden : p * p ≤ p * twoOptCont p x β γ :=
            mul_le_mul_of_nonneg_left hO1_ge hp.le
          have h1 : M * |twoOptCont p x β γ - twoOptCont p x β γ'| / (p * twoOptCont p x β γ) ≤
              (M * (8 * x / (n : ℝ))) / (p * p) := by
            refine le_trans (div_le_div_of_nonneg_right hnum (mul_pos hp hO1_pos).le) ?_
            exact div_le_div_of_nonneg_left (by positivity) (mul_pos hp hp) hden
          have h2 : (M * (8 * x / (n : ℝ))) / (p * p) = (M * (8 * x) / (p * p)) / (n : ℝ) := by
            field_simp
          linarith
        have hsum : ((12 + 18 * x) / p) / (n : ℝ) + (M * (8 * x) / (p * p)) / (n : ℝ) =
            Clip / (n : ℝ) := by dsimp only [Clip]; ring
        linarith
      have hclose := (abs_sub_le_iff.mp (le_trans hpert hpert_le)).1
      rw [add_div]
      linarith
    linarith
  · -- Lower bound: for every a ≤ n, round the adversary's continuous best response (β, γ)
    rw [nonAdaptiveTwoPhaseOptRatio_eq]
    have hinf_ge : R - (Cdisc + Clip) / (n : ℝ) ≤
        Finset.univ.inf' Finset.univ_nonempty (fun aFin : Fin (n + 1) =>
          postponingWorstRatio p x (twoPhaseStrategy n aFin.val)) := by
      apply Finset.le_inf'
      intro aFin _
      set a := aFin.val
      have ha_le : a ≤ n := Nat.lt_succ_iff.mp aFin.isLt
      set α := (a : ℝ) / (n : ℝ)
      have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hα1 : α ≤ 1 := by dsimp only [α]; rw [div_le_one hn_pos]; exact Nat.cast_le.mpr ha_le
      obtain ⟨β, γ, hβ0, hβa, hγ0, hγ1a, hR_le⟩ := hlower α hα0 hα1
      set d := Int.toNat ⌊β * (n : ℝ)⌋
      set b := Int.toNat ⌊γ * (n : ℝ)⌋
      set f := d + b
      have hda : d ≤ a := by
        have h1 : β * (n : ℝ) ≤ (a : ℝ) := by
          have := (le_div_iff₀ hn_pos).mp (le_trans hβa le_rfl)
          dsimp only [α] at hβa
          exact (le_div_iff₀ hn_pos).mp hβa
        have h2 : ⌊β * (n : ℝ)⌋ ≤ (a : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
        have h3 : 0 ≤ ⌊β * (n : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
        dsimp only [d]; omega
      have hb_le : b ≤ n - a := by
        have h1 : γ * (n : ℝ) ≤ ((n - a : ℕ) : ℝ) := by
          rw [Nat.cast_sub ha_le]
          have h1a : 1 - α = ((n : ℝ) - (a : ℝ)) / (n : ℝ) := by dsimp only [α]; field_simp
          rw [h1a] at hγ1a
          exact (le_div_iff₀ hn_pos).mp hγ1a
        have h2 : ⌊γ * (n : ℝ)⌋ ≤ ((n - a : ℕ) : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
        have h3 : 0 ≤ ⌊γ * (n : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
        dsimp only [b]; omega
      have hdf : d ≤ f := Nat.le_add_right d b
      have hfd : f - d ≤ n - a := by omega
      have hfn : f ≤ n := by omega
      set β' := (d : ℝ) / (n : ℝ)
      set γ' := ((f : ℝ) - (d : ℝ)) / (n : ℝ)
      have hγ'_eq : γ' = (b : ℝ) / (n : ℝ) := by
        dsimp only [γ', f]; push_cast; ring
      have hβ_close : |β' - β| ≤ 1 / (n : ℝ) := by
        have h3 : 0 ≤ ⌊β * (n : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
        have hd_eq : (d : ℝ) = (⌊β * (n : ℝ)⌋ : ℝ) := by
          dsimp only [d]; exact_mod_cast Int.toNat_of_nonneg h3
        have hfl1 : (d : ℝ) ≤ β * (n : ℝ) := by rw [hd_eq]; exact Int.floor_le _
        have hfl2 : β * (n : ℝ) < (d : ℝ) + 1 := by rw [hd_eq]; exact Int.lt_floor_add_one _
        have heq : β' - β = ((d : ℝ) - β * (n : ℝ)) / (n : ℝ) := by dsimp only [β']; field_simp
        rw [heq, abs_div, abs_of_pos hn_pos]
        apply div_le_div_of_nonneg_right _ hn_pos.le
        rw [abs_le]; constructor <;> linarith
      have hγ_close : |γ' - γ| ≤ 1 / (n : ℝ) := by
        have h3 : 0 ≤ ⌊γ * (n : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
        have hb_eq : (b : ℝ) = (⌊γ * (n : ℝ)⌋ : ℝ) := by
          dsimp only [b]; exact_mod_cast Int.toNat_of_nonneg h3
        have hfl1 : (b : ℝ) ≤ γ * (n : ℝ) := by rw [hb_eq]; exact Int.floor_le _
        have hfl2 : γ * (n : ℝ) < (b : ℝ) + 1 := by rw [hb_eq]; exact Int.lt_floor_add_one _
        have heq : γ' - γ = ((b : ℝ) - γ * (n : ℝ)) / (n : ℝ) := by rw [hγ'_eq]; field_simp
        rw [heq, abs_div, abs_of_pos hn_pos]
        apply div_le_div_of_nonneg_right _ hn_pos.le
        rw [abs_le]; constructor <;> linarith
      have hβ'0 : 0 ≤ β' := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hβ'1 : β' ≤ 1 := by
        dsimp only [β']; rw [div_le_one hn_pos]; exact Nat.cast_le.mpr (by omega)
      have hγ'0 : 0 ≤ γ' := by rw [hγ'_eq]; exact div_nonneg (Nat.cast_nonneg _) hn_pos.le
      have hγ'1 : γ' ≤ 1 := by
        rw [hγ'_eq, div_le_one hn_pos]; exact Nat.cast_le.mpr (by omega)
      have hA_lip := twoAlgCont_lipschitz_βγ (p := p) hx ⟨hα0, hα1⟩
        ⟨hβ0, by linarith⟩ ⟨hβ'0, hβ'1⟩ ⟨hγ0, by linarith⟩ ⟨hγ'0, hγ'1⟩
      have hO_lip := twoOptCont_lipschitz_βγ (p := p) hx
        ⟨hβ0, by linarith⟩ ⟨hβ'0, hβ'1⟩ ⟨hγ0, by linarith⟩ ⟨hγ'0, hγ'1⟩
      have hO1_ge : p ≤ twoOptCont p x β γ := by
        unfold twoOptCont
        have : 0 ≤ x * (β + γ) ^ 2 := by positivity
        linarith
      have hO2_ge : p ≤ twoOptCont p x β' γ' := by
        unfold twoOptCont
        have : 0 ≤ x * (β' + γ') ^ 2 := by positivity
        linarith
      have hA1_bd := twoAlgCont_nonneg_le hp hx ⟨hα0, hα1⟩ ⟨hβ0, hβa⟩ ⟨hγ0, hγ1a⟩
      have hpert := ratio_perturb_bound (a₂ := twoAlgCont p x α β' γ') hp hO1_ge hO2_ge
        hA1_bd.1 hA1_bd.2
      have hpert_le : (|twoAlgCont p x α β γ - twoAlgCont p x α β' γ'| * twoOptCont p x β γ +
          M * |twoOptCont p x β γ - twoOptCont p x β' γ'|) / (p * twoOptCont p x β γ) ≤
          Clip / (n : ℝ) := by
        have hO1_pos : 0 < twoOptCont p x β γ := lt_of_lt_of_le hp hO1_ge
        have hsplit : (|twoAlgCont p x α β γ - twoAlgCont p x α β' γ'| * twoOptCont p x β γ +
            M * |twoOptCont p x β γ - twoOptCont p x β' γ'|) / (p * twoOptCont p x β γ) =
            |twoAlgCont p x α β γ - twoAlgCont p x α β' γ'| / p +
              M * |twoOptCont p x β γ - twoOptCont p x β' γ'| / (p * twoOptCont p x β γ) := by
          field_simp
        rw [hsplit]
        rw [abs_sub_comm β' β] at hβ_close
        rw [abs_sub_comm γ' γ] at hγ_close
        have hA_tot : |twoAlgCont p x α β γ - twoAlgCont p x α β' γ'| ≤
            (12 + 18 * x) / (n : ℝ) := by
          have hb1 : (4 + 4 * x) * |β - β'| ≤ (4 + 4 * x) * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hβ_close (by positivity)
          have hg1 : 6 * x * |γ - γ'| ≤ 6 * x * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hγ_close (by positivity)
          have h2 : (4 + 4 * x) * (1 / (n : ℝ)) + 6 * x * (1 / (n : ℝ)) ≤
              (12 + 18 * x) / (n : ℝ) := by
            rw [mul_one_div, mul_one_div, ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
          linarith
        have hO_tot : |twoOptCont p x β γ - twoOptCont p x β' γ'| ≤ (8 * x) / (n : ℝ) := by
          have hb1 : 4 * x * |β - β'| ≤ 4 * x * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hβ_close (by positivity)
          have hg1 : 4 * x * |γ - γ'| ≤ 4 * x * (1 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hγ_close (by positivity)
          have h2 : 4 * x * (1 / (n : ℝ)) + 4 * x * (1 / (n : ℝ)) = (8 * x) / (n : ℝ) := by
            ring
          linarith
        have hterm1 : |twoAlgCont p x α β γ - twoAlgCont p x α β' γ'| / p ≤
            ((12 + 18 * x) / p) / (n : ℝ) := by
          have h1 := div_le_div_of_nonneg_right hA_tot hp.le
          have h2 : ((12 + 18 * x) / (n : ℝ)) / p = ((12 + 18 * x) / p) / (n : ℝ) := by ring
          linarith
        have hterm2 : M * |twoOptCont p x β γ - twoOptCont p x β' γ'| / (p * twoOptCont p x β γ) ≤
            (M * (8 * x) / (p * p)) / (n : ℝ) := by
          have hnum : M * |twoOptCont p x β γ - twoOptCont p x β' γ'| ≤ M * ((8 * x) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hO_tot (by positivity)
          have hden : p * p ≤ p * twoOptCont p x β γ :=
            mul_le_mul_of_nonneg_left hO1_ge hp.le
          have h1 : M * |twoOptCont p x β γ - twoOptCont p x β' γ'| / (p * twoOptCont p x β γ) ≤
              (M * ((8 * x) / (n : ℝ))) / (p * p) := by
            refine le_trans (div_le_div_of_nonneg_right hnum (mul_pos hp hO1_pos).le) ?_
            exact div_le_div_of_nonneg_left (by positivity) (mul_pos hp hp) hden
          have h2 : (M * ((8 * x) / (n : ℝ))) / (p * p) = (M * (8 * x) / (p * p)) / (n : ℝ) := by
            field_simp
          linarith
        have hsum : ((12 + 18 * x) / p) / (n : ℝ) + (M * (8 * x) / (p * p)) / (n : ℝ) =
            Clip / (n : ℝ) := by dsimp only [Clip]; ring
        linarith
      have hdisc := discrete_ratio_close hp hx hn ha_le hda hdf hfd
      have hdisc_ge : twoAlgCont p x α β' γ' / twoOptCont p x β' γ' - Cdisc / (n : ℝ) ≤
          nonAdaptiveBlockRatio p x n a d f := by
        have := (abs_sub_le_iff.mp hdisc).2
        have heq : ((p + 1 + x) + (2 + p + 4 * x) * (p + x) / p) / (p * (n : ℝ)) =
            Cdisc / (n : ℝ) := by dsimp only [Cdisc]; rw [div_div]
        linarith
      have hpert_ge := (abs_sub_le_iff.mp (le_trans hpert hpert_le)).1
      have hle_worst : nonAdaptiveBlockRatio p x n a d f ≤
          postponingWorstRatio p x (twoPhaseStrategy n a) := by
        rw [← competitiveRatio_twoPhase_canonicalAdv p x ha_le hda hdf hfd,
          postponingWorstRatio_eq]
        exact Finset.le_sup' (fun v => competitiveRatio p x (twoPhaseStrategy n a) v)
          (Finset.mem_univ (canonicalAdv n a d f))
      rw [add_div]
      linarith
    linarith

/-- Theorem 2 (`main.tex:788-798`): the asymptotic competitive ratio of the scheduling problem
for two-phase non-adaptive algorithms as `n → ∞` equals `√(1 + x / p)` when `0 ≤ x < 2 + 1 / p`
and `1 + (x² - p x - 1 + √Δ') / (2 p x²)` when `x ≥ 2 + 1 / p`, where
`Δ' = 8 p (x - 1) x² + (1 + p x - x²)²`. -/
theorem thm_asymptotic_nonAdaptive_ratio {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    Filter.Tendsto (fun n : ℕ => nonAdaptiveTwoPhaseOptRatio p x n) Filter.atTop
      (nhds (asymptoticNonAdaptiveRatio p x)) := by
  obtain ⟨C, hC0, hclose⟩ := nonAdaptiveTwoPhaseOptRatio_close hp hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hclose n hn1) ?_
  rw [div_lt_iff₀ hn_pos]
  have hC_lt : C < (N : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp hN
    linarith
  nlinarith

/-- Corollary of Theorem 2 under Conjecture 1 (`TwoPhaseConjectureNonAdaptive`): the limit of the
optimal postponing non-adaptive competitive ratio equals `asymptoticNonAdaptiveRatio p x`. -/
theorem thm_asymptotic_nonAdaptive_ratio_of_conjecture {p x : ℝ} (hp : 0 < p) (hx : 0 < x)
    (hconj : TwoPhaseConjectureNonAdaptive) :
    Filter.Tendsto (fun n : ℕ => nonAdaptivePostponingOptRatio p x n) Filter.atTop
      (nhds (asymptoticNonAdaptiveRatio p x)) := by
  refine (thm_asymptotic_nonAdaptive_ratio hp hx.le).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (lem_postponing_nonAdaptive hp hx hn hconj).2

end Papers.arxiv_2005_03394
