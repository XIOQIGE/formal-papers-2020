module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, "Accelerating Inexact
   Successive Quadratic Approximation for Regularized Optimization Through Manifold
   Identification", arXiv:2012.02522 (v5), https://arxiv.org/abs/2012.02522v5, DOI:
   https://doi.org/10.1007/s10107-022-01916-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02522.CompositeProperties

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Quadratic Subproblem Minimization and Subdifferential Calculus

Exact minimization, uniqueness, optimality conditions, subdifferential characterization, and
nonpositivity properties for the variable-metric quadratic model `Q_H(p; x)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace NNReal

section QuadraticSubproblem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subproblem gradient-mapping norm is nonnegative. -/
theorem gradMappingNorm_nonneg (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (τ : ℝ≥0)
    (x p : E) : 0 ≤ gradMappingNorm grad ψ H τ x p := by
  rw [gradMappingNorm_def]; exact norm_nonneg _

/-- At `p = 0`, `quadApproxReal grad ψ H x 0 = 0`. -/
@[simp]
theorem quadApproxReal_zero (grad : E → E) (ψ : E → EReal) (H : E →L[ℝ] E) (x : E) :
    quadApproxReal grad ψ H x 0 = 0 := by
  simp [quadApproxReal_def]

/-- At `p = 0`, `quadApprox grad ψ H x 0 = 0` whenever `ψ x ≠ ⊤`. -/
theorem quadApprox_zero {grad : E → E} {ψ : E → EReal} {H : E →L[ℝ] E} {x : E}
    (hψ : IsGammaZero ψ) (hx : ψ x ≠ ⊤) :
    quadApprox grad ψ H x 0 = 0 := by
  rw [quadApprox_def]
  simp only [inner_zero_right, map_zero, mul_zero, add_zero, zero_sub]
  set r := (ψ x).toReal
  have hcoe : ψ x = (r : EReal) := (EReal.coe_toReal hx (hψ.ne_bot x)).symm
  rw [hcoe, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]

/-- On `dom(Ψ(x + ·))`, `quadApprox` coincides with the `EReal` coercion of `quadApproxReal`. -/
theorem quadApprox_eq_coe_quadApproxReal {grad : E → E} {ψ : E → EReal} {H : E →L[ℝ] E} {x p : E}
    (hψ : IsGammaZero ψ) (hxp : ψ (x + p) ≠ ⊤) :
    quadApprox grad ψ H x p = (quadApproxReal grad ψ H x p : EReal) := by
  rw [quadApprox_def, quadApproxReal_def]
  set r := (ψ (x + p)).toReal
  have hcoe : ψ (x + p) = (r : EReal) := (EReal.coe_toReal hxp (hψ.ne_bot (x + p))).symm
  rw [hcoe, ← EReal.coe_add]
  congr 1
  ring

/-- Quadratic Taylor expansion of the smooth part of `quadApprox`. -/
private lemma quadSmooth_sub {H : E →L[ℝ] E} {m M : ℝ}
    (hH : MonotoneOperator.IsMetricOperator H m M) (g p d : E) :
    (⟪g, p + d⟫_ℝ + (1 / 2 : ℝ) * ⟪p + d, H (p + d)⟫_ℝ) -
      (⟪g, p⟫_ℝ + (1 / 2 : ℝ) * ⟪p, H p⟫_ℝ) =
    ⟪g + H p, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, H d⟫_ℝ := by
  rw [inner_add_right, map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_add_left, hH.inner_symm p d, hH.inner_comm d p]
  ring

/-- Helper: adding a continuous real-valued function to a lower-semicontinuous `EReal` function
that avoids `⊥` yields a lower-semicontinuous `EReal` function. -/
private lemma lowerSemicontinuous_coe_add_inner {g x : E} {ψ : E → EReal}
    (hψ : IsGammaZero ψ) :
    LowerSemicontinuous (fun p ↦ (⟪g, p⟫_ℝ : EReal) + ψ (x + p)) := by
  intro x₀ c hc
  dsimp only at hc
  induction c with
  | bot =>
    refine Filter.Eventually.of_forall fun p ↦ ?_
    exact bot_lt_iff_ne_bot.mpr (fun h ↦
      (EReal.add_eq_bot_iff.mp h).elim (EReal.coe_ne_bot _) (hψ.ne_bot _))
  | top => exact (not_top_lt hc).elim
  | coe r =>
    have hlt_sub : ((r - ⟪g, x₀⟫_ℝ : ℝ) : EReal) < ψ (x + x₀) := by
      rcases eq_or_ne (ψ (x + x₀)) ⊤ with htop | htop
      · rw [htop]; exact EReal.coe_lt_top _
      · set s := (ψ (x + x₀)).toReal
        have hcoe : ψ (x + x₀) = (s : EReal) := (EReal.coe_toReal htop (hψ.ne_bot _)).symm
        rw [hcoe, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hc
        rw [hcoe, EReal.coe_lt_coe_iff]
        linarith
    obtain ⟨ε, hε, hlt_eps⟩ : ∃ ε : ℝ, 0 < ε ∧ ((r - ⟪g, x₀⟫_ℝ + ε : ℝ) : EReal) < ψ (x + x₀) := by
      rcases eq_or_ne (ψ (x + x₀)) ⊤ with htop | htop
      · exact ⟨1, zero_lt_one, by rw [htop]; exact EReal.coe_lt_top _⟩
      · set s := (ψ (x + x₀)).toReal
        have hcoe : ψ (x + x₀) = (s : EReal) := (EReal.coe_toReal htop (hψ.ne_bot _)).symm
        rw [hcoe, EReal.coe_lt_coe_iff] at hlt_sub
        refine ⟨(s - (r - ⟪g, x₀⟫_ℝ)) / 2, by linarith, ?_⟩
        rw [hcoe, EReal.coe_lt_coe_iff]
        linarith
    have h1 : ∀ᶠ p in 𝓝 x₀, ((r - ⟪g, x₀⟫_ℝ + ε : ℝ) : EReal) < ψ (x + p) :=
      (hψ.lowerSemicontinuous.comp (continuous_const_add x)) x₀ _ hlt_eps
    have h2 : ∀ᶠ p in 𝓝 x₀, ⟪g, x₀⟫_ℝ - ε < ⟪g, p⟫_ℝ :=
      (continuous_const.inner continuous_id).continuousAt.eventually
        (Ioi_mem_nhds (by dsimp; linarith))
    filter_upwards [h1, h2] with p hp1 hp2
    rcases eq_or_ne (ψ (x + p)) ⊤ with htop | htop
    · rw [htop, EReal.coe_add_top]; exact EReal.coe_lt_top _
    · set sx := (ψ (x + p)).toReal
      have hcoe : ψ (x + p) = (sx : EReal) := (EReal.coe_toReal htop (hψ.ne_bot _)).symm
      rw [hcoe, EReal.coe_lt_coe_iff] at hp1
      rw [hcoe, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff]
      linarith

/-- Helper: shifting and adding a linear functional preserves `IsGammaZero`. -/
private lemma isGammaZero_shift_add_inner {ψ : E → EReal} (hψ : IsGammaZero ψ) (g x : E) :
    IsGammaZero (fun p ↦ (⟪g, p⟫_ℝ : EReal) + ψ (x + p)) := by
  rw [isGammaZero_iff, TauCeti.isProper_iff]
  refine ⟨⟨fun p h ↦ (EReal.add_eq_bot_iff.mp h).elim (EReal.coe_ne_bot _) (hψ.ne_bot _),
    ?_⟩, ?_, lowerSemicontinuous_coe_add_inner hψ⟩
  · obtain ⟨y₀, hy₀⟩ := hψ.isProper.exists_ne_top
    refine ⟨y₀ - x, ?_⟩
    rw [add_sub_cancel]
    intro htop
    rw [← EReal.coe_toReal hy₀ (hψ.ne_bot y₀), ← EReal.coe_add] at htop
    exact EReal.coe_ne_top _ htop
  · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    have hmem : ∀ q : E × ℝ, (⟪g, q.1⟫_ℝ : EReal) + ψ (x + q.1) ≤ (q.2 : EReal) →
        (x + q.1, q.2 - ⟪g, q.1⟫_ℝ) ∈ {r : E × ℝ | ψ r.1 ≤ (r.2 : EReal)} := by
      intro q hq
      change ψ (x + q.1) ≤ ((q.2 - ⟪g, q.1⟫_ℝ : ℝ) : EReal)
      rcases eq_or_ne (ψ (x + q.1)) ⊤ with htop | htop
      · rw [htop, EReal.coe_add_top, top_le_iff] at hq
        exact (EReal.coe_ne_top _ hq).elim
      · have hcoe := (EReal.coe_toReal htop (hψ.ne_bot (x + q.1))).symm
        rw [hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
        rw [hcoe, EReal.coe_le_coe_iff]
        linarith
    have hcomb := hψ.convex_epigraph (hmem q₁ hq₁) (hmem q₂ hq₂) ha hb hab
    change ψ (a • (x + q₁.1) + b • (x + q₂.1)) ≤
      ((a * (q₁.2 - ⟪g, q₁.1⟫_ℝ) + b * (q₂.2 - ⟪g, q₂.1⟫_ℝ) : ℝ) : EReal) at hcomb
    have harg : a • (x + q₁.1) + b • (x + q₂.1) = x + (a • q₁.1 + b • q₂.1) := by
      rw [smul_add, smul_add]
      calc a • x + a • q₁.1 + (b • x + b • q₂.1)
          = (a + b) • x + (a • q₁.1 + b • q₂.1) := by rw [add_smul]; abel
        _ = x + (a • q₁.1 + b • q₂.1) := by rw [hab, one_smul]
    rw [harg] at hcomb
    change (⟪g, a • q₁.1 + b • q₂.1⟫_ℝ : EReal) + ψ (x + (a • q₁.1 + b • q₂.1)) ≤
      ((a * q₁.2 + b * q₂.2 : ℝ) : EReal)
    have hlin : ⟪g, a • q₁.1 + b • q₂.1⟫_ℝ = a * ⟪g, q₁.1⟫_ℝ + b * ⟪g, q₂.1⟫_ℝ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    have htop_comb : ψ (x + (a • q₁.1 + b • q₂.1)) ≠ ⊤ := by
      intro htop
      rw [htop, top_le_iff] at hcomb
      exact EReal.coe_ne_top _ hcomb
    have hcoe := (EReal.coe_toReal htop_comb (hψ.ne_bot _)).symm
    rw [hcoe, EReal.coe_le_coe_iff] at hcomb
    rw [hcoe, ← EReal.coe_add, EReal.coe_le_coe_iff, hlin]
    linarith

/-- Subdifferential of `p ↦ ⟪g, p⟫ + ψ (x + p)` equals shifted subdifferential of `ψ`. -/
private lemma mem_subdifferential_shift_add_inner_iff {ψ : E → EReal} (hψ : IsGammaZero ψ)
    (g x p v : E) :
    v ∈ TauCeti.subdifferential (innerₗ E) (fun q ↦ (⟪g, q⟫_ℝ : EReal) + ψ (x + q)) p ↔
      v - g ∈ TauCeti.subdifferential (innerₗ E) ψ (x + p) := by
  have hbot : ∀ q, ((⟪g, q⟫_ℝ : EReal) + ψ (x + q)) ≠ ⊥ :=
    fun q h ↦ (EReal.add_eq_bot_iff.mp h).elim (EReal.coe_ne_bot _) (hψ.ne_bot _)
  have htop_iff : ∀ q, ((⟪g, q⟫_ℝ : EReal) + ψ (x + q)) ≠ ⊤ ↔ ψ (x + q) ≠ ⊤ := by
    intro q
    constructor
    · intro h hq; exact h (by rw [hq, EReal.coe_add_top])
    · intro h htop
      rw [← EReal.coe_toReal h (hψ.ne_bot _), ← EReal.coe_add] at htop
      exact EReal.coe_ne_top _ htop
  rcases eq_or_ne (ψ (x + p)) ⊤ with hxp | hxp
  · have hφp : (⟪g, p⟫_ℝ : EReal) + ψ (x + p) = ⊤ := by rw [hxp, EReal.coe_add_top]
    rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ E) hxp,
      TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ E) hφp]
    simp
  · rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot ((htop_iff p).mpr hxp),
      TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hψ.ne_bot hxp]
    have htoReal : ∀ q, ψ (x + q) ≠ ⊤ →
        ((⟪g, q⟫_ℝ : EReal) + ψ (x + q)).toReal = ⟪g, q⟫_ℝ + (ψ (x + q)).toReal := by
      intro q hq
      set r := (ψ (x + q)).toReal
      have hcoe : ψ (x + q) = (r : EReal) := (EReal.coe_toReal hq (hψ.ne_bot _)).symm
      rw [hcoe, ← EReal.coe_add, EReal.toReal_coe]
    constructor
    · intro h y hy
      have hq := h (y - x) ((htop_iff (y - x)).mpr (by simpa [add_sub_cancel] using hy))
      rw [htoReal p hxp, htoReal (y - x) (by simpa [add_sub_cancel] using hy)] at hq
      simp only [add_sub_cancel, innerₗ_apply_apply] at hq ⊢
      have h1 : y - x - p = y - (x + p) := by abel
      rw [h1] at hq
      have h2 : ⟪g, y - x⟫_ℝ - ⟪g, p⟫_ℝ = ⟪y - (x + p), g⟫_ℝ := by
        rw [← inner_sub_right, h1, real_inner_comm]
      rw [inner_sub_right]
      linarith
    · intro h q hq
      have hq' : ψ (x + q) ≠ ⊤ := (htop_iff q).mp hq
      have hy := h (x + q) hq'
      rw [htoReal p hxp, htoReal q hq']
      simp only [innerₗ_apply_apply] at hy ⊢
      have h1 : x + q - (x + p) = q - p := by abel
      rw [h1, inner_sub_right] at hy
      have h2 : ⟪g, q⟫_ℝ - ⟪g, p⟫_ℝ = ⟪q - p, g⟫_ℝ := by
        rw [← inner_sub_right, real_inner_comm]
      linarith

/-- Characterization of the subdifferential of the quadratic subproblem `Q_H(·; x)`:
`r ∈ ∂Q_H(p; x) ↔ r - ∇f(x) - H p ∈ ∂Ψ(x + p)`. -/
theorem mem_quadApproxSubdiff_iff {grad : E → E} {ψ : E → EReal} {H : E →L[ℝ] E} {m M : ℝ}
    (hψ : IsGammaZero ψ) (hH : MonotoneOperator.IsMetricOperator H m M) {x p r : E} :
    r ∈ quadApproxSubdiff grad ψ H x p ↔
      r - grad x - H p ∈ TauCeti.subdifferential (innerₗ E) ψ (x + p) := by
  rw [quadApproxSubdiff_def]
  have hbot : ∀ q, quadApprox grad ψ H x q ≠ ⊥ := fun q h ↦ by
    rw [quadApprox_def] at h
    exact (EReal.add_eq_bot_iff.mp h).elim (EReal.coe_ne_bot _) (hψ.ne_bot _)
  have htop_iff : ∀ q, quadApprox grad ψ H x q ≠ ⊤ ↔ ψ (x + q) ≠ ⊤ := by
    intro q
    constructor
    · intro h hq; exact h (by rw [quadApprox_def, hq, EReal.coe_add_top])
    · intro h htop
      rw [quadApprox_eq_coe_quadApproxReal hψ h] at htop
      exact EReal.coe_ne_top _ htop
  rcases eq_or_ne (ψ (x + p)) ⊤ with hxp | hxp
  · have hQp : quadApprox grad ψ H x p = ⊤ := by rw [quadApprox_def, hxp, EReal.coe_add_top]
    rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ E) hxp,
      TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ E) hQp]
    simp
  · rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot ((htop_iff p).mpr hxp),
      TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hψ.ne_bot hxp]
    have htoReal : ∀ q, ψ (x + q) ≠ ⊤ →
        (quadApprox grad ψ H x q).toReal = quadApproxReal grad ψ H x q := fun q hq ↦ by
      rw [quadApprox_eq_coe_quadApproxReal hψ hq, EReal.toReal_coe]
    constructor
    · intro h y hy
      set d := y - (x + p)
      have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
          ⟪d, r - grad x - H p⟫_ℝ ≤
            (ψ y).toReal - (ψ (x + p)).toReal + (1 / 2 : ℝ) * t * ⟪d, H d⟫_ℝ := by
        intro t ht0 ht1
        set pt := p + t • d
        have hxpt : x + pt = (1 - t) • (x + p) + t • y := by
          simp only [pt, d, smul_sub, sub_smul, one_smul]
          abel
        have hconv_le := TauCeti.le_coe_of_convex_epigraph hψ.convex_epigraph hxp hy
          (by linarith : 0 ≤ 1 - t) ht0.le (by ring : (1 - t) + t = 1)
        rw [← hxpt] at hconv_le
        have hpt_top : ψ (x + pt) ≠ ⊤ := by
          intro htop
          rw [htop, top_le_iff] at hconv_le
          exact EReal.coe_ne_top _ hconv_le
        have hψ_le : (ψ (x + pt)).toReal ≤ (1 - t) * (ψ (x + p)).toReal + t * (ψ y).toReal := by
          rw [← EReal.coe_toReal hpt_top (hψ.ne_bot _), EReal.coe_le_coe_iff] at hconv_le
          exact hconv_le
        have hq := h pt ((htop_iff pt).mpr hpt_top)
        rw [htoReal p hxp, htoReal pt hpt_top, quadApproxReal_def, quadApproxReal_def] at hq
        simp only [innerₗ_apply_apply] at hq
        have hsub_pt : pt - p = t • d := by simp [pt]
        have hquad := quadSmooth_sub hH (grad x) p (t • d)
        rw [inner_smul_right, map_smul, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real] at hquad
        rw [hsub_pt, inner_smul_left, RCLike.conj_to_real] at hq
        have hinner_diff : ⟪d, r - grad x - H p⟫_ℝ = ⟪d, r⟫_ℝ - ⟪grad x + H p, d⟫_ℝ := by
          rw [inner_sub_right, inner_sub_right, inner_add_left, real_inner_comm (grad x),
            real_inner_comm (H p)]
          ring
        have hscaled : t * ⟪d, r - grad x - H p⟫_ℝ ≤
            t * ((ψ y).toReal - (ψ (x + p)).toReal + (1 / 2 : ℝ) * t * ⟪d, H d⟫_ℝ) := by
          rw [hinner_diff]
          linarith
        exact le_of_mul_le_mul_left hscaled ht0
      simp only [innerₗ_apply_apply]
      by_contra hlt
      push Not at hlt
      set A := ⟪d, r - grad x - H p⟫_ℝ
      set B := (ψ y).toReal - (ψ (x + p)).toReal
      set C := (1 / 2 : ℝ) * ⟪d, H d⟫_ℝ
      have hC : 0 ≤ C := mul_nonneg (by norm_num) (hH.inner_nonneg d)
      have hBA : B < A := by linarith
      set t := min 1 ((A - B) / (2 * (C + 1)))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
      have ht1 : t ≤ 1 := min_le_left _ _
      have ht2 : t ≤ (A - B) / (2 * (C + 1)) := min_le_right _ _
      have hmul : t * (2 * (C + 1)) ≤ A - B := (le_div_iff₀ (by linarith)).mp ht2
      have hbound := hstep t ht0 ht1
      have hbound' : A ≤ B + t * C := by
        simpa [A, B, C, mul_assoc, mul_left_comm, mul_comm] using hbound
      nlinarith
    · intro h q hq
      have hq' : ψ (x + q) ≠ ⊤ := (htop_iff q).mp hq
      rw [htoReal p hxp, htoReal q hq', quadApproxReal_def, quadApproxReal_def]
      simp only [innerₗ_apply_apply]
      have hy := h (x + q) hq'
      simp only [innerₗ_apply_apply] at hy
      have harg : x + q - (x + p) = q - p := by abel
      rw [harg] at hy
      have hquad := quadSmooth_sub hH (grad x) p (q - p)
      rw [add_sub_cancel] at hquad
      have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪q - p, H (q - p)⟫_ℝ :=
        mul_nonneg (by norm_num) (hH.inner_nonneg _)
      have hinner : ⟪q - p, r - grad x - H p⟫_ℝ = ⟪q - p, r⟫_ℝ - ⟪grad x + H p, q - p⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right, inner_add_left, real_inner_comm (grad x),
          real_inner_comm (H p)]
        ring
      linarith

/-- Characterization of `p = quadApproxMinimizer grad ψ H x` via the subdifferential of `ψ`. -/
theorem eq_quadApproxMinimizer_iff [CompleteSpace E] {grad : E → E} {ψ : E → EReal}
    {H : E →L[ℝ] E} {m M : ℝ} (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x p : E} :
    p = quadApproxMinimizer grad ψ H x ↔
      -(grad x + H p) ∈ TauCeti.subdifferential (innerₗ E) ψ (x + p) := by
  have hmono := (isGammaZero_shift_add_inner hψ (grad x) x).isMaximalMonotone_subdifferential
  rw [quadApproxMinimizer_def, hmono.eq_precondResolvent_iff hH zero_lt_one,
    mem_subdifferential_shift_add_inner_iff hψ (grad x) x]
  simp only [div_one, one_smul, zero_sub, map_neg]
  have hEq : -H p - grad x = -(grad x + H p) := by abel
  rw [hEq]

/-- First-order optimality inclusion for `quadApproxMinimizer grad ψ H x`. -/
theorem quadApproxMinimizer_spec [CompleteSpace E] {grad : E → E} {ψ : E → EReal}
    {H : E →L[ℝ] E} {m M : ℝ} (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) (x : E) :
    -(grad x + H (quadApproxMinimizer grad ψ H x)) ∈
      TauCeti.subdifferential (innerₗ E) ψ (x + quadApproxMinimizer grad ψ H x) :=
  (eq_quadApproxMinimizer_iff hψ hH).mp rfl

/-- The exact subproblem minimizer `p*` satisfies `x + p* ∈ dom(Ψ)`. -/
theorem quadApproxMinimizer_ne_top [CompleteSpace E] {grad : E → E} {ψ : E → EReal}
    {H : E →L[ℝ] E} {m M : ℝ} (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) (x : E) :
    ψ (x + quadApproxMinimizer grad ψ H x) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ E) (quadApproxMinimizer_spec hψ hH x)

/-- Strong quadratic growth of `quadApproxReal` around `quadApproxMinimizer`. -/
private lemma quadApproxReal_minimizer_add_half_le [CompleteSpace E] {grad : E → E}
    {ψ : E → EReal} {H : E →L[ℝ] E} {m M : ℝ} (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) (x : E) {p : E} (hp : ψ (x + p) ≠ ⊤) :
    quadApproxReal grad ψ H x (quadApproxMinimizer grad ψ H x) +
      (1 / 2 : ℝ) * ⟪p - quadApproxMinimizer grad ψ H x,
        H (p - quadApproxMinimizer grad ψ H x)⟫_ℝ ≤
    quadApproxReal grad ψ H x p := by
  set pStar := quadApproxMinimizer grad ψ H x
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
    (quadApproxMinimizer_spec (grad := grad) hψ hH x) hp
  simp only [innerₗ_apply_apply] at hsub
  have harg : x + p - (x + pStar) = p - pStar := by abel
  rw [harg, inner_neg_right, real_inner_comm] at hsub
  have hquad := quadSmooth_sub hH (grad x) pStar (p - pStar)
  rw [add_sub_cancel] at hquad
  rw [quadApproxReal_def, quadApproxReal_def]
  linarith

/-- Global optimality of `quadApproxMinimizer grad ψ H x` for `quadApprox grad ψ H x`. -/
theorem quadApproxMinimizer_isMin [CompleteSpace E] {grad : E → E} {ψ : E → EReal}
    {H : E →L[ℝ] E} {m M : ℝ} (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) (x p : E) :
    quadApprox grad ψ H x (quadApproxMinimizer grad ψ H x) ≤ quadApprox grad ψ H x p := by
  rcases eq_or_ne (ψ (x + p)) ⊤ with hp | hp
  · conv_rhs => rw [quadApprox_def, hp, EReal.coe_add_top]
    exact le_top
  · rw [quadApprox_eq_coe_quadApproxReal hψ (quadApproxMinimizer_ne_top hψ hH x),
      quadApprox_eq_coe_quadApproxReal hψ hp, EReal.coe_le_coe_iff]
    have hstrong := quadApproxReal_minimizer_add_half_le (grad := grad) hψ hH x hp
    have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪p - quadApproxMinimizer grad ψ H x,
        H (p - quadApproxMinimizer grad ψ H x)⟫_ℝ :=
      mul_nonneg (by norm_num) (hH.inner_nonneg _)
    linarith

/-- Uniqueness of the minimizer of `quadApprox grad ψ H x`. -/
theorem quadApproxMinimizer_unique [CompleteSpace E] {grad : E → E} {ψ : E → EReal}
    {H : E →L[ℝ] E} {m M : ℝ} (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x p₀ : E}
    (hmin : ∀ p : E, quadApprox grad ψ H x p₀ ≤ quadApprox grad ψ H x p) :
    p₀ = quadApproxMinimizer grad ψ H x := by
  set pStar := quadApproxMinimizer grad ψ H x
  have hle := hmin pStar
  have hpStar_top : ψ (x + pStar) ≠ ⊤ := quadApproxMinimizer_ne_top hψ hH x
  have hp₀_top : ψ (x + p₀) ≠ ⊤ := by
    intro htop
    rw [quadApprox_def, htop, EReal.coe_add_top, top_le_iff,
      quadApprox_eq_coe_quadApproxReal hψ hpStar_top] at hle
    exact EReal.coe_ne_top _ hle
  rw [quadApprox_eq_coe_quadApproxReal hψ hp₀_top,
    quadApprox_eq_coe_quadApproxReal hψ hpStar_top, EReal.coe_le_coe_iff] at hle
  have hstrong := quadApproxReal_minimizer_add_half_le (grad := grad) hψ hH x hp₀_top
  have hinner_le : ⟪p₀ - pStar, H (p₀ - pStar)⟫_ℝ ≤ 0 := by linarith
  have hlow := hH.lower_le (p₀ - pStar)
  have hnorm_sq : ‖p₀ - pStar‖ ^ 2 ≤ 0 := by nlinarith [hH.pos_lower, sq_nonneg ‖p₀ - pStar‖]
  have hnorm : ‖p₀ - pStar‖ = 0 := by nlinarith [norm_nonneg (p₀ - pStar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Upper bound `quadApproxMinVal grad ψ H x ≤ quadApproxReal grad ψ H x p` for `x + p ∈ dom(Ψ)`.
-/
theorem quadApproxMinVal_le [CompleteSpace E] {grad : E → E} {ψ : E → EReal}
    {H : E →L[ℝ] E} {m M : ℝ} (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x p : E} (hp : ψ (x + p) ≠ ⊤) :
    quadApproxMinVal grad ψ H x ≤ quadApproxReal grad ψ H x p := by
  rw [quadApproxMinVal_def]
  have hstrong := quadApproxReal_minimizer_add_half_le (grad := grad) hψ hH x hp
  have hnn : 0 ≤ (1 / 2 : ℝ) * ⟪p - quadApproxMinimizer grad ψ H x,
      H (p - quadApproxMinimizer grad ψ H x)⟫_ℝ :=
    mul_nonneg (by norm_num) (hH.inner_nonneg _)
  linarith

/-- The optimal value `Q_H*(x)` of the quadratic subproblem is nonpositive when `x ∈ dom(Ψ)`. -/
theorem quadApproxMinVal_nonpos [CompleteSpace E] {grad : E → E} {ψ : E → EReal}
    {H : E →L[ℝ] E} {m M : ℝ} (hψ : IsGammaZero ψ)
    (hH : MonotoneOperator.IsMetricOperator H m M) {x : E} (hx : ψ x ≠ ⊤) :
    quadApproxMinVal grad ψ H x ≤ 0 := by
  simpa [quadApproxReal_zero] using
    quadApproxMinVal_le (grad := grad) hψ hH (p := 0) (by simpa using hx)

/-- The unit proximal-gradient step vanishes iff `x` is first-order stationary (`0 ∈ ∂F(x)`). -/
theorem unitProxStep_eq_zero_iff [CompleteSpace E] {grad : E → E} {ψ : E → EReal}
    (hψ : IsGammaZero ψ) (x : E) :
    unitProxStep grad ψ x = 0 ↔ (0 : E) ∈ compositeSubdiff grad ψ x := by
  rw [unitProxStep_def, eq_comm, eq_quadApproxMinimizer_iff hψ MonotoneOperator.isMetricOperator_id,
    zero_mem_compositeSubdiff_iff]
  simp

end QuadraticSubproblem

end Papers.arxiv_2012_02522
