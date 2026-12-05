module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishor D. Kucche, Sagar T. Sutar, "Analysis
   of Nonlinear Fractional Differential Equations Involving Atangana-Baleanu-Caputo Derivative",
   arXiv:2007.09132, https://arxiv.org/abs/2007.09132, DOI:
   https://doi.org/10.1016/j.chaos.2020.110556. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_09132.BieleckiEngine

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Volterra Equivalence and Bielecki Fixed-Point Theory for ABC-FDEs (`arXiv:2007.09132v1`)

Formalizes the Bielecki-weighted contraction uniqueness and existence theory together with
Section 5, Lemma 5.1 (lines 420–425) and Equations (5.1)–(5.2) (lines 428–436 of `main.tex`)
of Kishor D. Kucche and Sagar T. Sutar, *Analysis of Nonlinear Fractional Differential Equations
Involving Atangana--Baleanu--Caputo Derivative*, `arXiv:2007.09132v1`.

## Main declarations

- `Papers.arxiv_2007_09132.IsABVolterraSolutionOn.eqOn_of_lipschitz`,
  `Papers.arxiv_2007_09132.exists_unique_isABVolterraSolutionOn_of_lipschitz`: Bielecki-weighted
  contraction uniqueness and Lipschitz fixed-point existence on $[0, T]$ under the sub-critical
  Lipschitz bound $L_2 < B(\alpha) / (1 - \alpha)$.
- `Papers.arxiv_2007_09132.IsABCFDESolutionOn.isABVolterraSolutionOn`,
  `Papers.arxiv_2007_09132.abVolterra_not_abcFDE_of_inconsistent`,
  `Papers.arxiv_2007_09132.abVolterra_not_abcFDE_of_nonLipschitz`,
  `Papers.arxiv_2007_09132.isABCFDESolutionOn_iff_isABVolterraSolutionOn`,
  `Papers.arxiv_2007_09132.isABCFDESolutionOn_iff_isABVolterraSolutionOn_of_mem_abCylinder`:
  Lemma 5.1 forward implication with initial-value consistency $f(0, \omega_0) = 0$,
  counterexamples to the unrestricted converse when $f(0, \omega_0) \ne 0$ or when $f$ is merely
  continuous, and sharp repaired equivalences under sub-critical Lipschitz regularity.

## Source correspondence

* `main.tex`:
  - Section 5, Lemma 5.1 (lines 420–425) and Equations (5.1)–(5.2) (lines 428–436):
    `Papers.arxiv_2007_09132.IsABVolterraSolutionOn.eqOn_of_lipschitz`,
    `Papers.arxiv_2007_09132.exists_unique_isABVolterraSolutionOn_of_lipschitz`,
    `Papers.arxiv_2007_09132.IsABCFDESolutionOn.isABVolterraSolutionOn`,
    `Papers.arxiv_2007_09132.abVolterra_not_abcFDE_of_inconsistent`,
    `Papers.arxiv_2007_09132.abVolterra_not_abcFDE_of_nonLipschitz`,
    `Papers.arxiv_2007_09132.isABCFDESolutionOn_iff_isABVolterraSolutionOn`,
    `Papers.arxiv_2007_09132.isABCFDESolutionOn_iff_isABVolterraSolutionOn_of_mem_abCylinder`.

## Formalization notes

1. **Statement discrepancies in Lemma 5.1 (lines 420–425,
   `arXiv:2007.09132v1`)**: the paper states unqualified equivalence between the
   Atangana–Baleanu–Caputo initial value problem (1.1)–(1.2) and the Volterra integral equation
   $\omega(\tau) = \omega_0 + \frac{1 - \alpha}{B(\alpha)} f(\tau, \omega(\tau)) +
   \frac{\alpha}{B(\alpha)\Gamma(\alpha)} \int_0^\tau (\tau - \sigma)^{\alpha - 1}
   f(\sigma, \omega(\sigma))\,\mathrm{d}\sigma$:
   - *Initial consistency $f(0, \omega_0) = 0$*: every $H^1(0, T) \cap C([0, T])$ solution of
     (1.1)–(1.2) satisfies the Volterra equation and forces $f(0, \omega_0) = 0$
     (`Papers.arxiv_2007_09132.IsABCFDESolutionOn.isABVolterraSolutionOn`), as noted in
     Remark 4.7 (lines 409–411). When $f(0, \omega_0) \ne 0$, e.g. $f \equiv 1$ and $\omega_0 = 0$,
     the smooth Volterra solution $\omega(\tau) = ({}^{\mathrm{AB}}_0 I_\tau^\alpha 1)(\tau)$ has
     $\omega(0) = (1 - \alpha) / B(\alpha) \ne 0$ and fails (1.1)–(1.2)
     (`Papers.arxiv_2007_09132.abVolterra_not_abcFDE_of_inconsistent`).
   - *Sub-critical Lipschitz regularity for $H^1(0, T)$ membership*: even when $f$ is continuous on
     $[0, T] \times \mathbb{R}$ and $f(0, \omega_0) = 0$, a continuous Volterra solution need not
     belong to $H^1(0, T)$. At $T = 1$, $\alpha = 1 / 2$, $B \equiv 1$, $\omega_0 = 0$, and
     $f(\tau, x) = \max(\tau, 0)^{1 / 4}$, the continuous Volterra solution satisfies
     $\omega(\tau) = \frac{1}{2} \tau^{1 / 4} +
     \frac{\Gamma(5 / 4)}{2\,\Gamma(7 / 4)} \tau^{3 / 4}$ for $\tau > 0$, whose derivative blows
     up faster than $\frac{1}{8} \tau^{-3 / 4}$ as $\tau \to 0^+$ and therefore fails to lie in
     $L^2(0, 1)$ (`Papers.arxiv_2007_09132.abVolterra_not_abcFDE_of_nonLipschitz`). Under
     $f(0, \omega_0) = 0$ and the sub-critical joint Lipschitz bound $|f(\tau_1, x) -
     f(\tau_2, y)| \le L_1 |\tau_1 - \tau_2| + L_2 |x - y|$ with $L_2 < B(\alpha) / (1 - \alpha)$,
     every continuous Volterra solution is Lipschitz on $[0, T]$, restoring full equivalence
     (`Papers.arxiv_2007_09132.isABCFDESolutionOn_iff_isABVolterraSolutionOn`,
     `Papers.arxiv_2007_09132.isABCFDESolutionOn_iff_isABVolterraSolutionOn_of_mem_abCylinder`).
-/

public section

namespace Papers.arxiv_2007_09132

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

/-! ### Part 1: Bielecki Contraction Uniqueness and Existence -/

section BieleckiContraction

/-- Uniqueness of continuous Atangana–Baleanu Volterra solutions on $[0, T]$ under the sub-critical
joint Lipschitz condition $|f(\tau_1, x) - f(\tau_2, y)| \le L_1 |\tau_1 - \tau_2| + L_2 |x - y|$
with $L_2 < B(\alpha) / (1 - \alpha)$. -/
theorem IsABVolterraSolutionOn.eqOn_of_lipschitz
    {B : ℝ → ℝ} {α T L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω₁ ω₂ : ℝ → ℝ}
    (h₁ : IsABVolterraSolutionOn B α T f ω₀ ω₁)
    (h₂ : IsABVolterraSolutionOn B α T f ω₀ ω₂)
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hL₂ : L₂ < B α / (1 - α))
    (hf_lip : ∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, ∀ x y : ℝ,
      |f τ₁ x - f τ₂ y| ≤ L₁ * |τ₁ - τ₂| + L₂ * |x - y|) :
    EqOn ω₁ ω₂ (Icc 0 T) := by
  intro t₀ ht₀
  rw [isABVolterraSolutionOn_iff] at h₁ h₂
  let K₂ : ℝ := max L₂ 0
  have hK₂0 : 0 ≤ K₂ := le_max_right _ _
  obtain ⟨μ, hμ, hq_lt⟩ := exists_bielecki_rate hα0 hα1 hB hK₂0
    (max_lt hL₂ (div_pos hB (sub_pos.mpr hα1)))
  let q : ℝ := ((1 - α) / B α + (α / B α) * μ ^ (-α)) * K₂
  have hq0 : 0 ≤ q := by
    dsimp [q]; have : 0 < 1 - α := sub_pos.mpr hα1
    have := Real.rpow_pos_of_pos hμ (-α); positivity
  let d : C(Icc 0 T, ℝ) :=
    ⟨fun τ ↦ Real.exp (-μ * (τ : ℝ)) * (ω₁ τ - ω₂ τ),
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
        (h₁.1.sub h₂.1).domRestrict⟩
  have hg₁_cont := continuousOn_comp_of_joint_lipschitz hf_lip h₁.1
  have hg₂_cont := continuousOn_comp_of_joint_lipschitz hf_lip h₂.1
  have hd_le : ‖d‖ ≤ q * ‖d‖ := by
    refine (ContinuousMap.norm_le d (mul_nonneg hq0 (norm_nonneg d))).mpr fun τ ↦ ?_
    have hτ : (τ : ℝ) ∈ Icc 0 T := τ.2
    let g₁ : ℝ → ℝ := fun σ ↦ f σ (ω₁ σ)
    let g₂ : ℝ → ℝ := fun σ ↦ f σ (ω₂ σ)
    have hr₁ := (hg₁_cont.mono (Icc_subset_Icc_right hτ.2)).riemannLiouvilleIntegrable hα0
    have hr₂ := (hg₂_cont.mono (Icc_subset_Icc_right hτ.2)).riemannLiouvilleIntegrable hα0
    have hdiff_eq : ω₁ τ - ω₂ τ = atanganaBaleanuIntegral (B α) α 0 (g₁ - g₂) τ := by
      rw [h₁.2 τ hτ, h₂.2 τ hτ, add_sub_add_left_eq_sub, ← atanganaBaleanuIntegral_sub hr₁ hr₂]
    have hg_bd : ∀ σ ∈ Icc 0 T, |(g₁ - g₂) σ| ≤ (K₂ * ‖d‖) * Real.exp (μ * σ) := fun σ hσ ↦ by
      have hd_pt : Real.exp (-μ * σ) * |ω₁ σ - ω₂ σ| ≤ ‖d‖ := by
        simpa only [d, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)] using d.norm_coe_le_norm ⟨σ, hσ⟩
      have hω_pt : |ω₁ σ - ω₂ σ| ≤ ‖d‖ * Real.exp (μ * σ) := by
        calc |ω₁ σ - ω₂ σ|
            = Real.exp (μ * σ) * (Real.exp (-μ * σ) * |ω₁ σ - ω₂ σ|) := by
              rw [← mul_assoc, ← Real.exp_add, show μ * σ + -μ * σ = 0 by ring, Real.exp_zero,
                one_mul]
          _ ≤ Real.exp (μ * σ) * ‖d‖ := mul_le_mul_of_nonneg_left hd_pt (Real.exp_pos _).le
          _ = ‖d‖ * Real.exp (μ * σ) := mul_comm _ _
      calc |f σ (ω₁ σ) - f σ (ω₂ σ)|
          ≤ L₁ * |σ - σ| + L₂ * |ω₁ σ - ω₂ σ| := hf_lip σ hσ σ hσ (ω₁ σ) (ω₂ σ)
        _ ≤ K₂ * |ω₁ σ - ω₂ σ| := by
            rw [sub_self, abs_zero, mul_zero, zero_add]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ (K₂ * ‖d‖) * Real.exp (μ * σ) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hω_pt hK₂0
    have hab_bd := abs_atanganaBaleanuIntegral_le_of_exp_bound hα0 hα1 hB hμ hτ
      (mul_nonneg hK₂0 (norm_nonneg d)) hg_bd
    rw [Real.norm_eq_abs]; dsimp [d]
    rw [hdiff_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-μ * τ) * |atanganaBaleanuIntegral (B α) α 0 (g₁ - g₂) τ|
        ≤ Real.exp (-μ * τ) * (((1 - α) / B α + (α / B α) * μ ^ (-α)) *
            (K₂ * ‖d‖) * Real.exp (μ * τ)) :=
          mul_le_mul_of_nonneg_left hab_bd (Real.exp_pos _).le
      _ = q * ‖d‖ := by
          dsimp [q]
          rw [show (((1 - α) / B α + α / B α * μ ^ (-α)) * (K₂ * ‖d‖) * Real.exp (μ * τ)) =
              Real.exp (μ * τ) * (((1 - α) / B α + α / B α * μ ^ (-α)) * K₂ * ‖d‖) by ring,
            ← mul_assoc, ← Real.exp_add, show -μ * (τ : ℝ) + μ * τ = 0 by ring, Real.exp_zero,
            one_mul]
  have hnorm_zero : ‖d‖ = 0 := by nlinarith [norm_nonneg d]
  have hd_t₀ : |d ⟨t₀, ht₀⟩| ≤ 0 := by
    simpa only [Real.norm_eq_abs, hnorm_zero] using d.norm_coe_le_norm ⟨t₀, ht₀⟩
  have hmul_zero : Real.exp (-μ * t₀) * (ω₁ t₀ - ω₂ t₀) = 0 := abs_nonpos_iff.mp hd_t₀
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_left (Real.exp_pos _).ne')

/-- Bielecki-weighted Banach fixed-point existence, Lipschitz regularity, and uniqueness on
$[0, T]$: when $f(0, \omega_0) = 0$ and $f$ satisfies the sub-critical joint Lipschitz condition
$|f(\tau_1, x) - f(\tau_2, y)| \le L_1 |\tau_1 - \tau_2| + L_2 |x - y|$ with
$L_2 < B(\alpha) / (1 - \alpha)$, there exists a Lipschitz function $\omega$ on $[0, T]$ solving
both `IsABCFDESolutionOn B α T f ω₀ ω` and `IsABVolterraSolutionOn B α T f ω₀ ω`, unique on
$[0, T]$ among all continuous Volterra solutions. -/
theorem exists_unique_isABVolterraSolutionOn_of_lipschitz
    {B : ℝ → ℝ} {α T L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ}
    (hT : 0 ≤ T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hL₂ : L₂ < B α / (1 - α))
    (hf_lip : ∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, ∀ x y : ℝ,
      |f τ₁ x - f τ₂ y| ≤ L₁ * |τ₁ - τ₂| + L₂ * |x - y|)
    (hf0 : f 0 ω₀ = 0) :
    ∃ ω : ℝ → ℝ,
      IsABCFDESolutionOn B α T f ω₀ ω ∧
        IsABVolterraSolutionOn B α T f ω₀ ω ∧
        (∃ K : ℝ≥0, LipschitzOnWith K ω (Icc 0 T)) ∧
        ∀ v : ℝ → ℝ, IsABVolterraSolutionOn B α T f ω₀ v → EqOn v ω (Icc 0 T) := by
  let K₁ : ℝ := max L₁ 0
  let K₂ : ℝ := max L₂ 0
  have hK₁0 : 0 ≤ K₁ := le_max_right _ _
  have hK₂0 : 0 ≤ K₂ := le_max_right _ _
  have hK₂ : K₂ < B α / (1 - α) := max_lt hL₂ (div_pos hB (sub_pos.mpr hα1))
  have hf_K : ∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, ∀ x y : ℝ,
      |f τ₁ x - f τ₂ y| ≤ K₁ * |τ₁ - τ₂| + K₂ * |x - y| := fun τ₁ h₁ τ₂ h₂ x y ↦
    (hf_lip τ₁ h₁ τ₂ h₂ x y).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
  obtain ⟨μ, hμ, hq_lt⟩ := exists_bielecki_rate hα0 hα1 hB hK₂0 hK₂
  let r : ℝ := (1 - α) / B α + (α / B α) * μ ^ (-α)
  have hr_pos : 0 < r := by
    dsimp [r]; have : 0 < 1 - α := sub_pos.mpr hα1
    have := Real.rpow_pos_of_pos hμ (-α); positivity
  let q : ℝ := r * K₂
  have hq0 : 0 ≤ q := mul_nonneg hr_pos.le hK₂0
  let q_nn : ℝ≥0 := ⟨q, hq0⟩
  let unweight : C(Icc 0 T, ℝ) → ℝ → ℝ := fun w σ ↦
    Real.exp (μ * (projIcc 0 T hT σ : ℝ)) * w (projIcc 0 T hT σ)
  have hunw_apply : ∀ (w : C(Icc 0 T, ℝ)) {σ : ℝ} (hσ : σ ∈ Icc 0 T),
      unweight w σ = Real.exp (μ * σ) * w ⟨σ, hσ⟩ := fun w {σ} hσ ↦ by
    dsimp [unweight]; rw [projIcc_of_mem hT hσ]
  have hunw_cont : ∀ w : C(Icc 0 T, ℝ), Continuous (unweight w) := fun w ↦
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_projIcc))).mul
      (w.continuous.comp continuous_projIcc)
  have hg_cont : ∀ w : C(Icc 0 T, ℝ),
      ContinuousOn (fun σ ↦ f σ (unweight w σ)) (Icc 0 T) := fun w ↦
    continuousOn_comp_of_joint_lipschitz hf_K (hunw_cont w).continuousOn
  let stepFun : C(Icc 0 T, ℝ) → ℝ → ℝ := fun w τ ↦
    ω₀ + atanganaBaleanuIntegral (B α) α 0 (fun σ ↦ f σ (unweight w σ)) τ
  have hstep_cont : ∀ w : C(Icc 0 T, ℝ), ContinuousOn (stepFun w) (Icc 0 T) := fun w ↦
    continuousOn_const.add (continuousOn_atanganaBaleanuIntegral hα0 hT (hg_cont w))
  let G : C(Icc 0 T, ℝ) → C(Icc 0 T, ℝ) := fun w ↦
    ⟨fun τ ↦ Real.exp (-μ * (τ : ℝ)) * stepFun w τ,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
        (hstep_cont w).domRestrict⟩
  have hunw_G : ∀ (w : C(Icc 0 T, ℝ)) {τ : ℝ} (hτ : τ ∈ Icc 0 T),
      unweight (G w) τ = stepFun w τ := fun w {τ} hτ ↦ by
    rw [hunw_apply (G w) hτ]; dsimp [G]
    rw [← mul_assoc, ← Real.exp_add, show μ * τ + -μ * τ = 0 by ring, Real.exp_zero, one_mul]
  have hG_lip : LipschitzWith q_nn G := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    change dist (G w₁) (G w₂) ≤ q * dist w₁ w₂
    refine (ContinuousMap.dist_le (mul_nonneg hq0 dist_nonneg)).mpr fun τ ↦ ?_
    have hτ : (τ : ℝ) ∈ Icc 0 T := τ.2
    let g₁ : ℝ → ℝ := fun σ ↦ f σ (unweight w₁ σ)
    let g₂ : ℝ → ℝ := fun σ ↦ f σ (unweight w₂ σ)
    have hr₁ := ((hg_cont w₁).mono (Icc_subset_Icc_right hτ.2)).riemannLiouvilleIntegrable hα0
    have hr₂ := ((hg_cont w₂).mono (Icc_subset_Icc_right hτ.2)).riemannLiouvilleIntegrable hα0
    have hstep_sub : stepFun w₁ τ - stepFun w₂ τ =
        atanganaBaleanuIntegral (B α) α 0 (g₁ - g₂) τ := by
      dsimp [stepFun, g₁, g₂]; rw [add_sub_add_left_eq_sub, ← atanganaBaleanuIntegral_sub hr₁ hr₂]
    have hg_bd : ∀ σ ∈ Icc 0 T, |(g₁ - g₂) σ| ≤ (K₂ * dist w₁ w₂) * Real.exp (μ * σ) :=
      fun σ hσ ↦ by
        have hd_pt : |w₁ ⟨σ, hσ⟩ - w₂ ⟨σ, hσ⟩| ≤ dist w₁ w₂ := by
          simpa only [Real.dist_eq] using
            ContinuousMap.dist_apply_le_dist ⟨σ, hσ⟩ (f := w₁) (g := w₂)
        calc |f σ (unweight w₁ σ) - f σ (unweight w₂ σ)|
            ≤ K₁ * |σ - σ| + K₂ * |unweight w₁ σ - unweight w₂ σ| :=
              hf_K σ hσ σ hσ (unweight w₁ σ) (unweight w₂ σ)
          _ = K₂ * (Real.exp (μ * σ) * |w₁ ⟨σ, hσ⟩ - w₂ ⟨σ, hσ⟩|) := by
              rw [sub_self, abs_zero, mul_zero, zero_add, hunw_apply w₁ hσ, hunw_apply w₂ hσ,
                ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ K₂ * (Real.exp (μ * σ) * dist w₁ w₂) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hd_pt (Real.exp_pos _).le) hK₂0
          _ = (K₂ * dist w₁ w₂) * Real.exp (μ * σ) := by ring
    have hab_bd := abs_atanganaBaleanuIntegral_le_of_exp_bound hα0 hα1 hB hμ hτ
      (mul_nonneg hK₂0 dist_nonneg) hg_bd
    rw [Real.dist_eq]; dsimp [G]
    rw [← mul_sub, hstep_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-μ * τ) * |atanganaBaleanuIntegral (B α) α 0 (g₁ - g₂) τ|
        ≤ Real.exp (-μ * τ) * (r * (K₂ * dist w₁ w₂) * Real.exp (μ * τ)) :=
          mul_le_mul_of_nonneg_left hab_bd (Real.exp_pos _).le
      _ = q * dist w₁ w₂ := by
          dsimp [q]
          rw [show r * (K₂ * dist w₁ w₂) * Real.exp (μ * τ) =
              Real.exp (μ * τ) * (r * K₂ * dist w₁ w₂) by ring,
            ← mul_assoc, ← Real.exp_add, show -μ * (τ : ℝ) + μ * τ = 0 by ring, Real.exp_zero,
            one_mul]
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have : Nonempty (Icc 0 T) := ⟨⟨0, h0_mem⟩⟩
  have hG_contr : ContractingWith q_nn G := ⟨hq_lt, hG_lip⟩
  let w₀ : C(Icc 0 T, ℝ) :=
    ⟨fun τ ↦ Real.exp (-μ * (τ : ℝ)) * ω₀,
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_subtype_val)).mul continuous_const⟩
  let w_star : C(Icc 0 T, ℝ) := ContractingWith.fixedPoint G hG_contr
  have hw_fix : G w_star = w_star := hG_contr.fixedPoint_isFixedPt
  let C_lip : ℝ := r * K₁ / (1 - q)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hC_lip0 : 0 ≤ C_lip := div_nonneg (mul_nonneg hr_pos.le hK₁0) h1q_pos.le
  let P : C(Icc 0 T, ℝ) → Prop := fun w ↦
    unweight w 0 = ω₀ ∧
      ∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, τ₁ ≤ τ₂ →
        |unweight w τ₂ - unweight w τ₁| ≤ C_lip * Real.exp (μ * τ₂) * (τ₂ - τ₁)
  have hP_w₀ : P w₀ := by
    refine ⟨by rw [hunw_apply w₀ h0_mem]; dsimp [w₀]; simp, fun τ₁ h₁ τ₂ h₂ h₁₂ ↦ ?_⟩
    have hu : ∀ {s : ℝ} (hs : s ∈ Icc 0 T), unweight w₀ s = ω₀ := fun {s} hs ↦ by
      rw [hunw_apply w₀ hs]; dsimp [w₀]
      rw [← mul_assoc, ← Real.exp_add, show μ * s + -μ * s = 0 by ring, Real.exp_zero, one_mul]
    rw [hu h₁, hu h₂, sub_self, abs_zero]
    have : 0 ≤ τ₂ - τ₁ := sub_nonneg.mpr h₁₂; positivity
  have hP_step : ∀ w : C(Icc 0 T, ℝ), P w → P (G w) := fun w ⟨hw0, hw_lip⟩ ↦ by
    let g : ℝ → ℝ := fun σ ↦ f σ (unweight w σ)
    have hg0 : g 0 = 0 := by dsimp [g]; rw [hw0, hf0]
    refine ⟨?_, fun τ₁ h₁ τ₂ h₂ h₁₂ ↦ ?_⟩
    · rw [hunw_G w h0_mem]; dsimp [stepFun]
      rw [atanganaBaleanuIntegral_same, show f 0 (unweight w 0) = 0 from hg0, smul_zero, add_zero]
    · let D : ℝ := K₁ + K₂ * C_lip
      have hD0 : 0 ≤ D := by positivity
      have hg_exp_lip : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, s₁ ≤ s₂ →
          |g s₂ - g s₁| ≤ D * Real.exp (μ * s₂) * (s₂ - s₁) := fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ by
        have h1_le_exp : 1 ≤ Real.exp (μ * s₂) := Real.one_le_exp (mul_nonneg hμ.le hs₂.1)
        have hs_nn : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hs₁₂
        calc |f s₂ (unweight w s₂) - f s₁ (unweight w s₁)|
            ≤ K₁ * |s₂ - s₁| + K₂ * |unweight w s₂ - unweight w s₁| := hf_K s₂ hs₂ s₁ hs₁ _ _
          _ = K₁ * (s₂ - s₁) + K₂ * |unweight w s₂ - unweight w s₁| := by rw [abs_of_nonneg hs_nn]
          _ ≤ K₁ * (Real.exp (μ * s₂) * (s₂ - s₁)) +
                K₂ * (C_lip * Real.exp (μ * s₂) * (s₂ - s₁)) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (by nlinarith) hK₁0)
                (mul_le_mul_of_nonneg_left (hw_lip s₁ hs₁ s₂ hs₂ hs₁₂) hK₂0)
          _ = D * Real.exp (μ * s₂) * (s₂ - s₁) := by dsimp [D]; ring
      have hrl_sub := abs_riemannLiouvilleIntegral_sub_le_of_exp_lipschitz
        hα0 hμ hD0 (hg_cont w) hg0 hg_exp_lip h₁ h₂ h₁₂
      have h1α_nn : 0 ≤ (1 - α) / B α := div_nonneg (sub_pos.mpr hα1).le hB.le
      have hαB_nn : 0 ≤ α / B α := div_nonneg hα0.le hB.le
      have hrD : r * D = C_lip := by
        dsimp [D, C_lip]
        rw [mul_add, ← mul_assoc r K₂, show r * K₂ = q from rfl, mul_div_assoc',
          eq_div_iff h1q_pos.ne']
        field_simp [h1q_pos.ne']; ring
      rw [hunw_G w h₁, hunw_G w h₂]; dsimp [stepFun]
      rw [add_sub_add_left_eq_sub, atanganaBaleanuIntegral_def, atanganaBaleanuIntegral_def]
      simp only [smul_eq_mul]
      rw [show (1 - α) / B α * g τ₂ + α / B α * riemannLiouvilleIntegral α 0 g τ₂ -
          ((1 - α) / B α * g τ₁ + α / B α * riemannLiouvilleIntegral α 0 g τ₁) =
          (1 - α) / B α * (g τ₂ - g τ₁) +
            α / B α * (riemannLiouvilleIntegral α 0 g τ₂ - riemannLiouvilleIntegral α 0 g τ₁) by
        ring]
      calc |(1 - α) / B α * (g τ₂ - g τ₁) +
              α / B α * (riemannLiouvilleIntegral α 0 g τ₂ - riemannLiouvilleIntegral α 0 g τ₁)|
          ≤ (1 - α) / B α * |g τ₂ - g τ₁| +
              α / B α * |riemannLiouvilleIntegral α 0 g τ₂ - riemannLiouvilleIntegral α 0 g τ₁| :=
            (abs_add_le _ _).trans_eq (by
              rw [abs_mul, abs_mul, abs_of_nonneg h1α_nn, abs_of_nonneg hαB_nn])
        _ ≤ (1 - α) / B α * (D * Real.exp (μ * τ₂) * (τ₂ - τ₁)) +
              α / B α * (μ ^ (-α) * D * Real.exp (μ * τ₂) * (τ₂ - τ₁)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hg_exp_lip τ₁ h₁ τ₂ h₂ h₁₂) h1α_nn)
              (mul_le_mul_of_nonneg_left hrl_sub hαB_nn)
        _ = C_lip * Real.exp (μ * τ₂) * (τ₂ - τ₁) := by rw [← hrD]; dsimp [r]; ring
  have hP_iter : ∀ n : ℕ, P (G^[n] w₀) := by
    intro n; induction n with
    | zero => exact hP_w₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hP_step _ ih
  have htend : Tendsto (fun n ↦ G^[n] w₀) atTop (𝓝 w_star) :=
    hG_contr.tendsto_iterate_fixedPoint w₀
  have htend_unw : ∀ {τ : ℝ} (hτ : τ ∈ Icc 0 T),
      Tendsto (fun n ↦ unweight (G^[n] w₀) τ) atTop (𝓝 (unweight w_star τ)) := fun {τ} hτ ↦ by
    simp_rw [hunw_apply _ hτ]
    have htend_pt : Tendsto (fun n ↦ (G^[n] w₀) ⟨τ, hτ⟩) atTop (𝓝 (w_star ⟨τ, hτ⟩)) := by
      rw [Metric.tendsto_atTop] at htend ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := htend ε hε
      exact ⟨N, fun n hn ↦ (ContinuousMap.dist_apply_le_dist ⟨τ, hτ⟩).trans_lt (hN n hn)⟩
    exact htend_pt.const_mul (Real.exp (μ * τ))
  have hP_star : P w_star := by
    refine ⟨?_, fun τ₁ h₁ τ₂ h₂ h₁₂ ↦ ?_⟩
    · exact tendsto_nhds_unique (htend_unw h0_mem)
        (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ (hP_iter n).1.symm))
    · have htend_abs : Tendsto
          (fun n ↦ |unweight (G^[n] w₀) τ₂ - unweight (G^[n] w₀) τ₁|) atTop
          (𝓝 |unweight w_star τ₂ - unweight w_star τ₁|) :=
        continuous_abs.continuousAt.tendsto.comp ((htend_unw h₂).sub (htend_unw h₁))
      exact le_of_tendsto htend_abs
        (Filter.Eventually.of_forall fun n ↦ (hP_iter n).2 τ₁ h₁ τ₂ h₂ h₁₂)
  let ω : ℝ → ℝ := unweight w_star
  have hω_volt : IsABVolterraSolutionOn B α T f ω₀ ω := by
    rw [isABVolterraSolutionOn_iff]
    refine ⟨(hunw_cont w_star).continuousOn, fun τ hτ ↦ ?_⟩
    have h1 := hunw_G w_star hτ; rwa [hw_fix] at h1
  let K_ω_real : ℝ := C_lip * Real.exp (μ * T)
  have hK_ω0 : 0 ≤ K_ω_real := mul_nonneg hC_lip0 (Real.exp_pos _).le
  have hω_lip : LipschitzOnWith (Real.toNNReal K_ω_real) ω (Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ hK_ω0, Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm (ω x) (ω y)]
      have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hμ.le)
      exact (hP_star.2 x hx y hy hxy).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le hC_lip0) (sub_nonneg.mpr hxy))
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hμ.le)
      exact (hP_star.2 y hy x hx hyx).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le hC_lip0) (sub_nonneg.mpr hyx))
  let g_star : ℝ → ℝ := fun σ ↦ f σ (ω σ)
  have hg_star_lip : LipschitzOnWith (Real.toNNReal (K₁ + K₂ * K_ω_real)) g_star (Icc 0 T) := by
    have hK_g0 : 0 ≤ K₁ + K₂ * K_ω_real := by positivity
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ hK_g0, Real.dist_eq, Real.dist_eq]
    have hd_ω : |ω x - ω y| ≤ K_ω_real * |x - y| := by
      simpa only [Real.coe_toNNReal _ hK_ω0, Real.dist_eq] using hω_lip.dist_le_mul x hx y hy
    linarith [hf_K x hx y hy (ω x) (ω y), mul_le_mul_of_nonneg_left hd_ω hK₂0]
  have hg_star_ac : AbsolutelyContinuousOnInterval g_star 0 T := by
    have hg_u : LipschitzOnWith (Real.toNNReal (K₁ + K₂ * K_ω_real)) g_star (uIcc 0 T) := by
      rwa [uIcc_of_le hT]
    exact hg_u.absolutelyContinuousOnInterval
  have hg_star_0 : g_star 0 = 0 := by dsimp [g_star, ω]; rw [hP_star.1, hf0]
  have hω_fde : IsABCFDESolutionOn B α T f ω₀ ω := by
    rw [isABCFDESolutionOn_iff]
    refine ⟨memSobolevH1Icc_of_lipschitzOnWith hω_lip hT, fun τ hτ ↦ ?_, hP_star.1⟩
    have heq : EqOn ω (fun t ↦ ω₀ + atanganaBaleanuIntegral (B α) α 0 g_star t) (Icc 0 T) :=
      fun t ht ↦ (isABVolterraSolutionOn_iff.mp hω_volt).2 t ht
    rw [atanganaBaleanuCaputoDeriv_congr_Icc heq hτ]
    exact atanganaBaleanuCaputoDeriv_atanganaBaleanuIntegral hα0 hα1 hB.ne' hT hg_star_ac
      hg_star_0 ω₀ hτ
  exact ⟨ω, hω_fde, hω_volt, ⟨Real.toNNReal K_ω_real, hω_lip⟩, fun v hv ↦
    hv.eqOn_of_lipschitz hω_volt hα0 hα1 hB hL₂ hf_lip⟩

end BieleckiContraction

/-! ### Part 2: Lemma 5.1 — Forward Implication, Counterexamples, and Repaired Equivalences -/

section Lemma51

/-- Forward direction of Lemma 5.1 together with Remark 4.7 initial-value
consistency: every $H^1(0, T) \cap C([0, T])$ solution of the Atangana–Baleanu–Caputo initial value
problem on $[0, T]$ ($T \ge 0$, $0 < \alpha < 1$, $B(\alpha) > 0$) solves the Volterra fractional
integral equation and satisfies $f(0, \omega_0) = 0$. -/
theorem IsABCFDESolutionOn.isABVolterraSolutionOn
    {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω : ℝ → ℝ}
    (h : IsABCFDESolutionOn B α T f ω₀ ω)
    (hT : 0 ≤ T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    IsABVolterraSolutionOn B α T f ω₀ ω ∧ f 0 ω₀ = 0 := by
  obtain ⟨hω, hderiv, h0⟩ := isABCFDESolutionOn_iff.mp h
  have hf0 : f 0 ω₀ = 0 := by
    rw [← h0, ← hderiv 0 ⟨le_rfl, hT⟩, atanganaBaleanuCaputoDeriv_same]
  refine ⟨isABVolterraSolutionOn_iff.mpr ⟨hω.continuousOn, fun τ hτ ↦ ?_⟩, hf0⟩
  have hinv := atanganaBaleanuIntegral_atanganaBaleanuCaputoDeriv_zero hα0 hα1 hB.ne' hω hτ
  rw [atanganaBaleanuIntegral_congr_Icc (B := B α) (α := α) hderiv hτ, h0] at hinv
  linarith

/-- First counterexample to the unrestricted converse of Lemma 5.1 (`f 0 ω₀ ≠ 0`): for $T > 0$,
$0 < \alpha < 1$, and $B(\alpha) > 0$, the constant smooth right-hand side $f \equiv 1$ with
$\omega_0 = 0$ admits the continuous Volterra solution
$\omega(\tau) = ({}^{\mathrm{AB}}_0 I_\tau^\alpha 1)(\tau)$ satisfying
$\omega(0) = (1 - \alpha) / B(\alpha)$ and $\omega(T) > \omega(0)$, yet $\omega$ is not an
`IsABCFDESolutionOn B α T f 0 ω`. -/
theorem abVolterra_not_abcFDE_of_inconsistent
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ω : ℝ → ℝ := fun τ ↦ atanganaBaleanuIntegral (B α) α 0 (fun _ ↦ (1 : ℝ)) τ
    ContDiffOn ℝ 1 (Function.uncurry f) (Icc 0 T ×ˢ univ) ∧
      IsABVolterraSolutionOn B α T f 0 ω ∧
      ω 0 = (1 - α) / B α ∧
      ω 0 < ω T ∧
      ¬ IsABCFDESolutionOn B α T f 0 ω := by
  dsimp only
  have hvolt : IsABVolterraSolutionOn B α T (fun _ _ ↦ 1) 0
      (fun τ ↦ atanganaBaleanuIntegral (B α) α 0 (fun _ ↦ (1 : ℝ)) τ) :=
    isABVolterraSolutionOn_iff.mpr
      ⟨continuousOn_atanganaBaleanuIntegral hα0 hT.le continuousOn_const,
        fun _ _ ↦ (zero_add _).symm⟩
  have hω0 : atanganaBaleanuIntegral (B α) α 0 (fun _ ↦ (1 : ℝ)) 0 = (1 - α) / B α := by
    rw [atanganaBaleanuIntegral_same, smul_eq_mul, mul_one]
  have hωT : atanganaBaleanuIntegral (B α) α 0 (fun _ ↦ (1 : ℝ)) 0 <
      atanganaBaleanuIntegral (B α) α 0 (fun _ ↦ (1 : ℝ)) T := by
    rw [hω0, atanganaBaleanuIntegral_def, riemannLiouvilleIntegral_const hα0 hT.le 1]
    simp only [smul_eq_mul, mul_one, sub_zero]
    have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    linarith [mul_pos (div_pos hα0 hB) (div_pos (Real.rpow_pos_of_pos hT α) hG1)]
  refine ⟨contDiffOn_const, hvolt, hω0, hωT, fun hsol ↦ ?_⟩
  have h0_eq := (isABCFDESolutionOn_iff.mp hsol).2.2
  rw [hω0] at h0_eq
  exact (div_pos (sub_pos.mpr hα1) hB).ne' h0_eq

/-- Second counterexample to the unrestricted converse of Lemma 5.1 (`f 0 ω₀ = 0`, `f` continuous
but non-Lipschitz): at $T = 1$, $\alpha = 1 / 2$, $B \equiv 1$, $\omega_0 = 0$, and
$f(\tau, x) = \max(\tau, 0)^{1 / 4}$, $f$ is globally continuous with $f(0, 0) = 0$ and
$\omega(\tau) = ({}^{\mathrm{AB}}_0 I_\tau^{1 / 2} (\sigma \mapsto \max(\sigma, 0)^{1 / 4}))(\tau)$
solves `IsABVolterraSolutionOn B (1 / 2) 1 f 0 ω` with $\omega(0) = 0$, yet
$\omega \notin H^1(0, 1) \cap C([0, 1])$ (`¬ MemSobolevH1Icc 0 1 ω`) and therefore fails
`IsABCFDESolutionOn B (1 / 2) 1 f 0 ω`. -/
theorem abVolterra_not_abcFDE_of_nonLipschitz :
    let B : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ → ℝ := fun τ _ ↦ (max τ 0) ^ (1 / 4 : ℝ)
    let ω : ℝ → ℝ :=
      fun τ ↦ atanganaBaleanuIntegral 1 (1 / 2) 0 (fun σ ↦ (max σ 0) ^ (1 / 4 : ℝ)) τ
    IsABNormalization B ∧
      Continuous (Function.uncurry f) ∧
      f 0 0 = 0 ∧
      IsABVolterraSolutionOn B (1 / 2) 1 f 0 ω ∧
      ω 0 = 0 ∧
      ¬ MemSobolevH1Icc 0 1 ω ∧
      ¬ IsABCFDESolutionOn B (1 / 2) 1 f 0 ω := by
  dsimp only
  let g : ℝ → ℝ := fun σ ↦ (max σ 0) ^ (1 / 4 : ℝ)
  let ω : ℝ → ℝ := fun τ ↦ atanganaBaleanuIntegral 1 (1 / 2) 0 g τ
  have hf_cont : Continuous (Function.uncurry fun (τ : ℝ) (_ : ℝ) ↦ (max τ 0) ^ (1 / 4 : ℝ)) :=
    (continuous_fst.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)
  have hg_cont : Continuous g :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)
  have hf00 : (max (0 : ℝ) 0) ^ (1 / 4 : ℝ) = 0 := by
    rw [max_self, Real.zero_rpow (by norm_num)]
  have hvolt : IsABVolterraSolutionOn (fun _ ↦ 1) (1 / 2) 1 (fun τ _ ↦ g τ) 0 ω :=
    isABVolterraSolutionOn_iff.mpr
      ⟨continuousOn_atanganaBaleanuIntegral (by norm_num) zero_le_one hg_cont.continuousOn,
        fun _ _ ↦ (zero_add _).symm⟩
  have hω0 : ω 0 = 0 := by
    dsimp [ω, g]; rw [atanganaBaleanuIntegral_same, hf00, smul_zero]
  have hnot_H1 : ¬ MemSobolevH1Icc 0 1 ω := by
    intro hH1
    let c₀ : ℝ := (1 / 2) * (Real.Gamma (1 / 4 + 1) / Real.Gamma (1 / 2 + 1 / 4 + 1))
    have hc₀_pos : 0 < c₀ := by
      dsimp [c₀]
      have hG1 : 0 < Real.Gamma (1 / 4 + 1) := Real.Gamma_pos_of_pos (by norm_num)
      have hG2 : 0 < Real.Gamma (1 / 2 + 1 / 4 + 1) := Real.Gamma_pos_of_pos (by norm_num)
      positivity
    let φ : ℝ → ℝ := fun τ ↦ (1 / 2) * τ ^ (1 / 4 : ℝ) + c₀ * τ ^ (3 / 4 : ℝ)
    have hω_eq_φ : EqOn ω φ (Ioi 0) := fun τ (hτ : 0 < τ) ↦ by
      dsimp [ω, φ, c₀]; rw [atanganaBaleanuIntegral_def]
      have hg_pos : g τ = τ ^ (1 / 4 : ℝ) := by dsimp [g]; rw [max_eq_left hτ.le]
      have hrl_congr : riemannLiouvilleIntegral (1 / 2) 0 g τ =
          riemannLiouvilleIntegral (1 / 2) 0 (fun σ ↦ (σ - 0) ^ (1 / 4 : ℝ)) τ :=
        riemannLiouvilleIntegral_congr fun σ hσ ↦ by
          dsimp [g]; rw [max_eq_left hσ.1.le, sub_zero]
      rw [hg_pos, hrl_congr,
        riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) hτ,
        sub_zero, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
      simp only [smul_eq_mul]; ring
    have hderiv_ge : ∀ τ ∈ Ioo (0 : ℝ) 1, (1 / 8) * τ ^ (-3 / 4 : ℝ) ≤ deriv ω τ :=
      fun τ hτ ↦ by
        have hev : ω =ᶠ[𝓝 τ] φ :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, Ioi_mem_nhds hτ.1, hω_eq_φ⟩
        have hd_φ : HasDerivAt φ
            ((1 / 2) * ((1 / 4 : ℝ) * τ ^ ((1 / 4 : ℝ) - 1)) +
              c₀ * ((3 / 4 : ℝ) * τ ^ ((3 / 4 : ℝ) - 1))) τ :=
          ((Real.hasDerivAt_rpow_const (Or.inl hτ.1.ne')).const_mul (1 / 2)).add
            ((Real.hasDerivAt_rpow_const (Or.inl hτ.1.ne')).const_mul c₀)
        rw [hev.deriv_eq, hd_φ.deriv, show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num]
        have hpos2 : 0 ≤ c₀ * ((3 / 4 : ℝ) * τ ^ ((3 / 4 : ℝ) - 1)) :=
          mul_nonneg hc₀_pos.le (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hτ.1 _).le)
        linarith
    have hd_l2 := hH1.memLp_deriv
    have hd_sq : IntegrableOn (fun τ ↦ (deriv ω τ) ^ 2) (Ioo 0 1) :=
      (memLp_two_iff_integrable_sq hd_l2.aestronglyMeasurable).mp hd_l2
    have hinv_int : IntegrableOn (fun τ : ℝ ↦ (1 / 64) * τ⁻¹) (Ioo 0 1) := by
      refine hd_sq.mono' ((measurable_id.inv.const_mul (1 / 64)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hlow := hderiv_ge τ hτ
      have hlow_nn : 0 ≤ (1 / 8) * τ ^ (-3 / 4 : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hτ.1 _).le
      have hsq_le : ((1 / 8) * τ ^ (-3 / 4 : ℝ)) ^ 2 ≤ (deriv ω τ) ^ 2 :=
        pow_le_pow_left₀ hlow_nn hlow 2
      have hsq_eq : ((1 / 8) * τ ^ (-3 / 4 : ℝ)) ^ 2 = (1 / 64) * τ ^ (-3 / 2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_two (τ ^ (-3 / 4 : ℝ)), ← Real.rpow_mul hτ.1.le]; norm_num
      have hrpow_ge : τ⁻¹ ≤ τ ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one τ]
        exact Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ.2.le (by norm_num)
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (inv_pos.mpr hτ.1))]
      linarith [mul_le_mul_of_nonneg_left hrpow_ge (by norm_num : (0 : ℝ) ≤ 1 / 64)]
    have hinv_pure : IntegrableOn (fun τ : ℝ ↦ τ⁻¹) (Ioo 0 1) :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (1 / 64 : ℝ) ≠ 0)) _).mp
        hinv_int
    have hI : IntervalIntegrable (fun τ : ℝ ↦ τ⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hinv_pure
    rw [intervalIntegrable_inv_iff] at hI
    rcases hI with h01 | hmem
    · norm_num at h01
    · exact hmem (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  exact ⟨isABNormalization_const_one, hf_cont, hf00, hvolt, hω0, hnot_H1,
    fun hsol ↦ hnot_H1 (isABCFDESolutionOn_iff.mp hsol).1⟩

/-- Sharp repaired Lemma 5.1 (global-in-state formulation): when $T \ge 0$,
$0 < \alpha < 1$, $B(\alpha) > 0$, $f(0, \omega_0) = 0$, and $f$ satisfies the sub-critical joint
Lipschitz bound $|f(\tau_1, x) - f(\tau_2, y)| \le L_1 |\tau_1 - \tau_2| + L_2 |x - y|$ on
$[0, T] \times \mathbb{R}$ with $L_2 < B(\alpha) / (1 - \alpha)$, $\omega$ solves the
Atangana–Baleanu–Caputo initial value problem on $[0, T]$ if and only if $\omega$ is a continuous
solution of the Atangana–Baleanu Volterra integral equation on $[0, T]$. -/
theorem isABCFDESolutionOn_iff_isABVolterraSolutionOn
    {B : ℝ → ℝ} {α T L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω : ℝ → ℝ}
    (hT : 0 ≤ T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hL₂ : L₂ < B α / (1 - α))
    (hf_lip : ∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, ∀ x y : ℝ,
      |f τ₁ x - f τ₂ y| ≤ L₁ * |τ₁ - τ₂| + L₂ * |x - y|)
    (hf0 : f 0 ω₀ = 0) :
    IsABCFDESolutionOn B α T f ω₀ ω ↔ IsABVolterraSolutionOn B α T f ω₀ ω := by
  refine ⟨fun h ↦ (h.isABVolterraSolutionOn hT hα0 hα1 hB).1, fun hv ↦ ?_⟩
  obtain ⟨u, hu_fde, -, -, hu_uniq⟩ :=
    exists_unique_isABVolterraSolutionOn_of_lipschitz hT hα0 hα1 hB hL₂ hf_lip hf0
  exact hu_fde.congr hT (hu_uniq ω hv).symm

/-- Cylinder-localized repaired Lemma 5.1: for any function $\omega$ staying
in the cylinder $|\omega(\tau) - \omega_0| \le b$ on $[0, T]$, if $f(0, \omega_0) = 0$ and $f$ is
sub-critically Lipschitz on `abCylinder T ω₀ b` with $L_2 < B(\alpha) / (1 - \alpha)$, then
`IsABCFDESolutionOn B α T f ω₀ ω ↔ IsABVolterraSolutionOn B α T f ω₀ ω`. -/
theorem isABCFDESolutionOn_iff_isABVolterraSolutionOn_of_mem_abCylinder
    {B : ℝ → ℝ} {α T b L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω : ℝ → ℝ}
    (hT : 0 ≤ T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hcyl : ∀ τ ∈ Icc 0 T, |ω τ - ω₀| ≤ b)
    (hL₂ : L₂ < B α / (1 - α))
    (hf_lip : ∀ p ∈ abCylinder T ω₀ b, ∀ q ∈ abCylinder T ω₀ b,
      |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|)
    (hf0 : f 0 ω₀ = 0) :
    IsABCFDESolutionOn B α T f ω₀ ω ↔ IsABVolterraSolutionOn B α T f ω₀ ω := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hcyl 0 ⟨le_rfl, hT⟩)
  let fExt : ℝ → ℝ → ℝ := fun τ x ↦ f τ (abClamp ω₀ b x)
  have hfExt0 : fExt 0 ω₀ = 0 := by
    dsimp [fExt]; rw [abClamp_eq_of_abs_sub_le (by simp [hb]), hf0]
  have hfExt_eq : ∀ τ ∈ Icc 0 T, fExt τ (ω τ) = f τ (ω τ) := fun τ hτ ↦ by
    dsimp [fExt]; rw [abClamp_eq_of_abs_sub_le (hcyl τ hτ)]
  have hfde_iff : IsABCFDESolutionOn B α T f ω₀ ω ↔ IsABCFDESolutionOn B α T fExt ω₀ ω := by
    simp only [isABCFDESolutionOn_iff]
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
      forall₂_congr fun τ hτ ↦ by rw [hfExt_eq τ hτ]
  have hvolt_iff :
      IsABVolterraSolutionOn B α T f ω₀ ω ↔ IsABVolterraSolutionOn B α T fExt ω₀ ω := by
    simp only [isABVolterraSolutionOn_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun τ hτ ↦ ?_
    rw [atanganaBaleanuIntegral_congr_Icc (B := B α) (α := α)
      (f := fun σ ↦ f σ (ω σ)) (g := fun σ ↦ fExt σ (ω σ))
      (fun σ hσ ↦ (hfExt_eq σ hσ).symm) hτ]
  rw [hfde_iff, hvolt_iff]
  exact isABCFDESolutionOn_iff_isABVolterraSolutionOn hT hα0 hα1 hB
    (max_lt hL₂ (div_pos hB (sub_pos.mpr hα1)))
    (fun τ₁ h₁ τ₂ h₂ x y ↦ abClamp_lipschitz_ext le_rfl hb hf_lip h₁ h₂ x y) hfExt0

end Lemma51

end Papers.arxiv_2007_09132
