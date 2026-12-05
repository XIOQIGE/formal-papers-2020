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

public import Papers.arxiv_2007_09132.VolterraEquivalence

/-!
# Local Existence and Equicontinuity for Atangana–Baleanu–Caputo FDEs (`arXiv:2007.09132v1`)

Formalizes Section 5 (Theorem 5.2 and Theorem 5.3; lines 438–548 of
`main.tex`) of Kishor D. Kucche and Sagar T. Sutar, *Analysis of
Nonlinear Fractional Differential Equations Involving Atangana--Baleanu--Caputo Derivative*,
`arXiv:2007.09132v1`, building on the Volterra equivalence and Bielecki contraction machinery of
`Papers.arxiv_2007_09132.VolterraEquivalence` (Theorem 5.4 on extremal solutions is formalized in
`Papers.arxiv_2007_09132.ExtremalSolutions`).

## Main declarations

- `Papers.arxiv_2007_09132.abVolterra_sub_le`,
  `Papers.arxiv_2007_09132.IsABCFDESolutionOn.abs_sub_le`,
  `Papers.arxiv_2007_09132.equicontinuous_abVolterraSolution_family`,
  `Papers.arxiv_2007_09132.equicontinuous_abCFDESolution_family`: Theorem 5.2 quantitative
  fractional Hölder-Lipschitz increment bound and compact-interval equicontinuity for
  cylinder-bounded solution families.
- `Papers.arxiv_2007_09132.not_exists_abCFDESolutionOn_of_inconsistent`,
  `Papers.arxiv_2007_09132.exists_local_abCFDESolutionOn`,
  `Papers.arxiv_2007_09132.IsABCFDESolutionOn.eqOn_of_mem_abCylinder`,
  `Papers.arxiv_2007_09132.exists_abCFDESolutionOn_of_bounded_lipschitz`,
  `Papers.arxiv_2007_09132.exists_local_abCFDESolutionOn_witness`: Theorem 5.3 counterexample
  without $f(0, \omega_0) = 0$, sharp repaired local cylinder existence (and uniqueness),
  full-interval corollary for globally bounded nonlinearities, and non-constant trigonometric
  witness.

## Source correspondence

* `main.tex`:
  - Section 5, Theorem 5.2 (lines 438–470):
    `Papers.arxiv_2007_09132.abVolterra_sub_le`,
    `Papers.arxiv_2007_09132.IsABCFDESolutionOn.abs_sub_le`,
    `Papers.arxiv_2007_09132.equicontinuous_abVolterraSolution_family`,
    `Papers.arxiv_2007_09132.equicontinuous_abCFDESolution_family`.
  - Section 5, Theorem 5.3 (lines 473–548):
    `Papers.arxiv_2007_09132.not_exists_abCFDESolutionOn_of_inconsistent`,
    `Papers.arxiv_2007_09132.exists_local_abCFDESolutionOn`,
    `Papers.arxiv_2007_09132.IsABCFDESolutionOn.eqOn_of_mem_abCylinder`,
    `Papers.arxiv_2007_09132.exists_abCFDESolutionOn_of_bounded_lipschitz`,
    `Papers.arxiv_2007_09132.exists_local_abCFDESolutionOn_witness`.

## Formalization notes

1. **Formalization and proof notes on Theorem 5.2 (lines 438–470,
   `arXiv:2007.09132v1`)**:
   - The proof bounds $|f(\sigma, \omega_\epsilon(\sigma))| \le M$ from $|f| \le M$ on $R_0$
     (lines 454–455), which requires each trajectory $\omega_\epsilon$ in the family to stay inside
     $R_0$ (`∀ τ ∈ Icc 0 T, |ω i τ - ω₀| ≤ b`), as holds in Theorems 5.3 and 5.4.
   - Line 461 writes $(\tau_2 - \tau_1)^\alpha \le \tau_2 - \tau_1$ for $0 < \alpha < 1$, which
     reverses for $0 < \tau_2 - \tau_1 < 1$; nevertheless, the preceding quantitative estimate on
     line 459 (`Papers.arxiv_2007_09132.abVolterra_sub_le`,
     `Papers.arxiv_2007_09132.IsABCFDESolutionOn.abs_sub_le`) holds unconditionally on
     $0 \le \tau_1 \le \tau_2 \le T$ and directly yields equicontinuity on $[0, T]$
     (`Papers.arxiv_2007_09132.equicontinuous_abCFDESolution_family`) via its $\alpha$-Hölder
     modulus.
2. **Statement discrepancy in Theorem 5.3 (lines 473–475,
   `arXiv:2007.09132v1`)**: Theorem 5.3 omits the initial consistency condition $f(0, \omega_0) = 0$
   from its statement (while invoking consistency inside the proof at Eq. (5.6), line 497). For the
   smooth linear nonlinearity $f(\tau, x) = \frac{1}{2} + \frac{\tau + x}{10}$ with $T = 1$,
   $\alpha = 1 / 2$, $B \equiv 1$, $\omega_0 = 0$, $b = 2$, $M = 1$, and $L_1 = L_2 = 1 / 10$, all
   stated hypotheses of Theorem 5.3 hold, yet no solution exists on $[0, \beta]$ because
   $f(0, 0) = 1 / 2 \ne 0$
   (`Papers.arxiv_2007_09132.not_exists_abCFDESolutionOn_of_inconsistent`). Including
   $f(0, \omega_0) = 0$ (with $M > 0$ so $\beta$ is well-defined and positive) yields a local
   solution in $H^1(0, \beta) \cap C([0, \beta])$ remaining in $R_0$
   (`Papers.arxiv_2007_09132.exists_local_abCFDESolutionOn`).
-/

public section

namespace Papers.arxiv_2007_09132

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

/-! ### Part 1: Theorem 5.2 — Quantitative Hölder-Lipschitz Bound and Family Equicontinuity -/

section Theorem52

/-- Quantitative fractional Hölder-Lipschitz increment estimate (line 459 of Theorem 5.2) for any
continuous Atangana–Baleanu Volterra solution remaining inside
`abCylinder T ω₀ b`: for $0 \le \tau_1 \le \tau_2 \le T$,
$|\omega(\tau_1) - \omega(\tau_2)| \le \bigl(1 - \frac{(1 - \alpha) L_2}{B(\alpha)}\bigr)^{-1}
\Bigl(\frac{(1 - \alpha) L_1}{B(\alpha)}(\tau_2 - \tau_1) +
\frac{M}{B(\alpha)\Gamma(\alpha)}\bigl(2(\tau_2 - \tau_1)^\alpha + \tau_1^\alpha -
\tau_2^\alpha\bigr)\Bigr)$. -/
theorem abVolterra_sub_le
    {B : ℝ → ℝ} {α T ω_init ω₀ b M L₁ L₂ τ₁ τ₂ : ℝ} {f : ℝ → ℝ → ℝ} {ω : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hL₂ : L₂ < B α / (1 - α))
    (hω : IsABVolterraSolutionOn B α T f ω_init ω)
    (hcyl : ∀ τ ∈ Icc 0 T, |ω τ - ω₀| ≤ b)
    (hf_bdd : ∀ p ∈ abCylinder T ω₀ b, |f p.1 p.2| ≤ M)
    (hf_lip : ∀ p ∈ abCylinder T ω₀ b, ∀ q ∈ abCylinder T ω₀ b,
      |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|)
    (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ T) :
    |ω τ₁ - ω τ₂| ≤ (1 - (1 - α) * L₂ / B α)⁻¹ *
      ((1 - α) * L₁ / B α * (τ₂ - τ₁) +
        M / (B α * Real.Gamma α) * (2 * (τ₂ - τ₁) ^ α + τ₁ ^ α - τ₂ ^ α)) := by
  obtain ⟨hω_cont, hω_eq⟩ := isABVolterraSolutionOn_iff.mp hω
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hdenom : 0 < 1 - (1 - α) * L₂ / B α := by
    linarith [(div_lt_one hB).mpr (by linarith [(lt_div_iff₀ h1α).mp hL₂] : (1 - α) * L₂ < B α)]
  have hτ₁_mem : τ₁ ∈ Icc 0 T := ⟨hτ₁, hτ₁₂.trans hτ₂⟩
  have hτ₂_mem : τ₂ ∈ Icc 0 T := ⟨hτ₁.trans hτ₁₂, hτ₂⟩
  let g : ℝ → ℝ := fun σ ↦ f σ (ω σ)
  have hg_cyl : ∀ σ ∈ Icc 0 T, (σ, ω σ) ∈ abCylinder T ω₀ b := fun σ hσ ↦
    mem_abCylinder_iff.mpr ⟨hσ, hcyl σ hσ⟩
  have hg_bdd : ∀ σ ∈ Icc 0 T, |g σ| ≤ M := fun σ hσ ↦ hf_bdd (σ, ω σ) (hg_cyl σ hσ)
  have hb : 0 ≤ b := (abs_nonneg _).trans (hcyl τ₁ hτ₁_mem)
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    refine (continuousOn_comp_of_joint_lipschitz
      (f := fun τ x ↦ f τ (abClamp ω₀ b x))
      (fun s₁ hs₁ s₂ hs₂ x y ↦ abClamp_lipschitz_ext le_rfl hb hf_lip hs₁ hs₂ x y)
      hω_cont).congr fun σ hσ ↦ ?_
    dsimp [g]; rw [abClamp_eq_of_abs_sub_le (hcyl σ hσ)]
  have hp : ∀ z : ℝ, IntervalIntegrable (fun σ : ℝ ↦ (z - σ) ^ (α - 1)) volume 0 z := fun z ↦ by
    simpa [sub_self] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := z) (r := α - 1)
        (by linarith)).comp_sub_left z).symm
  have hrl_int : ∀ {z : ℝ}, z ∈ Icc 0 T → riemannLiouvilleIntegral α 0 g z =
      (Real.Gamma α)⁻¹ * ∫ σ in (0 : ℝ)..z, (z - σ) ^ (α - 1) * g σ := fun {z} hz ↦ by
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hz.1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun σ _ ↦ by rw [smul_eq_mul]; ring
  have hi₁ := (hp τ₁).mul_continuousOn (hg_cont.mono (by
    rw [uIcc_of_le hτ₁]; exact Icc_subset_Icc_right hτ₁_mem.2))
  have hi₂ := (hp τ₂).mul_continuousOn (hg_cont.mono (by
    rw [uIcc_of_le hτ₂_mem.1]; exact Icc_subset_Icc_right hτ₂))
  have hsub1 : uIcc 0 τ₁ ⊆ uIcc 0 τ₂ := by
    rw [uIcc_of_le hτ₁, uIcc_of_le hτ₂_mem.1]; exact Icc_subset_Icc_right hτ₁₂
  have hsub2 : uIcc τ₁ τ₂ ⊆ uIcc 0 τ₂ := by
    rw [uIcc_of_le hτ₁₂, uIcc_of_le hτ₂_mem.1]; exact Icc_subset_Icc_left hτ₁
  have hb1 : ‖∫ σ in (0 : ℝ)..τ₁, ((τ₁ - σ) ^ (α - 1) - (τ₂ - σ) ^ (α - 1)) * g σ‖ ≤
      ∫ σ in (0 : ℝ)..τ₁, M * ((τ₁ - σ) ^ (α - 1) - (τ₂ - σ) ^ (α - 1)) := by
    rw [intervalIntegral.integral_of_le hτ₁, intervalIntegral.integral_of_le hτ₁,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine norm_integral_le_of_norm_le
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ₁).mp
        (((hp τ₁).sub ((hp τ₂).mono_set hsub1)).const_mul M)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    have hdiff_nn : 0 ≤ (τ₁ - σ) ^ (α - 1) - (τ₂ - σ) ^ (α - 1) :=
      sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hσ.2) (by linarith) (by linarith))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdiff_nn, mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (hg_bdd σ ⟨hσ.1.le, hσ.2.le.trans (hτ₁₂.trans hτ₂)⟩) hdiff_nn
  have hb2 : ‖∫ σ in τ₁..τ₂, (τ₂ - σ) ^ (α - 1) * g σ‖ ≤
      ∫ σ in τ₁..τ₂, M * (τ₂ - σ) ^ (α - 1) := by
    rw [intervalIntegral.integral_of_le hτ₁₂, intervalIntegral.integral_of_le hτ₁₂,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine norm_integral_le_of_norm_le ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ₁₂).mp
      (((hp τ₂).mono_set hsub2).const_mul M)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    have h2s : 0 < τ₂ - σ := sub_pos.mpr hσ.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h2s _), mul_comm M]
    exact mul_le_mul_of_nonneg_left
      (hg_bdd σ ⟨(hτ₁.trans_lt hσ.1).le, hσ.2.le.trans hτ₂⟩) (Real.rpow_pos_of_pos h2s _).le
  have hint_sub : ∀ {a b z : ℝ}, ∫ σ in a..b, (z - σ) ^ (α - 1) =
      ((z - a) ^ α - (z - b) ^ α) / α := fun {a b z} ↦ by
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) z,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel]
  have hrl_term_le : (α / B α) *
      |riemannLiouvilleIntegral α 0 g τ₁ - riemannLiouvilleIntegral α 0 g τ₂| ≤
      M / (B α * Real.Gamma α) * (2 * (τ₂ - τ₁) ^ α + τ₁ ^ α - τ₂ ^ α) := by
    rw [hrl_int hτ₁_mem, hrl_int hτ₂_mem, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hG),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi₂.mono_set hsub1) (hi₂.mono_set hsub2),
      sub_add_eq_sub_sub, ← intervalIntegral.integral_sub hi₁ (hi₂.mono_set hsub1),
      show (∫ σ in (0 : ℝ)..τ₁, (τ₁ - σ) ^ (α - 1) * g σ - (τ₂ - σ) ^ (α - 1) * g σ) =
        ∫ σ in (0 : ℝ)..τ₁, ((τ₁ - σ) ^ (α - 1) - (τ₂ - σ) ^ (α - 1)) * g σ from
        intervalIntegral.integral_congr fun _ _ ↦ (sub_mul _ _ _).symm]
    have htot : |(∫ σ in (0 : ℝ)..τ₁, ((τ₁ - σ) ^ (α - 1) - (τ₂ - σ) ^ (α - 1)) * g σ) -
        ∫ σ in τ₁..τ₂, (τ₂ - σ) ^ (α - 1) * g σ| ≤
        M / α * (2 * (τ₂ - τ₁) ^ α + τ₁ ^ α - τ₂ ^ α) := by
      rw [← Real.norm_eq_abs]
      refine (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans_eq ?_)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hp τ₁) ((hp τ₂).mono_set hsub1), hint_sub, hint_sub,
        hint_sub, sub_zero, sub_self, Real.zero_rpow hα0.ne', sub_zero,
        show τ₂ - τ₂ = 0 by ring, Real.zero_rpow hα0.ne', sub_zero]
      field_simp [hα0.ne']; ring
    calc α / B α * ((Real.Gamma α)⁻¹ *
          |(∫ σ in (0 : ℝ)..τ₁, ((τ₁ - σ) ^ (α - 1) - (τ₂ - σ) ^ (α - 1)) * g σ) -
            ∫ σ in τ₁..τ₂, (τ₂ - σ) ^ (α - 1) * g σ|)
        ≤ α / B α * ((Real.Gamma α)⁻¹ * (M / α * (2 * (τ₂ - τ₁) ^ α + τ₁ ^ α - τ₂ ^ α))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htot (inv_pos.mpr hG).le) (div_pos hα0 hB).le
      _ = M / (B α * Real.Gamma α) * (2 * (τ₂ - τ₁) ^ α + τ₁ ^ α - τ₂ ^ α) := by
          field_simp [hα0.ne', hB.ne', hG.ne']
  have hfg_lip : (1 - α) / B α * |g τ₁ - g τ₂| ≤
      (1 - α) * L₁ / B α * (τ₂ - τ₁) + (1 - α) * L₂ / B α * |ω τ₁ - ω τ₂| := by
    have h1 := hf_lip (τ₁, ω τ₁) (hg_cyl τ₁ hτ₁_mem) (τ₂, ω τ₂) (hg_cyl τ₂ hτ₂_mem)
    dsimp only at h1; rw [abs_sub_comm τ₁ τ₂, abs_of_nonneg (sub_nonneg.mpr hτ₁₂)] at h1
    calc (1 - α) / B α * |g τ₁ - g τ₂|
        ≤ (1 - α) / B α * (L₁ * (τ₂ - τ₁) + L₂ * |ω τ₁ - ω τ₂|) :=
          mul_le_mul_of_nonneg_left h1 (div_pos h1α hB).le
      _ = (1 - α) * L₁ / B α * (τ₂ - τ₁) + (1 - α) * L₂ / B α * |ω τ₁ - ω τ₂| := by ring
  have hraw : |ω τ₁ - ω τ₂| ≤ ((1 - α) / B α * |g τ₁ - g τ₂|) +
      (α / B α) * |riemannLiouvilleIntegral α 0 g τ₁ - riemannLiouvilleIntegral α 0 g τ₂| := by
    have hω_diff : ω τ₁ - ω τ₂ = (1 - α) / B α * (g τ₁ - g τ₂) +
        (α / B α) * (riemannLiouvilleIntegral α 0 g τ₁ - riemannLiouvilleIntegral α 0 g τ₂) := by
      rw [hω_eq τ₁ hτ₁_mem, hω_eq τ₂ hτ₂_mem, add_sub_add_left_eq_sub,
        atanganaBaleanuIntegral_def, atanganaBaleanuIntegral_def]; simp only [smul_eq_mul]; ring
    rw [hω_diff]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_pos (div_pos h1α hB), abs_of_pos (div_pos hα0 hB)])
  have hlin : (1 - (1 - α) * L₂ / B α) * |ω τ₁ - ω τ₂| ≤
      (1 - α) * L₁ / B α * (τ₂ - τ₁) +
        M / (B α * Real.Gamma α) * (2 * (τ₂ - τ₁) ^ α + τ₁ ^ α - τ₂ ^ α) := by linarith
  calc |ω τ₁ - ω τ₂|
      = (1 - (1 - α) * L₂ / B α)⁻¹ * ((1 - (1 - α) * L₂ / B α) * |ω τ₁ - ω τ₂|) := by
        rw [inv_mul_cancel_left₀ hdenom.ne']
    _ ≤ (1 - (1 - α) * L₂ / B α)⁻¹ *
          ((1 - α) * L₁ / B α * (τ₂ - τ₁) +
            M / (B α * Real.Gamma α) * (2 * (τ₂ - τ₁) ^ α + τ₁ ^ α - τ₂ ^ α)) :=
        mul_le_mul_of_nonneg_left hlin (inv_pos.mpr hdenom).le

/-- Quantitative fractional Hölder-Lipschitz increment estimate for any `IsABCFDESolutionOn`
remaining inside `abCylinder T ω₀ b` on $[0, T]$. -/
theorem IsABCFDESolutionOn.abs_sub_le
    {B : ℝ → ℝ} {α T ω_init ω₀ b M L₁ L₂ τ₁ τ₂ : ℝ} {f : ℝ → ℝ → ℝ} {ω : ℝ → ℝ}
    (h : IsABCFDESolutionOn B α T f ω_init ω)
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hL₂ : L₂ < B α / (1 - α))
    (hcyl : ∀ τ ∈ Icc 0 T, |ω τ - ω₀| ≤ b)
    (hf_bdd : ∀ p ∈ abCylinder T ω₀ b, |f p.1 p.2| ≤ M)
    (hf_lip : ∀ p ∈ abCylinder T ω₀ b, ∀ q ∈ abCylinder T ω₀ b,
      |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|)
    (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ T) :
    |ω τ₁ - ω τ₂| ≤ (1 - (1 - α) * L₂ / B α)⁻¹ *
      ((1 - α) * L₁ / B α * (τ₂ - τ₁) +
        M / (B α * Real.Gamma α) * (2 * (τ₂ - τ₁) ^ α + τ₁ ^ α - τ₂ ^ α)) :=
  abVolterra_sub_le hα0 hα1 hB hL₂
    (h.isABVolterraSolutionOn (hτ₁.trans (hτ₁₂.trans hτ₂)) hα0 hα1 hB).1
    hcyl hf_bdd hf_lip hτ₁ hτ₁₂ hτ₂

/-- Equicontinuity on $[0, T]$ of any family of continuous Atangana–Baleanu Volterra solutions
remaining inside `abCylinder T ω₀ b` under the hypotheses of Theorem 5.2. -/
theorem equicontinuous_abVolterraSolution_family
    {ι : Type*} {B : ℝ → ℝ} {α T ω₀ b M L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ}
    {ω_init : ι → ℝ} {ω : ι → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hL₂ : L₂ < B α / (1 - α))
    (hsol : ∀ i, IsABVolterraSolutionOn B α T f (ω_init i) (ω i))
    (hcyl : ∀ i, ∀ τ ∈ Icc 0 T, |ω i τ - ω₀| ≤ b)
    (hf_bdd : ∀ p ∈ abCylinder T ω₀ b, |f p.1 p.2| ≤ M)
    (hf_lip : ∀ p ∈ abCylinder T ω₀ b, ∀ q ∈ abCylinder T ω₀ b,
      |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|) :
    Equicontinuous (fun i (τ : Icc 0 T) ↦ ω i τ) := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hdenom : 0 < 1 - (1 - α) * L₂ / B α := by
    linarith [(div_lt_one hB).mpr (by linarith [(lt_div_iff₀ h1α).mp hL₂] : (1 - α) * L₂ < B α)]
  let C₁ : ℝ := (1 - (1 - α) * L₂ / B α)⁻¹ * ((1 - α) * max L₁ 0 / B α)
  let C₂ : ℝ := (1 - (1 - α) * L₂ / B α)⁻¹ * (2 * max M 0 / (B α * Real.Gamma α))
  let Φ : ℝ → ℝ := fun d ↦ C₁ * |d| + C₂ * |d| ^ α
  have hΦ_cont : Continuous Φ := (continuous_const.mul continuous_abs).add
    (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hα0.le))
  have hΦ0 : Φ 0 = 0 := by simp [Φ, Real.zero_rpow hα0.ne']
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hΦ_cont.continuousAt ε hε
  refine ⟨δ, hδ_pos, fun x hx i ↦ ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hf_bdd (x₀.1, ω i x₀.1) (mem_abCylinder_iff.mpr ⟨x₀.2, hcyl i x₀.1 x₀.2⟩))
  have h_ord : ∀ {u v : Icc 0 T}, (u : ℝ) ≤ v →
      |ω i u - ω i v| ≤ C₁ * (v - u) + C₂ * (v - u) ^ α := fun {u v} huv ↦ by
    have hbd := abVolterra_sub_le hα0 hα1 hB hL₂ (hsol i) (hcyl i) hf_bdd hf_lip u.2.1 huv v.2.2
    have hrpow_le : (u : ℝ) ^ α ≤ (v : ℝ) ^ α := Real.rpow_le_rpow u.2.1 huv hα0.le
    have hL₁_le : (1 - α) * L₁ / B α * (v - u) ≤ (1 - α) * max L₁ 0 / B α * (v - u) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h1α.le) hB.le) (sub_nonneg.mpr huv)
    have hM_le : M / (B α * Real.Gamma α) *
          (2 * ((v : ℝ) - u) ^ α + (u : ℝ) ^ α - (v : ℝ) ^ α) ≤
          2 * max M 0 / (B α * Real.Gamma α) * ((v : ℝ) - u) ^ α := by
      have h1 : 2 * ((v : ℝ) - u) ^ α + (u : ℝ) ^ α - (v : ℝ) ^ α ≤ 2 * ((v : ℝ) - u) ^ α := by
        linarith
      exact (mul_le_mul_of_nonneg_left h1 (div_nonneg hM0 (mul_pos hB hG).le)).trans_eq
        (by rw [max_eq_left hM0]; ring)
    calc |ω i u - ω i v|
        ≤ (1 - (1 - α) * L₂ / B α)⁻¹ * ((1 - α) * max L₁ 0 / B α * (v - u) +
              2 * max M 0 / (B α * Real.Gamma α) * ((v : ℝ) - u) ^ α) :=
          hbd.trans (mul_le_mul_of_nonneg_left (add_le_add hL₁_le hM_le) (inv_pos.mpr hdenom).le)
      _ = C₁ * (v - u) + C₂ * (v - u) ^ α := by dsimp [C₁, C₂]; ring
  have hmod_le : dist (ω i x₀) (ω i x) ≤ Φ (dist x x₀) := by
    have hdist_sub : dist x x₀ = |(x : ℝ) - x₀| := rfl
    rw [Real.dist_eq, hdist_sub]; dsimp [Φ]; rw [abs_abs]
    rcases le_total (x : ℝ) x₀ with hle | hge
    · rw [abs_sub_comm (ω i x₀) (ω i x), abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact h_ord hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; exact h_ord hge
  have hΦ_lt : Φ (dist x x₀) < ε := by
    have h1 := hδ (x := dist x x₀)
      (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg : 0 ≤ dist x x₀)])
    rw [hΦ0, Real.dist_eq, sub_zero] at h1; exact (le_abs_self _).trans_lt h1
  exact hmod_le.trans_lt hΦ_lt

/-- Theorem 5.2: any family `ω : ι → ℝ → ℝ` of solutions of the
Atangana–Baleanu–Caputo differential equation ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \omega_i
= f(\tau, \omega_i)$ on $[0, T]$ remaining inside the cylinder `abCylinder T ω₀ b`, where
$|f| \le M$ on `abCylinder T ω₀ b` and $f$ satisfies the sub-critical Lipschitz condition with
$L_2 < B(\alpha) / (1 - \alpha)$, is equicontinuous on $[0, T]$. -/
theorem equicontinuous_abCFDESolution_family
    {ι : Type*} {B : ℝ → ℝ} {α T ω₀ b M L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ} {ω : ι → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hL₂ : L₂ < B α / (1 - α))
    (hsol : ∀ i, IsABCFDESolutionOn B α T f (ω i 0) (ω i))
    (hcyl : ∀ i, ∀ τ ∈ Icc 0 T, |ω i τ - ω₀| ≤ b)
    (hf_bdd : ∀ p ∈ abCylinder T ω₀ b, |f p.1 p.2| ≤ M)
    (hf_lip : ∀ p ∈ abCylinder T ω₀ b, ∀ q ∈ abCylinder T ω₀ b,
      |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|) :
    Equicontinuous (fun i (τ : Icc 0 T) ↦ ω i τ) := by
  intro x₀
  have hT : 0 ≤ T := x₀.2.1.trans x₀.2.2
  exact equicontinuous_abVolterraSolution_family hα0 hα1 hB hL₂
    (fun i ↦ ((hsol i).isABVolterraSolutionOn hT hα0 hα1 hB).1) hcyl hf_bdd hf_lip x₀

end Theorem52

/-! ### Part 2: Theorem 5.3 — Inconsistency Counterexample, Local Existence, and Witnesses -/

section Theorem53

/-- Counterexample to Theorem 5.3 without the initial-value consistency
condition $f(0, \omega_0) = 0$: for $T = 1$, $\alpha = 1 / 2$, $B \equiv 1$, $\omega_0 = 0$,
$b = 2$, $M = 1$, $L_1 = L_2 = 1 / 10$, and the smooth affine nonlinearity
$f(\tau, x) = \frac{1}{2} + \frac{\tau + x}{10}$, every hypothesis stated in Theorem 5.3 holds
(with $\beta = \text{localExistenceHorizon } B\,\alpha\,T\,b\,M > 0$), yet no solution exists on
$[0, \beta]$. -/
theorem not_exists_abCFDESolutionOn_of_inconsistent :
    let B : ℝ → ℝ := fun _ ↦ 1
    let α : ℝ := 1 / 2
    let T : ℝ := 1
    let ω₀ : ℝ := 0
    let b : ℝ := 2
    let M : ℝ := 1
    let L₁ : ℝ := 1 / 10
    let L₂ : ℝ := 1 / 10
    let f : ℝ → ℝ → ℝ := fun τ x ↦ 1 / 2 + (τ + x) / 10
    IsABNormalization B ∧
      ContDiff ℝ 1 (Function.uncurry f) ∧
      0 < M ∧
      M * (1 - α) < b * B α ∧
      L₂ < B α / (1 - α) ∧
      (∀ p ∈ abCylinder T ω₀ b, |f p.1 p.2| ≤ M) ∧
      (∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, ∀ x y : ℝ,
        |f τ₁ x - f τ₂ y| ≤ L₁ * |τ₁ - τ₂| + L₂ * |x - y|) ∧
      ¬ ∃ ω : ℝ → ℝ, IsABCFDESolutionOn B α (localExistenceHorizon B α T b M) f ω₀ ω := by
  dsimp only
  have hf_cd : ContDiff ℝ 1
      (Function.uncurry fun (τ : ℝ) (x : ℝ) ↦ (1 : ℝ) / 2 + (τ + x) / 10) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (1 : ℝ) / 2 + (p.1 + p.2) / 10)
    fun_prop
  have hf_bdd : ∀ p ∈ abCylinder 1 0 2, |(1 : ℝ) / 2 + (p.1 + p.2) / 10| ≤ 1 := by
    intro p hp
    rw [mem_abCylinder_iff, sub_zero, abs_le] at hp
    rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hf_lip : ∀ τ₁ ∈ Icc (0 : ℝ) 1, ∀ τ₂ ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ,
      |(1 / 2 + (τ₁ + x) / 10) - (1 / 2 + (τ₂ + y) / 10)| ≤
        (1 / 10) * |τ₁ - τ₂| + (1 / 10) * |x - y| := by
    intro τ₁ _ τ₂ _ x y
    rw [show (1 : ℝ) / 2 + (τ₁ + x) / 10 - (1 / 2 + (τ₂ + y) / 10) =
        (1 / 10) * (τ₁ - τ₂) + (1 / 10) * (x - y) by ring]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)])
  have hβ_pos : 0 < localExistenceHorizon (fun _ ↦ 1) (1 / 2) 1 2 1 :=
    localExistenceHorizon_pos zero_lt_one (by norm_num) zero_lt_one (by norm_num)
  refine ⟨isABNormalization_const_one, hf_cd, zero_lt_one, by norm_num, by norm_num, hf_bdd,
    hf_lip, ?_⟩
  rintro ⟨ω, hω⟩
  have hf0 := (hω.isABVolterraSolutionOn hβ_pos.le (by norm_num) (by norm_num) zero_lt_one).2
  norm_num at hf0

/-- Sharp repaired Theorem 5.3: suppose $T > 0$, $0 < \alpha < 1$,
$B(\alpha) > 0$, $M > 0$, $M(1 - \alpha) < b B(\alpha)$, $|f| \le M$ on `abCylinder T ω₀ b`, $f$
satisfies the sub-critical Lipschitz condition on `abCylinder T ω₀ b` with
$L_2 < B(\alpha) / (1 - \alpha)$, and $f(0, \omega_0) = 0$. Then the Atangana–Baleanu–Caputo
initial value problem admits at least one solution $\omega \in H^1(0, \beta) \cap C([0, \beta])$ on
$[0, \beta]$ ($\beta = \text{localExistenceHorizon } B\,\alpha\,T\,b\,M$) remaining in the cylinder
$|\omega(\tau) - \omega_0| \le b$. -/
theorem exists_local_abCFDESolutionOn
    {B : ℝ → ℝ} {α T ω₀ b M L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hM : 0 < M) (hbM : M * (1 - α) < b * B α)
    (hf_bdd : ∀ p ∈ abCylinder T ω₀ b, |f p.1 p.2| ≤ M)
    (hL₂ : L₂ < B α / (1 - α))
    (hf_lip : ∀ p ∈ abCylinder T ω₀ b, ∀ q ∈ abCylinder T ω₀ b,
      |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|)
    (hf0 : f 0 ω₀ = 0) :
    ∃ ω : ℝ → ℝ,
      IsABCFDESolutionOn B α (localExistenceHorizon B α T b M) f ω₀ ω ∧
        ∀ τ ∈ Icc 0 (localExistenceHorizon B α T b M), |ω τ - ω₀| ≤ b := by
  let β : ℝ := localExistenceHorizon B α T b M
  have hβ_pos : 0 < β := localExistenceHorizon_pos hT hα0 hM hbM
  have hβ_le_T : β ≤ T := localExistenceHorizon_le B α T b M
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hb_pos : 0 < b := (mul_pos_iff_of_pos_right hB).mp ((mul_pos hM h1α).trans hbM)
  let fExt : ℝ → ℝ → ℝ := fun τ x ↦ f τ (abClamp ω₀ b x)
  have hfExt_mem : ∀ {τ : ℝ}, τ ∈ Icc 0 β → ∀ x : ℝ,
      (τ, abClamp ω₀ b x) ∈ abCylinder T ω₀ b := fun {τ} hτ x ↦
    mem_abCylinder_iff.mpr ⟨⟨hτ.1, hτ.2.trans hβ_le_T⟩, abs_abClamp_sub_le hb_pos.le x⟩
  have hfExt0 : fExt 0 ω₀ = 0 := by
    dsimp [fExt]; rw [abClamp_eq_of_abs_sub_le (by simp [hb_pos.le]), hf0]
  obtain ⟨ω, hω_fde_ext, hω_volt_ext, -, -⟩ :=
    exists_unique_isABVolterraSolutionOn_of_lipschitz hβ_pos.le hα0 hα1 hB
      (max_lt hL₂ (div_pos hB h1α))
      (fun τ₁ h₁ τ₂ h₂ x y ↦ abClamp_lipschitz_ext hβ_le_T hb_pos.le hf_lip h₁ h₂ x y) hfExt0
  have hω_cyl : ∀ τ ∈ Icc 0 β, |ω τ - ω₀| ≤ b := fun τ hτ ↦ by
    have hω_sub : ω τ - ω₀ = atanganaBaleanuIntegral (B α) α 0 (fun σ ↦ fExt σ (ω σ)) τ :=
      sub_eq_iff_eq_add'.mpr ((isABVolterraSolutionOn_iff.mp hω_volt_ext).2 τ hτ)
    have hg_bdd : ∀ σ ∈ Icc 0 β, |fExt σ (ω σ)| ≤ M := fun σ hσ ↦
      hf_bdd (σ, abClamp ω₀ b (ω σ)) (hfExt_mem hσ (ω σ))
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    have hrl_norm := norm_riemannLiouvilleIntegral_le (α := α) (a := 0) (x := τ) (M := M)
      hα0 hτ.1 fun σ hσ ↦ by
        rw [Real.norm_eq_abs]; exact hg_bdd σ ⟨hσ.1.le, hσ.2.le.trans hτ.2⟩
    rw [Real.norm_eq_abs, sub_zero, Real.Gamma_add_one hα0.ne'] at hrl_norm
    let rad : ℝ := Real.Gamma α * (b * B α - M * (1 - α)) / M
    have hrad_pos : 0 < rad := div_pos (mul_pos hG (sub_pos.mpr hbM)) hM
    have hτ_pow_le : τ ^ α ≤ rad := by
      have hβ_le_rad : β ≤ rad ^ (1 / α) := by
        dsimp [β, rad]; rw [localExistenceHorizon_def]; exact min_le_right _ _
      calc τ ^ α
          ≤ (rad ^ (1 / α)) ^ α :=
            Real.rpow_le_rpow hτ.1 (hτ.2.trans hβ_le_rad) hα0.le
        _ = rad := by rw [← Real.rpow_mul hrad_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    rw [hω_sub, atanganaBaleanuIntegral_def]; simp only [smul_eq_mul]
    have hstep1 : |(1 - α) / B α * fExt τ (ω τ) +
        α / B α * riemannLiouvilleIntegral α 0 (fun σ ↦ fExt σ (ω σ)) τ| ≤
        (1 - α) / B α * M + (α / B α) * (M * τ ^ α / (α * Real.Gamma α)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (div_pos h1α hB), abs_of_pos (div_pos hα0 hB)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hg_bdd τ hτ) (div_pos h1α hB).le)
        (mul_le_mul_of_nonneg_left hrl_norm (div_pos hα0 hB).le)
    have hstep2 : (1 - α) / B α * M + (α / B α) * (M * τ ^ α / (α * Real.Gamma α)) ≤
        (1 - α) * M / B α + M / (B α * Real.Gamma α) * rad := by
      rw [show (1 - α) / B α * M + (α / B α) * (M * τ ^ α / (α * Real.Gamma α)) =
          (1 - α) * M / B α + M / (B α * Real.Gamma α) * τ ^ α by
        field_simp [hα0.ne', hB.ne', hG.ne']]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left hτ_pow_le (div_pos hM (mul_pos hB hG)).le) _
    exact hstep1.trans
      (hstep2.trans_eq (by dsimp [rad]; field_simp [hB.ne', hG.ne', hM.ne']; ring))
  obtain ⟨hω_H1, hω_deriv_ext, hω0⟩ := isABCFDESolutionOn_iff.mp hω_fde_ext
  refine ⟨ω, isABCFDESolutionOn_iff.mpr ⟨hω_H1, fun τ hτ ↦ ?_, hω0⟩, hω_cyl⟩
  rw [hω_deriv_ext τ hτ]; exact congrArg (f τ) (abClamp_eq_of_abs_sub_le (hω_cyl τ hτ))

/-- Local uniqueness on $[0, T]$ of `IsABCFDESolutionOn` trajectories remaining in
`abCylinder T ω₀ b` under the sub-critical Lipschitz condition $L_2 < B(\alpha) / (1 - \alpha)$. -/
theorem IsABCFDESolutionOn.eqOn_of_mem_abCylinder
    {B : ℝ → ℝ} {α T ω_init b L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ} {ω₀ : ℝ} {ω₁ ω₂ : ℝ → ℝ}
    (h₁ : IsABCFDESolutionOn B α T f ω_init ω₁)
    (h₂ : IsABCFDESolutionOn B α T f ω_init ω₂)
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hcyl₁ : ∀ τ ∈ Icc 0 T, |ω₁ τ - ω₀| ≤ b)
    (hcyl₂ : ∀ τ ∈ Icc 0 T, |ω₂ τ - ω₀| ≤ b)
    (hL₂ : L₂ < B α / (1 - α))
    (hf_lip : ∀ p ∈ abCylinder T ω₀ b, ∀ q ∈ abCylinder T ω₀ b,
      |f p.1 p.2 - f q.1 q.2| ≤ L₁ * |p.1 - q.1| + L₂ * |p.2 - q.2|) :
    EqOn ω₁ ω₂ (Icc 0 T) := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hb : 0 ≤ b := (abs_nonneg _).trans (hcyl₁ t₀ ht₀)
  let fExt : ℝ → ℝ → ℝ := fun τ x ↦ f τ (abClamp ω₀ b x)
  have hlift : ∀ {w : ℝ → ℝ}, IsABCFDESolutionOn B α T f ω_init w →
      (∀ τ ∈ Icc 0 T, |w τ - ω₀| ≤ b) → IsABVolterraSolutionOn B α T fExt ω_init w :=
    fun {w} hw hwc ↦ by
      obtain ⟨⟨hc, heq⟩, -⟩ := hw.isABVolterraSolutionOn hT hα0 hα1 hB
      refine isABVolterraSolutionOn_iff.mpr ⟨hc, fun τ hτ ↦ (heq τ hτ).trans ?_⟩
      congr 1
      exact atanganaBaleanuIntegral_congr_Icc
        (fun σ hσ ↦ by dsimp [fExt]; rw [abClamp_eq_of_abs_sub_le (hwc σ hσ)]) hτ
  exact (hlift h₁ hcyl₁).eqOn_of_lipschitz (hlift h₂ hcyl₂) hα0 hα1 hB
    (max_lt hL₂ (div_pos hB (sub_pos.mpr hα1)))
    (fun τ₁ hs₁ τ₂ hs₂ x y ↦ abClamp_lipschitz_ext le_rfl hb hf_lip hs₁ hs₂ x y) ht₀

/-- Full-interval corollary of Theorem 5.3 for globally bounded, sub-critically Lipschitz
nonlinearities: if $|f(\tau, x)| \le M$ on $[0, T] \times \mathbb{R}$,
$|f(\tau_1, x) - f(\tau_2, y)| \le L_1 |\tau_1 - \tau_2| + L_2 |x - y|$ with
$L_2 < B(\alpha) / (1 - \alpha)$, and $f(0, \omega_0) = 0$, then a solution exists on the entire
interval $[0, T]$. -/
theorem exists_abCFDESolutionOn_of_bounded_lipschitz
    {B : ℝ → ℝ} {α T ω₀ M L₁ L₂ : ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hM : 0 ≤ M)
    (hf_bdd : ∀ τ ∈ Icc 0 T, ∀ x : ℝ, |f τ x| ≤ M)
    (hL₂ : L₂ < B α / (1 - α))
    (hf_lip : ∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, ∀ x y : ℝ,
      |f τ₁ x - f τ₂ y| ≤ L₁ * |τ₁ - τ₂| + L₂ * |x - y|)
    (hf0 : f 0 ω₀ = 0) :
    ∃ ω : ℝ → ℝ, IsABCFDESolutionOn B α T f ω₀ ω := by
  let M' : ℝ := M + 1
  have hM' : 0 < M' := add_pos_of_nonneg_of_pos hM zero_lt_one
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let b : ℝ := (M' * (1 - α) + M' * (T ^ α + 1) / Real.Gamma α) / B α
  have hbB : b * B α = M' * (1 - α) + M' * (T ^ α + 1) / Real.Gamma α :=
    div_mul_cancel₀ _ hB.ne'
  have hbM' : M' * (1 - α) < b * B α := by
    have hT_pow_pos : 0 < T ^ α + 1 :=
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg hT.le α) zero_lt_one
    rw [hbB]; linarith [div_pos (mul_pos hM' hT_pow_pos) hG]
  have hhor_eq : localExistenceHorizon B α T b M' = T := by
    rw [localExistenceHorizon_def]; refine min_eq_left ?_
    rw [show Real.Gamma α * (b * B α - M' * (1 - α)) / M' = T ^ α + 1 by
      rw [hbB]; field_simp [hG.ne', hM'.ne']; ring]
    calc T = (T ^ α) ^ (1 / α) := by
          rw [← Real.rpow_mul hT.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
      _ ≤ (T ^ α + 1) ^ (1 / α) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hT.le α) (by linarith) (one_div_pos.mpr hα0).le
  obtain ⟨ω, hω, -⟩ := exists_local_abCFDESolutionOn hT hα0 hα1 hB hM' hbM'
    (fun p hp ↦ (hf_bdd p.1 (mem_abCylinder_iff.mp hp).1 p.2).trans (by dsimp [M']; linarith))
    hL₂ (fun p hp q hq ↦
      hf_lip p.1 (mem_abCylinder_iff.mp hp).1 q.1 (mem_abCylinder_iff.mp hq).1 p.2 q.2) hf0
  rw [hhor_eq] at hω; exact ⟨ω, hω⟩

/-- Concrete non-constant intended-domain witness for repaired Theorem 5.3: at $T = 1$,
$\alpha = 1 / 2$, $B \equiv 1$, $\omega_0 = 1$, $b = 2$, $M = 1 / 4$, and the nonlinear
trigonometric right-hand side $f(\tau, x) = \frac{\tau \sin x}{4}$, the local existence horizon
$\beta = \text{localExistenceHorizon } B\,\alpha\,T\,b\,M$ is strictly positive and there exists a
strictly non-constant solution $\omega \in H^1(0, \beta) \cap C([0, \beta])$ staying inside the
cylinder $|\omega(\tau) - 1| \le 2$. -/
theorem exists_local_abCFDESolutionOn_witness :
    let B : ℝ → ℝ := fun _ ↦ 1
    let α : ℝ := 1 / 2
    let T : ℝ := 1
    let ω₀ : ℝ := 1
    let b : ℝ := 2
    let M : ℝ := 1 / 4
    let f : ℝ → ℝ → ℝ := fun τ x ↦ (τ * Real.sin x) / 4
    let β : ℝ := localExistenceHorizon B α T b M
    IsABNormalization B ∧
      0 < β ∧
      ∃ ω : ℝ → ℝ,
        IsABCFDESolutionOn B α β f ω₀ ω ∧
          (∀ τ ∈ Icc 0 β, |ω τ - ω₀| ≤ b) ∧
          ∃ τ ∈ Icc 0 β, ω τ ≠ ω₀ := by
  dsimp only
  let f : ℝ → ℝ → ℝ := fun τ x ↦ (τ * Real.sin x) / 4
  let β : ℝ := localExistenceHorizon (fun _ ↦ 1) (1 / 2) 1 2 (1 / 4)
  have hβ_pos : 0 < β :=
    localExistenceHorizon_pos zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hf_bdd : ∀ p ∈ abCylinder 1 1 2, |f p.1 p.2| ≤ 1 / 4 := fun p hp ↦ by
    obtain ⟨⟨hp0, hp1⟩, -⟩ := mem_abCylinder_iff.mp hp
    dsimp [f]; rw [abs_div, abs_mul, abs_of_nonneg hp0, show |(4 : ℝ)| = 4 by norm_num]
    have hsin : |Real.sin p.2| ≤ 1 := Real.abs_sin_le_one p.2
    linarith [show p.1 * |Real.sin p.2| ≤ 1 by nlinarith [abs_nonneg (Real.sin p.2)]]
  have hf_lip : ∀ p ∈ abCylinder 1 1 2, ∀ q ∈ abCylinder 1 1 2,
      |f p.1 p.2 - f q.1 q.2| ≤ (1 / 4) * |p.1 - q.1| + (1 / 4) * |p.2 - q.2| :=
    fun p _ q hq ↦ by
      obtain ⟨⟨hq0, hq1⟩, -⟩ := mem_abCylinder_iff.mp hq
      dsimp [f]
      rw [show (p.1 * Real.sin p.2) / 4 - (q.1 * Real.sin q.2) / 4 =
          ((p.1 - q.1) * Real.sin p.2) / 4 + (q.1 * (Real.sin p.2 - Real.sin q.2)) / 4 by ring]
      have hb1 : |((p.1 - q.1) * Real.sin p.2) / 4| ≤ (1 / 4) * |p.1 - q.1| := by
        rw [abs_div, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
        linarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_one p.2) (abs_nonneg (p.1 - q.1))]
      have hb2 : |(q.1 * (Real.sin p.2 - Real.sin q.2)) / 4| ≤ (1 / 4) * |p.2 - q.2| := by
        rw [abs_div, abs_mul, abs_of_nonneg hq0, show |(4 : ℝ)| = 4 by norm_num]
        have h1 : q.1 * |Real.sin p.2 - Real.sin q.2| ≤ 1 * |Real.sin p.2 - Real.sin q.2| :=
          mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
        linarith [Real.abs_sin_sub_sin_le p.2 q.2]
      exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
  obtain ⟨ω, hω_sol, hω_cyl⟩ :=
    exists_local_abCFDESolutionOn (B := fun _ ↦ 1) (α := 1 / 2)
      zero_lt_one (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num) hf_bdd
      (by norm_num : (1 / 4 : ℝ) < 1 / (1 - 1 / 2)) hf_lip (by dsimp [f]; ring)
  refine ⟨isABNormalization_const_one, hβ_pos, ω, hω_sol, hω_cyl, ?_⟩
  by_contra! hconst
  have hβ_mem : β ∈ Icc 0 β := ⟨hβ_pos.le, le_rfl⟩
  have hderiv := (isABCFDESolutionOn_iff.mp hω_sol).2.1 β hβ_mem
  rw [atanganaBaleanuCaputoDeriv_congr_Icc (fun τ hτ ↦ hconst τ hτ) hβ_mem,
    atanganaBaleanuCaputoDeriv_const, hconst β hβ_mem] at hderiv
  dsimp [f] at hderiv
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  linarith [div_pos (mul_pos hβ_pos hsin1) (by norm_num : (0 : ℝ) < 4)]

end Theorem53

end Papers.arxiv_2007_09132
