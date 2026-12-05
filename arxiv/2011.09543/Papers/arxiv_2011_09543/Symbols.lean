module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgueni Dinvay, "Travelling waves in the
   Boussinesq type systems", arXiv:2011.09543, https://arxiv.org/abs/2011.09543, DOI:
   https://doi.org/10.1016/j.matpur.2022.04.006. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multiplier Symbols and Pointwise Resolvent Estimates for Boussinesq-Type Systems

This module formalizes the symbol-level assumptions, wave-speed parametrization, Bessel-weight
scaling bounds, and pointwise resolvent estimates for one-dimensional Boussinesq-type systems
following Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*
(`arXiv:2011.09543v2`, `draft_03.tex`).

All estimates are stated at the real Fourier-frequency symbol level `ξ : ℝ` with Bessel weight
`⟨ξ⟩ = √(1 + ξ^2)`. Because every bound holds uniformly for all `ξ ∈ ℝ`, downstream Sobolev-space
operator modules transfer them directly to Fourier multipliers with physical derivative
`D = -i ∂_x` by evaluating at the rescaled frequency `ξ = 2π η`.

Note that in the proof of Lemma 2, splitting at `R = ξ₁ / |ε|` avoids any implicit `β ≥ 0`
restriction and yields the sharper `O(ε^2)` bound uniformly for all `β < 1`, from which the
source exponent `(3 - 2β) / (2 - β)` follows immediately.

## Main declarations

- `Papers.arxiv_2011_09543.gamma`: the KdV nonlinearity coefficient
  `-(F 0 + G 0 * H 0) / iteratedDeriv 2 M 0`.
- `Papers.arxiv_2011_09543.IsAdmissibleSymbolQuadruple`: the regularity, dispersion, growth, and
  nondegeneracy predicate on multiplier symbols `(M, F, G, H)` with parameters `(ξ₁, β, sₕ)`.
- `Papers.arxiv_2011_09543.waveSpeed`: the parametrized wave speed
  `ω_ε = M(0) - (1/2) M''(0) ε^2`.
- `Papers.arxiv_2011_09543.bessel_scale_div_le_one`,
  `Papers.arxiv_2011_09543.bessel_div_scale_le_inv_abs`: two-factor Bessel symbol scaling
  inequalities for `0 < |ε| ≤ 1`.
- `Papers.arxiv_2011_09543.IsAdmissibleSymbolQuadruple.exists_smoothingOrder_lt_two`:
  reduction of the smoothing order `sₕ` to an admissible exponent `sₕ' ∈ [0, 2)` with `sₕ' ≤ sₕ`.
- `Papers.arxiv_2011_09543.symbol_diff_bessel_bound_sq` and
  `Papers.arxiv_2011_09543.symbol_diff_bessel_bound`: pointwise symbol form of the
  Bessel-smoothed difference estimate `(1 + ξ^2)⁻¹ |φ(ε ξ) - φ(0)| ≲ |ε|^2 ≤ |ε|^{(3-2β)/(2-β)}`.
- `Papers.arxiv_2011_09543.inv_waveSpeed_add_symbol_bessel_bound_sq` and
  `Papers.arxiv_2011_09543.inv_waveSpeed_add_symbol_bessel_bound`: pointwise symbol form of
  `(1 + ξ^2)⁻¹ |(ω_ε + M(ε ξ))⁻¹ - (2 M(0))⁻¹| ≲ |ε|^{(3-2β)/(2-β)}`.
- `Papers.arxiv_2011_09543.stefanov_wright_resolvent_bound`: the uniform Stefanov–Wright
  resolvent estimate `|ε^2 / (ω_ε - M(ε ξ)) + 2 / (M''(0) (1 + ξ^2))| ≤ C ε^2`.
- `Papers.arxiv_2011_09543.exists_isAdmissibleSymbolQuadruple` and
  `Papers.arxiv_2011_09543.exists_not_isAdmissibleSymbolQuadruple`: non-vacuity and non-tautology
  witnesses on explicit smooth symbols.

## Source correspondence

- Assumption 1: `Papers.arxiv_2011_09543.IsAdmissibleSymbolQuadruple`
- Eq. (2.7): `Papers.arxiv_2011_09543.gamma`
- Eq. (2.8): `Papers.arxiv_2011_09543.waveSpeed`
- Corollary 2 (symbol inequalities in proof):
  `Papers.arxiv_2011_09543.bessel_scale_div_le_one`,
  `Papers.arxiv_2011_09543.bessel_div_scale_le_inv_abs`
- Lemma 2 (`draft_03.tex:929-955`, symbol level):
  `Papers.arxiv_2011_09543.symbol_diff_bessel_bound_sq`,
  `Papers.arxiv_2011_09543.symbol_diff_bessel_bound`
- Corollary 3 (`draft_03.tex:1045-1064`, symbol level):
  `Papers.arxiv_2011_09543.inv_waveSpeed_add_symbol_bessel_bound_sq`,
  `Papers.arxiv_2011_09543.inv_waveSpeed_add_symbol_bessel_bound`
- Lemma 3 (`draft_03.tex:1098-1117`):
  `Papers.arxiv_2011_09543.stefanov_wright_resolvent_bound`
-/

@[expose] public section

namespace Papers.arxiv_2011_09543

open Set

/-! ### Core definitions: KdV coefficient, symbol assumptions, and wave speed -/

/-- The KdV nonlinearity coefficient `γ = -(F(0) + G(0) H(0)) / M''(0)`. -/
noncomputable def gamma (M F G H : ℝ → ℝ) : ℝ :=
  -(F 0 + G 0 * H 0) / iteratedDeriv 2 M 0

theorem gamma_def (M F G H : ℝ → ℝ) :
    gamma M F G H = -(F 0 + G 0 * H 0) / iteratedDeriv 2 M 0 :=
  rfl

/-- Admissibility predicate on a quadruple of real Fourier multiplier symbols `(M, F, G, H)`
with local regularity radius `ξ₁ > 0`, derivative growth exponent `β < 1`, and smoothing
order `sₕ ≥ 0`. -/
def IsAdmissibleSymbolQuadruple
    (M F G H : ℝ → ℝ) (ξ₁ β sₕ : ℝ) : Prop :=
  Function.Even M ∧ Function.Even F ∧ Function.Even G ∧ Function.Even H ∧
  0 < ξ₁ ∧ β < 1 ∧ 0 ≤ sₕ ∧
  ContDiffOn ℝ 3 M (Icc (-ξ₁) ξ₁) ∧
  (∃ L₃ : NNReal,
    LipschitzOnWith L₃ (iteratedDerivWithin 3 M (Icc (-ξ₁) ξ₁)) (Icc (-ξ₁) ξ₁)) ∧
  (∃ m₁ < M 0, ∀ ξ, ξ₁ ≤ |ξ| → M ξ ≤ m₁) ∧
  (∃ m₂ < 0, ∀ ξ ∈ Icc (-ξ₁) ξ₁, iteratedDerivWithin 2 M (Icc (-ξ₁) ξ₁) ξ ≤ m₂) ∧
  (∃ m₃ > 0, ∀ ξ, m₃ ≤ M ξ + M 0) ∧
  Differentiable ℝ M ∧ Differentiable ℝ F ∧ Differentiable ℝ G ∧ Differentiable ℝ H ∧
  (∃ C₁ ≥ 0, ∀ ξ,
    |deriv M ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2) ∧
    |deriv F ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2) ∧
    |deriv G ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2) ∧
    |deriv H ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2)) ∧
  (∀ ξ ∈ Icc (-ξ₁) ξ₁,
    DifferentiableWithinAt ℝ (deriv F) (Icc (-ξ₁) ξ₁) ξ ∧
    DifferentiableWithinAt ℝ (deriv G) (Icc (-ξ₁) ξ₁) ξ ∧
    DifferentiableWithinAt ℝ (deriv H) (Icc (-ξ₁) ξ₁) ξ) ∧
  (∃ C₂ ≥ 0, ∀ ξ ∈ Icc (-ξ₁) ξ₁,
    |derivWithin (deriv F) (Icc (-ξ₁) ξ₁) ξ| ≤ C₂ ∧
    |derivWithin (deriv G) (Icc (-ξ₁) ξ₁) ξ| ≤ C₂ ∧
    |derivWithin (deriv H) (Icc (-ξ₁) ξ₁) ξ| ≤ C₂) ∧
  (∃ C_F ≥ 0, ∀ ξ, |F ξ| ≤ C_F) ∧
  (∃ C_GH ≥ 0, ∀ ξ,
    |G ξ| ≤ C_GH * (1 + ξ ^ 2) ^ (-sₕ / 2) ∧
    |H ξ| ≤ C_GH * (1 + ξ ^ 2) ^ (sₕ / 2)) ∧
  gamma M F G H ≠ 0

theorem isAdmissibleSymbolQuadruple_iff (M F G H : ℝ → ℝ) (ξ₁ β sₕ : ℝ) :
    IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ ↔
      Function.Even M ∧ Function.Even F ∧ Function.Even G ∧ Function.Even H ∧
      0 < ξ₁ ∧ β < 1 ∧ 0 ≤ sₕ ∧
      ContDiffOn ℝ 3 M (Icc (-ξ₁) ξ₁) ∧
      (∃ L₃ : NNReal,
        LipschitzOnWith L₃ (iteratedDerivWithin 3 M (Icc (-ξ₁) ξ₁)) (Icc (-ξ₁) ξ₁)) ∧
      (∃ m₁ < M 0, ∀ ξ, ξ₁ ≤ |ξ| → M ξ ≤ m₁) ∧
      (∃ m₂ < 0, ∀ ξ ∈ Icc (-ξ₁) ξ₁, iteratedDerivWithin 2 M (Icc (-ξ₁) ξ₁) ξ ≤ m₂) ∧
      (∃ m₃ > 0, ∀ ξ, m₃ ≤ M ξ + M 0) ∧
      Differentiable ℝ M ∧ Differentiable ℝ F ∧ Differentiable ℝ G ∧ Differentiable ℝ H ∧
      (∃ C₁ ≥ 0, ∀ ξ,
        |deriv M ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2) ∧
        |deriv F ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2) ∧
        |deriv G ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2) ∧
        |deriv H ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2)) ∧
      (∀ ξ ∈ Icc (-ξ₁) ξ₁,
        DifferentiableWithinAt ℝ (deriv F) (Icc (-ξ₁) ξ₁) ξ ∧
        DifferentiableWithinAt ℝ (deriv G) (Icc (-ξ₁) ξ₁) ξ ∧
        DifferentiableWithinAt ℝ (deriv H) (Icc (-ξ₁) ξ₁) ξ) ∧
      (∃ C₂ ≥ 0, ∀ ξ ∈ Icc (-ξ₁) ξ₁,
        |derivWithin (deriv F) (Icc (-ξ₁) ξ₁) ξ| ≤ C₂ ∧
        |derivWithin (deriv G) (Icc (-ξ₁) ξ₁) ξ| ≤ C₂ ∧
        |derivWithin (deriv H) (Icc (-ξ₁) ξ₁) ξ| ≤ C₂) ∧
      (∃ C_F ≥ 0, ∀ ξ, |F ξ| ≤ C_F) ∧
      (∃ C_GH ≥ 0, ∀ ξ,
        |G ξ| ≤ C_GH * (1 + ξ ^ 2) ^ (-sₕ / 2) ∧
        |H ξ| ≤ C_GH * (1 + ξ ^ 2) ^ (sₕ / 2)) ∧
      gamma M F G H ≠ 0 :=
  Iff.rfl

/-- The parametrized wave speed `ω_ε = M(0) - (1/2) M''(0) ε^2`. -/
noncomputable def waveSpeed (M : ℝ → ℝ) (ε : ℝ) : ℝ :=
  M 0 - (1 / 2) * iteratedDeriv 2 M 0 * ε ^ 2

theorem waveSpeed_def (M : ℝ → ℝ) (ε : ℝ) :
    waveSpeed M ε = M 0 - (1 / 2) * iteratedDeriv 2 M 0 * ε ^ 2 :=
  rfl

@[simp, grind =]
theorem waveSpeed_zero (M : ℝ → ℝ) : waveSpeed M 0 = M 0 := by
  simp [waveSpeed]

@[simp, grind =]
theorem waveSpeed_neg (M : ℝ → ℝ) (ε : ℝ) : waveSpeed M (-ε) = waveSpeed M ε := by
  simp [waveSpeed]

@[simp]
theorem waveSpeed_sub_M0 (M : ℝ → ℝ) (ε : ℝ) :
    waveSpeed M ε - M 0 = -((1 / 2) * iteratedDeriv 2 M 0 * ε ^ 2) := by
  simp [waveSpeed]

/-! ### Evenness and elementary calculus helpers -/

private lemma deriv_even_neg {φ : ℝ → ℝ} (hφ : Function.Even φ) (x : ℝ) :
    deriv φ (-x) = -deriv φ x := by
  have h1 : (fun t ↦ φ (-t)) = φ := funext hφ
  have h2 : deriv (fun t ↦ φ (-t)) x = -deriv φ (-x) := deriv_comp_neg φ x
  rw [h1] at h2
  linarith

private lemma deriv_even_zero {φ : ℝ → ℝ} (hφ : Function.Even φ) :
    deriv φ 0 = 0 := by
  have h := deriv_even_neg hφ 0
  simp only [neg_zero] at h
  linarith

private lemma iteratedDeriv_two_even {φ : ℝ → ℝ} (hφ : Function.Even φ) :
    Function.Even (iteratedDeriv 2 φ) := by
  intro x
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hodd : (fun t ↦ deriv φ (-t)) = fun t ↦ -deriv φ t := funext (deriv_even_neg hφ)
  have h1 : deriv (fun t ↦ deriv φ (-t)) x = -deriv (deriv φ) (-x) := deriv_comp_neg (deriv φ) x
  have h2 : deriv (fun t ↦ -deriv φ t) x = -deriv (deriv φ) x := deriv.neg
  rw [hodd, h2] at h1
  linarith

private lemma iteratedDeriv_three_even_zero {φ : ℝ → ℝ} (hφ : Function.Even φ) :
    iteratedDeriv 3 φ 0 = 0 := by
  rw [iteratedDeriv_succ]
  exact deriv_even_zero (iteratedDeriv_two_even hφ)

/-- Mean value identity from `0` to `x`: for a differentiable function `φ : ℝ → ℝ`,
there exists `c` with `|c| ≤ |x|` such that `φ x - φ 0 = deriv φ c * x`. -/
private lemma exists_abs_le_deriv_mul_eq_sub {φ : ℝ → ℝ} (hdiff : Differentiable ℝ φ) (x : ℝ) :
    ∃ c, |c| ≤ |x| ∧ φ x - φ 0 = deriv φ c * x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hneg
      hdiff.continuous.continuousOn (hdiff.differentiableOn.mono Ioo_subset_Icc_self)
    refine ⟨c, ?_, ?_⟩
    · rw [abs_le, abs_of_neg hneg]
      constructor <;> linarith [hc.1, hc.2]
    · have hsub : (0 : ℝ) - x ≠ 0 := by linarith
      rw [eq_div_iff hsub] at hslope
      linarith
  · exact ⟨0, le_rfl, by simp⟩
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hpos
      hdiff.continuous.continuousOn (hdiff.differentiableOn.mono Ioo_subset_Icc_self)
    refine ⟨c, ?_, ?_⟩
    · rw [abs_le, abs_of_pos hpos]
      constructor <;> linarith [hc.1, hc.2]
    · have hsub : x - (0 : ℝ) ≠ 0 := by linarith
      rw [eq_div_iff hsub] at hslope
      linarith

/-- Mean value identity on `(-ξ₁, ξ₁)` from `0` to `x`. -/
private lemma exists_abs_le_deriv_mul_eq_sub_on {g : ℝ → ℝ} {ξ₁ x : ℝ}
    (hdiff : ∀ t ∈ Icc (-ξ₁) ξ₁, DifferentiableAt ℝ g t) (hx : x ∈ Icc (-ξ₁) ξ₁) :
    ∃ c ∈ Icc (-ξ₁) ξ₁, |c| ≤ |x| ∧ g x - g 0 = deriv g c * x := by
  have hdiffOn : DifferentiableOn ℝ g (Icc (-ξ₁) ξ₁) :=
    fun t ht ↦ (hdiff t ht).differentiableWithinAt
  have hcontOn : ContinuousOn g (Icc (-ξ₁) ξ₁) := hdiffOn.continuousOn
  have h0 : (0 : ℝ) ∈ Icc (-ξ₁) ξ₁ := by
    have : -ξ₁ ≤ ξ₁ := le_trans hx.1 hx.2
    exact ⟨by linarith, by linarith⟩
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hsubIcc : Icc x 0 ⊆ Icc (-ξ₁) ξ₁ := Icc_subset_Icc hx.1 h0.2
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hneg
      (hcontOn.mono hsubIcc) (hdiffOn.mono (Ioo_subset_Icc_self.trans hsubIcc))
    refine ⟨c, hsubIcc (Ioo_subset_Icc_self hc), ?_, ?_⟩
    · rw [abs_le, abs_of_neg hneg]
      constructor <;> linarith [hc.1, hc.2]
    · have hsub : (0 : ℝ) - x ≠ 0 := by linarith
      rw [eq_div_iff hsub] at hslope
      linarith
  · exact ⟨0, h0, le_rfl, by simp⟩
  · have hsubIcc : Icc 0 x ⊆ Icc (-ξ₁) ξ₁ := Icc_subset_Icc h0.1 hx.2
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hpos
      (hcontOn.mono hsubIcc) (hdiffOn.mono (Ioo_subset_Icc_self.trans hsubIcc))
    refine ⟨c, hsubIcc (Ioo_subset_Icc_self hc), ?_, ?_⟩
    · rw [abs_le, abs_of_pos hpos]
      constructor <;> linarith [hc.1, hc.2]
    · have hsub : x - (0 : ℝ) ≠ 0 := by linarith
      rw [eq_div_iff hsub] at hslope
      linarith

/-- On the open interior `(-ξ₁, ξ₁)`, `ContDiffOn ℝ n M (Icc (-ξ₁) ξ₁)` agrees with global
`ContDiffAt` and `iteratedDeriv`. -/
private lemma contDiffAt_of_contDiffOn_Icc {M : ℝ → ℝ} {ξ₁ x : ℝ} {n : ℕ}
    (hM : ContDiffOn ℝ n M (Icc (-ξ₁) ξ₁)) (hx : x ∈ Ioo (-ξ₁) ξ₁) :
    ContDiffAt ℝ n M x :=
  hM.contDiffAt (Icc_mem_nhds hx.1 hx.2)

private lemma iteratedDerivWithin_eq_iteratedDeriv_Ioo {M : ℝ → ℝ} {ξ₁ x : ℝ} {n : ℕ}
    (hξ₁ : 0 < ξ₁) (hM : ContDiffOn ℝ n M (Icc (-ξ₁) ξ₁)) (hx : x ∈ Ioo (-ξ₁) ξ₁) :
    iteratedDerivWithin n M (Icc (-ξ₁) ξ₁) x = iteratedDeriv n M x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
    (contDiffAt_of_contDiffOn_Icc hM hx) (Ioo_subset_Icc_self hx)

/-! ### Projection and basic sign properties of admissible symbol quadruples -/

section BasicProperties

variable {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}

/-- The dispersion symbol `M` of an admissible quadruple is even. -/
theorem IsAdmissibleSymbolQuadruple.even_M (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    Function.Even M := h.1

/-- The symbol `F` of an admissible quadruple is even. -/
theorem IsAdmissibleSymbolQuadruple.even_F (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    Function.Even F := h.2.1

/-- The symbol `G` of an admissible quadruple is even. -/
theorem IsAdmissibleSymbolQuadruple.even_G (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    Function.Even G := h.2.2.1

/-- The symbol `H` of an admissible quadruple is even. -/
theorem IsAdmissibleSymbolQuadruple.even_H (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    Function.Even H := h.2.2.2.1

/-- The local regularity radius `ξ₁` is strictly positive. -/
theorem IsAdmissibleSymbolQuadruple.xi1_pos (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    0 < ξ₁ := h.2.2.2.2.1

/-- The derivative growth exponent satisfies `β < 1`. -/
theorem IsAdmissibleSymbolQuadruple.beta_lt_one (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    β < 1 := h.2.2.2.2.2.1

/-- The smoothing order satisfies `0 ≤ sₕ`. -/
theorem IsAdmissibleSymbolQuadruple.sh_nonneg (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    0 ≤ sₕ := h.2.2.2.2.2.2.1

/-- `M` is `C^3` on `[-ξ₁, ξ₁]`. -/
theorem IsAdmissibleSymbolQuadruple.contDiffOn_M
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ContDiffOn ℝ 3 M (Icc (-ξ₁) ξ₁) := h.2.2.2.2.2.2.2.1

/-- `M'''` (within `[-ξ₁, ξ₁]`) is Lipschitz continuous on `[-ξ₁, ξ₁]`. -/
theorem IsAdmissibleSymbolQuadruple.exists_lipschitzOnWith_iteratedDeriv_three_M
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ L₃ : NNReal, LipschitzOnWith L₃ (iteratedDerivWithin 3 M (Icc (-ξ₁) ξ₁)) (Icc (-ξ₁) ξ₁) :=
  h.2.2.2.2.2.2.2.2.1

/-- Away from `(-ξ₁, ξ₁)`, `M` is uniformly bounded strictly below `M(0)`. -/
theorem IsAdmissibleSymbolQuadruple.exists_sup_outer_lt_M0
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ m₁ < M 0, ∀ ξ, ξ₁ ≤ |ξ| → M ξ ≤ m₁ :=
  h.2.2.2.2.2.2.2.2.2.1

/-- On `[-ξ₁, ξ₁]`, `M''` (within `[-ξ₁, ξ₁]`) is uniformly bounded strictly below `0`. -/
theorem IsAdmissibleSymbolQuadruple.exists_sup_second_deriv_M_lt_zero
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ m₂ < 0, ∀ ξ ∈ Icc (-ξ₁) ξ₁, iteratedDerivWithin 2 M (Icc (-ξ₁) ξ₁) ξ ≤ m₂ :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- `M(ξ) + M(0)` is uniformly bounded strictly away from `0` on `ℝ`. -/
theorem IsAdmissibleSymbolQuadruple.exists_inf_add_M0_pos
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ m₃ > 0, ∀ ξ, m₃ ≤ M ξ + M 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- `M` is differentiable on `ℝ`. -/
theorem IsAdmissibleSymbolQuadruple.differentiable_M
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    Differentiable ℝ M := h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `F` is differentiable on `ℝ`. -/
theorem IsAdmissibleSymbolQuadruple.differentiable_F
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    Differentiable ℝ F := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `G` is differentiable on `ℝ`. -/
theorem IsAdmissibleSymbolQuadruple.differentiable_G
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    Differentiable ℝ G := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `H` is differentiable on `ℝ`. -/
theorem IsAdmissibleSymbolQuadruple.differentiable_H
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    Differentiable ℝ H := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Derivative growth estimate `|φ'(ξ)| ≤ C₁ (1 + ξ^2)^{β/2}` for `φ ∈ {M, F, G, H}`. -/
theorem IsAdmissibleSymbolQuadruple.exists_deriv_growth_bound
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ C₁ ≥ 0, ∀ ξ,
      |deriv M ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2) ∧
      |deriv F ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2) ∧
      |deriv G ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2) ∧
      |deriv H ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- `F'`, `G'`, and `H'` are differentiable within `[-ξ₁, ξ₁]` at every point of `[-ξ₁, ξ₁]`. -/
theorem IsAdmissibleSymbolQuadruple.differentiableWithinAt_deriv_FGH
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∀ ξ ∈ Icc (-ξ₁) ξ₁,
      DifferentiableWithinAt ℝ (deriv F) (Icc (-ξ₁) ξ₁) ξ ∧
      DifferentiableWithinAt ℝ (deriv G) (Icc (-ξ₁) ξ₁) ξ ∧
      DifferentiableWithinAt ℝ (deriv H) (Icc (-ξ₁) ξ₁) ξ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- On the open interior `(-ξ₁, ξ₁)`, `F'`, `G'`, and `H'` are ambiently differentiable. -/
theorem IsAdmissibleSymbolQuadruple.differentiableAt_deriv_FGH_Ioo
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∀ ξ ∈ Ioo (-ξ₁) ξ₁,
      DifferentiableAt ℝ (deriv F) ξ ∧
      DifferentiableAt ℝ (deriv G) ξ ∧
      DifferentiableAt ℝ (deriv H) ξ := fun ξ hξ ↦ by
  have hmem : Icc (-ξ₁) ξ₁ ∈ nhds ξ := Icc_mem_nhds hξ.1 hξ.2
  have hd := h.differentiableWithinAt_deriv_FGH ξ (Ioo_subset_Icc_self hξ)
  exact ⟨hd.1.differentiableAt hmem, hd.2.1.differentiableAt hmem, hd.2.2.differentiableAt hmem⟩

/-- `F''`, `G''`, and `H''` (within `[-ξ₁, ξ₁]`) are uniformly bounded on `[-ξ₁, ξ₁]`. -/
theorem IsAdmissibleSymbolQuadruple.exists_second_deriv_bound_FGH
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ C₂ ≥ 0, ∀ ξ ∈ Icc (-ξ₁) ξ₁,
      |derivWithin (deriv F) (Icc (-ξ₁) ξ₁) ξ| ≤ C₂ ∧
      |derivWithin (deriv G) (Icc (-ξ₁) ξ₁) ξ| ≤ C₂ ∧
      |derivWithin (deriv H) (Icc (-ξ₁) ξ₁) ξ| ≤ C₂ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- On the open interior `(-ξ₁, ξ₁)`, ambient `iteratedDeriv 2` of `F`, `G`, `H` is bounded. -/
theorem IsAdmissibleSymbolQuadruple.exists_second_deriv_bound_FGH_Ioo
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ C₂ ≥ 0, ∀ ξ ∈ Ioo (-ξ₁) ξ₁,
      |iteratedDeriv 2 F ξ| ≤ C₂ ∧
      |iteratedDeriv 2 G ξ| ≤ C₂ ∧
      |iteratedDeriv 2 H ξ| ≤ C₂ := by
  obtain ⟨C₂, hC₂, hbd⟩ := h.exists_second_deriv_bound_FGH
  refine ⟨C₂, hC₂, fun ξ hξ ↦ ?_⟩
  have hmem : Icc (-ξ₁) ξ₁ ∈ nhds ξ := Icc_mem_nhds hξ.1 hξ.2
  have hIcc : ξ ∈ Icc (-ξ₁) ξ₁ := Ioo_subset_Icc_self hξ
  have heq (φ : ℝ → ℝ) : iteratedDeriv 2 φ ξ = derivWithin (deriv φ) (Icc (-ξ₁) ξ₁) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← derivWithin_of_mem_nhds hmem]
  rw [heq F, heq G, heq H]
  exact hbd ξ hIcc

/-- `F` is uniformly bounded on `ℝ`. -/
theorem IsAdmissibleSymbolQuadruple.exists_bound_F
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ C_F ≥ 0, ∀ ξ, |F ξ| ≤ C_F :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Smoothing bounds `|G(ξ)| ≤ C_GH ⟨ξ⟩^{-sₕ}` and `|H(ξ)| ≤ C_GH ⟨ξ⟩^{sₕ}`. -/
theorem IsAdmissibleSymbolQuadruple.exists_smoothing_bound_GH
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ C_GH ≥ 0, ∀ ξ,
      |G ξ| ≤ C_GH * (1 + ξ ^ 2) ^ (-sₕ / 2) ∧
      |H ξ| ≤ C_GH * (1 + ξ ^ 2) ^ (sₕ / 2) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The KdV coefficient `γ` is nonzero. -/
theorem IsAdmissibleSymbolQuadruple.gamma_ne_zero
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    gamma M F G H ≠ 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- For an admissible quadruple, `M(0) > 0`. -/
theorem IsAdmissibleSymbolQuadruple.M_zero_pos
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    0 < M 0 := by
  obtain ⟨m₃, hm₃, hbound⟩ := h.exists_inf_add_M0_pos
  have h0 := hbound 0
  linarith

/-- For an admissible quadruple, `M''(0) < 0`. -/
theorem IsAdmissibleSymbolQuadruple.iteratedDeriv_two_M_zero_neg
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    iteratedDeriv 2 M 0 < 0 := by
  obtain ⟨m₂, hm₂, hbound⟩ := h.exists_sup_second_deriv_M_lt_zero
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-ξ₁) ξ₁ := ⟨by linarith [h.xi1_pos], h.xi1_pos⟩
  have h0_eq : iteratedDerivWithin 2 M (Icc (-ξ₁) ξ₁) 0 = iteratedDeriv 2 M 0 :=
    iteratedDerivWithin_eq_iteratedDeriv_Ioo h.xi1_pos (h.contDiffOn_M.of_le (by norm_num)) h0_Ioo
  have h0 : (0 : ℝ) ∈ Icc (-ξ₁) ξ₁ := Ioo_subset_Icc_self h0_Ioo
  linarith [hbound 0 h0]

/-- For an admissible quadruple, `M'(0) = 0`. -/
theorem IsAdmissibleSymbolQuadruple.deriv_M_zero
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    deriv M 0 = 0 :=
  deriv_even_zero h.even_M

/-- For an admissible quadruple, `M'''(0) = 0`. -/
theorem IsAdmissibleSymbolQuadruple.iteratedDeriv_three_M_zero
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    iteratedDeriv 3 M 0 = 0 :=
  iteratedDeriv_three_even_zero h.even_M

/-- For every `ε : ℝ`, `ω_ε ≥ M(0)`. -/
theorem IsAdmissibleSymbolQuadruple.M_zero_le_waveSpeed
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (ε : ℝ) :
    M 0 ≤ waveSpeed M ε := by
  rw [waveSpeed_def]
  have h2 : iteratedDeriv 2 M 0 < 0 := h.iteratedDeriv_two_M_zero_neg
  have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
  nlinarith

/-- For every `ε : ℝ`, `ω_ε > 0`. -/
theorem IsAdmissibleSymbolQuadruple.waveSpeed_pos
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (ε : ℝ) :
    0 < waveSpeed M ε :=
  lt_of_lt_of_le h.M_zero_pos (h.M_zero_le_waveSpeed ε)

/-- For every `ε, ξ : ℝ`, `ω_ε + M(ε ξ)` is uniformly bounded below by a positive constant. -/
theorem IsAdmissibleSymbolQuadruple.exists_pos_le_waveSpeed_add_M
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ m₃ > 0, ∀ ε ξ : ℝ, m₃ ≤ waveSpeed M ε + M (ε * ξ) := by
  obtain ⟨m₃, hm₃, hbound⟩ := h.exists_inf_add_M0_pos
  refine ⟨m₃, hm₃, fun ε ξ ↦ ?_⟩
  have h1 := hbound (ε * ξ)
  have h2 := h.M_zero_le_waveSpeed ε
  linarith

end BasicProperties

/-! ### Bessel weight scaling inequalities -/

/-- For `|ε| ≤ 1` and every `ξ ∈ ℝ`, `√(1 + (ε ξ)^2) / √(1 + ξ^2) ≤ 1`. -/
theorem bessel_scale_div_le_one {ε : ℝ} (hε : |ε| ≤ 1) (ξ : ℝ) :
    Real.sqrt (1 + (ε * ξ) ^ 2) / Real.sqrt (1 + ξ ^ 2) ≤ 1 := by
  have hden : 0 < Real.sqrt (1 + ξ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_one hden]
  apply Real.sqrt_le_sqrt
  have hε2 : ε ^ 2 ≤ 1 := by
    have : |ε| ^ 2 ≤ (1 : ℝ) ^ 2 := by gcongr
    rw [sq_abs] at this
    linarith
  have hmul : ε ^ 2 * ξ ^ 2 ≤ 1 * ξ ^ 2 := mul_le_mul_of_nonneg_right hε2 (sq_nonneg ξ)
  nlinarith

/-- For `0 < |ε| ≤ 1` and every `ξ ∈ ℝ`, `√(1 + ξ^2) / √(1 + (ε ξ)^2) ≤ 1 / |ε|`. -/
theorem bessel_div_scale_le_inv_abs {ε : ℝ} (hε0 : ε ≠ 0) (hε : |ε| ≤ 1) (ξ : ℝ) :
    Real.sqrt (1 + ξ ^ 2) / Real.sqrt (1 + (ε * ξ) ^ 2) ≤ 1 / |ε| := by
  have hden : 0 < Real.sqrt (1 + (ε * ξ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : 0 < |ε| := abs_pos.mpr hε0
  rw [div_le_div_iff₀ hden habs, one_mul]
  rw [← Real.sqrt_sq habs.le, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 + ξ ^ 2)]
  apply Real.sqrt_le_sqrt
  have hε2 : ε ^ 2 ≤ 1 := by
    have : |ε| ^ 2 ≤ (1 : ℝ) ^ 2 := by gcongr
    rw [sq_abs] at this
    linarith
  rw [sq_abs]
  nlinarith [sq_nonneg ξ]

/-! ### Reduction of the smoothing order to `sₕ' < 2` -/

private lemma growth_from_deriv_rpow {φ : ℝ → ℝ} {C₁ β : ℝ}
    (hdiff : Differentiable ℝ φ) (hC₁ : 0 ≤ C₁)
    (hderiv : ∀ ξ, |deriv φ ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2)) :
    ∃ C ≥ 0, ∀ ξ : ℝ, |φ ξ| ≤ C * (1 + ξ ^ 2) ^ (max (1 : ℝ) (1 + β) / 2) := by
  set γ : ℝ := max (0 : ℝ) β
  have hγ_nonneg : 0 ≤ γ := le_max_left _ _
  have hβ_le_γ : β ≤ γ := le_max_right _ _
  have h1γ : 1 + γ = max (1 : ℝ) (1 + β) := by
    dsimp [γ]
    rw [← max_add_add_left]
    norm_num
  have hderiv_γ : ∀ t : ℝ, |deriv φ t| ≤ C₁ * (1 + t ^ 2) ^ (γ / 2) := fun t ↦ by
    refine (hderiv t).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t]) (by linarith)) hC₁
  refine ⟨|φ 0| + C₁, by positivity, fun ξ ↦ ?_⟩
  obtain ⟨c, hc_le, hEq⟩ := exists_abs_le_deriv_mul_eq_sub hdiff ξ
  have hbase_ge : 1 ≤ 1 + ξ ^ 2 := by linarith [sq_nonneg ξ]
  have hbase_pos : 0 < 1 + ξ ^ 2 := by positivity
  have hc2 : 1 + c ^ 2 ≤ 1 + ξ ^ 2 := by
    have := sq_le_sq.mpr hc_le
    linarith
  have hξ_le : |ξ| ≤ (1 + ξ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsub : |φ ξ - φ 0| ≤ C₁ * (1 + ξ ^ 2) ^ ((1 + γ) / 2) := by
    calc |φ ξ - φ 0|
        = |deriv φ c| * |ξ| := by rw [hEq, abs_mul]
      _ ≤ (C₁ * (1 + c ^ 2) ^ (γ / 2)) * |ξ| :=
          mul_le_mul_of_nonneg_right (hderiv_γ c) (abs_nonneg ξ)
      _ ≤ (C₁ * (1 + ξ ^ 2) ^ (γ / 2)) * (1 + ξ ^ 2) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = C₁ * ((1 + ξ ^ 2) ^ (γ / 2) * (1 + ξ ^ 2) ^ (1 / 2 : ℝ)) := by ring
      _ = C₁ * (1 + ξ ^ 2) ^ ((1 + γ) / 2) := by
          rw [← Real.rpow_add hbase_pos]
          congr 2
          ring
  have hone_le : 1 ≤ (1 + ξ ^ 2) ^ ((1 + γ) / 2) :=
    Real.one_le_rpow hbase_ge (by linarith)
  have htri : |φ ξ| ≤ |φ 0| + |φ ξ - φ 0| := by
    have := abs_add_le (φ 0) (φ ξ - φ 0)
    simpa [add_sub_cancel] using this
  rw [← h1γ]
  calc |φ ξ|
      ≤ |φ 0| + C₁ * (1 + ξ ^ 2) ^ ((1 + γ) / 2) := by linarith
    _ ≤ |φ 0| * (1 + ξ ^ 2) ^ ((1 + γ) / 2) + C₁ * (1 + ξ ^ 2) ^ ((1 + γ) / 2) := by
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg _) hone_le
    _ = (|φ 0| + C₁) * (1 + ξ ^ 2) ^ ((1 + γ) / 2) := by ring

/-- Any admissible symbol quadruple `(M, F, G, H)` with parameters `(ξ₁, β, sₕ)` also satisfies
`IsAdmissibleSymbolQuadruple` with a reduced smoothing order `sₕ' ∈ [0, 2)` satisfying
`sₕ' ≤ sₕ`. -/
theorem IsAdmissibleSymbolQuadruple.exists_smoothingOrder_lt_two
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ sₕ' : ℝ, 0 ≤ sₕ' ∧ sₕ' < 2 ∧ sₕ' ≤ sₕ ∧
      IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ' := by
  set sₕ' : ℝ := min sₕ (max (1 : ℝ) (1 + β))
  have hsₕ'_nonneg : 0 ≤ sₕ' := le_min h.sh_nonneg (le_trans zero_le_one (le_max_left _ _))
  have hsₕ'_lt_two : sₕ' < 2 := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    exact max_lt (by norm_num) (by linarith [h.beta_lt_one])
  have hsₕ'_le : sₕ' ≤ sₕ := min_le_left _ _
  obtain ⟨C₁, hC₁, hderiv⟩ := h.exists_deriv_growth_bound
  obtain ⟨C_H, hC_H, hH_growth⟩ :=
    growth_from_deriv_rpow h.differentiable_H hC₁ (fun ξ ↦ (hderiv ξ).2.2.2)
  obtain ⟨C_GH, hC_GH, hGH⟩ := h.exists_smoothing_bound_GH
  have hGH' : ∃ C' ≥ 0, ∀ ξ,
      |G ξ| ≤ C' * (1 + ξ ^ 2) ^ (-sₕ' / 2) ∧
      |H ξ| ≤ C' * (1 + ξ ^ 2) ^ (sₕ' / 2) := by
    refine ⟨max C_GH C_H, le_trans hC_GH (le_max_left _ _), fun ξ ↦ ?_⟩
    have hbase : 1 ≤ 1 + ξ ^ 2 := by linarith [sq_nonneg ξ]
    constructor
    · calc |G ξ|
          ≤ C_GH * (1 + ξ ^ 2) ^ (-sₕ / 2) := (hGH ξ).1
        _ ≤ max C_GH C_H * (1 + ξ ^ 2) ^ (-sₕ' / 2) := by
            refine mul_le_mul (le_max_left _ _)
              (Real.rpow_le_rpow_of_exponent_le hbase (by linarith)) (by positivity)
              (le_trans hC_GH (le_max_left _ _))
    · rcases le_total sₕ (max (1 : ℝ) (1 + β)) with hle | hge
      · have hs_eq : sₕ' = sₕ := min_eq_left hle
        rw [hs_eq]
        calc |H ξ|
            ≤ C_GH * (1 + ξ ^ 2) ^ (sₕ / 2) := (hGH ξ).2
          _ ≤ max C_GH C_H * (1 + ξ ^ 2) ^ (sₕ / 2) := by
              gcongr
              exact le_max_left _ _
      · have hs_eq : sₕ' = max (1 : ℝ) (1 + β) := min_eq_right hge
        rw [hs_eq]
        calc |H ξ|
            ≤ C_H * (1 + ξ ^ 2) ^ (max (1 : ℝ) (1 + β) / 2) := hH_growth ξ
          _ ≤ max C_GH C_H * (1 + ξ ^ 2) ^ (max (1 : ℝ) (1 + β) / 2) := by
              gcongr
              exact le_max_right _ _
  refine ⟨sₕ', hsₕ'_nonneg, hsₕ'_lt_two, hsₕ'_le, ?_⟩
  exact ⟨h.even_M, h.even_F, h.even_G, h.even_H, h.xi1_pos, h.beta_lt_one, hsₕ'_nonneg,
    h.contDiffOn_M, h.exists_lipschitzOnWith_iteratedDeriv_three_M,
    h.exists_sup_outer_lt_M0, h.exists_sup_second_deriv_M_lt_zero, h.exists_inf_add_M0_pos,
    h.differentiable_M, h.differentiable_F, h.differentiable_G, h.differentiable_H,
    ⟨C₁, hC₁, hderiv⟩, h.differentiableWithinAt_deriv_FGH, h.exists_second_deriv_bound_FGH,
    h.exists_bound_F, hGH', h.gamma_ne_zero⟩

/-! ### Pointwise symbol form of the Bessel-smoothed difference estimate (Lemma 2) -/

private lemma abs_rpow_sq_le_of_abs_le_one {ε β : ℝ} (hβ : β < 1) (hε : |ε| ≤ 1) :
    ε ^ 2 ≤ |ε| ^ ((3 - 2 * β) / (2 - β)) := by
  have hden : 0 < 2 - β := by linarith
  have hexp_pos : 0 < (3 - 2 * β) / (2 - β) := div_pos (by linarith) hden
  have hexp_le : (3 - 2 * β) / (2 - β) ≤ 2 := by
    rw [div_le_iff₀ hden]
    linarith
  by_cases hε0 : ε = 0
  · subst hε0
    simp [Real.zero_rpow hexp_pos.ne']
  · have habs_pos : 0 < |ε| := abs_pos.mpr hε0
    calc ε ^ 2 = |ε| ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      _ ≤ |ε| ^ ((3 - 2 * β) / (2 - β)) :=
          Real.rpow_le_rpow_of_exponent_ge habs_pos hε hexp_le

private lemma symbol_diff_bessel_bound_sq_Icc
    {φ : ℝ → ℝ} {ξ₁ β C₁ C₂ : ℝ}
    (hEven : Function.Even φ)
    (hξ₁ : 0 < ξ₁)
    (hβ : β < 1)
    (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂)
    (hdiff : Differentiable ℝ φ)
    (hderiv : ∀ ξ, |deriv φ ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2))
    (hdiff2 : ∀ ξ ∈ Icc (-ξ₁) ξ₁, DifferentiableAt ℝ (deriv φ) ξ)
    (hderiv2 : ∀ ξ ∈ Icc (-ξ₁) ξ₁, |iteratedDeriv 2 φ ξ| ≤ C₂) :
    ∃ C ≥ 0, ∀ ε ξ : ℝ,
      (1 + ξ ^ 2) ^ (-1 : ℝ) * |φ (ε * ξ) - φ 0| ≤ C * ε ^ 2 := by
  set K : ℝ := C₁ * (1 + ξ₁ ^ (-2 : ℝ)) ^ (max (0 : ℝ) β / 2) * ξ₁ ^ (max (0 : ℝ) β - 1)
  have hK_nonneg : 0 ≤ K := by positivity
  refine ⟨max C₂ K, le_trans hC₂ (le_max_left _ _), fun ε ξ ↦ ?_⟩
  have hden_pos : 0 < 1 + ξ ^ 2 := by positivity
  rw [Real.rpow_neg_one]
  by_cases hsmall : |ε * ξ| ≤ ξ₁
  · obtain ⟨c, hc_le, hEq1⟩ := exists_abs_le_deriv_mul_eq_sub hdiff (ε * ξ)
    have hc_mem : c ∈ Icc (-ξ₁) ξ₁ := abs_le.mp (hc_le.trans hsmall)
    obtain ⟨d, hd_mem, hd_le, hEq2⟩ := exists_abs_le_deriv_mul_eq_sub_on hdiff2 hc_mem
    have hφ'0 : deriv φ 0 = 0 := deriv_even_zero hEven
    rw [hφ'0, sub_zero] at hEq2
    have hd2 : |deriv (deriv φ) d| ≤ C₂ := by
      have := hderiv2 d hd_mem
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
    have hφdiff : |φ (ε * ξ) - φ 0| ≤ C₂ * (ε ^ 2 * ξ ^ 2) := by
      calc |φ (ε * ξ) - φ 0|
          = |deriv φ c| * |ε * ξ| := by rw [hEq1, abs_mul]
        _ = |deriv (deriv φ) d| * |c| * |ε * ξ| := by rw [hEq2, abs_mul]
        _ ≤ C₂ * |ε * ξ| * |ε * ξ| := by gcongr
        _ = C₂ * (|ε * ξ| ^ 2) := by ring
        _ = C₂ * (ε ^ 2 * ξ ^ 2) := by rw [sq_abs]; ring
    have hfrac : (1 + ξ ^ 2)⁻¹ * ξ ^ 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ hden_pos, mul_one]
      linarith
    calc (1 + ξ ^ 2)⁻¹ * |φ (ε * ξ) - φ 0|
        ≤ (1 + ξ ^ 2)⁻¹ * (C₂ * (ε ^ 2 * ξ ^ 2)) := by gcongr
      _ = C₂ * ε ^ 2 * ((1 + ξ ^ 2)⁻¹ * ξ ^ 2) := by ring
      _ ≤ C₂ * ε ^ 2 * 1 := by gcongr
      _ = C₂ * ε ^ 2 := mul_one _
      _ ≤ max C₂ K * ε ^ 2 := by gcongr; exact le_max_left _ _
  · push Not at hsmall
    have ht_pos : 0 < |ε * ξ| := lt_trans hξ₁ hsmall
    have hε_pos : 0 < |ε| := by
      by_contra h0
      push Not at h0
      have hε0 : ε = 0 := abs_nonpos_iff.mp h0
      simp [hε0] at ht_pos
    have hξ_pos : 0 < |ξ| := by
      by_contra h0
      push Not at h0
      have hξ0 : ξ = 0 := abs_nonpos_iff.mp h0
      simp [hξ0] at ht_pos
    set γ : ℝ := max (0 : ℝ) β
    have hγ_nonneg : 0 ≤ γ := le_max_left _ _
    have hβ_le_γ : β ≤ γ := le_max_right _ _
    have hγ_lt_one : γ < 1 := max_lt zero_lt_one hβ
    obtain ⟨c, hc_le, hEq1⟩ := exists_abs_le_deriv_mul_eq_sub hdiff (ε * ξ)
    have hc2 : 1 + c ^ 2 ≤ 1 + (ε * ξ) ^ 2 := by
      have := sq_le_sq.mpr hc_le
      linarith
    have h1_le_t : 1 + (ε * ξ) ^ 2 ≤ (1 + ξ₁ ^ (-2 : ℝ)) * |ε * ξ| ^ 2 := by
      have hξ1_sq : ξ₁ ^ 2 ≤ |ε * ξ| ^ 2 := by
        have hle : ξ₁ ≤ |ε * ξ| := hsmall.le
        nlinarith
      have hinv : 1 ≤ ξ₁ ^ (-2 : ℝ) * |ε * ξ| ^ 2 := by
        have h1 : ξ₁ ^ (-2 : ℝ) = (ξ₁ ^ 2)⁻¹ := by
          rw [Real.rpow_neg hξ₁.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h1, inv_mul_eq_div, one_le_div (sq_pos_of_pos hξ₁)]
        exact hξ1_sq
      rw [sq_abs] at hinv ⊢
      linarith
    have hderiv_c : |deriv φ c| ≤ C₁ * (1 + ξ₁ ^ (-2 : ℝ)) ^ (γ / 2) * |ε * ξ| ^ γ := by
      calc |deriv φ c|
          ≤ C₁ * (1 + c ^ 2) ^ (β / 2) := hderiv c
        _ ≤ C₁ * (1 + c ^ 2) ^ (γ / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg c]) (by linarith)) hC₁
        _ ≤ C₁ * (1 + (ε * ξ) ^ 2) ^ (γ / 2) := by
            gcongr
        _ ≤ C₁ * ((1 + ξ₁ ^ (-2 : ℝ)) * |ε * ξ| ^ 2) ^ (γ / 2) := by
            gcongr
        _ = C₁ * ((1 + ξ₁ ^ (-2 : ℝ)) ^ (γ / 2) * (|ε * ξ| ^ 2) ^ (γ / 2)) := by
            rw [Real.mul_rpow (by positivity) (sq_nonneg _)]
        _ = C₁ * (1 + ξ₁ ^ (-2 : ℝ)) ^ (γ / 2) * |ε * ξ| ^ γ := by
            rw [← Real.rpow_natCast |ε * ξ| 2, ← Real.rpow_mul (abs_nonneg _)]
            have hexp : ((2 : ℕ) : ℝ) * (γ / 2) = γ := by ring
            rw [hexp]
            ring
    have hφdiff : |φ (ε * ξ) - φ 0| ≤
        C₁ * (1 + ξ₁ ^ (-2 : ℝ)) ^ (γ / 2) * |ε * ξ| ^ (1 + γ) := by
      calc |φ (ε * ξ) - φ 0|
          = |deriv φ c| * |ε * ξ| := by rw [hEq1, abs_mul]
        _ ≤ (C₁ * (1 + ξ₁ ^ (-2 : ℝ)) ^ (γ / 2) * |ε * ξ| ^ γ) * |ε * ξ| := by gcongr
        _ = C₁ * (1 + ξ₁ ^ (-2 : ℝ)) ^ (γ / 2) * (|ε * ξ| ^ γ * |ε * ξ| ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = C₁ * (1 + ξ₁ ^ (-2 : ℝ)) ^ (γ / 2) * |ε * ξ| ^ (1 + γ) := by
            rw [← Real.rpow_add ht_pos, add_comm γ 1]
    have hξ_inv : (1 + ξ ^ 2)⁻¹ ≤ |ξ| ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hξ_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        sq_abs]
      exact inv_anti₀ (sq_pos_of_ne_zero (abs_pos.mp hξ_pos)) (by linarith)
    have hξ_ge : ξ₁ / |ε| ≤ |ξ| := by
      rw [div_le_iff₀ hε_pos]
      have : |ε * ξ| = |ε| * |ξ| := abs_mul ε ξ
      linarith
    have hξ_rpow : |ξ| ^ (γ - 1) ≤ (ξ₁ / |ε|) ^ (γ - 1) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hξ₁ hε_pos) hξ_ge (by linarith)
    have hpow_comb : |ξ| ^ (-2 : ℝ) * |ε * ξ| ^ (1 + γ) ≤ ξ₁ ^ (γ - 1) * ε ^ 2 := by
      rw [abs_mul, Real.mul_rpow hε_pos.le hξ_pos.le]
      have h1 : |ξ| ^ (-2 : ℝ) * (|ε| ^ (1 + γ) * |ξ| ^ (1 + γ)) =
          |ε| ^ (1 + γ) * |ξ| ^ (γ - 1) := by
        have hmul : |ξ| ^ (-2 : ℝ) * |ξ| ^ (1 + γ) = |ξ| ^ (γ - 1) := by
          rw [← Real.rpow_add hξ_pos]
          congr 1
          ring
        calc |ξ| ^ (-2 : ℝ) * (|ε| ^ (1 + γ) * |ξ| ^ (1 + γ))
            = |ε| ^ (1 + γ) * (|ξ| ^ (-2 : ℝ) * |ξ| ^ (1 + γ)) := by ring
          _ = |ε| ^ (1 + γ) * |ξ| ^ (γ - 1) := by rw [hmul]
      rw [h1]
      calc |ε| ^ (1 + γ) * |ξ| ^ (γ - 1)
          ≤ |ε| ^ (1 + γ) * (ξ₁ / |ε|) ^ (γ - 1) := by gcongr
        _ = |ε| ^ (1 + γ) * (ξ₁ ^ (γ - 1) / |ε| ^ (γ - 1)) := by
            rw [Real.div_rpow hξ₁.le hε_pos.le]
        _ = ξ₁ ^ (γ - 1) * (|ε| ^ (1 + γ) / |ε| ^ (γ - 1)) := by ring
        _ = ξ₁ ^ (γ - 1) * |ε| ^ (2 : ℝ) := by
            rw [← Real.rpow_sub hε_pos]
            congr 2
            ring
        _ = ξ₁ ^ (γ - 1) * ε ^ 2 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    calc (1 + ξ ^ 2)⁻¹ * |φ (ε * ξ) - φ 0|
        ≤ |ξ| ^ (-2 : ℝ) * (C₁ * (1 + ξ₁ ^ (-2 : ℝ)) ^ (γ / 2) * |ε * ξ| ^ (1 + γ)) := by
          gcongr
      _ = C₁ * (1 + ξ₁ ^ (-2 : ℝ)) ^ (γ / 2) * (|ξ| ^ (-2 : ℝ) * |ε * ξ| ^ (1 + γ)) := by ring
      _ ≤ C₁ * (1 + ξ₁ ^ (-2 : ℝ)) ^ (γ / 2) * (ξ₁ ^ (γ - 1) * ε ^ 2) := by gcongr
      _ = K * ε ^ 2 := by dsimp [K, γ]; ring
      _ ≤ max C₂ K * ε ^ 2 := by gcongr; exact le_max_right _ _

/-- Sharp quadratic pointwise symbol estimate: if `φ : ℝ → ℝ` is even, differentiable on `ℝ` with
`|φ'(ξ)| ≤ C₁ (1 + ξ^2)^{β/2}` (`β < 1`), and twice differentiable on `(-ξ₁, ξ₁)` (`ξ₁ > 0`) with
`|φ''(ξ)| ≤ C₂`, then uniformly for all `ε : ℝ` and all `ξ ∈ ℝ`,
`(1 + ξ^2)⁻¹ * |φ(ε ξ) - φ(0)| ≤ C * ε^2`. -/
theorem symbol_diff_bessel_bound_sq
    {φ : ℝ → ℝ} {ξ₁ β C₁ C₂ : ℝ}
    (hEven : Function.Even φ)
    (hξ₁ : 0 < ξ₁)
    (hβ : β < 1)
    (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂)
    (hdiff : Differentiable ℝ φ)
    (hderiv : ∀ ξ, |deriv φ ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2))
    (hdiff2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, DifferentiableAt ℝ (deriv φ) ξ)
    (hderiv2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, |iteratedDeriv 2 φ ξ| ≤ C₂) :
    ∃ C ≥ 0, ∀ ε ξ : ℝ,
      (1 + ξ ^ 2) ^ (-1 : ℝ) * |φ (ε * ξ) - φ 0| ≤ C * ε ^ 2 := by
  have hsub : Icc (-(ξ₁ / 2)) (ξ₁ / 2) ⊆ Ioo (-ξ₁) ξ₁ :=
    fun ξ hξ ↦ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  exact symbol_diff_bessel_bound_sq_Icc hEven (half_pos hξ₁) hβ hC₁ hC₂ hdiff hderiv
    (fun ξ hξ ↦ hdiff2 ξ (hsub hξ)) (fun ξ hξ ↦ hderiv2 ξ (hsub hξ))

/-- Pointwise symbol form of Lemma 2: under the hypotheses of
`symbol_diff_bessel_bound_sq`, uniformly for `|ε| ≤ 1` and `ξ ∈ ℝ`,
`(1 + ξ^2)⁻¹ * |φ(ε ξ) - φ(0)| ≤ C * |ε| ^ ((3 - 2 * β) / (2 - β))`. -/
theorem symbol_diff_bessel_bound
    {φ : ℝ → ℝ} {ξ₁ β C₁ C₂ : ℝ}
    (hEven : Function.Even φ)
    (hξ₁ : 0 < ξ₁)
    (hβ : β < 1)
    (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂)
    (hdiff : Differentiable ℝ φ)
    (hderiv : ∀ ξ, |deriv φ ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2))
    (hdiff2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, DifferentiableAt ℝ (deriv φ) ξ)
    (hderiv2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, |iteratedDeriv 2 φ ξ| ≤ C₂) :
    ∃ C ≥ 0, ∀ ε : ℝ, |ε| ≤ 1 → ∀ ξ : ℝ,
      (1 + ξ ^ 2) ^ (-1 : ℝ) * |φ (ε * ξ) - φ 0| ≤ C * |ε| ^ ((3 - 2 * β) / (2 - β)) := by
  obtain ⟨C, hC, hsq⟩ :=
    symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2 hderiv2
  refine ⟨C, hC, fun ε hε ξ ↦ (hsq ε ξ).trans ?_⟩
  gcongr
  exact abs_rpow_sq_le_of_abs_le_one hβ hε

/-! ### Pointwise symbol form of the inverse-sum approximation (Corollary 3) -/

private lemma contDiffOn_three_half_interval_bounds {M : ℝ → ℝ} {ξ₁ : ℝ}
    (hξ₁ : 0 < ξ₁) (hM3 : ContDiffOn ℝ 3 M (Icc (-ξ₁) ξ₁)) :
    (∀ ξ ∈ Icc (-(ξ₁ / 2)) (ξ₁ / 2), DifferentiableAt ℝ (deriv M) ξ) ∧
      ∃ C₂ ≥ 0, ∀ ξ ∈ Icc (-(ξ₁ / 2)) (ξ₁ / 2), |iteratedDeriv 2 M ξ| ≤ C₂ := by
  have hu : UniqueDiffOn ℝ (Icc (-ξ₁) ξ₁) := uniqueDiffOn_Icc (by linarith)
  have hsub : Icc (-(ξ₁ / 2)) (ξ₁ / 2) ⊆ Ioo (-ξ₁) ξ₁ :=
    fun ξ hξ ↦ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hdiffWithin1 : DifferentiableOn ℝ (iteratedDerivWithin 1 M (Icc (-ξ₁) ξ₁)) (Icc (-ξ₁) ξ₁) :=
    hM3.differentiableOn_iteratedDerivWithin (by norm_num) hu
  have hdiff2 : ∀ ξ ∈ Icc (-(ξ₁ / 2)) (ξ₁ / 2), DifferentiableAt ℝ (deriv M) ξ := by
    intro ξ hξ
    have hmem : Ioo (-ξ₁) ξ₁ ∈ nhds ξ := isOpen_Ioo.mem_nhds (hsub hξ)
    have hdiffAt_within : DifferentiableAt ℝ (iteratedDerivWithin 1 M (Icc (-ξ₁) ξ₁)) ξ :=
      (hdiffWithin1 ξ (Ioo_subset_Icc_self (hsub hξ))).differentiableAt
        (Icc_mem_nhds (hsub hξ).1 (hsub hξ).2)
    have heq : iteratedDerivWithin 1 M (Icc (-ξ₁) ξ₁) =ᶠ[nhds ξ] deriv M := by
      refine Filter.eventually_of_mem hmem fun t ht ↦ ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv_Ioo hξ₁ (hM3.of_le (by norm_num)) ht,
        iteratedDeriv_one]
    exact hdiffAt_within.congr_of_eventuallyEq heq.symm
  have hcontWithin2 : ContinuousOn (iteratedDerivWithin 2 M (Icc (-ξ₁) ξ₁)) (Icc (-ξ₁) ξ₁) :=
    hM3.continuousOn_iteratedDerivWithin (by norm_num) hu
  have hcont2 : ContinuousOn (iteratedDeriv 2 M) (Icc (-(ξ₁ / 2)) (ξ₁ / 2)) := by
    refine (hcontWithin2.mono (hsub.trans Ioo_subset_Icc_self)).congr fun t ht ↦ ?_
    exact (iteratedDerivWithin_eq_iteratedDeriv_Ioo hξ₁ (hM3.of_le (by norm_num)) (hsub ht)).symm
  have hne : (Icc (-(ξ₁ / 2)) (ξ₁ / 2)).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont2.abs
  refine ⟨hdiff2, |iteratedDeriv 2 M ξ₀|, abs_nonneg _, fun ξ hξ ↦ hmax hξ⟩

/-- Sharp quadratic pointwise symbol form of Corollary 3: for an admissible symbol
quadruple, uniformly for all `ε, ξ : ℝ`,
`(1 + ξ^2)⁻¹ * |(ω_ε + M(ε ξ))⁻¹ - (2 M(0))⁻¹| ≤ C * ε^2`. -/
theorem inv_waveSpeed_add_symbol_bessel_bound_sq
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ C ≥ 0, ∀ ε ξ : ℝ,
      (1 + ξ ^ 2) ^ (-1 : ℝ) * |(waveSpeed M ε + M (ε * ξ))⁻¹ - (2 * M 0)⁻¹| ≤ C * ε ^ 2 := by
  obtain ⟨m₃, hm₃, hden_ge⟩ := h.exists_pos_le_waveSpeed_add_M
  obtain ⟨C₁, hC₁, hderiv⟩ := h.exists_deriv_growth_bound
  obtain ⟨hdiff2, C₂, hC₂, hderiv2⟩ :=
    contDiffOn_three_half_interval_bounds h.xi1_pos h.contDiffOn_M
  obtain ⟨C_M, hC_M, hM_bound⟩ := symbol_diff_bessel_bound_sq_Icc
    h.even_M (half_pos h.xi1_pos) h.beta_lt_one hC₁ hC₂ h.differentiable_M
    (fun ξ ↦ (hderiv ξ).1) hdiff2 hderiv2
  have hM0_pos : 0 < M 0 := h.M_zero_pos
  set C : ℝ := (2 * M 0 * m₃)⁻¹ * ((1 / 2) * |iteratedDeriv 2 M 0| + C_M)
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun ε ξ ↦ ?_⟩
  have hsum_pos : 0 < waveSpeed M ε + M (ε * ξ) := lt_of_lt_of_le hm₃ (hden_ge ε ξ)
  have h2M0_pos : 0 < 2 * M 0 := by linarith
  have hdiff_eq : (waveSpeed M ε + M (ε * ξ))⁻¹ - (2 * M 0)⁻¹ =
      -((waveSpeed M ε - M 0) + (M (ε * ξ) - M 0)) /
        (2 * M 0 * (waveSpeed M ε + M (ε * ξ))) := by
    field_simp [hsum_pos.ne', h2M0_pos.ne']
    ring
  have hnum_le : |(waveSpeed M ε - M 0) + (M (ε * ξ) - M 0)| ≤
      (1 / 2) * |iteratedDeriv 2 M 0| * ε ^ 2 + |M (ε * ξ) - M 0| := by
    calc |(waveSpeed M ε - M 0) + (M (ε * ξ) - M 0)|
        ≤ |waveSpeed M ε - M 0| + |M (ε * ξ) - M 0| := abs_add_le _ _
      _ = (1 / 2) * |iteratedDeriv 2 M 0| * ε ^ 2 + |M (ε * ξ) - M 0| := by
          rw [waveSpeed_sub_M0, abs_neg, abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (sq_nonneg ε)]
  have hden_le : (2 * M 0 * (waveSpeed M ε + M (ε * ξ)))⁻¹ ≤ (2 * M 0 * m₃)⁻¹ :=
    inv_anti₀ (by positivity) (by gcongr; exact hden_ge ε ξ)
  have hpoint : |(waveSpeed M ε + M (ε * ξ))⁻¹ - (2 * M 0)⁻¹| ≤
      (2 * M 0 * m₃)⁻¹ * ((1 / 2) * |iteratedDeriv 2 M 0| * ε ^ 2 + |M (ε * ξ) - M 0|) := by
    rw [hdiff_eq, abs_div, abs_neg, abs_of_pos (mul_pos h2M0_pos hsum_pos), div_eq_inv_mul]
    exact mul_le_mul hden_le hnum_le (abs_nonneg _) (by positivity)
  have hinv_le_one : (1 + ξ ^ 2) ^ (-1 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ξ])
  have hM_step := hM_bound ε ξ
  calc (1 + ξ ^ 2) ^ (-1 : ℝ) * |(waveSpeed M ε + M (ε * ξ))⁻¹ - (2 * M 0)⁻¹|
      ≤ (1 + ξ ^ 2) ^ (-1 : ℝ) *
          ((2 * M 0 * m₃)⁻¹ * ((1 / 2) * |iteratedDeriv 2 M 0| * ε ^ 2 + |M (ε * ξ) - M 0|)) := by
        gcongr
    _ = (2 * M 0 * m₃)⁻¹ *
          ((1 + ξ ^ 2) ^ (-1 : ℝ) * ((1 / 2) * |iteratedDeriv 2 M 0| * ε ^ 2) +
            (1 + ξ ^ 2) ^ (-1 : ℝ) * |M (ε * ξ) - M 0|) := by ring
    _ ≤ (2 * M 0 * m₃)⁻¹ *
          (1 * ((1 / 2) * |iteratedDeriv 2 M 0| * ε ^ 2) + C_M * ε ^ 2) := by
        gcongr
    _ = C * ε ^ 2 := by dsimp [C]; ring

/-- Pointwise symbol form of Corollary 3: for an admissible symbol quadruple,
uniformly for `|ε| ≤ 1` and `ξ ∈ ℝ`,
`(1 + ξ^2)⁻¹ * |(ω_ε + M(ε ξ))⁻¹ - (2 M(0))⁻¹| ≤ C * |ε| ^ ((3 - 2 * β) / (2 - β))`. -/
theorem inv_waveSpeed_add_symbol_bessel_bound
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ C ≥ 0, ∀ ε : ℝ, |ε| ≤ 1 → ∀ ξ : ℝ,
      (1 + ξ ^ 2) ^ (-1 : ℝ) * |(waveSpeed M ε + M (ε * ξ))⁻¹ - (2 * M 0)⁻¹| ≤
        C * |ε| ^ ((3 - 2 * β) / (2 - β)) := by
  obtain ⟨C, hC, hsq⟩ := inv_waveSpeed_add_symbol_bessel_bound_sq h
  refine ⟨C, hC, fun ε hε ξ ↦ (hsq ε ξ).trans ?_⟩
  gcongr
  exact abs_rpow_sq_le_of_abs_le_one h.beta_lt_one hε

/-! ### Stefanov–Wright resolvent estimate (Lemma 3) -/

/-- Quadratic upper bound on `M(t) - M(0)` for `|t| ≤ ξ₁` when `M` is even, `C^3` on `[-ξ₁, ξ₁]`,
and `M'' ≤ m₂` within `[-ξ₁, ξ₁]`. -/
private lemma sub_M_ge_of_second_deriv_le {M : ℝ → ℝ} {ξ₁ m₂ t : ℝ}
    (hEven : Function.Even M) (hξ₁ : 0 < ξ₁)
    (hM3 : ContDiffOn ℝ 3 M (Icc (-ξ₁) ξ₁))
    (hm₂ : ∀ x ∈ Icc (-ξ₁) ξ₁, iteratedDerivWithin 2 M (Icc (-ξ₁) ξ₁) x ≤ m₂)
    (ht : t ∈ Icc (-ξ₁) ξ₁) :
    (-m₂ / 2) * t ^ 2 ≤ M 0 - M t := by
  by_cases ht0 : t = 0
  · subst ht0
    simp
  · have h0_Icc : (0 : ℝ) ∈ Icc (-ξ₁) ξ₁ := ⟨by linarith, hξ₁.le⟩
    have hsub : uIcc 0 t ⊆ Icc (-ξ₁) ξ₁ := uIcc_subset_Icc h0_Icc ht
    have hsub_o : uIoo 0 t ⊆ Ioo (-ξ₁) ξ₁ := fun x hx ↦ by
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · rw [uIoo_of_ge hneg.le] at hx
        exact ⟨lt_of_le_of_lt ht.1 hx.1, lt_of_lt_of_le hx.2 hξ₁.le⟩
      · rw [uIoo_of_le hpos.le] at hx
        exact ⟨lt_trans (by linarith) hx.1, lt_of_lt_of_le hx.2 ht.2⟩
    have hM2 : ContDiffOn ℝ (1 + 1 : ℕ) M (uIcc 0 t) :=
      (hM3.mono hsub).of_le (by norm_num)
    obtain ⟨c, hc_uIoo, hTaylor⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := 0) (x := t) (n := 1)
        (Ne.symm ht0) hM2
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-ξ₁) ξ₁ := ⟨by linarith, hξ₁⟩
    have hu_uIcc : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc (Ne.symm ht0)
    have hcd1_0 : ContDiffAt ℝ 1 M 0 :=
      (contDiffAt_of_contDiffOn_Icc hM3 h0_Ioo).of_le (by norm_num)
    have hP1 : taylorWithinEval M 1 (uIcc 0 t) 0 t = M 0 := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval]
      have h1 : iteratedDerivWithin 1 M (uIcc 0 t) 0 = deriv M 0 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu_uIcc hcd1_0 left_mem_uIcc, iteratedDeriv_one]
      rw [h1, deriv_even_zero hEven]
      simp
    rw [hP1] at hTaylor
    have hc_Ioo : c ∈ Ioo (-ξ₁) ξ₁ := hsub_o hc_uIoo
    have hc_Icc : c ∈ Icc (-ξ₁) ξ₁ := Ioo_subset_Icc_self hc_Ioo
    have hMc : iteratedDeriv 2 M c ≤ m₂ := by
      rw [← iteratedDerivWithin_eq_iteratedDeriv_Ioo hξ₁ (hM3.of_le (by norm_num)) hc_Ioo]
      exact hm₂ c hc_Icc
    have hfact : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfact, sub_zero] at hTaylor
    have hsq : 0 ≤ t ^ 2 := sq_nonneg t
    have hle : M t - M 0 ≤ m₂ * t ^ 2 / 2 := by
      rw [hTaylor]
      gcongr
    linarith

/-- Fourth-order Taylor remainder bound for an even `C^{3,1}` function on `[-ξ₁, ξ₁]`:
`|M(t) - M(0) - (1/2) M''(0) t^2| ≤ (L₃ / 6) * t^4`. -/
private lemma taylor_fourth_order_bound {M : ℝ → ℝ} {ξ₁ : ℝ} {L₃ : NNReal} {t : ℝ}
    (hEven : Function.Even M) (hξ₁ : 0 < ξ₁)
    (hM3 : ContDiffOn ℝ 3 M (Icc (-ξ₁) ξ₁))
    (hLip : LipschitzOnWith L₃ (iteratedDerivWithin 3 M (Icc (-ξ₁) ξ₁)) (Icc (-ξ₁) ξ₁))
    (ht : t ∈ Icc (-ξ₁) ξ₁) :
    |M t - M 0 - (1 / 2) * iteratedDeriv 2 M 0 * t ^ 2| ≤ ((L₃ : ℝ) / 6) * t ^ 4 := by
  by_cases ht0 : t = 0
  · subst ht0
    simp
  · have h0_Icc : (0 : ℝ) ∈ Icc (-ξ₁) ξ₁ := ⟨by linarith, hξ₁.le⟩
    have hsub : uIcc 0 t ⊆ Icc (-ξ₁) ξ₁ := uIcc_subset_Icc h0_Icc ht
    have hsub_o : uIoo 0 t ⊆ Ioo (-ξ₁) ξ₁ := fun x hx ↦ by
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · rw [uIoo_of_ge hneg.le] at hx
        exact ⟨lt_of_le_of_lt ht.1 hx.1, lt_of_lt_of_le hx.2 hξ₁.le⟩
      · rw [uIoo_of_le hpos.le] at hx
        exact ⟨lt_trans (by linarith) hx.1, lt_of_lt_of_le hx.2 ht.2⟩
    have hM3' : ContDiffOn ℝ (2 + 1 : ℕ) M (uIcc 0 t) := hM3.mono hsub
    obtain ⟨c, hc_uIoo, hTaylor⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := 0) (x := t) (n := 2)
        (Ne.symm ht0) hM3'
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-ξ₁) ξ₁ := ⟨by linarith, hξ₁⟩
    have hu_uIcc : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc (Ne.symm ht0)
    have hcd2_0 : ContDiffAt ℝ 2 M 0 :=
      (contDiffAt_of_contDiffOn_Icc hM3 h0_Ioo).of_le (by norm_num)
    have hcd1_0 : ContDiffAt ℝ 1 M 0 := hcd2_0.of_le (by norm_num)
    have hP2 : taylorWithinEval M 2 (uIcc 0 t) 0 t =
        M 0 + (1 / 2) * iteratedDeriv 2 M 0 * t ^ 2 := by
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
      have h1 : iteratedDerivWithin 1 M (uIcc 0 t) 0 = deriv M 0 := by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu_uIcc hcd1_0 left_mem_uIcc, iteratedDeriv_one]
      have h2 : iteratedDerivWithin 2 M (uIcc 0 t) 0 = iteratedDeriv 2 M 0 :=
        iteratedDerivWithin_eq_iteratedDeriv hu_uIcc hcd2_0 left_mem_uIcc
      rw [h1, h2, deriv_even_zero hEven]
      simp [Nat.factorial]
      ring
    rw [hP2] at hTaylor
    have hfact : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfact, sub_zero] at hTaylor
    have hEq : M t - M 0 - (1 / 2) * iteratedDeriv 2 M 0 * t ^ 2 =
        iteratedDeriv 3 M c * t ^ 3 / 6 := by
      linarith
    have hc_Ioo : c ∈ Ioo (-ξ₁) ξ₁ := hsub_o hc_uIoo
    have hc_Icc : c ∈ Icc (-ξ₁) ξ₁ := Ioo_subset_Icc_self hc_Ioo
    have hc_abs : |c| ≤ |t| := by
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · rw [uIoo_of_ge hneg.le] at hc_uIoo
        rw [abs_le, abs_of_neg hneg]
        constructor <;> linarith [hc_uIoo.1, hc_uIoo.2]
      · rw [uIoo_of_le hpos.le] at hc_uIoo
        rw [abs_le, abs_of_pos hpos]
        constructor <;> linarith [hc_uIoo.1, hc_uIoo.2]
    have hM3_c : |iteratedDeriv 3 M c| ≤ (L₃ : ℝ) * |t| := by
      have hdist := hLip.dist_le_mul c hc_Icc 0 h0_Icc
      have hc_eq := iteratedDerivWithin_eq_iteratedDeriv_Ioo hξ₁ hM3 hc_Ioo
      have h0_eq := iteratedDerivWithin_eq_iteratedDeriv_Ioo hξ₁ hM3 h0_Ioo
      rw [Real.dist_eq, Real.dist_eq, hc_eq, h0_eq, iteratedDeriv_three_even_zero hEven,
        sub_zero, sub_zero] at hdist
      calc |iteratedDeriv 3 M c|
          ≤ (L₃ : ℝ) * |c| := hdist
        _ ≤ (L₃ : ℝ) * |t| := by gcongr
    rw [hEq, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc |iteratedDeriv 3 M c| * |t| ^ 3 / 6
        ≤ ((L₃ : ℝ) * |t|) * |t| ^ 3 / 6 := by gcongr
      _ = ((L₃ : ℝ) / 6) * |t| ^ 4 := by ring
      _ = ((L₃ : ℝ) / 6) * t ^ 4 := by
          have : |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
          rw [this, sq_abs]
          ring

/-- For an admissible symbol quadruple, `ω_ε - M(ε ξ) > 0` for every `ε ≠ 0` and `ξ ∈ ℝ`. -/
theorem IsAdmissibleSymbolQuadruple.waveSpeed_sub_M_pos
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {ε : ℝ} (hε : ε ≠ 0) (ξ : ℝ) :
    0 < waveSpeed M ε - M (ε * ξ) := by
  have h2_neg : iteratedDeriv 2 M 0 < 0 := h.iteratedDeriv_two_M_zero_neg
  have ha_pos : 0 < -iteratedDeriv 2 M 0 / 2 := by linarith
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  rw [waveSpeed_def]
  by_cases hsmall : |ε * ξ| ≤ ξ₁
  · obtain ⟨m₂, hm₂, hM2_le⟩ := h.exists_sup_second_deriv_M_lt_zero
    have hsub := sub_M_ge_of_second_deriv_le h.even_M h.xi1_pos h.contDiffOn_M hM2_le
      (abs_le.mp hsmall)
    have hm2_neg : 0 < -m₂ / 2 := by linarith
    have hnonneg : 0 ≤ (-m₂ / 2) * (ε * ξ) ^ 2 := by positivity
    nlinarith
  · push Not at hsmall
    obtain ⟨m₁, hm₁, houter⟩ := h.exists_sup_outer_lt_M0
    have hle := houter (ε * ξ) hsmall.le
    nlinarith

/-- Uniform Stefanov–Wright resolvent estimate (Lemma 3): for an
admissible symbol quadruple, there exists `C > 0` such that for every `ε ≠ 0` and every `ξ ∈ ℝ`,
`|ε^2 / (ω_ε - M(ε ξ)) + 2 / (M''(0) * (1 + ξ^2))| ≤ C * ε^2`. -/
theorem stefanov_wright_resolvent_bound
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (h : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    ∃ C > 0, ∀ ε : ℝ, ε ≠ 0 → ∀ ξ : ℝ,
      |ε ^ 2 / (waveSpeed M ε - M (ε * ξ)) + 2 / (iteratedDeriv 2 M 0 * (1 + ξ ^ 2))| ≤
        C * ε ^ 2 := by
  obtain ⟨L₃, hLip⟩ := h.exists_lipschitzOnWith_iteratedDeriv_three_M
  obtain ⟨m₁, hm₁, houter⟩ := h.exists_sup_outer_lt_M0
  obtain ⟨m₂, hm₂, hM2_le⟩ := h.exists_sup_second_deriv_M_lt_zero
  have hξ₁ : 0 < ξ₁ := h.xi1_pos
  have h2_neg : iteratedDeriv 2 M 0 < 0 := h.iteratedDeriv_two_M_zero_neg
  set a : ℝ := -iteratedDeriv 2 M 0 / 2
  set b : ℝ := -m₂ / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hb_le_a : b ≤ a := by
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-ξ₁) ξ₁ := ⟨by linarith, hξ₁⟩
    have h0 : (0 : ℝ) ∈ Icc (-ξ₁) ξ₁ := Ioo_subset_Icc_self h0_Ioo
    have h0_eq : iteratedDerivWithin 2 M (Icc (-ξ₁) ξ₁) 0 = iteratedDeriv 2 M 0 :=
      iteratedDerivWithin_eq_iteratedDeriv_Ioo hξ₁ (h.contDiffOn_M.of_le (by norm_num)) h0_Ioo
    have := hM2_le 0 h0
    dsimp [a, b]
    linarith
  set C_outer : ℝ := (M 0 - m₁)⁻¹ + (a * ξ₁ ^ 2)⁻¹
  set C_inner : ℝ := (L₃ : ℝ) / (6 * a * b)
  set C : ℝ := max C_outer C_inner
  have hC_outer_pos : 0 < C_outer := by
    dsimp [C_outer]
    have : 0 < M 0 - m₁ := by linarith
    positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC_outer_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun ε hε ξ ↦ ?_⟩
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have h1ξ2_pos : 0 < 1 + ξ ^ 2 := by positivity
  have hd_pos : 0 < waveSpeed M ε - M (ε * ξ) := h.waveSpeed_sub_M_pos hε ξ
  have htarget_eq : 2 / (iteratedDeriv 2 M 0 * (1 + ξ ^ 2)) = -(1 / (a * (1 + ξ ^ 2))) := by
    dsimp [a]
    field_simp [h2_neg.ne, h1ξ2_pos.ne']
  by_cases hsmall : |ε * ξ| ≤ ξ₁
  · -- Inner region `|ε ξ| ≤ ξ₁`: cancel the leading `O(ε^2)` term using `C^{3,1}` Taylor expansion.
    have hd_ge : b * ε ^ 2 * (1 + ξ ^ 2) ≤ waveSpeed M ε - M (ε * ξ) := by
      have hsub := sub_M_ge_of_second_deriv_le h.even_M hξ₁ h.contDiffOn_M hM2_le
        (abs_le.mp hsmall)
      have hwd : waveSpeed M ε - M (ε * ξ) = (M 0 - M (ε * ξ)) + a * ε ^ 2 := by
        rw [waveSpeed_def]; dsimp [a]; ring
      rw [hwd]
      have hsub' : b * (ε * ξ) ^ 2 ≤ M 0 - M (ε * ξ) := hsub
      have hba : b * ε ^ 2 ≤ a * ε ^ 2 := mul_le_mul_of_nonneg_right hb_le_a hε2_pos.le
      nlinarith
    have hrem := taylor_fourth_order_bound h.even_M hξ₁ h.contDiffOn_M hLip (abs_le.mp hsmall)
    have hdiff_eq :
        ε ^ 2 / (waveSpeed M ε - M (ε * ξ)) + 2 / (iteratedDeriv 2 M 0 * (1 + ξ ^ 2)) =
          (M (ε * ξ) - M 0 - (1 / 2) * iteratedDeriv 2 M 0 * (ε * ξ) ^ 2) /
            ((waveSpeed M ε - M (ε * ξ)) * (a * (1 + ξ ^ 2))) := by
      rw [htarget_eq, ← sub_eq_add_neg]
      have hden1 : waveSpeed M ε - M (ε * ξ) ≠ 0 := hd_pos.ne'
      have hden2 : a * (1 + ξ ^ 2) ≠ 0 := (mul_pos ha_pos h1ξ2_pos).ne'
      field_simp [hden1, hden2]
      rw [waveSpeed_def]
      dsimp [a]
      ring
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hd_pos (mul_pos ha_pos h1ξ2_pos))]
    have hden_ge : a * b * ε ^ 2 * (1 + ξ ^ 2) ^ 2 ≤
        (waveSpeed M ε - M (ε * ξ)) * (a * (1 + ξ ^ 2)) := by
      calc a * b * ε ^ 2 * (1 + ξ ^ 2) ^ 2
          = (b * ε ^ 2 * (1 + ξ ^ 2)) * (a * (1 + ξ ^ 2)) := by ring
        _ ≤ (waveSpeed M ε - M (ε * ξ)) * (a * (1 + ξ ^ 2)) := by gcongr
    have hden_ge_pos : 0 < a * b * ε ^ 2 * (1 + ξ ^ 2) ^ 2 := by positivity
    have hξ4_le : ξ ^ 4 ≤ (1 + ξ ^ 2) ^ 2 := by
      have : 0 ≤ 1 + 2 * ξ ^ 2 := by positivity
      nlinarith
    calc |M (ε * ξ) - M 0 - (1 / 2) * iteratedDeriv 2 M 0 * (ε * ξ) ^ 2| /
            ((waveSpeed M ε - M (ε * ξ)) * (a * (1 + ξ ^ 2)))
        ≤ (((L₃ : ℝ) / 6) * (ε * ξ) ^ 4) / (a * b * ε ^ 2 * (1 + ξ ^ 2) ^ 2) := by
          exact div_le_div₀ (by positivity) hrem hden_ge_pos hden_ge
      _ = C_inner * ε ^ 2 * (ξ ^ 4 / (1 + ξ ^ 2) ^ 2) := by
          dsimp [C_inner]
          field_simp [ha_pos.ne', hb_pos.ne', hε2_pos.ne', h1ξ2_pos.ne']
      _ ≤ C_inner * ε ^ 2 * 1 := by
          gcongr
          rw [div_le_one (sq_pos_of_pos h1ξ2_pos)]
          exact hξ4_le
      _ = C_inner * ε ^ 2 := mul_one _
      _ ≤ C * ε ^ 2 := by gcongr; exact le_max_right _ _
  · -- Outer region `|ε ξ| > ξ₁`: bound each of the two terms individually by `O(ε^2)`.
    push Not at hsmall
    have hM_le : M (ε * ξ) ≤ m₁ := houter (ε * ξ) hsmall.le
    have hgap_pos : 0 < M 0 - m₁ := by linarith
    have hd_ge : M 0 - m₁ ≤ waveSpeed M ε - M (ε * ξ) := by
      have hwd : waveSpeed M ε - M (ε * ξ) = (M 0 - M (ε * ξ)) + a * ε ^ 2 := by
        rw [waveSpeed_def]; dsimp [a]; ring
      rw [hwd]
      nlinarith
    have hterm1 : |ε ^ 2 / (waveSpeed M ε - M (ε * ξ))| ≤ (M 0 - m₁)⁻¹ * ε ^ 2 := by
      rw [abs_of_pos (div_pos hε2_pos hd_pos), div_eq_inv_mul]
      gcongr
    have hξ2_ge : ξ₁ ^ 2 / ε ^ 2 ≤ ξ ^ 2 := by
      rw [div_le_iff₀ hε2_pos]
      have hsq : ξ₁ ^ 2 ≤ |ε * ξ| ^ 2 := by
        have hle : ξ₁ ≤ |ε * ξ| := hsmall.le
        nlinarith
      rw [sq_abs] at hsq
      nlinarith
    have hterm2 : |2 / (iteratedDeriv 2 M 0 * (1 + ξ ^ 2))| ≤ (a * ξ₁ ^ 2)⁻¹ * ε ^ 2 := by
      rw [htarget_eq, abs_neg, abs_of_pos (one_div_pos.mpr (mul_pos ha_pos h1ξ2_pos))]
      rw [inv_mul_eq_div, div_le_div_iff₀ (mul_pos ha_pos h1ξ2_pos) (by positivity), one_mul]
      calc a * ξ₁ ^ 2
          = a * (ξ₁ ^ 2 / ε ^ 2) * ε ^ 2 := by field_simp [hε2_pos.ne']
        _ ≤ a * ξ ^ 2 * ε ^ 2 := by gcongr
        _ ≤ a * (1 + ξ ^ 2) * ε ^ 2 := by gcongr; linarith
        _ = ε ^ 2 * (a * (1 + ξ ^ 2)) := by ring
    calc |ε ^ 2 / (waveSpeed M ε - M (ε * ξ)) + 2 / (iteratedDeriv 2 M 0 * (1 + ξ ^ 2))|
        ≤ |ε ^ 2 / (waveSpeed M ε - M (ε * ξ))| +
            |2 / (iteratedDeriv 2 M 0 * (1 + ξ ^ 2))| := abs_add_le _ _
      _ ≤ (M 0 - m₁)⁻¹ * ε ^ 2 + (a * ξ₁ ^ 2)⁻¹ * ε ^ 2 := add_le_add hterm1 hterm2
      _ = C_outer * ε ^ 2 := by dsimp [C_outer]; ring
      _ ≤ C * ε ^ 2 := by gcongr; exact le_max_left _ _

/-! ### Non-vacuity and non-tautology witnesses -/

private noncomputable def witnessM (ξ : ℝ) : ℝ := (1 + ξ ^ 2) ^ (-(1 / 2 : ℝ))

private lemma witnessM_even : Function.Even witnessM := by
  intro ξ
  simp [witnessM]

private lemma witnessM_zero : witnessM 0 = 1 := by
  simp [witnessM]

private lemma witnessM_pos (ξ : ℝ) : 0 < witnessM ξ := by
  dsimp [witnessM]
  positivity

private lemma witnessM_hasDerivAt (ξ : ℝ) :
    HasDerivAt witnessM (-ξ * (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ))) ξ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * ξ) ξ := by
    simpa using (hasDerivAt_pow 2 ξ).const_add 1
  have h2 := h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by positivity))
  change HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) _ ξ
  convert h2 using 1
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp]
  ring

private lemma witnessM_deriv (ξ : ℝ) :
    deriv witnessM ξ = -ξ * (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) :=
  (witnessM_hasDerivAt ξ).deriv

private lemma witnessM_hasDerivAt_deriv (ξ : ℝ) :
    HasDerivAt (deriv witnessM) ((2 * ξ ^ 2 - 1) * (1 + ξ ^ 2) ^ (-(5 / 2 : ℝ))) ξ := by
  have hfun : deriv witnessM = fun t : ℝ ↦ -t * (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) :=
    funext witnessM_deriv
  rw [hfun]
  have ha : HasDerivAt (fun t : ℝ ↦ -t) (-1) ξ := (hasDerivAt_id ξ).neg
  have hb1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * ξ) ξ := by
    simpa using (hasDerivAt_pow 2 ξ).const_add 1
  have hb := hb1.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (by positivity))
  have hprod := ha.mul hb
  convert hprod using 1
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  have hexp1 : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
  have hexp2 : (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) = (1 + ξ ^ 2) * (1 + ξ ^ 2) ^ (-(5 / 2 : ℝ)) := by
    conv_lhs => rw [show -(3 / 2 : ℝ) = 1 + (-(5 / 2 : ℝ)) by norm_num]
    rw [Real.rpow_add hpos, Real.rpow_one]
  rw [hexp1, hexp2]
  ring

private lemma witnessM_iteratedDeriv_two (ξ : ℝ) :
    iteratedDeriv 2 witnessM ξ = (2 * ξ ^ 2 - 1) * (1 + ξ ^ 2) ^ (-(5 / 2 : ℝ)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (witnessM_hasDerivAt_deriv ξ).deriv

private lemma witnessM_contDiff : ContDiff ℝ 4 witnessM := by
  have h1 : ContDiff ℝ 4 (fun t : ℝ ↦ 1 + t ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  exact h1.rpow_const_of_ne (fun t ↦ by positivity)

/-- Non-vacuity witness: the smooth symbol quadruple
`M(ξ) = (1 + ξ^2)^{-1/2}`, `F(ξ) = 1/2`, `G(ξ) = 1`, `H(ξ) = 1` satisfies
`IsAdmissibleSymbolQuadruple` with `ξ₁ = 1/2`, `β = 0`, `sₕ = 0`. -/
theorem exists_isAdmissibleSymbolQuadruple :
    ∃ M F G H : ℝ → ℝ, ∃ ξ₁ β sₕ : ℝ,
      IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ := by
  refine ⟨witnessM, fun _ ↦ (1 / 2 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ (1 : ℝ),
    1 / 2, 0, 0, ?_⟩
  rw [isAdmissibleSymbolQuadruple_iff]
  have hu : UniqueDiffOn ℝ (Icc (-(1 / 2 : ℝ)) (1 / 2)) := uniqueDiffOn_Icc (by norm_num)
  have hMdiff : Differentiable ℝ witnessM := fun ξ ↦ (witnessM_hasDerivAt ξ).differentiableAt
  have hM3 : ContDiffOn ℝ 3 witnessM (Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    (witnessM_contDiff.of_le (by norm_num)).contDiffOn
  have hM3_lip : ∃ L₃ : NNReal,
      LipschitzOnWith L₃ (iteratedDerivWithin 3 witnessM (Icc (-(1 / 2 : ℝ)) (1 / 2)))
        (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    have hdiff3 : Differentiable ℝ (iteratedDeriv 3 witnessM) :=
      witnessM_contDiff.differentiable_iteratedDeriv 3 (by norm_num)
    have hcont4 : Continuous (iteratedDeriv 4 witnessM) :=
      witnessM_contDiff.continuous_iteratedDeriv' 4
    have hne : (Icc (-(1 / 2 : ℝ)) (1 / 2)).Nonempty := ⟨0, by norm_num, by norm_num⟩
    obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont4.continuousOn.norm
    have hlip_amb : LipschitzOnWith ‖iteratedDeriv 4 witnessM ξ₀‖₊ (iteratedDeriv 3 witnessM)
        (Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
      (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hdiff3 x) fun x hx ↦ by
        change ‖deriv (iteratedDeriv 3 witnessM) x‖ ≤ ‖iteratedDeriv 4 witnessM ξ₀‖
        rw [← iteratedDeriv_succ]
        exact hmax hx
    refine ⟨‖iteratedDeriv 4 witnessM ξ₀‖₊, fun x hx y hy ↦ ?_⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
        (witnessM_contDiff.contDiffAt.of_le (by norm_num)) hx,
      iteratedDerivWithin_eq_iteratedDeriv hu
        (witnessM_contDiff.contDiffAt.of_le (by norm_num)) hy]
    exact hlip_amb hx hy
  have hM_outer : ∃ m₁ < witnessM 0, ∀ ξ, (1 / 2 : ℝ) ≤ |ξ| → witnessM ξ ≤ m₁ := by
    refine ⟨(5 / 4 : ℝ) ^ (-(1 / 2 : ℝ)), ?_, fun ξ hξ ↦ ?_⟩
    · rw [witnessM_zero]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    · dsimp [witnessM]
      have hsq : (1 / 4 : ℝ) ≤ ξ ^ 2 := by
        have h1 : (1 / 2 : ℝ) ^ 2 ≤ |ξ| ^ 2 := by gcongr
        rw [sq_abs] at h1
        linarith
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
  have hM_sec : ∃ m₂ < 0, ∀ ξ ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      iteratedDerivWithin 2 witnessM (Icc (-(1 / 2 : ℝ)) (1 / 2)) ξ ≤ m₂ := by
    have hpos54 : 0 < (5 / 4 : ℝ) ^ (-(5 / 2 : ℝ)) := by positivity
    refine ⟨-(1 / 2 : ℝ) * (5 / 4 : ℝ) ^ (-(5 / 2 : ℝ)), by linarith, fun ξ hξ ↦ ?_⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      (witnessM_contDiff.contDiffAt.of_le (by norm_num)) hξ, witnessM_iteratedDeriv_two]
    have hξ2 : ξ ^ 2 ≤ 1 / 4 := by
      have habs : |ξ| ≤ 1 / 2 := abs_le.mpr hξ
      have h1 : |ξ| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
      rw [sq_abs] at h1
      linarith
    have hfac : 2 * ξ ^ 2 - 1 ≤ -(1 / 2 : ℝ) := by linarith
    have hrpow : (5 / 4 : ℝ) ^ (-(5 / 2 : ℝ)) ≤ (1 + ξ ^ 2) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have hrpow_pos : 0 < (1 + ξ ^ 2) ^ (-(5 / 2 : ℝ)) := by positivity
    nlinarith
  have hM_inf : ∃ m₃ > 0, ∀ ξ, m₃ ≤ witnessM ξ + witnessM 0 := by
    refine ⟨1, zero_lt_one, fun ξ ↦ ?_⟩
    rw [witnessM_zero]
    linarith [witnessM_pos ξ]
  have hderiv_bound : ∃ C₁ ≥ 0, ∀ ξ,
      |deriv witnessM ξ| ≤ C₁ * (1 + ξ ^ 2) ^ ((0 : ℝ) / 2) ∧
      |deriv (fun _ : ℝ ↦ (1 / 2 : ℝ)) ξ| ≤ C₁ * (1 + ξ ^ 2) ^ ((0 : ℝ) / 2) ∧
      |deriv (fun _ : ℝ ↦ (1 : ℝ)) ξ| ≤ C₁ * (1 + ξ ^ 2) ^ ((0 : ℝ) / 2) ∧
      |deriv (fun _ : ℝ ↦ (1 : ℝ)) ξ| ≤ C₁ * (1 + ξ ^ 2) ^ ((0 : ℝ) / 2) := by
    refine ⟨1, zero_le_one, fun ξ ↦ ?_⟩
    simp only [zero_div, Real.rpow_zero, mul_one, deriv_const, abs_zero, zero_le_one, and_true]
    have hrpow_pos : 0 < (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) := by positivity
    rw [witnessM_deriv, abs_mul, abs_neg, abs_of_pos hrpow_pos]
    have hξ_le : |ξ| ≤ (1 + ξ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hpos : 0 < 1 + ξ ^ 2 := by positivity
    calc |ξ| * (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ))
        ≤ (1 + ξ ^ 2) ^ (1 / 2 : ℝ) * (1 + ξ ^ 2) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = (1 + ξ ^ 2) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add hpos]
          congr 1
          norm_num
      _ ≤ 1 := by
          rw [Real.rpow_neg_one]
          exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ξ])
  have hgamma_ne : gamma witnessM (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) ≠ 0 := by
    rw [gamma_def, witnessM_iteratedDeriv_two]
    norm_num
  refine ⟨witnessM_even, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    by norm_num, by norm_num, le_rfl, hM3, hM3_lip, hM_outer, hM_sec, hM_inf,
    hMdiff, differentiable_const _, differentiable_const _, differentiable_const _,
    hderiv_bound,
    fun ξ _ ↦ by simp [differentiableWithinAt_const],
    ⟨0, le_rfl, fun ξ _ ↦ by simp⟩,
    ⟨1, zero_le_one, fun _ ↦ by norm_num⟩,
    ⟨1, zero_le_one, fun _ ↦ by simp⟩,
    hgamma_ne⟩

/-- Non-tautology witness: constant symbols fail `IsAdmissibleSymbolQuadruple` (since `M'' = 0`
violates `sup_{|ξ| ≤ ξ₁} M''(ξ) < 0` and `γ = 0`). -/
theorem exists_not_isAdmissibleSymbolQuadruple :
    ∃ M F G H : ℝ → ℝ, ∃ ξ₁ β sₕ : ℝ,
      ¬ IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 1, 0, 0, fun h ↦ ?_⟩
  have hneg := h.iteratedDeriv_two_M_zero_neg
  simp [iteratedDeriv_succ, deriv_const] at hneg

end Papers.arxiv_2011_09543

end
