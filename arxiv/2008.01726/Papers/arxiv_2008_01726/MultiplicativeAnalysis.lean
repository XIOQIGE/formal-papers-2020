module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisiana X. Cundin, "General Solution For
   Generalised Newell-Whitehead-Segel Equations", arXiv:2008.01726 (v1),
   https://arxiv.org/abs/2008.01726v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_01726.Defs
public import Papers.arxiv_2008_01726.MultiplicativeNWS
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytical Properties of the Multiplicative NWS and Fisher Solutions

Formalizes the Section 3 and Section 3.1 analytical properties in Luisiana X. Cundin,
*General Solution For Generalised Newell-Whitehead-Segel Equations* (`arXiv:2008.01726v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2008_01726.intervalIntegrable_rootedMultiplicativeKernelH_two`,
  `Papers.arxiv_2008_01726.rootedMultiplicativeKernelH_two_integral_eq`,
  `Papers.arxiv_2008_01726.rootedMultiplicativeKernelH_two_tendsto_lowerIncompleteGamma`, and
  `Papers.arxiv_2008_01726.rootedMultiplicativeKernelH_two_tendsto_erf`:
  Convergence on $[0, t]$, incomplete gamma evaluation, and `TauCeti.Real.erf` limit as
  $t_0 \to 0^+$ for the $p = 2$ kernel `rootedMultiplicativeKernelH` (Section 3, lines 725–744).
- `Papers.arxiv_2008_01726.not_intervalIntegrable_rootedMultiplicativeKernelH_of_three_le`,
  `Papers.arxiv_2008_01726.intervalIntegrable_unrootedMultiplicativeKernelH_two`,
  `Papers.arxiv_2008_01726.unrootedMultiplicativeKernelH_two_integral_eq`,
  `Papers.arxiv_2008_01726.unrootedMultiplicativeKernelH_two_tendsto_erf`, and
  `Papers.arxiv_2008_01726.not_intervalIntegrable_unrootedMultiplicativeKernelH_of_three_le`:
  Dichotomy at $t = 0$ between $p = 2$ integrability and $p \ge 3$ divergence for both the rooted
  kernel `rootedMultiplicativeKernelH` and the unrooted kernel `unrootedMultiplicativeKernelH`
  (Section 3, eq. lines 730 and 825).
- `Papers.arxiv_2008_01726.unrootedMultiplicativeKernelH_pos_of_eps_nonpos`,
  `Papers.arxiv_2008_01726.unrootedMultiplicativeKernelH_rpow_le`,
  `Papers.arxiv_2008_01726.tendsto_unrootedMultiplicativeKernelH_rpow_atTop`,
  `Papers.arxiv_2008_01726.tendsto_unrootedMultiplicativeKernelH_rpow_prod_atTop`, and
  `Papers.arxiv_2008_01726.tendsto_log_unrootedMultiplicativeKernelH_rpow_prod_atTop`:
  Positivity, uniform-in-$p$ exponential decay bounds, and asymptotic vanishing of $h^{1/(1-p)}$
  as $t \to \infty$ and jointly as $\{p, t\} \to \infty$ for Corollary `\ref{alter}` (Section 3,
  lines 843–855).
- `Papers.arxiv_2008_01726.fisher_positive_selection_unbounded` and
  `Papers.arxiv_2008_01726.fisher_positive_selection_unbounded_at`: Divergence to $+\infty$ as
  $t \to \infty$ of the constant-allele Fisher solution $G(x, t) e^{w t}$ for positive selection
  $w > 0$, witnessing failure of the maximum principle (Section 3.1, line 879).

## Source correspondence

Corresponds to `2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`
(`arXiv:2008.01726v1`), Section 3 (lines 725–744, 821–856) and Section 3.1 (lines 874–880),
building on the repaired kernels `rootedMultiplicativeKernelH` and `unrootedMultiplicativeKernelH`
from `Papers/arxiv_2008_01726/MultiplicativeNWS.lean`.
-/

namespace Papers.arxiv_2008_01726

open MeasureTheory Real Set Filter
open scoped Topology

public section

/-! ### Part 1: Convergent `p = 2` Incomplete Gamma & `erf` Evaluation -/

private theorem intervalIntegrable_exp_mul_neg_half (a c₁ c₂ : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ Real.exp (a * τ) * τ ^ (-(1 / 2 : ℝ))) volume c₁ c₂ := by
  have hr : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
  have hint := intervalIntegral.intervalIntegrable_rpow' hr (a := c₁) (b := c₂)
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp (a * τ)) := by fun_prop
  exact (hint.mul_continuousOn hcont.continuousOn).congr fun τ _ ↦ mul_comm _ _

private theorem integral_exp_neg_mul_neg_half_eq {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, Real.exp (-a * τ) * τ ^ (-(1 / 2 : ℝ))) =
        (√a)⁻¹ * TauCeti.lowerIncompleteGamma (1 / 2) (a * t) ∧
      (∫ τ in (0 : ℝ)..t, Real.exp (-a * τ) * τ ^ (-(1 / 2 : ℝ))) =
        √(π / a) * TauCeti.Real.erf (√(a * t)) := by
  have hcongr : EqOn (fun τ : ℝ ↦ Real.exp (-a * τ) * τ ^ (-(1 / 2 : ℝ)))
      (fun τ : ℝ ↦ √a * ((a * τ) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(a * τ)))) (Set.uIoc 0 t) := by
    intro τ hτ
    rw [Set.uIoc_of_le ht] at hτ
    have hτ_pos : 0 < τ := hτ.1
    dsimp only
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.mul_rpow ha.le hτ_pos.le,
      Real.sqrt_eq_rpow a]
    have ha_pow : a ^ (1 / 2 : ℝ) * a ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
    calc
      Real.exp (-a * τ) * τ ^ (-(1 / 2 : ℝ)) =
          (a ^ (1 / 2 : ℝ) * a ^ (-(1 / 2 : ℝ))) *
            (Real.exp (-a * τ) * τ ^ (-(1 / 2 : ℝ))) := by rw [ha_pow, one_mul]
      _ = a ^ (1 / 2 : ℝ) *
            (a ^ (-(1 / 2 : ℝ)) * τ ^ (-(1 / 2 : ℝ)) * Real.exp (-(a * τ))) := by ring
  have hint_gamma :
      (∫ τ in (0 : ℝ)..t, Real.exp (-a * τ) * τ ^ (-(1 / 2 : ℝ))) =
        (√a)⁻¹ * TauCeti.lowerIncompleteGamma (1 / 2) (a * t) := by
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (c := a) ha.ne'
        (f := fun u : ℝ ↦ u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-u)),
      mul_zero, smul_eq_mul, ← mul_assoc,
      ← TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg ha.le ht)]
    have hsqrt_inv : √a * a⁻¹ = (√a)⁻¹ := by
      have ha_sq : a = √a * √a := (Real.mul_self_sqrt ha.le).symm
      have hsq_ne : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      conv_lhs => rhs; rw [ha_sq]
      field_simp
    rw [hsqrt_inv]
  refine ⟨hint_gamma, ?_⟩
  have herf : TauCeti.lowerIncompleteGamma (1 / 2) (a * t) =
      √π * TauCeti.Real.erf (√(a * t)) := by
    have hreg := TauCeti.regularizedGamma_eq_div (1 / 2) (a * t)
    rw [Real.Gamma_one_half_eq] at hreg
    have hsqrt_pi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hlow : TauCeti.lowerIncompleteGamma (1 / 2) (a * t) =
        √π * TauCeti.regularizedGamma (1 / 2) (a * t) := by
      field_simp at hreg
      linarith
    rw [hlow, TauCeti.Real.erf_eq_regularizedGamma_half_sq (Real.sqrt_nonneg (a * t)),
      Real.sq_sqrt (mul_nonneg ha.le ht)]
  rw [hint_gamma, herf, Real.sqrt_div Real.pi_nonneg]
  ring

private theorem tendsto_integral_left_nhdsGT_zero {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hg : IntervalIntegrable g volume 0 t) :
    Tendsto (fun t₀ : ℝ ↦ ∫ τ in t₀..t, g τ) (𝓝[>] 0) (𝓝 (∫ τ in (0 : ℝ)..t, g τ)) := by
  have hcont : ContinuousOn (fun t₀ : ℝ ↦ ∫ τ in (0 : ℝ)..t₀, g τ) (Set.uIcc 0 t) :=
    intervalIntegral.continuousOn_primitive_interval' hg Set.left_mem_uIcc
  have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.uIcc 0 t] 0 := by
    refine nhdsWithin_le_iff.mpr ?_
    rw [Set.uIcc_of_le ht.le]
    have hIoo : Set.Ioo (0 : ℝ) t ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds ht)
    exact mem_of_superset hIoo Set.Ioo_subset_Icc_self
  have htend0 : Tendsto (fun t₀ : ℝ ↦ ∫ τ in (0 : ℝ)..t₀, g τ) (𝓝[>] 0) (𝓝 0) := by
    have hlim0 : Tendsto (fun t₀ : ℝ ↦ ∫ τ in (0 : ℝ)..t₀, g τ) (𝓝[Set.uIcc 0 t] 0)
        (𝓝 (∫ τ in (0 : ℝ)..(0 : ℝ), g τ)) :=
      hcont (0 : ℝ) Set.left_mem_uIcc
    rw [intervalIntegral.integral_same] at hlim0
    exact hlim0.mono_left hnhds
  have heq : ∀ᶠ t₀ : ℝ in 𝓝[>] 0,
      ∫ τ in t₀..t, g τ = (∫ τ in (0 : ℝ)..t, g τ) - ∫ τ in (0 : ℝ)..t₀, g τ := by
    have hIoo : Set.Ioo (0 : ℝ) t ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds ht)
    filter_upwards [hIoo] with t₀ ht₀
    have hg₀ : IntervalIntegrable g volume 0 t₀ := by
      refine hg.mono_set ?_
      rw [Set.uIcc_of_le ht.le, Set.uIcc_of_le ht₀.1.le]
      exact Set.Icc_subset_Icc_right ht₀.2.le
    exact (intervalIntegral.integral_interval_sub_left hg hg₀).symm
  have hsub : Tendsto (fun t₀ : ℝ ↦ (∫ τ in (0 : ℝ)..t, g τ) - ∫ τ in (0 : ℝ)..t₀, g τ)
      (𝓝[>] 0) (𝓝 (∫ τ in (0 : ℝ)..t, g τ)) := by
    simpa using tendsto_const_nhds.sub htend0
  exact hsub.congr' (heq.mono fun _ h ↦ h.symm)

/-- For `p = 2`, the integrand in `rootedMultiplicativeKernelH` is `IntervalIntegrable` on
`0..t` for any `b t : ℝ`. -/
theorem intervalIntegrable_rootedMultiplicativeKernelH_two (b t : ℝ) :
    IntervalIntegrable
      (fun τ : ℝ ↦ Real.exp (-2 * (2 - 1) * b * τ) * τ ^ (-(((2 : ℝ) - 1) / 2)))
      volume 0 t := by
  have hfun : (fun τ : ℝ ↦ Real.exp (-2 * (2 - 1) * b * τ) * τ ^ (-(((2 : ℝ) - 1) / 2))) =
      fun τ : ℝ ↦ Real.exp ((-2 * b) * τ) * τ ^ (-(1 / 2 : ℝ)) := by
    ext τ; ring_nf
  rw [hfun]
  exact intervalIntegrable_exp_mul_neg_half (-2 * b) 0 t

/-- For `0 < b` and `0 ≤ t`, the `p = 2` kernel integral evaluates in terms of
`TauCeti.lowerIncompleteGamma (1 / 2) (2 * b * t)` and `TauCeti.Real.erf (√(2 * b * t))`. -/
theorem rootedMultiplicativeKernelH_two_integral_eq {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, Real.exp (-2 * b * τ) * τ ^ (-(1 / 2 : ℝ))) =
        (√(2 * b))⁻¹ * TauCeti.lowerIncompleteGamma (1 / 2) (2 * b * t) ∧
      (∫ τ in (0 : ℝ)..t, Real.exp (-2 * b * τ) * τ ^ (-(1 / 2 : ℝ))) =
        √(π / (2 * b)) * TauCeti.Real.erf (√(2 * b * t)) := by
  simpa [neg_mul] using integral_exp_neg_mul_neg_half_eq (a := 2 * b) (by positivity) ht

/-- As `t₀ → 0⁺`, `rootedMultiplicativeKernelH D b ε C t₀ 2 t` converges to the closed-form
expression in `TauCeti.lowerIncompleteGamma (1 / 2) (2 * b * t)`. -/
theorem rootedMultiplicativeKernelH_two_tendsto_lowerIncompleteGamma
    (D : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (ε C : ℝ) :
    Tendsto (fun t₀ ↦ rootedMultiplicativeKernelH D b ε C t₀ 2 t) (𝓝[>] 0)
      (𝓝 (Real.exp (2 * b * t) * t ^ (1 / 4 : ℝ) *
        (C - ε * √2 * (4 * π * D) ^ (-(1 / 4 : ℝ)) * (√(2 * b))⁻¹ *
          TauCeti.lowerIncompleteGamma (1 / 2) (2 * b * t)))) := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-2 * b * τ) * τ ^ (-(1 / 2 : ℝ))
  have hint_t0 : ∀ t₀ : ℝ,
      rootedMultiplicativeKernelH D b ε C t₀ 2 t =
        Real.exp (2 * b * t) * t ^ (1 / 4 : ℝ) *
          (C - ε * √2 * (4 * π * D) ^ (-(1 / 4 : ℝ)) * ∫ τ in t₀..t, g τ) := by
    intro t₀
    rw [rootedMultiplicativeKernelH_apply]
    have hfun : (fun τ : ℝ ↦ Real.exp (-((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * b * τ) *
        τ ^ (-((((2 : ℕ) : ℝ) - 1) / 2))) = g := by
      ext τ; dsimp only [g]; push_cast; norm_num
    rw [hfun]
    push_cast
    norm_num
  simp_rw [hint_t0]
  have hlim : Tendsto (fun t₀ : ℝ ↦ ∫ τ in t₀..t, g τ) (𝓝[>] 0)
      (𝓝 ((√(2 * b))⁻¹ * TauCeti.lowerIncompleteGamma (1 / 2) (2 * b * t))) := by
    rw [← (rootedMultiplicativeKernelH_two_integral_eq hb ht.le).1]
    exact tendsto_integral_left_nhdsGT_zero ht (intervalIntegrable_exp_mul_neg_half (-2 * b) 0 t)
  have hlim2 := ((hlim.const_mul (ε * √2 * (4 * π * D) ^ (-(1 / 4 : ℝ)))).const_sub C).const_mul
    (Real.exp (2 * b * t) * t ^ (1 / 4 : ℝ))
  have heq_target :
      Real.exp (2 * b * t) * t ^ (1 / 4 : ℝ) *
          (C - ε * √2 * (4 * π * D) ^ (-(1 / 4 : ℝ)) *
            ((√(2 * b))⁻¹ * TauCeti.lowerIncompleteGamma (1 / 2) (2 * b * t))) =
        Real.exp (2 * b * t) * t ^ (1 / 4 : ℝ) *
          (C - ε * √2 * (4 * π * D) ^ (-(1 / 4 : ℝ)) * (√(2 * b))⁻¹ *
            TauCeti.lowerIncompleteGamma (1 / 2) (2 * b * t)) := by
    ring
  rw [← heq_target]
  exact hlim2

/-- As `t₀ → 0⁺`, `rootedMultiplicativeKernelH D b ε C t₀ 2 t` converges to the closed-form
`TauCeti.Real.erf` expression. -/
theorem rootedMultiplicativeKernelH_two_tendsto_erf
    (D : ℝ) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (ε C : ℝ) :
    Tendsto (fun t₀ ↦ rootedMultiplicativeKernelH D b ε C t₀ 2 t) (𝓝[>] 0)
      (𝓝 (Real.exp (2 * b * t) * t ^ (1 / 4 : ℝ) *
        (C - ε * (4 * π * D) ^ (-(1 / 4 : ℝ)) * √(π / b) *
          TauCeti.Real.erf (√(2 * b * t))))) := by
  have hlim := rootedMultiplicativeKernelH_two_tendsto_lowerIncompleteGamma D hb ht ε C
  have hconv :
      (√(2 * b))⁻¹ * TauCeti.lowerIncompleteGamma (1 / 2) (2 * b * t) =
        √(π / (2 * b)) * TauCeti.Real.erf (√(2 * b * t)) := by
    rw [← (rootedMultiplicativeKernelH_two_integral_eq hb ht.le).1,
      (rootedMultiplicativeKernelH_two_integral_eq hb ht.le).2]
  have hsqrt_comb : √2 * √(π / (2 * b)) = √(π / b) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    field_simp [hb.ne']
  have heq :
      Real.exp (2 * b * t) * t ^ (1 / 4 : ℝ) *
          (C - ε * √2 * (4 * π * D) ^ (-(1 / 4 : ℝ)) * (√(2 * b))⁻¹ *
            TauCeti.lowerIncompleteGamma (1 / 2) (2 * b * t)) =
        Real.exp (2 * b * t) * t ^ (1 / 4 : ℝ) *
          (C - ε * (4 * π * D) ^ (-(1 / 4 : ℝ)) * √(π / b) *
            TauCeti.Real.erf (√(2 * b * t))) := by
    rw [mul_assoc (ε * √2 * (4 * π * D) ^ (-(1 / 4 : ℝ))), hconv]
    calc
      Real.exp (2 * b * t) * t ^ (1 / 4 : ℝ) *
          (C - ε * √2 * (4 * π * D) ^ (-(1 / 4 : ℝ)) *
            (√(π / (2 * b)) * TauCeti.Real.erf (√(2 * b * t))))
        = Real.exp (2 * b * t) * t ^ (1 / 4 : ℝ) *
            (C - ε * (4 * π * D) ^ (-(1 / 4 : ℝ)) * (√2 * √(π / (2 * b))) *
              TauCeti.Real.erf (√(2 * b * t))) := by ring
      _ = Real.exp (2 * b * t) * t ^ (1 / 4 : ℝ) *
            (C - ε * (4 * π * D) ^ (-(1 / 4 : ℝ)) * √(π / b) *
              TauCeti.Real.erf (√(2 * b * t))) := by rw [hsqrt_comb]
  rw [← heq]
  exact hlim

/-! ### Part 2: `p = 2` vs `p ≥ 3` Dichotomy at `t = 0` -/

/-- For `p ≥ 3`, the integrand in `rootedMultiplicativeKernelH` fails `IntervalIntegrable` on
`0..t` whenever `0 < t`. -/
theorem not_intervalIntegrable_rootedMultiplicativeKernelH_of_three_le
    (b : ℝ) {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : 3 ≤ p) :
    ¬ IntervalIntegrable
      (fun τ : ℝ ↦ Real.exp (-(p : ℝ) * ((p : ℝ) - 1) * b * τ) * τ ^ (-(((p : ℝ) - 1) / 2)))
      volume 0 t := by
  intro hint
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hexp_le : -(((p : ℝ) - 1) / 2) ≤ -1 := by linarith
  have hmul := hint.mul_continuousOn
    (g := fun τ : ℝ ↦ Real.exp ((-1 + (p : ℝ) * ((p : ℝ) - 1) * b) * τ)) (by fun_prop)
  refine TauCeti.not_intervalIntegrable_rpow_mul_exp_neg hexp_le ht (hmul.congr fun τ _ ↦ ?_)
  rw [show Real.exp (-(p : ℝ) * ((p : ℝ) - 1) * b * τ) * τ ^ (-(((p : ℝ) - 1) / 2)) *
        Real.exp ((-1 + (p : ℝ) * ((p : ℝ) - 1) * b) * τ) =
      τ ^ (-(((p : ℝ) - 1) / 2)) *
        (Real.exp (-(p : ℝ) * ((p : ℝ) - 1) * b * τ) *
          Real.exp ((-1 + (p : ℝ) * ((p : ℝ) - 1) * b) * τ)) by ring,
    ← Real.exp_add]
  congr 2
  ring

/-- For `p = 2`, the integrand in `unrootedMultiplicativeKernelH` is `IntervalIntegrable` on
`0..t` for any `0 < D`, `b : ℝ`, and `0 ≤ t`. -/
theorem intervalIntegrable_unrootedMultiplicativeKernelH_two
    {D : ℝ} (hD : 0 < D) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun τ : ℝ ↦ Real.exp (-((2 : ℝ) - 1) * b * τ) /
        (√(2 : ℝ) * (4 * π * D * τ) ^ (((2 : ℝ) - 1) / 2)))
      volume 0 t := by
  have h4D : 0 < 4 * π * D := by positivity
  let K : ℝ := (√2 * (4 * π * D) ^ (1 / 2 : ℝ))⁻¹
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ K * (Real.exp (-b * τ) * τ ^ (-(1 / 2 : ℝ)))) volume 0 t :=
    (intervalIntegrable_exp_mul_neg_half (-b) 0 t).const_mul K
  refine hint.congr fun τ hτ ↦ ?_
  rw [Set.uIoc_of_le ht] at hτ
  have hτ_pos : 0 < τ := hτ.1
  dsimp only [K]
  rw [show ((2 : ℝ) - 1) / 2 = (1 / 2 : ℝ) by ring, Real.mul_rpow h4D.le hτ_pos.le,
    Real.rpow_neg hτ_pos.le, show -((2 : ℝ) - 1) * b * τ = -b * τ by ring]
  ring

/-- For `0 < D`, `0 < b`, and `0 ≤ t`, the `p = 2` integrand of `unrootedMultiplicativeKernelH`
integrates on `0..t` to `(√(8 * D * b))⁻¹ * TauCeti.Real.erf (√(b * t))`. -/
theorem unrootedMultiplicativeKernelH_two_integral_eq
    {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 ≤ t) :
    (∫ τ in (0 : ℝ)..t, Real.exp (-((2 : ℝ) - 1) * b * τ) /
        (√(2 : ℝ) * (4 * π * D * τ) ^ (((2 : ℝ) - 1) / 2))) =
      (√(8 * D * b))⁻¹ * TauCeti.Real.erf (√(b * t)) := by
  have h4D : 0 < 4 * π * D := by positivity
  let K : ℝ := (√2 * (4 * π * D) ^ (1 / 2 : ℝ))⁻¹
  have hcongr : EqOn
      (fun τ : ℝ ↦ Real.exp (-((2 : ℝ) - 1) * b * τ) /
        (√(2 : ℝ) * (4 * π * D * τ) ^ (((2 : ℝ) - 1) / 2)))
      (fun τ : ℝ ↦ K * (Real.exp (-b * τ) * τ ^ (-(1 / 2 : ℝ)))) (Set.uIoc 0 t) := by
    intro τ hτ
    rw [Set.uIoc_of_le ht] at hτ
    have hτ_pos : 0 < τ := hτ.1
    dsimp only [K]
    rw [show ((2 : ℝ) - 1) / 2 = (1 / 2 : ℝ) by ring, Real.mul_rpow h4D.le hτ_pos.le,
      Real.rpow_neg hτ_pos.le, show -((2 : ℝ) - 1) * b * τ = -b * τ by ring]
    ring
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr),
    intervalIntegral.integral_const_mul,
    (integral_exp_neg_mul_neg_half_eq hb ht).2, ← mul_assoc]
  congr 1
  dsimp only [K]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_div Real.pi_nonneg, show 2 * (4 * π * D) = 8 * π * D by ring,
    show 8 * π * D = π * (8 * D) by ring, Real.sqrt_mul Real.pi_nonneg,
    show √(8 * D * b) = √(8 * D) * √b by rw [Real.sqrt_mul (by positivity)]]
  have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- As `t₀ → 0⁺`, `unrootedMultiplicativeKernelH D b ε C t₀ 2 t` converges to the closed-form
`TauCeti.Real.erf` expression. -/
theorem unrootedMultiplicativeKernelH_two_tendsto_erf
    {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t) (ε C : ℝ) :
    Tendsto (fun t₀ ↦ unrootedMultiplicativeKernelH D b ε C t₀ 2 t) (𝓝[>] 0)
      (𝓝 (Real.exp (b * t) * (C - ε * (√(8 * D * b))⁻¹ * TauCeti.Real.erf (√(b * t))))) := by
  let g : ℝ → ℝ := fun τ ↦
    Real.exp (-((2 : ℝ) - 1) * b * τ) / (√(2 : ℝ) * (4 * π * D * τ) ^ (((2 : ℝ) - 1) / 2))
  have hint_t0 : ∀ t₀ : ℝ,
      unrootedMultiplicativeKernelH D b ε C t₀ 2 t =
        Real.exp (b * t) * (C - ε * ∫ τ in t₀..t, g τ) := by
    intro t₀
    rw [unrootedMultiplicativeKernelH_apply]
    have hfun : (fun τ : ℝ ↦ Real.exp (-(((2 : ℕ) : ℝ) - 1) * b * τ) /
        (√((2 : ℕ) : ℝ) * (4 * π * D * τ) ^ ((((2 : ℕ) : ℝ) - 1) / 2))) = g := by
      ext τ; dsimp only [g]; push_cast; rfl
    rw [hfun]
    push_cast
    norm_num
  simp_rw [hint_t0]
  have hlim : Tendsto (fun t₀ : ℝ ↦ ∫ τ in t₀..t, g τ) (𝓝[>] 0)
      (𝓝 ((√(8 * D * b))⁻¹ * TauCeti.Real.erf (√(b * t)))) := by
    rw [← unrootedMultiplicativeKernelH_two_integral_eq hD hb ht.le]
    exact tendsto_integral_left_nhdsGT_zero ht
      (intervalIntegrable_unrootedMultiplicativeKernelH_two hD b ht.le)
  have hlim2 := ((hlim.const_mul ε).const_sub C).const_mul (Real.exp (b * t))
  rw [show Real.exp (b * t) * (C - ε * ((√(8 * D * b))⁻¹ * TauCeti.Real.erf (√(b * t)))) =
      Real.exp (b * t) * (C - ε * (√(8 * D * b))⁻¹ * TauCeti.Real.erf (√(b * t))) by ring]
    at hlim2
  exact hlim2

/-- For `p ≥ 3`, the integrand in `unrootedMultiplicativeKernelH` fails `IntervalIntegrable` on
`0..t` whenever `0 < D` and `0 < t`. -/
theorem not_intervalIntegrable_unrootedMultiplicativeKernelH_of_three_le
    {D : ℝ} (hD : 0 < D) (b : ℝ) {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : 3 ≤ p) :
    ¬ IntervalIntegrable
      (fun τ : ℝ ↦ Real.exp (-((p : ℝ) - 1) * b * τ) /
        (√(p : ℝ) * (4 * π * D * τ) ^ (((p : ℝ) - 1) / 2)))
      volume 0 t := by
  intro hint
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h4D : 0 < 4 * π * D := by positivity
  have hexp_le : -(((p : ℝ) - 1) / 2) ≤ -1 := by linarith
  let K : ℝ := √(p : ℝ) * (4 * π * D) ^ (((p : ℝ) - 1) / 2)
  have hK_ne : K ≠ 0 := by dsimp only [K]; positivity
  have hmul := (hint.const_mul K).mul_continuousOn
    (g := fun τ : ℝ ↦ Real.exp (((p : ℝ) - 1) * b * τ - τ)) (by fun_prop)
  refine TauCeti.not_intervalIntegrable_rpow_mul_exp_neg hexp_le ht (hmul.congr fun τ hτ ↦ ?_)
  rw [Set.uIoc_of_le ht.le] at hτ
  have hτ_pos : 0 < τ := hτ.1
  dsimp only [K]
  rw [Real.mul_rpow h4D.le hτ_pos.le, Real.rpow_neg hτ_pos.le]
  have hpow_ne : τ ^ (((p : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hτ_pos _).ne'
  have hK_eq : √(p : ℝ) * ((4 * π * D) ^ (((p : ℝ) - 1) / 2) * τ ^ (((p : ℝ) - 1) / 2)) =
      (√(p : ℝ) * (4 * π * D) ^ (((p : ℝ) - 1) / 2)) * τ ^ (((p : ℝ) - 1) / 2) := by ring
  rw [hK_eq]
  have hdiv :
      (√(p : ℝ) * (4 * π * D) ^ (((p : ℝ) - 1) / 2)) *
          (Real.exp (-((p : ℝ) - 1) * b * τ) /
            ((√(p : ℝ) * (4 * π * D) ^ (((p : ℝ) - 1) / 2)) * τ ^ (((p : ℝ) - 1) / 2))) *
          Real.exp (((p : ℝ) - 1) * b * τ - τ) =
        (τ ^ (((p : ℝ) - 1) / 2))⁻¹ *
          (Real.exp (-((p : ℝ) - 1) * b * τ) * Real.exp (((p : ℝ) - 1) * b * τ - τ)) := by
    field_simp
  rw [hdiv, ← Real.exp_add,
    show -((p : ℝ) - 1) * b * τ + (((p : ℝ) - 1) * b * τ - τ) = -τ by ring]

/-! ### Part 3: Asymptotic Decay of Corollary `\ref{alter}` as `t → ∞` and `{p, t} → ∞` -/

/-- For `0 < D`, `ε ≤ 0`, `0 < C`, `0 < t₀ ≤ t`, and `2 ≤ p`, the unrooted kernel
`unrootedMultiplicativeKernelH D b ε C t₀ p t` is strictly positive and bounded below by
`Real.exp (((p : ℝ) - 1) * b * t) * C`. -/
theorem unrootedMultiplicativeKernelH_pos_of_eps_nonpos
    {D b ε C t₀ t : ℝ} {p : ℕ}
    (hD : 0 < D) (hε : ε ≤ 0) (hC : 0 < C) (ht₀ : 0 < t₀) (ht₀t : t₀ ≤ t) (hp : 2 ≤ p) :
    0 < unrootedMultiplicativeKernelH D b ε C t₀ p t ∧
      Real.exp (((p : ℝ) - 1) * b * t) * C ≤ unrootedMultiplicativeKernelH D b ε C t₀ p t := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpm1_nonneg : 0 ≤ (p : ℝ) - 1 := by linarith
  have hI_nonneg : 0 ≤ ∫ τ in t₀..t,
      Real.exp (-((p : ℝ) - 1) * b * τ) /
        (√(p : ℝ) * (4 * π * D * τ) ^ (((p : ℝ) - 1) / 2)) := by
    refine intervalIntegral.integral_nonneg ht₀t fun τ hτ ↦ ?_
    have hτ_pos : 0 < τ := lt_of_lt_of_le ht₀ hτ.1
    have h4τ : 0 < 4 * π * D * τ := by positivity
    positivity
  have hsub_ge : C ≤ C - ε * ((p : ℝ) - 1) * ∫ τ in t₀..t,
      Real.exp (-((p : ℝ) - 1) * b * τ) /
        (√(p : ℝ) * (4 * π * D * τ) ^ (((p : ℝ) - 1) / 2)) := by
    have hprod_nonneg : 0 ≤ (-ε) * ((p : ℝ) - 1) * ∫ τ in t₀..t,
        Real.exp (-((p : ℝ) - 1) * b * τ) /
          (√(p : ℝ) * (4 * π * D * τ) ^ (((p : ℝ) - 1) / 2)) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr hε) hpm1_nonneg) hI_nonneg
    linarith
  have hle : Real.exp (((p : ℝ) - 1) * b * t) * C ≤
      unrootedMultiplicativeKernelH D b ε C t₀ p t := by
    rw [unrootedMultiplicativeKernelH_apply]
    exact mul_le_mul_of_nonneg_left hsub_ge (Real.exp_pos _).le
  exact ⟨lt_of_lt_of_le (mul_pos (Real.exp_pos _) hC) hle, hle⟩

/-- Under `0 < D`, `ε ≤ 0`, `0 < C`, `0 < t₀ ≤ t`, and `2 ≤ p`,
`(unrootedMultiplicativeKernelH D b ε C t₀ p t) ^ (1 / (1 - (p : ℝ)))` satisfies both the
`p`-dependent exponential bound `C ^ (1 / (1 - (p : ℝ))) * Real.exp (-b * t)` and the
`p`-uniform bound `max C⁻¹ 1 * Real.exp (-b * t)`. -/
theorem unrootedMultiplicativeKernelH_rpow_le
    {D b ε C t₀ t : ℝ} {p : ℕ}
    (hD : 0 < D) (hε : ε ≤ 0) (hC : 0 < C) (ht₀ : 0 < t₀) (ht₀t : t₀ ≤ t) (hp : 2 ≤ p) :
    (unrootedMultiplicativeKernelH D b ε C t₀ p t) ^ (1 / (1 - (p : ℝ))) ≤
        C ^ (1 / (1 - (p : ℝ))) * Real.exp (-b * t) ∧
      (unrootedMultiplicativeKernelH D b ε C t₀ p t) ^ (1 / (1 - (p : ℝ))) ≤
        max C⁻¹ 1 * Real.exp (-b * t) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpm1_ge : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have h1mp_ne : 1 - (p : ℝ) ≠ 0 := by linarith
  have hr_neg : 1 / (1 - (p : ℝ)) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  have hr_ge : -1 ≤ 1 / (1 - (p : ℝ)) := by
    rw [show 1 / (1 - (p : ℝ)) = -(((p : ℝ) - 1)⁻¹) by field_simp; ring, neg_le_neg_iff]
    exact inv_le_one_of_one_le₀ hpm1_ge
  have hlow := (unrootedMultiplicativeKernelH_pos_of_eps_nonpos (b := b) hD hε hC ht₀ ht₀t hp).2
  have hbase_pos : 0 < Real.exp (((p : ℝ) - 1) * b * t) * C := mul_pos (Real.exp_pos _) hC
  have hrpow1 :
      (unrootedMultiplicativeKernelH D b ε C t₀ p t) ^ (1 / (1 - (p : ℝ))) ≤
        (Real.exp (((p : ℝ) - 1) * b * t) * C) ^ (1 / (1 - (p : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos hbase_pos hlow hr_neg.le
  have hrhs_eq :
      (Real.exp (((p : ℝ) - 1) * b * t) * C) ^ (1 / (1 - (p : ℝ))) =
        C ^ (1 / (1 - (p : ℝ))) * Real.exp (-b * t) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hC.le, ← Real.exp_mul, mul_comm]
    congr 2
    field_simp
    ring
  have hbd1 :
      (unrootedMultiplicativeKernelH D b ε C t₀ p t) ^ (1 / (1 - (p : ℝ))) ≤
        C ^ (1 / (1 - (p : ℝ))) * Real.exp (-b * t) :=
    hrpow1.trans_eq hrhs_eq
  have hC_bound : C ^ (1 / (1 - (p : ℝ))) ≤ max C⁻¹ 1 := by
    rcases le_total C 1 with hC1 | hC1
    · calc
        C ^ (1 / (1 - (p : ℝ))) ≤ C ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hC hC1 hr_ge
        _ = C⁻¹ := Real.rpow_neg_one C
        _ ≤ max C⁻¹ 1 := le_max_left _ _
    · calc
        C ^ (1 / (1 - (p : ℝ))) ≤ C ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hC1 hr_neg.le
        _ = 1 := Real.rpow_zero C
        _ ≤ max C⁻¹ 1 := le_max_right _ _
  refine ⟨hbd1, hbd1.trans (mul_le_mul_of_nonneg_right hC_bound (Real.exp_pos _).le)⟩

/-- For fixed `p ≥ 2` and `0 < D, b, C, t₀` with `ε ≤ 0`,
`(unrootedMultiplicativeKernelH D b ε C t₀ p t) ^ (1 / (1 - (p : ℝ))) → 0` as `t → ∞`. -/
theorem tendsto_unrootedMultiplicativeKernelH_rpow_atTop
    {D b ε C t₀ : ℝ} {p : ℕ}
    (hD : 0 < D) (hb : 0 < b) (hε : ε ≤ 0) (hC : 0 < C) (ht₀ : 0 < t₀) (hp : 2 ≤ p) :
    Tendsto (fun t : ℝ ↦ (unrootedMultiplicativeKernelH D b ε C t₀ p t) ^ (1 / (1 - (p : ℝ))))
      atTop (𝓝 0) := by
  have hup : Tendsto (fun t : ℝ ↦ max C⁻¹ 1 * Real.exp (-b * t)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun t : ℝ ↦ -b * t) atTop atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hb)).congr
        fun t ↦ by dsimp only [Function.comp_apply, id_eq]; ring
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (max C⁻¹ 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact Real.rpow_nonneg
      (unrootedMultiplicativeKernelH_pos_of_eps_nonpos hD hε hC ht₀ ht hp).1.le _
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (unrootedMultiplicativeKernelH_rpow_le hD hε hC ht₀ ht hp).2

/-- Joint `{p, t} → ∞` asymptotic decay for Corollary `\ref{alter}` (Section 3, line 852):
`(unrootedMultiplicativeKernelH D b ε C t₀ p t) ^ (1 / (1 - (p : ℝ))) → 0` along
`atTop ×ˢ atTop`. -/
theorem tendsto_unrootedMultiplicativeKernelH_rpow_prod_atTop
    {D b ε C t₀ : ℝ} (hD : 0 < D) (hb : 0 < b) (hε : ε ≤ 0) (hC : 0 < C) (ht₀ : 0 < t₀) :
    Tendsto
      (fun pt : ℕ × ℝ ↦
        (unrootedMultiplicativeKernelH D b ε C t₀ pt.1 pt.2) ^ (1 / (1 - (pt.1 : ℝ))))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hup : Tendsto (fun pt : ℕ × ℝ ↦ max C⁻¹ 1 * Real.exp (-b * pt.2))
      (atTop ×ˢ atTop) (𝓝 0) := by
    have hbot : Tendsto (fun pt : ℕ × ℝ ↦ -b * pt.2) (atTop ×ˢ atTop) atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp (tendsto_snd.const_mul_atTop hb)).congr
        fun pt ↦ by dsimp only [Function.comp_apply]; ring
    simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (max C⁻¹ 1)
  have hev : ∀ᶠ pt : ℕ × ℝ in atTop ×ˢ atTop, 2 ≤ pt.1 ∧ t₀ ≤ pt.2 :=
    (eventually_ge_atTop 2).prod_mk (eventually_ge_atTop t₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hev] with pt hpt
    exact Real.rpow_nonneg
      (unrootedMultiplicativeKernelH_pos_of_eps_nonpos hD hε hC ht₀ hpt.2 hpt.1).1.le _
  · filter_upwards [hev] with pt hpt
    exact (unrootedMultiplicativeKernelH_rpow_le hD hε hC ht₀ hpt.2 hpt.1).2

/-- Logarithmic divergence to `-∞` as `{p, t} → ∞` in Corollary `\ref{alter}` (Section 3,
line 847): `Real.log ((unrootedMultiplicativeKernelH D b ε C t₀ p t) ^ (1 / (1 - (p : ℝ)))) → -∞`
along `atTop ×ˢ atTop`. -/
theorem tendsto_log_unrootedMultiplicativeKernelH_rpow_prod_atTop
    {D b ε C t₀ : ℝ} (hD : 0 < D) (hb : 0 < b) (hε : ε ≤ 0) (hC : 0 < C) (ht₀ : 0 < t₀) :
    Tendsto
      (fun pt : ℕ × ℝ ↦
        Real.log ((unrootedMultiplicativeKernelH D b ε C t₀ pt.1 pt.2) ^ (1 / (1 - (pt.1 : ℝ)))))
      (atTop ×ˢ atTop) atBot := by
  have hgt : Tendsto
      (fun pt : ℕ × ℝ ↦
        (unrootedMultiplicativeKernelH D b ε C t₀ pt.1 pt.2) ^ (1 / (1 - (pt.1 : ℝ))))
      (atTop ×ˢ atTop) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_unrootedMultiplicativeKernelH_rpow_prod_atTop hD hb hε hC ht₀, ?_⟩
    filter_upwards [(eventually_ge_atTop 2).prod_mk (eventually_ge_atTop t₀)] with pt hpt
    exact Real.rpow_pos_of_pos
      (unrootedMultiplicativeKernelH_pos_of_eps_nonpos hD hε hC ht₀ hpt.2 hpt.1).1 _
  exact Real.tendsto_log_nhdsGT_zero.comp hgt

/-! ### Part 4: Fisher's Equation Maximum Principle Failure for Positive Selection -/

/-- For positive diffusivity `0 < D` and positive selection `0 < w`, the constant-allele Fisher
solution at `x = 0` diverges to `+∞` as `t → ∞` (Section 3.1, line 879). -/
theorem fisher_positive_selection_unbounded {D w : ℝ} (hD : 0 < D) (hw : 0 < w) :
    Tendsto (fun t : ℝ ↦ heatKernel D 0 t * Real.exp (w * t)) atTop atTop := by
  have hdiv : Tendsto (fun t : ℝ ↦ Real.exp (w * t) / t ^ (1 / 2 : ℝ)) atTop atTop :=
    tendsto_exp_mul_div_rpow_atTop (1 / 2) w hw
  have hscaled : Tendsto
      (fun t : ℝ ↦ (√(4 * π * D))⁻¹ * (Real.exp (w * t) / t ^ (1 / 2 : ℝ))) atTop atTop :=
    hdiv.const_mul_atTop (by positivity)
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [heatKernel_apply, show -(0 : ℝ) ^ 2 / (4 * D * t) = 0 by ring, Real.exp_zero, mul_one,
    Real.sqrt_mul (by positivity) t, mul_inv, Real.sqrt_eq_rpow t]
  ring

/-- For positive diffusivity `0 < D`, positive selection `0 < w`, and any spatial location
`x : ℝ`, the constant-allele Fisher solution `heatKernel D x t * Real.exp (w * t)` diverges to
`+∞` as `t → ∞`, demonstrating failure of the maximum principle. -/
theorem fisher_positive_selection_unbounded_at {D w : ℝ} (hD : 0 < D) (hw : 0 < w) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ heatKernel D x t * Real.exp (w * t)) atTop atTop := by
  have hlow : Tendsto
      (fun t : ℝ ↦ Real.exp (-x ^ 2 / (4 * D)) * (heatKernel D 0 t * Real.exp (w * t)))
      atTop atTop :=
    (fisher_positive_selection_unbounded hD hw).const_mul_atTop (Real.exp_pos _)
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hexp_le : Real.exp (-x ^ 2 / (4 * D)) ≤ Real.exp (-x ^ 2 / (4 * D * t)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
      (by nlinarith : 4 * D ≤ 4 * D * t)
  rw [heatKernel_apply, heatKernel_apply, show -(0 : ℝ) ^ 2 / (4 * D * t) = 0 by ring,
    Real.exp_zero, mul_one]
  calc
    Real.exp (-x ^ 2 / (4 * D)) * ((√(4 * π * D * t))⁻¹ * Real.exp (w * t))
      = (√(4 * π * D * t))⁻¹ * Real.exp (-x ^ 2 / (4 * D)) * Real.exp (w * t) := by ring
    _ ≤ (√(4 * π * D * t))⁻¹ * Real.exp (-x ^ 2 / (4 * D * t)) * Real.exp (w * t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (Real.sqrt_nonneg _)))
        (Real.exp_pos _).le

end

end Papers.arxiv_2008_01726
