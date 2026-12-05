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

public import Papers.arxiv_2007_09132.Comparison

import PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuGronwall

/-!
# Global Comparison Principle for Atangana–Baleanu–Caputo FDEs (`arXiv:2007.09132v1`)

Formalizes Section 6 (Theorem 6.1, lines 627–666 of
`main.tex`) for Kishor D. Kucche and Sagar T. Sutar, *Analysis of
Nonlinear Fractional Differential Equations Involving Atangana--Baleanu--Caputo Derivative*,
`arXiv:2007.09132v1`, together with the counterexample to the literal non-strict statement,
sharp repaired comparison principles, and the strict zero-gap modulus comparison helper for
Theorem 6.2.

## Main declarations

- `Papers.arxiv_2007_09132.abCaputo_pos_of_zero_of_neg_zero`: strict positivity of
  ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau_0)$ when $m(0) < 0$, $m \le 0$ on
  $[0, \tau_0)$, and $m(\tau_0) = 0$.
- `Papers.arxiv_2007_09132.eq_zero_Ioc_of_riemannLiouvilleIntegral_eq_zero_of_nonneg`,
  `Papers.arxiv_2007_09132.eq_zero_of_riemannLiouvilleIntegral_eq_zero_of_nonneg`: vanishing of
  nonnegative continuous functions with vanishing Riemann–Liouville fractional integral.
- `Papers.arxiv_2007_09132.not_exists_perturbed_abCFDESolutionOn_of_nonneg`,
  `Papers.arxiv_2007_09132.abCaputo_globalComparison_counterexample`: refutation of the
  $\varepsilon$-perturbed auxiliary problem and critical-rate counterexample to literal
  Theorem 6.1 under $m(0) \le \eta(0)$.
- `Papers.arxiv_2007_09132.abCaputo_comparison_of_lt_zero`,
  `Papers.arxiv_2007_09132.abCaputo_comparison_of_le_of_oneSidedLipschitz`,
  `Papers.arxiv_2007_09132.IsABCFDESolutionOn.abs_lt_of_comparison_lt_zero`,
  `Papers.arxiv_2007_09132.abCaputo_globalComparison_witness`: sharp repaired comparison
  theorems under $m(0) < \eta(0)$ and under sub-critical one-sided Lipschitz $g$, modulus
  comparison for solutions, and a joint non-constant non-negative non-vacuity witness.

## Source correspondence

* `main.tex`:
  - Section 6, Theorem 6.1 (lines 627–666):
    `not_exists_perturbed_abCFDESolutionOn_of_nonneg`,
    `abCaputo_globalComparison_counterexample`, `abCaputo_pos_of_zero_of_neg_zero`,
    `abCaputo_comparison_of_lt_zero`, `abCaputo_comparison_of_le_of_oneSidedLipschitz`,
    `abCaputo_globalComparison_witness`.
  - Section 6, Theorem 6.2 (lines 668–704) comparison helper:
    `IsABCFDESolutionOn.abs_lt_of_comparison_lt_zero`, together with
    `eq_zero_of_riemannLiouvilleIntegral_eq_zero_of_nonneg`.

## Formalization notes

1. **Counterexample and proof failure in Theorem 6.1 (lines 627–666,
   `arXiv:2007.09132v1`)**:
   - *Counterexample under $m(0) \le u(0)$*: Theorem 6.1 states that for continuous $g \in
     C(J \times \mathbb{R}_+, \mathbb{R}_+)$ with maximal solution $\eta$ starting at $u_0$, the
     differential inequality ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le
     g(\tau, m(\tau))$ on $[0, T]$ together with $m(0) \le \eta(0)$ implies $m(\tau) \le
     \eta(\tau)$ on $[0, T]$. Taking the continuous nonnegative critical-rate nonlinearity
     $g(\tau, x) = \frac{B(\alpha)}{1 - \alpha} \max(x, 0)$ with $u_0 = 0$, every solution
     $u$ starting at $0$ satisfies $u \equiv 0$ on $[0, T]$, so $\eta \equiv 0$ is the maximal
     solution; yet $m(\tau) = \tau^2$ satisfies $m(0) = 0 \le \eta(0)$ and
     ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le g(\tau, m(\tau))$ across $[0, T]$
     while $m(T) = T^2 > 0 = \eta(T)$ (`abCaputo_globalComparison_counterexample`).
   - *Nonexistence of the $\varepsilon$-perturbed solution in the proof*: lines 640–644 invoke a
     solution $u(\tau, \varepsilon)$ of ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha u(\tau) =
     g(\tau, u(\tau)) + \varepsilon$ with $u(0) = u_0 + \varepsilon$ for $\varepsilon > 0$. Since
     $g \ge 0$, evaluating at $\tau = 0$ gives $g(0, u_0 + \varepsilon) + \varepsilon \ge
     \varepsilon > 0$, violating Corollary 4.6 (`abCaputo_rhs_eval_zero` and
     `IsABCFDESolutionOn.consistent_at_zero`); thus no $H^1(0, T) \cap C([0, T])$ solution of the
     perturbed problem exists (`not_exists_perturbed_abCFDESolutionOn_of_nonneg`).
   - *Sharp repairs*:
     (a) Under the strict initial inequality $m(0) < \eta(0)$, $m(\tau) < \eta(\tau)$ holds on
     $[0, T]$ unconditionally for arbitrary $g$ (without continuity, nonnegativity, Lipschitz
     regularity, or maximality of $\eta$), because at any first crossing point $\tau_0 \in
     (0, T]$ the nonlocal Mittag-Leffler boundary term at $\tau = 0$ yields
     $0 < {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha (m - \eta)(\tau_0)$
     (`abCaputo_pos_of_zero_of_neg_zero`, `abCaputo_comparison_of_lt_zero`).
     (b) Under the non-strict initial inequality $m(0) \le \eta(0)$, the comparison $m(\tau) \le
     \eta(\tau)$ holds whenever $g$ satisfies the sub-critical one-sided Lipschitz bound
     $g(\tau, x) - g(\tau, y) \le L(x - y)$ ($y \le x$) with $L < B(\alpha) / (1 - \alpha)$
     (`abCaputo_comparison_of_le_of_oneSidedLipschitz`).
-/

public section

namespace Papers.arxiv_2007_09132

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Part 1: Strict Sign Estimate at First Crossing and Crossing-Point Extraction -/

section StrictZeroCrossing

/-- Strict positivity of `atanganaBaleanuCaputoDeriv` at a zero approached from below when the
initial value is strictly negative: if $0 < \alpha < 1$, $B(\alpha) > 0$,
$m \in H^1(0, T) \cap C([0, T])$, $\tau_0 \in (0, T]$, $m(0) < 0$, $m(\tau_0) = 0$, and
$m(\tau) \le 0$ for all $\tau \in [0, \tau_0)$, then
$0 < {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau_0)$. -/
theorem abCaputo_pos_of_zero_of_neg_zero
    {B : ℝ → ℝ} {α T τ₀ : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hm : MemSobolevH1Icc 0 T m) (hτ₀ : τ₀ ∈ Ioc 0 T)
    (hm0_neg : m 0 < 0) (hm_zero : m τ₀ = 0) (hm_le : ∀ τ ∈ Ico 0 τ₀, m τ ≤ 0) :
    0 < atanganaBaleanuCaputoDeriv (B α) α 0 m τ₀ := by
  rw [abCaputo_eq_neg_mul_add_integral_of_apply_eq_zero hα0 hm (Ioc_subset_Icc_self hτ₀) hm_zero]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hka : 0 < Real.mittagLefflerOne α (-(α / (1 - α)) * τ₀ ^ α) := by
    simpa only [sub_zero] using
      mittagLefflerOne_abKernel_pos hα0 hα1 hτ₀.1.le (x := τ₀) (s := 0)
  have hterm : Real.mittagLefflerOne α (-(α / (1 - α)) * τ₀ ^ α) * m 0 < 0 :=
    mul_neg_of_pos_of_neg hka hm0_neg
  have hint :
      ∫ σ in (0 : ℝ)..τ₀,
        deriv (fun u : ℝ ↦ Real.mittagLefflerOne α (-(α / (1 - α)) * (τ₀ - u) ^ α)) σ *
          m σ ≤ 0 := by
    rw [intervalIntegral.integral_of_le hτ₀.1.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonpos measurableSet_Ioo fun σ hσ ↦ ?_
    rw [(hasDerivAt_mittagLefflerOne_abKernel hα0 hσ.2).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (deriv_mittagLefflerOne_abKernel_pos hα0 hα1 hσ.2).le
      (hm_le σ (Ioo_subset_Ico_self hσ))
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos hB h1α)) (by linarith)

private lemma exists_first_crossing_zero_of_memSobolevH1Icc
    {T : ℝ} {d : ℝ → ℝ} (hd : MemSobolevH1Icc 0 T d) (hd0 : d 0 < 0)
    (hfail : ∃ τ₁ ∈ Icc 0 T, ¬ d τ₁ < 0) :
    ∃ τ₀ ∈ Ioc 0 T, d τ₀ = 0 ∧ ∀ τ ∈ Ico 0 τ₀, d τ < 0 := by
  obtain ⟨τ₁, hτ₁, hnot⟩ := hfail
  have hT : 0 ≤ T := hτ₁.1.trans hτ₁.2
  let φ : ℝ → ℝ := fun τ ↦ d (max 0 (min T τ))
  have hφ_cont : Continuous φ :=
    hd.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  let s : Set ℝ := Icc 0 T ∩ φ ⁻¹' Ici 0
  have hs_eq : ∀ {τ : ℝ}, τ ∈ Icc 0 T → (τ ∈ s ↔ 0 ≤ d τ) := fun {τ} hτ ↦ by
    simp [s, φ, hτ.1, hτ.2]
  have hs_closed : IsClosed s := isClosed_Icc.inter (isClosed_Ici.preimage hφ_cont)
  have hs_ne : s.Nonempty := ⟨τ₁, (hs_eq hτ₁).mpr (not_lt.mp hnot)⟩
  have hs_bdd : BddBelow s := ⟨0, fun _ h ↦ h.1.1⟩
  let τ₀ : ℝ := sInf s
  have hτ₀_mem : τ₀ ∈ s := hs_closed.csInf_mem hs_ne hs_bdd
  have hτ₀_Icc : τ₀ ∈ Icc 0 T := hτ₀_mem.1
  have hd_τ₀_ge : 0 ≤ d τ₀ := (hs_eq hτ₀_Icc).mp hτ₀_mem
  have hτ₀_pos : 0 < τ₀ := by
    refine lt_of_le_of_ne hτ₀_Icc.1 fun hzero ↦ ?_
    have hd0_ge : 0 ≤ d 0 := hzero ▸ hd_τ₀_ge
    linarith
  have hd_lt_before : ∀ τ ∈ Ico 0 τ₀, d τ < 0 := fun τ hτ ↦ by
    by_contra hge
    have hmem : τ ∈ s := (hs_eq ⟨hτ.1, hτ.2.le.trans hτ₀_Icc.2⟩).mpr (not_lt.mp hge)
    exact (csInf_le hs_bdd hmem).not_gt hτ.2
  have hd_τ₀_le : d τ₀ ≤ 0 := by
    have hnhds : Icc 0 T ∈ 𝓝[<] τ₀ :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hτ₀_pos)
        fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans hτ₀_Icc.2⟩
    have htend : Tendsto d (𝓝[<] τ₀) (𝓝 (d τ₀)) :=
      (hd.continuousOn.continuousWithinAt hτ₀_Icc).mono_of_mem_nhdsWithin hnhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hτ₀_pos] with τ hτ
    exact (hd_lt_before τ (Ioo_subset_Ico_self hτ)).le
  exact ⟨τ₀, ⟨hτ₀_pos, hτ₀_Icc.2⟩, le_antisymm hd_τ₀_le hd_τ₀_ge, hd_lt_before⟩

end StrictZeroCrossing

/-! ### Part 2: Vanishing Lemma for Nonnegative Riemann–Liouville Integrals -/

section RiemannLiouvillePositivity

/-- If $\alpha > 0$, $w$ is continuous and nonnegative on $[0, T]$, and
$(I_{0^+}^\alpha w)(\tau) = 0$ for all $\tau \in [0, T]$, then $w(\tau) = 0$ on $(0, T]$. -/
theorem eq_zero_Ioc_of_riemannLiouvilleIntegral_eq_zero_of_nonneg
    {α T : ℝ} {w : ℝ → ℝ}
    (hα : 0 < α) (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_nonneg : ∀ τ ∈ Icc 0 T, 0 ≤ w τ)
    (hRL : ∀ τ ∈ Icc 0 T, riemannLiouvilleIntegral α 0 w τ = 0) :
    ∀ τ ∈ Ioc 0 T, w τ = 0 := by
  intro τ hτ
  by_contra hne
  have hτ_Icc : τ ∈ Icc 0 T := Ioc_subset_Icc_self hτ
  have hw_pos : 0 < w τ := lt_of_le_of_ne (hw_nonneg τ hτ_Icc) (Ne.symm hne)
  obtain ⟨δ, hδ, hδ_ball⟩ :=
    Metric.continuousOn_iff.mp hw_cont τ hτ_Icc (w τ / 2) (half_pos hw_pos)
  let a₀ : ℝ := max 0 (τ - δ / 2)
  have ha₀_nonneg : 0 ≤ a₀ := le_max_left _ _
  have ha₀_lt : a₀ < τ := max_lt hτ.1 (by linarith)
  have hsub : Ioo a₀ τ ⊆ Ioo 0 τ := Ioo_subset_Ioo_left ha₀_nonneg
  have hint_full :
      IntegrableOn (fun s ↦ ((τ - s) ^ (α - 1) / Real.Gamma α) • w s) (Ioo 0 τ) :=
    ((hw_cont.mono (Icc_subset_Icc_right hτ.2)).riemannLiouvilleIntegrable hα)
  have hnonneg_full :
      0 ≤ᵐ[volume.restrict (Ioo 0 τ)] fun s ↦ ((τ - s) ^ (α - 1) / Real.Gamma α) • w s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hker : 0 ≤ (τ - s) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.Gamma_pos_of_pos hα).le
    change 0 ≤ ((τ - s) ^ (α - 1) / Real.Gamma α) • w s
    rw [smul_eq_mul]
    exact mul_nonneg hker (hw_nonneg s ⟨hs.1.le, hs.2.le.trans hτ.2⟩)
  have hmono_set :
      (∫ s in Ioo a₀ τ, ((τ - s) ^ (α - 1) / Real.Gamma α) • w s) ≤
        riemannLiouvilleIntegral α 0 w τ := by
    rw [riemannLiouvilleIntegral_def]
    exact setIntegral_mono_set hint_full hnonneg_full (Eventually.of_forall fun _ hs ↦ hsub hs)
  have hint_const :
      IntegrableOn (fun s ↦ ((τ - s) ^ (α - 1) / Real.Gamma α) • (w τ / 2)) (Ioo a₀ τ) :=
    (continuousOn_const (c := w τ / 2)).riemannLiouvilleIntegrable hα
  have hmono_fun :
      (∫ s in Ioo a₀ τ, ((τ - s) ^ (α - 1) / Real.Gamma α) • (w τ / 2)) ≤
        ∫ s in Ioo a₀ τ, ((τ - s) ^ (α - 1) / Real.Gamma α) • w s := by
    refine setIntegral_mono_on hint_const (hint_full.mono_set hsub) measurableSet_Ioo
      fun s hs ↦ ?_
    have hdist : dist s τ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
      linarith [hs.1, le_max_right (0 : ℝ) (τ - δ / 2)]
    have hws : w τ / 2 < w s := by
      have habs := hδ_ball s ⟨ha₀_nonneg.trans hs.1.le, hs.2.le.trans hτ.2⟩ hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at habs
      linarith
    have hker : 0 ≤ (τ - s) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.Gamma_pos_of_pos hα).le
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hws.le hker
  have hconst_val :
      (∫ s in Ioo a₀ τ, ((τ - s) ^ (α - 1) / Real.Gamma α) • (w τ / 2)) =
        (τ - a₀) ^ α / Real.Gamma (α + 1) * (w τ / 2) := by
    rw [← riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_const hα ha₀_lt.le (w τ / 2),
      smul_eq_mul]
  have hconst_pos : 0 < (τ - a₀) ^ α / Real.Gamma (α + 1) * (w τ / 2) :=
    mul_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr ha₀_lt) α)
      (Real.Gamma_pos_of_pos (by linarith))) (half_pos hw_pos)
  linarith [hRL τ hτ_Icc]

/-- If $\alpha > 0$, $T > 0$, $w$ is continuous and nonnegative on $[0, T]$, and
$(I_{0^+}^\alpha w)(\tau) = 0$ for all $\tau \in [0, T]$, then $w(\tau) = 0$ for all
$\tau \in [0, T]$. -/
theorem eq_zero_of_riemannLiouvilleIntegral_eq_zero_of_nonneg
    {α T : ℝ} {w : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 < T) (hw_cont : ContinuousOn w (Icc 0 T))
    (hw_nonneg : ∀ τ ∈ Icc 0 T, 0 ≤ w τ)
    (hRL : ∀ τ ∈ Icc 0 T, riemannLiouvilleIntegral α 0 w τ = 0) :
    ∀ τ ∈ Icc 0 T, w τ = 0 := by
  have hIoc := eq_zero_Ioc_of_riemannLiouvilleIntegral_eq_zero_of_nonneg hα hw_cont hw_nonneg hRL
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hpos
  · have hmem : Icc 0 T ∈ 𝓝[>] (0 : ℝ) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self
    have htend : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 (w 0)) :=
      (hw_cont.continuousWithinAt ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin hmem
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), w s = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hT] with s hs
      exact hIoc s (Ioo_subset_Ioc_self hs)
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  · exact hIoc τ ⟨hpos, hτ.2⟩

end RiemannLiouvillePositivity

/-! ### Part 3: Counterexample to Non-Strict Global Comparison and Perturbed Nonexistence -/

section Counterexample

/-- Nonexistence of any solution to the $\varepsilon$-perturbed initial value problem
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha u(\tau) = g(\tau, u(\tau)) + \varepsilon$,
$u(0) = u_0 + \varepsilon$ when $\varepsilon > 0$ and $0 \le g(0, u_0 + \varepsilon)$. -/
theorem not_exists_perturbed_abCFDESolutionOn_of_nonneg
    {B : ℝ → ℝ} {α T u₀ ε : ℝ} {g : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (hg0 : 0 ≤ g 0 (u₀ + ε)) :
    ¬ ∃ u : ℝ → ℝ, IsABCFDESolutionOn B α T (fun τ x ↦ g τ x + ε) (u₀ + ε) u := by
  rintro ⟨u, hu⟩
  have hcons := hu.consistent_at_zero hT
  linarith

/-- Critical-rate counterexample to the literal non-strict global comparison principle under
$m(0) \le \eta(0)$: for $T > 0$, $0 < \alpha < 1$, and $B(\alpha) > 0$, taking
$g(\tau, x) = \frac{B(\alpha)}{1 - \alpha} \max(x, 0)$, $m(\tau) = \tau^2$, and $\eta \equiv 0$,
$g$ is continuous and nonnegative for $x \ge 0$, $\eta$ is the maximal solution of the initial
value problem starting at $0$, $m \in H^1(0, T) \cap C([0, T])$ is $C^1$ with
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le g(\tau, m(\tau))$ on $[0, T]$ and
$m(0) \le \eta(0)$, yet $\eta(T) < m(T)$. -/
theorem abCaputo_globalComparison_counterexample
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    let g : ℝ → ℝ → ℝ := fun _ x ↦ (B α / (1 - α)) * max x 0
    let m : ℝ → ℝ := fun τ ↦ τ ^ 2
    let η : ℝ → ℝ := fun _ ↦ (0 : ℝ)
    Continuous (Function.uncurry g) ∧
      (∀ τ ∈ Icc 0 T, ∀ x ≥ 0, 0 ≤ g τ x) ∧
      IsMaximalABCFDESolutionOn B α T g 0 η ∧
      MemSobolevH1Icc 0 T m ∧
      ContDiffOn ℝ 1 m (Icc 0 T) ∧
      (∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 m τ ≤ g τ (m τ)) ∧
      m 0 ≤ η 0 ∧
      η T < m T ∧
      ¬ ∀ τ ∈ Icc 0 T, m τ ≤ η τ := by
  dsimp only
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hc_pos : 0 < B α / (1 - α) := div_pos hB h1α
  let g : ℝ → ℝ → ℝ := fun _ x ↦ (B α / (1 - α)) * max x 0
  let m : ℝ → ℝ := fun τ ↦ τ ^ 2
  let η : ℝ → ℝ := fun _ ↦ (0 : ℝ)
  have hg_cont : Continuous (Function.uncurry g) :=
    continuous_const.mul (continuous_snd.max continuous_const)
  have hg_nn : ∀ τ ∈ Icc 0 T, ∀ x ≥ 0, 0 ≤ g τ x := fun _ _ x hx ↦ by
    dsimp [g]; rw [max_eq_left hx]; exact mul_nonneg hc_pos.le hx
  have hη_sol : IsABCFDESolutionOn B α T g 0 η := by
    rw [isABCFDESolutionOn_iff]
    refine ⟨memSobolevH1Icc_zero 0 T, fun τ _ ↦ ?_, rfl⟩
    dsimp [g, η]
    rw [atanganaBaleanuCaputoDeriv_const, max_self, mul_zero]
  have hη_max : IsMaximalABCFDESolutionOn B α T g 0 η := by
    rw [isMaximalABCFDESolutionOn_iff]
    refine ⟨hη_sol, fun u hu τ hτ ↦ ?_⟩
    obtain ⟨hu_sob, hu_eq, hu0⟩ := isABCFDESolutionOn_iff.mp hu
    have hu_nn : ∀ s ∈ Icc 0 T, 0 ≤ u s :=
      abCaputo_lipschitz_comparison (f := fun _ _ ↦ (0 : ℝ)) (L := 0) (v := fun _ ↦ 0) (w := u)
        hα0 hα1 hB hc_pos (memSobolevH1Icc_zero 0 T) hu_sob
        (fun _ _ ↦ by simp)
        (fun s hs ↦ by
          rw [hu_eq s hs]
          exact mul_nonneg hc_pos.le (le_max_right _ _))
        (fun _ _ _ _ _ ↦ by simp)
        (by simp [hu0])
    have hu_lin : EqOn (atanganaBaleanuCaputoDeriv (B α) α 0 u)
        (fun s ↦ (B α / (1 - α)) * u s) (Icc 0 T) := fun s hs ↦ by
      rw [hu_eq s hs]
      dsimp [g]
      rw [max_eq_left (hu_nn s hs)]
    have hRL : ∀ s ∈ Icc 0 T, riemannLiouvilleIntegral α 0 u s = 0 := fun s hs ↦ by
      have hinv :=
        atanganaBaleanuIntegral_atanganaBaleanuCaputoDeriv_zero hα0 hα1 hB.ne' hu_sob hs
      rw [hu0, sub_zero,
        atanganaBaleanuIntegral_congr_Icc (B := B α) (α := α) hu_lin hs,
        atanganaBaleanuIntegral_def, smul_eq_mul, smul_eq_mul] at hinv
      have hsmul : riemannLiouvilleIntegral α 0 (fun s ↦ (B α / (1 - α)) * u s) s =
          (B α / (1 - α)) * riemannLiouvilleIntegral α 0 u s := by
        change riemannLiouvilleIntegral α 0 ((B α / (1 - α)) • u) s = _
        rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul]
      rw [hsmul] at hinv
      have h1 : ((1 - α) / B α) * ((B α / (1 - α)) * u s) = u s := by
        field_simp [hB.ne', h1α.ne']
      have h2 : (α / B α) * ((B α / (1 - α)) * riemannLiouvilleIntegral α 0 u s) =
          (α / (1 - α)) * riemannLiouvilleIntegral α 0 u s := by
        field_simp [hB.ne', h1α.ne']
      rw [h1, h2] at hinv
      have hmul : (α / (1 - α)) * riemannLiouvilleIntegral α 0 u s = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (div_pos hα0 h1α).ne'
    have hu_zero := eq_zero_of_riemannLiouvilleIntegral_eq_zero_of_nonneg
      hα0 hT hu_sob.continuousOn hu_nn hRL τ hτ
    dsimp [η]
    exact hu_zero.le
  obtain ⟨hm_sob, hm_cd, hm0, hm_ineq, hmT_pos⟩ :=
    abCaputo_linear_critical_counterexample (B := B) hT hα0 hα1 hB
  rw [zero_mul] at hmT_pos
  have hm_g : ∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 m τ ≤ g τ (m τ) :=
    fun τ hτ ↦ by
      have hle := hm_ineq τ hτ
      dsimp [g, m] at hle ⊢
      rwa [max_eq_left (sq_nonneg τ)]
  refine ⟨hg_cont, hg_nn, hη_max, hm_sob, hm_cd, hm_g, by simp [hm0],
    hmT_pos, fun hall ↦ ?_⟩
  exact (hall T ⟨hT.le, le_rfl⟩).not_gt hmT_pos

end Counterexample

/-! ### Part 4: Sharp Repaired Global Comparison Theorems and Modulus Helper -/

section RepairedGlobalComparison

/-- Sharp repaired comparison principle under strict initial separation $m(0) < \eta(0)$: if
$0 < \alpha < 1$, $B(\alpha) > 0$, $m, \eta \in H^1(0, T) \cap C([0, T])$,
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le g(\tau, m(\tau))$ and
$g(\tau, \eta(\tau)) \le {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \eta(\tau)$ on $[0, T]$,
and $m(0) < \eta(0)$, then $m(\tau) < \eta(\tau)$ for all $\tau \in [0, T]$. -/
theorem abCaputo_comparison_of_lt_zero
    {B : ℝ → ℝ} {α T : ℝ} {g : ℝ → ℝ → ℝ} {m η : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hm : MemSobolevH1Icc 0 T m) (hη : MemSobolevH1Icc 0 T η)
    (hm_ineq : ∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 m τ ≤ g τ (m τ))
    (hη_ineq : ∀ τ ∈ Icc 0 T, g τ (η τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 η τ)
    (h0 : m 0 < η 0) :
    ∀ τ ∈ Icc 0 T, m τ < η τ := by
  intro τ₁ hτ₁
  by_contra hnot
  let d : ℝ → ℝ := m - η
  have hd_sob : MemSobolevH1Icc 0 T d := hm.sub hη
  obtain ⟨τ₀, hτ₀_Ioc, hd_zero, hd_lt_before⟩ :=
    exists_first_crossing_zero_of_memSobolevH1Icc hd_sob (sub_neg.mpr h0)
      ⟨τ₁, hτ₁, not_lt.mpr (sub_nonneg.mpr (not_lt.mp hnot))⟩
  have hτ₀_Icc : τ₀ ∈ Icc 0 T := Ioc_subset_Icc_self hτ₀_Ioc
  have hD_pos : 0 < atanganaBaleanuCaputoDeriv (B α) α 0 d τ₀ :=
    abCaputo_pos_of_zero_of_neg_zero hα0 hα1 hB hd_sob hτ₀_Ioc (sub_neg.mpr h0) hd_zero
      fun τ hτ ↦ (hd_lt_before τ hτ).le
  have hm_ac :=
    (hm.mono le_rfl hτ₀_Ioc.1.le hτ₀_Ioc.2).absolutelyContinuousOnInterval hτ₀_Ioc.1.le
  have hη_ac :=
    (hη.mono le_rfl hτ₀_Ioc.1.le hτ₀_Ioc.2).absolutelyContinuousOnInterval hτ₀_Ioc.1.le
  rw [show d = m - η from rfl,
    atanganaBaleanuCaputoDeriv_sub_of_absolutelyContinuousOnInterval hα0 hm_ac hη_ac] at hD_pos
  have hmη_eq : m τ₀ = η τ₀ := sub_eq_zero.mp hd_zero
  have h1 := hm_ineq τ₀ hτ₀_Icc
  have h2 := hη_ineq τ₀ hτ₀_Icc
  rw [hmη_eq] at h1
  linarith

/-- Sharp repaired comparison principle under $m(0) \le \eta(0)$ and a sub-critical one-sided
Lipschitz bound $L < B(\alpha) / (1 - \alpha)$: if $0 < \alpha < 1$, $B(\alpha) > 0$,
$m, \eta \in H^1(0, T) \cap C([0, T])$,
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le g(\tau, m(\tau))$ and
$g(\tau, \eta(\tau)) \le {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \eta(\tau)$ on $[0, T]$,
$g(\tau, x) - g(\tau, y) \le L (x - y)$ whenever $y \le x$ and $\tau \in [0, T]$, and
$m(0) \le \eta(0)$, then $m(\tau) \le \eta(\tau)$ for all $\tau \in [0, T]$. -/
theorem abCaputo_comparison_of_le_of_oneSidedLipschitz
    {B : ℝ → ℝ} {α T L : ℝ} {g : ℝ → ℝ → ℝ} {m η : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hL : L < B α / (1 - α))
    (hm : MemSobolevH1Icc 0 T m) (hη : MemSobolevH1Icc 0 T η)
    (hm_ineq : ∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 m τ ≤ g τ (m τ))
    (hη_ineq : ∀ τ ∈ Icc 0 T, g τ (η τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 η τ)
    (hlip : ∀ τ ∈ Icc 0 T, ∀ x y : ℝ, y ≤ x → g τ x - g τ y ≤ L * (x - y))
    (h0 : m 0 ≤ η 0) :
    ∀ τ ∈ Icc 0 T, m τ ≤ η τ :=
  abCaputo_lipschitz_comparison hα0 hα1 hB hL hm hη hm_ineq hη_ineq hlip h0

/-- Strict zero-gap modulus comparison for solutions of Atangana–Baleanu–Caputo initial value
problems: if $\omega$ solves the problem for $f$ with initial value $\omega_0$, $\eta$ solves the
problem for $g$ with initial value $u_0$, $|f(\tau, x)| \le g(\tau, |x|)$ whenever
$|x| \le \eta(\tau)$ for $\tau \in [0, T]$, and $|\omega_0| < u_0$, then
$|\omega(\tau)| < \eta(\tau)$ for all $\tau \in [0, T]$. -/
theorem IsABCFDESolutionOn.abs_lt_of_comparison_lt_zero
    {B : ℝ → ℝ} {α T ω₀ u₀ : ℝ} {f g : ℝ → ℝ → ℝ} {ω η : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hω : IsABCFDESolutionOn B α T f ω₀ ω)
    (hη : IsABCFDESolutionOn B α T g u₀ η)
    (hfg : ∀ τ ∈ Icc 0 T, ∀ x : ℝ, |x| ≤ η τ → |f τ x| ≤ g τ |x|)
    (h0 : |ω₀| < u₀) :
    ∀ τ ∈ Icc 0 T, |ω τ| < η τ := by
  obtain ⟨hω_sob, hω_eq, hω_0⟩ := isABCFDESolutionOn_iff.mp hω
  obtain ⟨hη_sob, hη_eq, hη_0⟩ := isABCFDESolutionOn_iff.mp hη
  intro τ₁ hτ₁
  by_contra hnot
  let m : ℝ → ℝ := fun τ ↦ |ω τ|
  let d : ℝ → ℝ := m - η
  have hm_sob : MemSobolevH1Icc 0 T m := hω_sob.abs
  have hd_sob : MemSobolevH1Icc 0 T d := hm_sob.sub hη_sob
  have hd0 : d 0 < 0 := by
    dsimp [d, m]
    rw [hω_0, hη_0]
    exact sub_neg.mpr h0
  obtain ⟨τ₀, hτ₀_Ioc, hd_zero, hd_lt_before⟩ :=
    exists_first_crossing_zero_of_memSobolevH1Icc hd_sob hd0
      ⟨τ₁, hτ₁, not_lt.mpr (sub_nonneg.mpr (not_lt.mp hnot))⟩
  have hτ₀_Icc : τ₀ ∈ Icc 0 T := Ioc_subset_Icc_self hτ₀_Ioc
  have hD_pos : 0 < atanganaBaleanuCaputoDeriv (B α) α 0 d τ₀ :=
    abCaputo_pos_of_zero_of_neg_zero hα0 hα1 hB hd_sob hτ₀_Ioc hd0 hd_zero
      fun τ hτ ↦ (hd_lt_before τ hτ).le
  have hm_ac :=
    (hm_sob.mono le_rfl hτ₀_Ioc.1.le hτ₀_Ioc.2).absolutelyContinuousOnInterval hτ₀_Ioc.1.le
  have hη_ac :=
    (hη_sob.mono le_rfl hτ₀_Ioc.1.le hτ₀_Ioc.2).absolutelyContinuousOnInterval hτ₀_Ioc.1.le
  have hω_ac :=
    (hω_sob.mono le_rfl hτ₀_Ioc.1.le hτ₀_Ioc.2).absolutelyContinuousOnInterval hτ₀_Ioc.1.le
  rw [show d = m - η from rfl,
    atanganaBaleanuCaputoDeriv_sub_of_absolutelyContinuousOnInterval hα0 hm_ac hη_ac] at hD_pos
  have hkato : atanganaBaleanuCaputoDeriv (B α) α 0 m τ₀ ≤
      |atanganaBaleanuCaputoDeriv (B α) α 0 ω τ₀| :=
    atanganaBaleanuCaputoDeriv_abs_le hα0 hα1 hB hω_ac ⟨hτ₀_Ioc.1.le, le_rfl⟩
  have hη_eq_m : |ω τ₀| = η τ₀ := sub_eq_zero.mp hd_zero
  have hle_fg : |f τ₀ (ω τ₀)| ≤ g τ₀ |ω τ₀| := hfg τ₀ hτ₀_Icc (ω τ₀) hη_eq_m.le
  rw [hω_eq τ₀ hτ₀_Icc] at hkato
  rw [hη_eq τ₀ hτ₀_Icc, ← hη_eq_m] at hD_pos
  linarith

/-- Joint non-vacuity witness for `abCaputo_comparison_of_lt_zero` and
`abCaputo_comparison_of_le_of_oneSidedLipschitz` on non-constant, nonnegative functions over
$[0, T]$ ($T > 0$) with a nonnegative continuous right-hand side $g(\tau, x) = L \max(x - 2, 0)$
attaining the sub-critical one-sided Lipschitz constant $L = B(\alpha) / (2(1 - \alpha))$. -/
theorem abCaputo_globalComparison_witness
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    let L : ℝ := B α / (2 * (1 - α))
    let g : ℝ → ℝ → ℝ := fun _ x ↦ L * max (x - 2) 0
    let m : ℝ → ℝ := fun τ ↦ 1 / 2 - τ / (2 * (T + 1))
    let η : ℝ → ℝ := fun τ ↦ 1 + τ / (T + 1)
    0 < L ∧
      L < B α / (1 - α) ∧
      Continuous (Function.uncurry g) ∧
      (∀ τ x, 0 ≤ g τ x) ∧
      m 0 ≠ m T ∧
      η 0 ≠ η T ∧
      (∀ τ ∈ Icc 0 T, 0 ≤ m τ) ∧
      (∀ τ ∈ Icc 0 T, 0 ≤ η τ) ∧
      MemSobolevH1Icc 0 T m ∧
      MemSobolevH1Icc 0 T η ∧
      (∀ τ ∈ Icc 0 T, ∀ x y : ℝ, y ≤ x → g τ x - g τ y ≤ L * (x - y)) ∧
      g 0 3 - g 0 2 = L * (3 - 2) ∧
      (∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 m τ ≤ g τ (m τ)) ∧
      (∀ τ ∈ Icc 0 T, g τ (η τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 η τ) ∧
      m 0 < η 0 ∧
      m 0 ≤ η 0 ∧
      (∀ τ ∈ Icc 0 T, m τ < η τ) ∧
      (∀ τ ∈ Icc 0 T, m τ ≤ η τ) := by
  dsimp only
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let L : ℝ := B α / (2 * (1 - α))
  let g : ℝ → ℝ → ℝ := fun _ x ↦ L * max (x - 2) 0
  let m : ℝ → ℝ := fun τ ↦ 1 / 2 - τ / (2 * (T + 1))
  let η : ℝ → ℝ := fun τ ↦ 1 + τ / (T + 1)
  have hL_pos : 0 < L := div_pos hB (mul_pos zero_lt_two h1α)
  have hL_lt : L < B α / (1 - α) := by
    dsimp [L]
    rw [div_lt_div_iff_of_pos_left hB (mul_pos zero_lt_two h1α) h1α]
    linarith
  have hm_sob : MemSobolevH1Icc 0 T m :=
    memSobolevH1Icc_of_contDiffOn
      (contDiffOn_const.sub (contDiffOn_id.div_const (2 * (T + 1)))) hT.le
  have hη_sob : MemSobolevH1Icc 0 T η :=
    memSobolevH1Icc_of_contDiffOn
      (contDiffOn_const.add (contDiffOn_id.div_const (T + 1))) hT.le
  have hlip : ∀ τ ∈ Icc 0 T, ∀ x y : ℝ, y ≤ x → g τ x - g τ y ≤ L * (x - y) := by
    intro _ _ x y hyx
    dsimp [g]
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hL_pos.le
    rcases le_total (x - 2) 0 with hx0 | hx0
    · rw [max_eq_right hx0, max_eq_right (by linarith : y - 2 ≤ 0)]; linarith
    · rw [max_eq_left hx0]
      rcases le_total (y - 2) 0 with hy0 | hy0
      · rw [max_eq_right hy0]; linarith
      · rw [max_eq_left hy0]; linarith
  have hm_ineq : ∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 m τ ≤ g τ (m τ) := by
    intro τ hτ
    have hg_zero : g τ (m τ) = 0 := by
      dsimp [g, m]
      rw [max_eq_right (by linarith [div_nonneg hτ.1 (by linarith : 0 ≤ 2 * (T + 1))]), mul_zero]
    rw [hg_zero, atanganaBaleanuCaputoDeriv_def, smul_eq_mul]
    have hderiv_m : deriv m = fun _ ↦ -(2 * (T + 1))⁻¹ := funext fun s ↦ by
      have hd : HasDerivAt m (0 - 1 / (2 * (T + 1))) s :=
        (hasDerivAt_const s (1 / 2 : ℝ)).sub ((hasDerivAt_id' s).div_const (2 * (T + 1)))
      rw [hd.deriv]; ring
    rw [hderiv_m]
    refine mul_nonpos_of_nonneg_of_nonpos (div_pos hB h1α).le
      (setIntegral_nonpos measurableSet_Ioo fun s hs ↦ ?_)
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mittagLefflerOne_abKernel_pos hα0 hα1 hs.2.le).le
      (neg_nonpos.mpr (inv_pos.mpr (by linarith)).le)
  have hη_ineq : ∀ τ ∈ Icc 0 T, g τ (η τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 η τ := by
    intro τ hτ
    have hdiv : τ / (T + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hτ.2])
    have hg_zero : g τ (η τ) = 0 := by
      dsimp [g, η]; rw [max_eq_right (by linarith), mul_zero]
    rw [hg_zero, atanganaBaleanuCaputoDeriv_def, smul_eq_mul]
    have hderiv_η : deriv η = fun _ ↦ (T + 1)⁻¹ := funext fun s ↦ by
      have hd : HasDerivAt η (0 + 1 / (T + 1)) s :=
        (hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id' s).div_const (T + 1))
      rw [hd.deriv]; ring
    rw [hderiv_η]
    refine mul_nonneg (div_pos hB h1α).le (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_)
    rw [smul_eq_mul]
    exact mul_nonneg (mittagLefflerOne_abKernel_pos hα0 hα1 hs.2.le).le
      (inv_pos.mpr (by linarith)).le
  have hm_nn : ∀ τ ∈ Icc 0 T, 0 ≤ m τ := fun τ hτ ↦ by
    dsimp [m]
    have hdiv : τ / (2 * (T + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) zero_lt_two]; nlinarith [hτ.2]
    linarith
  have hη_nn : ∀ τ ∈ Icc 0 T, 0 ≤ η τ := fun τ hτ ↦ by
    dsimp [η]; linarith [div_nonneg hτ.1 (by linarith : 0 ≤ T + 1)]
  have hm_nonconst : m 0 ≠ m T := fun heq ↦ by
    dsimp [m] at heq; rw [zero_div] at heq
    linarith [div_pos hT (by linarith : 0 < 2 * (T + 1))]
  have hη_nonconst : η 0 ≠ η T := fun heq ↦ by
    dsimp [η] at heq; rw [zero_div] at heq
    linarith [div_pos hT (by linarith : 0 < T + 1)]
  have h0_lt : m 0 < η 0 := by dsimp [m, η]; norm_num
  refine ⟨hL_pos, hL_lt,
    continuous_const.mul ((continuous_snd.sub continuous_const).max continuous_const),
    fun _ _ ↦ mul_nonneg hL_pos.le (le_max_right _ _), hm_nonconst, hη_nonconst, hm_nn, hη_nn,
    hm_sob, hη_sob, hlip, by norm_num, hm_ineq, hη_ineq, h0_lt, h0_lt.le,
    abCaputo_comparison_of_lt_zero hα0 hα1 hB hm_sob hη_sob hm_ineq hη_ineq h0_lt,
    abCaputo_comparison_of_le_of_oneSidedLipschitz hα0 hα1 hB hL_lt hm_sob hη_sob
      hm_ineq hη_ineq hlip h0_lt.le⟩

end RepairedGlobalComparison

end Papers.arxiv_2007_09132
