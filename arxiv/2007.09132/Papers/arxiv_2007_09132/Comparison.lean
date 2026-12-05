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

public import Papers.arxiv_2007_09132.ExtremumEstimates

import PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuGronwall

/-!
# Comparison Principles and Initial-Value Consistency for ABC-FDEs (`arXiv:2007.09132v1`)

Formalizes Section 4 (Theorems 4.1, 4.2, 4.4, and 4.5, Corollaries 4.3 and 4.6, and Remark 4.7) of
Kishor D. Kucche and Sagar T. Sutar, *Analysis of Nonlinear Fractional Differential Equations
Involving Atangana--Baleanu--Caputo Derivative*, `arXiv:2007.09132v1`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2007_09132.abCaputo_strict_comparison`,
  `Papers.arxiv_2007_09132.abCaputo_strict_comparison_witness`: strict differential inequality
  comparison principle on $[0, T]$ and a smooth non-vacuity witness satisfying all hypotheses at
  $\tau = 0$.
- `Papers.arxiv_2007_09132.abCaputo_lipschitz_comparison`,
  `Papers.arxiv_2007_09132.IsABCFDESolutionOn.eqOn_of_oneSidedLipschitz`,
  `Papers.arxiv_2007_09132.abCaputo_lipschitz_comparison_witness`,
  `Papers.arxiv_2007_09132.abCaputo_mittagLefflerOne_rpow_zero_lt`: non-strict comparison
  principle under the sub-critical one-sided Lipschitz threshold $L < B(\alpha) / (1 - \alpha)$,
  resulting solution uniqueness on $[0, T]$, a non-constant witness at
  $L = B(\alpha) / (2(1 - \alpha))$, and the $\tau = 0$ counterexample to Equations (4.3)–(4.5).
- `Papers.arxiv_2007_09132.abCaputo_linear_critical_counterexample`,
  `Papers.arxiv_2007_09132.abCaputo_linear_subcritical_prefactor_counterexample`,
  `Papers.arxiv_2007_09132.abCaputo_linear_comparison_of_nonpos`,
  `Papers.arxiv_2007_09132.abCaputo_linear_gronwall_of_nonneg`: counterexamples to the
  critical-rate linear bound at $L = B(\alpha) / (1 - \alpha)$ and to the unadjusted Mittag-Leffler
  prefactor, paired with the sharp sub-critical linear comparison and Grönwall inequalities.
- `Papers.arxiv_2007_09132.abCaputo_periodic_antitone_counterexample`,
  `Papers.arxiv_2007_09132.abCaputo_periodic_comparison_Ioc`,
  `Papers.arxiv_2007_09132.abCaputo_strictAnti_comparison`,
  `Papers.arxiv_2007_09132.abCaputo_periodic_comparison_witness`: counterexample to periodic
  comparison under weak antitonicity and sharp repaired periodic and `[0, T]` comparison theorems
  under strict antitonicity.
- `Papers.arxiv_2007_09132.integral_mittagLefflerOne_abRate_eq`,
  `Papers.arxiv_2007_09132.abCaputo_abs_le_mittagLeffler_mul`,
  `Papers.arxiv_2007_09132.abCaputo_exists_mittagLeffler_bound_of_contDiffOn`,
  `Papers.arxiv_2007_09132.abCaputo_rhs_eval_zero`,
  `Papers.arxiv_2007_09132.IsABCFDESolutionOn.consistent_at_zero`,
  `Papers.arxiv_2007_09132.IsABVolterraSolutionOn.apply_zero_eq_iff`: quantitative $E_{\alpha, 2}$
  upper bound on ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau)$, vanishing at $\tau = 0$,
  and the initial-value consistency criterion $f(0, \omega_0) = 0$.

## Source correspondence

* `main.tex`:
  - Section 4, Theorem 4.1 (lines 244–256): `abCaputo_strict_comparison` and
    `abCaputo_strict_comparison_witness`.
  - Section 4, Theorem 4.2 (lines 286–295): `abCaputo_lipschitz_comparison`,
    `IsABCFDESolutionOn.eqOn_of_oneSidedLipschitz`, `abCaputo_lipschitz_comparison_witness`, and
    `abCaputo_mittagLefflerOne_rpow_zero_lt` (lines 315–325).
  - Section 4, Corollary 4.3 (unlabelled `cor`, lines 349–354):
    `abCaputo_linear_critical_counterexample`,
    `abCaputo_linear_subcritical_prefactor_counterexample`, `abCaputo_linear_comparison_of_nonpos`,
    and `abCaputo_linear_gronwall_of_nonneg`.
  - Section 4, Theorem 4.4 (unlabelled `theorem`, lines 373–383):
    `abCaputo_periodic_antitone_counterexample`, `abCaputo_periodic_comparison_Ioc`,
    `abCaputo_strictAnti_comparison`, and `abCaputo_periodic_comparison_witness`.
  - Section 4, Theorem 4.5 (lines 389–401):
    `integral_mittagLefflerOne_abRate_eq`, `abCaputo_abs_le_mittagLeffler_mul`,
    `abCaputo_exists_mittagLeffler_bound_of_contDiffOn`, and
    `MeasureTheory.atanganaBaleanuCaputoDeriv_same`.
  - Section 4, Corollary 4.6 (lines 403–408): `abCaputo_rhs_eval_zero`.
  - Section 4, Remark 4.7 (unlabelled `rem`, lines 409–411):
    `IsABCFDESolutionOn.consistent_at_zero` and `IsABVolterraSolutionOn.apply_zero_eq_iff`.

## Formalization notes

1. **Intermediate perturbation step in Theorem 4.2 and statement discrepancies in Corollary 4.3**
   (lines 314–369):
   - In the proof of Theorem 4.2, Equations (4.3)–(4.5) apply Lemma 2.2 at $\beta = 1, \lambda = 1$
     to assert
     ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha (\mathbb{E}_\alpha(\tau^\alpha)) \ge
     \frac{B(\alpha)}{1 - \alpha} \mathbb{E}_\alpha(\tau^\alpha)$ on $[0, T]$, which fails at
     $\tau = 0$ where the left-hand side is $0$ and the right-hand side is
     $B(\alpha) / (1 - \alpha) > 0$ (`abCaputo_mittagLefflerOne_rpow_zero_lt`). Theorem 4.2 itself
     holds unconditionally for all $L < B(\alpha) / (1 - \alpha)$ (without requiring $L > 0$) via
     the stepwise integration-by-parts lower bound (`abCaputo_lipschitz_comparison`).
   - Corollary 4.3 states that ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le
     \frac{B(\alpha)}{1 - \alpha} m(\tau)$ with $m(0) = m_0$ implies
     $m(\tau) \le m_0 \mathbb{E}_\alpha(\tau^\alpha)$ on $[0, T]$. At the critical rate
     $L = B(\alpha) / (1 - \alpha)$ with $m_0 = 0$, the smooth function $m(\tau) = \tau^2$ satisfies
     all hypotheses yet $m(T) = T^2 > 0$ (`abCaputo_linear_critical_counterexample`). Moreover, even
     at a strictly sub-critical rate $0 < L < B(\alpha) / (1 - \alpha)$ (such as $\alpha = 1 / 2$,
     $B \equiv 1$, $L = 1 < 2$, $m_0 = 1$), $m(\tau) = 2 - e^{-100\tau}$ satisfies
     ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le L m(\tau)$ on $[0, 1]$ yet exceeds
     $m_0 \mathbb{E}_\alpha(\tau^\alpha)$ at $\tau = 1 / 100$
     (`abCaputo_linear_subcritical_prefactor_counterexample`), because the Volterra prefactor
     $\frac{B(\alpha)}{B(\alpha) - (1 - \alpha) L}$ exceeds $1$ whenever $L > 0$. The sharp
     sub-critical nonpositivity comparison (`abCaputo_linear_comparison_of_nonpos`) and Grönwall
     bound (`abCaputo_linear_gronwall_of_nonneg`) supply the exact prefactor and rate.
2. **Statement discrepancy in periodic comparison Theorem 4.4** (lines 373–383): Theorem 4.4 assumes
   $f(\tau, \omega)$ is merely non-increasing (`Antitone (f τ)`) rather than strictly decreasing
   (`StrictAnti (f τ)`). For constant $f \equiv 0$, $v \equiv 1$, and $w \equiv 0$, all hypotheses
   hold on $[0, T]$ while $v(\tau) = 1 > 0 = w(\tau)$ everywhere
   (`abCaputo_periodic_antitone_counterexample`). Under `StrictAnti (f τ)` on $(0, T]$ with
   $v(0) \le v(T)$ and $w(T) \le w(0)$, the comparison $v \le w$ holds on $[0, T]$
   (`abCaputo_periodic_comparison_Ioc`); if the differential inequalities and `StrictAnti (f τ)`
   also hold at $\tau = 0$, then ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha v(0) =
   {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha w(0) = 0$ already forces $v(0) \le w(0)$ without
   requiring boundary inequalities (`abCaputo_strictAnti_comparison`).
-/

@[expose] public section

namespace Papers.arxiv_2007_09132

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Part 1: Strict Comparison Principle -/

section StrictComparison

/-- Strict comparison principle for Atangana–Baleanu–Caputo fractional differential inequalities:
if $0 < \alpha < 1$, $B(\alpha) > 0$, $v, w \in H^1(0, T) \cap C([0, T])$, $v(0) < w(0)$, and on
$[0, T]$ we have ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha v(\tau) \le f(\tau, v(\tau))$ and
$f(\tau, w(\tau)) \le {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha w(\tau)$ with at least one of the
two inequalities strict throughout $[0, T]$, then $v(\tau) < w(\tau)$ for all $\tau \in [0, T]$. -/
theorem abCaputo_strict_comparison
    {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {v w : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hv : MemSobolevH1Icc 0 T v) (hw : MemSobolevH1Icc 0 T w)
    (hstrict :
      ((∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ < f τ (v τ)) ∧
        (∀ τ ∈ Icc 0 T, f τ (w τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 w τ)) ∨
      ((∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ ≤ f τ (v τ)) ∧
        (∀ τ ∈ Icc 0 T, f τ (w τ) < atanganaBaleanuCaputoDeriv (B α) α 0 w τ)))
    (h0 : v 0 < w 0) :
    ∀ τ ∈ Icc 0 T, v τ < w τ := by
  intro τ₁ hτ₁
  by_contra hnot
  have hT : 0 ≤ T := hτ₁.1.trans hτ₁.2
  let m : ℝ → ℝ := v - w
  have hm_sob : MemSobolevH1Icc 0 T m := hv.sub hw
  let g : ℝ → ℝ := fun τ ↦ m (max 0 (min T τ))
  have hg_cont : Continuous g :=
    hm_sob.continuousOn.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  let s : Set ℝ := Icc 0 T ∩ g ⁻¹' Ici 0
  have hs_eq : ∀ {τ : ℝ}, τ ∈ Icc 0 T → (τ ∈ s ↔ 0 ≤ m τ) := fun {τ} hτ ↦ by
    simp [s, g, hτ.1, hτ.2]
  have hs_closed : IsClosed s := isClosed_Icc.inter (isClosed_Ici.preimage hg_cont)
  have hs_ne : s.Nonempty := ⟨τ₁, (hs_eq hτ₁).mpr (sub_nonneg.mpr (not_lt.mp hnot))⟩
  have hs_bdd : BddBelow s := ⟨0, fun _ h ↦ h.1.1⟩
  let τ₀ : ℝ := sInf s
  have hτ₀_mem : τ₀ ∈ s := hs_closed.csInf_mem hs_ne hs_bdd
  have hτ₀_Icc : τ₀ ∈ Icc 0 T := hτ₀_mem.1
  have hm_τ₀_ge : 0 ≤ m τ₀ := (hs_eq hτ₀_Icc).mp hτ₀_mem
  have hτ₀_pos : 0 < τ₀ := by
    refine lt_of_le_of_ne hτ₀_Icc.1 fun hzero ↦ ?_
    have hm0_ge : 0 ≤ m 0 := hzero ▸ hm_τ₀_ge
    dsimp [m] at hm0_ge
    linarith
  have hm_lt_before : ∀ τ ∈ Ico 0 τ₀, m τ < 0 := fun τ hτ ↦ by
    by_contra hge
    have hmem : τ ∈ s :=
      (hs_eq ⟨hτ.1, hτ.2.le.trans hτ₀_Icc.2⟩).mpr (not_lt.mp hge)
    exact (csInf_le hs_bdd hmem).not_gt hτ.2
  have hm_τ₀_le : m τ₀ ≤ 0 := by
    have hnhds : Icc 0 T ∈ 𝓝[<] τ₀ :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hτ₀_pos)
        fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans hτ₀_Icc.2⟩
    have htend : Tendsto m (𝓝[<] τ₀) (𝓝 (m τ₀)) :=
      (hm_sob.continuousOn.continuousWithinAt hτ₀_Icc).mono_of_mem_nhdsWithin hnhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hτ₀_pos] with τ hτ
    exact (hm_lt_before τ (Ioo_subset_Ico_self hτ)).le
  have hm_τ₀_zero : m τ₀ = 0 := le_antisymm hm_τ₀_le hm_τ₀_ge
  have hvw_eq : v τ₀ = w τ₀ := sub_eq_zero.mp hm_τ₀_zero
  have hD_nonneg : 0 ≤ atanganaBaleanuCaputoDeriv (B α) α 0 m τ₀ :=
    abCaputo_nonneg_of_zero_of_nonpos hα0 hα1 hB hm_sob ⟨hτ₀_pos, hτ₀_Icc.2⟩ hm_τ₀_zero
      fun τ hτ ↦ (hm_lt_before τ hτ).le
  have hv_ac := (hv.mono le_rfl hτ₀_pos.le hτ₀_Icc.2).absolutelyContinuousOnInterval hτ₀_pos.le
  have hw_ac := (hw.mono le_rfl hτ₀_pos.le hτ₀_Icc.2).absolutelyContinuousOnInterval hτ₀_pos.le
  rw [atanganaBaleanuCaputoDeriv_sub_of_absolutelyContinuousOnInterval hα0 hv_ac hw_ac] at hD_nonneg
  rcases hstrict with ⟨hv_lt, hw_le⟩ | ⟨hv_le, hw_lt⟩
  · have h1 := hv_lt τ₀ hτ₀_Icc
    have h2 := hw_le τ₀ hτ₀_Icc
    rw [hvw_eq] at h1
    linarith
  · have h1 := hv_le τ₀ hτ₀_Icc
    have h2 := hw_lt τ₀ hτ₀_Icc
    rw [hvw_eq] at h1
    linarith

/-- Non-vacuity witness for `abCaputo_strict_comparison`: for $T > 0$, $0 < \alpha < 1$, and
$B(\alpha) > 0$, the functions $f(\tau, x) = -x$, $v(\tau) = -1$, and $w(\tau) = 1$ satisfy all
regularity and strict differential inequality hypotheses on $[0, T]$ (including at $\tau = 0$) and
yield $v(\tau) < w(\tau)$ across $[0, T]$. -/
theorem abCaputo_strict_comparison_witness
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    let f : ℝ → ℝ → ℝ := fun _ x ↦ -x
    let v : ℝ → ℝ := fun _ ↦ -1
    let w : ℝ → ℝ := fun _ ↦ 1
    (Ioo 0 T).Nonempty ∧
      Continuous f.uncurry ∧
      MemSobolevH1Icc 0 T v ∧
      MemSobolevH1Icc 0 T w ∧
      (∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ < f τ (v τ)) ∧
      (∀ τ ∈ Icc 0 T, f τ (w τ) < atanganaBaleanuCaputoDeriv (B α) α 0 w τ) ∧
      v 0 < w 0 ∧
      (∀ τ ∈ Icc 0 T, v τ < w τ) := by
  dsimp only
  let f : ℝ → ℝ → ℝ := fun _ x ↦ -x
  let v : ℝ → ℝ := fun _ ↦ -1
  let w : ℝ → ℝ := fun _ ↦ 1
  have hv : MemSobolevH1Icc 0 T v := memSobolevH1Icc_const 0 T (-1)
  have hw : MemSobolevH1Icc 0 T w := memSobolevH1Icc_const 0 T 1
  have hv_lt : ∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ < f τ (v τ) := by
    intro τ _
    simp [v, f]
  have hw_lt : ∀ τ ∈ Icc 0 T, f τ (w τ) < atanganaBaleanuCaputoDeriv (B α) α 0 w τ := by
    intro τ _
    simp [w, f]
  have h0 : v 0 < w 0 := by dsimp [v, w]; norm_num
  exact ⟨⟨T / 2, by linarith, by linarith⟩, continuous_snd.neg, hv, hw, hv_lt, hw_lt, h0,
    abCaputo_strict_comparison hα0 hα1 hB hv hw
      (Or.inl ⟨hv_lt, fun τ hτ ↦ (hw_lt τ hτ).le⟩) h0⟩

end StrictComparison

/-! ### Part 2: One-Sided Lipschitz Comparison and Uniqueness -/

section LipschitzComparison

/-- Non-strict comparison principle under a sub-critical one-sided Lipschitz condition: if
$0 < \alpha < 1$, $B(\alpha) > 0$, $L < B(\alpha) / (1 - \alpha)$,
$v, w \in H^1(0, T) \cap C([0, T])$, $v(0) \le w(0)$,
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha v(\tau) \le f(\tau, v(\tau))$ and
$f(\tau, w(\tau)) \le {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha w(\tau)$ on $[0, T]$, and
$f(\tau, x) - f(\tau, y) \le L (x - y)$ whenever $y \le x$ and $\tau \in [0, T]$, then
$v(\tau) \le w(\tau)$ for all $\tau \in [0, T]$. -/
theorem abCaputo_lipschitz_comparison
    {B : ℝ → ℝ} {α T L : ℝ} {f : ℝ → ℝ → ℝ} {v w : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hL : L < B α / (1 - α))
    (hv : MemSobolevH1Icc 0 T v) (hw : MemSobolevH1Icc 0 T w)
    (hv_ineq : ∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ ≤ f τ (v τ))
    (hw_ineq : ∀ τ ∈ Icc 0 T, f τ (w τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 w τ)
    (hlip : ∀ τ ∈ Icc 0 T, ∀ x y : ℝ, y ≤ x → f τ x - f τ y ≤ L * (x - y))
    (h0 : v 0 ≤ w 0) :
    ∀ τ ∈ Icc 0 T, v τ ≤ w τ := by
  intro τ hτ
  have hT : 0 ≤ T := hτ.1.trans hτ.2
  have hm_ac : AbsolutelyContinuousOnInterval (v - w) 0 T :=
    (hv.sub hw).absolutelyContinuousOnInterval hT
  have hnonpos := nonpos_of_atanganaBaleanuCaputoDeriv_le_mul (B := B α) hα0 hα1 hB hL hT hm_ac
    (sub_nonpos.mpr h0) fun x hx hpos ↦ by
      have hv_ac := (hv.mono le_rfl hx.1 hx.2).absolutelyContinuousOnInterval hx.1
      have hw_ac := (hw.mono le_rfl hx.1 hx.2).absolutelyContinuousOnInterval hx.1
      rw [atanganaBaleanuCaputoDeriv_sub_of_absolutelyContinuousOnInterval hα0 hv_ac hw_ac]
      have hwx : w x ≤ v x := (sub_pos.mp hpos).le
      exact (sub_le_sub (hv_ineq x hx) (hw_ineq x hx)).trans (hlip x hx (v x) (w x) hwx)
  exact sub_nonpos.mp (hnonpos τ hτ)

/-- Uniqueness on $[0, T]$ for solutions of the Atangana–Baleanu–Caputo initial value problem under
a sub-critical one-sided Lipschitz condition $L < B(\alpha) / (1 - \alpha)$. -/
theorem IsABCFDESolutionOn.eqOn_of_oneSidedLipschitz
    {B : ℝ → ℝ} {α T L ω₀ : ℝ} {f : ℝ → ℝ → ℝ} {ω₁ ω₂ : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hL : L < B α / (1 - α))
    (h₁ : IsABCFDESolutionOn B α T f ω₀ ω₁)
    (h₂ : IsABCFDESolutionOn B α T f ω₀ ω₂)
    (hlip : ∀ τ ∈ Icc 0 T, ∀ x y : ℝ, y ≤ x → f τ x - f τ y ≤ L * (x - y)) :
    EqOn ω₁ ω₂ (Icc 0 T) := by
  rw [isABCFDESolutionOn_iff] at h₁ h₂
  intro τ hτ
  refine le_antisymm ?_ ?_
  · exact abCaputo_lipschitz_comparison hα0 hα1 hB hL h₁.1 h₂.1
      (fun s hs ↦ (h₁.2.1 s hs).le) (fun s hs ↦ (h₂.2.1 s hs).ge) hlip
      (h₁.2.2.trans_le h₂.2.2.symm.le) τ hτ
  · exact abCaputo_lipschitz_comparison hα0 hα1 hB hL h₂.1 h₁.1
      (fun s hs ↦ (h₂.2.1 s hs).le) (fun s hs ↦ (h₁.2.1 s hs).ge) hlip
      (h₂.2.2.trans_le h₁.2.2.symm.le) τ hτ

/-- Non-vacuity witness for `abCaputo_lipschitz_comparison` at the sub-critical rate
$L = B(\alpha) / (2(1 - \alpha))$ with non-constant smooth functions $v(\tau) = -2 - \tau$ and
$w(\tau) = -1 + \tau / (T + 1)$ on $[0, T]$ ($T > 0$). -/
theorem abCaputo_lipschitz_comparison_witness
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    let L : ℝ := B α / (2 * (1 - α))
    let f : ℝ → ℝ → ℝ := fun _ x ↦ L * max x 0
    let v : ℝ → ℝ := fun τ ↦ -2 - τ
    let w : ℝ → ℝ := fun τ ↦ -1 + τ / (T + 1)
    0 < L ∧
      L < B α / (1 - α) ∧
      v 0 ≠ v T ∧
      w 0 ≠ w T ∧
      MemSobolevH1Icc 0 T v ∧
      MemSobolevH1Icc 0 T w ∧
      (∀ τ ∈ Icc 0 T, ∀ x y : ℝ, y ≤ x → f τ x - f τ y ≤ L * (x - y)) ∧
      f 0 1 - f 0 0 = L * (1 - 0) ∧
      (∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ ≤ f τ (v τ)) ∧
      (∀ τ ∈ Icc 0 T, f τ (w τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 w τ) ∧
      v 0 ≤ w 0 ∧
      (∀ τ ∈ Icc 0 T, v τ ≤ w τ) := by
  dsimp only
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let L : ℝ := B α / (2 * (1 - α))
  let f : ℝ → ℝ → ℝ := fun _ x ↦ L * max x 0
  let v : ℝ → ℝ := fun τ ↦ -2 - τ
  let w : ℝ → ℝ := fun τ ↦ -1 + τ / (T + 1)
  have hL_pos : 0 < L := div_pos hB (mul_pos zero_lt_two h1α)
  have hL_lt : L < B α / (1 - α) := by
    dsimp [L]
    rw [div_lt_div_iff_of_pos_left hB (mul_pos zero_lt_two h1α) h1α]
    linarith
  have hv_sob : MemSobolevH1Icc 0 T v :=
    memSobolevH1Icc_of_contDiffOn (contDiffOn_const.sub contDiffOn_id) hT.le
  have hw_sob : MemSobolevH1Icc 0 T w :=
    memSobolevH1Icc_of_contDiffOn (contDiffOn_const.add (contDiffOn_id.div_const (T + 1))) hT.le
  have hlip : ∀ τ ∈ Icc 0 T, ∀ x y : ℝ, y ≤ x → f τ x - f τ y ≤ L * (x - y) := by
    intro _ _ x y hyx
    dsimp [f]
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hL_pos.le
    rcases le_total x 0 with hx0 | hx0
    · rw [max_eq_right hx0, max_eq_right (hyx.trans hx0)]
      linarith
    · rw [max_eq_left hx0]
      rcases le_total y 0 with hy0 | hy0
      · rw [max_eq_right hy0]; linarith
      · rw [max_eq_left hy0]
  have hv_ineq : ∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ ≤ f τ (v τ) := by
    intro τ hτ
    have hv_le0 : v τ ≤ 0 := by dsimp [v]; linarith [hτ.1]
    have hf_zero : f τ (v τ) = 0 := by dsimp [f]; rw [max_eq_right hv_le0, mul_zero]
    rw [hf_zero, atanganaBaleanuCaputoDeriv_def, smul_eq_mul]
    have hderiv_v : deriv v = fun _ ↦ -1 := funext fun s ↦ by
      have hd : HasDerivAt v (0 - 1) s := (hasDerivAt_const s (-2 : ℝ)).sub (hasDerivAt_id' s)
      rw [hd.deriv]; ring
    rw [hderiv_v]
    refine mul_nonpos_of_nonneg_of_nonpos (div_pos hB h1α).le ?_
    refine setIntegral_nonpos measurableSet_Ioo fun s hs ↦ ?_
    rw [smul_eq_mul, mul_neg_one, neg_nonpos]
    exact (mittagLefflerOne_abKernel_pos hα0 hα1 hs.2.le).le
  have hw_ineq : ∀ τ ∈ Icc 0 T, f τ (w τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 w τ := by
    intro τ hτ
    have hw_le0 : w τ ≤ 0 := by
      dsimp [w]
      have hdiv : τ / (T + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hτ.2])
      linarith
    have hf_zero : f τ (w τ) = 0 := by dsimp [f]; rw [max_eq_right hw_le0, mul_zero]
    rw [hf_zero, atanganaBaleanuCaputoDeriv_def, smul_eq_mul]
    have hderiv_w : deriv w = fun _ ↦ (T + 1)⁻¹ := funext fun s ↦ by
      have hd : HasDerivAt w (0 + 1 / (T + 1)) s :=
        (hasDerivAt_const s (-1 : ℝ)).add ((hasDerivAt_id' s).div_const (T + 1))
      rw [hd.deriv]; ring
    rw [hderiv_w]
    refine mul_nonneg (div_pos hB h1α).le (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_)
    rw [smul_eq_mul]
    exact mul_nonneg (mittagLefflerOne_abKernel_pos hα0 hα1 hs.2.le).le
      (inv_pos.mpr (by linarith)).le
  have h0 : v 0 ≤ w 0 := by dsimp [v, w]; norm_num
  have hw_nonconst : w 0 ≠ w T := by
    dsimp [w]
    rw [zero_div, add_zero]
    intro heq
    linarith [div_pos hT (by linarith : 0 < T + 1)]
  exact ⟨hL_pos, hL_lt, by dsimp [v]; linarith, hw_nonconst,
    hv_sob, hw_sob, hlip, by simp, hv_ineq, hw_ineq, h0,
    abCaputo_lipschitz_comparison hα0 hα1 hB hL_lt hv_sob hw_sob hv_ineq hw_ineq hlip h0⟩

/-- Counterexample at $\tau = 0$ to the intermediate inequality
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha (\mathbb{E}_\alpha(\tau^\alpha)) \ge
\frac{B(\alpha)}{1 - \alpha} \mathbb{E}_\alpha(\tau^\alpha)$ in the proof of Theorem 4.2
(`main.tex:315–325`): for $0 < \alpha < 1$ and $B(\alpha) > 0$, at $\tau = 0$ the left-hand side
is $0$ while the right-hand side equals $B(\alpha) / (1 - \alpha) > 0$. -/
theorem abCaputo_mittagLefflerOne_rpow_zero_lt
    {B : ℝ → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    atanganaBaleanuCaputoDeriv (B α) α 0 (fun τ : ℝ ↦ Real.mittagLefflerOne α (τ ^ α)) 0 = 0 ∧
      (B α / (1 - α)) * Real.mittagLefflerOne α ((0 : ℝ) ^ α) = B α / (1 - α) ∧
      atanganaBaleanuCaputoDeriv (B α) α 0 (fun τ : ℝ ↦ Real.mittagLefflerOne α (τ ^ α)) 0 <
        (B α / (1 - α)) * Real.mittagLefflerOne α ((0 : ℝ) ^ α) := by
  have h0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα0.ne'
  have hml : Real.mittagLefflerOne α 0 = 1 := Real.mittagLefflerOne_zero α
  have hrhs : (B α / (1 - α)) * Real.mittagLefflerOne α ((0 : ℝ) ^ α) = B α / (1 - α) := by
    rw [h0, hml, mul_one]
  refine ⟨atanganaBaleanuCaputoDeriv_same _ _ _ _, hrhs, ?_⟩
  rw [atanganaBaleanuCaputoDeriv_same, hrhs]
  exact div_pos hB (sub_pos.mpr hα1)

end LipschitzComparison

/-! ### Part 3: Linear Comparison and Grönwall Inequality — Counterexamples and Sharp Repairs -/

section LinearComparisonAndGronwall

/-- Critical-rate counterexample at $L = B(\alpha) / (1 - \alpha)$: for $T > 0$, $0 < \alpha < 1$,
and $B(\alpha) > 0$, the smooth function $m(\tau) = \tau^2$ satisfies $m \in H^1(0, T) \cap
C([0, T])$, $m(0) = 0$, and ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le
\frac{B(\alpha)}{1 - \alpha} m(\tau)$ across $[0, T]$, yet $m(T) = T^2 > 0 \cdot
E_\alpha(T^\alpha)$. -/
theorem abCaputo_linear_critical_counterexample
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    let m : ℝ → ℝ := fun τ ↦ τ ^ 2
    MemSobolevH1Icc 0 T m ∧
      ContDiffOn ℝ 1 m (Icc 0 T) ∧
      m 0 = 0 ∧
      (∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 m τ ≤ (B α / (1 - α)) * m τ) ∧
      0 * Real.mittagLefflerOne α (T ^ α) < m T := by
  dsimp only
  have hcrit := atanganaBaleanuCaputoDeriv_sub_sq_le_critical_mul (B := B α) hα0 hα1 hB
    (a := 0) (b := T) hT
  simp only [sub_zero] at hcrit
  have hcd : ContDiffOn ℝ 1 (fun τ : ℝ ↦ τ ^ 2) (Icc 0 T) := contDiffOn_id.pow 2
  refine ⟨memSobolevH1Icc_of_contDiffOn hcd hT.le, hcd, hcrit.2.1, hcrit.2.2.1, ?_⟩
  rw [zero_mul]
  exact hcrit.2.2.2

private lemma one_half_le_Gamma_half_mul_add_one :
    ∀ n : ℕ, (1 / 2 : ℝ) ≤ Real.Gamma ((1 / 2 : ℝ) * n + 1)
  | 0 => by simp; norm_num
  | 1 => by
    rw [Nat.cast_one, mul_one, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Real.Gamma_one_half_eq]
    have hsqrt : (1 : ℝ) ≤ √π := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    linarith
  | n + 2 => by
    have ih := one_half_le_Gamma_half_mul_add_one n
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * n + 1 := by positivity
    have harg : (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) + 1 = ((1 / 2 : ℝ) * n + 1) + 1 := by
      push_cast; ring
    rw [harg, Real.Gamma_add_one hpos.ne']
    have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith

/-- Sub-critical prefactor counterexample: at $\alpha = 1 / 2$, $B \equiv 1$, $T = 1$,
$L = 1 < 2 = B(\alpha) / (1 - \alpha)$, and $m_0 = 1$, the smooth function
$m(\tau) = 2 - e^{-100\tau}$ satisfies $m(0) = 1$ and
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^{1 / 2} m(\tau) \le 1 \cdot m(\tau)$ for all
$\tau \in [0, 1]$, yet at $\tau = 1 / 100 \in [0, 1]$ we have
$1 \cdot E_{1 / 2}(\tau^{1 / 2}) < m(\tau)$. -/
theorem abCaputo_linear_subcritical_prefactor_counterexample :
    let m : ℝ → ℝ := fun τ ↦ 2 - Real.exp (-100 * τ)
    IsABNormalization (fun _ ↦ 1) ∧
      (0 : ℝ) < 1 ∧
      (1 : ℝ) < (1 : ℝ) / (1 - (1 / 2 : ℝ)) ∧
      MemSobolevH1Icc 0 1 m ∧
      ContDiffOn ℝ 1 m (Icc 0 1) ∧
      m 0 = 1 ∧
      (∀ τ ∈ Icc 0 1, atanganaBaleanuCaputoDeriv 1 (1 / 2) 0 m τ ≤ 1 * m τ) ∧
      (∃ τ ∈ Icc 0 1, 1 * Real.mittagLefflerOne (1 / 2) (τ ^ (1 / 2 : ℝ)) < m τ) := by
  dsimp only
  let m : ℝ → ℝ := fun τ ↦ 2 - Real.exp (-100 * τ)
  have hm_cd : ContDiff ℝ 1 m :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hm_sob : MemSobolevH1Icc 0 1 m := memSobolevH1Icc_of_contDiffOn hm_cd.contDiffOn zero_le_one
  have hderiv_m : ∀ s : ℝ, HasDerivAt m (100 * Real.exp (-100 * s)) s := fun s ↦ by
    have hd := (hasDerivAt_const s (2 : ℝ)).sub
      ((Real.hasDerivAt_exp (-100 * s)).comp s ((hasDerivAt_id s).const_mul (-100)))
    exact hd.congr_deriv (by ring)
  have hderiv_eq : deriv m = fun s ↦ 100 * Real.exp (-100 * s) :=
    funext fun s ↦ (hderiv_m s).deriv
  have hineq : ∀ τ ∈ Icc (0 : ℝ) 1,
      atanganaBaleanuCaputoDeriv 1 (1 / 2) 0 m τ ≤ 1 * m τ := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · simp [m]
    · rw [atanganaBaleanuCaputoDeriv_def, show deriv m = fun s ↦ 100 * Real.exp (-100 * s) from
          hderiv_eq, smul_eq_mul, show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num, one_mul]
      have hint_rhs : IntegrableOn (fun s : ℝ ↦ 100 * Real.exp (-100 * s)) (Ioo 0 τ) :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          100).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hk_cont : ContinuousOn
          (fun s : ℝ ↦ Real.mittagLefflerOne (1 / 2)
            (-(1 / 2 / (1 - 1 / 2)) * (τ - s) ^ (1 / 2 : ℝ)) •
              (100 * Real.exp (-100 * s))) (Icc 0 τ) :=
        ((Real.contDiff_mittagLefflerOne (by norm_num)).continuous.comp_continuousOn
          (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ ↦ Or.inr (by norm_num)))).smul
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
            100).continuousOn)
      have hint_lhs : IntegrableOn
          (fun s : ℝ ↦ Real.mittagLefflerOne (1 / 2)
            (-(1 / 2 / (1 - 1 / 2)) * (τ - s) ^ (1 / 2 : ℝ)) •
              (100 * Real.exp (-100 * s))) (Ioo 0 τ) :=
        (hk_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hle_int : (∫ s in Ioo 0 τ,
          Real.mittagLefflerOne (1 / 2) (-(1 / 2 / (1 - 1 / 2)) * (τ - s) ^ (1 / 2 : ℝ)) •
            (100 * Real.exp (-100 * s))) ≤ ∫ s in Ioo 0 τ, 100 * Real.exp (-100 * s) := by
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun s hs ↦ ?_
        rw [smul_eq_mul]
        exact mul_le_of_le_one_left (by positivity)
          (mittagLefflerOne_abKernel_le_one (by norm_num) (by norm_num) hs.2.le)
      have heval : (∫ s in Ioo 0 τ, 100 * Real.exp (-100 * s)) = 1 - Real.exp (-100 * τ) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpos.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := m)
            (fun s _ ↦ hderiv_m s)
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
              100).intervalIntegrable 0 τ)]
        dsimp [m]; rw [mul_zero, Real.exp_zero]; ring
      have hexp_pos : 0 < Real.exp (-100 * τ) := Real.exp_pos _
      simp only [smul_eq_mul] at hle_int
      dsimp [m]
      linarith
  have hex : ∃ τ ∈ Icc (0 : ℝ) 1,
      1 * Real.mittagLefflerOne (1 / 2) (τ ^ (1 / 2 : ℝ)) < m τ := by
    refine ⟨1 / 100, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hrpow : (1 / 100 : ℝ) ^ (1 / 2 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast (1 / 10 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [one_mul, hrpow, Real.mittagLefflerOne_def]
    have hhs := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 1 / 2) 1 (1 / 10)
    rw [← hhs.tsum_eq, hhs.summable.tsum_eq_zero_add]
    simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, Real.Gamma_one, div_one]
    have htail_sum : Summable fun n : ℕ ↦
        (1 / 10 : ℝ) ^ (n + 1) / Real.Gamma ((1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) + 1) :=
      hhs.summable.comp_injective (add_left_injective 1)
    have hgeom : Summable fun n : ℕ ↦ (1 / 5 : ℝ) * (1 / 10 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 5)
    have htail_le : (∑' n : ℕ,
          (1 / 10 : ℝ) ^ (n + 1) / Real.Gamma ((1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) + 1)) ≤
        ∑' n : ℕ, (1 / 5 : ℝ) * (1 / 10 : ℝ) ^ n := by
      refine htail_sum.tsum_le_tsum (fun n ↦ ?_) hgeom
      have hG := one_half_le_Gamma_half_mul_add_one (n + 1)
      calc (1 / 10 : ℝ) ^ (n + 1) / Real.Gamma ((1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) + 1)
          ≤ (1 / 10 : ℝ) ^ (n + 1) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hG
        _ = (1 / 5 : ℝ) * (1 / 10 : ℝ) ^ n := by rw [pow_succ']; ring
    have hgeom_val : (∑' n : ℕ, (1 / 5 : ℝ) * (1 / 10 : ℝ) ^ n) = 2 / 9 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hexp_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
      have he1 : (2 : ℝ) < Real.exp 1 := by
        simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      simpa using he1
    dsimp [m]
    rw [show (-100 : ℝ) * (1 / 100) = -1 by norm_num]
    linarith
  exact ⟨isABNormalization_const_one, zero_lt_one, by norm_num, hm_sob, hm_cd.contDiffOn,
    by rw [mul_zero, Real.exp_zero]; norm_num, hineq, hex⟩

/-- Sharp sub-critical linear nonpositivity comparison: if $0 < \alpha < 1$, $B(\alpha) > 0$,
$L < B(\alpha) / (1 - \alpha)$, $m \in H^1(0, T) \cap C([0, T])$, $m(0) \le 0$, and
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le L m(\tau)$ on $[0, T]$, then
$m(\tau) \le 0$ for all $\tau \in [0, T]$. -/
theorem abCaputo_linear_comparison_of_nonpos
    {B : ℝ → ℝ} {α T L : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) (hL : L < B α / (1 - α))
    (hm : MemSobolevH1Icc 0 T m) (hm0 : m 0 ≤ 0)
    (hderiv : ∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 m τ ≤ L * m τ) :
    ∀ τ ∈ Icc 0 T, m τ ≤ 0 :=
  abCaputo_lipschitz_comparison (f := fun _ x ↦ L * x) (w := 0)
    hα0 hα1 hB hL hm (memSobolevH1Icc_zero 0 T) hderiv
    (fun _ _ ↦ by simp) (fun _ _ x y _ ↦ by ring_nf; rfl) hm0

/-- Sharp sub-critical Atangana–Baleanu Grönwall inequality on `MemSobolevH1Icc 0 T`: if
$0 < \alpha < 1$, $B(\alpha) > 0$, $0 \le L < B(\alpha) / (1 - \alpha)$,
$m \in H^1(0, T) \cap C([0, T])$, $m(0) = m_0 \ge 0$, and
${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau) \le L m(\tau)$ on $[0, T]$, then
$m(\tau) \le \frac{B(\alpha)}{B(\alpha) - (1 - \alpha) L} m_0
E_\alpha\bigl(\frac{\alpha L}{B(\alpha) - (1 - \alpha) L} \tau^\alpha\bigr)$ for all
$\tau \in [0, T]$. -/
theorem abCaputo_linear_gronwall_of_nonneg
    {B : ℝ → ℝ} {α T L m₀ : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hL0 : 0 ≤ L) (hL : L < B α / (1 - α))
    (hm : MemSobolevH1Icc 0 T m) (hm_init : m 0 = m₀) (hm₀ : 0 ≤ m₀)
    (hderiv : ∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 m τ ≤ L * m τ) :
    ∀ τ ∈ Icc 0 T,
      m τ ≤ (B α / (B α - (1 - α) * L)) * m₀ *
        Real.mittagLefflerOne α ((α * L / (B α - (1 - α) * L)) * τ ^ α) := by
  intro τ hτ
  have hT : 0 ≤ T := hτ.1.trans hτ.2
  have h := le_mul_mittagLefflerOne_of_atanganaBaleanuCaputoDeriv_le (B := B α)
    hα0 hα1 hB hL0 hL hT (hm.absolutelyContinuousOnInterval hT) (hm_init.symm ▸ hm₀) hderiv τ hτ
  simpa only [sub_zero, hm_init] using h

end LinearComparisonAndGronwall

/-! ### Part 4: Periodic Comparison Principle — Counterexample and Sharp Repairs -/

section PeriodicComparison

/-- Counterexample to periodic comparison under weak antitonicity (`Antitone (f τ)`): for any
$T \ge 0$, $\alpha \in \mathbb{R}$, and $B : \mathbb{R} \to \mathbb{R}$, taking $f \equiv 0$,
$v \equiv 1$, and $w \equiv 0$ satisfies all regularity, differential inequality, periodic
boundary, and weak antitonicity assumptions on $[0, T]$, yet $w(\tau) < v(\tau)$ throughout
$[0, T]$. -/
theorem abCaputo_periodic_antitone_counterexample
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 ≤ T) :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let v : ℝ → ℝ := fun _ ↦ 1
    let w : ℝ → ℝ := fun _ ↦ 0
    Continuous f.uncurry ∧
      MemSobolevH1Icc 0 T v ∧
      MemSobolevH1Icc 0 T w ∧
      (∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ ≤ f τ (v τ)) ∧
      v 0 ≤ v T ∧
      (∀ τ ∈ Icc 0 T, f τ (w τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 w τ) ∧
      w T ≤ w 0 ∧
      (∀ τ ∈ Icc 0 T, Antitone (f τ)) ∧
      (∀ τ ∈ Icc 0 T, w τ < v τ) ∧
      ¬ ∀ τ ∈ Icc 0 T, v τ ≤ w τ := by
  dsimp only
  refine ⟨continuous_const, memSobolevH1Icc_const 0 T 1, memSobolevH1Icc_const 0 T 0,
    fun _ _ ↦ by simp, le_rfl, fun _ _ ↦ by simp, le_rfl,
    fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ zero_lt_one, fun hall ↦ ?_⟩
  exact (hall 0 ⟨le_rfl, hT⟩).not_gt zero_lt_one

/-- Repaired periodic comparison principle on $(0, T]$ ($T > 0$): if $0 < \alpha < 1$,
$B(\alpha) > 0$, $v, w \in H^1(0, T) \cap C([0, T])$, $v(0) \le v(T)$, $w(T) \le w(0)$, and for
every $\tau \in (0, T]$ we have ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha v(\tau) \le
f(\tau, v(\tau))$, $f(\tau, w(\tau)) \le {}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha w(\tau)$, and
`StrictAnti (f τ)`, then $v(\tau) \le w(\tau)$ for all $\tau \in [0, T]$. -/
theorem abCaputo_periodic_comparison_Ioc
    {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {v w : ℝ → ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hv : MemSobolevH1Icc 0 T v) (hw : MemSobolevH1Icc 0 T w)
    (hv_ineq : ∀ τ ∈ Ioc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ ≤ f τ (v τ))
    (hv_per : v 0 ≤ v T)
    (hw_ineq : ∀ τ ∈ Ioc 0 T, f τ (w τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 w τ)
    (hw_per : w T ≤ w 0)
    (hanti : ∀ τ ∈ Ioc 0 T, StrictAnti (f τ)) :
    ∀ τ ∈ Icc 0 T, v τ ≤ w τ := by
  let m : ℝ → ℝ := v - w
  have hm_sob : MemSobolevH1Icc 0 T m := hv.sub hw
  obtain ⟨τ₁, hτ₁_mem, hτ₁_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩ hm_sob.continuousOn
  let τ₀ : ℝ := if τ₁ = 0 then T else τ₁
  have hτ₀_Ioc : τ₀ ∈ Ioc 0 T := by
    dsimp [τ₀]
    split_ifs with hzero
    · exact ⟨hT, le_rfl⟩
    · exact ⟨lt_of_le_of_ne hτ₁_mem.1 (Ne.symm hzero), hτ₁_mem.2⟩
  have hτ₀_max : IsMaxOn m (Icc 0 T) τ₀ := by
    intro τ hτ
    dsimp [τ₀]
    split_ifs with hzero
    · have h0T : m 0 ≤ m T := sub_le_sub hv_per hw_per
      exact (hτ₁_max hτ).trans (hzero ▸ h0T)
    · exact hτ₁_max hτ
  have hm_τ₀_nonpos : m τ₀ ≤ 0 := by
    by_contra hpos_not
    have hpos : 0 < m τ₀ := not_le.mp hpos_not
    have hwv : w τ₀ < v τ₀ := sub_pos.mp hpos
    have hτ₀_Icc : τ₀ ∈ Icc 0 T := Ioo_subset_Icc_self ⟨hτ₀_Ioc.1, lt_of_le_of_lt hτ₀_Ioc.2
      (lt_add_one T)⟩ |>.1 |> fun h0 ↦ ⟨h0, hτ₀_Ioc.2⟩
    have hD_nn := abCaputo_nonneg_of_isMaxOn hα0 hα1 hB hm_sob hτ₀_Icc hτ₀_max
    have hv_ac := (hv.mono le_rfl hτ₀_Icc.1 hτ₀_Icc.2).absolutelyContinuousOnInterval hτ₀_Icc.1
    have hw_ac := (hw.mono le_rfl hτ₀_Icc.1 hτ₀_Icc.2).absolutelyContinuousOnInterval hτ₀_Icc.1
    rw [atanganaBaleanuCaputoDeriv_sub_of_absolutelyContinuousOnInterval hα0 hv_ac hw_ac] at hD_nn
    have hf_le : f τ₀ (w τ₀) ≤ f τ₀ (v τ₀) :=
      (hw_ineq τ₀ hτ₀_Ioc).trans ((sub_nonneg.mp hD_nn).trans (hv_ineq τ₀ hτ₀_Ioc))
    exact (hanti τ₀ hτ₀_Ioc hwv).not_ge hf_le
  intro τ hτ
  exact sub_nonpos.mp ((hτ₀_max hτ).trans hm_τ₀_nonpos)

/-- Strictly antitone comparison principle across $[0, T]$: when the differential inequalities and
`StrictAnti (f τ)` hold at all $\tau \in [0, T]$ (including $\tau = 0$), the conclusion
$v \le w$ holds on $[0, T]$ without boundary conditions at $0$ and $T$. -/
theorem abCaputo_strictAnti_comparison
    {B : ℝ → ℝ} {α T : ℝ} {f : ℝ → ℝ → ℝ} {v w : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hv : MemSobolevH1Icc 0 T v) (hw : MemSobolevH1Icc 0 T w)
    (hv_ineq : ∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ ≤ f τ (v τ))
    (hw_ineq : ∀ τ ∈ Icc 0 T, f τ (w τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 w τ)
    (hanti : ∀ τ ∈ Icc 0 T, StrictAnti (f τ)) :
    ∀ τ ∈ Icc 0 T, v τ ≤ w τ := by
  intro τ hτ
  let m : ℝ → ℝ := v - w
  have hm_sob : MemSobolevH1Icc 0 T m := hv.sub hw
  obtain ⟨τ₀, hτ₀_mem, hτ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨τ, hτ⟩ hm_sob.continuousOn
  have hm_τ₀_nonpos : m τ₀ ≤ 0 := by
    by_contra hpos_not
    have hwv : w τ₀ < v τ₀ := sub_pos.mp (not_le.mp hpos_not)
    have hD_nn := abCaputo_nonneg_of_isMaxOn hα0 hα1 hB hm_sob hτ₀_mem hτ₀_max
    have hv_ac := (hv.mono le_rfl hτ₀_mem.1 hτ₀_mem.2).absolutelyContinuousOnInterval hτ₀_mem.1
    have hw_ac := (hw.mono le_rfl hτ₀_mem.1 hτ₀_mem.2).absolutelyContinuousOnInterval hτ₀_mem.1
    rw [atanganaBaleanuCaputoDeriv_sub_of_absolutelyContinuousOnInterval hα0 hv_ac hw_ac] at hD_nn
    have hf_le : f τ₀ (w τ₀) ≤ f τ₀ (v τ₀) :=
      (hw_ineq τ₀ hτ₀_mem).trans ((sub_nonneg.mp hD_nn).trans (hv_ineq τ₀ hτ₀_mem))
    exact (hanti τ₀ hτ₀_mem hwv).not_ge hf_le
  exact sub_nonpos.mp ((hτ₀_max hτ).trans hm_τ₀_nonpos)

/-- Non-vacuity witness for `abCaputo_periodic_comparison_Ioc`: on $[0, T]$ ($T > 0$),
$f(\tau, x) = -\tau x$ is strictly antitone on $(0, T]$ (while $f(0, \cdot) \equiv 0$ is not
strictly antitone at $\tau = 0$), and $v \equiv -1$, $w \equiv 1$ satisfy all periodic and
differential inequality hypotheses and $v \le w$ on $[0, T]$. -/
theorem abCaputo_periodic_comparison_witness
    {B : ℝ → ℝ} {α T : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α) :
    let f : ℝ → ℝ → ℝ := fun τ x ↦ -τ * x
    let v : ℝ → ℝ := fun _ ↦ -1
    let w : ℝ → ℝ := fun _ ↦ 1
    Continuous f.uncurry ∧
      ¬ StrictAnti (f 0) ∧
      (∀ τ ∈ Ioc 0 T, StrictAnti (f τ)) ∧
      MemSobolevH1Icc 0 T v ∧
      MemSobolevH1Icc 0 T w ∧
      v 0 ≤ v T ∧
      w T ≤ w 0 ∧
      (∀ τ ∈ Ioc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ ≤ f τ (v τ)) ∧
      (∀ τ ∈ Ioc 0 T, f τ (w τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 w τ) ∧
      (∀ τ ∈ Icc 0 T, v τ ≤ w τ) := by
  dsimp only
  let f : ℝ → ℝ → ℝ := fun τ x ↦ -τ * x
  let v : ℝ → ℝ := fun _ ↦ -1
  let w : ℝ → ℝ := fun _ ↦ 1
  have hv : MemSobolevH1Icc 0 T v := memSobolevH1Icc_const 0 T (-1)
  have hw : MemSobolevH1Icc 0 T w := memSobolevH1Icc_const 0 T 1
  have hanti : ∀ τ ∈ Ioc 0 T, StrictAnti (f τ) := fun τ hτ x y hxy ↦ by
    dsimp [f]; nlinarith [hτ.1]
  have hv_ineq : ∀ τ ∈ Ioc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 v τ ≤ f τ (v τ) := by
    intro τ hτ; simp [v, f, hτ.1.le]
  have hw_ineq : ∀ τ ∈ Ioc 0 T, f τ (w τ) ≤ atanganaBaleanuCaputoDeriv (B α) α 0 w τ := by
    intro τ hτ; simp [w, f, hτ.1.le]
  refine ⟨continuous_fst.neg.mul continuous_snd,
    fun h0 ↦ (h0 zero_lt_one).ne (by dsimp [f]; norm_num),
    hanti, hv, hw, le_rfl, le_rfl, hv_ineq, hw_ineq,
    abCaputo_periodic_comparison_Ioc hT hα0 hα1 hB hv hw hv_ineq le_rfl hw_ineq le_rfl hanti⟩

end PeriodicComparison

/-! ### Part 5: Quantitative $E_{\alpha, 2}$ Bound, Origin Vanishing, and Initial Consistency -/

section OriginBoundAndConsistency

/-- Exact Mittag-Leffler convolution integral identity: for $\alpha > 0$, $\omega \in \mathbb{R}$,
and $\tau \ge 0$,
$\int_0^\tau E_\alpha(\omega (\tau - \sigma)^\alpha)\,\mathrm{d}\sigma =
E_{\alpha, 2}(\omega \tau^\alpha) \tau$. -/
theorem integral_mittagLefflerOne_abRate_eq
    {α : ℝ} (hα : 0 < α) (ω : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ σ in (0 : ℝ)..τ, Real.mittagLefflerOne α (ω * (τ - σ) ^ α)) =
      Real.mittagLeffler α 2 (ω * τ ^ α) * τ := by
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · simp
  · have hker := prabhakarIntegral_prabhakarKernel_sub (ρ := α) (μ := 1) (ν := 1) (ω := ω)
      (γ := 1) (σ := 0) (a := 0) (x := τ) hα zero_lt_one zero_lt_one hpos
    rw [prabhakarIntegral_eq_intervalIntegral hpos.le, intervalIntegral.integral_of_le hpos.le,
      integral_Ioc_eq_integral_Ioo] at hker
    have hlhs : (∫ σ in (0 : ℝ)..τ, Real.mittagLefflerOne α (ω * (τ - σ) ^ α)) =
        ∫ u in Ioo 0 τ, Real.prabhakarKernel α 1 ω 1 (τ - u) •
          Real.prabhakarKernel α 1 ω 0 (u - 0) := by
      rw [intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [smul_eq_mul, Real.prabhakarKernel_zero_gamma, sub_self, Real.rpow_zero, Real.Gamma_one,
        div_one, mul_one, Real.prabhakarKernel_def, sub_self, Real.rpow_zero, one_mul,
        Real.prabhakar_one_gamma, ← Real.mittagLefflerOne_def]
    rw [hlhs, hker, sub_zero, show (1 : ℝ) + 1 = 2 by norm_num, add_zero, Real.prabhakarKernel_def,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.prabhakar_one_gamma, mul_comm]

private lemma one_le_mittagLefflerOne_of_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    1 ≤ Real.mittagLefflerOne α x := by
  rw [Real.mittagLefflerOne_def]
  have hhs := Real.hasSum_mittagLeffler hα 1 x
  rw [← hhs.tsum_eq, hhs.summable.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, mul_zero, zero_add, Real.Gamma_one, div_one,
    le_add_iff_nonneg_right]
  refine tsum_nonneg fun n ↦ div_nonneg (pow_nonneg hx _) ?_
  exact (Real.Gamma_pos_of_pos (by positivity)).le

/-- Quantitative Mittag-Leffler upper bound on the Atangana–Baleanu–Caputo fractional derivative: if
$0 < \alpha < 1$, $B(\alpha) > 0$, and $|m'(\sigma)| \le M$ for all $\sigma \in (0, T)$, then
$|{}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau)| \le \frac{M B(\alpha)}{1 - \alpha}
E_{\alpha, 2}\bigl(\frac{\alpha}{1 - \alpha}\tau^\alpha\bigr) \tau$ for all $\tau \in [0, T]$. -/
theorem abCaputo_abs_le_mittagLeffler_mul
    {B : ℝ → ℝ} {α T M : ℝ} {m : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hderiv : ∀ σ ∈ Ioo 0 T, |deriv m σ| ≤ M) :
    ∀ τ ∈ Icc 0 T,
      |atanganaBaleanuCaputoDeriv (B α) α 0 m τ| ≤
        (M * B α / (1 - α)) * Real.mittagLeffler α 2 ((α / (1 - α)) * τ ^ α) * τ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpref : 0 < B α / (1 - α) := div_pos hB h1α
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hpos
  · simp
  · have hM_nn : 0 ≤ M :=
      (abs_nonneg _).trans (hderiv (τ / 2) ⟨by linarith, lt_of_lt_of_le (by linarith) hτ.2⟩)
    rw [atanganaBaleanuCaputoDeriv_def, smul_eq_mul, abs_mul, abs_of_pos hpref]
    let g : ℝ → ℝ := fun σ ↦
      |Real.mittagLefflerOne α (-(α / (1 - α)) * (τ - σ) ^ α) * deriv m σ|
    let dom : ℝ → ℝ := fun σ ↦
      M * Real.mittagLefflerOne α ((α / (1 - α)) * (τ - σ) ^ α)
    have hdom_cont : ContinuousOn dom (Icc 0 τ) :=
      continuousOn_const.mul ((Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
        (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          fun _ _ ↦ Or.inr hα0.le)))
    have hdom_int : IntegrableOn dom (Ioo 0 τ) :=
      (hdom_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 τ)) := by
      have hk_cont : ContinuousOn
          (fun σ ↦ Real.mittagLefflerOne α (-(α / (1 - α)) * (τ - σ) ^ α)) (Icc 0 τ) :=
        (Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
          (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ ↦ Or.inr hα0.le))
      exact (continuous_abs.comp_aestronglyMeasurable
        (((hk_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
          (measurable_deriv m).aestronglyMeasurable))
    have hpt : ∀ σ ∈ Ioo 0 τ, g σ ≤ dom σ := fun σ hσ ↦ by
      dsimp [g, dom]
      rw [abs_mul, abs_of_pos (mittagLefflerOne_abKernel_pos hα0 hα1 hσ.2.le)]
      have hk1 : Real.mittagLefflerOne α (-(α / (1 - α)) * (τ - σ) ^ α) ≤ 1 :=
        mittagLefflerOne_abKernel_le_one hα0 hα1 hσ.2.le
      have hk2 : 1 ≤ Real.mittagLefflerOne α ((α / (1 - α)) * (τ - σ) ^ α) :=
        one_le_mittagLefflerOne_of_nonneg hα0
          (mul_nonneg (div_nonneg hα0.le h1α.le) (Real.rpow_nonneg (sub_pos.mpr hσ.2).le α))
      have hd_le : |deriv m σ| ≤ M := hderiv σ ⟨hσ.1, hσ.2.trans_le hτ.2⟩
      calc Real.mittagLefflerOne α (-(α / (1 - α)) * (τ - σ) ^ α) * |deriv m σ|
          ≤ 1 * M := mul_le_mul hk1 hd_le (abs_nonneg _) zero_le_one
        _ = M * 1 := by ring
        _ ≤ M * Real.mittagLefflerOne α ((α / (1 - α)) * (τ - σ) ^ α) :=
            mul_le_mul_of_nonneg_left hk2 hM_nn
    have hg_int : IntegrableOn g (Ioo 0 τ) :=
      hdom_int.mono' hg_meas (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact hpt σ hσ)
    have hnorm_le : |∫ s in Ioo 0 τ,
          Real.mittagLefflerOne α (-(α / (1 - α)) * (τ - s) ^ α) • deriv m s| ≤
        ∫ σ in Ioo 0 τ, g σ := by
      simpa only [Real.norm_eq_abs, smul_eq_mul, g] using
        (norm_integral_le_integral_norm fun s : ℝ ↦
          Real.mittagLefflerOne α (-(α / (1 - α)) * (τ - s) ^ α) * deriv m s)
    have hmono := setIntegral_mono_on hg_int hdom_int measurableSet_Ioo hpt
    have hdom_eval : (∫ σ in Ioo 0 τ, dom σ) =
        M * (Real.mittagLeffler α 2 ((α / (1 - α)) * τ ^ α) * τ) := by
      dsimp [dom]
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hpos.le,
        integral_mittagLefflerOne_abRate_eq hα0 (α / (1 - α)) hpos.le]
    calc (B α / (1 - α)) *
            |∫ s in Ioo 0 τ,
              Real.mittagLefflerOne α (-(α / (1 - α)) * (τ - s) ^ α) • deriv m s|
        ≤ (B α / (1 - α)) * ∫ σ in Ioo 0 τ, dom σ :=
          mul_le_mul_of_nonneg_left (hnorm_le.trans hmono) hpref.le
      _ = (M * B α / (1 - α)) * Real.mittagLeffler α 2 ((α / (1 - α)) * τ ^ α) * τ := by
          rw [hdom_eval]; ring

/-- For any $C^1$ function $m$ on $[0, T]$ ($T \ge 0$) with $0 < \alpha < 1$ and $B(\alpha) > 0$,
$m \in H^1(0, T) \cap C([0, T])$, ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m$ is continuous on
$[0, T]$ and vanishes at $\tau = 0$, and there exists $M \ge 0$ bounding
$|{}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha m(\tau)|$ by
$\frac{M B(\alpha)}{1 - \alpha} E_{\alpha, 2}\bigl(\frac{\alpha}{1 - \alpha}\tau^\alpha\bigr) \tau$
across $[0, T]$. -/
theorem abCaputo_exists_mittagLeffler_bound_of_contDiffOn
    {B : ℝ → ℝ} {α T : ℝ} {m : ℝ → ℝ}
    (hT : 0 ≤ T) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B α)
    (hm : ContDiffOn ℝ 1 m (Icc 0 T)) :
    MemSobolevH1Icc 0 T m ∧
      ContinuousOn (atanganaBaleanuCaputoDeriv (B α) α 0 m) (Icc 0 T) ∧
      atanganaBaleanuCaputoDeriv (B α) α 0 m 0 = 0 ∧
      ∃ M ≥ 0, ∀ τ ∈ Icc 0 T,
        |atanganaBaleanuCaputoDeriv (B α) α 0 m τ| ≤
          (M * B α / (1 - α)) * Real.mittagLeffler α 2 ((α / (1 - α)) * τ ^ α) * τ := by
  have hm_sob : MemSobolevH1Icc 0 T m := memSobolevH1Icc_of_contDiffOn hm hT
  refine ⟨hm_sob, hm_sob.continuousOn_atanganaBaleanuCaputoDeriv hα0 hT,
    atanganaBaleanuCaputoDeriv_same (B α) α 0 m, ?_⟩
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨0, le_rfl, ?_⟩
    exact abCaputo_abs_le_mittagLeffler_mul hα0 hα1 hB
      fun _ hσ ↦ (lt_irrefl 0 (hσ.1.trans hσ.2)).elim
  · have hd_cont : ContinuousOn (derivWithin m (Icc 0 T)) (Icc 0 T) :=
      hm.continuousOn_derivWithin (uniqueDiffOn_Icc hT_pos) le_rfl
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
    refine ⟨M, hM0, abCaputo_abs_le_mittagLeffler_mul hα0 hα1 hB fun σ hσ ↦ ?_⟩
    rw [← derivWithin_of_mem_nhds (s := Icc 0 T) (Icc_mem_nhds hσ.1 hσ.2), ← Real.norm_eq_abs]
    exact hM σ (Ioo_subset_Icc_self hσ)

/-- If ${}^{\mathrm{ABC}}_0 \mathcal{D}_\tau^\alpha \omega(\tau) = u(\tau)$ for all
$\tau \in [0, T]$ ($T \ge 0$), then $u(0) = 0$. -/
theorem abCaputo_rhs_eval_zero
    {B : ℝ → ℝ} {α T : ℝ} {ω u : ℝ → ℝ}
    (hT : 0 ≤ T)
    (heq : ∀ τ ∈ Icc 0 T, atanganaBaleanuCaputoDeriv (B α) α 0 ω τ = u τ) :
    u 0 = 0 := by
  have h0 := heq 0 ⟨le_rfl, hT⟩
  rw [atanganaBaleanuCaputoDeriv_same] at h0
  exact h0.symm

/-- Necessary initial-value consistency condition for any solution on $[0, T]$ ($T \ge 0$) of the
Atangana–Baleanu–Caputo initial value problem: $f(0, \omega_0) = 0$. -/
theorem IsABCFDESolutionOn.consistent_at_zero
    {B : ℝ → ℝ} {α T ω₀ : ℝ} {f : ℝ → ℝ → ℝ} {ω : ℝ → ℝ}
    (hT : 0 ≤ T) (hsol : IsABCFDESolutionOn B α T f ω₀ ω) :
    f 0 ω₀ = 0 := by
  rw [isABCFDESolutionOn_iff] at hsol
  rw [← hsol.2.2]
  exact abCaputo_rhs_eval_zero hT hsol.2.1

/-- For $T \ge 0$, $\alpha \ne 1$, and $B(\alpha) \ne 0$, a continuous Volterra integral solution
$\omega$ on $[0, T]$ satisfies the initial condition $\omega(0) = \omega_0$ if and only if
$f(0, \omega(0)) = 0$ (and in particular $\omega(0) = \omega_0$ implies $f(0, \omega_0) = 0$). -/
theorem IsABVolterraSolutionOn.apply_zero_eq_iff
    {B : ℝ → ℝ} {α T ω₀ : ℝ} {f : ℝ → ℝ → ℝ} {ω : ℝ → ℝ}
    (hT : 0 ≤ T) (hα : α ≠ 1) (hB : B α ≠ 0)
    (hsol : IsABVolterraSolutionOn B α T f ω₀ ω) :
    ω 0 = ω₀ ↔ f 0 (ω 0) = 0 := by
  rw [isABVolterraSolutionOn_iff] at hsol
  have h0 := hsol.2 0 ⟨le_rfl, hT⟩
  rw [atanganaBaleanuIntegral_same, smul_eq_mul] at h0
  have hpref : (1 - α) / B α ≠ 0 := div_ne_zero (sub_ne_zero.mpr hα.symm) hB
  constructor
  · intro hω0
    have hmul : (1 - α) / B α * f 0 (ω 0) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hpref
  · intro hf0
    rw [hf0, mul_zero, add_zero] at h0
    exact h0

end OriginBoundAndConsistency

end Papers.arxiv_2007_09132
