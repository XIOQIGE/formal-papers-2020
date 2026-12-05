module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Barry Cardiff, Mark F.
   Flanagan, "NOMA-Based Cooperative Relaying with Receive Diversity in Nakagami-m Fading
   Channels", arXiv:2011.11692 (v1), https://arxiv.org/abs/2011.11692. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11692.MaximalRatioCombining
public import Papers.arxiv_2011_11692.SystemModel
public import Mathlib.Analysis.Asymptotics.Defs

import Papers.arxiv_2011_11692.SelectionCombining
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Diversity Order, Optimal Power Allocation Structure, and MRC Dominance

Formalization of Sections III-D, IV-D, and V of *NOMA-Based Cooperative Relaying with Receive
Diversity in Nakagami-$m$ Fading Channels* (`arXiv:2011.11692v1`):

1. Small-argument regularized incomplete Gamma expansion at $0^+$ and full diversity order
   $\min\{m_{sd}N_d, m_{sr}N_r, m_{rd}N_d\}$ for both SC and MRC
   (`regularizedGamma_scaled_sub_isBigO`, `diversityOrderSC_eq`, `diversityOrderMRC_eq`, together
   with the compiling counterexample `erratum_eq226_counterexample` to the omitted $1/m$ factor in
   Eq. (15) for $m \ge 2$).
2. Optimal power allocation structure: outage comparison reduces to maximizing the CCDF product
   $\mathcal{F}_{g_{sd}}(\Delta_1)\mathcal{F}_{g_{sr}}(\Delta_2)$, $\Delta_1(a_2)$ is strictly
   increasing on $(0, 1/(1 + \theta))$, and $\Delta_2(a_2)$ is unimodal with unique global
   minimum at $a_2^* = 1/(2 + \theta)$ (`delta1_strictMonoOn_a2`, `delta2_strictAntiOn_a2`,
   `delta2_strictMonoOn_a2`, `delta2_min_le`, `delta2_unique_min`).
3. Pathwise and statistical dominance of MRC over SC in both ergodic rate and outage probability
   (`ergodicRateSC_le_mrc`, `ergodicRateSCOMA_le_mrcoma`, `outageProbMRC_le_outageProbSC`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11692

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics

private lemma measurable_finset_sup'_div {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [show (fun x ↦ (Finset.cons a t ha).sup' ⟨a, Finset.mem_cons_self a t⟩ (fun i ↦ f i x)) =
      fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) from funext fun x ↦ Finset.sup'_cons ht _]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_scGain_div {Ω₀ : Type*} [MeasurableSpace Ω₀] {N : ℕ} (hN : 1 ≤ N)
    {h : Fin N → Ω₀ → ℂ} (hm : ∀ i, Measurable (h i)) :
    Measurable (fun ω ↦ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h i) ω)) :=
  measurable_finset_sup'_div Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    (fun i ↦ linkGain (h i)) (fun i _ ↦ measurable_linkGain (hm i))

private lemma measurable_mrcGain_div {Ω₀ : Type*} [MeasurableSpace Ω₀] {N : ℕ}
    {h : Fin N → Ω₀ → ℂ} (hm : ∀ i, Measurable (h i)) :
    Measurable (fun ω ↦ ∑ i : Fin N, linkGain (h i) ω) :=
  Finset.measurable_fun_sum _ fun i _ ↦ measurable_linkGain (hm i)

/-! ### Section 3: Small-Argument Expansion and Diversity Order -/

/-- Asymptotic diversity order $d = \min\{m_{sd}N_d, m_{sr}N_r, m_{rd}N_d\}$ of CRS-NOMA with
receive diversity (Sections III-D and IV-D). -/
def diversityOrder (m_sr m_sd m_rd N_r N_d : ℕ) : ℕ :=
  min (m_sd * N_d) (min (m_sr * N_r) (m_rd * N_d))

theorem diversityOrder_def : diversityOrder = fun m_sr m_sd m_rd N_r N_d ↦
    min (m_sd * N_d) (min (m_sr * N_r) (m_rd * N_d)) := by unfold diversityOrder; rfl

@[simp] theorem diversityOrder_apply (m_sr m_sd m_rd N_r N_d : ℕ) :
    diversityOrder m_sr m_sd m_rd N_r N_d =
      min (m_sd * N_d) (min (m_sr * N_r) (m_rd * N_d)) := by unfold diversityOrder; rfl

private lemma regularizedGamma_scaled_bounds {m : ℕ} (hm : 1 ≤ m) {Ω x : ℝ}
    (hΩ : 0 < Ω) (hx : 0 < x) :
    0 ≤ (1 / Real.Gamma ((m : ℝ) + 1)) * ((m : ℝ) / Ω) ^ m * x ^ m -
        TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * x / Ω) ∧
      (1 / Real.Gamma ((m : ℝ) + 1)) * ((m : ℝ) / Ω) ^ m * x ^ m -
          TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * x / Ω) ≤
        (((m : ℝ) / Ω) ^ (m + 1) / (((m : ℝ) + 1) * Real.Gamma (m : ℝ))) * x ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG_pos : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hm_pos
  let u : ℝ := (m : ℝ) * x / Ω
  have hu : 0 < u := div_pos (mul_pos hm_pos hx) hΩ
  have hpow_cast : ∀ t : ℝ, t ^ ((m : ℝ) - 1) = t ^ (m - 1) := fun t ↦ by
    rw [show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm]; simp, Real.rpow_natCast]
  have hint_main : ∫ t in (0 : ℝ)..u, t ^ (m - 1) = u ^ m / (m : ℝ) := by
    rw [integral_pow, show m - 1 + 1 = m by omega, zero_pow (by omega : m ≠ 0), sub_zero]
    congr 1; rw [Nat.cast_sub hm]; push_cast; ring
  have hint_err : ∫ t in (0 : ℝ)..u, t ^ m = u ^ (m + 1) / ((m : ℝ) + 1) := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  have hlead_eq : (1 / Real.Gamma ((m : ℝ) + 1)) * ((m : ℝ) / Ω) ^ m * x ^ m =
      (∫ t in (0 : ℝ)..u, t ^ (m - 1)) / Real.Gamma (m : ℝ) := by
    rw [hint_main, Real.Gamma_add_one hm_pos.ne']; simp only [u, div_pow, mul_pow]; field_simp
  rw [hlead_eq, TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hu.le]
  simp_rw [hpow_cast]
  have h1 : ∫ t in (0 : ℝ)..u, t ^ (m - 1) * Real.exp (-t) ≤ ∫ t in (0 : ℝ)..u, t ^ (m - 1) :=
    intervalIntegral.integral_mono_on hu.le
      (((continuous_pow (m - 1)).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable
        0 u)
      ((continuous_pow (m - 1)).intervalIntegrable 0 u) fun t ht ↦
        mul_le_of_le_one_right (pow_nonneg ht.1 _) (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
  have h2 : ∫ t in (0 : ℝ)..u, (t ^ (m - 1) - t ^ m) ≤
      ∫ t in (0 : ℝ)..u, t ^ (m - 1) * Real.exp (-t) :=
    intervalIntegral.integral_mono_on hu.le
      (((continuous_pow (m - 1)).sub (continuous_pow m)).intervalIntegrable 0 u)
      (((continuous_pow (m - 1)).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable
        0 u)
      fun t ht ↦ by
        have hexp : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        have hpow_mul : t ^ (m - 1) - t ^ m = t ^ (m - 1) * (1 - t) := by
          have hm1 : m = (m - 1) + 1 := by omega
          conv_lhs => rhs; rw [hm1, pow_succ]
          ring
        rw [hpow_mul]
        exact mul_le_mul_of_nonneg_left hexp (pow_nonneg ht.1 _)
  rw [intervalIntegral.integral_sub ((continuous_pow (m - 1)).intervalIntegrable 0 u)
    ((continuous_pow m).intervalIntegrable 0 u), hint_main, hint_err] at h2
  refine ⟨by rw [← sub_div]; exact div_nonneg (sub_nonneg.mpr h1) hG_pos.le, ?_⟩
  rw [← sub_div, div_le_iff₀ hG_pos]
  calc (∫ t in (0 : ℝ)..u, t ^ (m - 1)) - ∫ t in (0 : ℝ)..u, t ^ (m - 1) * Real.exp (-t)
      ≤ u ^ (m + 1) / ((m : ℝ) + 1) := by linarith [hint_main]
    _ = (((m : ℝ) / Ω) ^ (m + 1) / (((m : ℝ) + 1) * Real.Gamma (m : ℝ))) * x ^ (m + 1) *
          Real.Gamma (m : ℝ) := by
        simp only [u, div_pow, mul_pow]; field_simp [hG_pos.ne']

/-- Small-argument remainder bound for $\mathcal{T}(m, \Omega, x) = P(m, mx/\Omega)$ at $0^+$
(Section III-D, Eq. (15); note $\Gamma(m + 1) = m\Gamma(m)$ corrects the omitted factor $1/m$
for $m \ge 2$). -/
theorem regularizedGamma_scaled_sub_isBigO {m : ℕ} (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω) :
    (fun x : ℝ ↦ TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * x / Ω) -
      (1 / Real.Gamma ((m : ℝ) + 1)) * ((m : ℝ) / Ω) ^ m * x ^ m)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ ↦ x ^ (m + 1)) := by
  let C : ℝ := ((m : ℝ) / Ω) ^ (m + 1) / (((m : ℝ) + 1) * Real.Gamma (m : ℝ))
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  obtain ⟨hlo, hhi⟩ := regularizedGamma_scaled_bounds hm hΩ hx
  rw [Real.norm_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hlo)), neg_sub,
    Real.norm_of_nonneg (pow_nonneg hx.le _)]
  exact hhi

/-- Small-argument leading-power limit of $\mathcal{T}(m, \Omega, x) / x^m$ as $x \to 0^+$
(Section III-D, Eq. (15)). -/
theorem tendsto_regularizedGamma_scaled_div_pow {m : ℕ} (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω) :
    Filter.Tendsto
      (fun x : ℝ ↦ TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * x / Ω) / x ^ m)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((1 / Real.Gamma ((m : ℝ) + 1)) * ((m : ℝ) / Ω) ^ m)) := by
  let L : ℝ := (1 / Real.Gamma ((m : ℝ) + 1)) * ((m : ℝ) / Ω) ^ m
  let C : ℝ := ((m : ℝ) / Ω) ^ (m + 1) / (((m : ℝ) + 1) * Real.Gamma (m : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun x : ℝ ↦ L - C * x) (h := fun _ : ℝ ↦ L) ?_ tendsto_const_nhds ?_ ?_
  · have hid : Tendsto (fun x : ℝ ↦ C * x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.const_mul C : Tendsto (fun x : ℝ ↦ C * x) (𝓝 0) (𝓝 (C * 0))))
    simpa only [L, sub_zero] using (tendsto_const_nhds (x := L)).sub hid
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    obtain ⟨_, hhi⟩ := regularizedGamma_scaled_bounds hm hΩ hx
    have hxm : 0 < x ^ m := pow_pos hx m
    dsimp only [L, C] at hhi ⊢
    rw [le_div_iff₀ hxm]
    have hmul : (1 / Real.Gamma ((m : ℝ) + 1) * ((m : ℝ) / Ω) ^ m - C * x) * x ^ m =
        1 / Real.Gamma ((m : ℝ) + 1) * ((m : ℝ) / Ω) ^ m * x ^ m - C * x ^ (m + 1) := by
      rw [sub_mul, mul_assoc, pow_succ]; ring
    rw [hmul]
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    obtain ⟨hlo, _⟩ := regularizedGamma_scaled_bounds hm hΩ hx
    rw [div_le_iff₀ (pow_pos hx m)]; linarith

/-- Compiling counterexample to the omitted $1/m$ factor in Eq. (15) (Section III-D):
for $m = 2 \in \mathbb{Z}_+$ and $\Omega = 2 > 0$,
$\mathcal{T}(2, 2, x) = P(2, x)$ satisfies $\mathcal{T}(2, 2, x)/x^2 \to 1/\Gamma(3) = 1/2$ as
$x \to 0^+$, so $\mathcal{T}(2, 2, x) - \frac{1}{\Gamma(2)}(2/2)^2 x^2$ is not
$\mathcal{O}(x^3)$ at $0^+$. -/
theorem erratum_eq226_counterexample :
    Filter.Tendsto
      (fun x : ℝ ↦ TauCeti.regularizedGamma (2 : ℝ) ((2 : ℝ) * x / 2) / x ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / 2 : ℝ)) ∧
    ¬ ((fun x : ℝ ↦ TauCeti.regularizedGamma (2 : ℝ) ((2 : ℝ) * x / 2) -
        (1 / Real.Gamma (2 : ℝ)) * ((2 : ℝ) / 2) ^ 2 * x ^ 2)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ ↦ x ^ 3)) := by
  have hlim : Filter.Tendsto
      (fun x : ℝ ↦ TauCeti.regularizedGamma (2 : ℝ) ((2 : ℝ) * x / 2) / x ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / 2 : ℝ)) := by
    have h0 := tendsto_regularizedGamma_scaled_div_pow (m := 2) (by omega) (Ω := 2) (by norm_num)
    have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_two]; norm_num
    simpa [hG3] using h0
  refine ⟨hlim, fun hO ↦ ?_⟩
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hlim_sub : Filter.Tendsto
      (fun x : ℝ ↦
        (TauCeti.regularizedGamma (2 : ℝ) ((2 : ℝ) * x / 2) -
          (1 / Real.Gamma (2 : ℝ)) * ((2 : ℝ) / 2) ^ 2 * x ^ 2) / x ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((1 / 2 : ℝ) - 1)) := by
    have hcongr :
        (fun x : ℝ ↦
          (TauCeti.regularizedGamma (2 : ℝ) ((2 : ℝ) * x / 2) -
            (1 / Real.Gamma (2 : ℝ)) * ((2 : ℝ) / 2) ^ 2 * x ^ 2) / x ^ 2)
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun x : ℝ ↦
          TauCeti.regularizedGamma (2 : ℝ) ((2 : ℝ) * x / 2) / x ^ 2 - 1) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [Real.Gamma_two, sub_div]
      have hx2 : x ^ 2 ≠ 0 := (pow_pos hx 2).ne'
      field_simp [hx2]
    rw [Filter.tendsto_congr' hcongr]
    exact hlim.sub tendsto_const_nhds
  have hlim_zero : Filter.Tendsto
      (fun x : ℝ ↦
        (TauCeti.regularizedGamma (2 : ℝ) ((2 : ℝ) * x / 2) -
          (1 / Real.Gamma (2 : ℝ)) * ((2 : ℝ) / 2) ^ 2 * x ^ 2) / x ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbound : Tendsto (fun x : ℝ ↦ max C 0 * x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.const_mul (max C 0) :
          Tendsto (fun x : ℝ ↦ max C 0 * x) (𝓝 0) (𝓝 (max C 0 * 0))))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [self_mem_nhdsWithin, hC] with x (hx : 0 < x) hCx
    have hx2_pos : 0 < x ^ 2 := pow_pos hx 2
    rw [norm_div, Real.norm_of_nonneg hx2_pos.le, div_le_iff₀ hx2_pos]
    calc ‖TauCeti.regularizedGamma (2 : ℝ) ((2 : ℝ) * x / 2) -
          (1 / Real.Gamma (2 : ℝ)) * ((2 : ℝ) / 2) ^ 2 * x ^ 2‖
        ≤ C * ‖x ^ 3‖ := hCx
      _ = C * (x ^ 3) := by rw [Real.norm_of_nonneg (pow_nonneg hx.le 3)]
      _ ≤ max C 0 * (x ^ 3) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hx.le 3)
      _ = max C 0 * x * x ^ 2 := by ring
  have heq : ((1 / 2 : ℝ) - 1) = 0 := tendsto_nhds_unique hlim_sub hlim_zero
  norm_num at heq

private lemma tendsto_regularizedGamma_pow_mul_rpow {N m : ℕ} (hm : 1 ≤ m)
    {Ω c : ℝ} (hΩ : 0 < Ω) (hc : 0 < c) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ (TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * (c / ρ) / Ω)) ^ N * ρ ^ (m * N))
      Filter.atTop
      (𝓝 (((1 / Real.Gamma ((m : ℝ) + 1)) * ((m : ℝ) / Ω) ^ m * c ^ m) ^ N)) := by
  have harg : Filter.Tendsto (fun ρ : ℝ ↦ c / ρ) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop tendsto_id)
      ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun ρ hρ ↦ div_pos hc hρ)
  have hpow := ((tendsto_regularizedGamma_scaled_div_pow hm hΩ).comp harg).mul_const (c ^ m)
    |>.pow N
  refine hpow.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun ρ hρ ↦ ?_)
  dsimp only [Function.comp_def]
  have hcancel : (c / ρ) ^ m * ρ ^ m = c ^ m := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hρ.ne')]
  have hcr : (c / ρ) ^ m ≠ 0 := pow_ne_zero _ (div_pos hc hρ).ne'
  calc (TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * (c / ρ) / Ω) / (c / ρ) ^ m * c ^ m) ^ N
      = (TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * (c / ρ) / Ω) / (c / ρ) ^ m *
          ((c / ρ) ^ m * ρ ^ m)) ^ N := by rw [hcancel]
    _ = ((TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * (c / ρ) / Ω) / (c / ρ) ^ m *
          (c / ρ) ^ m) * ρ ^ m) ^ N := by ring
    _ = (TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * (c / ρ) / Ω) * ρ ^ m) ^ N := by
          rw [div_mul_cancel₀ _ hcr]
    _ = (TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * (c / ρ) / Ω)) ^ N * ρ ^ (m * N) := by
          rw [mul_pow, ← pow_mul]

private lemma diversityOrder_of_three_cdfs {p₁ p₂ p₃ P_out : ℝ → ℝ} {d₁ d₂ d₃ : ℕ}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hp0 : ∀ {ρ}, 0 < ρ → 0 ≤ p₁ ρ ∧ 0 ≤ p₂ ρ ∧ 0 ≤ p₃ ρ)
    (hp1 : ∀ {ρ}, 0 < ρ → p₁ ρ ≤ 1 ∧ p₂ ρ ≤ 1 ∧ p₃ ρ ≤ 1)
    (hP : ∀ {ρ}, 0 < ρ → P_out ρ = 1 - (1 - p₁ ρ) * (1 - p₂ ρ) * (1 - p₃ ρ))
    (hlim₁ : Filter.Tendsto (fun ρ ↦ p₁ ρ * ρ ^ d₁) Filter.atTop (𝓝 c₁))
    (hlim₂ : Filter.Tendsto (fun ρ ↦ p₂ ρ * ρ ^ d₂) Filter.atTop (𝓝 c₂))
    (hlim₃ : Filter.Tendsto (fun ρ ↦ p₃ ρ * ρ ^ d₃) Filter.atTop (𝓝 c₃)) :
    P_out =O[Filter.atTop] (fun ρ : ℝ ↦ ρ ^ (-(min d₁ (min d₂ d₃) : ℝ))) ∧
      Filter.Tendsto (fun ρ : ℝ ↦ -Real.log (P_out ρ) / Real.log ρ) Filter.atTop
        (𝓝 (min d₁ (min d₂ d₃) : ℝ)) := by
  let d : ℕ := min d₁ (min d₂ d₃)
  have hd_cast : (d : ℝ) = (min d₁ (min d₂ d₃) : ℝ) := by simp [d]
  have h_sand : ∀ {ρ}, 0 < ρ →
      max (p₁ ρ) (max (p₂ ρ) (p₃ ρ)) ≤ P_out ρ ∧ P_out ρ ≤ p₁ ρ + p₂ ρ + p₃ ρ := fun {ρ} hρ ↦ by
    obtain ⟨a0, b0, c0⟩ := hp0 hρ; obtain ⟨a1, b1, c1⟩ := hp1 hρ
    rw [hP hρ]
    have hq₁ : 0 ≤ 1 - p₁ ρ := sub_nonneg.mpr a1
    have hq₂ : 0 ≤ 1 - p₂ ρ := sub_nonneg.mpr b1
    have hq₃ : 0 ≤ 1 - p₃ ρ := sub_nonneg.mpr c1
    have hq₁_le : 1 - p₁ ρ ≤ 1 := by linarith
    have hq₂_le : 1 - p₂ ρ ≤ 1 := by linarith
    have hq₃_le : 1 - p₃ ρ ≤ 1 := by linarith
    have hq₂₃ : (1 - p₂ ρ) * (1 - p₃ ρ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hq₂_le hq₃).trans (by simpa using hq₃_le)
    have hq₁₃ : (1 - p₁ ρ) * (1 - p₃ ρ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hq₁_le hq₃).trans (by simpa using hq₃_le)
    have hq₁₂ : (1 - p₁ ρ) * (1 - p₂ ρ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hq₁_le hq₂).trans (by simpa using hq₂_le)
    have hp_prod₁ : (1 - p₁ ρ) * (1 - p₂ ρ) * (1 - p₃ ρ) ≤ 1 - p₁ ρ := by
      rw [mul_assoc]; exact mul_le_of_le_one_right hq₁ hq₂₃
    have hp_prod₂ : (1 - p₁ ρ) * (1 - p₂ ρ) * (1 - p₃ ρ) ≤ 1 - p₂ ρ := by
      calc (1 - p₁ ρ) * (1 - p₂ ρ) * (1 - p₃ ρ)
          = (1 - p₂ ρ) * ((1 - p₁ ρ) * (1 - p₃ ρ)) := by ring
        _ ≤ 1 - p₂ ρ := mul_le_of_le_one_right hq₂ hq₁₃
    have hp_prod₃ : (1 - p₁ ρ) * (1 - p₂ ρ) * (1 - p₃ ρ) ≤ 1 - p₃ ρ :=
      mul_le_of_le_one_left hq₃ hq₁₂
    have hprod_lb : (1 - p₁ ρ) * (1 - p₂ ρ) * (1 - p₃ ρ) ≥ 1 - (p₁ ρ + p₂ ρ + p₃ ρ) := by
      have h12 : (1 - p₁ ρ) * (1 - p₂ ρ) ≥ 1 - p₁ ρ - p₂ ρ := by nlinarith
      have h123 : (1 - p₁ ρ) * (1 - p₂ ρ) * (1 - p₃ ρ) ≥
          (1 - p₁ ρ - p₂ ρ) * (1 - p₃ ρ) :=
        mul_le_mul_of_nonneg_right h12 hq₃
      have hdrop : (1 - p₁ ρ - p₂ ρ) * (1 - p₃ ρ) ≥ 1 - p₁ ρ - p₂ ρ - p₃ ρ := by nlinarith
      linarith
    exact ⟨max_le (by linarith) (max_le (by linarith) (by linarith)), by linarith⟩
  have h_pk_le : ∀ {p : ℝ → ℝ} {dk : ℕ} {ck : ℝ},
      (∀ {ρ}, 0 < ρ → 0 ≤ p ρ) → d ≤ dk →
      Filter.Tendsto (fun ρ ↦ p ρ * ρ ^ dk) Filter.atTop (𝓝 ck) →
      ∀ᶠ ρ : ℝ in Filter.atTop, p ρ ≤ (ck + 1) * ρ ^ (-(d : ℝ)) := by
    intro p dk ck hp_nn hdk hlim
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      Metric.tendsto_nhds.mp hlim 1 zero_lt_one] with ρ hρ hdist
    have hρ_pos : 0 < ρ := by linarith
    rw [Real.dist_eq, abs_lt] at hdist
    have h1 : p ρ ≤ (ck + 1) * ρ ^ (-(dk : ℝ)) := by
      rw [Real.rpow_neg hρ_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hρ_pos _)]
      linarith [hdist.2]
    have hck1 : 0 ≤ ck + 1 := by
      have := mul_nonneg (hp_nn hρ_pos) (pow_nonneg hρ_pos.le dk)
      linarith [hdist.2]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hρ (neg_le_neg (Nat.cast_le.mpr hdk))) hck1)
  have hhi1 := h_pk_le (fun hρ ↦ (hp0 hρ).1) (min_le_left _ _) hlim₁
  have hhi2 := h_pk_le (fun hρ ↦ (hp0 hρ).2.1) ((min_le_right _ _).trans (min_le_left _ _)) hlim₂
  have hhi3 := h_pk_le (fun hρ ↦ (hp0 hρ).2.2) ((min_le_right _ _).trans (min_le_right _ _)) hlim₃
  have hbigO : P_out =O[Filter.atTop] (fun ρ : ℝ ↦ ρ ^ (-(min d₁ (min d₂ d₃) : ℝ))) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨(c₁ + 1) + (c₂ + 1) + (c₃ + 1), ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hhi1, hhi2, hhi3] with ρ hρ h1 h2 h3
    obtain ⟨hlo, hhi⟩ := h_sand hρ
    have hP0 : 0 ≤ P_out ρ := le_trans (le_trans (hp0 hρ).1 (le_max_left _ _)) hlo
    rw [Real.norm_of_nonneg hP0, Real.norm_of_nonneg (Real.rpow_nonneg hρ.le _), ← hd_cast]
    linarith
  refine ⟨hbigO, ?_⟩
  let C_hi : ℝ := (c₁ + 1) + (c₂ + 1) + (c₃ + 1)
  have hC_hi : 0 < C_hi := by dsimp [C_hi]; linarith
  have h_pk_ge : ∀ {p : ℝ → ℝ} {dk : ℕ} {ck : ℝ}, 0 < ck →
      Filter.Tendsto (fun ρ ↦ p ρ * ρ ^ dk) Filter.atTop (𝓝 ck) →
      ∀ᶠ ρ : ℝ in Filter.atTop, (ck / 2) * ρ ^ (-(dk : ℝ)) ≤ p ρ := by
    intro p dk ck hck hlim
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      Metric.tendsto_nhds.mp hlim (ck / 2) (half_pos hck)] with ρ hρ hdist
    rw [Real.dist_eq, abs_lt] at hdist
    rw [Real.rpow_neg hρ.le, Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hρ _)]
    linarith [hdist.1]
  have hlo1 := h_pk_ge hc₁ hlim₁; have hlo2 := h_pk_ge hc₂ hlim₂; have hlo3 := h_pk_ge hc₃ hlim₃
  let C_lo : ℝ := min (c₁ / 2) (min (c₂ / 2) (c₃ / 2))
  have hC_lo : 0 < C_lo := lt_min (half_pos hc₁) (lt_min (half_pos hc₂) (half_pos hc₃))
  have h_low_all : ∀ᶠ ρ : ℝ in Filter.atTop, C_lo * ρ ^ (-(d : ℝ)) ≤ P_out ρ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hlo1, hlo2, hlo3] with ρ hρ h1 h2 h3
    obtain ⟨hlo, _⟩ := h_sand hρ
    have hrpow_pos : 0 < ρ ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hρ _
    rcases le_total d₁ (min d₂ d₃) with hd1 | hd23
    · have hd_eq : d = d₁ := min_eq_left hd1
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hrpow_pos.le).trans
        ((hd_eq ▸ h1).trans ((le_max_left _ _).trans hlo))
    · rcases le_total d₂ d₃ with hd2 | hd3
      · have hd_eq : d = d₂ := (min_eq_right hd23).trans (min_eq_left hd2)
        exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          hrpow_pos.le).trans ((hd_eq ▸ h2).trans ((le_max_left _ _).trans
          ((le_max_right _ _).trans hlo)))
      · have hd_eq : d = d₃ := (min_eq_right hd23).trans (min_eq_right hd3)
        exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
          hrpow_pos.le).trans ((hd_eq ▸ h3).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hlo)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun ρ : ℝ ↦ -Real.log C_hi / Real.log ρ + (min d₁ (min d₂ d₃) : ℝ))
    (h := fun ρ : ℝ ↦ -Real.log C_lo / Real.log ρ + (min d₁ (min d₂ d₃) : ℝ)) ?_ ?_ ?_ ?_
  · simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  · simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), h_low_all, hhi1, hhi2, hhi3] with
      ρ hρ hlow h1 h2 h3
    have hρ_pos : 0 < ρ := by linarith
    have hlog_pos : 0 < Real.log ρ := Real.log_pos hρ
    have hP_pos : 0 < P_out ρ := lt_of_lt_of_le (mul_pos hC_lo (Real.rpow_pos_of_pos hρ_pos _)) hlow
    have hup : P_out ρ ≤ C_hi * ρ ^ (-(d : ℝ)) := by
      dsimp [C_hi]; linarith [(h_sand hρ_pos).2]
    have hlog_le := Real.log_le_log hP_pos hup
    rw [Real.log_mul hC_hi.ne' (Real.rpow_pos_of_pos hρ_pos _).ne',
      Real.log_rpow hρ_pos] at hlog_le
    rw [← hd_cast, show -Real.log C_hi / Real.log ρ + (d : ℝ) =
        (-Real.log C_hi + (d : ℝ) * Real.log ρ) / Real.log ρ by field_simp [hlog_pos.ne'],
      div_le_div_iff_of_pos_right hlog_pos]
    linarith
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), h_low_all] with ρ hρ hlow
    have hρ_pos : 0 < ρ := by linarith
    have hlog_pos : 0 < Real.log ρ := Real.log_pos hρ
    have hlog_le := Real.log_le_log (mul_pos hC_lo (Real.rpow_pos_of_pos hρ_pos _)) hlow
    rw [Real.log_mul hC_lo.ne' (Real.rpow_pos_of_pos hρ_pos _).ne',
      Real.log_rpow hρ_pos] at hlog_le
    rw [← hd_cast, show -Real.log C_lo / Real.log ρ + (d : ℝ) =
        (-Real.log C_lo + (d : ℝ) * Real.log ρ) / Real.log ρ by field_simp [hlog_pos.ne'],
      div_le_div_iff_of_pos_right hlog_pos]
    linarith

private lemma iIndepFun_sr_of_three
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r N_d : ℕ}
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P) :
    ProbabilityTheory.iIndepFun h_sr P :=
  (ProbabilityTheory.iIndepFun.precomp
    (f := Sum.elim h_sr (Sum.elim h_sd h_rd)) Sum.inl_injective hindep).congr
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl

private lemma iIndepFun_sd_of_three
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r N_d : ℕ}
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P) :
    ProbabilityTheory.iIndepFun h_sd P :=
  (ProbabilityTheory.iIndepFun.precomp
    (f := Sum.elim h_sr (Sum.elim h_sd h_rd))
    (Sum.inr_injective.comp Sum.inl_injective) hindep).congr
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl

private lemma iIndepFun_rd_of_three
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {N_r N_d : ℕ}
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P) :
    ProbabilityTheory.iIndepFun h_rd P :=
  (ProbabilityTheory.iIndepFun.precomp
    (f := Sum.elim h_sr (Sum.elim h_sd h_rd))
    (Sum.inr_injective.comp Sum.inr_injective) hindep).congr
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl

private lemma delta2_eq_max_div_rho {ρ R a₁ a₂ : ℝ} (hρ : 0 < ρ) :
    delta2 ρ R a₁ a₂ =
      max (outageThreshold R / (a₁ - a₂ * outageThreshold R)) (outageThreshold R / a₂) / ρ := by
  rw [delta2_apply, delta1_apply]
  rw [show outageThreshold R / (ρ * (a₁ - a₂ * outageThreshold R)) =
      (outageThreshold R / (a₁ - a₂ * outageThreshold R)) / ρ by rw [div_div, mul_comm],
    show outageThreshold R / (a₂ * ρ) = (outageThreshold R / a₂) / ρ by rw [div_div, mul_comm]]
  rcases le_total (outageThreshold R / (a₁ - a₂ * outageThreshold R))
      (outageThreshold R / a₂) with hle | hle
  · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle hρ.le)]
  · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle hρ.le)]

private lemma outageProbSC_asymptotics
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd R a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hR : 0 < R) (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    (fun ρ : ℝ ↦ outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd)
      =O[Filter.atTop] (fun ρ : ℝ ↦ ρ ^ (-(diversityOrder m_sr m_sd m_rd N_r N_d : ℝ))) ∧
    Filter.Tendsto (fun ρ : ℝ ↦ -Real.log (outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd) /
      Real.log ρ) Filter.atTop (𝓝 (diversityOrder m_sr m_sd m_rd N_r N_d : ℝ)) := by
  have hθ : 0 < outageThreshold R := outageThreshold_pos hR
  have ha_sub : 0 < a₁ - a₂ * outageThreshold R := sub_pos.mpr ha
  let c₁ : ℝ := outageThreshold R / (a₁ - a₂ * outageThreshold R)
  let c₂ : ℝ := max c₁ (outageThreshold R / a₂)
  let c₃ : ℝ := outageThreshold R
  have hc₁ : 0 < c₁ := div_pos hθ ha_sub
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ (le_max_left _ _)
  let p₁ : ℝ → ℝ := fun ρ ↦
    (TauCeti.regularizedGamma (m_sd : ℝ) ((m_sd : ℝ) * (c₁ / ρ) / Ω_sd)) ^ N_d
  let p₂ : ℝ → ℝ := fun ρ ↦
    (TauCeti.regularizedGamma (m_sr : ℝ) ((m_sr : ℝ) * (c₂ / ρ) / Ω_sr)) ^ N_r
  let p₃ : ℝ → ℝ := fun ρ ↦
    (TauCeti.regularizedGamma (m_rd : ℝ) ((m_rd : ℝ) * (c₃ / ρ) / Ω_rd)) ^ N_d
  have hcdf_eq : ∀ {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω)
      {h : Fin N → Ω₀ → ℂ}
      (hind : ProbabilityTheory.iIndepFun h P)
      (hl : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖) (TauCeti.Probability.nakagamiMeasure m Ω) P) (x : ℝ),
      ProbabilityTheory.cdf
        (P.map (fun ω ↦
          Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h i) ω))) x =
        (TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * x / Ω)) ^ N :=
    fun {N m} hN hm {Ω} hΩ {h} hind hl x ↦
      cdf_scGain_eq_regularizedGamma_pow hN hm hΩ hind hl x
  have hcont_sc : ∀ {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω)
      {h : Fin N → Ω₀ → ℂ}
      (hind : ProbabilityTheory.iIndepFun h P)
      (hl : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖) (TauCeti.Probability.nakagamiMeasure m Ω) P) (x : ℝ),
      ContinuousAt (ProbabilityTheory.cdf
        (P.map (fun ω ↦
          Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ linkGain (h i) ω)))) x :=
    fun {N m} hN hm {Ω} hΩ {h} hind hl x ↦ by
      rw [show ProbabilityTheory.cdf (P.map _) = fun y ↦
          (TauCeti.regularizedGamma (m : ℝ) ((m : ℝ) * y / Ω)) ^ N from
        funext (hcdf_eq hN hm hΩ hind hl)]
      exact (((TauCeti.continuous_regularizedGamma (m : ℝ)).comp
        ((continuous_const.mul continuous_id).div_const Ω)).pow N).continuousAt
  have hind_sr := iIndepFun_sr_of_three hindep
  have hind_sd := iIndepFun_sd_of_three hindep
  have hind_rd := iIndepFun_rd_of_three hindep
  have hP : ∀ {ρ : ℝ}, 0 < ρ →
      outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd =
        1 - (1 - p₁ ρ) * (1 - p₂ ρ) * (1 - p₃ ρ) := by
    intro ρ hρ
    rw [outageProbSC_eq_prod_one_sub_cdf P hNr hNd hρ ha₂ ha hm_h_sr hm_h_sd hm_h_rd hindep
      (by simpa only [scGainSd_def] using hcont_sc hNd hm_sd hΩ_sd hind_sd hlaw_sd _)
      (by simpa only [scGainSr_def] using hcont_sc hNr hm_sr hΩ_sr hind_sr hlaw_sr _)
      (by simpa only [scGainRd_def] using hcont_sc hNd hm_rd hΩ_rd hind_rd hlaw_rd _),
      show ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd)) (delta1 ρ R a₁ a₂) = p₁ ρ by
        simpa only [scGainSd_def, p₁, c₁, delta1_apply, div_div, mul_comm ρ] using
          hcdf_eq hNd hm_sd hΩ_sd hind_sd hlaw_sd (delta1 ρ R a₁ a₂),
      show ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr)) (delta2 ρ R a₁ a₂) = p₂ ρ by
        have hd2 : delta2 ρ R a₁ a₂ = c₂ / ρ :=
          delta2_eq_max_div_rho hρ
        simpa only [scGainSr_def, p₂, hd2] using
          hcdf_eq hNr hm_sr hΩ_sr hind_sr hlaw_sr (delta2 ρ R a₁ a₂),
      show ProbabilityTheory.cdf (P.map (scGainRd hNd h_rd)) (delta3 ρ R) = p₃ ρ by
        simpa only [scGainRd_def, p₃, c₃, delta3_apply] using
          hcdf_eq hNd hm_rd hΩ_rd hind_rd hlaw_rd (delta3 ρ R)]
  have hmain := diversityOrder_of_three_cdfs
    (pow_pos (mul_pos (mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos (by positivity)))
      (pow_pos (div_pos (by positivity) hΩ_sd) m_sd)) (pow_pos hc₁ m_sd)) N_d)
    (pow_pos (mul_pos (mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos (by positivity)))
      (pow_pos (div_pos (by positivity) hΩ_sr) m_sr)) (pow_pos hc₂ m_sr)) N_r)
    (pow_pos (mul_pos (mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos (by positivity)))
      (pow_pos (div_pos (by positivity) hΩ_rd) m_rd)) (pow_pos hθ m_rd)) N_d)
    (fun _ ↦ ⟨pow_nonneg (TauCeti.regularizedGamma_nonneg _ _) _,
      pow_nonneg (TauCeti.regularizedGamma_nonneg _ _) _,
      pow_nonneg (TauCeti.regularizedGamma_nonneg _ _) _⟩)
    (fun _ ↦
      ⟨pow_le_one₀ (TauCeti.regularizedGamma_nonneg _ _) (TauCeti.regularizedGamma_le_one _ _),
      pow_le_one₀ (TauCeti.regularizedGamma_nonneg _ _) (TauCeti.regularizedGamma_le_one _ _),
      pow_le_one₀ (TauCeti.regularizedGamma_nonneg _ _) (TauCeti.regularizedGamma_le_one _ _)⟩)
    hP
    (tendsto_regularizedGamma_pow_mul_rpow hm_sd hΩ_sd hc₁)
    (tendsto_regularizedGamma_pow_mul_rpow hm_sr hΩ_sr hc₂)
    (tendsto_regularizedGamma_pow_mul_rpow hm_rd hΩ_rd hθ)
  simpa only [diversityOrder_apply, Nat.cast_min] using hmain

/-- Asymptotic outage probability decay $P_{\mathrm{SC}}(\rho) = \mathcal{O}(\rho^{-d})$
(Section III-D, Eqs. (15)–(16)). -/
theorem outageProbSC_isBigO_rpow_neg_diversityOrder
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd R a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hR : 0 < R) (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    (fun ρ : ℝ ↦ outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd)
      =O[Filter.atTop] (fun ρ : ℝ ↦ ρ ^ (-(diversityOrder m_sr m_sd m_rd N_r N_d : ℝ))) :=
  (outageProbSC_asymptotics P hNr hNd hm_sr hm_sd hm_rd hΩ_sr hΩ_sd hΩ_rd hR ha₂ ha
    hm_h_sr hm_h_sd hm_h_rd hindep hlaw_sr hlaw_sd hlaw_rd).1

/-- Full diversity order $\lim_{\rho \to \infty} (-\ln P_{\mathrm{SC}}(\rho) / \ln \rho) =
\min\{m_{sd}N_d, m_{sr}N_r, m_{rd}N_d\}$ for CRS-NOMA with SC (Section III-D). -/
theorem diversityOrderSC_eq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd R a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hR : 0 < R) (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ -Real.log (outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd) / Real.log ρ)
      Filter.atTop (𝓝 (diversityOrder m_sr m_sd m_rd N_r N_d : ℝ)) :=
  (outageProbSC_asymptotics P hNr hNd hm_sr hm_sd hm_rd hΩ_sr hΩ_sd hΩ_rd hR ha₂ ha
    hm_h_sr hm_h_sd hm_h_rd hindep hlaw_sr hlaw_sd hlaw_rd).2

private lemma outageProbMRC_asymptotics
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd R a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hR : 0 < R) (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    (fun ρ : ℝ ↦ outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd)
      =O[Filter.atTop] (fun ρ : ℝ ↦ ρ ^ (-(diversityOrder m_sr m_sd m_rd N_r N_d : ℝ))) ∧
    Filter.Tendsto (fun ρ : ℝ ↦ -Real.log (outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd) /
      Real.log ρ) Filter.atTop (𝓝 (diversityOrder m_sr m_sd m_rd N_r N_d : ℝ)) := by
  have hθ : 0 < outageThreshold R := outageThreshold_pos hR
  have ha_sub : 0 < a₁ - a₂ * outageThreshold R := sub_pos.mpr ha
  let c₁ : ℝ := outageThreshold R / (a₁ - a₂ * outageThreshold R)
  let c₂ : ℝ := max c₁ (outageThreshold R / a₂)
  let c₃ : ℝ := outageThreshold R
  have hc₁ : 0 < c₁ := div_pos hθ ha_sub
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ (le_max_left _ _)
  let c₁' : ℝ := c₁ / (N_d : ℝ)
  let c₂' : ℝ := c₂ / (N_r : ℝ)
  let c₃' : ℝ := c₃ / (N_d : ℝ)
  have hc₁' : 0 < c₁' := div_pos hc₁ (Nat.cast_pos.mpr (by omega))
  have hc₂' : 0 < c₂' := div_pos hc₂ (Nat.cast_pos.mpr (by omega))
  have hc₃' : 0 < c₃' := div_pos hθ (Nat.cast_pos.mpr (by omega))
  let q₁ : ℝ → ℝ := fun ρ ↦
    TauCeti.regularizedGamma ((m_sd * N_d : ℕ) : ℝ) (((m_sd * N_d : ℕ) : ℝ) * (c₁' / ρ) / Ω_sd)
  let q₂ : ℝ → ℝ := fun ρ ↦
    TauCeti.regularizedGamma ((m_sr * N_r : ℕ) : ℝ) (((m_sr * N_r : ℕ) : ℝ) * (c₂' / ρ) / Ω_sr)
  let q₃ : ℝ → ℝ := fun ρ ↦
    TauCeti.regularizedGamma ((m_rd * N_d : ℕ) : ℝ) (((m_rd * N_d : ℕ) : ℝ) * (c₃' / ρ) / Ω_rd)
  have hcdf_eq : ∀ {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω)
      {h : Fin N → Ω₀ → ℂ}
      (hind : ProbabilityTheory.iIndepFun h P)
      (hl : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖) (TauCeti.Probability.nakagamiMeasure m Ω) P) (x : ℝ),
      ProbabilityTheory.cdf (P.map (fun ω ↦ ∑ i : Fin N, linkGain (h i) ω)) x =
        TauCeti.regularizedGamma ((m * N : ℕ) : ℝ) ((m : ℝ) * x / Ω) :=
    fun {N m} hN hm {Ω} hΩ {h} hind hl x ↦ by
    have hlaw := hasLaw_mrcGain_gammaMeasure hN hm hΩ hind hl
    rw [hlaw.map_eq,
      TauCeti.Probability.cdf_gammaMeasure_eq
        (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
        (div_pos (Nat.cast_pos.mpr (by omega)) hΩ) x,
      show ((m : ℝ) / Ω) * x = (m : ℝ) * x / Ω by ring]
  have hcont_mrc : ∀ {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {Ω : ℝ} (hΩ : 0 < Ω)
      {h : Fin N → Ω₀ → ℂ}
      (hind : ProbabilityTheory.iIndepFun h P)
      (hl : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖) (TauCeti.Probability.nakagamiMeasure m Ω) P) (x : ℝ),
      ContinuousAt (ProbabilityTheory.cdf (P.map (fun ω ↦ ∑ i : Fin N, linkGain (h i) ω))) x :=
    fun {N m} hN hm {Ω} hΩ {h} hind hl x ↦ by
      rw [show ProbabilityTheory.cdf (P.map _) = fun y ↦
          TauCeti.regularizedGamma ((m * N : ℕ) : ℝ) ((m : ℝ) * y / Ω) from
        funext (hcdf_eq hN hm hΩ hind hl)]
      exact ((TauCeti.continuous_regularizedGamma _).comp
        ((continuous_const.mul continuous_id).div_const Ω)).continuousAt
  have hind_sr := iIndepFun_sr_of_three hindep
  have hind_sd := iIndepFun_sd_of_three hindep
  have hind_rd := iIndepFun_rd_of_three hindep
  have hNd_ne : (N_d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNr_ne : (N_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP : ∀ {ρ : ℝ}, 0 < ρ →
      outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd = 1 - (1 - q₁ ρ) * (1 - q₂ ρ) * (1 - q₃ ρ) := by
    intro ρ hρ
    have hd2 : delta2 ρ R a₁ a₂ = c₂ / ρ :=
      delta2_eq_max_div_rho hρ
    rw [outageProbMRC_eq_prod_one_sub_cdf P hρ ha₂ ha hm_h_sr hm_h_sd hm_h_rd hindep
      (by simpa only [mrcGainSd_def] using hcont_mrc hNd hm_sd hΩ_sd hind_sd hlaw_sd _)
      (by simpa only [mrcGainSr_def] using hcont_mrc hNr hm_sr hΩ_sr hind_sr hlaw_sr _)
      (by simpa only [mrcGainRd_def] using hcont_mrc hNd hm_rd hΩ_rd hind_rd hlaw_rd _),
      show ProbabilityTheory.cdf (P.map (mrcGainSd h_sd)) (delta1 ρ R a₁ a₂) = q₁ ρ by
        simpa only [mrcGainSd_def] using
          (hcdf_eq hNd hm_sd hΩ_sd hind_sd hlaw_sd (delta1 ρ R a₁ a₂)).trans (by
            dsimp [q₁, c₁', c₁]; rw [delta1_apply]; congr 1; push_cast; field_simp [hNd_ne]),
      show ProbabilityTheory.cdf (P.map (mrcGainSr h_sr)) (delta2 ρ R a₁ a₂) = q₂ ρ by
        simpa only [mrcGainSr_def] using
          (hcdf_eq hNr hm_sr hΩ_sr hind_sr hlaw_sr (delta2 ρ R a₁ a₂)).trans (by
            dsimp [q₂, c₂']; rw [hd2]; congr 1; push_cast; field_simp [hNr_ne]),
      show ProbabilityTheory.cdf (P.map (mrcGainRd h_rd)) (delta3 ρ R) = q₃ ρ by
        simpa only [mrcGainRd_def] using
          (hcdf_eq hNd hm_rd hΩ_rd hind_rd hlaw_rd (delta3 ρ R)).trans (by
            dsimp [q₃, c₃', c₃]; rw [delta3_apply]; congr 1; push_cast; field_simp [hNd_ne])]
  have hq₁_lim : Filter.Tendsto (fun ρ : ℝ ↦ q₁ ρ * ρ ^ (m_sd * N_d)) Filter.atTop
      (𝓝 ((1 / Real.Gamma (((m_sd * N_d : ℕ) : ℝ) + 1)) *
        (((m_sd * N_d : ℕ) : ℝ) / Ω_sd) ^ (m_sd * N_d) * c₁' ^ (m_sd * N_d))) := by
    have h := tendsto_regularizedGamma_pow_mul_rpow (N := 1) (m := m_sd * N_d)
      (Nat.mul_pos (by omega) (by omega)) hΩ_sd hc₁'
    simpa only [q₁, pow_one, Nat.mul_one] using h
  have hq₂_lim : Filter.Tendsto (fun ρ : ℝ ↦ q₂ ρ * ρ ^ (m_sr * N_r)) Filter.atTop
      (𝓝 ((1 / Real.Gamma (((m_sr * N_r : ℕ) : ℝ) + 1)) *
        (((m_sr * N_r : ℕ) : ℝ) / Ω_sr) ^ (m_sr * N_r) * c₂' ^ (m_sr * N_r))) := by
    have h := tendsto_regularizedGamma_pow_mul_rpow (N := 1) (m := m_sr * N_r)
      (Nat.mul_pos (by omega) (by omega)) hΩ_sr hc₂'
    simpa only [q₂, pow_one, Nat.mul_one] using h
  have hq₃_lim : Filter.Tendsto (fun ρ : ℝ ↦ q₃ ρ * ρ ^ (m_rd * N_d)) Filter.atTop
      (𝓝 ((1 / Real.Gamma (((m_rd * N_d : ℕ) : ℝ) + 1)) *
        (((m_rd * N_d : ℕ) : ℝ) / Ω_rd) ^ (m_rd * N_d) * c₃' ^ (m_rd * N_d))) := by
    have h := tendsto_regularizedGamma_pow_mul_rpow (N := 1) (m := m_rd * N_d)
      (Nat.mul_pos (by omega) (by omega)) hΩ_rd hc₃'
    simpa only [q₃, pow_one, Nat.mul_one] using h
  have hmain := diversityOrder_of_three_cdfs
    (mul_pos (mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos (by positivity)))
      (pow_pos (div_pos (by positivity) hΩ_sd) (m_sd * N_d))) (pow_pos hc₁' (m_sd * N_d)))
    (mul_pos (mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos (by positivity)))
      (pow_pos (div_pos (by positivity) hΩ_sr) (m_sr * N_r))) (pow_pos hc₂' (m_sr * N_r)))
    (mul_pos (mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos (by positivity)))
      (pow_pos (div_pos (by positivity) hΩ_rd) (m_rd * N_d))) (pow_pos hc₃' (m_rd * N_d)))
    (fun _ ↦ ⟨TauCeti.regularizedGamma_nonneg _ _,
      TauCeti.regularizedGamma_nonneg _ _, TauCeti.regularizedGamma_nonneg _ _⟩)
    (fun _ ↦ ⟨TauCeti.regularizedGamma_le_one _ _,
      TauCeti.regularizedGamma_le_one _ _, TauCeti.regularizedGamma_le_one _ _⟩)
    hP hq₁_lim hq₂_lim hq₃_lim
  simpa only [diversityOrder_apply, Nat.cast_min] using hmain

/-- Asymptotic outage probability decay $P_{\mathrm{MRC}}(\rho) = \mathcal{O}(\rho^{-d})$
(Section IV-D). -/
theorem outageProbMRC_isBigO_rpow_neg_diversityOrder
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd R a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hR : 0 < R) (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    (fun ρ : ℝ ↦ outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd)
      =O[Filter.atTop] (fun ρ : ℝ ↦ ρ ^ (-(diversityOrder m_sr m_sd m_rd N_r N_d : ℝ))) :=
  (outageProbMRC_asymptotics P hNr hNd hm_sr hm_sd hm_rd hΩ_sr hΩ_sd hΩ_rd hR ha₂ ha
    hm_h_sr hm_h_sd hm_h_rd hindep hlaw_sr hlaw_sd hlaw_rd).1

/-- Full diversity order $\lim_{\rho \to \infty} (-\ln P_{\mathrm{MRC}}(\rho) / \ln \rho) =
\min\{m_{sd}N_d, m_{sr}N_r, m_{rd}N_d\}$ for CRS-NOMA with MRC (Section IV-D). -/
theorem diversityOrderMRC_eq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd R a₁ a₂ : ℝ} (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd)
    (hR : 0 < R) (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ -Real.log (outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd) / Real.log ρ)
      Filter.atTop (𝓝 (diversityOrder m_sr m_sd m_rd N_r N_d : ℝ)) :=
  (outageProbMRC_asymptotics P hNr hNd hm_sr hm_sd hm_rd hΩ_sr hΩ_sd hΩ_rd hR ha₂ ha
    hm_h_sr hm_h_sd hm_h_rd hindep hlaw_sr hlaw_sd hlaw_rd).2

/-! ### Section 4: Optimal Power Allocation Structure and MRC-vs-SC Dominance -/

/-- Outage comparison under SC reduces to maximizing the CCDF product
$\mathcal{F}_{g_{sd}}(\Delta_1)\mathcal{F}_{g_{sr}}(\Delta_2)$ (Section V). -/
theorem outageProbSC_le_iff_ccdf_prod_ge
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) (hm_rd : 1 ≤ m_rd)
    {Ω_rd ρ R a₁ a₂ a₁' a₂' : ℝ} (hΩ_rd : 0 < Ω_rd) (hρ : 0 < ρ)
    (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    (ha₂' : 0 < a₂') (ha' : a₂' * outageThreshold R < a₁')
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P)
    (hcont_sd : ContinuousAt
      (ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd))) (delta1 ρ R a₁ a₂))
    (hcont_sr : ContinuousAt
      (ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr))) (delta2 ρ R a₁ a₂))
    (hcont_sd' : ContinuousAt
      (ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd))) (delta1 ρ R a₁' a₂'))
    (hcont_sr' : ContinuousAt
      (ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr))) (delta2 ρ R a₁' a₂')) :
    outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd ≤
      outageProbSC P hNr hNd ρ R a₁' a₂' h_sr h_sd h_rd ↔
      (1 - ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd)) (delta1 ρ R a₁' a₂')) *
        (1 - ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr)) (delta2 ρ R a₁' a₂')) ≤
      (1 - ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd)) (delta1 ρ R a₁ a₂)) *
        (1 - ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr)) (delta2 ρ R a₁ a₂)) := by
  have hind_rd := iIndepFun_rd_of_three hindep
  have hcdf_rd : ∀ x, ProbabilityTheory.cdf (P.map (scGainRd hNd h_rd)) x =
      (TauCeti.regularizedGamma (m_rd : ℝ) ((m_rd : ℝ) * x / Ω_rd)) ^ N_d := fun x ↦ by
    simpa only [scGainRd_def] using
      cdf_scGain_eq_regularizedGamma_pow hNd hm_rd hΩ_rd hind_rd hlaw_rd x
  have hcont_rd : ContinuousAt
      (ProbabilityTheory.cdf (P.map (scGainRd hNd h_rd))) (delta3 ρ R) := by
    rw [show ProbabilityTheory.cdf (P.map (scGainRd hNd h_rd)) = fun x ↦
        (TauCeti.regularizedGamma (m_rd : ℝ) ((m_rd : ℝ) * x / Ω_rd)) ^ N_d from funext hcdf_rd]
    exact (((TauCeti.continuous_regularizedGamma (m_rd : ℝ)).comp
      ((continuous_const.mul continuous_id).div_const Ω_rd)).pow N_d).continuousAt
  have hpos_rd : 0 < 1 - ProbabilityTheory.cdf (P.map (scGainRd hNd h_rd)) (delta3 ρ R) := by
    rw [hcdf_rd, sub_pos]
    exact pow_lt_one₀ (TauCeti.regularizedGamma_nonneg _ _)
      (TauCeti.regularizedGamma_lt_one _ _) (by omega)
  rw [outageProbSC_eq_prod_one_sub_cdf P hNr hNd hρ ha₂ ha hm_h_sr hm_h_sd hm_h_rd hindep
      hcont_sd hcont_sr hcont_rd,
    outageProbSC_eq_prod_one_sub_cdf P hNr hNd hρ ha₂' ha' hm_h_sr hm_h_sd hm_h_rd hindep
      hcont_sd' hcont_sr' hcont_rd,
    sub_le_sub_iff_left, mul_le_mul_iff_of_pos_right hpos_rd]

/-- Outage comparison under MRC reduces to maximizing the CCDF product
$\mathcal{F}_{\mathfrak{g}_{sd}}(\Delta_1)\mathcal{F}_{\mathfrak{g}_{sr}}(\Delta_2)$
(Section V). -/
theorem outageProbMRC_le_iff_ccdf_prod_ge
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_rd : ℕ} (hNd : 1 ≤ N_d) (hm_rd : 1 ≤ m_rd)
    {Ω_rd ρ R a₁ a₂ a₁' a₂' : ℝ} (hΩ_rd : 0 < Ω_rd) (hρ : 0 < ρ)
    (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    (ha₂' : 0 < a₂') (ha' : a₂' * outageThreshold R < a₁')
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P)
    (hcont_sd : ContinuousAt
      (ProbabilityTheory.cdf (P.map (mrcGainSd h_sd))) (delta1 ρ R a₁ a₂))
    (hcont_sr : ContinuousAt
      (ProbabilityTheory.cdf (P.map (mrcGainSr h_sr))) (delta2 ρ R a₁ a₂))
    (hcont_sd' : ContinuousAt
      (ProbabilityTheory.cdf (P.map (mrcGainSd h_sd))) (delta1 ρ R a₁' a₂'))
    (hcont_sr' : ContinuousAt
      (ProbabilityTheory.cdf (P.map (mrcGainSr h_sr))) (delta2 ρ R a₁' a₂')) :
    outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd ≤
      outageProbMRC P ρ R a₁' a₂' h_sr h_sd h_rd ↔
      (1 - ProbabilityTheory.cdf (P.map (mrcGainSd h_sd)) (delta1 ρ R a₁' a₂')) *
        (1 - ProbabilityTheory.cdf (P.map (mrcGainSr h_sr)) (delta2 ρ R a₁' a₂')) ≤
      (1 - ProbabilityTheory.cdf (P.map (mrcGainSd h_sd)) (delta1 ρ R a₁ a₂)) *
        (1 - ProbabilityTheory.cdf (P.map (mrcGainSr h_sr)) (delta2 ρ R a₁ a₂)) := by
  have hind_rd := iIndepFun_rd_of_three hindep
  have hcdf_rd : ∀ x, ProbabilityTheory.cdf (P.map (mrcGainRd h_rd)) x =
      TauCeti.regularizedGamma ((m_rd * N_d : ℕ) : ℝ) ((m_rd : ℝ) * x / Ω_rd) := fun x ↦ by
    have hlaw := hasLaw_mrcGain_gammaMeasure hNd hm_rd hΩ_rd hind_rd hlaw_rd
    rw [show mrcGainRd h_rd = fun ω ↦ ∑ k : Fin N_d, linkGain (h_rd k) ω from
        funext (mrcGainRd_apply h_rd),
      hlaw.map_eq,
      TauCeti.Probability.cdf_gammaMeasure_eq
        (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
        (div_pos (Nat.cast_pos.mpr (by omega)) hΩ_rd) x,
      show ((m_rd : ℝ) / Ω_rd) * x = (m_rd : ℝ) * x / Ω_rd by ring]
  have hcont_rd : ContinuousAt
      (ProbabilityTheory.cdf (P.map (mrcGainRd h_rd))) (delta3 ρ R) := by
    rw [show ProbabilityTheory.cdf (P.map (mrcGainRd h_rd)) = fun x ↦
        TauCeti.regularizedGamma ((m_rd * N_d : ℕ) : ℝ) ((m_rd : ℝ) * x / Ω_rd) from funext hcdf_rd]
    exact ((TauCeti.continuous_regularizedGamma _).comp
      ((continuous_const.mul continuous_id).div_const Ω_rd)).continuousAt
  have hpos_rd : 0 < 1 - ProbabilityTheory.cdf (P.map (mrcGainRd h_rd)) (delta3 ρ R) := by
    rw [hcdf_rd, sub_pos]; exact TauCeti.regularizedGamma_lt_one _ _
  rw [outageProbMRC_eq_prod_one_sub_cdf P hρ ha₂ ha hm_h_sr hm_h_sd hm_h_rd hindep
      hcont_sd hcont_sr hcont_rd,
    outageProbMRC_eq_prod_one_sub_cdf P hρ ha₂' ha' hm_h_sr hm_h_sd hm_h_rd hindep
      hcont_sd' hcont_sr' hcont_rd,
    sub_le_sub_iff_left, mul_le_mul_iff_of_pos_right hpos_rd]

private lemma one_sub_sub_mul_theta_pos {R a₂ : ℝ} (hR : 0 < R)
    (ha₂ : a₂ < 1 / (1 + outageThreshold R)) :
    0 < (1 - a₂) - a₂ * outageThreshold R := by
  have hθ : 0 < outageThreshold R := outageThreshold_pos hR
  rw [lt_div_iff₀ (by linarith)] at ha₂; linarith

/-- Monotonicity of $\Delta_1(a_2)$: for $a_1 = 1 - a_2$, $\Delta_1(a_2)$ is strictly increasing
on $(0, 1/(1 + \theta))$ (Section V, Fig. 3(a)). -/
theorem delta1_strictMonoOn_a2 {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    StrictMonoOn (fun a₂ : ℝ ↦ delta1 ρ R (1 - a₂) a₂)
      (Set.Ioo 0 (1 / (1 + outageThreshold R))) := by
  intro a₂ ha₂ b₂ hb₂ hab
  simp only [delta1_apply]
  have hθ : 0 < outageThreshold R := outageThreshold_pos hR
  have hden_b : 0 < ρ * ((1 - b₂) - b₂ * outageThreshold R) :=
    mul_pos hρ (one_sub_sub_mul_theta_pos hR hb₂.2)
  exact div_lt_div_of_pos_left hθ hden_b (mul_lt_mul_of_pos_left (by nlinarith) hρ)

private lemma delta2_piecewise {ρ R a₂ : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (ha₂0 : 0 < a₂) (ha₂1 : a₂ < 1 / (1 + outageThreshold R)) :
    (a₂ ≤ 1 / (2 + outageThreshold R) →
      delta2 ρ R (1 - a₂) a₂ = outageThreshold R / (a₂ * ρ)) ∧
    (1 / (2 + outageThreshold R) ≤ a₂ →
      delta2 ρ R (1 - a₂) a₂ = delta1 ρ R (1 - a₂) a₂) := by
  have hθ : 0 < outageThreshold R := outageThreshold_pos hR
  have hden1 : 0 < ρ * ((1 - a₂) - a₂ * outageThreshold R) :=
    mul_pos hρ (one_sub_sub_mul_theta_pos hR ha₂1)
  have hden2 : 0 < a₂ * ρ := mul_pos ha₂0 hρ
  rw [delta2_apply, delta1_apply]
  refine ⟨fun hle ↦ max_eq_right ?_, fun hge ↦ max_eq_left ?_⟩
  · rw [div_le_div_iff₀ hden1 hden2]; rw [le_div_iff₀ (by linarith)] at hle
    exact mul_le_mul_of_nonneg_left (by nlinarith) hθ.le
  · rw [div_le_div_iff₀ hden2 hden1]; rw [div_le_iff₀ (by linarith)] at hge
    exact mul_le_mul_of_nonneg_left (by nlinarith) hθ.le

/-- Strict decrease of $\Delta_2(a_2)$ on $(0, 1/(2 + \theta)]$ (Section V, Fig. 3(a)). -/
theorem delta2_strictAntiOn_a2 {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    StrictAntiOn (fun a₂ : ℝ ↦ delta2 ρ R (1 - a₂) a₂)
      (Set.Ioc 0 (1 / (2 + outageThreshold R))) := by
  intro a₂ ha₂ b₂ hb₂ hab
  dsimp only
  have hθ : 0 < outageThreshold R := outageThreshold_pos hR
  have hlt1 : ∀ x ≤ 1 / (2 + outageThreshold R), x < 1 / (1 + outageThreshold R) := fun x hx ↦
    lt_of_le_of_lt hx (div_lt_div_of_pos_left zero_lt_one (by linarith) (by linarith))
  rw [(delta2_piecewise hρ hR ha₂.1 (hlt1 a₂ ha₂.2)).1 ha₂.2,
    (delta2_piecewise hρ hR (lt_trans ha₂.1 hab) (hlt1 b₂ hb₂.2)).1 hb₂.2]
  exact div_lt_div_of_pos_left hθ (mul_pos ha₂.1 hρ) (mul_lt_mul_of_pos_right hab hρ)

/-- Strict increase of $\Delta_2(a_2)$ on $[1/(2 + \theta), 1/(1 + \theta))$
(Section V, Fig. 3(a)). -/
theorem delta2_strictMonoOn_a2 {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    StrictMonoOn (fun a₂ : ℝ ↦ delta2 ρ R (1 - a₂) a₂)
      (Set.Ico (1 / (2 + outageThreshold R)) (1 / (1 + outageThreshold R))) := by
  intro a₂ ha₂ b₂ hb₂ hab
  dsimp only
  have hθ : 0 < outageThreshold R := outageThreshold_pos hR
  have ha0 : 0 < a₂ := lt_of_lt_of_le (div_pos zero_lt_one (by linarith)) ha₂.1
  rw [(delta2_piecewise hρ hR ha0 ha₂.2).2 ha₂.1,
    (delta2_piecewise hρ hR (lt_trans ha0 hab) hb₂.2).2 (le_trans ha₂.1 hab.le)]
  exact delta1_strictMonoOn_a2 hρ hR ⟨ha0, ha₂.2⟩ ⟨lt_trans ha0 hab, hb₂.2⟩ hab

/-- Global minimum of $\Delta_2(a_2)$ at $a_2^* = 1/(2 + \theta)$ (Section V, Fig. 3(a)). -/
theorem delta2_min_le {ρ R a₂ : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (ha₂ : a₂ ∈ Set.Ioo 0 (1 / (1 + outageThreshold R))) :
    delta2 ρ R (1 - 1 / (2 + outageThreshold R)) (1 / (2 + outageThreshold R)) ≤
      delta2 ρ R (1 - a₂) a₂ := by
  have hθ : 0 < outageThreshold R := outageThreshold_pos hR
  have hstar_pos : 0 < 1 / (2 + outageThreshold R) := div_pos zero_lt_one (by linarith)
  have hstar_lt : 1 / (2 + outageThreshold R) < 1 / (1 + outageThreshold R) :=
    div_lt_div_of_pos_left zero_lt_one (by linarith) (by linarith)
  rcases le_total a₂ (1 / (2 + outageThreshold R)) with hle | hge
  · exact (delta2_strictAntiOn_a2 hρ hR).antitoneOn ⟨ha₂.1, hle⟩ ⟨hstar_pos, le_rfl⟩ hle
  · exact (delta2_strictMonoOn_a2 hρ hR).monotoneOn ⟨le_rfl, hstar_lt⟩ ⟨hge, ha₂.2⟩ hge

/-- Strict uniqueness of the minimizer $a_2^* = 1/(2 + \theta)$ of $\Delta_2(a_2)$
(Section V). -/
theorem delta2_unique_min {ρ R a₂ : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (ha₂ : a₂ ∈ Set.Ioo 0 (1 / (1 + outageThreshold R)))
    (hne : a₂ ≠ 1 / (2 + outageThreshold R)) :
    delta2 ρ R (1 - 1 / (2 + outageThreshold R)) (1 / (2 + outageThreshold R)) <
      delta2 ρ R (1 - a₂) a₂ := by
  have hθ : 0 < outageThreshold R := outageThreshold_pos hR
  have hstar_pos : 0 < 1 / (2 + outageThreshold R) := div_pos zero_lt_one (by linarith)
  have hstar_lt : 1 / (2 + outageThreshold R) < 1 / (1 + outageThreshold R) :=
    div_lt_div_of_pos_left zero_lt_one (by linarith) (by linarith)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact delta2_strictAntiOn_a2 hρ hR ⟨ha₂.1, hlt.le⟩ ⟨hstar_pos, le_rfl⟩ hlt
  · exact delta2_strictMonoOn_a2 hρ hR ⟨le_rfl, hstar_lt⟩ ⟨hgt.le, ha₂.2⟩ hgt

/-- Upper endpoint $1/(1 + \theta) = 0.25$ of the valid power-allocation range
$0 < a_2 < 1/(1 + \theta)$ when $R = 1$ (Section V). -/
theorem valid_a2_upper_at_R_one : 1 / (1 + outageThreshold 1) = (1 / 4 : ℝ) := by
  rw [outageThreshold_apply]; norm_num

/-- Numerical minimizer $a_2^* = 1/(2 + \theta) = 0.2$ of $\Delta_2(a_2)$ when $R = 1$
(Section V). -/
theorem delta2_min_at_R_one : 1 / (2 + outageThreshold 1) = (1 / 5 : ℝ) := by
  rw [outageThreshold_apply]; norm_num

/-- Ergodic rate dominance $\bar{C}_{s_1,\mathrm{SC}} \le \bar{C}_{s_1,\mathrm{MRC}}$
(Section V). -/
theorem ergodicRateS1SC_le_mrc
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    {ρ a₁ a₂ : ℝ} (hρ : 0 ≤ ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd : Fin N_d → Ω₀ → ℂ}
    (hm_sr : ∀ i, Measurable (h_sr i)) (hm_sd : ∀ j, Measurable (h_sd j)) :
    ergodicRateS1SC P hNr hNd ρ a₁ a₂ h_sr h_sd ≤
      ergodicRateS1MRC P ρ a₁ a₂ h_sr h_sd := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hmeas_mrc :
      Measurable (fun ω ↦ Real.logb 2 (1 + sinrDecodeS1 ρ a₁ a₂ (mrcMinGain1 h_sr h_sd ω))) := by
    unfold Real.logb; simp only [sinrDecodeS1_def, mrcMinGain1_def, mrcGainSr_def, mrcGainSd_def]
    have hm1 := (measurable_mrcGain_div hm_sr).min (measurable_mrcGain_div hm_sd)
    exact (Real.measurable_log.comp (measurable_const.add
      ((measurable_const.mul hm1).div
        ((measurable_const.mul hm1).add measurable_const)))).div_const _
  rw [ergodicRateS1SC_eq_expectation_min P hNr hNd hρ ha₁ ha₂.le h_sr h_sd,
    ergodicRateS1MRC_eq_expectation_min P hρ ha₁ ha₂.le h_sr h_sd]
  refine mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ Real.logb_nonneg hb (by
      have hsc_nn := sinrDecodeS1_nonneg hρ ha₁ ha₂.le (scMinGain1_nonneg hNr hNd h_sr h_sd ω)
      linarith))
    ((integrable_const (Real.logb 2 (1 + a₁ / a₂))).mono' hmeas_mrc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        have hY := mrcMinGain1_nonneg h_sr h_sd ω
        have hnn := sinrDecodeS1_nonneg hρ ha₁ ha₂.le hY
        have hden : 0 < a₂ * ρ * mrcMinGain1 h_sr h_sd ω + 1 := by
          have := mul_nonneg (mul_nonneg ha₂.le hρ) hY; linarith
        have hle : sinrDecodeS1 ρ a₁ a₂ (mrcMinGain1 h_sr h_sd ω) ≤ a₁ / a₂ := by
          rw [sinrDecodeS1_apply, div_le_div_iff₀ hden ha₂]
          nlinarith [mul_nonneg ha₂.le (mul_nonneg hρ hY)]
        rw [Real.norm_of_nonneg (Real.logb_nonneg hb (by linarith))]
        exact Real.logb_le_logb_of_le hb (by linarith) (by linarith)))
    (Filter.Eventually.of_forall fun ω ↦ by
      have hsc_nn := sinrDecodeS1_nonneg hρ ha₁ ha₂.le (scMinGain1_nonneg hNr hNd h_sr h_sd ω)
      have hmono := sinrDecodeS1_mono_g hρ ha₁ ha₂.le (scMinGain1_nonneg hNr hNd h_sr h_sd ω)
        (scMinGain1_le_mrcMinGain1 hNr hNd h_sr h_sd ω)
      exact Real.logb_le_logb_of_le hb (by linarith) (by linarith))) (by norm_num)

/-- Ergodic rate dominance $\bar{C}_{s_2,\mathrm{SC}} \le \bar{C}_{s_2,\mathrm{MRC}}$
(Section V). -/
theorem ergodicRateS2SC_le_mrc
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    {ρ a₂ : ℝ} (hρ : 0 ≤ ρ) (ha₂ : 0 ≤ a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_rd : Fin N_d → Ω₀ → ℂ}
    (hint : Integrable (fun ω ↦ Real.logb 2 (1 + ρ * mrcMinGain2 a₂ h_sr h_rd ω)) P) :
    ergodicRateS2SC P hNr hNd ρ a₂ h_sr h_rd ≤
      ergodicRateS2MRC P ρ a₂ h_sr h_rd := by
  have hb : (1 : ℝ) < 2 := by norm_num
  rw [ergodicRateS2SC_eq_expectation_min P hNr hNd hρ ha₂ h_sr h_rd,
    ergodicRateS2MRC_eq_expectation_min P hρ ha₂ h_sr h_rd]
  refine mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ Real.logb_nonneg hb (by
      linarith [mul_nonneg hρ (scMinGain2_nonneg hNr hNd ha₂ h_sr h_rd ω)]))
    hint
    (Filter.Eventually.of_forall fun ω ↦ Real.logb_le_logb_of_le hb
      (by linarith [mul_nonneg hρ (scMinGain2_nonneg hNr hNd ha₂ h_sr h_rd ω)])
      (by nlinarith [scMinGain2_le_mrcMinGain2 hNr hNd ha₂ h_sr h_rd ω]))) (by norm_num)

/-- Sum ergodic rate dominance $\bar{C}_{\mathrm{SC}} \le \bar{C}_{\mathrm{MRC}}$
(Section V). -/
theorem ergodicRateSC_le_mrc
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    {ρ a₁ a₂ : ℝ} (hρ : 0 ≤ ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_sr : ∀ i, Measurable (h_sr i)) (hm_sd : ∀ j, Measurable (h_sd j))
    (hint : Integrable (fun ω ↦ Real.logb 2 (1 + ρ * mrcMinGain2 a₂ h_sr h_rd ω)) P) :
    ergodicRateSC P hNr hNd ρ a₁ a₂ h_sr h_sd h_rd ≤
      ergodicRateMRC P ρ a₁ a₂ h_sr h_sd h_rd := by
  rw [ergodicRateSC_apply, ergodicRateMRC_apply]
  exact add_le_add (ergodicRateS1SC_le_mrc P hNr hNd hρ ha₁ ha₂ hm_sr hm_sd)
    (ergodicRateS2SC_le_mrc P hNr hNd hρ ha₂.le hint)

/-- OMA ergodic rate dominance $\bar{C}_{\mathrm{SC-OMA}} \le \bar{C}_{\mathrm{MRC-OMA}}$
(Section V). -/
theorem ergodicRateSCOMA_le_mrcoma
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hint :
      Integrable (fun ω ↦ (1 / 2 : ℝ) * Real.logb 2 (1 + mrcOmaGain h_sr h_sd h_rd ω * ρ)) P) :
    ergodicRateSCOMA P hNr hNd ρ h_sr h_sd h_rd ≤
      ergodicRateMRCOMA P ρ h_sr h_sd h_rd := by
  have hb : (1 : ℝ) < 2 := by norm_num
  rw [ergodicRateSCOMA_apply, ergodicRateMRCOMA_apply]
  refine MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (by norm_num) (Real.logb_nonneg hb (by
      linarith [mul_nonneg (scOmaGain_nonneg hNr hNd h_sr h_sd h_rd ω) hρ])))
    hint
    (Filter.Eventually.of_forall fun ω ↦ mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le hb
      (by linarith [mul_nonneg (scOmaGain_nonneg hNr hNd h_sr h_sd h_rd ω) hρ])
      (by nlinarith [scOmaGain_le_mrcOmaGain hNr hNd h_sr h_sd h_rd ω])) (by norm_num))

/-- Nakagami-$m$ specialization of `outageProbSC_le_iff_ccdf_prod_ge` (Section V):
for independent integer-shape Nakagami-$m$ fading links, comparing $P_{\mathrm{SC}}$ across
feasible power allocations $(a_1, a_2)$ and $(a_1', a_2')$ reduces directly to comparing the CCDF
products $\mathcal{F}_{g_{sd}}(\Delta_1)\mathcal{F}_{g_{sr}}(\Delta_2)$ without auxiliary
continuity hypotheses. -/
theorem outageProbSC_le_iff_ccdf_prod_ge_nakagami
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ a₁' a₂' : ℝ}
    (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd) (hρ : 0 < ρ)
    (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    (ha₂' : 0 < a₂') (ha' : a₂' * outageThreshold R < a₁')
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd ≤
      outageProbSC P hNr hNd ρ R a₁' a₂' h_sr h_sd h_rd ↔
      (1 - ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd)) (delta1 ρ R a₁' a₂')) *
        (1 - ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr)) (delta2 ρ R a₁' a₂')) ≤
      (1 - ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd)) (delta1 ρ R a₁ a₂)) *
        (1 - ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr)) (delta2 ρ R a₁ a₂)) := by
  have hcont_sd : ∀ x, ContinuousAt (ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd))) x := by
    intro x
    rw [show ProbabilityTheory.cdf (P.map (scGainSd hNd h_sd)) = fun y ↦
        (TauCeti.regularizedGamma (m_sd : ℝ) ((m_sd : ℝ) * y / Ω_sd)) ^ N_d from funext fun y ↦ by
      simpa only [scGainSd_def] using
        cdf_scGain_eq_regularizedGamma_pow hNd hm_sd hΩ_sd (iIndepFun_sd_of_three hindep)
          hlaw_sd y]
    exact (((TauCeti.continuous_regularizedGamma (m_sd : ℝ)).comp
      ((continuous_const.mul continuous_id).div_const Ω_sd)).pow N_d).continuousAt
  have hcont_sr : ∀ x, ContinuousAt (ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr))) x := by
    intro x
    rw [show ProbabilityTheory.cdf (P.map (scGainSr hNr h_sr)) = fun y ↦
        (TauCeti.regularizedGamma (m_sr : ℝ) ((m_sr : ℝ) * y / Ω_sr)) ^ N_r from funext fun y ↦ by
      simpa only [scGainSr_def] using
        cdf_scGain_eq_regularizedGamma_pow hNr hm_sr hΩ_sr (iIndepFun_sr_of_three hindep)
          hlaw_sr y]
    exact (((TauCeti.continuous_regularizedGamma (m_sr : ℝ)).comp
      ((continuous_const.mul continuous_id).div_const Ω_sr)).pow N_r).continuousAt
  exact outageProbSC_le_iff_ccdf_prod_ge P hNr hNd hm_rd hΩ_rd hρ ha₂ ha ha₂' ha'
    hm_h_sr hm_h_sd hm_h_rd hindep hlaw_rd
    (hcont_sd _) (hcont_sr _) (hcont_sd _) (hcont_sr _)

/-- Nakagami-$m$ specialization of `outageProbMRC_le_iff_ccdf_prod_ge` (Section V):
for independent integer-shape Nakagami-$m$ fading links, comparing $P_{\mathrm{MRC}}$ across
feasible power allocations $(a_1, a_2)$ and $(a_1', a_2')$ reduces directly to comparing the CCDF
products $\mathcal{F}_{\mathfrak{g}_{sd}}(\Delta_1)\mathcal{F}_{\mathfrak{g}_{sr}}(\Delta_2)$
without auxiliary continuity hypotheses. -/
theorem outageProbMRC_le_iff_ccdf_prod_ge_nakagami
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P]
    {N_r N_d m_sr m_sd m_rd : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    (hm_sr : 1 ≤ m_sr) (hm_sd : 1 ≤ m_sd) (hm_rd : 1 ≤ m_rd)
    {Ω_sr Ω_sd Ω_rd ρ R a₁ a₂ a₁' a₂' : ℝ}
    (hΩ_sr : 0 < Ω_sr) (hΩ_sd : 0 < Ω_sd) (hΩ_rd : 0 < Ω_rd) (hρ : 0 < ρ)
    (ha₂ : 0 < a₂) (ha : a₂ * outageThreshold R < a₁)
    (ha₂' : 0 < a₂') (ha' : a₂' * outageThreshold R < a₁')
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ}
    (hm_h_sr : ∀ i, Measurable (h_sr i)) (hm_h_sd : ∀ j, Measurable (h_sd j))
    (hm_h_rd : ∀ k, Measurable (h_rd k))
    (hindep : ProbabilityTheory.iIndepFun (Sum.elim h_sr (Sum.elim h_sd h_rd)) P)
    (hlaw_sr : ∀ i, HasLaw (fun ω ↦ ‖h_sr i ω‖) (TauCeti.Probability.nakagamiMeasure m_sr Ω_sr) P)
    (hlaw_sd : ∀ j, HasLaw (fun ω ↦ ‖h_sd j ω‖) (TauCeti.Probability.nakagamiMeasure m_sd Ω_sd) P)
    (hlaw_rd : ∀ k, HasLaw (fun ω ↦ ‖h_rd k ω‖) (TauCeti.Probability.nakagamiMeasure m_rd Ω_rd) P) :
    outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd ≤
      outageProbMRC P ρ R a₁' a₂' h_sr h_sd h_rd ↔
      (1 - ProbabilityTheory.cdf (P.map (mrcGainSd h_sd)) (delta1 ρ R a₁' a₂')) *
        (1 - ProbabilityTheory.cdf (P.map (mrcGainSr h_sr)) (delta2 ρ R a₁' a₂')) ≤
      (1 - ProbabilityTheory.cdf (P.map (mrcGainSd h_sd)) (delta1 ρ R a₁ a₂)) *
        (1 - ProbabilityTheory.cdf (P.map (mrcGainSr h_sr)) (delta2 ρ R a₁ a₂)) := by
  have hcont_sd : ∀ x, ContinuousAt (ProbabilityTheory.cdf (P.map (mrcGainSd h_sd))) x := by
    intro x
    have hcont := continuous_cdf_mrcGain hNd hm_sd hΩ_sd (iIndepFun_sd_of_three hindep) hlaw_sd
    simpa only [mrcGainSd_def] using hcont.continuousAt
  have hcont_sr : ∀ x, ContinuousAt (ProbabilityTheory.cdf (P.map (mrcGainSr h_sr))) x := by
    intro x
    have hcont := continuous_cdf_mrcGain hNr hm_sr hΩ_sr (iIndepFun_sr_of_three hindep) hlaw_sr
    simpa only [mrcGainSr_def] using hcont.continuousAt
  exact outageProbMRC_le_iff_ccdf_prod_ge P hNd hm_rd hΩ_rd hρ ha₂ ha ha₂' ha'
    hm_h_sr hm_h_sd hm_h_rd hindep hlaw_rd
    (hcont_sd _) (hcont_sr _) (hcont_sd _) (hcont_sr _)

/-- Outage probability dominance $P_{\mathrm{MRC}} \le P_{\mathrm{SC}}$ (Section V). -/
theorem outageProbMRC_le_outageProbSC
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsFiniteMeasure P]
    {N_r N_d : ℕ} (hNr : 1 ≤ N_r) (hNd : 1 ≤ N_d)
    {ρ R a₁ a₂ : ℝ} (hρ : 0 ≤ ρ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    {h_sr : Fin N_r → Ω₀ → ℂ} {h_sd h_rd : Fin N_d → Ω₀ → ℂ} :
    outageProbMRC P ρ R a₁ a₂ h_sr h_sd h_rd ≤
      outageProbSC P hNr hNd ρ R a₁ a₂ h_sr h_sd h_rd := by
  rw [outageProbMRC_apply, outageProbSC_apply, sub_le_sub_iff_left]
  refine MeasureTheory.measureReal_mono (fun ω ⟨h1, h2, h3, h4⟩ ↦ ?_) (measure_ne_top P _)
  have h1' := le_trans h1 (sinrDecodeS1_mono_g hρ ha₁ ha₂ (scGainSd_nonneg hNd h_sd ω)
    (scGainSd_le_mrcGainSd hNd h_sd ω))
  have h2' := le_trans h2 (sinrDecodeS1_mono_g hρ ha₁ ha₂ (scGainSr_nonneg hNr h_sr ω)
    (scGainSr_le_mrcGainSr hNr h_sr ω))
  have h3' : outageThreshold R ≤ snrDecodeS2Relay ρ a₂ (mrcGainSr h_sr ω) := by
    simp only [snrDecodeS2Relay_apply] at h3 ⊢
    exact le_trans h3 (mul_le_mul_of_nonneg_left
      (scGainSr_le_mrcGainSr hNr h_sr ω) (mul_nonneg ha₂ hρ))
  have h4' : outageThreshold R ≤ snrDecodeS2Dest ρ (mrcGainRd h_rd ω) := by
    simp only [snrDecodeS2Dest_apply] at h4 ⊢
    exact le_trans h4 (mul_le_mul_of_nonneg_left (scGainRd_le_mrcGainRd hNd h_rd ω) hρ)
  exact ⟨h1', h2', h3', h4'⟩

/-- Joint intended-domain non-vacuity check covering MRC closed-form rates and outage probability,
diversity orders for SC and MRC, optimal power-allocation threshold minimization at
$a_2^* = 1/(2 + \theta)$, and MRC-vs-SC dominance on the paper's benchmark Nakagami-$m$ parameters
($N_r = N_d = 2$, $m_{sr} = m_{sd} = m_{rd} = 2$, $\Omega_{sr} = 10$, $\Omega_{sd} = 1$,
$\Omega_{rd} = 2.5$, $R = 1$, $a_1 = 9/10$, $a_2 = 1/10$, Section V). -/
theorem joint_nakagami_model_nonvacuous :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (_ : IsProbabilityMeasure P)
      (h_sr : Fin 2 → Ω₀ → ℂ) (h_sd : Fin 2 → Ω₀ → ℂ) (h_rd : Fin 2 → Ω₀ → ℂ),
      ergodicRateMRC P 10 (9 / 10) (1 / 10) h_sr h_sd h_rd =
        closedErgodicRateMRC 2 2 2 2 2 10 1 (5 / 2) 10 (1 / 10) ∧
      outageProbMRC P 10 1 (9 / 10) (1 / 10) h_sr h_sd h_rd =
        closedOutageProbMRC 2 2 2 2 2 10 1 (5 / 2) 10 1 (9 / 10) (1 / 10) ∧
      Filter.Tendsto
        (fun ρ : ℝ ↦ -Real.log (outageProbSC P (by omega) (by omega) ρ 1
          (9 / 10) (1 / 10) h_sr h_sd h_rd) / Real.log ρ)
        Filter.atTop (𝓝 (4 : ℝ)) ∧
      Filter.Tendsto
        (fun ρ : ℝ ↦ -Real.log (outageProbMRC P ρ 1 (9 / 10) (1 / 10) h_sr h_sd h_rd) /
          Real.log ρ)
        Filter.atTop (𝓝 (4 : ℝ)) ∧
      outageProbMRC P 10 1 (9 / 10) (1 / 10) h_sr h_sd h_rd ≤
        outageProbSC P (by omega) (by omega) 10 1 (9 / 10) (1 / 10) h_sr h_sd h_rd ∧
      delta2 10 1 (1 - (1 / 5 : ℝ)) (1 / 5) ≤ delta2 10 1 (1 - (1 / 10 : ℝ)) (1 / 10) := by
  obtain ⟨Ω₀, inst, P, hP, h_sr, h_sd, h_rd, hm_sr, hm_sd, hm_rd,
    hlaw_sr, hlaw_sd, hlaw_rd, hindep⟩ :=
    exists_nakagami_channel_model 2 2 2 2 2 (Ω_sr := 10) (Ω_sd := 1) (Ω_rd := 5 / 2)
      (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
  have ha : (1 / 10 : ℝ) * outageThreshold 1 < 9 / 10 := by
    rw [outageThreshold_apply]; norm_num
  have hd : (diversityOrder 2 2 2 2 2 : ℝ) = 4 := by
    rw [diversityOrder_apply]; norm_num
  refine ⟨Ω₀, inst, P, hP, h_sr, h_sd, h_rd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ergodicRateMRC_eq_closed P (by omega) (by omega) (by omega) (by omega) (by omega)
      (Ω_sr := 10) (Ω_sd := 1) (Ω_rd := 5 / 2) (ρ := 10) (a₁ := 9 / 10) (a₂ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hindep hlaw_sr hlaw_sd hlaw_rd
  · exact outageProbMRC_eq_closed P (by omega) (by omega) (by omega) (by omega) (by omega)
      (Ω_sr := 10) (Ω_sd := 1) (Ω_rd := 5 / 2) (ρ := 10) (R := 1) (a₁ := 9 / 10) (a₂ := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha
      hm_sr hm_sd hm_rd hindep hlaw_sr hlaw_sd hlaw_rd
  · rw [← hd]
    exact diversityOrderSC_eq P (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha
      hm_sr hm_sd hm_rd hindep hlaw_sr hlaw_sd hlaw_rd
  · rw [← hd]
    exact diversityOrderMRC_eq P (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha
      hm_sr hm_sd hm_rd hindep hlaw_sr hlaw_sd hlaw_rd
  · exact outageProbMRC_le_outageProbSC P (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [← delta2_min_at_R_one]
    exact delta2_min_le (by norm_num) (by norm_num)
      ⟨by norm_num, by rw [valid_a2_upper_at_R_one]; norm_num⟩

end Papers.arxiv_2011_11692
