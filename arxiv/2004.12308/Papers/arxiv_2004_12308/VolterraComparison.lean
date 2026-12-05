module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenzhen Lu, Yongguang Yu, YangQuan Chen,
   Guojian Ren, Conghui Xu, Shuhui Wang, Zhe Yin, "A fractional-order SEIHDR model for COVID-19
   with inter-city networked coupling effects", arXiv:2004.12308 (v1),
   https://arxiv.org/abs/2004.12308. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import PaperLib.Analysis.FractionalCalculus.MatignonStability
import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2004_12308.Preliminaries
import Papers.arxiv_2004_12308.WellPosedness

/-!
# Scalar Volterra–Prabhakar Comparison and Mittag-Leffler Decay Lemmas

Provides scalar Volterra differential-integral comparison estimates, uniform Lyapunov upper bounds,
and asymptotic decay theorems for fractional orders $0 < \alpha \le 1$, bridging the Prabhakar
resolvent representation from `Papers.arxiv_2004_12308.WellPosedness` to nonlinear stability
along SEIHDR Volterra trajectories.

## Main declarations

- `Papers.arxiv_2004_12308.mittagLefflerOne_neg_le_one`: upper bound
  $E_\alpha(-\xi) \le 1$ for $0 < \alpha \le 1$ and $\xi \ge 0$.
- `Papers.arxiv_2004_12308.volterra_le_mittagLefflerOne_add_prabhakar`: inhomogeneous scalar
  Volterra comparison bound in terms of $E_\alpha(-c\,t^\alpha)$ and the Prabhakar convolution.
- `Papers.arxiv_2004_12308.volterra_le_mittagLefflerOne`: homogeneous scalar Volterra decay
  estimate $u(t) \le u(0) E_\alpha(-c\,t^\alpha)$.
- `Papers.arxiv_2004_12308.tendsto_mittagLefflerOne_neg_atTop_zero`: asymptotic decay
  $\lim_{t \to \infty} E_\alpha(-c\,t^\alpha) = 0$ for $0 < \alpha \le 1$ and $c > 0$.
- `Papers.arxiv_2004_12308.volterra_le_init_add_div_of_sub_le`: uniform Lyapunov upper bound
  $u(t) \le u(0) + M / c$ for bounded inhomogeneous forcing $g \le M$.
- `Papers.arxiv_2004_12308.volterra_tendsto_zero_of_sub_le`: inhomogeneous Volterra asymptotic
  decay $u(t) \to 0$ driven by bounded decaying input $g(t) \to 0$.
-/

public section

namespace Papers.arxiv_2004_12308

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

noncomputable section

/-- Upper bound $E_\alpha(-\xi) \le 1$ for $0 < \alpha \le 1$ and $\xi \ge 0$. -/
theorem mittagLefflerOne_neg_le_one {α ξ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hξ : 0 ≤ ξ) :
    Real.mittagLefflerOne α (-ξ) ≤ 1 := by
  rw [Real.mittagLefflerOne_def]
  have hle := Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1 hα1 hξ
  rwa [Real.Gamma_one, inv_one] at hle

/-- Scalar inhomogeneous Volterra–Prabhakar comparison bound: for $0 < \alpha \le 1$ and $c \ge 0$,
any continuous $u$ satisfying $u(t) = u(0) + (I_{0^+}^\alpha h)(t)$ with $h(s) \le -c\,u(s) + g(s)$
obeys $u(t) \le u(0) E_\alpha(-c\,t^\alpha) + (\mathcal{E}_{\alpha,\alpha,-c} g)(t)$ for
$t \ge 0$. -/
theorem volterra_le_mittagLefflerOne_add_prabhakar {α c : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hc : 0 ≤ c) {u h g : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hh_cont : ContinuousOn h (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hvol : ∀ t ≥ 0, u t = u 0 + riemannLiouvilleIntegral α 0 h t)
    (hle : ∀ t ≥ 0, h t ≤ -c * u t + g t) :
    ∀ t ≥ 0, u t ≤ u 0 * Real.mittagLefflerOne α (-c * t ^ α) +
      prabhakarIntegral α α (-c) 1 0 g t := by
  intro T hT
  let d : ℝ → ℝ := fun s ↦ -c * u s + g s - h s
  have hd_cont : ContinuousOn d (Icc 0 T) :=
    ((continuousOn_const.mul (hu_cont.mono Icc_subset_Ici_self)).add
      (hg_cont.mono Icc_subset_Ici_self)).sub (hh_cont.mono Icc_subset_Ici_self)
  have hd_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ d s := fun s hs ↦ sub_nonneg.mpr (hle s hs.1)
  let gd : ℝ → ℝ := fun s ↦ g s - d s
  have hgd_cont : ContinuousOn gd (Icc 0 T) := (hg_cont.mono Icc_subset_Ici_self).sub hd_cont
  let v : ℝ → ℝ := fun s ↦
    Real.mittagLefflerOne α (-c * s ^ α) * u 0 + prabhakarIntegral α α (-c) 1 0 gd s
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    (((Real.contDiff_mittagLefflerOne hα0).continuous.comp
      (continuous_const.mul (Real.continuous_rpow_const hα0.le))).mul
      continuous_const).continuousOn.add (continuousOn_prabhakarIntegral hα0 hα0 hT hgd_cont)
  have h_eq : ∀ {w : ℝ → ℝ}, ContinuousOn w (Icc 0 T) →
      (∀ t ∈ Icc (0 : ℝ) T, w t + c * riemannLiouvilleIntegral α 0 w t =
        u 0 + riemannLiouvilleIntegral α 0 gd t) →
      ∀ t ∈ Icc (0 : ℝ) T, w t = u 0 + riemannLiouvilleIntegral α 0 (fun s ↦ gd s - c * w s) t :=
    fun {w} hw_cont hw_id t ht ↦ by
      have hgd_int := (hgd_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
      have hw_int := (hw_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
      have hsub := riemannLiouvilleIntegral_sub hgd_int (hw_int.smul c)
      rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul] at hsub
      change riemannLiouvilleIntegral α 0 (fun s ↦ gd s - c * w s) t =
        riemannLiouvilleIntegral α 0 gd t - c * riemannLiouvilleIntegral α 0 w t at hsub
      linarith [hw_id t ht]
  have hu_id : ∀ t ∈ Icc (0 : ℝ) T,
      u t + c * riemannLiouvilleIntegral α 0 u t = u 0 + riemannLiouvilleIntegral α 0 gd t := by
    intro t ht
    have hu_int := ((hu_cont.mono Icc_subset_Ici_self).mono
      (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
    have hh_int := ((hh_cont.mono Icc_subset_Ici_self).mono
      (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0
    have hcongr : riemannLiouvilleIntegral α 0 gd t =
        riemannLiouvilleIntegral α 0 (h + c • u) t :=
      riemannLiouvilleIntegral_congr fun s _ ↦ by simp [gd, d]; ring
    rw [hcongr, riemannLiouvilleIntegral_add hh_int (hu_int.smul c),
      riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    linarith [hvol t ht.1]
  have hv_id : ∀ t ∈ Icc (0 : ℝ) T,
      v t + c * riemannLiouvilleIntegral α 0 v t = u 0 + riemannLiouvilleIntegral α 0 gd t := by
    intro t ht
    have hml_cont : ContinuousOn (fun s ↦ Real.mittagLefflerOne α (-c * s ^ α) * u 0) (Icc 0 t) :=
      (((Real.contDiff_mittagLefflerOne hα0).continuous.comp
        (continuous_const.mul (Real.continuous_rpow_const hα0.le))).mul
        continuous_const).continuousOn
    have hpr_cont := continuousOn_prabhakarIntegral (ω := -c) (γ := 1) hα0 hα0 ht.1
      (hgd_cont.mono (Icc_subset_Icc_right ht.2))
    have hconst : riemannLiouvilleIntegral α 0
        (fun s ↦ Real.mittagLefflerOne α (-c * s ^ α) * u 0) t =
        u 0 * riemannLiouvilleIntegral α 0 (fun s ↦ Real.mittagLefflerOne α (-c * s ^ α)) t := by
      rw [← smul_eq_mul, ← riemannLiouvilleIntegral_const_smul]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ by simp [mul_comm]
    have hadd := riemannLiouvilleIntegral_add (hml_cont.riemannLiouvilleIntegrable hα0)
      (hpr_cont.riemannLiouvilleIntegrable hα0)
    have hml := mul_riemannLiouvilleIntegral_mittagLefflerOne (α := α) (A := c) hα0 ht.1
    have hpr := prabhakarIntegral_add_mul_rl (α := α) (A := c) hα0 hgd_cont ht
    dsimp only [v]
    rw [show (fun s ↦ Real.mittagLefflerOne α (-c * s ^ α) * u 0 +
          prabhakarIntegral α α (-c) 1 0 gd s) =
        (fun s ↦ Real.mittagLefflerOne α (-c * s ^ α) * u 0) +
          prabhakarIntegral α α (-c) 1 0 gd from rfl, hadd, hconst]
    linear_combination u 0 * hml + hpr
  have hu_sol := h_eq (hu_cont.mono Icc_subset_Ici_self) hu_id
  have hv_sol := h_eq hv_cont hv_id
  let f : ℝ → ℝ → ℝ := fun s y ↦ gd s - c * y
  have hf_cont : ∀ y : ℝ, ContinuousOn (fun s ↦ f s y) (Icc 0 T) := fun y ↦
    hgd_cont.sub continuousOn_const
  have hf_lip : ∀ s ∈ Icc (0 : ℝ) T, LipschitzWith ‖-c‖₊ (f s) := fun s _ ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs, coe_nnNorm,
        Real.norm_eq_abs]
      exact (calc |f s y₁ - f s y₂| = |(-c) * (y₁ - y₂)| := by dsimp [f]; ring_nf
        _ = |-c| * |y₁ - y₂| := abs_mul _ _).le
  obtain ⟨_, _, hz_uniq⟩ :=
    existsUnique_globalNonautonomousVolterra_Icc hα0 hT (x₀ := u 0) hf_cont hf_lip
  have hu_vol : IsNonautonomousVolterraSolOn α 0 (Icc 0 T) Set.univ f (u 0) u :=
    ⟨hu_cont.mono Icc_subset_Ici_self, rfl, mapsTo_univ _ _, fun t ht _ ↦ hu_sol t ht⟩
  have hv_init : v 0 = u 0 := by
    simp [v, Real.zero_rpow hα0.ne', prabhakarIntegral_same]
  have hv_vol : IsNonautonomousVolterraSolOn α 0 (Icc 0 T) Set.univ f (u 0) v :=
    ⟨hv_cont, hv_init, mapsTo_univ _ _, fun t ht _ ↦ hv_sol t ht⟩
  have huv : u T = v T :=
    (hz_uniq u hu_vol ⟨hT, le_rfl⟩).trans (hz_uniq v hv_vol ⟨hT, le_rfl⟩).symm
  have hpr_sub : prabhakarIntegral α α (-c) 1 0 gd T =
      prabhakarIntegral α α (-c) 1 0 g T - prabhakarIntegral α α (-c) 1 0 d T := by
    have hgT := integrableOn_prabhakarKernel_smul_of_continuousOn hα0 hα0
      (hg_cont.mono Icc_subset_Ici_self : ContinuousOn g (Icc 0 T)) (ρ := α) (ω := -c) (γ := 1)
    have hdT := integrableOn_prabhakarKernel_smul_of_continuousOn hα0 hα0 hd_cont
      (ρ := α) (ω := -c) (γ := 1)
    exact prabhakarIntegral_sub hgT hdT
  have hd_int_nn : 0 ≤ prabhakarIntegral α α (-c) 1 0 d T := by
    rw [prabhakarIntegral_def]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    rw [smul_eq_mul]
    exact mul_nonneg (prabhakarKernel_self_nonneg hα0 hα1 hc (sub_pos.mpr hs.2))
      (hd_nn s ⟨hs.1.le, hs.2.le⟩)
  rw [huv]; dsimp only [v] at *; linarith

/-- Scalar homogeneous Volterra comparison bound: for $0 < \alpha \le 1$ and $c \ge 0$, any
continuous $u$ satisfying $u(t) = u(0) + (I_{0^+}^\alpha h)(t)$ with $h(s) \le -c\,u(s)$ obeys
$u(t) \le u(0) E_\alpha(-c\,t^\alpha)$ for all $t \ge 0$. -/
theorem volterra_le_mittagLefflerOne {α c : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 ≤ c)
    {u h : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0)) (hh_cont : ContinuousOn h (Ici 0))
    (hvol : ∀ t ≥ 0, u t = u 0 + riemannLiouvilleIntegral α 0 h t)
    (hle : ∀ t ≥ 0, h t ≤ -c * u t) :
    ∀ t ≥ 0, u t ≤ u 0 * Real.mittagLefflerOne α (-c * t ^ α) := fun t ht ↦ by
  have hle0 : ∀ s ≥ 0, h s ≤ -c * u s + (0 : ℝ → ℝ) s := fun s hs ↦ by
    simpa only [Pi.zero_apply, add_zero] using hle s hs
  have hbd := volterra_le_mittagLefflerOne_add_prabhakar hα0 hα1 hc hu_cont hh_cont
    (show ContinuousOn (0 : ℝ → ℝ) (Ici 0) from continuousOn_const) hvol hle0 t ht
  simpa only [prabhakarIntegral_zero, add_zero] using hbd

/-- Asymptotic decay of the negative-argument Mittag-Leffler kernel $E_\alpha(-c\,t^\alpha) \to 0$
as $t \to \infty$ for $0 < \alpha \le 1$ and $c > 0$. -/
theorem tendsto_mittagLefflerOne_neg_atTop_zero {α c : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-c * t ^ α)) atTop (𝓝 0) := by
  rcases hα1.eq_or_lt with rfl | hαlt
  · have heq : (fun t : ℝ ↦ Real.mittagLefflerOne 1 (-c * t ^ (1 : ℝ))) =
        fun t ↦ Real.exp (-c * t) := by
      ext t; rw [Real.rpow_one, Real.mittagLefflerOne_one]
    rw [heq]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hc))
  · let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ -c
    have hM : M.IsMatignonStable α :=
      (Matrix.isMatignonStable_diagonal_iff hα0 (by linarith) _).mpr fun _ ↦ neg_neg_iff_pos.mpr hc
    have hsol : M.IsCaputoLinearSol α 0 (fun t _ ↦ Real.causalMittagLeffler α (-c) 0 t * 1) :=
      Matrix.isCaputoLinearSol_diagonal hα0 hαlt _ _
    have htend := (tendsto_pi_nhds.mp (hM.tendsto_atTop_zero hα0 hαlt hsol)) 0
    refine htend.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [mul_one, Real.causalMittagLeffler_of_ge ht, sub_zero]

private lemma integral_prabhakarKernel_self_eq {α c r : ℝ} (hα0 : 0 < α) (hc : 0 < c)
    (hr : 0 ≤ r) :
    (∫ s in Ioo (0 : ℝ) r, Real.prabhakarKernel α α (-c) 1 (r - s)) =
      (1 - Real.mittagLefflerOne α (-c * r ^ α)) / c := by
  have hml := mittagLefflerOne_add_prabhakarIntegral_one hα0 hr (A := c)
  have hpr_eq : prabhakarIntegral α α (-c) 1 0 (fun _ ↦ (1 : ℝ)) r =
      ∫ s in Ioo (0 : ℝ) r, Real.prabhakarKernel α α (-c) 1 (r - s) := by
    rw [prabhakarIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul, mul_one]
  rw [← hpr_eq]
  exact eq_div_of_mul_eq hc.ne' (by linarith)

/-- Uniform Lyapunov upper bound for inhomogeneous Volterra comparison: for $0 < \alpha \le 1$,
$c > 0$, $u(0) \ge 0$, and $g(s) \le M$ ($M \ge 0$), any solution to
$u(t) = u(0) + (I_{0^+}^\alpha h)(t)$ with $h(s) \le -c\,u(s) + g(s)$ satisfies
$u(t) \le u(0) + M / c$ for all $t \ge 0$. -/
theorem volterra_le_init_add_div_of_sub_le {α c M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c)
    (hM : 0 ≤ M) {u h g : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hh_cont : ContinuousOn h (Ici 0)) (hg_cont : ContinuousOn g (Ici 0)) (hu0 : 0 ≤ u 0)
    (hg_bd : ∀ t ≥ 0, g t ≤ M)
    (hvol : ∀ t ≥ 0, u t = u 0 + riemannLiouvilleIntegral α 0 h t)
    (hle : ∀ t ≥ 0, h t ≤ -c * u t + g t) :
    ∀ t ≥ 0, u t ≤ u 0 + M / c := fun t ht ↦ by
  have hcomp := volterra_le_mittagLefflerOne_add_prabhakar hα0 hα1 hc.le hu_cont hh_cont hg_cont
    hvol hle t ht
  have hml_le : Real.mittagLefflerOne α (-c * t ^ α) ≤ 1 := by
    rw [show -c * t ^ α = -(c * t ^ α) by ring]
    exact mittagLefflerOne_neg_le_one hα0 hα1 (mul_nonneg hc.le (Real.rpow_nonneg ht _))
  have hint_g : IntegrableOn (fun s ↦ Real.prabhakarKernel α α (-c) 1 (t - s) * g s)
      (Ioo 0 t) := by
    simpa only [smul_eq_mul] using integrableOn_prabhakarKernel_smul_of_continuousOn hα0 hα0
      (hg_cont.mono Icc_subset_Ici_self : ContinuousOn g (Icc 0 t)) (ρ := α) (ω := -c) (γ := 1)
  have hint_1 : IntegrableOn (fun s ↦ Real.prabhakarKernel α α (-c) 1 (t - s)) (Ioo 0 t) := by
    simpa only [smul_eq_mul, mul_one] using integrableOn_prabhakarKernel_smul_of_continuousOn hα0
      hα0 (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 t))
      (ρ := α) (ω := -c) (γ := 1)
  have hpr_le : prabhakarIntegral α α (-c) 1 0 g t ≤ M / c := by
    have hle_M : prabhakarIntegral α α (-c) 1 0 g t ≤
        M * ∫ s in Ioo (0 : ℝ) t, Real.prabhakarKernel α α (-c) 1 (t - s) := by
      rw [prabhakarIntegral_def, ← integral_const_mul]
      refine setIntegral_mono_on hint_g (hint_1.const_mul M) measurableSet_Ioo fun s hs ↦ ?_
      rw [smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (hg_bd s hs.1.le)
        (prabhakarKernel_self_nonneg hα0 hα1 hc.le (sub_pos.mpr hs.2))).trans_eq (mul_comm _ _)
    have hint_inv : (∫ s in Ioo (0 : ℝ) t, Real.prabhakarKernel α α (-c) 1 (t - s)) ≤ 1 / c := by
      rw [integral_prabhakarKernel_self_eq hα0 hc ht]
      have hml_pos : 0 < Real.mittagLefflerOne α (-c * t ^ α) := by
        rw [Real.mittagLefflerOne_def, show -c * t ^ α = -(c * t ^ α) by ring]
        exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 (mul_nonneg hc.le (Real.rpow_nonneg ht _))
      exact div_le_div_of_nonneg_right (by linarith) hc.le
    calc prabhakarIntegral α α (-c) 1 0 g t
        ≤ M * ∫ s in Ioo (0 : ℝ) t, Real.prabhakarKernel α α (-c) 1 (t - s) := hle_M
      _ ≤ M * (1 / c) := mul_le_mul_of_nonneg_left hint_inv hM
      _ = M / c := by ring
  nlinarith

/-- Scalar inhomogeneous Volterra asymptotic decay: for $0 < \alpha \le 1$ and $c > 0$, if $u \ge 0$
solves $u(t) = u(0) + (I_{0^+}^\alpha h)(t)$ with $h(s) \le -c\,u(s) + g(s)$ where $g \ge 0$ is
continuous, uniformly bounded on $[0, \infty)$, and $g(t) \to 0$, then $u(t) \to 0$. -/
theorem volterra_tendsto_zero_of_sub_le {α c M : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c)
    {u h g : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0)) (hh_cont : ContinuousOn h (Ici 0))
    (hg_cont : ContinuousOn g (Ici 0)) (hu_nn : ∀ t ≥ 0, 0 ≤ u t)
    (hg_nn : ∀ t ≥ 0, 0 ≤ g t) (hg_bd : ∀ t ≥ 0, g t ≤ M) (hg_tend : Tendsto g atTop (𝓝 0))
    (hvol : ∀ t ≥ 0, u t = u 0 + riemannLiouvilleIntegral α 0 h t)
    (hle : ∀ t ≥ 0, h t ≤ -c * u t + g t) :
    Tendsto u atTop (𝓝 0) := by
  have hM_nn : 0 ≤ M := (hg_nn 0 le_rfl).trans (hg_bd 0 le_rfl)
  have hpr_tend : Tendsto (fun t ↦ prabhakarIntegral α α (-c) 1 0 g t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg_tend (c * ε / 4) (by positivity)
    let T₁ : ℝ := max T₀ 0
    have hT₁_nn : 0 ≤ T₁ := le_max_right _ _
    have hT₁_bd : ∀ s ≥ T₁, g s ≤ c * ε / 4 := fun s hs ↦ by
      have hds := hT₀ s ((le_max_left T₀ 0).trans hs)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn s (hT₁_nn.trans hs))] at hds
      exact hds.le
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp
      (tendsto_mittagLefflerOne_neg_atTop_zero hα0 hα1 hc) (c * ε / (4 * (M + 1))) (by positivity)
    let R₂ : ℝ := max R₁ 0
    refine ⟨T₁ + R₂, fun t ht ↦ ?_⟩
    have hR₂_nn : 0 ≤ R₂ := le_max_right _ _
    have hT₁_le_t : T₁ ≤ t := by linarith
    have ht_nn : 0 ≤ t := hT₁_nn.trans hT₁_le_t
    have hR₁_le : R₁ ≤ t - T₁ := (le_max_left R₁ 0).trans (by linarith)
    have hml_small : Real.mittagLefflerOne α (-c * (t - T₁) ^ α) ≤ c * ε / (4 * (M + 1)) := by
      have hds := hR₁ (t - T₁) hR₁_le
      have hml_pos : 0 < Real.mittagLefflerOne α (-c * (t - T₁) ^ α) := by
        rw [Real.mittagLefflerOne_def, show -c * (t - T₁) ^ α = -(c * (t - T₁) ^ α) by ring]
        exact Real.mittagLeffler_neg_pos hα0 hα1 hα1
          (mul_nonneg hc.le (Real.rpow_nonneg (sub_nonneg.mpr hT₁_le_t) _))
      rw [Real.dist_eq, sub_zero, abs_of_pos hml_pos] at hds
      exact hds.le
    have hpr_nn : 0 ≤ prabhakarIntegral α α (-c) 1 0 g t := by
      rw [prabhakarIntegral_def]
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      rw [smul_eq_mul]
      exact mul_nonneg (prabhakarKernel_self_nonneg hα0 hα1 hc.le (sub_pos.mpr hs.2))
        (hg_nn s hs.1.le)
    have hint_g : IntegrableOn (fun s ↦ Real.prabhakarKernel α α (-c) 1 (t - s) * g s)
        (Ioo 0 t) := by
      simpa only [smul_eq_mul] using integrableOn_prabhakarKernel_smul_of_continuousOn hα0 hα0
        (hg_cont.mono Icc_subset_Ici_self : ContinuousOn g (Icc 0 t)) (ρ := α) (ω := -c) (γ := 1)
    have hint_1 : ∀ r ≥ (0 : ℝ),
        IntegrableOn (fun s ↦ Real.prabhakarKernel α α (-c) 1 (r - s)) (Ioo 0 r) := fun r hr ↦ by
      simpa only [smul_eq_mul, mul_one] using integrableOn_prabhakarKernel_smul_of_continuousOn
        hα0 hα0 (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 r))
        (ρ := α) (ω := -c) (γ := 1)
    have hsplit_g : prabhakarIntegral α α (-c) 1 0 g t =
        (∫ s in Ioo (0 : ℝ) T₁, Real.prabhakarKernel α α (-c) 1 (t - s) * g s) +
        (∫ s in Ioo T₁ t, Real.prabhakarKernel α α (-c) 1 (t - s) * g s) := by
      have hi1 : IntervalIntegrable (fun s ↦ Real.prabhakarKernel α α (-c) 1 (t - s) * g s)
          volume 0 T₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁_nn).mpr
        (hint_g.mono_set (Ioo_subset_Ioo_right hT₁_le_t))
      have hi2 : IntervalIntegrable (fun s ↦ Real.prabhakarKernel α α (-c) 1 (t - s) * g s)
          volume T₁ t := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁_le_t).mpr
        (hint_g.mono_set (Ioo_subset_Ioo_left hT₁_nn))
      rw [prabhakarIntegral_def]
      simp only [smul_eq_mul]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_nn,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_of_le hT₁_nn, intervalIntegral.integral_of_le hT₁_le_t,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hone_le_inv : (∫ s in Ioo (0 : ℝ) t, Real.prabhakarKernel α α (-c) 1 (t - s)) ≤ 1 / c := by
      rw [integral_prabhakarKernel_self_eq hα0 hc ht_nn]
      have hml_pos : 0 < Real.mittagLefflerOne α (-c * t ^ α) := by
        rw [Real.mittagLefflerOne_def, show -c * t ^ α = -(c * t ^ α) by ring]
        exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 (mul_nonneg hc.le (Real.rpow_nonneg ht_nn _))
      exact div_le_div_of_nonneg_right (by linarith) hc.le
    have htail_bd : (∫ s in Ioo T₁ t, Real.prabhakarKernel α α (-c) 1 (t - s) * g s) ≤ ε / 4 := by
      have hle_1 : (∫ s in Ioo T₁ t, Real.prabhakarKernel α α (-c) 1 (t - s) * g s) ≤
          ∫ s in Ioo T₁ t, (c * ε / 4) * Real.prabhakarKernel α α (-c) 1 (t - s) :=
        setIntegral_mono_on (hint_g.mono_set (Ioo_subset_Ioo_left hT₁_nn))
          ((hint_1 t ht_nn).mono_set (Ioo_subset_Ioo_left hT₁_nn) |>.const_mul _)
          measurableSet_Ioo fun s hs ↦
            (mul_le_mul_of_nonneg_left (hT₁_bd s hs.1.le)
              (prabhakarKernel_self_nonneg hα0 hα1 hc.le (sub_pos.mpr hs.2))).trans_eq
              (mul_comm _ _)
      have hset_le : (∫ s in Ioo T₁ t, Real.prabhakarKernel α α (-c) 1 (t - s)) ≤
          ∫ s in Ioo (0 : ℝ) t, Real.prabhakarKernel α α (-c) 1 (t - s) :=
        setIntegral_mono_set (hint_1 t ht_nn)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
            prabhakarKernel_self_nonneg hα0 hα1 hc.le (sub_pos.mpr hs.2))
          (Eventually.of_forall (Ioo_subset_Ioo_left hT₁_nn))
      rw [integral_const_mul] at hle_1
      calc (∫ s in Ioo T₁ t, Real.prabhakarKernel α α (-c) 1 (t - s) * g s)
          ≤ (c * ε / 4) * ∫ s in Ioo T₁ t, Real.prabhakarKernel α α (-c) 1 (t - s) := hle_1
        _ ≤ (c * ε / 4) * (1 / c) :=
            mul_le_mul_of_nonneg_left (hset_le.trans hone_le_inv) (by positivity)
        _ = ε / 4 := by field_simp [hc.ne']
    have hhead_bd : (∫ s in Ioo (0 : ℝ) T₁, Real.prabhakarKernel α α (-c) 1 (t - s) * g s) ≤
        ε / 4 := by
      have hle_M : (∫ s in Ioo (0 : ℝ) T₁, Real.prabhakarKernel α α (-c) 1 (t - s) * g s) ≤
          M * ∫ s in Ioo (0 : ℝ) T₁, Real.prabhakarKernel α α (-c) 1 (t - s) := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hint_g.mono_set (Ioo_subset_Ioo_right hT₁_le_t))
          ((hint_1 t ht_nn).mono_set (Ioo_subset_Ioo_right hT₁_le_t) |>.const_mul M)
          measurableSet_Ioo fun s hs ↦
            (mul_le_mul_of_nonneg_left (hg_bd s hs.1.le)
              (prabhakarKernel_self_nonneg hα0 hα1 hc.le
                (sub_pos.mpr (hs.2.trans_le hT₁_le_t)))).trans_eq (mul_comm _ _)
      have hshift : (∫ s in Ioo T₁ t, Real.prabhakarKernel α α (-c) 1 (t - s)) =
          ∫ u in Ioo (0 : ℝ) (t - T₁), Real.prabhakarKernel α α (-c) 1 ((t - T₁) - u) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hT₁_le_t,
          ← intervalIntegral.integral_of_le (sub_nonneg.mpr hT₁_le_t)]
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun s ↦ Real.prabhakarKernel α α (-c) 1 (t - s)) T₁ (a := 0) (b := t - T₁)
        simp only [zero_add, sub_add_cancel] at hcomp
        rw [← hcomp]
        exact intervalIntegral.integral_congr fun u _ ↦ by
          rw [show t - (u + T₁) = (t - T₁) - u by ring]
      have hsub_1 : (∫ s in Ioo (0 : ℝ) T₁, Real.prabhakarKernel α α (-c) 1 (t - s)) =
          (Real.mittagLefflerOne α (-c * (t - T₁) ^ α) -
            Real.mittagLefflerOne α (-c * t ^ α)) / c := by
        have hi1 : IntervalIntegrable (fun s ↦ Real.prabhakarKernel α α (-c) 1 (t - s))
            volume 0 T₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁_nn).mpr
          ((hint_1 t ht_nn).mono_set (Ioo_subset_Ioo_right hT₁_le_t))
        have hi2 : IntervalIntegrable (fun s ↦ Real.prabhakarKernel α α (-c) 1 (t - s))
            volume T₁ t := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁_le_t).mpr
          ((hint_1 t ht_nn).mono_set (Ioo_subset_Ioo_left hT₁_nn))
        have hsum := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        rw [intervalIntegral.integral_of_le hT₁_nn, intervalIntegral.integral_of_le hT₁_le_t,
          intervalIntegral.integral_of_le ht_nn, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hsum
        rw [show (∫ s in Ioo (0 : ℝ) T₁, Real.prabhakarKernel α α (-c) 1 (t - s)) =
            (∫ s in Ioo (0 : ℝ) t, Real.prabhakarKernel α α (-c) 1 (t - s)) -
            (∫ s in Ioo T₁ t, Real.prabhakarKernel α α (-c) 1 (t - s)) by linarith,
          hshift, integral_prabhakarKernel_self_eq hα0 hc ht_nn,
          integral_prabhakarKernel_self_eq hα0 hc (sub_nonneg.mpr hT₁_le_t)]
        ring
      have hml_t_pos : 0 < Real.mittagLefflerOne α (-c * t ^ α) := by
        rw [Real.mittagLefflerOne_def, show -c * t ^ α = -(c * t ^ α) by ring]
        exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 (mul_nonneg hc.le (Real.rpow_nonneg ht_nn _))
      have hint_le_div :
          (∫ s in Ioo (0 : ℝ) T₁, Real.prabhakarKernel α α (-c) 1 (t - s)) ≤
            (c * ε / (4 * (M + 1))) / c := by
        rw [hsub_1]
        exact div_le_div_of_nonneg_right (by linarith) hc.le
      calc (∫ s in Ioo (0 : ℝ) T₁, Real.prabhakarKernel α α (-c) 1 (t - s) * g s)
          ≤ M * ∫ s in Ioo (0 : ℝ) T₁, Real.prabhakarKernel α α (-c) 1 (t - s) := hle_M
        _ ≤ M * ((c * ε / (4 * (M + 1))) / c) := mul_le_mul_of_nonneg_left hint_le_div hM_nn
        _ ≤ (M + 1) * ((c * ε / (4 * (M + 1))) / c) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 4 := by field_simp [hc.ne', (show M + 1 ≠ 0 by linarith)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpr_nn, hsplit_g]
    linarith
  refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero, add_zero] using
    ((tendsto_mittagLefflerOne_neg_atTop_zero hα0 hα1 hc).const_mul (u 0)).add hpr_tend)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hu_nn t ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using
      volterra_le_mittagLefflerOne_add_prabhakar hα0 hα1 hc.le hu_cont hh_cont hg_cont hvol hle t ht

end

end Papers.arxiv_2004_12308

end
