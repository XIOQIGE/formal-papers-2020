module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_12452.VariationalExistence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Half-Line Monotonicity, Tail Integral Formula, Asymptotic Limit, and Odd Extension

Global `|W(x)| < 1` a priori bounds on `[0, ∞)` via Gronwall ODE comparison, strict positivity
of `W'(x)` (including `W'(0) > 0`), strict monotonicity, the tail-integral identity `(5.11)`,
asymptotic limit `L = 1` `(5.12)–(5.13)`, fifth-order origin expansion `(5.19)` via smooth
bootstrapping, half-line minimizer existence, global `C²` odd extension `IsExtStaticSol`, and an
explicit verification of the finite asymptotic derivative limit `(5.13)` under standard Lean axioms.

## Main declarations
`IsHalfLineStaticSol.neg`, `IsHalfLineStaticSol.abs_lt_one`,
`IsHalfLineStaticSol.eq_zero_of_eq_zero_of_derivWithin_eq_zero`,
`IsHalfLineStaticSol.antitoneOn_derivWithin_div_extC_sq`, `IsHalfLineStaticSol.derivWithin_pos`,
`IsHalfLineStaticSol.deriv_pos`, `IsHalfLineStaticSol.strictMonoOn`,
`IsHalfLineStaticSol.tendsto_deriv_div_extC_sq_atTop`,
`IsHalfLineStaticSol.integrableOn_potential_div_extC_sq`,
`IsHalfLineStaticSol.derivWithin_div_extC_sq_eq_integral`,
`IsHalfLineStaticSol.deriv_div_extC_sq_eq_integral`, `extC_sq_mul_setIntegral_Ioi_inv_extC_sq`,
`IsHalfLineStaticSol.tendsto_atTop_one`, `IsHalfLineStaticSol.derivWithin_le_two`,
`IsHalfLineStaticSol.deriv_le_two`, `exists_halfLine_minimizer`,
`IsHalfLineStaticSol.isExtStaticSol_oddExtend`, `IsHalfLineStaticSol.contDiff_oddExtend_top`,
`IsHalfLineStaticSol.asymptotic_fifth_order_zero`, `tendsto_deriv_of_tail_eq`,
`line516_tail_limit_witness`.

## Source correspondence
`black-hole-ym.tex` (`arXiv:2012.12452v2`): Section 5, Eqs. `(5.7)`, `(5.11)–(5.13)`, and `(5.19)`.
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter Asymptotics
open scoped Topology

/-! ### 1. Half-Line Static Solution API, A Priori Bounds, and Gronwall Exclusion -/
section HalfLineBounds

private theorem continuous_extC : Continuous extC := (contDiff_extC (n := 0)).continuous

private theorem tanh_half_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh (x / 2) :=
  Real.tanh_eq_sinh_div_cosh _ ▸
    div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le

private theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 :=
  (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le

private theorem hls_c2 {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) : ContDiffOn ℝ 2 W (Ici 0) :=
  (isHalfLineStaticSol_iff.mp hW).1

private theorem hls_zero {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) : W 0 = 0 :=
  (isHalfLineStaticSol_iff.mp hW).2.1

private theorem hls_ode {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) :
    ∀ x ∈ Ici (0 : ℝ),
      derivWithin (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2) (Ici 0) x +
        (1 - W x ^ 2) * W x / extC x ^ 2 = 0 :=
  (isHalfLineStaticSol_iff.mp hW).2.2

private theorem differentiableAt_deriv_of_c2 {W : ℝ → ℝ} {x : ℝ}
    (hW : ContDiffAt ℝ 2 W x) : DifferentiableAt ℝ (deriv W) x :=
  (hW.derivWithin (m := 1) (by norm_num)).differentiableAt (by decide)

private theorem tendsto_atTop_sSup_of_monotoneOn {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Ici 0)) (hbdd : BddAbove (f '' Ici 0)) :
    Tendsto f atTop (𝓝 (sSup (f '' Ici 0))) := by
  let g : Ici (0 : ℝ) → ℝ := fun x ↦ f x.1
  have hg_mono : Monotone g := fun a b hab ↦ hmono a.2 b.2 hab
  have hg_bdd : BddAbove (Set.range g) := by
    rwa [show Set.range g = f '' Ici 0 by ext y; simp [g]]
  have hlim := tendsto_atTop_ciSup hg_mono hg_bdd
  have hsup : ⨆ x : Ici (0 : ℝ), g x = sSup (f '' Ici 0) := by
    change sSup (Set.range g) = _; congr 1; ext y; simp [g]
  rw [hsup] at hlim
  have hφ : Tendsto (fun x : ℝ ↦ (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ))) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨max (b : ℝ) 0, fun x hx ↦ (le_max_left (b : ℝ) 0).trans (hx.trans (le_max_left x 0))⟩
  exact (hlim.comp hφ).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ congrArg f (max_eq_left hx))

private theorem tendsto_atTop_sInf_of_antitoneOn {f : ℝ → ℝ}
    (hanti : AntitoneOn f (Ici 0)) (hbdd : BddBelow (f '' Ici 0)) :
    Tendsto f atTop (𝓝 (sInf (f '' Ici 0))) := by
  let g : Ici (0 : ℝ) → ℝ := fun x ↦ f x.1
  have hg_anti : Antitone g := fun a b hab ↦ hanti a.2 b.2 hab
  have hg_bdd : BddBelow (Set.range g) := by
    rwa [show Set.range g = f '' Ici 0 by ext y; simp [g]]
  have hlim := tendsto_atTop_ciInf hg_anti hg_bdd
  have hinf : ⨅ x : Ici (0 : ℝ), g x = sInf (f '' Ici 0) := by
    change sInf (Set.range g) = _; congr 1; ext y; simp [g]
  rw [hinf] at hlim
  have hφ : Tendsto (fun x : ℝ ↦ (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ))) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨max (b : ℝ) 0, fun x hx ↦ (le_max_left (b : ℝ) 0).trans (hx.trans (le_max_left x 0))⟩
  exact (hlim.comp hφ).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ congrArg f (max_eq_left hx))

private theorem hasDerivAt_extC_sq (x : ℝ) :
    HasDerivAt (fun y ↦ extC y ^ 2) (extC x * Real.sinh (x / 2)) x :=
  ((hasDerivAt_extC x).fun_pow 2).congr_deriv (by ring)

/-- Negation symmetry: if `W` is a half-line static solution, so is `-W`. -/
theorem IsHalfLineStaticSol.neg {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) :
    IsHalfLineStaticSol (-W) := by
  rcases isHalfLineStaticSol_iff.mp hW with ⟨hWc, h0, hode⟩
  refine isHalfLineStaticSol_iff.mpr ⟨hWc.neg, by simp [h0], fun x hx ↦ ?_⟩
  have hdiff : DifferentiableOn ℝ W (Ici 0) := hWc.differentiableOn (by decide)
  have hd1 : EqOn (fun y ↦ derivWithin (-W) (Ici 0) y / extC y ^ 2)
      (fun y ↦ -(derivWithin W (Ici 0) y / extC y ^ 2)) (Ici 0) := fun y hy ↦ by
    dsimp only
    rw [show derivWithin (-W) (Ici 0) y = -derivWithin W (Ici 0) y from
      ((hasDerivWithinAt_derivWithin_iff.mpr (hdiff y hy)).neg.derivWithin
        (uniqueDiffOn_Ici 0 y hy))]
    ring
  have hdiff_q : DifferentiableWithinAt ℝ (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2)
      (Ici 0) x := by
    have hW1 : ContDiffOn ℝ 1 (derivWithin W (Ici 0)) (Ici 0) :=
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0) (n := (1 : ℕ))).mp hWc).2.2
    exact (hW1.differentiableOn (by decide) x hx).div
      (((contDiff_extC (n := 1)).pow 2).differentiable (by decide) x).differentiableWithinAt
      (pow_ne_zero 2 (extC_pos x).ne')
  have hd2 : derivWithin (fun y ↦ -(derivWithin W (Ici 0) y / extC y ^ 2)) (Ici 0) x =
      -derivWithin (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2) (Ici 0) x :=
    (hasDerivWithinAt_derivWithin_iff.mpr hdiff_q).neg.derivWithin (uniqueDiffOn_Ici 0 x hx)
  rw [derivWithin_congr hd1 (hd1 hx), hd2]
  have heq := hode x hx; dsimp only [Pi.neg_apply]; rw [neg_sq]
  linear_combination -heq

private theorem isHalfLineStaticSol_contDiffOn_derivWithin {W : ℝ → ℝ}
    (hW : IsHalfLineStaticSol W) : ContDiffOn ℝ 1 (derivWithin W (Ici 0)) (Ici 0) :=
  ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0) (n := (1 : ℕ))).mp (hls_c2 hW)).2.2

private theorem isHalfLineStaticSol_derivWithin_zero_sq {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) :
    derivWithin (derivWithin W (Ici 0)) (Ici 0) 0 = 0 := by
  have hW1 := isHalfLineStaticSol_contDiffOn_derivWithin hW
  have hq_diff : DifferentiableWithinAt ℝ (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2)
      (Ici 0) 0 :=
    (hW1.differentiableOn (by decide) 0 le_rfl).div
      (((contDiff_extC (n := 1)).pow 2).differentiable (by decide) 0).differentiableWithinAt
      (pow_ne_zero 2 (extC_pos 0).ne')
  have hq_deriv : derivWithin (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2) (Ici 0) 0 = 0 := by
    have h0 := hls_ode hW 0 le_rfl; rw [hls_zero hW] at h0; simpa using h0
  have hq_hd : HasDerivWithinAt (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_derivWithin_iff.mpr hq_diff).congr_deriv hq_deriv
  have hC_hd : HasDerivWithinAt (fun y ↦ extC y ^ 2) 0 (Ici 0) 0 := by
    simpa using (hasDerivAt_extC_sq 0).hasDerivWithinAt
  have heq : derivWithin W (Ici 0) =
      fun y ↦ (derivWithin W (Ici 0) y / extC y ^ 2) * extC y ^ 2 := funext fun y ↦ by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 (extC_pos y).ne')]
  rw [heq]
  simpa using (hq_hd.fun_mul hC_hd).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)

private theorem isHalfLineStaticSol_nondiv_Ici {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    {x : ℝ} (hx : x ∈ Ici (0 : ℝ)) :
    derivWithin (derivWithin W (Ici 0)) (Ici 0) x -
      Real.tanh (x / 2) * derivWithin W (Ici 0) x + W x * (1 - W x ^ 2) = 0 := by
  rcases eq_or_lt_of_le (hx : 0 ≤ x) with rfl | hx_pos
  · rw [isHalfLineStaticSol_derivWithin_zero_sq hW, hls_zero hW]; simp
  · have hnhds : Ici (0 : ℝ) ∈ 𝓝 x := Ici_mem_nhds hx_pos
    have hev : derivWithin W (Ici 0) =ᶠ[𝓝 x] deriv W :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx_pos) fun y hy ↦
        derivWithin_of_mem_nhds (Ici_mem_nhds hy)
    rw [derivWithin_of_mem_nhds hnhds, hev.deriv_eq, hev.eq_of_nhds]
    exact (hW.eq_on_Ioi hx_pos).2

private noncomputable def halfLineMech (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin W (Ici 0) x ^ 2 / 2 - (1 - W x ^ 2) ^ 2 / 4

private theorem monotoneOn_halfLineMech {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) :
    MonotoneOn (halfLineMech W) (Ici 0) := by
  have hWdiff : DifferentiableOn ℝ W (Ici 0) := (hls_c2 hW).differentiableOn (by decide)
  have hW1 := isHalfLineStaticSol_contDiffOn_derivWithin hW
  have hDdiff : DifferentiableOn ℝ (derivWithin W (Ici 0)) (Ici 0) :=
    hW1.differentiableOn (by decide)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (((hW1.continuousOn.pow 2).div_const 2).sub
      (((continuousOn_const.sub ((hls_c2 hW).continuousOn.pow 2)).pow 2).div_const 4))
    (fun x hx ↦
      ((((hDdiff x (interior_subset hx)).fun_pow 2).div_const 2).fun_sub
        ((((differentiableWithinAt_const 1).fun_sub
          ((hWdiff x (interior_subset hx)).fun_pow 2)).fun_pow 2).div_const 4)).mono
        interior_subset)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hnhds : Ici (0 : ℝ) ∈ 𝓝 x := Ici_mem_nhds hx
  have hev : halfLineMech W =ᶠ[𝓝 x] fun y ↦ deriv W y ^ 2 / 2 - (1 - W y ^ 2) ^ 2 / 4 :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
      dsimp [halfLineMech]; rw [derivWithin_of_mem_nhds (Ici_mem_nhds hy)]
  have hW2 : ContDiffAt ℝ 2 W x := (hls_c2 hW).contDiffAt hnhds
  have hd : HasDerivAt (fun y ↦ deriv W y ^ 2 / 2 - (1 - W y ^ 2) ^ 2 / 4)
      (Real.tanh (x / 2) * deriv W x ^ 2) x := by
    have hdD : HasDerivAt (deriv W) (deriv (deriv W) x) x :=
      (differentiableAt_deriv_of_c2 hW2).hasDerivAt
    refine ((hdD.fun_pow 2).div_const 2).fun_sub
      ((((hasDerivAt_const x (1 : ℝ)).fun_sub
        ((hW2.differentiableAt (by decide)).hasDerivAt.fun_pow 2)).fun_pow 2).div_const
        4) |>.congr_deriv ?_
    have : deriv (deriv W) x = Real.tanh (x / 2) * deriv W x - W x * (1 - W x ^ 2) := by
      linarith [(hW.eq_on_Ioi hx).2]
    rw [this]; ring
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  exact mul_nonneg (tanh_half_nonneg hx.le) (sq_nonneg _)

private theorem exists_lt_of_hasDerivAt_pos' {f : ℝ → ℝ} {a t f' : ℝ}
    (hat : a < t) (hf : HasDerivAt f f' t) (hf' : 0 < f') : ∃ y ∈ Ioo a t, f y < f t := by
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := (((hf.tendsto_slope_zero_left.eventually
    (Ioi_mem_nhds hf')).and (nhdsWithin_le_nhds (Ioi_mem_nhds (sub_neg.mpr hat)))).and
    self_mem_nhdsWithin).exists
  rw [smul_eq_mul] at hs1
  refine ⟨t + s, ⟨by linarith [mem_Ioi.mp hs2], by linarith [mem_Iio.mp hs0]⟩, by_contra fun hle ↦
    absurd hs1 (mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr (mem_Iio.mp hs0)).le
      (by linarith)).not_gt⟩

private theorem false_of_isHalfLineStaticSol_gt_one {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hW₀ : 1 < W x₀) (hd₀ : 0 ≤ derivWithin W (Ici 0) x₀) : False := by
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀ fun h ↦ by linarith [h ▸ hls_zero hW]
  have hd₀' : 0 ≤ deriv W x₀ := by rwa [← derivWithin_of_mem_nhds (Ici_mem_nhds hx₀_pos)]
  have hW_sub : ∀ {y : ℝ}, x₀ ≤ y → Ici 0 ∈ 𝓝 y := fun hy ↦ Ici_mem_nhds (hx₀_pos.trans_le hy)
  have hW2 : ∀ {y : ℝ}, x₀ ≤ y → ContDiffAt ℝ 2 W y := fun hy ↦ (hls_c2 hW).contDiffAt (hW_sub hy)
  have hW_cont : ContinuousOn W (Ici x₀) := (hls_c2 hW).continuousOn.mono (Ici_subset_Ici.mpr hx₀)
  have hD_cont : ContinuousOn (deriv W) (Ici x₀) := fun y hy ↦ by
    have hev : derivWithin W (Ici 0) =ᶠ[𝓝 y] deriv W :=
      Filter.eventually_of_mem (Ioi_mem_nhds (hx₀_pos.trans_le hy)) fun z hz ↦
        derivWithin_of_mem_nhds (Ici_mem_nhds hz)
    have hcont : ContinuousWithinAt (derivWithin W (Ici 0)) (Ici x₀) y :=
      ((isHalfLineStaticSol_contDiffOn_derivWithin hW).continuousOn y
        (hx₀.trans hy)).mono (Ici_subset_Ici.mpr hx₀)
    exact hcont.congr_of_eventuallyEq (nhdsWithin_le_nhds hev.symm)
      (derivWithin_of_mem_nhds (hW_sub hy)).symm
  obtain ⟨a, ha_ge, hWa, hda⟩ : ∃ a ≥ x₀, 1 < W a ∧ 0 < deriv W a := by
    rcases lt_or_eq_of_le hd₀' with hd_pos | hd_zero
    · exact ⟨x₀, le_rfl, hW₀, hd_pos⟩
    · have hdd₀ : 0 < deriv (deriv W) x₀ := by
        have hode := (hW.eq_on_Ioi hx₀_pos).2
        have : W x₀ * (1 - W x₀ ^ 2) < 0 := by nlinarith
        rw [← hd_zero, mul_zero, sub_zero] at hode; linarith
      have hc_add : ContinuousAt (fun s ↦ W (x₀ + s)) 0 :=
        (hW2 le_rfl).continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero x₀)
      have hW_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 < W (x₀ + s) :=
        nhdsWithin_le_nhds
          (hc_add.eventually (by dsimp only; rw [add_zero]; exact Ioi_mem_nhds hW₀))
      have hD_ev :=
        ((differentiableAt_deriv_of_c2 (hW2 le_rfl)).hasDerivAt.tendsto_slope_zero_right).eventually
          (Ioi_mem_nhds hdd₀)
      obtain ⟨s, hsW, hsD, hs⟩ := (hW_ev.and (hD_ev.and self_mem_nhdsWithin)).exists
      rw [smul_eq_mul, ← hd_zero, sub_zero, mul_pos_iff_of_pos_left (inv_pos.mpr hs)] at hsD
      exact ⟨x₀ + s, by linarith, hsW, hsD⟩
  let B : Set ℝ := {x ∈ Ici a | W x ≤ 1 ∨ deriv W x ≤ 0}
  have hB_empty : B = ∅ := by
    by_contra hne; obtain ⟨xb, hxb⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hW_c : ContinuousOn W (Ici a) := hW_cont.mono (Ici_subset_Ici.mpr ha_ge)
    have hD_c : ContinuousOn (deriv W) (Ici a) := hD_cont.mono (Ici_subset_Ici.mpr ha_ge)
    have hB_cl : IsClosed B := by
      have : B = (Ici a ∩ W ⁻¹' Iic 1) ∪ (Ici a ∩ deriv W ⁻¹' Iic 0) := by
        ext; simp [B]
      rw [this]
      exact (hW_c.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).union
        (hD_c.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
    have ht_mem : sInf B ∈ B := hB_cl.csInf_mem ⟨xb, hxb⟩ ⟨a, fun _ hy ↦ hy.1⟩
    set t := sInf B
    have hat : a < t := lt_of_le_of_ne ht_mem.1 fun heq ↦
      ht_mem.2.elim (fun h ↦ by linarith [heq ▸ hWa]) (fun h ↦ by linarith [heq ▸ hda])
    have hIco : ∀ y ∈ Ico a t, 1 < W y ∧ 0 < deriv W y := fun y hy ↦ by_contra fun hbad ↦ by
      rw [not_and_or, not_lt, not_lt] at hbad
      exact (not_le.mpr hy.2) (csInf_le ⟨a, fun _ hy' ↦ hy'.1⟩ ⟨hy.1, hbad⟩)
    have hat' : x₀ ≤ t := ha_ge.trans ht_mem.1
    have hWt : 1 < W t := lt_of_lt_of_le hWa ((monotoneOn_of_deriv_nonneg (convex_Icc a t)
      (hW_c.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr le_rfl)))
      (fun x hx ↦ ((hW2 (ha_ge.trans (interior_subset hx).1)).differentiableAt
        (by decide)).differentiableWithinAt)
      fun x hx ↦ by rw [interior_Icc] at hx; exact (hIco x ⟨hx.1.le, hx.2⟩).2.le)
      ⟨le_rfl, hat.le⟩ ⟨hat.le, le_rfl⟩ hat.le)
    have hDt : deriv W t = 0 := ht_mem.2.elim (fun h ↦ absurd h hWt.not_ge) fun h ↦ le_antisymm h
      (ge_of_tendsto (((hD_c t ht_mem.1).tendsto).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT hat) Ico_subset_Ici_self)))
        (Filter.eventually_of_mem (Ico_mem_nhdsLT hat) fun y hy ↦ (hIco y hy).2.le))
    have hddt : 0 < deriv (deriv W) t := by
      have := (hW.eq_on_Ioi (hx₀_pos.trans_le hat')).2
      have : W t * (1 - W t ^ 2) < 0 := by nlinarith
      rw [hDt, mul_zero, sub_zero] at *; linarith
    obtain ⟨y, hy, hDy⟩ := exists_lt_of_hasDerivAt_pos' hat
      (differentiableAt_deriv_of_c2 (hW2 hat')).hasDerivAt hddt
    linarith [(hIco y ⟨hy.1.le, hy.2⟩).2]
  have hall : ∀ x ≥ a, 1 < W x ∧ 0 < deriv W x := fun x hx ↦ by_contra fun hbad ↦ by
    rw [not_and_or, not_lt, not_lt] at hbad
    exact absurd (show x ∈ B from ⟨hx, hbad⟩) (by rw [hB_empty]; exact notMem_empty x)
  have hD_mono : MonotoneOn (deriv W) (Ici a) := monotoneOn_of_deriv_nonneg (convex_Ici a)
    (hD_cont.mono (Ici_subset_Ici.mpr ha_ge))
    (fun x hx ↦ (differentiableAt_deriv_of_c2
      (hW2 (ha_ge.trans (interior_subset hx)))).differentiableWithinAt)
    fun x hx ↦ by
      have hx' := mem_Ici.mp (interior_subset hx)
      have hx0' : 0 < x := hx₀_pos.trans_le (ha_ge.trans hx')
      have : W x * (1 - W x ^ 2) < 0 := by have := (hall x hx').1; nlinarith
      have := mul_nonneg (tanh_half_nonneg hx0'.le) (hall x hx').2.le
      linarith [(hW.eq_on_Ioi hx0').2]
  let K : ℝ := 4 + 4 * |halfLineMech W a|; let x₁ : ℝ := a + K / deriv W a
  have hK : 0 < K := by dsimp [K]; positivity
  have hax₁ : a < x₁ := by dsimp [x₁]; linarith [div_pos hK hda]
  have hWx_ge : ∀ x ≥ x₁, K ≤ W x := fun x hx ↦ by
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope W (deriv W) (hax₁.trans_le hx)
      (hW_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha_ge)))
      fun y hy ↦ ((hW2 (ha_ge.trans hy.1.le)).differentiableAt (by decide)).hasDerivAt
    have hDξ := hD_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hξ.1.le) hξ.1.le
    rw [eq_div_iff (sub_pos.mpr (hax₁.trans_le hx)).ne'] at hs
    have hmul := mul_le_mul_of_nonneg_left
      (by dsimp [x₁] at hx; linarith : K / deriv W a ≤ x - a) hda.le
    rw [mul_div_cancel₀ _ hda.ne'] at hmul; nlinarith
  have hDx_blow : ∀ x ≥ x₁, W x ^ 2 / 2 ≤ deriv W x := fun x hx ↦ by
    have hWx := hWx_ge x hx; dsimp [K] at hWx
    have ha0 : 0 ≤ a := hx₀.trans ha_ge
    have hm := monotoneOn_halfLineMech hW (mem_Ici.mpr ha0)
      (mem_Ici.mpr (ha0.trans (hax₁.le.trans hx))) (hax₁.le.trans hx)
    have hme : -(W x / 4) ≤ halfLineMech W a := by
      linarith [abs_nonneg (halfLineMech W a), neg_abs_le (halfLineMech W a)]
    dsimp [halfLineMech] at hm hme
    rw [derivWithin_of_mem_nhds
      (Ici_mem_nhds (hx₀_pos.trans_le (ha_ge.trans (hax₁.le.trans hx))))] at hm
    have habs := sq_le_sq.mp (by
      nlinarith [abs_nonneg (halfLineMech W a), sq_nonneg (W x - 1), mul_nonneg (by
        nlinarith [abs_nonneg (halfLineMech W a)] : 0 ≤ W x ^ 2 - 5) (sq_nonneg (W x))] :
      (W x ^ 2 / 2) ^ 2 ≤ deriv W x ^ 2)
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (hall x (hax₁.le.trans hx)).2.le] at habs
  let x₂ : ℝ := x₁ + 2 / W x₁ + 1
  have hWx₁_pos : 0 < W x₁ := hK.trans_le (hWx_ge x₁ le_rfl)
  have hx₁₂ : x₁ < x₂ := by dsimp [x₂]; linarith [div_pos two_pos hWx₁_pos]
  have hg_diff : ∀ x ∈ Icc x₁ x₂, HasDerivAt (fun y ↦ -(W y)⁻¹) (deriv W x / W x ^ 2) x :=
    fun x hx ↦ (((hW2 (ha_ge.trans (hax₁.le.trans hx.1))).differentiableAt
      (by decide)).hasDerivAt.inv
      (zero_lt_one.trans (hall x (hax₁.le.trans hx.1)).1).ne').neg.congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y ↦ -(W y)⁻¹)
    (fun x ↦ deriv W x / W x ^ 2) hx₁₂ (fun x hx ↦ (hg_diff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hg_diff x (Ioo_subset_Icc_self hx))
  have hhalf : 1 / 2 ≤ deriv W ξ / W ξ ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos (by linarith [(hall ξ (hax₁.le.trans hξ.1.le)).1]))).mpr
      (by linarith [hDx_blow ξ hξ.1.le])
  rw [eq_div_iff (sub_pos.mpr hx₁₂).ne'] at hslope
  have hdx : (W x₁)⁻¹ < 1 / 2 * (x₂ - x₁) := by dsimp [x₂]; field_simp [hWx₁_pos.ne']; linarith
  nlinarith [inv_pos.mpr (by linarith [(hall x₂ (hax₁.le.trans hx₁₂.le)).1] : 0 < W x₂),
    sub_pos.mpr hx₁₂]

private theorem isHalfLineStaticSol_le_one {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    {x : ℝ} (hx : 0 ≤ x) : W x ≤ 1 := by
  by_contra hgt; rw [not_le] at hgt
  have hx_pos : 0 < x := lt_of_le_of_ne hx fun h ↦ by linarith [h ▸ hls_zero hW]
  obtain ⟨m, hm_mem, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hx⟩
    ((hls_c2 hW).continuousOn.mono Icc_subset_Ici_self)
  have hWm : 1 < W m := hgt.trans_le (hm_max ⟨hx, le_rfl⟩)
  have hm_pos : 0 < m := lt_of_le_of_ne hm_mem.1 fun h ↦ by linarith [h ▸ hls_zero hW]
  have hm_d := (((hls_c2 hW).contDiffAt (Ici_mem_nhds hm_pos)).differentiableAt
    (by decide)).hasDerivAt
  rcases eq_or_lt_of_le hm_mem.2 with rfl | hm_lt
  · refine (le_or_gt 0 (derivWithin W (Ici 0) m)).elim
      (false_of_isHalfLineStaticSol_gt_one hW hm_mem.1 hWm) fun hd ↦ ?_
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hm_pos)] at hd
    obtain ⟨z, hz, hVz⟩ := exists_lt_of_hasDerivAt_pos' hm_pos hm_d.neg (by linarith)
    exact absurd (hm_max ⟨hz.1.le, hz.2.le⟩)
      (neg_lt_neg_iff.mp (by simpa [Pi.neg_apply] using hVz)).not_ge
  · exact false_of_isHalfLineStaticSol_gt_one hW hm_mem.1 hWm
      (by rw [derivWithin_of_mem_nhds (Ici_mem_nhds hm_pos)]
          exact (hm_max.isLocalMax (Icc_mem_nhds hm_pos hm_lt)).deriv_eq_zero.ge)

private theorem isHalfLineStaticSol_abs_le_one {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    {x : ℝ} (hx : 0 ≤ x) : |W x| ≤ 1 :=
  abs_le.mpr ⟨by
    have hneg : (-W) x ≤ 1 := isHalfLineStaticSol_le_one hW.neg hx
    dsimp only [Pi.neg_apply] at hneg; linarith,
    isHalfLineStaticSol_le_one hW hx⟩

/-- Vanishing of a half-line static solution `W` on `[0, ∞)` whenever `W x₀ = 0` and
`derivWithin W (Ici 0) x₀ = 0` at some `x₀ ≥ 0` (by backward/forward Gronwall uniqueness). -/
theorem IsHalfLineStaticSol.eq_zero_of_eq_zero_of_derivWithin_eq_zero {W : ℝ → ℝ}
    (hW : IsHalfLineStaticSol W) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hW0 : W x₀ = 0)
    (hd0 : derivWithin W (Ici 0) x₀ = 0) : ∀ x ∈ Ici (0 : ℝ), W x = 0 := by
  have hWdiff : DifferentiableOn ℝ W (Ici 0) := (hls_c2 hW).differentiableOn (by decide)
  have hW1 := isHalfLineStaticSol_contDiffOn_derivWithin hW
  have hDdiff : DifferentiableOn ℝ (derivWithin W (Ici 0)) (Ici 0) :=
    hW1.differentiableOn (by decide)
  have hback : ∀ x ∈ Icc 0 x₀, W x = 0 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos
    · have : x = 0 := le_antisymm hx.2 hx.1; simpa [this] using hW0
    · let g : ℝ → ℝ × ℝ := fun t ↦ (W (x₀ - t), derivWithin W (Ici 0) (x₀ - t))
      let g' : ℝ → ℝ × ℝ := fun t ↦
        (-derivWithin W (Ici 0) (x₀ - t), -derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ - t))
      have hcont : ContinuousOn g (Icc 0 x₀) :=
        (((hls_c2 hW).continuousOn.comp (continuous_sub_left x₀).continuousOn
          fun t ht ↦ mem_Ici.mpr (by linarith [ht.2])).prodMk
          (hW1.continuousOn.comp (continuous_sub_left x₀).continuousOn
            fun t ht ↦ mem_Ici.mpr (by linarith [ht.2])))
      have hderiv : ∀ t ∈ Ico 0 x₀, HasDerivWithinAt g (g' t) (Ici t) t := fun t ht ↦ by
        have hsub : 0 < x₀ - t := sub_pos.mpr ht.2
        have hnhds : Ici (0 : ℝ) ∈ 𝓝 (x₀ - t) := Ici_mem_nhds hsub
        have h1 : HasDerivAt (fun s ↦ W (x₀ - s)) (-derivWithin W (Ici 0) (x₀ - t)) t := by
          have hw := (((hWdiff _ hsub.le).differentiableAt hnhds).hasDerivAt).comp t
            ((hasDerivAt_const t x₀).fun_sub (hasDerivAt_id' t))
          have hw' : HasDerivAt _ (-derivWithin W (Ici 0) (x₀ - t)) t :=
            hw.congr_deriv (by rw [derivWithin_of_mem_nhds hnhds]; ring)
          convert hw'; rfl
        have h2 : HasDerivAt (fun s ↦ derivWithin W (Ici 0) (x₀ - s))
            (-derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ - t)) t := by
          have hd := (((hDdiff _ hsub.le).differentiableAt hnhds).hasDerivAt).comp t
            ((hasDerivAt_const t x₀).fun_sub (hasDerivAt_id' t))
          have hd' : HasDerivAt _ (-derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ - t)) t :=
            hd.congr_deriv (by rw [derivWithin_of_mem_nhds hnhds]; ring)
          convert hd'; rfl
        exact HasDerivAt.hasDerivWithinAt (h1.prodMk h2)
      have hbd : ∀ t ∈ Ico 0 x₀, ‖g' t‖ ≤ (2 : ℝ) * ‖g t‖ := fun t ht ↦ by
        have hsub : 0 ≤ x₀ - t := by linarith [ht.2]
        have hode := isHalfLineStaticSol_nondiv_Ici hW hsub
        have hW2 : |1 - W (x₀ - t) ^ 2| ≤ 1 := by
          have habs := sq_abs (W (x₀ - t)) ▸ pow_le_pow_left₀ (abs_nonneg _)
            (isHalfLineStaticSol_abs_le_one hW hsub) 2
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (W (x₀ - t))]
        have hdd : |derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ - t)| ≤
            |derivWithin W (Ici 0) (x₀ - t)| + |W (x₀ - t)| := by
          have h1 : derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ - t) =
              Real.tanh ((x₀ - t) / 2) * derivWithin W (Ici 0) (x₀ - t) -
                W (x₀ - t) * (1 - W (x₀ - t) ^ 2) := by linarith
          rw [h1]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_tanh_le_one _)
          · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hW2
        rw [Prod.norm_def, Prod.norm_def]; dsimp [g, g']
        simp only [abs_neg]
        have hm1 := le_max_left |W (x₀ - t)| |derivWithin W (Ici 0) (x₀ - t)|
        have hm2 := le_max_right |W (x₀ - t)| |derivWithin W (Ici 0) (x₀ - t)|
        exact max_le (by linarith [abs_nonneg (derivWithin W (Ici 0) (x₀ - t))]) (by linarith)
      have hg0 : g 0 = 0 := by simp [g, hW0, hd0]
      have hres := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hcont hderiv hg0 hbd
        (x₀ - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1 := congrArg Prod.fst hres
      simpa [g, sub_sub_cancel] using h1
  intro x hx
  rcases le_total x x₀ with hxx₀ | hx₀x
  · exact hback x ⟨hx, hxx₀⟩
  · let L := x - x₀
    let g : ℝ → ℝ × ℝ := fun t ↦ (W (x₀ + t), derivWithin W (Ici 0) (x₀ + t))
    let g' : ℝ → ℝ × ℝ := fun t ↦
      (derivWithin W (Ici 0) (x₀ + t), derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ + t))
    have hcont : ContinuousOn g (Icc 0 L) :=
      (((hls_c2 hW).continuousOn.comp (continuous_const_add x₀).continuousOn
        fun t ht ↦ mem_Ici.mpr (by linarith [ht.1])).prodMk
        (hW1.continuousOn.comp (continuous_const_add x₀).continuousOn
          fun t ht ↦ mem_Ici.mpr (by linarith [ht.1])))
    have hderiv : ∀ t ∈ Ico 0 L, HasDerivWithinAt g (g' t) (Ici t) t := fun t ht ↦ by
      have hmap : MapsTo (fun s ↦ x₀ + s) (Ici t) (Ici 0) :=
        fun s hs ↦ mem_Ici.mpr (by linarith [ht.1, mem_Ici.mp hs])
      have hadd : HasDerivWithinAt (fun s ↦ x₀ + s) 1 (Ici t) t :=
        ((hasDerivAt_const t x₀).fun_add (hasDerivAt_id' t)).congr_deriv
          (by ring) |>.hasDerivWithinAt
      have h1 := ((hasDerivWithinAt_derivWithin_iff.mpr
        (hWdiff _ (mem_Ici.mpr (by linarith [ht.1])))).comp t hadd hmap).congr_deriv (by ring)
      have h2 := ((hasDerivWithinAt_derivWithin_iff.mpr
        (hDdiff _ (mem_Ici.mpr (by linarith [ht.1])))).comp t hadd hmap).congr_deriv (by ring)
      exact h1.prodMk h2
    have hbd : ∀ t ∈ Ico 0 L, ‖g' t‖ ≤ (2 : ℝ) * ‖g t‖ := fun t ht ↦ by
      have hsub : 0 ≤ x₀ + t := by linarith [ht.1]
      have hode := isHalfLineStaticSol_nondiv_Ici hW hsub
      have hW2 : |1 - W (x₀ + t) ^ 2| ≤ 1 := by
        have habs := sq_abs (W (x₀ + t)) ▸ pow_le_pow_left₀ (abs_nonneg _)
          (isHalfLineStaticSol_abs_le_one hW hsub) 2
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (W (x₀ + t))]
      have hdd : |derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ + t)| ≤
          |derivWithin W (Ici 0) (x₀ + t)| + |W (x₀ + t)| := by
        have h1 : derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ + t) =
            Real.tanh ((x₀ + t) / 2) * derivWithin W (Ici 0) (x₀ + t) -
              W (x₀ + t) * (1 - W (x₀ + t) ^ 2) := by linarith
        rw [h1]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_tanh_le_one _)
        · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hW2
      rw [Prod.norm_def, Prod.norm_def]; dsimp [g, g']
      have hm1 := le_max_left |W (x₀ + t)| |derivWithin W (Ici 0) (x₀ + t)|
      have hm2 := le_max_right |W (x₀ + t)| |derivWithin W (Ici 0) (x₀ + t)|
      exact max_le (by linarith [abs_nonneg (derivWithin W (Ici 0) (x₀ + t))]) (by linarith)
    have hg0 : g 0 = 0 := by simp [g, hW0, hd0]
    have hres := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hcont hderiv hg0 hbd L
      ⟨by linarith, le_rfl⟩
    have h1 := congrArg Prod.fst hres
    simpa [g, L] using h1

private theorem isHalfLineStaticSol_false_of_eq_one {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hW1 : W x₀ = 1) : False := by
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀ fun h ↦ by linarith [h ▸ hls_zero hW]
  have hmax : IsLocalMax W x₀ := by
    refine Filter.eventually_of_mem (Ici_mem_nhds hx₀_pos) fun y hy ↦ ?_
    rw [hW1]; exact isHalfLineStaticSol_le_one hW hy
  have hd0 : deriv W x₀ = 0 := hmax.deriv_eq_zero
  let g : ℝ → ℝ × ℝ := fun t ↦ (W (x₀ - t) - 1, derivWithin W (Ici 0) (x₀ - t))
  let g' : ℝ → ℝ × ℝ := fun t ↦
    (-derivWithin W (Ici 0) (x₀ - t), -derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ - t))
  have hWdiff : DifferentiableOn ℝ W (Ici 0) := (hls_c2 hW).differentiableOn (by decide)
  have hW1c := isHalfLineStaticSol_contDiffOn_derivWithin hW
  have hDdiff : DifferentiableOn ℝ (derivWithin W (Ici 0)) (Ici 0) :=
    hW1c.differentiableOn (by decide)
  have hcont : ContinuousOn g (Icc 0 x₀) :=
    ((((hls_c2 hW).continuousOn.comp (continuous_sub_left x₀).continuousOn
      fun t ht ↦ mem_Ici.mpr (by linarith [ht.2])).sub continuousOn_const).prodMk
      (hW1c.continuousOn.comp (continuous_sub_left x₀).continuousOn
        fun t ht ↦ mem_Ici.mpr (by linarith [ht.2])))
  have hderiv : ∀ t ∈ Ico 0 x₀, HasDerivWithinAt g (g' t) (Ici t) t := fun t ht ↦ by
    have hsub : 0 < x₀ - t := sub_pos.mpr ht.2
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 (x₀ - t) := Ici_mem_nhds hsub
    have h1 : HasDerivAt (fun s ↦ W (x₀ - s) - 1) (-derivWithin W (Ici 0) (x₀ - t)) t := by
      have hw := ((((hWdiff _ hsub.le).differentiableAt hnhds).hasDerivAt).comp t
        ((hasDerivAt_const t x₀).fun_sub (hasDerivAt_id' t))).sub_const 1
      have hw' : HasDerivAt _ (-derivWithin W (Ici 0) (x₀ - t)) t :=
        hw.congr_deriv (by rw [derivWithin_of_mem_nhds hnhds]; ring)
      convert hw'; rfl
    have h2 : HasDerivAt (fun s ↦ derivWithin W (Ici 0) (x₀ - s))
        (-derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ - t)) t := by
      have hd := (((hDdiff _ hsub.le).differentiableAt hnhds).hasDerivAt).comp t
        ((hasDerivAt_const t x₀).fun_sub (hasDerivAt_id' t))
      have hd' : HasDerivAt _ (-derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ - t)) t :=
        hd.congr_deriv (by rw [derivWithin_of_mem_nhds hnhds]; ring)
      convert hd'; rfl
    exact HasDerivAt.hasDerivWithinAt (h1.prodMk h2)
  have hbd : ∀ t ∈ Ico 0 x₀, ‖g' t‖ ≤ (3 : ℝ) * ‖g t‖ := fun t ht ↦ by
    have hsub : 0 ≤ x₀ - t := by linarith [ht.2]
    have hode := isHalfLineStaticSol_nondiv_Ici hW hsub
    have habsW := isHalfLineStaticSol_abs_le_one hW hsub
    have hfac : |W (x₀ - t) * (1 - W (x₀ - t) ^ 2)| ≤ 2 * |W (x₀ - t) - 1| := by
      rw [show W (x₀ - t) * (1 - W (x₀ - t) ^ 2) =
          -(W (x₀ - t) * (W (x₀ - t) + 1) * (W (x₀ - t) - 1)) by ring,
        abs_neg, abs_mul, abs_mul]
      have h1 : |W (x₀ - t) + 1| ≤ 2 :=
        (abs_add_le (W (x₀ - t)) 1).trans (by rw [abs_one]; linarith)
      have h2 : |W (x₀ - t)| * |W (x₀ - t) + 1| ≤ 2 :=
        (mul_le_mul habsW h1 (abs_nonneg _) zero_le_one).trans (by norm_num)
      nlinarith [abs_nonneg (W (x₀ - t) - 1)]
    have hdd : |derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ - t)| ≤
        |derivWithin W (Ici 0) (x₀ - t)| + 2 * |W (x₀ - t) - 1| := by
      have h1 : derivWithin (derivWithin W (Ici 0)) (Ici 0) (x₀ - t) =
          Real.tanh ((x₀ - t) / 2) * derivWithin W (Ici 0) (x₀ - t) -
            W (x₀ - t) * (1 - W (x₀ - t) ^ 2) := by linarith
      rw [h1]
      refine (abs_sub _ _).trans (add_le_add ?_ hfac)
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_tanh_le_one _)
    rw [Prod.norm_def, Prod.norm_def]; dsimp [g, g']
    simp only [abs_neg]
    have hm1 := le_max_left |W (x₀ - t) - 1| |derivWithin W (Ici 0) (x₀ - t)|
    have hm2 := le_max_right |W (x₀ - t) - 1| |derivWithin W (Ici 0) (x₀ - t)|
    exact max_le (by linarith [abs_nonneg (derivWithin W (Ici 0) (x₀ - t))]) (by linarith)
  have hg0 : g 0 = 0 := by
    simp [g, hW1, derivWithin_of_mem_nhds (Ici_mem_nhds hx₀_pos), hd0]
  have hres := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hcont hderiv hg0 hbd
    x₀ ⟨hx₀, le_rfl⟩
  have h0 := congrArg Prod.fst hres
  dsimp [g] at h0; rw [sub_self, hls_zero hW] at h0; norm_num at h0

/-- Strict unit bound `|W(x)| < 1` for all `x ≥ 0` on every half-line static solution `W`. -/
theorem IsHalfLineStaticSol.abs_lt_one {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) :
    ∀ x ∈ Ici (0 : ℝ), |W x| < 1 := fun x hx ↦ by
  refine abs_lt.mpr ⟨lt_of_le_of_ne ?_ ?_, lt_of_le_of_ne (isHalfLineStaticSol_le_one hW hx) ?_⟩
  · have hneg : (-W) x ≤ 1 := isHalfLineStaticSol_le_one hW.neg hx
    dsimp only [Pi.neg_apply] at hneg; linarith
  · intro heq; exact isHalfLineStaticSol_false_of_eq_one hW.neg hx (by
      dsimp only [Pi.neg_apply]; linarith)
  · intro heq; exact isHalfLineStaticSol_false_of_eq_one hW hx heq

end HalfLineBounds

/-! ### 2. Strict Monotonicity, Tail Integral `(5.11)`, and Asymptotic Limit `L = 1` -/
section HalfLineAsymptotics

/-- Antitonicity of `x ↦ W'(x) / C(x)²` on `[0, ∞)` for nonnegative half-line static solutions. -/
theorem IsHalfLineStaticSol.antitoneOn_derivWithin_div_extC_sq {W : ℝ → ℝ}
    (hW : IsHalfLineStaticSol W) (hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W x) :
    AntitoneOn (fun x ↦ derivWithin W (Ici 0) x / extC x ^ 2) (Ici 0) := by
  have hW1 := isHalfLineStaticSol_contDiffOn_derivWithin hW
  have hq_c : ContinuousOn (fun x ↦ derivWithin W (Ici 0) x / extC x ^ 2) (Ici 0) :=
    hW1.continuousOn.div (continuous_extC.continuousOn.pow 2)
      fun x _ ↦ pow_ne_zero 2 (extC_pos x).ne'
  have hq_diff : DifferentiableOn ℝ (fun x ↦ derivWithin W (Ici 0) x / extC x ^ 2) (Ici 0) :=
    (hW1.differentiableOn (by decide)).div
      (((contDiff_extC (n := 1)).pow 2).differentiable (by decide)).differentiableOn
      fun x _ ↦ pow_ne_zero 2 (extC_pos x).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hq_c (hq_diff.mono interior_subset) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hdiv : deriv (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2) x =
      -((1 - W x ^ 2) * W x / extC x ^ 2) := by
    have hev : (fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2) =ᶠ[𝓝 x]
        fun y ↦ deriv W y / extC y ^ 2 := Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
      dsimp only; rw [derivWithin_of_mem_nhds (Ici_mem_nhds hy)]
    rw [hev.deriv_eq]; linarith [(hW.eq_on_Ioi hx).1]
  rw [hdiv, neg_nonpos]
  have hWx := hW.abs_lt_one x hx.le
  have h1W : 0 ≤ 1 - W x ^ 2 := by nlinarith [abs_lt.mp hWx]
  exact div_nonneg (mul_nonneg h1W (hnn x hx.le)) (sq_nonneg _)

/-- Strict positivity `0 < derivWithin W (Ici 0) x` for all `x ≥ 0` (including `x = 0`) on any
nonnegative, non-identically-zero half-line static solution. -/
theorem IsHalfLineStaticSol.derivWithin_pos {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    (hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W x) (hne : ∃ x ∈ Ioi (0 : ℝ), W x ≠ 0) :
    ∀ x ∈ Ici (0 : ℝ), 0 < derivWithin W (Ici 0) x := by
  have hanti := hW.antitoneOn_derivWithin_div_extC_sq hnn
  let v : ℝ → ℝ := fun y ↦ derivWithin W (Ici 0) y / extC y ^ 2
  have hv_pos : ∀ x ∈ Ici (0 : ℝ), 0 < v x := fun x hx ↦ by
    by_contra hle; rw [not_lt] at hle
    have hno_neg : ∀ y ∈ Ici (0 : ℝ), ¬ v y < 0 := fun y hy hvy ↦ by
      have hW_down : ∀ z ≥ y, W z ≤ W y + v y * (z - y) := fun z hz ↦ by
        rcases eq_or_lt_of_le hz with rfl | hyz
        · simp
        · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope W (derivWithin W (Ici 0)) hyz
            ((hls_c2 hW).continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hy)))
            fun t ht ↦ (((hls_c2 hW).contDiffAt (Ici_mem_nhds (hy.trans_lt ht.1))).differentiableAt
              (by decide)).hasDerivAt.congr_deriv
              (derivWithin_of_mem_nhds (Ici_mem_nhds (hy.trans_lt ht.1))).symm
          have hξ_ge : y ≤ ξ := hξ.1.le
          have hvξ : v ξ ≤ v y := hanti hy (hy.trans hξ_ge) hξ_ge
          have hC1 : 1 ≤ extC ξ ^ 2 := by nlinarith [one_le_extC ξ]
          have hdξ : derivWithin W (Ici 0) ξ ≤ v y := by
            calc derivWithin W (Ici 0) ξ = v ξ * extC ξ ^ 2 :=
                  (div_mul_cancel₀ _ (pow_ne_zero 2 (extC_pos ξ).ne')).symm
              _ ≤ v y * extC ξ ^ 2 := mul_le_mul_of_nonneg_right hvξ (sq_nonneg _)
              _ ≤ v y * 1 := mul_le_mul_of_nonpos_left hC1 hvy.le
              _ = v y := mul_one _
          rw [eq_div_iff (sub_pos.mpr hyz).ne'] at hs; nlinarith
      let z := y + (|W y| + 1) / (-v y)
      have hz_ge : y ≤ z := by
        dsimp [z]; linarith [div_pos (by positivity : 0 < |W y| + 1) (neg_pos.mpr hvy)]
      have hWz := hW_down z hz_ge
      have hmul : v y * (z - y) = -(|W y| + 1) := by dsimp [z]; field_simp [hvy.ne]; ring
      linarith [hnn z (hy.trans hz_ge), le_abs_self (W y)]
    have hv_tail : ∀ y ≥ x, v y = 0 := fun y hy ↦
      le_antisymm ((hanti hx (hx.trans hy) hy).trans hle) (not_lt.mp (hno_neg y (hx.trans hy)))
    have hconst_tail : ∀ y ≥ x, W y = W x := fun y hy ↦ by
      rcases eq_or_lt_of_le hy with rfl | hxy
      · rfl
      · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope W (derivWithin W (Ici 0)) hxy
          ((hls_c2 hW).continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hx)))
          fun t ht ↦ (((hls_c2 hW).contDiffAt (Ici_mem_nhds (hx.trans_lt ht.1))).differentiableAt
            (by decide)).hasDerivAt.congr_deriv
            (derivWithin_of_mem_nhds (Ici_mem_nhds (hx.trans_lt ht.1))).symm
        have hdξ : derivWithin W (Ici 0) ξ = 0 := by
          have := hv_tail ξ hξ.1.le
          dsimp [v] at this
          exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 2 (extC_pos ξ).ne')
        rw [hdξ, eq_div_iff (sub_pos.mpr hxy).ne', zero_mul] at hs; linarith
    have hev_v : v =ᶠ[𝓝 (x + 1)] 0 := Filter.eventually_of_mem
      (Ioi_mem_nhds (by linarith : x < x + 1)) fun y hy ↦ hv_tail y hy.le
    have hx1_pos : 0 < x + 1 := by linarith [mem_Ici.mp hx]
    have hdiv1 := (hW.eq_on_Ioi hx1_pos).1
    have hdv1 : deriv (fun y ↦ deriv W y / extC y ^ 2) (x + 1) = 0 := by
      have hev_w : (fun y ↦ deriv W y / extC y ^ 2) =ᶠ[𝓝 (x + 1)] v :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx1_pos) fun y hy ↦ by
          dsimp [v]; rw [derivWithin_of_mem_nhds (Ici_mem_nhds hy)]
      rw [hev_w.deriv_eq, hev_v.deriv_eq]; simp
    rw [hdv1, zero_add, div_eq_zero_iff] at hdiv1
    have hW_x1_zero : W (x + 1) = 0 := by
      rcases hdiv1 with hm | hC
      · have h1W : 1 - W (x + 1) ^ 2 ≠ 0 := by
          have := hW.abs_lt_one (x + 1) hx1_pos.le
          nlinarith [abs_lt.mp this]
        exact (mul_eq_zero.mp hm).resolve_left h1W
      · exact absurd hC (pow_ne_zero 2 (extC_pos _).ne')
    have hWx_zero : W x = 0 := by rw [← hconst_tail (x + 1) (by linarith)]; exact hW_x1_zero
    have hd_x : derivWithin W (Ici 0) x = 0 := by
      have := hv_tail x le_rfl; dsimp [v] at this
      exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 2 (extC_pos x).ne')
    obtain ⟨x₀, hx₀, hne0⟩ := hne
    exact hne0 (hW.eq_zero_of_eq_zero_of_derivWithin_eq_zero hx hWx_zero hd_x x₀ hx₀.le)
  intro x hx
  have := hv_pos x hx
  dsimp [v] at this
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos (extC_pos x))).mp this

/-- Strict positivity `0 < deriv W x` for all `x > 0`. -/
theorem IsHalfLineStaticSol.deriv_pos {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    (hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W x) (hne : ∃ x ∈ Ioi (0 : ℝ), W x ≠ 0)
    {x : ℝ} (hx : 0 < x) : 0 < deriv W x := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
  exact hW.derivWithin_pos hnn hne x hx.le

/-- Strict monotonicity `StrictMonoOn W (Ici 0)` for nonnegative, non-zero half-line static
solutions. -/
theorem IsHalfLineStaticSol.strictMonoOn {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    (hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W x) (hne : ∃ x ∈ Ioi (0 : ℝ), W x ≠ 0) :
    StrictMonoOn W (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (hls_c2 hW).continuousOn fun x hx ↦ by
    rw [interior_Ici] at hx; exact hW.deriv_pos hnn hne hx

/-- Convergence `(5.12)` to some `L ∈ (0, 1]` along `[0, ∞)` for nonnegative, non-zero half-line
static solutions. -/
theorem IsHalfLineStaticSol.exists_limit_Ioc {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    (hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W x) (hne : ∃ x ∈ Ioi (0 : ℝ), W x ≠ 0) :
    ∃ L ∈ Ioc (0 : ℝ) 1, Tendsto W atTop (𝓝 L) := by
  have hmono := hW.strictMonoOn hnn hne
  have hbdd : BddAbove (W '' Ici 0) := ⟨1, fun _ ⟨x, hx, heq⟩ ↦
    heq ▸ (hW.abs_lt_one x hx).le.trans' (le_abs_self _)⟩
  let L := sSup (W '' Ici 0)
  have hlim : Tendsto W atTop (𝓝 L) :=
    tendsto_atTop_sSup_of_monotoneOn (fun a ha b hb hab ↦ hmono.monotoneOn ha hb hab) hbdd
  have hW1_pos : 0 < W 1 := by
    rw [← hls_zero hW]; exact hmono (mem_Ici.mpr le_rfl) (by norm_num) zero_lt_one
  have hL_pos : 0 < L := hW1_pos.trans_le (le_csSup hbdd ⟨1, by norm_num, rfl⟩)
  have hL_le : L ≤ 1 := csSup_le ⟨W 0, 0, mem_Ici.mpr le_rfl, rfl⟩
    fun _ ⟨x, hx, heq⟩ ↦ heq ▸ (abs_lt.mp (hW.abs_lt_one x hx)).2.le
  exact ⟨L, ⟨hL_pos, hL_le⟩, hlim⟩

/-- Vanishing at `+∞` of `deriv W x / C(x)²` for positive-on-`(0, ∞)` half-line static solutions.
-/
theorem IsHalfLineStaticSol.tendsto_deriv_div_extC_sq_atTop {W : ℝ → ℝ}
    (hW : IsHalfLineStaticSol W) (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < W x) :
    Tendsto (fun x ↦ deriv W x / extC x ^ 2) atTop (𝓝 0) := by
  have hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W x := fun x hx ↦
    (eq_or_lt_of_le (hx : 0 ≤ x)).elim (fun h ↦ by rw [← h, hls_zero hW]) fun h ↦ (hpos x h).le
  have hne : ∃ x ∈ Ioi (0 : ℝ), W x ≠ 0 := ⟨1, zero_lt_one, (hpos 1 zero_lt_one).ne'⟩
  obtain ⟨L, _, hlim⟩ := hW.exists_limit_Ioc hnn hne
  have hanti := hW.antitoneOn_derivWithin_div_extC_sq hnn
  have hv_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ derivWithin W (Ici 0) x / extC x ^ 2 := fun x hx ↦
    (div_pos (hW.derivWithin_pos hnn hne x hx) (sq_pos_of_pos (extC_pos x))).le
  have hbdd : BddBelow ((fun x ↦ derivWithin W (Ici 0) x / extC x ^ 2) '' Ici 0) :=
    ⟨0, fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hv_nn x hx⟩
  let c := sInf ((fun x ↦ derivWithin W (Ici 0) x / extC x ^ 2) '' Ici 0)
  have hvc : Tendsto (fun x ↦ derivWithin W (Ici 0) x / extC x ^ 2) atTop (𝓝 c) :=
    tendsto_atTop_sInf_of_antitoneOn (fun a ha b hb hab ↦ hanti ha hb hab) hbdd
  have hseq : ∀ n : ℕ, ∃ ξ : ℝ, (n : ℝ) + 1 < ξ ∧ ξ < (n : ℝ) + 2 ∧
      deriv W ξ = W ((n : ℝ) + 2) - W ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope W (deriv W)
      (by linarith : (n : ℝ) + 1 < (n : ℝ) + 2)
      ((hls_c2 hW).continuousOn.mono fun y hy ↦ mem_Ici.mpr (by linarith [hy.1]))
      fun y hy ↦ (((hls_c2 hW).contDiffAt (Ici_mem_nhds (by linarith [hy.1]))).differentiableAt
        (by decide)).hasDerivAt
    rw [show (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 by ring, div_one] at hs
    exact ⟨ξ, hξ.1, hξ.2, hs⟩
  choose ξ hξ1 hξ2 hξd using hseq
  have hξ_top : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hξ1 n).le)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hd_zero : Tendsto (fun n ↦ deriv W (ξ n)) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n : ℕ ↦ W ((n : ℝ) + 2) - W ((n : ℝ) + 1)) atTop (𝓝 (L - L)) :=
      (hlim.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
        (hlim.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_self] at hdiff
    exact hdiff.congr fun n ↦ (hξd n).symm
  have hv_zero : Tendsto (fun n ↦ derivWithin W (Ici 0) (ξ n) / extC (ξ n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ hv_nn (ξ n) (mem_Ici.mpr (by linarith [hξ1 n])))
      (fun n ↦ ?_) hd_zero
    have hξp : 0 < ξ n := by linarith [hξ1 n]
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hξp)]
    exact div_le_self (hW.deriv_pos hnn hne hξp).le (by nlinarith [one_le_extC (ξ n)])
  have hc0 : c = 0 := tendsto_nhds_unique (hvc.comp hξ_top) hv_zero
  rw [hc0] at hvc
  refine hvc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx)]

/-- Integrability of `(1 - W²) W / C²` on `(x, ∞)` for `x ≥ 0` and any half-line static solution.
-/
theorem IsHalfLineStaticSol.integrableOn_potential_div_extC_sq {W : ℝ → ℝ}
    (hW : IsHalfLineStaticSol W) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y ↦ (1 - W y ^ 2) * W y / extC y ^ 2) (Ioi x) := by
  have hm : AEStronglyMeasurable (fun y ↦ (1 - W y ^ 2) * W y / extC y ^ 2)
      (volume.restrict (Ioi x)) :=
    ((((continuousOn_const.sub ((hls_c2 hW).continuousOn.pow 2)).mul
      (hls_c2 hW).continuousOn).div
      (continuous_extC.continuousOn.pow 2) fun y _ ↦ pow_ne_zero 2 (extC_pos y).ne').mono
      (Ioi_subset_Ici hx)).aestronglyMeasurable measurableSet_Ioi
  refine integrable_inv_extC_sq.integrableOn.mono' hm ?_
  rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with y hy
  have hy0 : 0 ≤ y := hx.trans hy.le
  have habs := (hW.abs_lt_one y hy0).le
  have h1W : |1 - W y ^ 2| ≤ 1 := by
    have : W y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (W y)]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (W y)]
  have hmul : |1 - W y ^ 2| * |W y| ≤ 1 := by
    calc |1 - W y ^ 2| * |W y| ≤ 1 * |W y| := mul_le_mul_of_nonneg_right h1W (abs_nonneg _)
      _ ≤ 1 := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos (extC_pos y))]
  exact (div_le_div_of_nonneg_right hmul (sq_nonneg _)).trans_eq (one_div _)

/-- Tail-integral formula `(5.11)` for `x > 0` on any positive half-line static solution. -/
theorem IsHalfLineStaticSol.deriv_div_extC_sq_eq_integral {W : ℝ → ℝ}
    (hW : IsHalfLineStaticSol W) (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < W x) {x : ℝ} (hx : 0 < x) :
    deriv W x / extC x ^ 2 = ∫ y in Ioi x, (1 - W y ^ 2) * W y / extC y ^ 2 := by
  let q : ℝ → ℝ := fun y ↦ (1 - W y ^ 2) * W y / extC y ^ 2
  have hd : ∀ y ∈ Ici x, HasDerivAt (fun z ↦ -(deriv W z / extC z ^ 2)) (q y) y := fun y hy ↦ by
    have hy_pos : 0 < y := hx.trans_le hy
    refine (hasDerivAt_deriv_div_extC_sq
      ((hls_c2 hW).contDiffAt (Ici_mem_nhds hy_pos))).neg.congr_deriv ?_
    have heq := (hW.eq_on_Ioi hy_pos).2
    dsimp [q]
    rw [show deriv (deriv W) y - Real.tanh (y / 2) * deriv W y = -W y * (1 - W y ^ 2) by linarith]
    ring
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hW.integrableOn_potential_div_extC_sq hx.le)
    (by simpa using (hW.tendsto_deriv_div_extC_sq_atTop hpos).neg)
  linarith

/-- Tail-integral formula `(5.11)` for all `x ≥ 0` on any positive half-line static solution. -/
theorem IsHalfLineStaticSol.derivWithin_div_extC_sq_eq_integral {W : ℝ → ℝ}
    (hW : IsHalfLineStaticSol W) (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < W x) {x : ℝ} (hx : 0 ≤ x) :
    derivWithin W (Ici 0) x / extC x ^ 2 =
      ∫ y in Ioi x, (1 - W y ^ 2) * W y / extC y ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · let q : ℝ → ℝ := fun y ↦ (1 - W y ^ 2) * W y / extC y ^ 2
    let g : ℝ → ℝ := fun y ↦ -(derivWithin W (Ici 0) y / extC y ^ 2)
    have hsplit : (∫ y in Ioi (0 : ℝ), q y) = (∫ y in Ioc 0 1, q y) + ∫ y in Ioi 1, q y := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((hW.integrableOn_potential_div_extC_sq le_rfl).mono_set Ioc_subset_Ioi_self)
        (hW.integrableOn_potential_div_extC_sq zero_le_one), Ioc_union_Ioi_eq_Ioi zero_le_one]
    have hW1 := isHalfLineStaticSol_contDiffOn_derivWithin hW
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      (hW1.continuousOn.div (continuous_extC.continuousOn.pow 2)
        fun y _ ↦ pow_ne_zero 2 (extC_pos y).ne').mono Icc_subset_Ici_self |>.neg
    have hg_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt g (q y) y := fun y hy ↦ by
      have hev : g =ᶠ[𝓝 y] fun z ↦ -(deriv W z / extC z ^ 2) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hy.1) fun z hz ↦ by
          dsimp [g]; rw [derivWithin_of_mem_nhds (Ici_mem_nhds hz)]
      refine ((hasDerivAt_deriv_div_extC_sq ((hls_c2 hW).contDiffAt
        (Ici_mem_nhds hy.1))).neg.congr_of_eventuallyEq hev).congr_deriv ?_
      have heq := (hW.eq_on_Ioi hy.1).2
      dsimp [q]
      rw [show deriv (deriv W) y - Real.tanh (y / 2) * deriv W y = -W y * (1 - W y ^ 2) by
        linarith]
      ring
    have hq_int : IntervalIntegrable q volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        ((hW.integrableOn_potential_div_extC_sq le_rfl).mono_set Ioc_subset_Ioi_self)
    have hftc : ∫ y in Ioc (0 : ℝ) 1, q y = g 1 - g 0 := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg_cont hg_deriv hq_int
    have h1 := hW.deriv_div_extC_sq_eq_integral hpos zero_lt_one
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds zero_lt_one)] at h1
    dsimp [g] at hftc
    change (∫ y in Ioi (0 : ℝ), q y) = _ at hsplit
    rw [hsplit, hftc, ← h1]; ring
  · rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx_pos)]
    exact hW.deriv_div_extC_sq_eq_integral hpos hx_pos

private theorem setIntegral_Ioi_inv_extC_sq_from (x : ℝ) :
    ∫ y in Ioi x, (extC y ^ 2)⁻¹ = 2 - 2 * Real.tanh (x / 2) := by
  have hd : ∀ y ∈ Ici x, HasDerivAt (fun z ↦ 2 * extW1 z) ((extC y ^ 2)⁻¹) y := fun y _ ↦
    ((hasDerivAt_extW1 y).const_mul 2).congr_deriv (by ring)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd integrable_inv_extC_sq.integrableOn
    (by simpa using tendsto_extW1_atTop.const_mul 2)
  rw [hI, extW1_apply]

/-- Exact hyperbolic identity `C(x)² ∫_x^∞ C(y)⁻² dy = 1 + exp(-x)` for all `x : ℝ`. -/
theorem extC_sq_mul_setIntegral_Ioi_inv_extC_sq (x : ℝ) :
    extC x ^ 2 * ∫ y in Ioi x, (extC y ^ 2)⁻¹ = 1 + Real.exp (-x) := by
  rw [setIntegral_Ioi_inv_extC_sq_from]
  have hc_pos : 0 < Real.cosh (x / 2) := Real.cosh_pos _
  have hsub : 2 - 2 * Real.tanh (x / 2) = 2 * Real.exp (-(x / 2)) / extC x := by
    rw [Real.tanh_eq_sinh_div_cosh, extC_def, Real.sinh_eq, Real.cosh_eq]
    field_simp [hc_pos.ne']; ring
  rw [hsub, show extC x ^ 2 * (2 * Real.exp (-(x / 2)) / extC x) =
      2 * extC x * Real.exp (-(x / 2)) by field_simp [(extC_pos x).ne'], extC_def, Real.cosh_eq]
  have h1 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 2 * ((Real.exp (x / 2) + Real.exp (-(x / 2))) / 2) * Real.exp (-(x / 2))
      = Real.exp (x / 2) * Real.exp (-(x / 2)) + Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
        ring
    _ = 1 + Real.exp (-x) := by rw [h1, h2]

/-- General asymptotic consequence of the tail integral formula `(5.11)` and limit `(5.12)`:
whenever `V(x) → L` and `V'(x) / C(x)² = ∫_x^∞ (1 - V²) V / C²` eventually, `V'(x)` converges to
`(1 - L²) L`, formalizing the asymptotic derivative limit `(5.13)`. -/
theorem tendsto_deriv_of_tail_eq {V : ℝ → ℝ} {L : ℝ} (hL : Tendsto V atTop (𝓝 L))
    (htail : ∀ᶠ x in atTop,
      deriv V x / extC x ^ 2 = ∫ y in Ioi x, (1 - V y ^ 2) * V y / extC y ^ 2)
    (hint : ∀ᶠ x in atTop, IntegrableOn (fun y ↦ (1 - V y ^ 2) * V y / extC y ^ 2) (Ioi x)) :
    Tendsto (deriv V) atTop (𝓝 ((1 - L ^ 2) * L)) := by
  let c : ℝ := (1 - L ^ 2) * L
  have h1_exp : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  have hf_lim : Tendsto (fun y ↦ (1 - V y ^ 2) * V y) atTop (𝓝 c) :=
    ((tendsto_const_nhds.sub (Tendsto.pow (Metric.tendsto_atTop.mpr hL) 2)).mul
      (Metric.tendsto_atTop.mpr hL))
  obtain ⟨M1, hM1⟩ := (Metric.tendsto_atTop.mp hf_lim) (ε / 4) (by positivity)
  obtain ⟨M2, hM2⟩ := eventually_atTop.mp htail
  obtain ⟨M3, hM3⟩ := eventually_atTop.mp hint
  obtain ⟨M4, hM4⟩ := (Metric.tendsto_atTop.mp h1_exp) (1 / 2) (by norm_num)
  obtain ⟨M5, hM5⟩ := (Metric.tendsto_atTop.mp (Real.tendsto_exp_atBot.comp
    tendsto_neg_atTop_atBot)) (ε / (4 * (|c| + 1))) (by positivity)
  refine ⟨max M1 (max M2 (max M3 (max M4 M5))), fun x hx ↦ ?_⟩
  have hx1 : M1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : M2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : M3 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx4 : M4 ≤ x := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hx
  have hx5 : M5 ≤ x := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hx
  have hC2_pos : 0 < extC x ^ 2 := sq_pos_of_pos (extC_pos x)
  have hder : deriv V x = extC x ^ 2 * ∫ y in Ioi x, (1 - V y ^ 2) * V y / extC y ^ 2 := by
    rw [← hM2 x hx2, mul_div_cancel₀ _ hC2_pos.ne']
  have hint_c : IntegrableOn (fun y ↦ c * (extC y ^ 2)⁻¹) (Ioi x) :=
    (integrable_inv_extC_sq.const_mul c).integrableOn
  have hsub : (∫ y in Ioi x, (1 - V y ^ 2) * V y / extC y ^ 2) - c * ∫ y in Ioi x, (extC y ^ 2)⁻¹ =
      ∫ y in Ioi x, ((1 - V y ^ 2) * V y - c) / extC y ^ 2 := by
    rw [← integral_const_mul, ← integral_sub (hM3 x hx3) hint_c]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    ring
  have hbd_int : |∫ y in Ioi x, ((1 - V y ^ 2) * V y - c) / extC y ^ 2| ≤
      (ε / 4) * ∫ y in Ioi x, (extC y ^ 2)⁻¹ := by
    calc |∫ y in Ioi x, ((1 - V y ^ 2) * V y - c) / extC y ^ 2|
        = ‖∫ y in Ioi x, ((1 - V y ^ 2) * V y - c) / extC y ^ 2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in Ioi x, ‖((1 - V y ^ 2) * V y - c) / extC y ^ 2‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioi x, (ε / 4) * (extC y ^ 2)⁻¹ := by
          refine setIntegral_mono_on
            (((hM3 x hx3).sub hint_c).congr_fun (fun _ _ ↦ by rw [Pi.sub_apply]; ring)
              measurableSet_Ioi).norm
            (integrable_inv_extC_sq.const_mul (ε / 4)).integrableOn
            measurableSet_Ioi fun y hy ↦ ?_
          have hyM1 : M1 ≤ y := hx1.trans hy.le
          have hfy := (hM1 y hyM1).le
          rw [Real.dist_eq] at hfy
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (extC_pos y)), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hfy (inv_nonneg.mpr (sq_nonneg _))
      _ = (ε / 4) * ∫ y in Ioi x, (extC y ^ 2)⁻¹ := integral_const_mul _ _
  have h1e_le : 1 + Real.exp (-x) ≤ 3 / 2 := by
    have := hM4 x hx4; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  have hterm1 : |deriv V x - c * (1 + Real.exp (-x))| ≤ (ε / 4) * (3 / 2) := by
    rw [hder, ← extC_sq_mul_setIntegral_Ioi_inv_extC_sq x, mul_left_comm c, ← mul_sub, abs_mul,
      abs_of_pos hC2_pos, hsub]
    calc extC x ^ 2 * |∫ y in Ioi x, ((1 - V y ^ 2) * V y - c) / extC y ^ 2|
        ≤ extC x ^ 2 * ((ε / 4) * ∫ y in Ioi x, (extC y ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hbd_int hC2_pos.le
      _ = (ε / 4) * (1 + Real.exp (-x)) := by
          rw [← extC_sq_mul_setIntegral_Ioi_inv_extC_sq x]; ring
      _ ≤ (ε / 4) * (3 / 2) := mul_le_mul_of_nonneg_left h1e_le (by positivity)
  have hterm2 : |c * Real.exp (-x)| < ε / 4 := by
    have he := hM5 x hx5
    dsimp only [Function.comp_def] at he
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at he
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |c| * Real.exp (-x) ≤ (|c| + 1) * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ < (|c| + 1) * (ε / (4 * (|c| + 1))) := mul_lt_mul_of_pos_left he (by positivity)
      _ = ε / 4 := by field_simp [(by positivity : |c| + 1 ≠ 0)]
  rw [Real.dist_eq]
  have htri := abs_add_le (deriv V x - c * (1 + Real.exp (-x))) (c * Real.exp (-x))
  have heq : deriv V x - c * (1 + Real.exp (-x)) + c * Real.exp (-x) = deriv V x - c := by ring
  rw [heq] at htri
  linarith

/-- Convergence `(5.12)–(5.13)` `W(x) → 1` as `x → ∞` for every nonnegative, non-identically-zero
half-line static solution `IsHalfLineStaticSol W`. -/
theorem IsHalfLineStaticSol.tendsto_atTop_one {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    (hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W x) (hne : ∃ x ∈ Ioi (0 : ℝ), W x ≠ 0) :
    Tendsto W atTop (𝓝 1) := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < W x := fun x hx ↦ by
    rw [← hls_zero hW]; exact hW.strictMonoOn hnn hne (mem_Ici.mpr le_rfl) hx.le hx
  obtain ⟨L, hL_mem, hlim⟩ := hW.exists_limit_Ioc hnn hne
  rcases eq_or_lt_of_le hL_mem.2 with rfl | hL_lt
  · exact hlim
  · exfalso
    have hc_pos : 0 < (1 - L ^ 2) * L := mul_pos (by nlinarith [hL_mem.1]) hL_mem.1
    have hder_lim : Tendsto (deriv W) atTop (𝓝 ((1 - L ^ 2) * L)) :=
      tendsto_deriv_of_tail_eq hlim
        (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦
          hW.deriv_div_extC_sq_eq_integral hpos hx)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦
          hW.integrableOn_potential_div_extC_sq hx)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hder_lim.eventually (Ioi_mem_nhds (half_lt_self hc_pos)))
    let M₀ := max M 1
    have hM₀_pos : 0 < M₀ := by positivity
    let R := M₀ + 4 / ((1 - L ^ 2) * L)
    have hMR : M₀ < R := by dsimp [R]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hc_pos]
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope W (deriv W) hMR
      ((hls_c2 hW).continuousOn.mono fun y hy ↦ mem_Ici.mpr (by linarith [hy.1]))
      fun y hy ↦ (((hls_c2 hW).contDiffAt (Ici_mem_nhds (by linarith [hy.1]))).differentiableAt
        (by decide)).hasDerivAt
    have hdξ : (1 - L ^ 2) * L / 2 < deriv W ξ :=
      hM ξ ((le_max_left M 1).trans hξ.1.le)
    rw [eq_div_iff (sub_pos.mpr hMR).ne'] at hs
    have hprod : deriv W ξ * (R - M₀) > 2 := by
      have h1 : R - M₀ = 4 / ((1 - L ^ 2) * L) := by dsimp [R]; ring
      rw [h1]
      calc deriv W ξ * (4 / ((1 - L ^ 2) * L))
          > ((1 - L ^ 2) * L / 2) * (4 / ((1 - L ^ 2) * L)) :=
            mul_lt_mul_of_pos_right hdξ (div_pos (by norm_num) hc_pos)
        _ = 2 * (((1 - L ^ 2) * L) / ((1 - L ^ 2) * L)) := by ring
        _ = 2 := by rw [div_self hc_pos.ne', mul_one]
    have hW_bd : W R - W M₀ ≤ 1 := by
      linarith [(abs_lt.mp (hW.abs_lt_one R (mem_Ici.mpr (hM₀_pos.le.trans hMR.le)))).2,
        hnn M₀ (mem_Ici.mpr hM₀_pos.le)]
    linarith

/-- Uniform upper derivative bound `derivWithin W (Ici 0) x ≤ 2` for `x ≥ 0` on positive half-line
static solutions. -/
theorem IsHalfLineStaticSol.derivWithin_le_two {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < W x) {x : ℝ} (hx : 0 ≤ x) :
    derivWithin W (Ici 0) x ≤ 2 := by
  have hC2_pos : 0 < extC x ^ 2 := sq_pos_of_pos (extC_pos x)
  have hint_le : ∫ y in Ioi x, (1 - W y ^ 2) * W y / extC y ^ 2 ≤
      ∫ y in Ioi x, (extC y ^ 2)⁻¹ := by
    refine setIntegral_mono_on (hW.integrableOn_potential_div_extC_sq hx)
      integrable_inv_extC_sq.integrableOn measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 ≤ y := hx.trans hy.le
    have habs := abs_lt.mp (hW.abs_lt_one y hy0)
    have hWpos : 0 ≤ W y := hpos y (hx.trans_lt hy) |>.le
    have hnum : (1 - W y ^ 2) * W y ≤ 1 := by
      nlinarith [sq_nonneg (W y), show 1 - W y ^ 2 ≤ 1 by nlinarith]
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (sq_nonneg _))).trans_eq (one_mul _)
  calc derivWithin W (Ici 0) x
      = extC x ^ 2 * ∫ y in Ioi x, (1 - W y ^ 2) * W y / extC y ^ 2 := by
        rw [← hW.derivWithin_div_extC_sq_eq_integral hpos hx, mul_div_cancel₀ _ hC2_pos.ne']
    _ ≤ extC x ^ 2 * ∫ y in Ioi x, (extC y ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hint_le hC2_pos.le
    _ = 1 + Real.exp (-x) := extC_sq_mul_setIntegral_Ioi_inv_extC_sq x
    _ ≤ 2 := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

/-- Uniform upper derivative bound `deriv W x ≤ 2` for `x > 0` on positive half-line static
solutions. -/
theorem IsHalfLineStaticSol.deriv_le_two {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < W x) {x : ℝ} (hx : 0 < x) : deriv W x ≤ 2 := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
  exact hW.derivWithin_le_two hpos hx.le

end HalfLineAsymptotics

/-! ### 3. Half-Line Minimizer Existence, `C²` Odd Extension, Smoothness `(5.19)`, and Tail Limit -/
section MinimizerExtensionAndErratum

/-- Existence of a strictly monotone half-line minimizer attaining `I₀ = halfLineInfENN` and
solving the initial-value problem `(5.7)` (Section 5, `(5.1)–(5.13)`). -/
theorem exists_halfLine_minimizer :
    ∃ W : ℝ → ℝ, IsAdmHalfLine W ∧ StrictMonoOn W (Ici 0) ∧
      halfLineEnergyENN W = halfLineInfENN ∧ IsHalfLineStaticSol W := by
  obtain ⟨W, hW_ac, _, hW_Icc, hW_energy_le, hW_ne, hW_sol⟩ := exists_weak_limit_halfLineSol
  have hnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ W x := fun x hx ↦ (hW_Icc x hx).1
  have hlim := hW_sol.tendsto_atTop_one hnn hW_ne
  have hadm : IsAdmHalfLine W := isAdmHalfLine_iff.mpr ⟨hW_ac, hls_zero hW_sol, hlim⟩
  exact ⟨W, hadm, hW_sol.strictMonoOn hnn hW_ne,
    le_antisymm hW_energy_le (halfLineInfENN_def ▸ sInf_le ⟨W, hadm, rfl⟩), hW_sol⟩

/-- Global `C²` odd extension: for every half-line static solution `W`, `oddExtend W` solves
the global exterior static monopole ODE `IsExtStaticSol` on `ℝ`. -/
theorem IsHalfLineStaticSol.isExtStaticSol_oddExtend {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) :
    IsExtStaticSol (oddExtend W) := by
  let U := oddExtend W
  let D : ℝ → ℝ := fun x ↦ if 0 ≤ x then derivWithin W (Ici 0) x else derivWithin W (Ici 0) (-x)
  let D₂ : ℝ → ℝ := fun x ↦
    if 0 ≤ x then derivWithin (derivWithin W (Ici 0)) (Ici 0) x
    else -derivWithin (derivWithin W (Ici 0)) (Ici 0) (-x)
  have hWdiff : DifferentiableOn ℝ W (Ici 0) := (hls_c2 hW).differentiableOn (by decide)
  have hW1 := isHalfLineStaticSol_contDiffOn_derivWithin hW
  have hDdiff : DifferentiableOn ℝ (derivWithin W (Ici 0)) (Ici 0) :=
    hW1.differentiableOn (by decide)
  have hD2_0 : derivWithin (derivWithin W (Ici 0)) (Ici 0) 0 = 0 :=
    isHalfLineStaticSol_derivWithin_zero_sq hW
  have hD_at : ∀ x : ℝ, HasDerivAt U (D x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hev : U =ᶠ[𝓝 x] fun y ↦ -W (-y) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx_neg) fun y hy ↦
          oddExtend_of_nonpos (hls_zero hW) hy.le
      have hmx : 0 < -x := neg_pos.mpr hx_neg
      have hW_hd : HasDerivAt W (derivWithin W (Ici 0) (-x)) (-x) := by
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds hmx)]
        exact ((hWdiff (-x) hmx.le).differentiableAt (Ici_mem_nhds hmx)).hasDerivAt
      have hd : HasDerivAt (fun y ↦ -W (-y)) (derivWithin W (Ici 0) (-x)) x :=
        ((hW_hd.comp x (hasDerivAt_neg x)).neg).congr_deriv (by ring)
      rw [show D x = derivWithin W (Ici 0) (-x) by dsimp [D]; simp [not_le.mpr hx_neg]]
      exact hd.congr_of_eventuallyEq hev
    · have hIci : HasDerivWithinAt U (derivWithin W (Ici 0) 0) (Ici 0) 0 :=
        (hasDerivWithinAt_derivWithin_iff.mpr
          (hWdiff 0 (mem_Ici.mpr le_rfl))).congr_of_eventuallyEq_of_mem
          (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ oddExtend_of_nonneg W hy)
          (mem_Ici.mpr le_rfl)
      have hIic : HasDerivWithinAt U (derivWithin W (Ici 0) 0) (Iic 0) 0 := by
        have hW0_hd : HasDerivWithinAt W (derivWithin W (Ici 0) 0) (Ici 0) (-0) :=
          (neg_zero : -(0 : ℝ) = 0).symm ▸
            hasDerivWithinAt_derivWithin_iff.mpr (hWdiff 0 (mem_Ici.mpr le_rfl))
        have hmap : MapsTo Neg.neg (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun y hy ↦ neg_nonneg.mpr hy
        have hd : HasDerivWithinAt (fun y ↦ -W (-y)) (derivWithin W (Ici 0) 0) (Iic 0) 0 :=
          ((hW0_hd.comp 0 (hasDerivAt_neg 0).hasDerivWithinAt hmap).neg).congr_deriv (by ring)
        exact hd.congr_of_eventuallyEq_of_mem
          (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
            oddExtend_of_nonpos (hls_zero hW) hy)
          (mem_Iic.mpr le_rfl)
      have hunion := hIic.union hIci
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa [D] using hunion
    · have hev : U =ᶠ[𝓝 x] W :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx_pos) fun y hy ↦ oddExtend_of_nonneg W hy.le
      have hW_hd : HasDerivAt W (derivWithin W (Ici 0) x) x := by
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx_pos)]
        exact ((hWdiff x hx_pos.le).differentiableAt (Ici_mem_nhds hx_pos)).hasDerivAt
      rw [show D x = derivWithin W (Ici 0) x by dsimp [D]; simp [hx_pos.le]]
      exact hW_hd.congr_of_eventuallyEq hev
  have hD_eq : deriv U = D := funext fun x ↦ (hD_at x).deriv
  have hD2_at : ∀ x : ℝ, HasDerivAt D (D₂ x) x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hev : D =ᶠ[𝓝 x] fun y ↦ derivWithin W (Ici 0) (-y) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx_neg) fun y hy ↦ by
          dsimp [D]; simp [not_le.mpr hy]
      have hmx : 0 < -x := neg_pos.mpr hx_neg
      have hD_hd : HasDerivAt (derivWithin W (Ici 0))
          (derivWithin (derivWithin W (Ici 0)) (Ici 0) (-x)) (-x) := by
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds hmx)]
        exact ((hDdiff (-x) hmx.le).differentiableAt (Ici_mem_nhds hmx)).hasDerivAt
      have hd : HasDerivAt (fun y ↦ derivWithin W (Ici 0) (-y))
          (-derivWithin (derivWithin W (Ici 0)) (Ici 0) (-x)) x :=
        (hD_hd.comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      rw [show D₂ x = -derivWithin (derivWithin W (Ici 0)) (Ici 0) (-x) by
        dsimp [D₂]; simp [not_le.mpr hx_neg]]
      exact hd.congr_of_eventuallyEq hev
    · have hIci : HasDerivWithinAt D 0 (Ici 0) 0 :=
        ((hasDerivWithinAt_derivWithin_iff.mpr (hDdiff 0 (mem_Ici.mpr le_rfl))).congr_deriv
          hD2_0).congr_of_eventuallyEq_of_mem
          (Filter.eventually_of_mem self_mem_nhdsWithin fun y (hy : 0 ≤ y) ↦ by
            dsimp [D]; simp [hy])
          (mem_Ici.mpr le_rfl)
      have hIic : HasDerivWithinAt D 0 (Iic 0) 0 := by
        have hD0_hd : HasDerivWithinAt (derivWithin W (Ici 0))
            (derivWithin (derivWithin W (Ici 0)) (Ici 0) 0) (Ici 0) (-0) :=
          (neg_zero : -(0 : ℝ) = 0).symm ▸
            hasDerivWithinAt_derivWithin_iff.mpr (hDdiff 0 (mem_Ici.mpr le_rfl))
        have hmap : MapsTo Neg.neg (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun y hy ↦ neg_nonneg.mpr hy
        have hd : HasDerivWithinAt (fun y ↦ derivWithin W (Ici 0) (-y)) 0 (Iic 0) 0 :=
          (hD0_hd.comp 0 (hasDerivAt_neg 0).hasDerivWithinAt hmap).congr_deriv
            (by rw [hD2_0]; ring)
        exact hd.congr_of_eventuallyEq_of_mem
          (Filter.eventually_of_mem self_mem_nhdsWithin fun y (hy : y ≤ 0) ↦ by
            dsimp [D]
            rcases eq_or_lt_of_le hy with rfl | hlt
            · simp
            · simp [not_le.mpr hlt])
          (mem_Iic.mpr le_rfl)
      have hunion := hIic.union hIci
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa [D₂, hD2_0] using hunion
    · have hev : D =ᶠ[𝓝 x] derivWithin W (Ici 0) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx_pos) fun y (hy : 0 < y) ↦ by
          dsimp [D]; simp [hy.le]
      have hD_hd : HasDerivAt (derivWithin W (Ici 0))
          (derivWithin (derivWithin W (Ici 0)) (Ici 0) x) x := by
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx_pos)]
        exact ((hDdiff x hx_pos.le).differentiableAt (Ici_mem_nhds hx_pos)).hasDerivAt
      rw [show D₂ x = derivWithin (derivWithin W (Ici 0)) (Ici 0) x by dsimp [D₂]; simp [hx_pos.le]]
      exact hD_hd.congr_of_eventuallyEq hev
  have hD2_eq : deriv D = D₂ := funext fun x ↦ (hD2_at x).deriv
  have hD2_cont : Continuous D₂ := by
    have hD2_orig : ContinuousOn (derivWithin (derivWithin W (Ici 0)) (Ici 0)) (Ici 0) :=
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0) (n := (0 : ℕ))).mp
        hW1).2.2.continuousOn
    have hc_pos : ContinuousOn D₂ (Ici 0) :=
      hD2_orig.congr fun x hx ↦ by dsimp [D₂]; simp [mem_Ici.mp hx]
    have hc_neg : ContinuousOn D₂ (Iic 0) :=
      ((hD2_orig.comp continuousOn_neg fun x hx ↦ neg_nonneg.mpr hx).neg).congr
        fun x (hx : x ≤ 0) ↦ by
          rcases eq_or_lt_of_le hx with rfl | hlt
          · simp [D₂, hD2_0]
          · simp [D₂, not_le.mpr hlt]
    rw [← continuousOn_univ, ← Iic_union_Ici]
    exact hc_neg.union_of_isClosed hc_pos isClosed_Iic isClosed_Ici
  have hC1_D : ContDiff ℝ 1 D := (contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr
    ⟨fun x ↦ (hD2_at x).differentiableAt, fun h ↦ absurd h (by decide),
      hD2_eq ▸ contDiff_zero.mpr hD2_cont⟩
  have hC2_U : ContDiff ℝ 2 U := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun x ↦ (hD_at x).differentiableAt, fun h ↦ absurd h (by decide), hD_eq ▸ hC1_D⟩
  refine isExtStaticSol_iff.mpr ⟨hC2_U, fun x ↦ ?_⟩
  rw [hD_eq, hD2_eq]
  rcases le_or_gt 0 x with hx | hx
  · have hode := isHalfLineStaticSol_nondiv_Ici hW hx
    have hUx : oddExtend W x = W x := oddExtend_of_nonneg W hx
    rw [hUx, show D x = derivWithin W (Ici 0) x by dsimp [D]; simp [hx],
      show D₂ x = derivWithin (derivWithin W (Ici 0)) (Ici 0) x by dsimp [D₂]; simp [hx]]
    exact hode
  · have hmx : 0 ≤ -x := neg_nonneg.mpr hx.le
    have hode := isHalfLineStaticSol_nondiv_Ici hW hmx
    have hUx : oddExtend W x = -W (-x) := oddExtend_of_nonpos (hls_zero hW) hx.le
    have hth : Real.tanh (x / 2) = -Real.tanh ((-x) / 2) := by
      rw [neg_div, Real.tanh_neg, neg_neg]
    rw [hUx, hth, show D x = derivWithin W (Ici 0) (-x) by dsimp [D]; simp [not_le.mpr hx],
      show D₂ x = -derivWithin (derivWithin W (Ici 0)) (Ici 0) (-x) by
        dsimp [D₂]; simp [not_le.mpr hx]]
    linarith

/-- Higher smoothness (`C^n` for every `n : ℕ`, hence `C^∞`) of the odd extension `oddExtend W`
for any half-line static solution `W`. -/
theorem IsHalfLineStaticSol.contDiff_oddExtend_nat {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W)
    (n : ℕ) : ContDiff ℝ n (oddExtend W) := by
  let U := oddExtend W
  have hsol := hW.isExtStaticSol_oddExtend
  rcases isExtStaticSol_iff.mp hsol with ⟨hC2, hode⟩
  have hstep : ∀ k : ℕ, ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) U →
      ContDiff ℝ ((k + 3 : ℕ) : WithTop ℕ∞) U := fun k hk ↦ by
    have hk_d1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (deriv U) :=
      ((contDiff_succ_iff_deriv (n := (k + 1 : ℕ))).mp hk).2.2
    have hU_k1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) U := hk.of_le (by gcongr; norm_num)
    have hrhs_c : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun x ↦ Real.tanh (x / 2) * deriv U x -
        U x * (1 - U x ^ 2)) :=
      ((Real.contDiff_tanh.comp (contDiff_id.div_const 2)).mul hk_d1).sub
        (hU_k1.mul (contDiff_const.sub (hU_k1.pow 2)))
    have hd2_eq : deriv (deriv U) = fun x ↦ Real.tanh (x / 2) * deriv U x -
        U x * (1 - U x ^ 2) := funext fun x ↦ by linarith [hode x]
    have hd_k2 : ContDiff ℝ ((k + 2 : ℕ) : WithTop ℕ∞) (deriv U) :=
      (contDiff_succ_iff_deriv (n := (k + 1 : ℕ))).mpr
        ⟨((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hC2).2.2.differentiable (by decide),
          fun h ↦ absurd h (by simp), hd2_eq ▸ hrhs_c⟩
    exact (contDiff_succ_iff_deriv (n := (k + 2 : ℕ))).mpr
      ⟨hC2.differentiable (by decide), fun h ↦ absurd h (by simp), hd_k2⟩
  have hall : ∀ m : ℕ, ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) U := fun m ↦ by
    induction m with
    | zero => exact hC2
    | succ m ih => exact hstep m ih
  exact (hall n).of_le (Nat.cast_le.mpr (by omega))

/-- Smoothness `ContDiff ℝ ⊤ (oddExtend W)` for every half-line static solution `W`. -/
theorem IsHalfLineStaticSol.contDiff_oddExtend_top {W : ℝ → ℝ} (hW : IsHalfLineStaticSol W) :
    ContDiff ℝ (⊤ : ℕ∞) (oddExtend W) :=
  contDiff_infty.mpr hW.contDiff_oddExtend_nat

private theorem iteratedDeriv_neg_comp_neg {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ)
    (x : ℝ) : iteratedDeriv n (fun y ↦ f (-y)) x = (-1 : ℝ) ^ n * iteratedDeriv n f (-x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : iteratedDeriv n (fun y ↦ f (-y)) = fun y ↦ (-1 : ℝ) ^ n * iteratedDeriv n f (-y) :=
      funext (ih ·)
    rw [iteratedDeriv_succ, heq]
    have hfn := hf.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
      (-x)
    have hcomp : HasDerivAt (fun y ↦ (-1 : ℝ) ^ n * iteratedDeriv n f (-y))
        ((-1 : ℝ) ^ n * (iteratedDeriv (n + 1) f (-x) * -1)) x := by
      have h1 := hfn.hasDerivAt.comp x (hasDerivAt_neg x)
      simpa [← iteratedDeriv_succ] using h1.const_mul ((-1 : ℝ) ^ n)
    rw [hcomp.deriv]; ring

private theorem iteratedDeriv_odd_even_zero {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hodd : ∀ x, f (-x) = -f x) (k : ℕ) : iteratedDeriv (2 * k) f 0 = 0 := by
  have heq : (fun y ↦ f (-y)) = -f := funext hodd
  have h1 := congrArg (fun g ↦ iteratedDeriv (2 * k) g 0) heq
  rw [iteratedDeriv_neg_comp_neg hf (2 * k) 0, neg_zero] at h1
  have hneg : iteratedDeriv (2 * k) (-f) 0 = -iteratedDeriv (2 * k) f 0 := by
    rw [iteratedDeriv_neg]
  rw [hneg, show (-1 : ℝ) ^ (2 * k) = 1 from Even.neg_one_pow (even_two_mul k), one_mul] at h1
  linarith

private theorem isBigO_pow_five_of_iteratedDeriv_zero {f : ℝ → ℝ}
    (hf : ContDiff ℝ 5 f) (h0 : f 0 = 0) (h1 : iteratedDeriv 1 f 0 = 0)
    (h2 : iteratedDeriv 2 f 0 = 0) (h3 : iteratedDeriv 3 f 0 = 0)
    (h4 : iteratedDeriv 4 f 0 = 0) :
    f =O[𝓝 (0 : ℝ)] fun x ↦ x ^ 5 := by
  have h5_cont : Continuous (iteratedDeriv 5 f) := hf.continuous_iteratedDeriv 5 le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h5_cont.continuousOn (s := Icc (-1 : ℝ) 1))
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hd : ∀ (k : ℕ), k ≤ 4 → ∀ x : ℝ,
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := fun k hk x ↦ by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k (by norm_cast; omega) x).hasDerivAt
  have hstep : ∀ {g g' : ℝ → ℝ} {A : ℝ} {m : ℕ}, 0 ≤ A → g 0 = 0 →
      (∀ x : ℝ, HasDerivAt g (g' x) x) → (∀ x ∈ Icc (-1 : ℝ) 1, |g' x| ≤ A * |x| ^ m) →
      ∀ x ∈ Icc (-1 : ℝ) 1, |g x| ≤ A * |x| ^ (m + 1) := by
    intro g g' A m hA hg0 hgd hgb x hx
    rcases le_or_gt 0 x with hx0 | hx0
    · rcases eq_or_lt_of_le hx0 with rfl | hxp
      · simp [hg0]
      · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope g g' hxp
          (fun y _ ↦ (hgd y).continuousAt.continuousWithinAt) fun y _ ↦ hgd y
        rw [hg0, sub_zero, sub_zero, eq_div_iff hxp.ne'] at hs
        have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2, hx.2]⟩
        have hξ_le : |ξ| ≤ |x| := by
          rw [abs_of_pos hξ.1, abs_of_pos hxp]; exact hξ.2.le
        have hpow : |ξ| ^ m ≤ |x| ^ m := pow_le_pow_left₀ (abs_nonneg _) hξ_le m
        have hg_eq : |g x| = |g' ξ| * |x| := by rw [← hs, abs_mul]
        calc |g x| = |g' ξ| * |x| := hg_eq
          _ ≤ (A * |ξ| ^ m) * |x| := mul_le_mul_of_nonneg_right (hgb ξ hξ_mem) (abs_nonneg _)
          _ ≤ (A * |x| ^ m) * |x| := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow hA) (abs_nonneg _)
          _ = A * |x| ^ (m + 1) := by rw [pow_succ]; ring
    · obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope g g' hx0
        (fun y _ ↦ (hgd y).continuousAt.continuousWithinAt) fun y _ ↦ hgd y
      rw [hg0, zero_sub, zero_sub, eq_div_iff (neg_ne_zero.mpr hx0.ne)] at hs
      have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1, hξ.1], by linarith [hξ.2]⟩
      have hξ_le : |ξ| ≤ |x| := by
        rw [abs_of_neg hξ.2, abs_of_neg hx0]; linarith [hξ.1]
      have hpow : |ξ| ^ m ≤ |x| ^ m := pow_le_pow_left₀ (abs_nonneg _) hξ_le m
      have hg_eq : |g x| = |g' ξ| * |x| := by
        have : -g x = g' ξ * (-x) := by linarith
        rw [← abs_neg (g x), this, abs_mul, abs_neg]
      calc |g x| = |g' ξ| * |x| := hg_eq
        _ ≤ (A * |ξ| ^ m) * |x| := mul_le_mul_of_nonneg_right (hgb ξ hξ_mem) (abs_nonneg _)
        _ ≤ (A * |x| ^ m) * |x| := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hA) (abs_nonneg _)
        _ = A * |x| ^ (m + 1) := by rw [pow_succ]; ring
  have b4 : ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 4 f x| ≤ M * |x| ^ 1 :=
    hstep hM h4 (hd 4 le_rfl) fun x hx ↦ by
      have h5 := hC x hx
      rw [Real.norm_eq_abs] at h5
      simpa [M] using h5.trans (le_max_left C 0)
  have b3 : ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 3 f x| ≤ M * |x| ^ 2 :=
    hstep hM h3 (hd 3 (by decide)) b4
  have b2 : ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 2 f x| ≤ M * |x| ^ 3 :=
    hstep hM h2 (hd 2 (by decide)) b3
  have b1 : ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv 1 f x| ≤ M * |x| ^ 4 :=
    hstep hM h1 (hd 1 (by decide)) b2
  have b0 : ∀ x ∈ Icc (-1 : ℝ) 1, |f x| ≤ M * |x| ^ 5 :=
    hstep hM h0 (hd 0 (by decide)) b1
  refine IsBigO.of_bound M ?_
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with x hx
  simpa [Real.norm_eq_abs, abs_pow] using b0 x hx

/-- Fifth-order asymptotic expansion `(5.19)`:
`W(x) = b x + c x³ + O(x⁵)` as `x → 0⁺` for every half-line static solution `W`, with
`b = derivWithin W (Ici 0) 0` and `c = iteratedDeriv 3 (oddExtend W) 0 / 6`. -/
theorem IsHalfLineStaticSol.asymptotic_fifth_order_zero {W : ℝ → ℝ}
    (hW : IsHalfLineStaticSol W) :
    let b := derivWithin W (Ici 0) 0
    let c := iteratedDeriv 3 (oddExtend W) 0 / 6
    (fun x ↦ W x - (b * x + c * x ^ 3)) =O[𝓝[≥] (0 : ℝ)] fun x ↦ x ^ 5 := by
  intro b c
  let U := oddExtend W
  have hU_top : ContDiff ℝ (⊤ : ℕ∞) U := hW.contDiff_oddExtend_top
  have hU_5 : ContDiff ℝ 5 U := hU_top.of_le (by simp)
  have hU_odd : ∀ x, U (-x) = -U x := oddExtend_neg (hls_zero hW)
  let f : ℝ → ℝ := fun x ↦ U x - (b * x + c * x ^ 3)
  have hf_top : ContDiff ℝ (⊤ : ℕ∞) f := hU_top.sub
    ((contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 3)))
  have hf_5 : ContDiff ℝ 5 f := hf_top.of_le (by simp)
  have hpoly_derivs :
      let P : ℝ → ℝ := fun x ↦ b * x + c * x ^ 3
      P 0 = 0 ∧ iteratedDeriv 1 P 0 = b ∧ iteratedDeriv 2 P 0 = 0 ∧
        iteratedDeriv 3 P 0 = 6 * c ∧ iteratedDeriv 4 P 0 = 0 := by
    intro P
    have hp1 : iteratedDeriv 1 P = fun x ↦ b + 3 * c * x ^ 2 := funext fun x ↦ by
      rw [iteratedDeriv_one]
      exact (((hasDerivAt_id' x).const_mul b).add
        (((hasDerivAt_pow 3 x).const_mul c))).congr_deriv (by ring) |>.deriv
    have hp2 : iteratedDeriv 2 P = fun x ↦ 6 * c * x := funext fun x ↦ by
      rw [iteratedDeriv_succ, hp1]
      exact ((hasDerivAt_const x b).add
        (((hasDerivAt_pow 2 x).const_mul (3 * c)))).congr_deriv (by ring) |>.deriv
    have hp3 : iteratedDeriv 3 P = fun _ ↦ 6 * c := funext fun x ↦ by
      rw [iteratedDeriv_succ, hp2]
      exact ((hasDerivAt_id' x).const_mul (6 * c)).congr_deriv (by ring) |>.deriv
    have hp4 : iteratedDeriv 4 P = fun _ ↦ 0 := funext fun x ↦ by
      rw [iteratedDeriv_succ, hp3, deriv_const]
    refine ⟨by simp [P], ?_, ?_, ?_, ?_⟩ <;> simp [hp1, hp2, hp3, hp4]
  have hf_iter : ∀ n : ℕ, iteratedDeriv n f 0 =
      iteratedDeriv n U 0 - iteratedDeriv n (fun x ↦ b * x + c * x ^ 3) 0 := fun n ↦
    iteratedDeriv_sub (hU_top.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      ((contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 3))).contDiffAt
  have hb_eq : iteratedDeriv 1 U 0 = b := by
    rw [iteratedDeriv_one]
    have hdU : HasDerivAt U (deriv U 0) 0 := (hU_5.differentiable (by decide) 0).hasDerivAt
    have hdW : HasDerivWithinAt W (deriv U 0) (Ici 0) 0 :=
      hdU.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (oddExtend_of_nonneg W hy).symm)
        (mem_Ici.mpr le_rfl)
    exact (hdW.derivWithin (uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl))).symm
  have h0 : f 0 = 0 := by simp [f, U, hls_zero hW]
  have h1 : iteratedDeriv 1 f 0 = 0 := by
    rw [hf_iter 1, hb_eq, hpoly_derivs.2.1, sub_self]
  have h2 : iteratedDeriv 2 f 0 = 0 := by
    rw [hf_iter 2, iteratedDeriv_odd_even_zero hU_top hU_odd 1, hpoly_derivs.2.2.1, sub_self]
  have h3 : iteratedDeriv 3 f 0 = 0 := by
    rw [hf_iter 3, hpoly_derivs.2.2.2.1]; dsimp [c]; ring
  have h4 : iteratedDeriv 4 f 0 = 0 := by
    rw [hf_iter 4, iteratedDeriv_odd_even_zero hU_top hU_odd 2, hpoly_derivs.2.2.2.2, sub_self]
  have hbig := (isBigO_pow_five_of_iteratedDeriv_zero hf_5 h0 h1 h2 h3 h4).mono
    (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
  refine hbig.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
    dsimp [f, U]; rw [oddExtend_of_nonneg W hx]) EventuallyEq.rfl

/-- Concrete witness for the finite asymptotic derivative limit `(5.13)`: on the monotone profile
`V(x) = (1 / 2) W₁(x)` satisfying `V(0) = 0` and `V(x) → 1 / 2`, the right-hand side of
`(5.11)` multiplied by `C(x)²` converges to `(1 - (1/2)²) (1/2) = 3 / 8`. -/
theorem line516_tail_limit_witness :
    let V : ℝ → ℝ := fun x ↦ (1 / 2) * extW1 x
    V 0 = 0 ∧ StrictMono V ∧ Tendsto V atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun x ↦ extC x ^ 2 * ∫ y in Ioi x, (1 - V y ^ 2) * V y / extC y ^ 2)
        atTop (𝓝 (3 / 8)) := by
  intro V
  have hV0 : V 0 = 0 := by simp [V]
  have hV_mono : StrictMono V := fun x y hxy ↦ by
    dsimp [V]; linarith [strictMono_extW1 hxy]
  have hV_lim : Tendsto V atTop (𝓝 (1 / 2)) := by
    simpa [V] using tendsto_extW1_atTop.const_mul (1 / 2 : ℝ)
  refine ⟨hV0, hV_mono, hV_lim, ?_⟩
  have hcont_num : Continuous (fun y ↦ (1 - V y ^ 2) * V y) := by
    have hcV : Continuous V := (contDiff_extW1 (n := 0)).continuous.const_mul (1 / 2)
    exact (continuous_const.sub (hcV.pow 2)).mul hcV
  have hint : ∀ x : ℝ, IntegrableOn (fun y ↦ (1 - V y ^ 2) * V y / extC y ^ 2) (Ioi x) :=
    fun x ↦ by
    refine integrable_inv_extC_sq.integrableOn.mono' ?_ ?_
    · exact (hcont_num.div (continuous_extC.pow 2)
        fun y ↦ pow_ne_zero 2 (extC_pos y).ne').aestronglyMeasurable.restrict
    · rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with y _
      have habs : |V y| ≤ 1 / 2 := by
        dsimp [V]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [(abs_extW1_lt_one y).le]
      have h1 : |1 - V y ^ 2| ≤ 1 := by
        have : V y ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (V y)]
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (V y)]
      have hmul : |1 - V y ^ 2| * |V y| ≤ 1 := by
        calc |1 - V y ^ 2| * |V y| ≤ 1 * |V y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ 1 := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos (extC_pos y))]
      exact (div_le_div_of_nonneg_right hmul (sq_nonneg _)).trans_eq (one_div _)
  let F : ℝ → ℝ := fun x ↦ extC x ^ 2 * ∫ y in Ioi x, (1 - V y ^ 2) * V y / extC y ^ 2
  have h1_exp : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf_lim : Tendsto (fun y ↦ (1 - V y ^ 2) * V y) atTop (𝓝 (3 / 8)) := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hV_lim.pow 2)).mul hV_lim
    convert hlim using 2; norm_num
  obtain ⟨M1, hM1⟩ := (Metric.tendsto_atTop.mp hf_lim) (ε / 4) (by positivity)
  obtain ⟨M2, hM2⟩ := (Metric.tendsto_atTop.mp h1_exp) (1 / 2) (by norm_num)
  obtain ⟨M3, hM3⟩ := (Metric.tendsto_atTop.mp (Real.tendsto_exp_atBot.comp
    tendsto_neg_atTop_atBot)) (ε / 4) (by positivity)
  refine ⟨max M1 (max M2 M3), fun x hx ↦ ?_⟩
  have hx1 : M1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : M2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : M3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hC2_pos : 0 < extC x ^ 2 := sq_pos_of_pos (extC_pos x)
  have hint_c : IntegrableOn (fun y ↦ (3 / 8 : ℝ) * (extC y ^ 2)⁻¹) (Ioi x) :=
    (integrable_inv_extC_sq.const_mul (3 / 8 : ℝ)).integrableOn
  have hsub : (∫ y in Ioi x, (1 - V y ^ 2) * V y / extC y ^ 2) -
      (3 / 8 : ℝ) * ∫ y in Ioi x, (extC y ^ 2)⁻¹ =
      ∫ y in Ioi x, ((1 - V y ^ 2) * V y - 3 / 8) / extC y ^ 2 := by
    rw [← integral_const_mul, ← integral_sub (hint x) hint_c]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_; ring
  have hbd_int : |∫ y in Ioi x, ((1 - V y ^ 2) * V y - 3 / 8) / extC y ^ 2| ≤
      (ε / 4) * ∫ y in Ioi x, (extC y ^ 2)⁻¹ := by
    calc |∫ y in Ioi x, ((1 - V y ^ 2) * V y - 3 / 8) / extC y ^ 2|
        = ‖∫ y in Ioi x, ((1 - V y ^ 2) * V y - 3 / 8) / extC y ^ 2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in Ioi x, ‖((1 - V y ^ 2) * V y - 3 / 8) / extC y ^ 2‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioi x, (ε / 4) * (extC y ^ 2)⁻¹ := by
          refine setIntegral_mono_on
            (((hint x).sub hint_c).congr_fun (fun _ _ ↦ by rw [Pi.sub_apply]; ring)
              measurableSet_Ioi).norm
            (integrable_inv_extC_sq.const_mul (ε / 4)).integrableOn
            measurableSet_Ioi fun y hy ↦ ?_
          have hfy := (hM1 y (hx1.trans hy.le)).le; rw [Real.dist_eq] at hfy
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (extC_pos y)), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hfy (inv_nonneg.mpr (sq_nonneg _))
      _ = (ε / 4) * ∫ y in Ioi x, (extC y ^ 2)⁻¹ := integral_const_mul _ _
  have h1e_le : 1 + Real.exp (-x) ≤ 3 / 2 := by
    have := hM2 x hx2; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  have hterm1 : |F x - (3 / 8 : ℝ) * (1 + Real.exp (-x))| ≤ (ε / 4) * (3 / 2) := by
    dsimp [F]
    rw [← extC_sq_mul_setIntegral_Ioi_inv_extC_sq x, mul_left_comm (3 / 8 : ℝ), ← mul_sub,
      abs_mul, abs_of_pos hC2_pos, hsub]
    calc extC x ^ 2 * |∫ y in Ioi x, ((1 - V y ^ 2) * V y - 3 / 8) / extC y ^ 2|
        ≤ extC x ^ 2 * ((ε / 4) * ∫ y in Ioi x, (extC y ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hbd_int hC2_pos.le
      _ = (ε / 4) * (1 + Real.exp (-x)) := by
          rw [← extC_sq_mul_setIntegral_Ioi_inv_extC_sq x]; ring
      _ ≤ (ε / 4) * (3 / 2) := mul_le_mul_of_nonneg_left h1e_le (by positivity)
  have hterm2 : |(3 / 8 : ℝ) * Real.exp (-x)| < ε / 4 := by
    have he := hM3 x hx3
    dsimp only [Function.comp_def] at he
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at he
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8), abs_of_pos (Real.exp_pos _)]
    linarith
  rw [Real.dist_eq]
  have htri := abs_add_le (F x - (3 / 8 : ℝ) * (1 + Real.exp (-x))) ((3 / 8 : ℝ) * Real.exp (-x))
  have heq : F x - (3 / 8 : ℝ) * (1 + Real.exp (-x)) + (3 / 8 : ℝ) * Real.exp (-x) =
      F x - 3 / 8 := by ring
  rw [heq] at htri
  linarith

end MinimizerExtensionAndErratum

end Papers.arxiv_2012_12452
