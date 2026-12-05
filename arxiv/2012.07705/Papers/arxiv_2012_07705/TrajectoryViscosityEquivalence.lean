/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Adriano Festa, Luciano
   Marzufero, "A hybrid control framework for an optimal visiting problem", arXiv:2012.07705v1,
   https://arxiv.org/abs/2012.07705, DOI: https://doi.org/10.1016/j.ifacol.2021.08.505. Original
   paper copyright (c) 2020 Fabio Bagagiolo, Adriano Festa, Luciano Marzufero, licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2012_07705.DriftSubsolutionDPP

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Viscosity Supersolution Sufficiency and Full Equivalence (Lemma 2.2)

Supersolution sufficiency `(iii) → (i)` and full three-way equivalence `[(i), (ii), (iii)].TFAE`
for Lemma 2.2 (`\label{proput}`, lines 913–931) of Bagagiolo, Festa, and Marzufero
(`arXiv:2012.07705v1`):
1. **Viscosity supersolution sufficiency `(iii) → (i)`
   (`satisfiesDriftDPPOn_of_isDriftHJSupersolutionOn`)**:
   every `u \in \mathrm{BUC}(\Omega \times [0, T])` satisfying
   `\partial_t u - \lambda u - H(x, t, \nabla_x u) \ge 0` in the viscosity sense on
   `\Omega \times (0, T)` satisfies `SatisfiesDriftDPPOn A f ℓ T «λ» Ω u`.
2. **Full three-way equivalence on `\Omega \times (0, T)`
   (`tfae_dppInequalityOn_isDriftHJSubsolutionOn_isDriftHJSupersolutionOn`)**:
   on `\Omega \times (0, T)`, `(i)` trajectory dynamic programming monotonicity, `(ii)` the
   viscosity subsolution inequality, and `(iii)` the viscosity supersolution inequality are
   mutually equivalent.
3. **Initial-boundary counterexample (`not_isDriftHJSupersolutionOn_Ico_of_dppInequalityOn`)**:
   at `t = 0`, `SatisfiesDriftDPPOn` does not imply `IsDriftHJSupersolutionOn` on
   `\Omega \times [0, T)`.

## Main declarations

* `satisfiesDriftDPPOn_of_isDriftHJSupersolutionOn`
* `tfae_dppInequalityOn_isDriftHJSubsolutionOn_isDriftHJSupersolutionOn`
* `not_isDriftHJSupersolutionOn_Ico_of_dppInequalityOn`

## Source correspondence

From `IFACProc_definitiva.tex` (`arXiv:2012.07705v1`, Section 2.3):
* Lemma 2.2 (`\label{proput}`, lines 913–931): `satisfiesDriftDPPOn_of_isDriftHJSupersolutionOn`,
  `tfae_dppInequalityOn_isDriftHJSubsolutionOn_isDriftHJSupersolutionOn`.
* Initial-time boundary `t = 0` nuance: `not_isDriftHJSupersolutionOn_Ico_of_dppInequalityOn`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2012_07705

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

section TrajectoryViscosityEquivalence

variable {d m : ℕ}

private lemma constControl_dpp_of_frozen_viscosity_min {A : Set (Euc m)}
    {f : Euc d → Euc m → Euc d} {ℓ : Euc d → Euc m → ℝ → ℝ} {T «λ» s τ : ℝ}
    {Ω : Set (Euc d)} {u : Euc d → ℝ → ℝ} {x_s : Euc d} {a : Euc m}
    (hΩ : IsOpen Ω)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ b ∈ A, ‖f x b - f y b‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hu_buc : IsBoundedUniformContinuousOn (Ω ×ˢ Set.Icc 0 T) (Function.uncurry u))
    (ha : a ∈ A) (hs0 : 0 ≤ s) (hsτ : s < τ) (hτT : τ < T)
    (hy_mem : ∀ r ∈ Set.Icc s τ, trajectory f T x_s s (constControl a) r ∈ Ω)
    (h_frozen : ∀ (x₀ : Euc d) (_hx₀ : x₀ ∈ Ω) (r₀ : ℝ) (_hr₀ : r₀ ∈ Set.Ioo s τ)
      (ψ : Euc d → ℝ → ℝ), ContDiffAt ℝ 1 (Function.uncurry ψ) (x₀, r₀) →
      IsLocalMinOn (fun q : Euc d × ℝ ↦
        Real.exp (-«λ» * (q.2 - s)) * u q.1 q.2 +
          (∫ ζ in s..q.2, Real.exp (-«λ» * (ζ - s)) *
            ℓ (trajectory f T x_s s (constControl a) ζ) a ζ) - ψ q.1 q.2)
        (Ω ×ˢ Set.Ioo s τ) (x₀, r₀) →
      -deriv (fun r ↦ ψ x₀ r) r₀ - inner ℝ (f x₀ a) (gradient (fun x ↦ ψ x r₀) x₀) ≤
        Real.exp (-«λ» * (r₀ - s)) *
          (ℓ x₀ a r₀ - ℓ (trajectory f T x_s s (constControl a) r₀) a r₀)) :
    u x_s s ≤
      (∫ ζ in s..τ, Real.exp (-«λ» * (ζ - s)) *
        ℓ (trajectory f T x_s s (constControl a) ζ) a ζ) +
      Real.exp (-«λ» * (τ - s)) * u (trajectory f T x_s s (constControl a) τ) τ := by
  by_contra hnot
  push Not at hnot
  let α := constControl a
  have hα : α ∈ admissibleControls A := constControl_mem_admissibleControls ha
  let y := trajectory f T x_s s α
  have hy_cont : ContinuousOn y (Set.Icc s τ) :=
    (continuousOn_trajectory (x := x_s) hf_cont hf_bdd hf_lip hs0 (hsτ.le.trans hτT.le) hα).mono
      (Set.Icc_subset_Icc_right hτT.le)
  have hℓ_y_cont : ContinuousOn (fun ζ : ℝ ↦ Real.exp (-«λ» * (ζ - s)) * ℓ (y ζ) a ζ)
      (Set.Icc s τ) := by
    have hexp : ContinuousOn (fun ζ : ℝ ↦ Real.exp (-«λ» * (ζ - s))) (Set.Icc s τ) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    have hℓ_y : ContinuousOn (fun ζ : ℝ ↦ ℓ (y ζ) a ζ) (Set.Icc s τ) :=
      hℓ_cont.comp (hy_cont.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun ζ hζ ↦ ⟨trivial, ha, hs0.trans hζ.1, hζ.2.trans hτT.le⟩
    exact hexp.mul hℓ_y
  let g : ℝ → ℝ := fun r ↦ ∫ ζ in s..r, Real.exp (-«λ» * (ζ - s)) * ℓ (y ζ) a ζ
  have hg_cont : ContinuousOn g (Set.Icc s τ) := by
    rw [← Set.uIcc_of_le hsτ.le]
    exact intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le hsτ.le]; exact hℓ_y_cont.integrableOn_Icc)
  let v : Euc d → ℝ → ℝ := fun x r ↦ Real.exp (-«λ» * (r - s)) * u x r + g r
  have hv_s : v x_s s = u x_s s := by simp [v, g]
  have hv_τ : v (y τ) τ =
      (∫ ζ in s..τ, Real.exp (-«λ» * (ζ - s)) * ℓ (y ζ) a ζ) +
        Real.exp (-«λ» * (τ - s)) * u (y τ) τ := by
    dsimp [v, g, y, α]; ring
  obtain ⟨η, hη_def⟩ : ∃ r, r = v x_s s - v (y τ) τ := ⟨_, rfl⟩
  have hη_pos : 0 < η := by linarith only [hnot, hv_s, hv_τ, hη_def]
  obtain ⟨γ, hγ_def⟩ : ∃ r, r = η / (2 * (τ - s)) := ⟨_, rfl⟩
  have hγ_pos : 0 < γ := hγ_def ▸ div_pos hη_pos (by linarith only [hsτ])
  have hγ_span : γ * (τ - s) = η / 2 := by
    rw [hγ_def]; field_simp [(sub_pos.mpr hsτ).ne']
  obtain ⟨K, δ, hδ_pos, hK_comp, hK_sub, hK_ball⟩ :=
    exists_compact_nbhd_of_image_Icc hΩ hsτ.le hy_cont hy_mem
  obtain ⟨y_ext, hy_ext_eq, hy_ext_deriv⟩ :=
    exists_twoSided_constTrajectory hf_cont hf_bdd hf_lip ha hs0 hsτ.le hτT.le
  obtain ⟨L, hL_pos, hL_lip⟩ := hf_lip
  have hv_cont : ContinuousOn (Function.uncurry v) (Ω ×ˢ Set.Icc s τ) := by
    have hu_sub : ContinuousOn (Function.uncurry u) (Ω ×ˢ Set.Icc s τ) :=
      hu_buc.continuousOn.mono (Set.prod_mono Subset.rfl (Set.Icc_subset_Icc hs0 hτT.le))
    have hexp_c : ContinuousOn (fun q : Euc d × ℝ ↦ Real.exp (-«λ» * (q.2 - s)))
        (Ω ×ˢ Set.Icc s τ) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_snd.sub continuous_const))).continuousOn
    have hg_c : ContinuousOn (fun q : Euc d × ℝ ↦ g q.2) (Ω ×ˢ Set.Icc s τ) :=
      hg_cont.comp continuousOn_snd fun _ hq ↦ hq.2
    exact (hexp_c.mul hu_sub).add hg_c
  have hvy_cont : ContinuousOn (fun r ↦ v (y r) r) (Set.Icc s τ) :=
    hv_cont.comp (hy_cont.prodMk continuousOn_id) fun r hr ↦ ⟨hy_mem r hr, hr⟩
  have hvy_at_τ : ContinuousWithinAt (fun r ↦ v (y r) r) (Set.Iic τ) τ :=
    (hvy_cont τ (right_mem_Icc.mpr hsτ.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hsτ)
  obtain ⟨δ_v, hδ_v_pos, hδ_v⟩ := Metric.mem_nhdsWithin_iff.mp
    (hvy_at_τ (Metric.ball_mem_nhds _ (show 0 < η / 8 by positivity)))
  obtain ⟨δ₁, hδ₁_def⟩ : ∃ r, r = min ((τ - s) / 3) (δ_v / 2) := ⟨_, rfl⟩
  have hδ₁_pos : 0 < δ₁ := hδ₁_def ▸ lt_min (by linarith only [hsτ]) (by linarith only [hδ_v_pos])
  have hδ₁_span : δ₁ < (τ - s) / 2 :=
    (hδ₁_def ▸ min_le_left _ _).trans_lt (by linarith only [hsτ])
  have hδ₁_dv : δ₁ < δ_v := (hδ₁_def ▸ min_le_right _ _).trans_lt (by linarith only [hδ_v_pos])
  have hvy_δ₁ : v (y (τ - δ₁)) (τ - δ₁) ≤ v (y τ) τ + η / 8 := by
    have hdist : dist (τ - δ₁) τ < δ_v := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ₁_pos]; exact hδ₁_dv
    have hm := hδ_v ⟨hdist, sub_le_self τ hδ₁_pos.le⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hm
    linarith only [(abs_lt.mp hm).2]
  obtain ⟨μ, hμ_def⟩ : ∃ r, r = (η / 8) * δ₁ := ⟨_, rfl⟩
  have hμ_pos : 0 < μ := hμ_def ▸ mul_pos (by positivity) hδ₁_pos
  have hμ_div : μ / δ₁ = η / 8 := by rw [hμ_def]; field_simp [hδ₁_pos.ne']
  have hval_p₁ : v (y (τ - δ₁)) (τ - δ₁) + γ * (τ - δ₁ - s) + μ / δ₁ ≤ v x_s s - η / 4 := by
    have hγ_δ₁ : γ * (τ - δ₁ - s) ≤ η / 2 := by
      calc γ * (τ - δ₁ - s) ≤ γ * (τ - s) :=
            mul_le_mul_of_nonneg_left (by linarith only [hδ₁_pos]) hγ_pos.le
        _ = η / 2 := hγ_span
    linarith only [hvy_δ₁, hγ_δ₁, hμ_div, hη_def]
  have hv_K_cont : ContinuousOn (Function.uncurry v) (K ×ˢ Set.Icc s τ) :=
    hv_cont.mono (Set.prod_mono hK_sub Subset.rfl)
  obtain ⟨mv_raw, hmv_raw⟩ := (hK_comp.prod isCompact_Icc).bddBelow_image hv_K_cont
  obtain ⟨mv, hmv_def⟩ : ∃ r, r = min mv_raw (v x_s s - η) := ⟨_, rfl⟩
  have hmv_le_v : ∀ x ∈ K, ∀ r ∈ Set.Icc s τ, mv ≤ v x r := fun x hx r hr ↦
    (hmv_def ▸ min_le_left _ _).trans (hmv_raw ⟨(x, r), ⟨hx, hr⟩, rfl⟩)
  have hmv_le : mv ≤ v x_s s - η := hmv_def ▸ min_le_right _ _
  have hmv_lt : 0 < v x_s s - mv := by linarith only [hmv_le, hη_pos]
  obtain ⟨η₀, hη₀_def⟩ : ∃ r, r = min (δ₁ / 2) (μ / (v x_s s - mv + 1)) := ⟨_, rfl⟩
  have hη₀_pos : 0 < η₀ :=
    hη₀_def ▸ lt_min (half_pos hδ₁_pos) (div_pos hμ_pos (by linarith only [hmv_lt]))
  have hη₀_δ₁ : η₀ < δ₁ := (hη₀_def ▸ min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hη₀_bar : v x_s s ≤ mv + μ / η₀ := by
    have h1 : η₀ ≤ μ / (v x_s s - mv + 1) := hη₀_def ▸ min_le_right _ _
    have h2 : v x_s s - mv + 1 ≤ μ / η₀ := (le_div_iff₀' hη₀_pos).mpr
      ((le_div_iff₀ (by linarith only [hmv_lt])).mp h1)
    linarith only [h2]
  obtain ⟨M_exp, hM_exp_def⟩ : ∃ r, r = Real.exp (|«λ»| * (τ - s)) := ⟨_, rfl⟩
  have hM_exp_pos : 0 < M_exp := hM_exp_def ▸ Real.exp_pos _
  have hℓ_uc : UniformContinuousOn (fun q : Euc d × ℝ ↦ ℓ q.1 a q.2) (K ×ˢ Set.Icc s τ) :=
    (hK_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hℓ_cont.comp (continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd))
        fun _ hq ↦ ⟨trivial, ha, hs0.trans hq.2.1, hq.2.2.trans hτT.le⟩)
  obtain ⟨δ_ℓ, hδ_ℓ_pos, hδ_ℓ⟩ :=
    Metric.uniformContinuousOn_iff.mp hℓ_uc ((γ / 2) / M_exp)
      (div_pos (half_pos hγ_pos) hM_exp_pos)
  have hv_uc : UniformContinuousOn (Function.uncurry v) (K ×ˢ Set.Icc s τ) :=
    (hK_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous hv_K_cont
  obtain ⟨δ_vu, hδ_vu_pos, hδ_vu⟩ :=
    Metric.uniformContinuousOn_iff.mp hv_uc (η / 4) (by positivity)
  have hy_ext_uc : UniformContinuousOn y_ext (Set.Icc (s - 1 / 2) (τ + 1 / 2)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous fun r' hr' ↦
      (hy_ext_deriv r'
        ⟨by linarith only [hr'.1], by linarith only [hr'.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨δ_y, hδ_y_pos, hδ_y⟩ :=
    Metric.uniformContinuousOn_iff.mp hy_ext_uc (min (δ / 4) (min (δ_ℓ / 2) (δ_vu / 2)))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨C_pen, hC_pen_def⟩ : ∃ r, r = (v x_s s - η / 4) - mv := ⟨_, rfl⟩
  have hC_pen_pos : 0 < C_pen := by linarith only [hmv_le, hη_pos, hC_pen_def]
  obtain ⟨ρ_min, hρ_min_def⟩ :
      ∃ r, r = min (min (1 / 4) (δ_y / 2)) (min (δ / 4) (min (δ_ℓ / 2) (δ_vu / 2))) :=
    ⟨_, rfl⟩
  have hρ_min_pos : 0 < ρ_min :=
    hρ_min_def ▸ lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨ε, hε_def⟩ : ∃ r, r = (ρ_min ^ 2) / (C_pen + 1) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := hε_def ▸ div_pos (sq_pos_of_pos hρ_min_pos) (by linarith only [hC_pen_pos])
  let Ψ : Euc d × ℝ × ℝ → ℝ := fun q ↦
    v q.1 q.2.1 + (Real.exp (2 * L * (q.2.1 - s)) / ε) * ‖q.1 - y_ext q.2.2‖ ^ 2 +
      (1 / ε) * (q.2.1 - q.2.2) ^ 2 + γ * (q.2.1 - s) + μ / (τ - q.2.1)
  let C_comp : Set (Euc d × ℝ × ℝ) := K ×ˢ Set.Icc s (τ - η₀) ×ˢ Set.Icc (s - 1 / 2) (τ + 1 / 2)
  have hC_comp_compact : IsCompact C_comp :=
    hK_comp.prod (isCompact_Icc.prod isCompact_Icc)
  have hΨ_cont : ContinuousOn Ψ C_comp := by
    have hv_c : ContinuousOn (fun q : Euc d × ℝ × ℝ ↦ v q.1 q.2.1) C_comp :=
      hv_K_cont.comp (continuousOn_fst.prodMk (continuous_fst.comp continuous_snd).continuousOn)
        fun q hq ↦ by
          have hq1 : q.1 ∈ K := hq.1
          have hq2 : q.2.1 ∈ Set.Icc s (τ - η₀) := hq.2.1
          dsimp only [Function.comp_apply]
          exact ⟨hq1, hq2.1, by linarith only [hq2.2, hη₀_pos]⟩
    have hexp_c : ContinuousOn (fun q : Euc d × ℝ × ℝ ↦
        Real.exp (2 * L * (q.2.1 - s)) / ε) C_comp :=
      ((Real.continuous_exp.comp (continuous_const.mul
        ((continuous_fst.comp continuous_snd).sub continuous_const))).div_const ε).continuousOn
    have hnorm_c : ContinuousOn (fun q : Euc d × ℝ × ℝ ↦ ‖q.1 - y_ext q.2.2‖ ^ 2) C_comp := by
      have hy2 : ContinuousOn (fun q : Euc d × ℝ × ℝ ↦ y_ext q.2.2) C_comp :=
        hy_ext_uc.continuousOn.comp
          (continuous_snd.comp continuous_snd).continuousOn fun _ hq ↦ hq.2.2
      exact ((continuousOn_fst.sub hy2).norm.pow 2)
    have ht_c : ContinuousOn (fun q : Euc d × ℝ × ℝ ↦ (1 / ε) * (q.2.1 - q.2.2) ^ 2) C_comp :=
      (continuous_const.mul
        (((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).pow
          2)).continuousOn
    have hlin_c : ContinuousOn (fun q : Euc d × ℝ × ℝ ↦ γ * (q.2.1 - s)) C_comp :=
      (continuous_const.mul
        ((continuous_fst.comp continuous_snd).sub continuous_const)).continuousOn
    have hbar_c : ContinuousOn (fun q : Euc d × ℝ × ℝ ↦ μ / (τ - q.2.1)) C_comp :=
      continuousOn_const.div
        (continuous_const.sub (continuous_fst.comp continuous_snd)).continuousOn
        fun _ hq ↦ by linarith [hq.2.1.2, hη₀_pos]
    exact ((((hv_c.add (hexp_c.mul hnorm_c)).add ht_c).add hlin_c).add hbar_c)
  let p₁ : Euc d × ℝ × ℝ := (y (τ - δ₁), τ - δ₁, τ - δ₁)
  have hp₁_mem : p₁ ∈ C_comp := by
    refine ⟨hK_ball (τ - δ₁) ⟨by linarith [hδ₁_span, hsτ], by linarith [hδ₁_pos]⟩
      (Metric.mem_closedBall_self hδ_pos.le),
      ⟨by linarith [hδ₁_span, hsτ], by linarith [hη₀_δ₁]⟩,
      ⟨by linarith [hδ₁_span, hsτ], by linarith [hδ₁_pos]⟩⟩
  have hΨ_p₁ : Ψ p₁ = v (y (τ - δ₁)) (τ - δ₁) + γ * (τ - δ₁ - s) + μ / δ₁ := by
    have hy_p₁ : y_ext (τ - δ₁) = y (τ - δ₁) :=
      hy_ext_eq (τ - δ₁) ⟨by linarith [hδ₁_span, hsτ], by linarith [hδ₁_pos]⟩
    simp [Ψ, p₁, hy_p₁]
  obtain ⟨q_min, hq_min_mem, hq_min⟩ :=
    hC_comp_compact.exists_isMinOn ⟨p₁, hp₁_mem⟩ hΨ_cont
  rcases q_min with ⟨x_ε, r_ε, r'_ε⟩
  have hx_ε_K : x_ε ∈ K := hq_min_mem.1
  have hr_ε_Icc : r_ε ∈ Set.Icc s (τ - η₀) := hq_min_mem.2.1
  have hr_ε_sτ : r_ε ∈ Set.Icc s τ := ⟨hr_ε_Icc.1, by linarith [hr_ε_Icc.2, hη₀_pos]⟩
  have hr'_ε_Icc : r'_ε ∈ Set.Icc (s - 1 / 2) (τ + 1 / 2) := hq_min_mem.2.2
  have hΨ_le : Ψ (x_ε, r_ε, r'_ε) ≤ v x_s s - η / 4 := by
    have hq_ge : Ψ (x_ε, r_ε, r'_ε) ≤ Ψ p₁ := hq_min hp₁_mem
    linarith only [hval_p₁, hΨ_p₁, hq_ge]
  have hw_ge : 1 ≤ Real.exp (2 * L * (r_ε - s)) :=
    Real.one_le_exp (mul_nonneg (by linarith only [hL_pos]) (sub_nonneg.mpr hr_ε_sτ.1))
  have hpen_sum :
      (1 / ε) * ‖x_ε - y_ext r'_ε‖ ^ 2 + (1 / ε) * (r_ε - r'_ε) ^ 2 ≤ C_pen := by
    have h1 : (1 / ε) * ‖x_ε - y_ext r'_ε‖ ^ 2 ≤
        (Real.exp (2 * L * (r_ε - s)) / ε) * ‖x_ε - y_ext r'_ε‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw_ge hε_pos.le) (sq_nonneg _)
    have h2 : 0 ≤ γ * (r_ε - s) := mul_nonneg hγ_pos.le (sub_nonneg.mpr hr_ε_sτ.1)
    have h3 : 0 ≤ μ / (τ - r_ε) := div_nonneg hμ_pos.le (sub_nonneg.mpr hr_ε_sτ.2)
    have h4 := hmv_le_v x_ε hx_ε_K r_ε hr_ε_sτ
    dsimp [Ψ] at hΨ_le ⊢
    linarith only [hΨ_le, h1, h2, h3, h4, hC_pen_def]
  have htdiff_lt : |r_ε - r'_ε| < ρ_min := by
    have hsq1 : (r_ε - r'_ε) ^ 2 ≤ C_pen * ε := by
      have hnonneg : 0 ≤ (1 / ε) * ‖x_ε - y_ext r'_ε‖ ^ 2 := by positivity
      have h1 : (1 / ε) * (r_ε - r'_ε) ^ 2 ≤ C_pen := by linarith only [hpen_sum, hnonneg]
      have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
      rw [← mul_assoc, mul_one_div_cancel hε_pos.ne', one_mul] at h2
      linarith only [h2]
    have hsq2 : (r_ε - r'_ε) ^ 2 < ρ_min ^ 2 := by
      have hlt2 : C_pen * ε < ρ_min ^ 2 := by
        rw [hε_def, mul_div_assoc', div_lt_iff₀ (by linarith only [hC_pen_pos]), mul_comm C_pen,
          mul_add, mul_one]
        have hpos : 0 < ρ_min ^ 2 := sq_pos_of_pos hρ_min_pos
        linarith only [hpos]
      linarith only [hsq1, hlt2]
    rw [← sq_abs] at hsq2
    exact lt_of_pow_lt_pow_left₀ 2 hρ_min_pos.le hsq2
  have hxdiff_lt : ‖x_ε - y_ext r'_ε‖ < ρ_min := by
    have hsq1 : ‖x_ε - y_ext r'_ε‖ ^ 2 ≤ C_pen * ε := by
      have hnonneg : 0 ≤ (1 / ε) * (r_ε - r'_ε) ^ 2 := by positivity
      have h1 : (1 / ε) * ‖x_ε - y_ext r'_ε‖ ^ 2 ≤ C_pen := by linarith only [hpen_sum, hnonneg]
      have h2 := mul_le_mul_of_nonneg_left h1 hε_pos.le
      rw [← mul_assoc, mul_one_div_cancel hε_pos.ne', one_mul] at h2
      linarith only [h2]
    have hsq2 : ‖x_ε - y_ext r'_ε‖ ^ 2 < ρ_min ^ 2 := by
      have hlt2 : C_pen * ε < ρ_min ^ 2 := by
        rw [hε_def, mul_div_assoc', div_lt_iff₀ (by linarith only [hC_pen_pos]), mul_comm C_pen,
          mul_add, mul_one]
        have hpos : 0 < ρ_min ^ 2 := sq_pos_of_pos hρ_min_pos
        linarith only [hpos]
      linarith only [hsq1, hlt2]
    exact lt_of_pow_lt_pow_left₀ 2 hρ_min_pos.le hsq2
  have hxy_close : ‖x_ε - y r_ε‖ < min (δ / 2) (min δ_ℓ δ_vu) := by
    have htd_dy : dist r'_ε r_ε < δ_y := by
      rw [Real.dist_eq, abs_sub_comm]
      have hρ_le1 : ρ_min ≤ min (1 / 4) (δ_y / 2) := hρ_min_def ▸ min_le_left _ _
      have hρ_le2 : min (1 / 4) (δ_y / 2) ≤ δ_y / 2 := min_le_right _ _
      linarith only [htdiff_lt, hρ_le1, hρ_le2, hδ_y_pos]
    have hydiff : ‖y_ext r'_ε - y r_ε‖ < min (δ / 4) (min (δ_ℓ / 2) (δ_vu / 2)) := by
      have hy_eq_rε : y r_ε = y_ext r_ε := (hy_ext_eq r_ε hr_ε_sτ).symm
      rw [hy_eq_rε, ← dist_eq_norm]
      exact hδ_y r'_ε hr'_ε_Icc r_ε
        ⟨by linarith only [hr_ε_sτ.1], by linarith only [hr_ε_sτ.2]⟩ htd_dy
    have hρ1 : ρ_min ≤ min (δ / 4) (min (δ_ℓ / 2) (δ_vu / 2)) := hρ_min_def ▸ min_le_right _ _
    have hρ_δ : min (δ / 4) (min (δ_ℓ / 2) (δ_vu / 2)) ≤ δ / 4 :=
      min_le_left (δ / 4) (min (δ_ℓ / 2) (δ_vu / 2))
    have hρ_r : min (δ / 4) (min (δ_ℓ / 2) (δ_vu / 2)) ≤ min (δ_ℓ / 2) (δ_vu / 2) :=
      min_le_right (δ / 4) (min (δ_ℓ / 2) (δ_vu / 2))
    have hρ_ℓ : min (δ_ℓ / 2) (δ_vu / 2) ≤ δ_ℓ / 2 := min_le_left (δ_ℓ / 2) (δ_vu / 2)
    have hρ_vu : min (δ_ℓ / 2) (δ_vu / 2) ≤ δ_vu / 2 := min_le_right (δ_ℓ / 2) (δ_vu / 2)
    have hydiff_δ : ‖y_ext r'_ε - y r_ε‖ < δ / 4 := hydiff.trans_le hρ_δ
    have hydiff_ℓ : ‖y_ext r'_ε - y r_ε‖ < δ_ℓ / 2 := hydiff.trans_le (hρ_r.trans hρ_ℓ)
    have hydiff_vu : ‖y_ext r'_ε - y r_ε‖ < δ_vu / 2 := hydiff.trans_le (hρ_r.trans hρ_vu)
    have hxdiff_δ : ‖x_ε - y_ext r'_ε‖ < δ / 4 := hxdiff_lt.trans_le (hρ1.trans hρ_δ)
    have hxdiff_ℓ : ‖x_ε - y_ext r'_ε‖ < δ_ℓ / 2 := hxdiff_lt.trans_le (hρ1.trans (hρ_r.trans hρ_ℓ))
    have hxdiff_vu : ‖x_ε - y_ext r'_ε‖ < δ_vu / 2 :=
      hxdiff_lt.trans_le (hρ1.trans (hρ_r.trans hρ_vu))
    have htri := norm_sub_le_norm_sub_add_norm_sub x_ε (y_ext r'_ε) (y r_ε)
    refine lt_min ?_ (lt_min ?_ ?_)
    · linarith only [htri, hxdiff_δ, hydiff_δ]
    · linarith only [htri, hxdiff_ℓ, hydiff_ℓ]
    · linarith only [htri, hxdiff_vu, hydiff_vu]
  rcases eq_or_lt_of_le hr_ε_Icc.1 with hr_ε_eq | hr_ε_gt
  · rw [← hr_ε_eq] at hΨ_le hxy_close
    have hpen1 : 0 ≤ (Real.exp (2 * L * (s - s)) / ε) * ‖x_ε - y_ext r'_ε‖ ^ 2 := by positivity
    have hpen2 : 0 ≤ (1 / ε) * (s - r'_ε) ^ 2 := by positivity
    have hbar_nn : 0 ≤ μ / (τ - s) := div_nonneg hμ_pos.le (sub_nonneg.mpr hsτ.le)
    have hdist_v : dist (x_ε, s) (x_s, s) < δ_vu := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hy_init : y s = x_s := trajectory_initial _ _ _ _ _
      rw [hy_init] at hxy_close
      exact lt_of_lt_of_le hxy_close ((min_le_right _ _).trans (min_le_right _ _))
    have hy_init : y s = x_s := trajectory_initial _ _ _ _ _
    have hxs_mem_K : x_s ∈ K := by
      rw [← hy_init]
      exact hK_ball s (left_mem_Icc.mpr hsτ.le) (Metric.mem_closedBall_self hδ_pos.le)
    have hv_close := hδ_vu (x_ε, s) ⟨hx_ε_K, left_mem_Icc.mpr hsτ.le⟩ (x_s, s)
      ⟨hxs_mem_K, left_mem_Icc.mpr hsτ.le⟩ hdist_v
    rw [Real.dist_eq, Function.uncurry, Function.uncurry] at hv_close
    have hv_lo := (abs_lt.mp hv_close).1
    dsimp [Ψ] at hΨ_le
    linarith only [hΨ_le, hpen1, hpen2, hbar_nn, hv_lo, hη_pos]
  · have hr'_ε_oo_half : r'_ε ∈ Set.Ioo (s - 1 / 2) (τ + 1 / 2) := by
      have h1 : |r_ε - r'_ε| < 1 / 4 :=
        htdiff_lt.trans_le ((hρ_min_def ▸ min_le_left _ _).trans (min_le_left _ _))
      rw [abs_lt] at h1
      exact ⟨by linarith only [hr_ε_sτ.1, h1.2], by linarith only [hr_ε_sτ.2, h1.1]⟩
    have hr'_ε_oo : r'_ε ∈ Set.Ioo (s - 1) (τ + 1) :=
      ⟨by linarith only [hr'_ε_oo_half.1], by linarith only [hr'_ε_oo_half.2]⟩
    have hx_ε_mem : x_ε ∈ Ω := hK_sub hx_ε_K
    have hr_ε_oo : r_ε ∈ Set.Ioo s τ := ⟨hr_ε_gt, by linarith only [hr_ε_Icc.2, hη₀_pos]⟩
    have hr'_deriv0 :
        (2 * Real.exp (2 * L * (r_ε - s)) / ε) *
          inner ℝ (x_ε - y_ext r'_ε) (f (y_ext r'_ε) a) +
        (2 / ε) * (r_ε - r'_ε) = 0 := by
      let h_r' : ℝ → ℝ := fun r' ↦
        (Real.exp (2 * L * (r_ε - s)) / ε) * ‖x_ε - y_ext r'‖ ^ 2 +
          (1 / ε) * (r_ε - r') ^ 2
      have hd_hr' : HasDerivAt h_r'
          (-((2 * Real.exp (2 * L * (r_ε - s)) / ε) *
              inner ℝ (x_ε - y_ext r'_ε) (f (y_ext r'_ε) a) +
            (2 / ε) * (r_ε - r'_ε))) r'_ε := by
        have hd1 : HasDerivAt (fun r' ↦ x_ε - y_ext r') (-f (y_ext r'_ε) a) r'_ε :=
          (hy_ext_deriv r'_ε hr'_ε_oo).const_sub x_ε
        have hd2 : HasDerivAt (fun r' ↦ ‖x_ε - y_ext r'‖ ^ 2)
            (2 * inner ℝ (x_ε - y_ext r'_ε) (-f (y_ext r'_ε) a)) r'_ε := by
          simpa [real_inner_comm] using hd1.norm_sq
        have hd3 : HasDerivAt (fun r' ↦ (r_ε - r') ^ 2) (2 * (r_ε - r'_ε) * (-1)) r'_ε := by
          have hsub : HasDerivAt (fun r' ↦ r_ε - r') (-1) r'_ε :=
            (hasDerivAt_id r'_ε).const_sub r_ε
          exact ((hsub.mul hsub).congr_of_eventuallyEq
            (Filter.EventuallyEq.of_eq (by ext r'; simp [sq]))).congr_deriv (by ring)
        have hd_tot := (hd2.const_mul (Real.exp (2 * L * (r_ε - s)) / ε)).add
          (hd3.const_mul (1 / ε))
        refine hd_tot.congr_deriv ?_
        rw [inner_neg_right]; ring
      have hmin_r' : IsLocalMin h_r' r'_ε := by
        filter_upwards [Ioo_mem_nhds hr'_ε_oo_half.1 hr'_ε_oo_half.2] with r' hr'
        have hmem_r' : (x_ε, r_ε, r') ∈ C_comp := ⟨hx_ε_K, hr_ε_Icc, Set.Ioo_subset_Icc_self hr'⟩
        have hcmp := hq_min hmem_r'
        dsimp [Ψ, h_r'] at hcmp ⊢
        linarith only [hcmp]
      have hneg0 : -((2 * Real.exp (2 * L * (r_ε - s)) / ε) *
          inner ℝ (x_ε - y_ext r'_ε) (f (y_ext r'_ε) a) +
        (2 / ε) * (r_ε - r'_ε)) = 0 := hd_hr'.deriv ▸ hmin_r'.deriv_eq_zero
      linarith only [hneg0]
    let ψ : Euc d → ℝ → ℝ := fun x r ↦
      -((Real.exp (2 * L * (r - s)) / ε) * ‖x - y_ext r'_ε‖ ^ 2 +
        (1 / ε) * (r - r'_ε) ^ 2 + γ * (r - s) + μ / (τ - r))
    have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (x_ε, r_ε) := by
      have hexp : ContDiff ℝ 1 (fun q : Euc d × ℝ ↦ Real.exp (2 * L * (q.2 - s)) / ε) :=
        (Real.contDiff_exp.comp
          (contDiff_const.mul (contDiff_snd.sub contDiff_const))).div_const ε
      have hnorm : ContDiff ℝ 1 (fun q : Euc d × ℝ ↦ ‖q.1 - y_ext r'_ε‖ ^ 2) :=
        ContDiff.norm_sq (𝕜 := ℝ) (contDiff_fst.sub contDiff_const)
      have ht2 : ContDiff ℝ 1 (fun q : Euc d × ℝ ↦ (1 / ε) * (q.2 - r'_ε) ^ 2) :=
        contDiff_const.mul ((contDiff_snd.sub contDiff_const).pow 2)
      have hlin : ContDiff ℝ 1 (fun q : Euc d × ℝ ↦ γ * (q.2 - s)) :=
        contDiff_const.mul (contDiff_snd.sub contDiff_const)
      have hbar : ContDiffAt ℝ 1 (fun q : Euc d × ℝ ↦ μ / (τ - q.2)) (x_ε, r_ε) :=
        contDiffAt_const.div (contDiff_const.sub contDiff_snd).contDiffAt
          (sub_pos.mpr hr_ε_oo.2).ne'
      exact (((((hexp.mul hnorm).add ht2).add hlin).contDiffAt).add hbar).neg
    have hmin_xr : IsLocalMinOn (fun q : Euc d × ℝ ↦ v q.1 q.2 - ψ q.1 q.2)
        (Ω ×ˢ Set.Ioo s τ) (x_ε, r_ε) := by
      have hnbhd : Metric.ball x_ε (δ / 2) ×ˢ Set.Ioo s τ ∈ 𝓝[Ω ×ˢ Set.Ioo s τ] (x_ε, r_ε) :=
        nhdsWithin_le_nhds ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
          ⟨Metric.mem_ball_self (half_pos hδ_pos), hr_ε_oo⟩)
      filter_upwards [hnbhd] with q hq
      have hq_K : q.1 ∈ K := by
        apply hK_ball r_ε hr_ε_sτ
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : ‖q.1 - x_ε‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hq.1
        have h2 : ‖x_ε - y r_ε‖ < δ / 2 := lt_of_lt_of_le hxy_close (min_le_left _ _)
        have htri := norm_sub_le_norm_sub_add_norm_sub q.1 x_ε (y r_ε)
        linarith only [h1, h2, htri]
      rcases le_or_gt q.2 (τ - η₀) with hq_le | hq_large
      · have hmem_q : (q.1, q.2, r'_ε) ∈ C_comp := ⟨hq_K, ⟨hq.2.1.le, hq_le⟩, hr'_ε_Icc⟩
        have hcmp := hq_min hmem_q
        dsimp [Ψ, ψ] at hcmp ⊢
        linarith only [hcmp]
      · have hq_sτ : q.2 ∈ Set.Icc s τ := Set.Ioo_subset_Icc_self hq.2
        have hdiv_le : μ / η₀ ≤ μ / (τ - q.2) := by
          rw [div_le_div_iff₀ hη₀_pos (sub_pos.mpr hq.2.2)]
          exact mul_le_mul_of_nonneg_left (by linarith only [hq_large]) hμ_pos.le
        have hbar_gt : mv + μ / η₀ ≤ mv + μ / (τ - q.2) := add_le_add_right hdiv_le mv
        have hpen1 : 0 ≤ (Real.exp (2 * L * (q.2 - s)) / ε) * ‖q.1 - y_ext r'_ε‖ ^ 2 := by
          positivity
        have hpen2 : 0 ≤ (1 / ε) * (q.2 - r'_ε) ^ 2 := by positivity
        have hpen3 : 0 ≤ γ * (q.2 - s) := mul_nonneg hγ_pos.le (sub_nonneg.mpr hq.2.1.le)
        have hv_ge := hmv_le_v q.1 hq_K q.2 hq_sτ
        dsimp [ψ]
        dsimp [Ψ] at hΨ_le
        linarith only [hv_ge, hbar_gt, hη₀_bar, hΨ_le, hη_pos, hpen1, hpen2, hpen3]
    have hvisc := h_frozen x_ε hx_ε_mem r_ε hr_ε_oo ψ hψ_cd hmin_xr
    have hgrad_ψ : gradient (fun x ↦ ψ x r_ε) x_ε =
        -((2 * Real.exp (2 * L * (r_ε - s)) / ε) • (x_ε - y_ext r'_ε)) := by
      have haff : HasDerivAt (fun r : ℝ ↦ -((Real.exp (2 * L * (r_ε - s)) / ε) * r +
          ((1 / ε) * (r_ε - r'_ε) ^ 2 + γ * (r_ε - s) + μ / (τ - r_ε))))
          (-(Real.exp (2 * L * (r_ε - s)) / ε)) (‖x_ε - y_ext r'_ε‖ ^ 2) := by
        have h1 : HasDerivAt (fun r : ℝ ↦ (Real.exp (2 * L * (r_ε - s)) / ε) * r +
            ((1 / ε) * (r_ε - r'_ε) ^ 2 + γ * (r_ε - s) + μ / (τ - r_ε)))
            (Real.exp (2 * L * (r_ε - s)) / ε) (‖x_ε - y_ext r'_ε‖ ^ 2) := by
          simpa using ((hasDerivAt_id (‖x_ε - y_ext r'_ε‖ ^ 2)).const_mul
            (Real.exp (2 * L * (r_ε - s)) / ε)).add_const
            ((1 / ε) * (r_ε - r'_ε) ^ 2 + γ * (r_ε - s) + μ / (τ - r_ε))
        exact h1.neg.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by ext r; simp))
      have hg2 : HasGradientAt (fun x ↦ ψ x r_ε)
          ((-(Real.exp (2 * L * (r_ε - s)) / ε)) • ((2 : ℝ) • (x_ε - y_ext r'_ε))) x_ε :=
        (HasDerivAt.comp_hasGradientAt (g := fun x ↦ ‖x - y_ext r'_ε‖ ^ 2) haff
          (TauCeti.hasGradientAt_norm_sq_sub (y_ext r'_ε) x_ε)).congr_of_eventuallyEq
          (Filter.EventuallyEq.of_eq (by ext x; dsimp [ψ]; ring))
      rw [hg2.gradient, neg_smul, smul_smul]; congr 2; ring
    have hderiv_ψ : deriv (fun r ↦ ψ x_ε r) r_ε =
        -((2 * L * Real.exp (2 * L * (r_ε - s)) / ε) * ‖x_ε - y_ext r'_ε‖ ^ 2 +
          (2 / ε) * (r_ε - r'_ε) + γ + μ / (τ - r_ε) ^ 2) := by
      have hd_exp : HasDerivAt (fun r ↦ Real.exp (2 * L * (r - s)) / ε)
          ((2 * L * Real.exp (2 * L * (r_ε - s))) / ε) r_ε := by
        have h1 : HasDerivAt (fun r ↦ 2 * L * (r - s)) (2 * L * 1) r_ε :=
          ((hasDerivAt_id r_ε).sub_const s).const_mul (2 * L)
        simpa [mul_comm] using (h1.exp.div_const ε)
      have hd_t2 : HasDerivAt (fun r ↦ (1 / ε) * (r - r'_ε) ^ 2) ((2 / ε) * (r_ε - r'_ε)) r_ε := by
        have h1 : HasDerivAt (fun r ↦ (r - r'_ε) ^ 2) (2 * (r_ε - r'_ε) * 1) r_ε := by
          have hsub : HasDerivAt (fun r ↦ r - r'_ε) 1 r_ε := (hasDerivAt_id r_ε).sub_const r'_ε
          exact ((hsub.mul hsub).congr_of_eventuallyEq
            (Filter.EventuallyEq.of_eq (by ext r; simp [sq]))).congr_deriv (by ring)
        refine (h1.const_mul (1 / ε)).congr_deriv ?_; ring
      have hd_lin : HasDerivAt (fun r ↦ γ * (r - s)) γ r_ε := by
        simpa using ((hasDerivAt_id r_ε).sub_const s).const_mul γ
      have hd_bar : HasDerivAt (fun r ↦ μ / (τ - r)) (μ / (τ - r_ε) ^ 2) r_ε := by
        have h1 : HasDerivAt (fun r ↦ τ - r) (-1) r_ε :=
          HasDerivAt.const_sub τ (hasDerivAt_id r_ε)
        have h2 := h1.inv (sub_pos.mpr hr_ε_oo.2).ne'
        have h3 := h2.const_mul μ
        refine h3.congr_deriv ?_; ring
      have hd_tot := ((((hd_exp.mul_const (‖x_ε - y_ext r'_ε‖ ^ 2)).add hd_t2).add hd_lin).add
        hd_bar).neg
      refine hd_tot.deriv.trans ?_; ring
    rw [hgrad_ψ, hderiv_ψ, inner_neg_right, inner_smul_right] at hvisc
    have hlip_term :
        -(2 * L * Real.exp (2 * L * (r_ε - s)) / ε) * ‖x_ε - y_ext r'_ε‖ ^ 2 ≤
        (2 * Real.exp (2 * L * (r_ε - s)) / ε) *
          inner ℝ (f x_ε a - f (y_ext r'_ε) a) (x_ε - y_ext r'_ε) := by
      have hcs : -(L * ‖x_ε - y_ext r'_ε‖ ^ 2) ≤
          inner ℝ (f x_ε a - f (y_ext r'_ε) a) (x_ε - y_ext r'_ε) := by
        have h1 : -inner ℝ (f x_ε a - f (y_ext r'_ε) a) (x_ε - y_ext r'_ε) ≤
            L * ‖x_ε - y_ext r'_ε‖ ^ 2 := by
          calc -inner ℝ (f x_ε a - f (y_ext r'_ε) a) (x_ε - y_ext r'_ε)
              ≤ |inner ℝ (f x_ε a - f (y_ext r'_ε) a) (x_ε - y_ext r'_ε)| := neg_le_abs _
            _ ≤ ‖f x_ε a - f (y_ext r'_ε) a‖ * ‖x_ε - y_ext r'_ε‖ := abs_real_inner_le_norm _ _
            _ ≤ (L * ‖x_ε - y_ext r'_ε‖) * ‖x_ε - y_ext r'_ε‖ :=
                mul_le_mul_of_nonneg_right (hL_lip x_ε (y_ext r'_ε) a ha) (norm_nonneg _)
            _ = L * ‖x_ε - y_ext r'_ε‖ ^ 2 := by ring
        linarith only [h1]
      have hfac_nn : 0 ≤ 2 * Real.exp (2 * L * (r_ε - s)) / ε := by positivity
      calc -(2 * L * Real.exp (2 * L * (r_ε - s)) / ε) * ‖x_ε - y_ext r'_ε‖ ^ 2
          = (2 * Real.exp (2 * L * (r_ε - s)) / ε) * (-(L * ‖x_ε - y_ext r'_ε‖ ^ 2)) := by ring
        _ ≤ (2 * Real.exp (2 * L * (r_ε - s)) / ε) *
              inner ℝ (f x_ε a - f (y_ext r'_ε) a) (x_ε - y_ext r'_ε) :=
            mul_le_mul_of_nonneg_left hcs hfac_nn
    have hsplit_inner : inner ℝ (f x_ε a) (x_ε - y_ext r'_ε) =
        inner ℝ (f x_ε a - f (y_ext r'_ε) a) (x_ε - y_ext r'_ε) +
        inner ℝ (x_ε - y_ext r'_ε) (f (y_ext r'_ε) a) := by
      rw [inner_sub_left, real_inner_comm (f (y_ext r'_ε) a) (x_ε - y_ext r'_ε)]; ring
    have hdist_ℓ : dist (x_ε, r_ε) (y r_ε, r_ε) < δ_ℓ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      exact lt_of_lt_of_le hxy_close ((min_le_right _ _).trans (min_le_left _ _))
    have hℓ_close := hδ_ℓ (x_ε, r_ε) ⟨hx_ε_K, hr_ε_sτ⟩ (y r_ε, r_ε)
      ⟨hK_ball r_ε hr_ε_sτ (Metric.mem_closedBall_self hδ_pos.le), hr_ε_sτ⟩ hdist_ℓ
    rw [Real.dist_eq] at hℓ_close
    have hexp_le1 : Real.exp (-«λ» * (r_ε - s)) * (ℓ x_ε a r_ε - ℓ (y r_ε) a r_ε) < γ / 2 := by
      have h1 : Real.exp (-«λ» * (r_ε - s)) ≤ M_exp := by
        rw [hM_exp_def]
        refine Real.exp_le_exp.mpr ?_
        have ha1 : -«λ» * (r_ε - s) ≤ |«λ»| * (r_ε - s) :=
          mul_le_mul_of_nonneg_right (neg_le_abs _) (sub_nonneg.mpr hr_ε_sτ.1)
        have ha2 : |«λ»| * (r_ε - s) ≤ |«λ»| * (τ - s) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hr_ε_sτ.2 s) (abs_nonneg _)
        linarith only [ha1, ha2]
      have h2 := (abs_lt.mp hℓ_close).2
      have h3 : Real.exp (-«λ» * (r_ε - s)) * (ℓ x_ε a r_ε - ℓ (y r_ε) a r_ε) <
          M_exp * ((γ / 2) / M_exp) := by
        rcases le_or_gt (ℓ x_ε a r_ε - ℓ (y r_ε) a r_ε) 0 with hnonpos | hpos
        · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnonpos)
            (mul_pos hM_exp_pos (div_pos (half_pos hγ_pos) hM_exp_pos))
        · exact mul_lt_mul_of_nonneg_of_pos' h1 h2 hpos.le hM_exp_pos
      have h4 : M_exp * ((γ / 2) / M_exp) = γ / 2 := mul_div_cancel₀ _ hM_exp_pos.ne'
      linarith only [h3, h4]
    dsimp only [y, α] at hexp_le1
    rw [hsplit_inner, mul_add] at hvisc
    have hbar_pos : 0 < μ / (τ - r_ε) ^ 2 := div_pos hμ_pos (sq_pos_of_pos (sub_pos.mpr hr_ε_oo.2))
    linarith only [hvisc, hr'_deriv0, hlip_term, hexp_le1, hbar_pos, hγ_pos]

private lemma frozen_viscosity_of_local_min_ineq {A : Set (Euc m)}
    {f : Euc d → Euc m → Euc d} {ℓ : Euc d → Euc m → ℝ → ℝ} {T «λ» s τ : ℝ}
    {Ω : Set (Euc d)} {u : Euc d → ℝ → ℝ} {x_s : Euc d} {a : Euc m}
    (hA_comp : IsCompact A)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ b ∈ A, ‖f x b - f y b‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (ha : a ∈ A) (hs0 : 0 ≤ s) (hτT : τ < T)
    (h_local : ∀ (x₀ : Euc d) (_hx₀ : x₀ ∈ Ω) (r₀ : ℝ) (_hr₀ : r₀ ∈ Set.Ioo s τ)
      (φ : Euc d → ℝ → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, r₀) →
      IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (Ω ×ˢ Set.Ioo s τ) (x₀, r₀) →
      0 ≤ deriv (fun r ↦ φ x₀ r) r₀ - «λ» * u x₀ r₀ -
        stoppingHamiltonian A f ℓ x₀ r₀ (gradient (fun x ↦ φ x r₀) x₀)) :
    ∀ (x₀ : Euc d) (_hx₀ : x₀ ∈ Ω) (r₀ : ℝ) (_hr₀ : r₀ ∈ Set.Ioo s τ)
      (ψ : Euc d → ℝ → ℝ), ContDiffAt ℝ 1 (Function.uncurry ψ) (x₀, r₀) →
      IsLocalMinOn (fun q : Euc d × ℝ ↦
        Real.exp (-«λ» * (q.2 - s)) * u q.1 q.2 +
          (∫ ζ in s..q.2, Real.exp (-«λ» * (ζ - s)) *
            ℓ (trajectory f T x_s s (constControl a) ζ) a ζ) - ψ q.1 q.2)
        (Ω ×ˢ Set.Ioo s τ) (x₀, r₀) →
      -deriv (fun r ↦ ψ x₀ r) r₀ - inner ℝ (f x₀ a) (gradient (fun x ↦ ψ x r₀) x₀) ≤
        Real.exp (-«λ» * (r₀ - s)) *
          (ℓ x₀ a r₀ - ℓ (trajectory f T x_s s (constControl a) r₀) a r₀) := by
  intro x₀ hx₀ r₀ hr₀ ψ hψ hmin
  let y := trajectory f T x_s s (constControl a)
  have hy_cont : ContinuousOn y (Set.Icc s τ) :=
    (continuousOn_trajectory (x := x_s) hf_cont hf_bdd hf_lip hs0
      ((hr₀.1.trans hr₀.2).le.trans hτT.le) (constControl_mem_admissibleControls ha)).mono
      (Set.Icc_subset_Icc_right hτT.le)
  let h_int : ℝ → ℝ := fun ζ ↦ Real.exp (-«λ» * (ζ - s)) * ℓ (y ζ) a ζ
  have hℓ_y_cont : ContinuousOn h_int (Set.Icc s τ) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul
      (hℓ_cont.comp (hy_cont.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun ζ hζ ↦ ⟨trivial, ha, hs0.trans hζ.1, hζ.2.trans hτT.le⟩)
  let g : ℝ → ℝ := fun r ↦ ∫ ζ in s..r, h_int ζ
  have hg_deriv : ∀ r ∈ Set.Ioo s τ, HasDerivAt g (h_int r) r := by
    intro r hr
    have hint_sr : IntervalIntegrable h_int volume s r :=
      (hℓ_y_cont.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
    have hsmeas : StronglyMeasurableAtFilter h_int (𝓝 r) :=
      (hℓ_y_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
    have hcont_r : ContinuousAt h_int r :=
      hℓ_y_cont.continuousAt (Icc_mem_nhds hr.1 hr.2)
    exact (intervalIntegral.integral_hasStrictDerivAt_right hint_sr hsmeas hcont_r).hasDerivAt
  let c₀ : ℝ := Real.exp (-«λ» * (r₀ - s)) * u x₀ r₀ + g r₀ - ψ x₀ r₀
  let φ : Euc d → ℝ → ℝ := fun x r ↦ Real.exp («λ» * (r - s)) * (ψ x r + c₀ - g r)
  have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (x₀, r₀) := by
    have hexp : ContDiff ℝ 1 (fun q : Euc d × ℝ ↦ Real.exp («λ» * (q.2 - s))) :=
      Real.contDiff_exp.comp (contDiff_const.mul (contDiff_snd.sub contDiff_const))
    have hg_cd : ContDiffAt ℝ 1 (fun q : Euc d × ℝ ↦ g q.2) (x₀, r₀) := by
      have hg_diff : DifferentiableOn ℝ g (Set.Ioo s τ) := fun r hr ↦
        (hg_deriv r hr).differentiableAt.differentiableWithinAt
      have hderiv_cont : ContinuousOn (deriv g) (Set.Ioo s τ) :=
        (hℓ_y_cont.mono Set.Ioo_subset_Icc_self).congr fun r hr ↦ (hg_deriv r hr).deriv
      have hg_c1 : ContDiffOn ℝ 1 g (Set.Ioo s τ) :=
        (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
          ⟨hg_diff, by simp, contDiffOn_zero.mpr hderiv_cont⟩
      exact (hg_c1.contDiffAt (Ioo_mem_nhds hr₀.1 hr₀.2)).comp (x₀, r₀) contDiff_snd.contDiffAt
    exact hexp.contDiffAt.mul ((hψ.add contDiffAt_const).sub hg_cd)
  have hmin_u : IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2)
      (Ω ×ˢ Set.Ioo s τ) (x₀, r₀) := by
    filter_upwards [hmin] with q hq_min
    have h1 : u q.1 q.2 - φ q.1 q.2 =
        Real.exp («λ» * (q.2 - s)) *
          ((Real.exp (-«λ» * (q.2 - s)) * u q.1 q.2 + g q.2 - ψ q.1 q.2) - c₀) := by
      calc u q.1 q.2 - φ q.1 q.2
          = Real.exp («λ» * (q.2 - s)) * Real.exp (-«λ» * (q.2 - s)) * u q.1 q.2 -
              Real.exp («λ» * (q.2 - s)) * (ψ q.1 q.2 + c₀ - g q.2) := by
            rw [← Real.exp_add, show «λ» * (q.2 - s) + -«λ» * (q.2 - s) = 0 by ring,
              Real.exp_zero, one_mul]
        _ = Real.exp («λ» * (q.2 - s)) *
              ((Real.exp (-«λ» * (q.2 - s)) * u q.1 q.2 + g q.2 - ψ q.1 q.2) - c₀) := by ring
    have h2 : u x₀ r₀ - φ x₀ r₀ = 0 := by
      dsimp [φ, c₀]
      rw [show ψ x₀ r₀ + (Real.exp (-«λ» * (r₀ - s)) * u x₀ r₀ + g r₀ - ψ x₀ r₀) - g r₀ =
        Real.exp (-«λ» * (r₀ - s)) * u x₀ r₀ by ring, ← mul_assoc, ← Real.exp_add]
      ring_nf; simp [Real.exp_zero]
    rw [h1, h2]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hq_min)
  have hsup := h_local x₀ hx₀ r₀ hr₀ φ hφ_cd hmin_u
  have hfc : ContinuousOn (fun b ↦ f x₀ b) A :=
    hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hb ↦ ⟨trivial, hb⟩
  have hℓc : ContinuousOn (fun b ↦ ℓ x₀ b r₀) A :=
    hℓ_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      fun _ hb ↦ ⟨trivial, hb, hs0.trans hr₀.1.le, (hr₀.2.trans hτT).le⟩
  have ha_le_H := le_stoppingHamiltonian (ξ := gradient (fun x ↦ φ x r₀) x₀) hA_comp hfc hℓc ha
  have hgrad_φ : gradient (fun x ↦ φ x r₀) x₀ =
      Real.exp («λ» * (r₀ - s)) • gradient (fun x ↦ ψ x r₀) x₀ := by
    have hg1 : HasGradientAt (fun x ↦ ψ x r₀) (gradient (fun x ↦ ψ x r₀) x₀) x₀ :=
      ((hψ.comp x₀ (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt
        one_ne_zero).hasGradientAt
    have hg2 : HasGradientAt (fun x ↦ φ x r₀)
        (Real.exp («λ» * (r₀ - s)) • gradient (fun x ↦ ψ x r₀) x₀) x₀ := by
      have hg2_raw := (HasFDerivAt.const_mul hg1 (Real.exp («λ» * (r₀ - s)))).add_const
        (Real.exp («λ» * (r₀ - s)) * (c₀ - g r₀))
      refine (hg2_raw.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)).congr_fderiv ?_
      · ext x; dsimp [φ]; ring
      · ext v; simp
    exact hg2.gradient
  have hderiv_φ : deriv (fun r ↦ φ x₀ r) r₀ =
      «λ» * u x₀ r₀ + Real.exp («λ» * (r₀ - s)) * deriv (fun r ↦ ψ x₀ r) r₀ - ℓ (y r₀) a r₀ := by
    have hd_exp : HasDerivAt (fun r ↦ Real.exp («λ» * (r - s)))
        («λ» * Real.exp («λ» * (r₀ - s))) r₀ := by
      have h1 : HasDerivAt (fun r ↦ «λ» * (r - s)) («λ» * 1) r₀ :=
        ((hasDerivAt_id r₀).sub_const s).const_mul «λ»
      simpa [mul_comm] using h1.exp
    have hd_ψ : HasDerivAt (fun r ↦ ψ x₀ r) (deriv (fun r ↦ ψ x₀ r) r₀) r₀ :=
      (((hψ.comp r₀ (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt
        one_ne_zero).hasDerivAt)
    have hd_tot := hd_exp.mul ((hd_ψ.add_const c₀).sub (hg_deriv r₀ hr₀))
    have hval : ψ x₀ r₀ + c₀ - g r₀ = Real.exp (-«λ» * (r₀ - s)) * u x₀ r₀ := by
      dsimp [c₀]; ring
    rw [show deriv (fun r ↦ φ x₀ r) r₀ = _ from hd_tot.deriv]
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    have he : Real.exp («λ» * (r₀ - s)) * Real.exp (-«λ» * (r₀ - s)) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp [Real.exp_zero]
    calc «λ» * Real.exp («λ» * (r₀ - s)) * (ψ x₀ r₀ + c₀ - g r₀) +
          Real.exp («λ» * (r₀ - s)) * (deriv (fun r ↦ ψ x₀ r) r₀ - h_int r₀)
        = (Real.exp («λ» * (r₀ - s)) * Real.exp (-«λ» * (r₀ - s))) * («λ» * u x₀ r₀) +
            Real.exp («λ» * (r₀ - s)) * deriv (fun r ↦ ψ x₀ r) r₀ -
            (Real.exp («λ» * (r₀ - s)) * Real.exp (-«λ» * (r₀ - s))) * ℓ (y r₀) a r₀ := by
          rw [hval]; dsimp [h_int]; ring
      _ = «λ» * u x₀ r₀ + Real.exp («λ» * (r₀ - s)) * deriv (fun r ↦ ψ x₀ r) r₀ -
          ℓ (y r₀) a r₀ := by
          rw [he]; ring
  rw [hgrad_φ, hderiv_φ] at hsup
  rw [hgrad_φ, inner_smul_right] at ha_le_H
  have hmul := mul_le_mul_of_nonneg_left (show -deriv (fun r ↦ ψ x₀ r) r₀ *
      Real.exp («λ» * (r₀ - s)) - inner ℝ (f x₀ a) (gradient (fun x ↦ ψ x r₀) x₀) *
      Real.exp («λ» * (r₀ - s)) ≤ ℓ x₀ a r₀ - ℓ (y r₀) a r₀ by linarith only [hsup, ha_le_H])
    (Real.exp_pos (-«λ» * (r₀ - s))).le
  have hcancelL : Real.exp (-«λ» * (r₀ - s)) *
      (-deriv (fun r ↦ ψ x₀ r) r₀ * Real.exp («λ» * (r₀ - s)) -
        inner ℝ (f x₀ a) (gradient (fun x ↦ ψ x r₀) x₀) * Real.exp («λ» * (r₀ - s))) =
      -deriv (fun r ↦ ψ x₀ r) r₀ - inner ℝ (f x₀ a) (gradient (fun x ↦ ψ x r₀) x₀) := by
    have he : Real.exp (-«λ» * (r₀ - s)) * Real.exp («λ» * (r₀ - s)) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp [Real.exp_zero]
    calc Real.exp (-«λ» * (r₀ - s)) *
          (-deriv (fun r ↦ ψ x₀ r) r₀ * Real.exp («λ» * (r₀ - s)) -
            inner ℝ (f x₀ a) (gradient (fun x ↦ ψ x r₀) x₀) * Real.exp («λ» * (r₀ - s)))
        = -deriv (fun r ↦ ψ x₀ r) r₀ * (Real.exp (-«λ» * (r₀ - s)) * Real.exp («λ» * (r₀ - s))) -
          inner ℝ (f x₀ a) (gradient (fun x ↦ ψ x r₀) x₀) *
            (Real.exp (-«λ» * (r₀ - s)) * Real.exp («λ» * (r₀ - s))) := by ring
      _ = -deriv (fun r ↦ ψ x₀ r) r₀ - inner ℝ (f x₀ a) (gradient (fun x ↦ ψ x r₀) x₀) := by
          rw [he]; ring
  linarith only [hmul, hcancelL]

/-- Sufficiency `(iii) → (i)` of Lemma 2.2 on `\Omega \times (0, T)`: if
`u \in \mathrm{BUC}(\Omega \times [0, T])` is a viscosity supersolution of
`\partial_t u - \lambda u - H(x, t, \nabla_x u) \ge 0` on `\Omega \times (0, T)`, then `u`
satisfies `SatisfiesDriftDPPOn`. -/
theorem satisfiesDriftDPPOn_of_isDriftHJSupersolutionOn {A : Set (Euc m)}
    {f : Euc d → Euc m → Euc d} {ℓ : Euc d → Euc m → ℝ → ℝ} {T «λ» : ℝ}
    {Ω : Set (Euc d)} {u : Euc d → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hu_buc : IsBoundedUniformContinuousOn (Ω ×ˢ Set.Icc 0 T) (Function.uncurry u))
    (hu_sup : IsDriftHJSupersolutionOn A f ℓ «λ» Ω (Set.Ioo 0 T) u) :
    SatisfiesDriftDPPOn A f ℓ T «λ» Ω u := by
  refine satisfiesDriftDPPOn_of_constControl_dpp hΩ hA_comp hA_ne hf_cont hf_bdd hf_lip
    hℓ_cont hu_buc ?_
  intro s τ x_s a ha hs0 hsτ hτT hy_mem
  refine constControl_dpp_of_frozen_viscosity_min hΩ hf_cont hf_bdd hf_lip hℓ_cont hu_buc
    ha hs0 hsτ hτT hy_mem
    (frozen_viscosity_of_local_min_ineq hA_comp hf_cont hf_bdd hf_lip hℓ_cont ha hs0 hτT
      fun x₀ hx₀ r₀ hr₀ φ hφ hmin ↦ ?_)
  have hmin_Ioo : IsLocalMinOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2)
      (Ω ×ˢ Set.Ioo 0 T) (x₀, r₀) := by
    rw [IsLocalMinOn, IsMinFilter, (hΩ.prod isOpen_Ioo).nhdsWithin_eq ⟨hx₀, hr₀⟩] at hmin
    exact hmin.filter_mono nhdsWithin_le_nhds
  exact hu_sup.2 x₀ hx₀ r₀ ⟨lt_of_le_of_lt hs0 hr₀.1, hr₀.2.trans hτT⟩ φ hφ hmin_Ioo

/-- **Lemma 2.2 (`\label{proput}`, Full Three-Way Equivalence on `\Omega \times (0, T)`)**:
for `u \in \mathrm{BUC}(\Omega \times [0, T])`, `(i)` trajectory dynamic programming monotonicity,
`(ii)` the viscosity subsolution inequality on `\Omega \times (0, T)`, and `(iii)` the viscosity
supersolution inequality on `\Omega \times (0, T)` are mutually equivalent. -/
theorem tfae_dppInequalityOn_isDriftHJSubsolutionOn_isDriftHJSupersolutionOn {A : Set (Euc m)}
    {f : Euc d → Euc m → Euc d} {ℓ : Euc d → Euc m → ℝ → ℝ} {T «λ» : ℝ}
    {Ω : Set (Euc d)} {u : Euc d → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hu_buc : IsBoundedUniformContinuousOn (Ω ×ˢ Set.Icc 0 T) (Function.uncurry u)) :
    [SatisfiesDriftDPPOn A f ℓ T «λ» Ω u,
      IsDriftHJSubsolutionOn A f ℓ «λ» Ω (Set.Ioo 0 T) u,
      IsDriftHJSupersolutionOn A f ℓ «λ» Ω (Set.Ioo 0 T) u].TFAE := by
  tfae_have 1 → 2 := by
    intro hdpp
    have hsub := isDriftHJSubsolutionOn_of_satisfiesDriftDPPOn hΩ hA_comp hA_ne hf_cont hf_bdd
      hf_lip hℓ_cont hu_buc hdpp
    refine ⟨hsub.1.mono (Set.prod_mono Subset.rfl Set.Ioo_subset_Ico_self), ?_⟩
    intro x₀ hx₀ t₀ ht₀ φ hφ hmax
    have hmax' : IsLocalMaxOn (fun q : Euc d × ℝ ↦ u q.1 q.2 - φ q.1 q.2)
        (Ω ×ˢ Set.Ico 0 T) (x₀, t₀) := by
      rw [IsLocalMaxOn, IsMaxFilter, (hΩ.prod isOpen_Ioo).nhdsWithin_eq ⟨hx₀, ht₀⟩] at hmax
      exact hmax.filter_mono nhdsWithin_le_nhds
    exact hsub.2 x₀ hx₀ t₀ (Set.Ioo_subset_Ico_self ht₀) φ hφ hmax'
  tfae_have 2 → 1 := satisfiesDriftDPPOn_of_isDriftHJSubsolutionOn_Ioo hΩ hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hu_buc
  tfae_have 1 → 3 := isDriftHJSupersolutionOn_of_satisfiesDriftDPPOn hΩ hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hu_buc
  tfae_have 3 → 1 := satisfiesDriftDPPOn_of_isDriftHJSupersolutionOn hΩ hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hu_buc
  tfae_finish

/-- **Initial-boundary counterexample at `t = 0`**: on `\Omega = \mathbb{R}` with `T = 1`,
`\lambda = 0`, `f = 0`, `\ell = 0`, the smooth function `u(x, t) = t` satisfies
`SatisfiesDriftDPPOn` (since `s - \tau \le 0` for `s \le \tau`), yet fails
`IsDriftHJSupersolutionOn` on `\mathbb{R} \times [0, 1)` at `(0, 0)` (tested against
`\varphi(x, t) = -t`). -/
theorem not_isDriftHJSupersolutionOn_Ico_of_dppInequalityOn :
    ∃ (A : Set (Euc 1)) (f : Euc 1 → Euc 1 → Euc 1) (ℓ : Euc 1 → Euc 1 → ℝ → ℝ)
      (u : Euc 1 → ℝ → ℝ),
      SatisfiesDriftDPPOn A f ℓ 1 0 Set.univ u ∧
      ¬ IsDriftHJSupersolutionOn A f ℓ 0 Set.univ (Set.Ico 0 1) u := by
  refine ⟨{(0 : Euc 1)}, fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ t ↦ t, ?_, ?_⟩
  · rw [satisfiesDriftDPPOn_iff]
    intro α _ x _ t _ s _ τ hτ
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, mul_zero,
      intervalIntegral.integral_zero]
    linarith only [hτ.1]
  · intro ⟨_, hsup⟩
    have hφ : ContDiffAt ℝ 1 (Function.uncurry fun (_ : Euc 1) (t : ℝ) ↦ -t)
        ((0 : Euc 1), (0 : ℝ)) :=
      contDiff_snd.neg.contDiffAt
    have hmin : IsLocalMinOn (fun q : Euc 1 × ℝ ↦ q.2 - (-q.2))
        (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ((0 : Euc 1), (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have h0 : q.2 - (-q.2) = 2 * q.2 := by ring
      have h00 : (0 : ℝ) - (-(0 : ℝ)) = 0 := by ring
      rw [h0, h00]
      linarith only [hq.2.1]
    have hineq := hsup (0 : Euc 1) trivial 0 ⟨le_rfl, zero_lt_one⟩
      (fun _ t ↦ -t) hφ hmin
    have hd : deriv (fun t : ℝ ↦ -t) 0 = -1 := by simp
    have hH : stoppingHamiltonian {(0 : Euc 1)} (fun (_ : Euc 1) (_ : Euc 1) ↦ (0 : Euc 1))
        (fun (_ : Euc 1) (_ : Euc 1) (_ : ℝ) ↦ (0 : ℝ)) (0 : Euc 1) 0
        (gradient (fun _ : Euc 1 ↦ -(0 : ℝ)) (0 : Euc 1)) = 0 := by
      simp [stoppingHamiltonian]
    rw [hd, hH] at hineq
    linarith only [hineq]

end TrajectoryViscosityEquivalence

end Papers.arxiv_2012_07705
