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

public import «Papers».arxiv_2012_07705.TrajectoryMonotonicity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Piecewise-Constant Chattering Reduction for Trajectory Dynamic Programming

Infrastructure shared by the subsolution and supersolution sufficiency proofs of Lemma 2.2
(`\label{proput}`, lines 913–931) of Bagagiolo, Festa, and Marzufero (`arXiv:2012.07705v1`):
1. Compact tubular neighborhood extraction along a trajectory segment inside an open domain
   `\Omega`.
2. Two-sided `C^1` extension of a constant-control trajectory across `[s, \tau]` onto
   `(s - 1, \tau + 1)`.
3. Reduction of `SatisfiesDriftDPPOn` for arbitrary measurable controls
   `\alpha : [0, \infty) \to A` to constant-control dynamic programming inequalities via
   piecewise-constant chattering approximations (`exists_piecewiseConst_admissibleControls_tendsto`)
   and dominated convergence.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology

namespace Papers.arxiv_2012_07705

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

section DriftChattering

variable {d m : ℕ}

lemma exists_compact_nbhd_of_image_Icc {Ω : Set (Euc d)} {y : ℝ → Euc d} {s τ : ℝ}
    (hΩ : IsOpen Ω) (hsτ : s ≤ τ) (hy_cont : ContinuousOn y (Set.Icc s τ))
    (hy_mem : ∀ r ∈ Set.Icc s τ, y r ∈ Ω) :
    ∃ (K : Set (Euc d)) (δ : ℝ), 0 < δ ∧ IsCompact K ∧ K ⊆ Ω ∧
      ∀ r ∈ Set.Icc s τ, Metric.closedBall (y r) δ ⊆ K := by
  classical
  have hex_ball : ∀ r ∈ Set.Icc s τ,
      ∃ ρ > 0, Metric.closedBall (y r) (2 * ρ) ⊆ Ω := by
    intro r hr
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ (y r) (hy_mem r hr)
    refine ⟨R / 3, by positivity, ?_⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans hR_sub
  let ρ (r : ℝ) : ℝ := if hr : r ∈ Set.Icc s τ then Classical.choose (hex_ball r hr) else 1
  have hρ_pos {r : ℝ} (hr : r ∈ Set.Icc s τ) : 0 < ρ r := by
    simp only [ρ, hr, ↓reduceDIte]; exact (Classical.choose_spec (hex_ball r hr)).1
  have hρ_sub {r : ℝ} (hr : r ∈ Set.Icc s τ) : Metric.closedBall (y r) (2 * ρ r) ⊆ Ω := by
    simp only [ρ, hr, ↓reduceDIte]; exact (Classical.choose_spec (hex_ball r hr)).2
  have hK_comp : IsCompact (y '' Set.Icc s τ) := isCompact_Icc.image_of_continuousOn hy_cont
  have hcov : y '' Set.Icc s τ ⊆ ⋃ r ∈ Set.Icc s τ, Metric.ball (y r) (ρ r) := by
    rintro _ ⟨r, hr, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨r, hr, Metric.mem_ball_self (hρ_pos hr)⟩
  obtain ⟨F_set, hF_sub, hF_fin, hF_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun r _ ↦ Metric.isOpen_ball) hcov
  let F : Finset ℝ := hF_fin.toFinset
  have hF_mem : ∀ r ∈ F, r ∈ Set.Icc s τ := fun r hr ↦ hF_sub (hF_fin.mem_toFinset.mp hr)
  have hF_ne : F.Nonempty := by
    by_contra hF_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
    have hmem := hF_cov ⟨s, left_mem_Icc.mpr hsτ, rfl⟩
    obtain ⟨r, hr_set, _⟩ := Set.mem_iUnion₂.mp hmem
    have hr_fin : r ∈ F := hF_fin.mem_toFinset.mpr hr_set
    simp [hF_empty] at hr_fin
  let δ : ℝ := F.inf' hF_ne ρ
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun r hr ↦ hρ_pos (hF_mem r hr)
  refine ⟨⋃ r ∈ F, Metric.closedBall (y r) (2 * ρ r), δ, hδ_pos,
    F.isCompact_biUnion fun r _ ↦ isCompact_closedBall _ _,
    Set.iUnion₂_subset fun r hr ↦ hρ_sub (hF_mem r hr), fun r hr x hx ↦ ?_⟩
  obtain ⟨r₀, hr₀_set, hr₀_ball⟩ := Set.mem_iUnion₂.mp (hF_cov ⟨r, hr, rfl⟩)
  have hr₀F : r₀ ∈ F := hF_fin.mem_toFinset.mpr hr₀_set
  refine Set.mem_iUnion₂.mpr ⟨r₀, hr₀F, ?_⟩
  rw [Metric.mem_closedBall] at hx ⊢
  rw [Metric.mem_ball] at hr₀_ball
  have hδ_le : δ ≤ ρ r₀ := Finset.inf'_le ρ hr₀F
  linarith [dist_triangle x (y r) (y r₀)]

lemma exists_twoSided_constTrajectory {f : Euc d → Euc m → Euc d} {A : Set (Euc m)}
    {T s τ : ℝ} {x_s : Euc d} {a : Euc m}
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ b ∈ A, ‖f x b - f y b‖ ≤ L * ‖x - y‖)
    (ha : a ∈ A) (hs0 : 0 ≤ s) (hsτ : s ≤ τ) (hτT : τ ≤ T) :
    ∃ y_ext : ℝ → Euc d,
      (∀ r ∈ Set.Icc s τ, y_ext r = trajectory f T x_s s (constControl a) r) ∧
      (∀ r' ∈ Set.Ioo (s - 1) (τ + 1), HasDerivAt y_ext (f (y_ext r') a) r') := by
  let α := constControl a
  have hα : α ∈ admissibleControls A := constControl_mem_admissibleControls ha
  let negf : Euc d → Euc m → Euc d := fun z b ↦ -f z b
  have hneg_cont : ContinuousOn (Function.uncurry negf) (Set.univ ×ˢ A) := hf_cont.neg
  have hneg_bdd : Bornology.IsBounded (Function.uncurry negf '' (Set.univ ×ˢ A)) := by
    obtain ⟨R, hR⟩ := hf_bdd.subset_closedBall 0
    rw [Metric.isBounded_iff_subset_closedBall (0 : Euc d)]
    refine ⟨R, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    simpa [negf, Metric.mem_closedBall, dist_zero_right, Function.uncurry] using
      hR (Set.mem_image_of_mem _ hp)
  have hneg_lip : ∃ L > 0, ∀ x y, ∀ b ∈ A, ‖negf x b - negf y b‖ ≤ L * ‖x - y‖ := by
    obtain ⟨L, hL, hlip⟩ := hf_lip
    refine ⟨L, hL, fun x y b hb ↦ ?_⟩
    dsimp [negf]; rw [neg_sub_neg, norm_sub_rev]; exact hlip x y b hb
  let y_fwd : ℝ → Euc d := trajectory f (τ + 1) x_s s α
  let y_bwd : ℝ → Euc d := fun r' ↦ trajectory negf 1 x_s 0 α (s - r')
  let y_ext : ℝ → Euc d := fun r' ↦ if r' ≤ s then y_bwd r' else y_fwd r'
  have hy_bwd_s : y_bwd s = x_s := by simp [y_bwd, trajectory_initial]
  have hy_fwd_s : y_fwd s = x_s := trajectory_initial _ _ _ _ _
  have hy_ext_eq_fwd : ∀ r' ∈ Set.Icc s (τ + 1), y_ext r' = y_fwd r' := by
    intro r' hr'
    rcases hr'.1.eq_or_lt with rfl | hlt
    · simp [y_ext, hy_bwd_s, hy_fwd_s]
    · simp [y_ext, not_le.mpr hlt]
  have hy_ext_eq_bwd : ∀ r' ≤ s, y_ext r' = y_bwd r' := fun r' hr' ↦ by
    simp only [y_ext, hr', ↓reduceIte]
  have hd_bwd_Ioo : ∀ r' ∈ Set.Ioo (s - 1) s, HasDerivAt y_bwd (f (y_bwd r') a) r' := by
    intro r' hr'
    have hsr'_mem : s - r' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith only [hr'.2], by linarith only [hr'.1]⟩
    have hd1 := hasDerivAt_trajectory_constControl (x := x_s) hneg_cont hneg_bdd hneg_lip
      le_rfl ha hsr'_mem
    have hd2 : HasDerivAt (fun u : ℝ ↦ s - u) (-1) r' := by
      simpa using (hasDerivAt_id r').const_sub s
    have hcomp := hd1.scomp r' hd2
    have hval : (-1 : ℝ) • negf (trajectory negf 1 x_s 0 (constControl a) (s - r')) a =
        f (y_bwd r') a := by
      simp [negf, y_bwd, α]
    simpa [y_bwd, α, Function.comp_def, hval] using hcomp
  have hd_fwd_Ioo : ∀ r' ∈ Set.Ioo s (τ + 1), HasDerivAt y_fwd (f (y_fwd r') a) r' := by
    intro r' hr'
    exact hasDerivAt_trajectory_constControl (x := x_s) hf_cont hf_bdd hf_lip hs0 ha hr'
  refine ⟨y_ext, fun r hr ↦ ?_, fun r' hr' ↦ ?_⟩
  · rw [hy_ext_eq_fwd r ⟨hr.1, hr.2.trans (by linarith)⟩]
    have h1 := trajectory_horizon_congr (x := x_s) hf_cont hf_bdd hf_lip hs0 hsτ
      (by linarith : τ ≤ τ + 1) hα hr
    have h2 := trajectory_horizon_congr (x := x_s) hf_cont hf_bdd hf_lip hs0 hsτ hτT hα hr
    exact h1.symm.trans h2
  · rcases lt_trichotomy r' s with hlt | rfl | hgt
    · have hcongr : y_ext =ᶠ[𝓝 r'] y_bwd :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun u hu ↦ hy_ext_eq_bwd u hu.le
      rw [hy_ext_eq_bwd r' hlt.le]
      exact (hd_bwd_Ioo r' ⟨hr'.1, hlt⟩).congr_of_eventuallyEq hcongr
    · have hd_left : HasDerivWithinAt y_ext (f (y_ext r') a) (Set.Iic r') r' := by
        have hd1 := hasDerivWithinAt_trajectory_constControl_Ici (x := x_s)
          hneg_cont hneg_bdd hneg_lip le_rfl zero_lt_one ha
        have hd1' : HasDerivWithinAt (trajectory negf 1 x_s 0 (constControl a)) (negf x_s a)
            (Set.Ici (r' - r')) (r' - r') := by
          simpa [sub_self] using hd1
        have hd2 : HasDerivWithinAt (fun u : ℝ ↦ r' - u) (-1) (Set.Iic r') r' := by
          simpa using HasDerivWithinAt.const_sub r' (hasDerivWithinAt_id r' (Set.Iic r'))
        have hcomp : HasDerivWithinAt (fun u : ℝ ↦ y_bwd u) (f x_s a) (Set.Iic r') r' := by
          have hc := hd1'.scomp r' hd2 (fun u hu ↦ by
            simp only [Set.mem_Iic] at hu
            simp only [Set.mem_Ici]; exact sub_le_sub_left hu r')
          have hval : (-1 : ℝ) • negf x_s a = f x_s a := by simp [negf]
          simpa [y_bwd, α, Function.comp_def, hval] using hc
        have heq_s : y_ext r' = x_s := by simp [y_ext, hy_bwd_s]
        have hcomp' : HasDerivWithinAt y_ext (f x_s a) (Set.Iic r') r' :=
          hcomp.congr (fun u hu ↦ hy_ext_eq_bwd u hu) (heq_s.trans hy_bwd_s.symm)
        rwa [heq_s]
      have hd_right : HasDerivWithinAt y_ext (f (y_ext r') a) (Set.Ici r') r' := by
        have hd1 := hasDerivWithinAt_trajectory_constControl (T := τ + 1) (x := x_s)
          hf_cont hf_bdd hf_lip hs0 (by linarith [hsτ]) ha (left_mem_Icc.mpr (by linarith [hsτ]))
        have hd1_ici : HasDerivWithinAt y_fwd (f x_s a) (Set.Ici r') r' := by
          simpa [y_fwd, α, trajectory_initial] using
            hd1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith [hsτ]))
        have heq_s : y_ext r' = x_s := by simp [y_ext, hy_bwd_s]
        rw [heq_s]
        exact hd1_ici.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE (by linarith [hsτ])) fun u hu ↦
            hy_ext_eq_fwd u hu)
          (heq_s.trans hy_fwd_s.symm)
      exact (hd_left.union hd_right).hasDerivAt
        (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
    · have hcongr : y_ext =ᶠ[𝓝 r'] y_fwd :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt hr'.2) fun u hu ↦
          hy_ext_eq_fwd u ⟨hu.1.le, hu.2.le⟩
      rw [hy_ext_eq_fwd r' ⟨hgt.le, hr'.2.le⟩]
      exact (hd_fwd_Ioo r' ⟨hgt, hr'.2⟩).congr_of_eventuallyEq hcongr

lemma satisfiesDriftDPPOn_of_constControl_dpp {A : Set (Euc m)}
    {f : Euc d → Euc m → Euc d} {ℓ : Euc d → Euc m → ℝ → ℝ} {T «λ» : ℝ}
    {Ω : Set (Euc d)} {u : Euc d → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ b ∈ A, ‖f x b - f y b‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hu_buc : IsBoundedUniformContinuousOn (Ω ×ˢ Set.Icc 0 T) (Function.uncurry u))
    (hconst : ∀ {s τ : ℝ} {x_s : Euc d} {a : Euc m},
      a ∈ A → 0 ≤ s → s < τ → τ < T →
      (∀ r ∈ Set.Icc s τ, trajectory f T x_s s (constControl a) r ∈ Ω) →
      u x_s s ≤
        (∫ ζ in s..τ, Real.exp (-«λ» * (ζ - s)) *
          ℓ (trajectory f T x_s s (constControl a) ζ) a ζ) +
        Real.exp (-«λ» * (τ - s)) * u (trajectory f T x_s s (constControl a) τ) τ) :
    SatisfiesDriftDPPOn A f ℓ T «λ» Ω u := by
  rw [satisfiesDriftDPPOn_iff]
  intro α hα x hx t ht s hs τ hτ
  rcases hτ.1.eq_or_lt with rfl | hsτ
  · simp
  have hex_le_T : exitTime f T Ω x t α ≤ T := exitTime_le f T Ω x t α
  have hsT : s ≤ T := hs.2.trans hex_le_T
  have hτT : τ < T := lt_of_lt_of_le hτ.2 hex_le_T
  have hs0 : 0 ≤ s := ht.1.trans hs.1
  let y := trajectory f T x t α
  have hy_cont : ContinuousOn y (Set.Icc t T) :=
    continuousOn_trajectory hf_cont hf_bdd hf_lip ht.1 ht.2 hα
  have hy_mem : ∀ r ∈ Set.Icc s τ, y r ∈ Ω := fun r hr ↦
    trajectory_mem_of_lt_exitTime ⟨hs.1.trans hr.1, hr.2.trans_lt hτ.2⟩
  obtain ⟨K, δ, hδ_pos, hK_comp, hK_sub, hK_ball⟩ :=
    exists_compact_nbhd_of_image_Icc hΩ hsτ.le
      (hy_cont.mono (Set.Icc_subset_Icc hs.1 hτT.le)) hy_mem
  obtain ⟨α_seq, hα_adm, hα_pw, hae_sτ, hunif⟩ :=
    exists_piecewiseConst_admissibleControls_tendsto (x := x) hA_comp hA_ne ht.1 hs.1 hsτ.le
      hτT.le hf_cont hf_bdd hf_lip hα
  have hℓ_sub_cont : Continuous (fun q : Euc d × A × ℝ ↦ ℓ q.1 q.2.1 (max 0 (min q.2.2 T))) :=
    hℓ_cont.comp_continuous (continuous_fst.prodMk ((continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd)).prodMk
      (continuous_const.max ((continuous_snd.comp continuous_snd).min continuous_const))))
      fun q ↦
        ⟨trivial, q.2.1.2, le_max_left 0 _, max_le (ht.1.trans ht.2) (min_le_right q.2.2 T)⟩
  have hcomp_integrand : ContinuousOn (fun q : (Euc d × Euc m) × ℝ ↦
      Real.exp (-«λ» * (q.2 - t)) * ℓ q.1.1 q.1.2 q.2)
      ((Set.univ ×ˢ A) ×ˢ Set.Icc 0 T) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_snd.sub continuous_const))).continuousOn).mul
      (hℓ_cont.comp ((continuous_fst.comp continuous_fst).continuousOn.prodMk
        (((continuous_snd.comp continuous_fst).continuousOn).prodMk continuous_snd.continuousOn))
        fun (_ : (Euc d × Euc m) × ℝ) hq ↦ ⟨trivial, hq.1.2, hq.2⟩)
  have hpw_dpp : ∀ (β : ℝ → Euc m), β ∈ admissibleControls A →
      IsPiecewiseConstControlOn A s τ β →
      (∀ r ∈ Set.Icc s τ, trajectory f T x t β r ∈ Ω) →
      Real.exp (-«λ» * (s - t)) * u (trajectory f T x t β s) s -
        Real.exp (-«λ» * (τ - t)) * u (trajectory f T x t β τ) τ ≤
        ∫ ζ in s..τ, Real.exp (-«λ» * (ζ - t)) * ℓ (trajectory f T x t β ζ) (β ζ) ζ := by
    intro β hβ ⟨k, grid, vals, hg0, hglast, hg_mono, hvals_mem, hβ_val⟩ hyβ_Ω
    let yb := trajectory f T x t β
    have hyb_cont : ContinuousOn yb (Set.Icc t T) :=
      continuousOn_trajectory hf_cont hf_bdd hf_lip ht.1 ht.2 hβ
    have hint_β : IntegrableOn
        (fun ζ ↦ Real.exp (-«λ» * (ζ - t)) * ℓ (yb ζ) (β ζ) ζ) (Set.Icc s τ) := by
      let ybMap : C(Set.Icc t T, Euc d) :=
        ⟨Set.domRestrict (Set.Icc t T) yb, continuousOn_iff_continuous_domRestrict.mp hyb_cont⟩
      have hβ_sub : Measurable (fun ζ : ℝ ↦ (⟨β (max ζ 0), hβ.2 (le_max_right ζ 0)⟩ : A)) :=
        Measurable.subtype_mk (h := fun ζ ↦ hβ.2 (le_max_right ζ 0))
          (hβ.1.comp (Measurable.subtype_mk (h := fun ζ ↦ le_max_right ζ 0)
            (measurable_id.max measurable_const)))
      have hℓ_meas : AEStronglyMeasurable (fun ζ ↦ ℓ (yb ζ) (β ζ) ζ)
          (volume.restrict (Set.Icc s τ)) := by
        refine (hℓ_sub_cont.measurable.comp
          ((ybMap.continuous.Icc_extend' (h := ht.2)).measurable.prodMk
            (hβ_sub.prodMk measurable_id))).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with ζ hζ
        have hy_ζ : IccExtend ht.2 ybMap ζ = yb ζ :=
          IccExtend_of_mem ht.2 ybMap ⟨hs.1.trans hζ.1, hζ.2.trans hτT.le⟩
        simp only [Function.comp_apply, id_eq, hy_ζ, max_eq_left (hs0.trans hζ.1),
          max_eq_right (hs0.trans hζ.1), min_eq_left (hζ.2.trans hτT.le)]
      have hexp_meas : AEStronglyMeasurable (fun ζ ↦ Real.exp (-«λ» * (ζ - t)))
          (volume.restrict (Set.Icc s τ)) :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable
      have hmap_Mℓ : ContinuousOn (fun q : ℝ × Euc m × ℝ ↦ (yb q.1, q.2.1, q.2.2))
          (Set.Icc s τ ×ˢ (A ×ˢ Set.Icc 0 T)) :=
        ((hyb_cont.mono (Set.Icc_subset_Icc hs.1 hτT.le)).comp continuousOn_fst
          fun _ (hq : _ ∈ Set.Icc s τ ×ˢ (A ×ˢ Set.Icc 0 T)) ↦ hq.1).prodMk
          (((continuous_fst.comp continuous_snd).continuousOn).prodMk
            ((continuous_snd.comp continuous_snd).continuousOn))
      obtain ⟨Mℓ, hMℓ⟩ := ((isCompact_Icc (a := s) (b := τ)).prod
        (hA_comp.prod (isCompact_Icc (a := (0 : ℝ)) (b := T)))).bddAbove_image
        (hℓ_cont.norm.comp hmap_Mℓ
          fun _ (hq : _ ∈ Set.Icc s τ ×ˢ (A ×ˢ Set.Icc 0 T)) ↦ ⟨trivial, hq.2.1, hq.2.2⟩)
      refine (integrableOn_const (C := Real.exp (|«λ»| * T) * max Mℓ 0)
        (hs := isCompact_Icc.measure_lt_top.ne)).mono' (hexp_meas.mul hℓ_meas) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ζ hζ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_b : Real.exp (-«λ» * (ζ - t)) ≤ Real.exp (|«λ»| * T) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -«λ» * (ζ - t) ≤ |«λ»| * (ζ - t) :=
          mul_le_mul_of_nonneg_right (neg_le_abs _) (sub_nonneg.mpr (hs.1.trans hζ.1))
        have h2 : |«λ»| * (ζ - t) ≤ |«λ»| * T :=
          mul_le_mul_of_nonneg_left (by linarith [ht.1, hζ.2, hτT]) (abs_nonneg _)
        linarith only [h1, h2]
      have hℓ_b : |ℓ (yb ζ) (β ζ) ζ| ≤ max Mℓ 0 :=
        (hMℓ ⟨(ζ, β ζ, ζ), ⟨hζ, hβ.2 (hs0.trans hζ.1), hs0.trans hζ.1, hζ.2.trans hτT.le⟩,
          rfl⟩).trans (le_max_left _ _)
      exact mul_le_mul hexp_b hℓ_b (abs_nonneg _) (Real.exp_pos _).le
    have hstep (j : Fin k) :
        Real.exp (-«λ» * (grid j.castSucc - t)) * u (yb (grid j.castSucc)) (grid j.castSucc) -
          Real.exp (-«λ» * (grid j.succ - t)) * u (yb (grid j.succ)) (grid j.succ) ≤
          ∫ ζ in (grid j.castSucc)..(grid j.succ),
            Real.exp (-«λ» * (ζ - t)) * ℓ (yb ζ) (β ζ) ζ := by
      have hg_j_ge : s ≤ grid j.castSucc := hg0 ▸ hg_mono (Fin.zero_le _)
      have hg_j1_le : grid j.succ ≤ τ := hglast ▸ hg_mono (Fin.le_last _)
      have hle_j : grid j.castSucc ≤ grid j.succ := hg_mono (Fin.castSucc_le_succ j)
      rcases hle_j.eq_or_lt with heq_j | hlt_j
      · simp [heq_j]
      have hflow_j : ∀ r ∈ Set.Icc (grid j.castSucc) (grid j.succ),
          trajectory f T (yb (grid j.castSucc)) (grid j.castSucc) (constControl (vals j)) r =
            yb r := by
        intro r hr
        have hc1 := trajectory_congr_Ico (T := grid j.succ) (x := yb (grid j.castSucc))
          hf_cont hf_bdd hf_lip (hs0.trans hg_j_ge) hle_j
          (constControl_mem_admissibleControls (hvals_mem j)) hβ
          (fun u hu ↦ (hβ_val j u hu).symm) hr
        have hc2 := trajectory_horizon_congr (T₁ := grid j.succ) (T₂ := T)
          (x := yb (grid j.castSucc)) hf_cont hf_bdd hf_lip (hs0.trans hg_j_ge) hle_j
          (hg_j1_le.trans hτT.le) (constControl_mem_admissibleControls (hvals_mem j)) hr
        have hc3 := trajectory_horizon_congr (T₁ := grid j.succ) (T₂ := T)
          (x := yb (grid j.castSucc)) hf_cont hf_bdd hf_lip (hs0.trans hg_j_ge) hle_j
          (hg_j1_le.trans hτT.le) hβ hr
        rw [← hc2, hc1, hc3]
        exact trajectory_flow hf_cont hf_bdd hf_lip ht.1 (hs.1.trans hg_j_ge)
          (hle_j.trans (hg_j1_le.trans hτT.le)) hβ ⟨hr.1, hr.2.trans (hg_j1_le.trans hτT.le)⟩
      have hcell := hconst (hvals_mem j) (hs0.trans hg_j_ge) hlt_j (hg_j1_le.trans_lt hτT)
        (fun r hr ↦ by rw [hflow_j r hr]; exact hyβ_Ω r ⟨hg_j_ge.trans hr.1, hr.2.trans hg_j1_le⟩)
      rw [hflow_j (grid j.succ) (right_mem_Icc.mpr hlt_j.le)] at hcell
      have hmul := mul_le_mul_of_nonneg_left hcell
        (Real.exp_pos (-«λ» * (grid j.castSucc - t))).le
      have hexp_lhs : Real.exp (-«λ» * (grid j.castSucc - t)) *
          (Real.exp (-«λ» * (grid j.succ - grid j.castSucc)) * u (yb (grid j.succ)) (grid j.succ)) =
          Real.exp (-«λ» * (grid j.succ - t)) * u (yb (grid j.succ)) (grid j.succ) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have hexp_int : Real.exp (-«λ» * (grid j.castSucc - t)) *
          (∫ ζ in (grid j.castSucc)..(grid j.succ),
            Real.exp (-«λ» * (ζ - grid j.castSucc)) *
              ℓ (trajectory f T (yb (grid j.castSucc)) (grid j.castSucc)
                (constControl (vals j)) ζ) (vals j) ζ) =
          ∫ ζ in (grid j.castSucc)..(grid j.succ),
            Real.exp (-«λ» * (ζ - t)) * ℓ (yb ζ) (β ζ) ζ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ ζ : ℝ, ζ ≠ grid j.succ by simp [ae_iff, measure_singleton]] with
          ζ hne hζ
        rw [uIoc_of_le hlt_j.le] at hζ
        have hζ_oo : ζ ∈ Set.Ioo (grid j.castSucc) (grid j.succ) := ⟨hζ.1, hζ.2.lt_of_ne hne⟩
        rw [hflow_j ζ (Set.Ioo_subset_Icc_self hζ_oo),
          hβ_val j ζ ⟨hζ_oo.1.le, hζ_oo.2⟩, ← mul_assoc, ← Real.exp_add]
        congr 2; ring
      linarith only [hmul, hexp_lhs, hexp_int]
    have htele : ∀ m (hm : m ≤ k),
        Real.exp (-«λ» * (s - t)) * u (yb s) s -
          Real.exp (-«λ» * (grid ⟨m, Nat.lt_succ_of_le hm⟩ - t)) *
            u (yb (grid ⟨m, Nat.lt_succ_of_le hm⟩)) (grid ⟨m, Nat.lt_succ_of_le hm⟩) ≤
          ∫ ζ in s..(grid ⟨m, Nat.lt_succ_of_le hm⟩),
            Real.exp (-«λ» * (ζ - t)) * ℓ (yb ζ) (β ζ) ζ := by
      intro m hm
      induction m with
      | zero =>
        have hz0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = 0 := rfl
        rw [hz0, hg0]; simp
      | succ m ih =>
        have hm' : m ≤ k := Nat.le_of_succ_le hm
        have ih' := ih hm'
        let j : Fin k := ⟨m, hm⟩
        have hstep_j := hstep j
        have hi1 : IntervalIntegrable
            (fun ζ ↦ Real.exp (-«λ» * (ζ - t)) * ℓ (yb ζ) (β ζ) ζ) volume s (grid j.castSucc) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le (hg0 ▸ hg_mono (Fin.zero_le _))).mpr
            (hint_β.mono_set (Set.Icc_subset_Icc_right (hglast ▸ hg_mono (Fin.le_last _))))
        have hi2 : IntervalIntegrable
            (fun ζ ↦ Real.exp (-«λ» * (ζ - t)) * ℓ (yb ζ) (β ζ) ζ) volume
            (grid j.castSucc) (grid j.succ) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le (hg_mono (Fin.castSucc_le_succ j))).mpr
            (hint_β.mono_set (Set.Icc_subset_Icc (hg0 ▸ hg_mono (Fin.zero_le _))
              (hglast ▸ hg_mono (Fin.le_last _))))
        have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hcast : (⟨m, Nat.lt_succ_of_le hm'⟩ : Fin (k + 1)) = j.castSucc := rfl
        have hsucc : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = j.succ := rfl
        rw [hcast] at ih'
        rw [hsucc, ← hadj]
        linarith only [ih', hstep_j]
    have hfinal := htele k le_rfl
    have hlast : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k := rfl
    rwa [hlast, hglast] at hfinal
  have hev_in_K : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Set.Icc s τ, trajectory f T x t (α_seq n) r ∈ K := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) δ hδ_pos] with n hn r hr
    apply hK_ball r hr
    rw [Metric.mem_closedBall, dist_comm]
    exact (hn r ⟨hs.1.trans hr.1, hr.2.trans hτT.le⟩).le
  have hlim_lhs : Tendsto (fun n : ℕ ↦
      Real.exp (-«λ» * (s - t)) * u (trajectory f T x t (α_seq n) s) s -
        Real.exp (-«λ» * (τ - t)) * u (trajectory f T x t (α_seq n) τ) τ) atTop
      (𝓝 (Real.exp (-«λ» * (s - t)) * u (y s) s - Real.exp (-«λ» * (τ - t)) * u (y τ) τ)) := by
    have hu_cont_Ω := hu_buc.continuousOn
    have hys : Tendsto (fun n : ℕ ↦ (trajectory f T x t (α_seq n) s, s)) atTop
        (𝓝[Ω ×ˢ Set.Icc 0 T] (y s, s)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((hunif.tendsto_at ⟨hs.1, hsT⟩).prodMk_nhds tendsto_const_nhds)
      · filter_upwards [hev_in_K] with n hn
        exact ⟨hK_sub (hn s (left_mem_Icc.mpr hsτ.le)), hs0, hsT⟩
    have hyτ : Tendsto (fun n : ℕ ↦ (trajectory f T x t (α_seq n) τ, τ)) atTop
        (𝓝[Ω ×ˢ Set.Icc 0 T] (y τ, τ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((hunif.tendsto_at ⟨hs.1.trans hsτ.le, hτT.le⟩).prodMk_nhds tendsto_const_nhds)
      · filter_upwards [hev_in_K] with n hn
        exact ⟨hK_sub (hn τ (right_mem_Icc.mpr hsτ.le)), hs0.trans hsτ.le, hτT.le⟩
    have h1 := ((hu_cont_Ω (y s, s) ⟨hy_mem s (left_mem_Icc.mpr hsτ.le), hs0,
      hsT⟩).tendsto.comp hys).const_mul (Real.exp (-«λ» * (s - t)))
    have h2 := ((hu_cont_Ω (y τ, τ) ⟨hy_mem τ (right_mem_Icc.mpr hsτ.le), hs0.trans hsτ.le,
      hτT.le⟩).tendsto.comp hyτ).const_mul (Real.exp (-«λ» * (τ - t)))
    exact h1.sub h2
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ∫ ζ in s..τ, Real.exp (-«λ» * (ζ - t)) *
        ℓ (trajectory f T x t (α_seq n) ζ) (α_seq n ζ) ζ) atTop
      (𝓝 (∫ ζ in s..τ, Real.exp (-«λ» * (ζ - t)) * ℓ (y ζ) (α ζ) ζ)) := by
    simp_rw [intervalIntegral.integral_of_le hsτ.le]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_in_K
    obtain ⟨Mℓ_K, hMℓ_K⟩ := (hK_comp.prod
      (hA_comp.prod (isCompact_Icc (a := (0 : ℝ)) (b := T)))).bddAbove_image
      (hℓ_cont.norm.mono fun _ hq ↦ ⟨trivial, hq.2.1, hq.2.2⟩)
    let C_dom : ℝ := Real.exp (|«λ»| * T) * max Mℓ_K 0
    have hshift : Tendsto (fun k : ℕ ↦
        ∫ ζ in Set.Ioc s τ, Real.exp (-«λ» * (ζ - t)) *
          ℓ (trajectory f T x t (α_seq (k + N₀)) ζ) (α_seq (k + N₀) ζ) ζ) atTop
        (𝓝 (∫ ζ in Set.Ioc s τ, Real.exp (-«λ» * (ζ - t)) * ℓ (y ζ) (α ζ) ζ)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C_dom)
        (fun k ↦ ?_) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun k ↦ ?_) ?_
      · have hyk := continuousOn_trajectory (x := x) hf_cont hf_bdd hf_lip ht.1 ht.2
          (hα_adm (k + N₀))
        let ykMap : C(Set.Icc t T, Euc d) :=
          ⟨Set.domRestrict (Set.Icc t T) (trajectory f T x t (α_seq (k + N₀))),
            continuousOn_iff_continuous_domRestrict.mp hyk⟩
        have hαk_sub : Measurable (fun ζ : ℝ ↦
            (⟨α_seq (k + N₀) (max ζ 0), (hα_adm (k + N₀)).2 (le_max_right ζ 0)⟩ : A)) :=
          Measurable.subtype_mk (h := fun ζ ↦ (hα_adm (k + N₀)).2 (le_max_right ζ 0))
            ((hα_adm (k + N₀)).1.comp (Measurable.subtype_mk (h := fun ζ ↦ le_max_right ζ 0)
              (measurable_id.max measurable_const)))
        have hℓ_meas : AEStronglyMeasurable
            (fun ζ ↦ ℓ (trajectory f T x t (α_seq (k + N₀)) ζ) (α_seq (k + N₀) ζ) ζ)
            (volume.restrict (Set.Ioc s τ)) := by
          refine (hℓ_sub_cont.measurable.comp
            ((ykMap.continuous.Icc_extend' (h := ht.2)).measurable.prodMk
              (hαk_sub.prodMk measurable_id))).aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with ζ hζ
          have hy_ζ : IccExtend ht.2 ykMap ζ = trajectory f T x t (α_seq (k + N₀)) ζ :=
            IccExtend_of_mem ht.2 ykMap ⟨hs.1.trans hζ.1.le, hζ.2.trans hτT.le⟩
          simp only [Function.comp_apply, id_eq, hy_ζ, max_eq_left (hs0.trans hζ.1.le),
            max_eq_right (hs0.trans hζ.1.le), min_eq_left (hζ.2.trans hτT.le)]
        have hexp_meas : AEStronglyMeasurable (fun ζ ↦ Real.exp (-«λ» * (ζ - t)))
            (volume.restrict (Set.Ioc s τ)) :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable
        exact hexp_meas.mul hℓ_meas
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ζ hζ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_b : Real.exp (-«λ» * (ζ - t)) ≤ Real.exp (|«λ»| * T) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : -«λ» * (ζ - t) ≤ |«λ»| * (ζ - t) :=
            mul_le_mul_of_nonneg_right (neg_le_abs _) (sub_nonneg.mpr (hs.1.trans hζ.1.le))
          have h2 : |«λ»| * (ζ - t) ≤ |«λ»| * T :=
            mul_le_mul_of_nonneg_left (by linarith [ht.1, hζ.2, hτT]) (abs_nonneg _)
          linarith only [h1, h2]
        have hℓ_b : |ℓ (trajectory f T x t (α_seq (k + N₀)) ζ) (α_seq (k + N₀) ζ) ζ| ≤
            max Mℓ_K 0 :=
          (hMℓ_K ⟨(trajectory f T x t (α_seq (k + N₀)) ζ, α_seq (k + N₀) ζ, ζ),
            ⟨hN₀ (k + N₀) (Nat.le_add_left N₀ k) ζ (Set.Ioc_subset_Icc_self hζ),
              (hα_adm (k + N₀)).2 (hs0.trans hζ.1.le), hs0.trans hζ.1.le, hζ.2.trans hτT.le⟩,
            rfl⟩).trans (le_max_left _ _)
        exact mul_le_mul hexp_b hℓ_b (abs_nonneg _) (Real.exp_pos _).le
      · have hae_ioc : ∀ᵐ ζ : ℝ ∂volume.restrict (Set.Ioc s τ),
            Tendsto (fun n ↦ α_seq n ζ) atTop (𝓝 (α ζ)) :=
          ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hae_sτ
        filter_upwards [hae_ioc, ae_restrict_mem measurableSet_Ioc] with ζ hζ_α hζ
        have hlim_pair : Tendsto (fun k : ℕ ↦
            ((trajectory f T x t (α_seq (k + N₀)) ζ, α_seq (k + N₀) ζ), ζ)) atTop
            (𝓝[((Set.univ ×ˢ A) ×ˢ Set.Icc 0 T)] ((y ζ, α ζ), ζ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hy_lim := (hunif.tendsto_at
              ⟨hs.1.trans hζ.1.le, hζ.2.trans hτT.le⟩).comp (tendsto_add_atTop_nat N₀)
            exact (hy_lim.prodMk_nhds (hζ_α.comp (tendsto_add_atTop_nat N₀))).prodMk_nhds
              tendsto_const_nhds
          · exact Eventually.of_forall fun k ↦
              ⟨⟨trivial, (hα_adm (k + N₀)).2 (hs0.trans hζ.1.le)⟩,
                hs0.trans hζ.1.le, hζ.2.trans hτT.le⟩
        exact (hcomp_integrand ((y ζ, α ζ), ζ) ⟨⟨trivial, hα.2 (hs0.trans hζ.1.le)⟩,
          hs0.trans hζ.1.le, hζ.2.trans hτT.le⟩).tendsto.comp hlim_pair
    exact (tendsto_add_atTop_iff_nat N₀).mp hshift
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [hev_in_K] with n hn
  exact hpw_dpp (α_seq n) (hα_adm n) (hα_pw n) fun r hr ↦ hK_sub (hn r hr)

end DriftChattering

end Papers.arxiv_2012_07705
