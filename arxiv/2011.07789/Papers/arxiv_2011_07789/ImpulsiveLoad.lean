module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-hua Weng, Tao Chen, Nan-jing Huang,
   Donal O'Regan, "A new class of fractional impulsive differential hemivariational inequalities
   with an application", arXiv:2011.07789v1, https://arxiv.org/abs/2011.07789. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07789.Existence

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Impulsive-Load Extension of FIDHVI Well-Posedness

In Section 5 (`\bm{H}(\bm{f})`, line 763 of `main.tex`), the volume body-force density `f₀` is
allowed to lie in `ℐ𝒞(Q; L²(V; ℝⁿ))` rather than `C([0, T]; L²(V; ℝⁿ))`, so the induced load
`t ↦ g(t, z)` is piecewise continuous on the subintervals of `g` (`IsImpulsiveCont g`) rather
than globally continuous on `[0, T]`. This module extends Theorem 3.1 (`\label{hv+zxdl}`) to
piecewise-continuous `m_g`-Lipschitz loads `gOp`.

## Main declarations

* `Papers.«arxiv-2011.07789».existsUnique_fidhvi_of_impulsiveLoad`: unique mild solvability of
  Problem 2.1 when `∀ x, IsImpulsiveCont g (fun t ↦ gOp t x)`.
* `Papers.«arxiv-2011.07789».existsUnique_fidhvi_diff_of_impulsiveLoad`: unique regularized Caputo
  differential solvability under the same impulsive-load assumption.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti Topology VariationalAnalysis
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_07789

section BieleckiVolterra

private lemma bielecki_kernel_integral_le_aux {κ lam a b : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hab : a ≤ b) (hlam : 0 < lam) :
    ∫ s in Ioo a b, (b - s) ^ (κ - 1) * Real.exp (-lam * (b - s)) ≤
      lam ^ (-κ) * (1 / κ + 1) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Ioo_self, setIntegral_empty]
    exact mul_nonneg (Real.rpow_nonneg hlam.le _) (by positivity)
  · have hsub : ∫ s in Ioo a b, (b - s) ^ (κ - 1) * Real.exp (-lam * (b - s)) =
        ∫ u in Ioo 0 (b - a), u ^ (κ - 1) * Real.exp (-lam * u) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hlt.le,
        ← intervalIntegral.integral_of_le (sub_pos.mpr hlt).le]
      have hcomp :
          (∫ s in a..b, (b - s) ^ (κ - 1) * Real.exp (-lam * (b - s))) =
            ∫ u in b - b..b - a, u ^ (κ - 1) * Real.exp (-lam * u) :=
        intervalIntegral.integral_comp_sub_left
          (fun u ↦ u ^ (κ - 1) * Real.exp (-lam * u)) b (a := a) (b := b)
      rwa [sub_self] at hcomp
    rw [hsub]
    let d : ℝ := min (b - a) (lam⁻¹)
    have hd_pos : 0 < d := lt_min (sub_pos.mpr hlt) (inv_pos.mpr hlam)
    have hd_le_ba : d ≤ b - a := min_le_left _ _
    have hd_le_inv : d ≤ lam⁻¹ := min_le_right _ _
    have hint_all : IntegrableOn (fun u : ℝ ↦ u ^ (κ - 1) * Real.exp (-lam * u))
        (Ioo 0 (b - a)) volume := by
      have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (κ - 1)) (Ioo 0 (b - a)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hlt).le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine hpow.mono'
        (((measurable_id.pow_const _).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable)
          |>.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
    have hsplit : ∫ u in Ioo 0 (b - a), u ^ (κ - 1) * Real.exp (-lam * u) =
        (∫ u in Ioo 0 d, u ^ (κ - 1) * Real.exp (-lam * u)) +
          ∫ u in Ioo d (b - a), u ^ (κ - 1) * Real.exp (-lam * u) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (sub_pos.mpr hlt).le,
        ← intervalIntegral.integral_of_le hd_pos.le,
        ← intervalIntegral.integral_of_le hd_le_ba]
      have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hlt).le).mpr hint_all
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (uIcc_subset_uIcc_left
          (by rw [uIcc_of_le (sub_pos.mpr hlt).le]; exact ⟨hd_pos.le, hd_le_ba⟩)))
        (hi.mono_set (uIcc_subset_uIcc_right
          (by rw [uIcc_of_le (sub_pos.mpr hlt).le]; exact ⟨hd_pos.le, hd_le_ba⟩)))).symm
    have hhead : ∫ u in Ioo 0 d, u ^ (κ - 1) * Real.exp (-lam * u) ≤ lam ^ (-κ) * (1 / κ) := by
      have hpow_d : IntegrableOn (fun u : ℝ ↦ u ^ (κ - 1)) (Ioo 0 d) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hd_pos.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      have h1 : ∫ u in Ioo 0 d, u ^ (κ - 1) * Real.exp (-lam * u) ≤
          ∫ u in Ioo 0 d, u ^ (κ - 1) :=
        setIntegral_mono_on (hint_all.mono_set (Ioo_subset_Ioo_right hd_le_ba))
          hpow_d measurableSet_Ioo fun u hu ↦
            mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _)
              (Real.exp_le_one_iff.mpr (by nlinarith [hu.1]))
      have h2 : ∫ u in Ioo 0 d, u ^ (κ - 1) = d ^ κ / κ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd_pos.le,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel,
          Real.zero_rpow hκ0.ne', sub_zero]
      have h3 : d ^ κ ≤ lam ^ (-κ) := by
        rw [Real.rpow_neg hlam.le, ← Real.inv_rpow hlam.le]
        exact Real.rpow_le_rpow hd_pos.le hd_le_inv hκ0.le
      calc ∫ u in Ioo 0 d, u ^ (κ - 1) * Real.exp (-lam * u)
          ≤ d ^ κ / κ := h1.trans_eq h2
        _ ≤ lam ^ (-κ) / κ := div_le_div_of_nonneg_right h3 hκ0.le
        _ = lam ^ (-κ) * (1 / κ) := by ring
    have htail : ∫ u in Ioo d (b - a), u ^ (κ - 1) * Real.exp (-lam * u) ≤ lam ^ (-κ) := by
      rcases hd_le_ba.eq_or_lt with hdeq | hdlt
      · rw [hdeq, Ioo_self, setIntegral_empty]
        exact Real.rpow_nonneg hlam.le _
      · have hd_eq_inv : d = lam⁻¹ :=
          min_eq_right (le_of_not_ge fun hge ↦ hdlt.ne (min_eq_left hge))
        have hexp_cont : Continuous (fun u : ℝ ↦ lam ^ (1 - κ) * Real.exp (-lam * u)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        have hexp_int : IntegrableOn
            (fun u : ℝ ↦ lam ^ (1 - κ) * Real.exp (-lam * u)) (Ioo d (b - a)) volume :=
          hexp_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have h1 : ∫ u in Ioo d (b - a), u ^ (κ - 1) * Real.exp (-lam * u) ≤
            ∫ u in Ioo d (b - a), lam ^ (1 - κ) * Real.exp (-lam * u) := by
          refine setIntegral_mono_on (hint_all.mono_set (Ioo_subset_Ioo_left hd_pos.le))
            hexp_int measurableSet_Ioo fun u hu ↦ ?_
          have hu_ge : lam⁻¹ ≤ u := hd_eq_inv ▸ hu.1.le
          have hpow_le : u ^ (κ - 1) ≤ (lam⁻¹) ^ (κ - 1) :=
            Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hlam) hu_ge (by linarith)
          have hinv_eq : (lam⁻¹) ^ (κ - 1) = lam ^ (1 - κ) := by
            rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le, show -(κ - 1) = 1 - κ by ring]
          rw [← hinv_eq]
          exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
        have hprim : ∀ x : ℝ,
            HasDerivAt (fun u : ℝ ↦ -lam ^ (-κ) * Real.exp (-lam * u))
              (lam ^ (1 - κ) * Real.exp (-lam * x)) x := fun x ↦ by
          have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-lam * u))
              (Real.exp (-lam * x) * (-lam * 1)) x :=
            Real.hasDerivAt_exp (-lam * x) |>.comp x ((hasDerivAt_id x).const_mul (-lam))
          refine (hd_exp.const_mul (-lam ^ (-κ))).congr_deriv ?_
          have hpow_mul : lam ^ (-κ) * lam = lam ^ (1 - κ) := by
            calc lam ^ (-κ) * lam = lam ^ (-κ) * lam ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = lam ^ (-κ + 1) := (Real.rpow_add hlam (-κ) 1).symm
              _ = lam ^ (1 - κ) := by congr 1; ring
          calc -lam ^ (-κ) * (Real.exp (-lam * x) * (-lam * 1))
              = (lam ^ (-κ) * lam) * Real.exp (-lam * x) := by ring
            _ = lam ^ (1 - κ) * Real.exp (-lam * x) := by rw [hpow_mul]
        have h2 : ∫ u in Ioo d (b - a), lam ^ (1 - κ) * Real.exp (-lam * u) =
            (-lam ^ (-κ) * Real.exp (-lam * (b - a))) -
              (-lam ^ (-κ) * Real.exp (-lam * d)) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hdlt.le]
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x _ ↦ hprim x) (hexp_cont.intervalIntegrable d (b - a))
        have hexp_d : Real.exp (-lam * d) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hd_pos])
        have hba_nn : 0 ≤ lam ^ (-κ) * Real.exp (-lam * (b - a)) :=
          mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.exp_pos _).le
        have hd_bound : lam ^ (-κ) * Real.exp (-lam * d) ≤ lam ^ (-κ) :=
          mul_le_of_le_one_right (Real.rpow_nonneg hlam.le _) hexp_d
        linarith [h1, h2]
    linarith [hsplit, hhead, htail]

private lemma existsUnique_impulsive_fractional_volterra_of_subinterval
    {m : ℕ} {g : ImpulseGrid m}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {κ p L : ℝ} {φ : ℝ → ℝ} {F : ℝ → E → E}
    (hp : 0 < p) (hpκ : p < κ) (hκ1 : κ < 1) (hL : 0 ≤ L)
    (hφ : MemLp φ (ENNReal.ofReal (1 / p)) (volume.restrict (Icc 0 g.T)))
    (hφ_nn : ∀ t ∈ Icc 0 g.T, 0 ≤ φ t)
    (hF_sub : ∀ (j : Fin (m + 1)) (x : E), ContinuousOn (fun t ↦ F t x) (g.subinterval j))
    (hF_lip : ∀ t ∈ Icc 0 g.T, ∀ x y : E, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hF_dom : ∀ t ∈ Icc 0 g.T, ∀ x : E, ‖F t x‖ ≤ φ t)
    (z₀ : E) (Θ : Fin m → E → E) :
    ∃! z : ImpulsiveCont g E, ∀ t ∈ Icc 0 g.T,
      z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
        riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z s)) t := by
  have hκ0 : 0 < κ := hp.trans hpκ
  have hGκ : 0 < Real.Gamma κ := Real.Gamma_pos_of_pos hκ0
  have hmeas_comp : ∀ u : ℝ → E,
      (∀ j : Fin (m + 1), ContinuousOn u (g.subinterval j)) →
      AEStronglyMeasurable (fun s ↦ F s (u s)) (volume.restrict (Icc 0 g.T)) := by
    intro u hu
    rw [← g.iUnion_subinterval_eq_Icc]
    refine aestronglyMeasurable_iUnion_iff.mpr fun j ↦ ?_
    have hcont_sub : ContinuousOn (fun s ↦ F s (u s)) (g.subinterval j) := by
      intro t₀ ht₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have h1 : ∀ᶠ t in 𝓝[g.subinterval j] t₀, dist (F t (u t₀)) (F t₀ (u t₀)) < ε / 2 :=
        (hF_sub j (u t₀) t₀ ht₀).eventually (Metric.ball_mem_nhds _ (half_pos hε))
      have h2 : ∀ᶠ t in 𝓝[g.subinterval j] t₀, L * dist (u t) (u t₀) < ε / 2 := by
        rcases hL.eq_or_lt with rfl | hLpos
        · exact Eventually.of_forall fun _ ↦ by simp [half_pos hε]
        · filter_upwards [(hu j t₀ ht₀).eventually
              (Metric.ball_mem_nhds _ (div_pos (half_pos hε) hLpos))] with t ht
          exact (lt_div_iff₀' hLpos).mp ht
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (h1.and h2)
      refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
      obtain ⟨hx1, hx2⟩ := hδ ⟨hdist, ht⟩
      have hlip : dist (F t (u t)) (F t (u t₀)) ≤ L * dist (u t) (u t₀) := by
        simpa [dist_eq_norm] using hF_lip t (g.subinterval_subset_Icc j ht) (u t) (u t₀)
      calc dist (F t (u t)) (F t₀ (u t₀))
          ≤ dist (F t (u t)) (F t (u t₀)) + dist (F t (u t₀)) (F t₀ (u t₀)) :=
            dist_triangle _ _ _
        _ ≤ L * dist (u t) (u t₀) + dist (F t (u t₀)) (F t₀ (u t₀)) := by gcongr
        _ < ε / 2 + ε / 2 := add_lt_add hx2 hx1
        _ = ε := add_halves ε
    exact hcont_sub.aestronglyMeasurable (g.measurableSet_subinterval j)
  let K_const : ℝ := (L / Real.Gamma κ) * (1 / κ + 1)
  let lam : ℝ := (max 1 (2 * K_const)) ^ (1 / κ)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  have hbielecki_half :
      ∀ {a b : ℝ}, a ≤ b →
        (L / Real.Gamma κ) *
            ∫ s in Ioo a b, (b - s) ^ (κ - 1) * Real.exp (-lam * (b - s)) ≤
          (1 / 2 : ℝ) := by
    intro a b hab
    have hb := bielecki_kernel_integral_le_aux hκ0 hκ1 hab hlam_pos
    have hlam_rpow : lam ^ (-κ) = (max 1 (2 * K_const))⁻¹ := by
      dsimp only [lam]
      rw [← Real.rpow_mul (le_trans zero_le_one (le_max_left _ _)),
        show 1 / κ * -κ = -1 by field_simp [hκ0.ne'], Real.rpow_neg_one]
    have hmax_pos : 0 < max 1 (2 * K_const) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hK_le : K_const * (max 1 (2 * K_const))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hmax_pos]
      linarith [le_max_right (1 : ℝ) (2 * K_const)]
    calc (L / Real.Gamma κ) * ∫ s in Ioo a b, (b - s) ^ (κ - 1) * Real.exp (-lam * (b - s))
        ≤ (L / Real.Gamma κ) * (lam ^ (-κ) * (1 / κ + 1)) :=
          mul_le_mul_of_nonneg_left hb (div_nonneg hL hGκ.le)
      _ = K_const * lam ^ (-κ) := by dsimp only [K_const]; ring
      _ = K_const * (max 1 (2 * K_const))⁻¹ := by rw [hlam_rpow]
      _ ≤ 1 / 2 := hK_le
  have hexists_prefix : ∀ n : ℕ, (hn : n ≤ m + 1) →
      ∃ z : ImpulsiveCont g E, ∀ j : Fin (m + 1), j.val < n → ∀ t ∈ g.subinterval j,
        z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
          riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z s)) t := by
    intro n
    induction n with
    | zero =>
      exact fun _ ↦ ⟨0, fun j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨z_prev, hz_prev⟩ := ih (Nat.le_of_succ_le hn)
      let k : Fin (m + 1) := ⟨n, hn⟩
      let a : ℝ := g.τ k.castSucc
      have ha_nn : 0 ≤ a := (g.grid_mem_Icc k.castSucc).1
      let c_step : E :=
        z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k.val), Θ i (z_prev (g.node i))
      let splice : C(g.closedPiece k, E) → ImpulsiveCont g E := fun w ↦
        { pieces := fun j ↦ if hjk : j = k then hjk ▸ w else z_prev.pieces j }
      have hsplice_lt : ∀ (w : C(g.closedPiece k, E)) {j : Fin (m + 1)}, j.val < n →
          ∀ t ∈ g.subinterval j, splice w t = z_prev t := by
        intro w j hj t ht
        have hne : j ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
        rw [(splice w).eval_eq_piece_of_mem_subinterval ht,
          z_prev.eval_eq_piece_of_mem_subinterval ht]
        dsimp only [splice]; simp [hne]
      have hsplice_on : ∀ (w : C(g.closedPiece k, E)) {t : ℝ} (ht : t ∈ g.subinterval k),
          splice w t = w ⟨t, g.subinterval_subset_closedPiece k ht⟩ := by
        intro w t ht
        rw [(splice w).eval_eq_piece_of_mem_subinterval ht]
        dsimp only [splice]; simp
      have hsplice_prev : ∀ (w : C(g.closedPiece k, E)) {s : ℝ}, s ∈ Icc 0 a → k ≠ 0 →
          splice w s = z_prev s := by
        intro w s hsa hkne
        have hsIcc : s ∈ Icc 0 g.T := ⟨hsa.1, hsa.2.trans ((g.grid_mem_Icc k.castSucc).2)⟩
        let j := g.pieceIndex s
        have hmem := g.mem_subinterval_pieceIndex hsIcc
        obtain ⟨kprev, hkprev⟩ := Fin.eq_succ_of_ne_zero hkne
        have hsa' : s ≤ g.τ kprev.castSucc.succ := by
          have heq : kprev.castSucc.succ = k.castSucc := by rw [hkprev]; ext; simp
          rw [heq]; exact hsa.2
        have hj_le : j ≤ kprev.castSucc := g.pieceIndex_le_of_le_succ hsa'
        have hj_lt : j.val < n := by
          have hk_val : kprev.castSucc.val < k.val := by rw [hkprev]; simp
          exact lt_of_le_of_lt hj_le hk_val
        exact hsplice_lt w hj_lt s hmem
      let unweight : C(g.closedPiece k, E) → C(g.closedPiece k, E) := fun u ↦
        ⟨fun x ↦ Real.exp (lam * (x.1 - a)) • u x,
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_subtype_val.sub continuous_const))).smul u.continuous⟩
      have hcont_op : ∀ u : C(g.closedPiece k, E),
          ContinuousOn
            (fun t ↦ Real.exp (-lam * (t - a)) •
              (c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (splice (unweight u) s)) t))
            (g.closedPiece k) := by
        intro u
        have hrl_cont := continuousOn_riemannLiouvilleIntegral_of_memLp
          hp hpκ hκ1 g.pos_T hφ hφ_nn
          (hmeas_comp _ (splice (unweight u)).continuousOn_subinterval)
          (fun t ht ↦ hF_dom t ht _)
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.smul
          (continuousOn_const.add (hrl_cont.mono (g.closedPiece_subset_Icc k)))
      let Op : C(g.closedPiece k, E) → C(g.closedPiece k, E) := fun u ↦
        ⟨fun x ↦ Real.exp (-lam * (x.1 - a)) •
            (c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (splice (unweight u) s)) x.1),
          (hcont_op u).comp_continuous continuous_subtype_val fun x ↦ x.2⟩
      let half_nn : ℝ≥0 := ⟨1 / 2, by norm_num⟩
      have hOp_contr : ContractingWith half_nn Op := by
        refine ⟨NNReal.coe_lt_one.mp (by change (1 / 2 : ℝ) < 1; norm_num),
          LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
        rw [dist_eq_norm]
        refine (ContinuousMap.norm_le _ (mul_nonneg half_nn.2 dist_nonneg)).mpr fun ⟨t, ht⟩ ↦ ?_
        have ht_Icc : t ∈ Icc 0 g.T := g.closedPiece_subset_Icc k ht
        have hint1 := riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1 hφ hφ_nn
          (hmeas_comp _ (splice (unweight u₁)).continuousOn_subinterval)
          (fun s hs ↦ hF_dom s hs _) ht_Icc
        have hint2 := riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1 hφ hφ_nn
          (hmeas_comp _ (splice (unweight u₂)).continuousOn_subinterval)
          (fun s hs ↦ hF_dom s hs _) ht_Icc
        change ‖Op u₁ ⟨t, ht⟩ - Op u₂ ⟨t, ht⟩‖ ≤ (1 / 2 : ℝ) * dist u₁ u₂
        have hdiff_op : Op u₁ ⟨t, ht⟩ - Op u₂ ⟨t, ht⟩ =
            Real.exp (-lam * (t - a)) •
              riemannLiouvilleIntegral κ 0
                (fun s ↦ F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) t := by
          change Real.exp (-lam * (t - a)) •
              (c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (splice (unweight u₁) s)) t) -
            Real.exp (-lam * (t - a)) •
              (c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (splice (unweight u₂) s)) t) = _
          rw [← smul_sub, add_sub_add_left_eq_sub, ← riemannLiouvilleIntegral_sub hint1 hint2]
          rfl
        rw [hdiff_op, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rcases eq_or_lt_of_le ht.1 with rfl | hat
        · have hzero_rl : riemannLiouvilleIntegral κ 0
              (fun s ↦ F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) a = 0 := by
            by_cases hk0 : k = 0
            · have ha0 : a = 0 := by dsimp only [a]; rw [hk0, Fin.castSucc_zero, g.zero_eq]
              rw [ha0, riemannLiouvilleIntegral_same]
            · refine (riemannLiouvilleIntegral_congr fun s hs ↦ ?_).trans
                (riemannLiouvilleIntegral_zero κ 0 a)
              have hs_prev1 := hsplice_prev (unweight u₁) ⟨hs.1.le, hs.2.le⟩ hk0
              have hs_prev2 := hsplice_prev (unweight u₂) ⟨hs.1.le, hs.2.le⟩ hk0
              simp [hs_prev1, hs_prev2]
          rw [hzero_rl, norm_zero, mul_zero]; positivity
        · have hrl_tail : riemannLiouvilleIntegral κ 0
                (fun s ↦ F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) t =
              ∫ s in Ioo a t, ((t - s) ^ (κ - 1) / Real.Gamma κ) •
                (F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) := by
            by_cases hk0 : k = 0
            · have ha0 : a = 0 := by dsimp only [a]; rw [hk0, Fin.castSucc_zero, g.zero_eq]
              rw [ha0, riemannLiouvilleIntegral_def]
            · rw [riemannLiouvilleIntegral_def]
              have hsub_at : Ioo a t ⊆ Ioo 0 t := Ioo_subset_Ioo_left ha_nn
              have hind_eq : ∫ s in Ioo 0 t, ((t - s) ^ (κ - 1) / Real.Gamma κ) •
                    (F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) =
                  ∫ s in Ioo 0 t, (Ioo a t).indicator (fun s ↦
                    ((t - s) ^ (κ - 1) / Real.Gamma κ) •
                      (F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s))) s := by
                refine integral_congr_ae ?_
                have hne_a : ∀ᵐ s ∂volume, s ≠ a := by rw [ae_iff]; simp
                filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne_a]
                  with s hs hsa_ne
                rcases lt_or_gt_of_ne hsa_ne with hsa_lt | hsa_gt
                · have h1 := hsplice_prev (unweight u₁) ⟨hs.1.le, hsa_lt.le⟩ hk0
                  have h2 := hsplice_prev (unweight u₂) ⟨hs.1.le, hsa_lt.le⟩ hk0
                  have hnot_at : s ∉ Ioo a t := fun h ↦ not_lt.mpr hsa_lt.le h.1
                  rw [indicator_of_notMem hnot_at, h1, h2, sub_self, smul_zero]
                · have hmem_at : s ∈ Ioo a t := ⟨hsa_gt, hs.2⟩
                  rw [indicator_of_mem hmem_at]
              rw [hind_eq, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_at]
          have hdom_int : IntegrableOn
              (fun s : ℝ ↦ (L / Real.Gamma κ) * dist u₁ u₂ * Real.exp (lam * (t - a)) *
                ((t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))))
              (Ioo a t) volume := by
            have hpow : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (κ - 1)) (Ioo a t) volume := by
              have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (κ - 1)) volume 0 (t - a) :=
                intervalIntegral.intervalIntegrable_rpow' (by linarith)
              exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp
                (by simpa [sub_self] using (h0.comp_sub_left t).symm)
            have hexp_m : Measurable (fun s : ℝ ↦ Real.exp (-lam * (t - s))) :=
              Real.continuous_exp.comp
                (continuous_const.mul (continuous_const.sub continuous_id)) |>.measurable
            have hprod : IntegrableOn
                (fun s : ℝ ↦ (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) (Ioo a t) volume := by
              have hpm : Measurable (fun s : ℝ ↦ (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) :=
                (((measurable_const (a := t)).sub measurable_id).pow_const _).mul hexp_m
              refine hpow.mono' hpm.aestronglyMeasurable ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
                abs_of_pos (Real.exp_pos _)]
              exact mul_le_of_le_one_right
                (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
                (Real.exp_le_one_iff.mpr (by nlinarith [hs.2]))
            exact hprod.const_mul _
          have hnorm_rl : ‖riemannLiouvilleIntegral κ 0
                (fun s ↦ F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) t‖ ≤
              (L / Real.Gamma κ) * dist u₁ u₂ * Real.exp (lam * (t - a)) *
                ∫ s in Ioo a t, (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s)) := by
            rw [hrl_tail, ← integral_const_mul]
            refine norm_integral_le_of_norm_le hdom_int ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hs_sub : s ∈ g.subinterval k := by
              by_cases hk0 : k.val = 0
              · have hk_eq : k = 0 := Fin.ext hk0
                have hcs : k.castSucc = 0 := by rw [hk_eq]; rfl
                have hsc : k.succ = 1 := by rw [hk_eq]; rfl
                rw [hk_eq, g.subinterval_zero]
                exact ⟨by dsimp only [a] at hs; rw [← hcs]; exact hs.1.le,
                  hs.2.le.trans (by rw [← hsc]; exact ht.2)⟩
              · rw [g.subinterval_of_ne_zero (fun h ↦ hk0 (by simp [h]))]
                exact ⟨hs.1, hs.2.le.trans ht.2⟩
            have hs_cl : s ∈ g.closedPiece k := g.subinterval_subset_closedPiece k hs_sub
            have hs_Icc : s ∈ Icc 0 g.T := g.closedPiece_subset_Icc k hs_cl
            have hts_pos : 0 < t - s := sub_pos.mpr hs.2
            rw [hsplice_on (unweight u₁) hs_sub, hsplice_on (unweight u₂) hs_sub,
              norm_smul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos hts_pos _), abs_of_pos hGκ]
            have hdu : ‖unweight u₁ ⟨s, hs_cl⟩ - unweight u₂ ⟨s, hs_cl⟩‖ ≤
                Real.exp (lam * (s - a)) * dist u₁ u₂ := by
              change ‖Real.exp (lam * (s - a)) • u₁ ⟨s, hs_cl⟩ -
                  Real.exp (lam * (s - a)) • u₂ ⟨s, hs_cl⟩‖ ≤ _
              rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                dist_eq_norm]
              exact mul_le_mul_of_nonneg_left
                ((u₁ - u₂).norm_coe_le_norm ⟨s, hs_cl⟩) (Real.exp_pos _).le
            have hlip_s : ‖F s (unweight u₁ ⟨s, hs_cl⟩) - F s (unweight u₂ ⟨s, hs_cl⟩)‖ ≤
                L * (Real.exp (lam * (s - a)) * dist u₁ u₂) :=
              (hF_lip s hs_Icc _ _).trans (mul_le_mul_of_nonneg_left hdu hL)
            have hexp_split : Real.exp (lam * (s - a)) =
                Real.exp (lam * (t - a)) * Real.exp (-lam * (t - s)) := by
              rw [← Real.exp_add]; congr 1; ring
            have hker_nn : 0 ≤ (t - s) ^ (κ - 1) / Real.Gamma κ :=
              div_nonneg (Real.rpow_nonneg hts_pos.le _) hGκ.le
            calc (t - s) ^ (κ - 1) / Real.Gamma κ *
                  ‖F s (unweight u₁ ⟨s, hs_cl⟩) - F s (unweight u₂ ⟨s, hs_cl⟩)‖
                ≤ (t - s) ^ (κ - 1) / Real.Gamma κ *
                    (L * (Real.exp (lam * (s - a)) * dist u₁ u₂)) :=
                  mul_le_mul_of_nonneg_left hlip_s hker_nn
              _ = (L / Real.Gamma κ) * dist u₁ u₂ * Real.exp (lam * (t - a)) *
                    ((t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) := by
                  rw [hexp_split]; ring
          have hexp_cancel : Real.exp (-lam * (t - a)) * Real.exp (lam * (t - a)) = 1 := by
            rw [← Real.exp_add, show -lam * (t - a) + lam * (t - a) = 0 by ring, Real.exp_zero]
          calc Real.exp (-lam * (t - a)) * ‖riemannLiouvilleIntegral κ 0
                (fun s ↦ F s (splice (unweight u₁) s) - F s (splice (unweight u₂) s)) t‖
              ≤ Real.exp (-lam * (t - a)) *
                  ((L / Real.Gamma κ) * dist u₁ u₂ * Real.exp (lam * (t - a)) *
                    ∫ s in Ioo a t, (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) :=
                mul_le_mul_of_nonneg_left hnorm_rl (Real.exp_pos _).le
            _ = ((L / Real.Gamma κ) *
                  ∫ s in Ioo a t, (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) *
                  dist u₁ u₂ := by
                calc Real.exp (-lam * (t - a)) *
                      ((L / Real.Gamma κ) * dist u₁ u₂ * Real.exp (lam * (t - a)) *
                        ∫ s in Ioo a t, (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s)))
                    = (Real.exp (-lam * (t - a)) * Real.exp (lam * (t - a))) *
                        (((L / Real.Gamma κ) *
                          ∫ s in Ioo a t, (t - s) ^ (κ - 1) * Real.exp (-lam * (t - s))) *
                          dist u₁ u₂) := by ring
                  _ = _ := by rw [hexp_cancel, one_mul]
            _ ≤ (1 / 2 : ℝ) * dist u₁ u₂ :=
                mul_le_mul_of_nonneg_right (hbielecki_half hat.le) dist_nonneg
      let u_star : C(g.closedPiece k, E) := hOp_contr.fixedPoint Op
      have hu_fp : Op u_star = u_star := hOp_contr.fixedPoint_isFixedPt
      let w_star : C(g.closedPiece k, E) := unweight u_star
      let z_next : ImpulsiveCont g E := splice w_star
      refine ⟨z_next, fun j hj t ht ↦ ?_⟩
      have hnodes_agree : ∀ i : Fin m, i.val < n → z_next (g.node i) = z_prev (g.node i) :=
        fun i hi ↦ hsplice_lt w_star (by simpa using hi) (g.node i) (g.node_mem_subinterval i)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
      · have hprev_eq := hz_prev j hj_lt t ht
        have hzt : z_next t = z_prev t := hsplice_lt w_star hj_lt t ht
        have hsum_eq :
            (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z_next (g.node i))) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t),
                Θ i (z_prev (g.node i)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' := hi
          rw [g.filter_node_lt_eq_of_mem_subinterval ht] at hi'
          rw [hnodes_agree i ((Finset.mem_filter.mp hi').2.trans hj_lt)]
        have hrl_eq :
            riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z_next s)) t =
              riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z_prev s)) t := by
          refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
          have hs_le_a : s ≤ a :=
            hs.2.le.trans (((g.subinterval_subset_closedPiece j ht).2).trans
              (g.strictMono.monotone (by simp [Fin.le_iff_val_le_val]; omega)))
          have hkn0 : k ≠ 0 := fun h0 ↦ by
            have : k.val = 0 := congrArg Fin.val h0
            dsimp only [k] at this; omega
          rw [hsplice_prev w_star ⟨hs.1.le, hs_le_a⟩ hkn0]
        rw [hzt, hsum_eq, hrl_eq, hprev_eq]
      · have hjk : j = k := Fin.ext hj_eq
        subst hjk
        have ht_cl := g.subinterval_subset_closedPiece k ht
        have hfp_t := congrFun (congrArg DFunLike.coe hu_fp) ⟨t, ht_cl⟩
        have hw_val : w_star ⟨t, ht_cl⟩ =
            c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z_next s)) t := by
          change Real.exp (lam * (t - a)) • u_star ⟨t, ht_cl⟩ = _
          rw [← hfp_t]
          change Real.exp (lam * (t - a)) • (Real.exp (-lam * (t - a)) •
            (c_step + riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z_next s)) t)) = _
          rw [smul_smul, ← Real.exp_add, show lam * (t - a) + -lam * (t - a) = 0 by ring,
            Real.exp_zero, one_smul]
        rw [hsplice_on w_star ht, hw_val, g.filter_node_lt_eq_of_mem_subinterval ht]
        dsimp only [c_step]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hnodes_agree i (Finset.mem_filter.mp hi).2]
  obtain ⟨z, hz_pieces⟩ := hexists_prefix (m + 1) le_rfl
  have hz_sol : ∀ t ∈ Icc 0 g.T,
      z t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z (g.node i)) +
        riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z s)) t :=
    fun t ht ↦ hz_pieces (g.pieceIndex t) (g.pieceIndex t).isLt t (g.mem_subinterval_pieceIndex ht)
  refine ⟨z, hz_sol, fun z' hz' ↦ ?_⟩
  suffices huniq_piece : ∀ n : ℕ, (hn : n < m + 1) →
      ∀ t ∈ g.subinterval ⟨n, hn⟩, z' t = z t by
    exact ImpulsiveCont.ext_Icc fun t ht ↦
      huniq_piece (g.pieceIndex t).val (g.pieceIndex t).isLt t (g.mem_subinterval_pieceIndex ht)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn t₀ ht₀
    let k : Fin (m + 1) := ⟨n, hn⟩
    let b : ℝ := g.τ k.succ
    have hb_pos : 0 < b := by rw [← g.zero_eq]; exact g.strictMono (Fin.succ_pos k)
    have hb_le_T : b ≤ g.T := (g.grid_mem_Icc k.succ).2
    let v : ℝ → ℝ := fun s ↦ ‖z' s - z s‖
    have hv_eq : v = fun s ↦ ‖(z' - z) s‖ := by ext s; simp [v]
    have hv_int : IntervalIntegrable v volume 0 b := by
      rw [hv_eq]
      exact (z' - z).intervalIntegrable.norm.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le g.pos_T.le]; exact ⟨hb_pos.le, hb_le_T⟩))
    have hstep_b : ∀ r ∈ Ioc 0 b,
        v r ≤ 0 * r ^ ((1 : ℝ) - 1) +
          (L / Real.Gamma κ) * ∫ s in (0 : ℝ)..r, (r - s) ^ (κ - 1) * v s := by
      intro r hr
      have hr_Icc : r ∈ Icc 0 g.T := ⟨hr.1.le, hr.2.trans hb_le_T⟩
      let jr := g.pieceIndex r
      have hr_sub := g.mem_subinterval_pieceIndex hr_Icc
      have hjr_le : jr ≤ k := g.pieceIndex_le_of_le_succ hr.2
      have hsum_eq :
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < r), Θ i (z' (g.node i))) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < r), Θ i (z (g.node i)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [g.filter_node_lt_eq_of_mem_subinterval hr_sub] at hi
        have hi_lt : i.castSucc.val < n :=
          lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hjr_le
        rw [ih i.castSucc.val hi_lt i.castSucc.isLt (g.node i) (g.node_mem_subinterval i)]
      have hint1 := riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1 hφ hφ_nn
        (hmeas_comp _ z'.continuousOn_subinterval) (fun s hs ↦ hF_dom s hs _) hr_Icc
      have hint2 := riemannLiouvilleIntegrable_of_memLp hp hpκ hκ1 hφ hφ_nn
        (hmeas_comp _ z.continuousOn_subinterval) (fun s hs ↦ hF_dom s hs _) hr_Icc
      have hdiff_r : z' r - z r =
          riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z' s) - F s (z s)) r := by
        have hsub_rl := riemannLiouvilleIntegral_sub hint1 hint2
        change riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z' s) - F s (z s)) r = _ at hsub_rl
        rw [hz' r hr_Icc, hz_sol r hr_Icc, hsum_eq, hsub_rl]; abel
      have hpow_int : IntervalIntegrable (fun s : ℝ ↦ (r - s) ^ (κ - 1)) volume 0 r := by
        have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (κ - 1)) volume 0 r :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        simpa [sub_self] using (h0.comp_sub_left r).symm
      have hpow_oo : IntegrableOn (fun s : ℝ ↦ (r - s) ^ (κ - 1)) (Ioo 0 r) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mp hpow_int
      have hdom_r : IntegrableOn
          (fun s : ℝ ↦ (L / Real.Gamma κ) * ((r - s) ^ (κ - 1) * v s)) (Ioo 0 r) volume := by
        have hvm : AEStronglyMeasurable v (volume.restrict (Ioo 0 r)) := by
          rw [hv_eq]; exact ((z' - z).aestronglyMeasurable (μ := volume.restrict (Ioo 0 r))).norm
        have hkm : Measurable (fun s : ℝ ↦ (r - s) ^ (κ - 1)) :=
          ((measurable_const (a := r)).sub measurable_id).pow_const (κ - 1)
        refine ((hpow_oo.const_mul ‖z' - z‖).const_mul (L / Real.Gamma κ)).mono'
          ((hkm.aestronglyMeasurable.mul hvm).const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hrs : 0 < r - s := sub_pos.mpr hs.2
        have hvs : v s ≤ ‖z' - z‖ := by
          simpa [v] using (z' - z).norm_eval_le s
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg hL hGκ.le)
          (mul_nonneg (Real.rpow_pos_of_pos hrs _).le (norm_nonneg _)))]
        calc (L / Real.Gamma κ) * ((r - s) ^ (κ - 1) * v s)
            ≤ (L / Real.Gamma κ) * ((r - s) ^ (κ - 1) * ‖z' - z‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hvs (Real.rpow_pos_of_pos hrs _).le)
                (div_nonneg hL hGκ.le)
          _ = (L / Real.Gamma κ) * (‖z' - z‖ * (r - s) ^ (κ - 1)) := by ring
      have hrl_le : ‖riemannLiouvilleIntegral κ 0 (fun s ↦ F s (z' s) - F s (z s)) r‖ ≤
          (L / Real.Gamma κ) * ∫ s in (0 : ℝ)..r, (r - s) ^ (κ - 1) * v s := by
        rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hr.1.le,
          integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        refine norm_integral_le_of_norm_le hdom_r ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hrs : 0 < r - s := sub_pos.mpr hs.2
        have hs_Icc : s ∈ Icc 0 g.T := ⟨hs.1.le, hs.2.le.trans hr_Icc.2⟩
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hrs _), abs_of_pos hGκ]
        calc (r - s) ^ (κ - 1) / Real.Gamma κ * ‖F s (z' s) - F s (z s)‖
            ≤ (r - s) ^ (κ - 1) / Real.Gamma κ * (L * v s) :=
              mul_le_mul_of_nonneg_left (hF_lip s hs_Icc _ _)
                (div_nonneg (Real.rpow_nonneg hrs.le _) hGκ.le)
          _ = (L / Real.Gamma κ) * ((r - s) ^ (κ - 1) * v s) := by ring
      dsimp only [v]
      rw [hdiff_r, zero_mul, zero_add]
      exact hrl_le
    rcases eq_or_lt_of_le (g.subinterval_subset_Icc k ht₀).1 with h0 | hpos
    · have hk0 : k = 0 := by
        by_contra hkne
        rw [g.subinterval_of_ne_zero hkne] at ht₀
        linarith [(g.grid_mem_Icc k.castSucc).1, ht₀.1]
      subst h0
      have ht0_Icc : (0 : ℝ) ∈ Icc 0 g.T := ⟨le_rfl, g.pos_T.le⟩
      have hfilt0 : Finset.univ.filter (fun i : Fin m ↦ g.node i < 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_lt_of_ge (g.node_mem_Ioo i).1.le
      rw [hz' 0 ht0_Icc, hz_sol 0 ht0_Icc, hfilt0, riemannLiouvilleIntegral_same,
        riemannLiouvilleIntegral_same]
      simp
    · have ht0_le_b : t₀ ≤ b := (g.subinterval_subset_closedPiece k ht₀).2
      have hg_le := fractional_gronwall_rpow_mittagLeffler (g := fun _ ↦ L / Real.Gamma κ)
        hκ0 zero_lt_one le_rfl (fun _ _ ↦ norm_nonneg _) hv_int
        (fun _ _ ↦ div_nonneg hL hGκ.le) (monotoneOn_const) hstep_b ⟨hpos, ht0_le_b⟩ le_rfl
      have hzero : z' t₀ - z t₀ = 0 := by simpa [v] using hg_le
      exact sub_eq_zero.mp hzero

end BieleckiVolterra

section ImpulsiveLoadTheorems

variable {m : ℕ} {g : ImpulseGrid m}
variable {Z₁ Z₂ Y : Type*}
variable [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [CompleteSpace Z₁]
variable [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂] [TopologicalSpace.SeparableSpace Z₂]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Impulsive-load extension of Theorem 3.1 (`\label{hv+zxdl}`, mild formulation)**:
under `(HA)`, `(Hf)`, `(HN)`, `(HJ)`, `(HO)`, and a load `gOp` that is `m_g`-Lipschitz in `z` and
piecewise-continuous (`IsImpulsiveCont g`) in `t` for each `z`, Problem 2.1 admits a unique mild
solution `(z, y) : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂`. -/
theorem existsUnique_fidhvi_of_impulsiveLoad
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {κ p M₁ m_A m_J c_J m_g : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hN : HypN N)
    (hJ : HypJ g m_J c_J J)
    (hm_g : 0 < m_g) (hg_ic : ∀ x : Z₁, IsImpulsiveCont g (fun t ↦ gOp t x))
    (hg_lip : ∀ t ∈ Icc 0 g.T, ∀ z₁ z₂ : Z₁, ‖gOp t z₁ - gOp t z₂‖ ≤ m_g * ‖z₁ - z₂‖)
    (hO : HypO g κ M₁ m_A c_J m_g N)
    (Θ : Fin m → Z₁ → Z₁) (z₀ : Z₁) :
    ∃! sol : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂,
      IsFIDHVIMildSolution κ z₀ Θ f A N J gOp sol.1 sol.2 := by
  obtain ⟨hsmall, _⟩ := (hypO_iff g).mp hO
  obtain ⟨hp, hpκ, hκ1, hM₁, hf_cont, hf_lip, hφ_mem, hφ_nn, hf_dom⟩ := (hypf_iff g).mp hf
  have hgap : 0 < m_A - c_J * ‖N‖ ^ 2 := sub_pos.mpr hsmall
  let L_load := loadInclusionSol hrefl₂ hreflY hA hN hJ hsmall
  let S : ℝ → Z₁ → Z₂ := fun s x ↦ L_load s (gOp s x)
  let L_S : ℝ := m_g / (m_A - c_J * ‖N‖ ^ 2)
  have hLS_nn : 0 ≤ L_S := div_nonneg hm_g.le hgap.le
  have hL_cont : ContinuousOn (fun p : ℝ × StrongDual ℝ Z₂ ↦ L_load p.1 p.2)
      (Icc 0 g.T ×ˢ Set.univ) :=
    continuousOn_loadInclusionSol hrefl₂ hreflY hA hN hJ hsmall
  have hS_lip : ∀ t ∈ Icc 0 g.T, ∀ x₁ x₂ : Z₁, ‖S t x₁ - S t x₂‖ ≤ L_S * ‖x₁ - x₂‖ := by
    intro t ht x₁ x₂
    have h1 := loadInclusionSol_lipschitz hrefl₂ hreflY hA hN hJ hsmall ht (gOp t x₁) (gOp t x₂)
    have h2 := hg_lip t ht x₁ x₂
    calc ‖S t x₁ - S t x₂‖
        ≤ (1 / (m_A - c_J * ‖N‖ ^ 2)) * ‖gOp t x₁ - gOp t x₂‖ := h1
      _ ≤ (1 / (m_A - c_J * ‖N‖ ^ 2)) * (m_g * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = L_S * ‖x₁ - x₂‖ := by dsimp only [L_S]; ring
  let F_red : ℝ → Z₁ → Z₁ := fun s x ↦ f s x (S s x)
  let L_red : ℝ := M₁ * (1 + L_S)
  have hL_red : 0 ≤ L_red := mul_nonneg hM₁.le (by linarith)
  have hS_sub : ∀ (j : Fin (m + 1)) (x : Z₁), ContinuousOn (fun s ↦ S s x) (g.subinterval j) :=
    fun j x ↦ hL_cont.comp (continuousOn_id.prodMk ((hg_ic x).1 j))
      (fun s hs ↦ ⟨g.subinterval_subset_Icc j hs, mem_univ _⟩)
  have hF_sub : ∀ (j : Fin (m + 1)) (x : Z₁),
      ContinuousOn (fun s ↦ F_red s x) (g.subinterval j) := by
    intro j x t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have h1 : ∀ᶠ t in 𝓝[g.subinterval j] t₀,
        ‖f t x (S t₀ x) - f t₀ x (S t₀ x)‖ < ε / 2 := by
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp
          (((hf_cont x (S t₀ x)).mono (g.subinterval_subset_Icc j)) t₀ ht₀) (ε / 2) (half_pos hε)
    have h2 : ∀ᶠ t in 𝓝[g.subinterval j] t₀, M₁ * ‖S t x - S t₀ x‖ < ε / 2 := by
      filter_upwards [Metric.tendsto_nhds.mp (hS_sub j x t₀ ht₀) (ε / (2 * M₁))
        (div_pos hε (by positivity))] with t ht
      rw [dist_eq_norm] at ht
      have hmul : M₁ * ‖S t x - S t₀ x‖ < M₁ * (ε / (2 * M₁)) := mul_lt_mul_of_pos_left ht hM₁
      have hsimp : M₁ * (ε / (2 * M₁)) = ε / 2 := by field_simp [hM₁.ne']
      linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (h1.and h2)
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
    obtain ⟨ht1, ht2⟩ := hδ ⟨hdist, ht⟩
    rw [dist_eq_norm]
    have hlip : ‖f t x (S t x) - f t x (S t₀ x)‖ ≤ M₁ * ‖S t x - S t₀ x‖ := by
      simpa using hf_lip t (g.subinterval_subset_Icc j ht) x x (S t x) (S t₀ x)
    calc ‖F_red t x - F_red t₀ x‖
        ≤ ‖f t x (S t x) - f t x (S t₀ x)‖ + ‖f t x (S t₀ x) - f t₀ x (S t₀ x)‖ := by
          rw [show F_red t x - F_red t₀ x =
            (f t x (S t x) - f t x (S t₀ x)) + (f t x (S t₀ x) - f t₀ x (S t₀ x)) by
            dsimp only [F_red]; abel]
          exact norm_add_le _ _
      _ ≤ M₁ * ‖S t x - S t₀ x‖ + ‖f t x (S t₀ x) - f t₀ x (S t₀ x)‖ := by gcongr
      _ < ε / 2 + ε / 2 := add_lt_add ht2 ht1
      _ = ε := add_halves ε
  have hF_lip : ∀ t ∈ Icc 0 g.T, ∀ x₁ x₂ : Z₁, ‖F_red t x₁ - F_red t x₂‖ ≤ L_red * ‖x₁ - x₂‖ := by
    intro t ht x₁ x₂
    have h1 := hf_lip t ht x₁ x₂ (S t x₁) (S t x₂)
    have h2 := hS_lip t ht x₁ x₂
    have hm1 : 0 ≤ M₁ := hM₁.le
    calc ‖F_red t x₁ - F_red t x₂‖
        ≤ M₁ * (‖x₁ - x₂‖ + ‖S t x₁ - S t x₂‖) := h1
      _ ≤ M₁ * (‖x₁ - x₂‖ + L_S * ‖x₁ - x₂‖) := by gcongr
      _ = L_red * ‖x₁ - x₂‖ := by dsimp only [L_red]; ring
  obtain ⟨z_sol, hz_eq, hz_uniq⟩ := existsUnique_impulsive_fractional_volterra_of_subinterval
    hp hpκ hκ1 hL_red hφ_mem hφ_nn hF_sub hF_lip (fun t ht x ↦ hf_dom t ht x (S t x)) z₀ Θ
  have hg_z_ic : IsImpulsiveCont g (fun t ↦ gOp t (z_sol t)) := by
    rw [isImpulsiveCont_iff]
    refine ⟨fun j t₀ ht₀ ↦ ?_, fun j ↦ ?_⟩
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have h1 : ∀ᶠ t in 𝓝[g.subinterval j] t₀,
          dist (gOp t (z_sol t₀)) (gOp t₀ (z_sol t₀)) < ε / 2 :=
        ((hg_ic (z_sol t₀)).1 j t₀ ht₀).eventually (Metric.ball_mem_nhds _ (half_pos hε))
      have h2 : ∀ᶠ t in 𝓝[g.subinterval j] t₀, m_g * dist (z_sol t) (z_sol t₀) < ε / 2 := by
        filter_upwards [(z_sol.continuousOn_subinterval j t₀ ht₀).eventually
          (Metric.ball_mem_nhds _ (div_pos (half_pos hε) hm_g))] with t ht
        exact (lt_div_iff₀' hm_g).mp ht
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (h1.and h2)
      refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
      obtain ⟨ha1, ha2⟩ := hδ ⟨hdist, ht⟩
      have hlip : dist (gOp t (z_sol t)) (gOp t (z_sol t₀)) ≤ m_g * dist (z_sol t) (z_sol t₀) := by
        simpa [dist_eq_norm] using hg_lip t (g.subinterval_subset_Icc j ht) (z_sol t) (z_sol t₀)
      calc dist (gOp t (z_sol t)) (gOp t₀ (z_sol t₀))
          ≤ dist (gOp t (z_sol t)) (gOp t (z_sol t₀)) +
              dist (gOp t (z_sol t₀)) (gOp t₀ (z_sol t₀)) := dist_triangle _ _ _
        _ ≤ m_g * dist (z_sol t) (z_sol t₀) +
              dist (gOp t (z_sol t₀)) (gOp t₀ (z_sol t₀)) := by gcongr
        _ < ε / 2 + ε / 2 := add_lt_add ha2 ha1
        _ = ε := add_halves ε
    · obtain ⟨g_lim, hg_lim⟩ := (hg_ic (z_sol.rightLim j)).2 j
      refine ⟨g_lim, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      have h1 := Metric.tendsto_nhds.mp hg_lim (ε / 2) (half_pos hε)
      have h2 := Metric.tendsto_nhds.mp (z_sol.tendsto_rightLim j)
        (ε / (2 * m_g)) (div_pos hε (by positivity))
      filter_upwards [Ioo_mem_nhdsGT (g.node_mem_Ioo j).2, h1, h2] with t ht_Ioo ht1 ht2
      have ht_Icc : t ∈ Icc 0 g.T := ⟨(g.node_mem_Ioo j).1.le.trans ht_Ioo.1.le, ht_Ioo.2.le⟩
      have hlip : dist (gOp t (z_sol t)) (gOp t (z_sol.rightLim j)) ≤
          m_g * dist (z_sol t) (z_sol.rightLim j) := by
        simpa [dist_eq_norm] using hg_lip t ht_Icc (z_sol t) (z_sol.rightLim j)
      have hmul : m_g * dist (z_sol t) (z_sol.rightLim j) < ε / 2 := by
        have h := mul_lt_mul_of_pos_left ht2 hm_g
        have hsimp : m_g * (ε / (2 * m_g)) = ε / 2 := by field_simp [hm_g.ne']
        linarith
      exact (dist_triangle _ (gOp t (z_sol.rightLim j)) _).trans_lt (by linarith)
  let G_z : ImpulsiveCont g (StrongDual ℝ Z₂) := ImpulsiveCont.ofRaw hg_z_ic
  let y_sol : ImpulsiveCont g Z₂ :=
    G_z.compOfContinuousOnLipschitz L_load (by positivity)
      (fun g_val ↦ hL_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht ↦ ⟨ht, mem_univ _⟩))
      (fun _ ht g₁ g₂ ↦ loadInclusionSol_lipschitz hrefl₂ hreflY hA hN hJ hsmall ht g₁ g₂)
  have hy_eq : ∀ s ∈ Icc 0 g.T, y_sol s = S s (z_sol s) := fun s hs ↦ by
    change G_z.compOfContinuousOnLipschitz L_load _ _ _ s = L_load s (gOp s (z_sol s))
    rw [G_z.compOfContinuousOnLipschitz_apply L_load _ _ _ hs,
      ImpulsiveCont.ofRaw_apply hg_z_ic hs]
  refine ⟨(z_sol, y_sol), (isFIDHVIMildSolution_iff _ _ _ _ _ _ _ _ _ _).mpr
      ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩, ?_⟩
  · have hrl : riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z_sol s) (y_sol s)) t =
        riemannLiouvilleIntegral κ 0 (fun s ↦ F_red s (z_sol s)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ by
        have hs' : s ∈ Icc 0 g.T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        simp [F_red, hy_eq s hs']
    rw [hrl]
    exact hz_eq t ht
  · rw [hy_eq t ht]
    exact loadInclusionSol_spec hrefl₂ hreflY hA hN hJ hsmall ht (gOp t (z_sol t))
  · intro sol' hsol'
    rcases sol' with ⟨z', y'⟩
    obtain ⟨hz'_int, hy'_incl⟩ := (isFIDHVIMildSolution_iff _ _ _ _ _ _ _ _ _ _).mp hsol'
    have hy'_eq : ∀ s ∈ Icc 0 g.T, y' s = S s (z' s) := fun s hs ↦
      loadInclusionSol_eq_of_spec hrefl₂ hreflY hA hN hJ hsmall hs (hy'_incl s hs)
    have hz'_red : ∀ t ∈ Icc 0 g.T,
        z' t = z₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g.node i < t), Θ i (z' (g.node i)) +
          riemannLiouvilleIntegral κ 0 (fun s ↦ F_red s (z' s)) t := by
      intro t ht
      have hrl : riemannLiouvilleIntegral κ 0 (fun s ↦ f s (z' s) (y' s)) t =
          riemannLiouvilleIntegral κ 0 (fun s ↦ F_red s (z' s)) t :=
        riemannLiouvilleIntegral_congr fun s hs ↦ by
          have hs' : s ∈ Icc 0 g.T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          simp [F_red, hy'_eq s hs']
      rw [← hrl]
      exact hz'_int t ht
    have hz'_eq : z' = z_sol := hz_uniq z' hz'_red
    have hy'_imp : y' = y_sol := ImpulsiveCont.ext_Icc fun t ht ↦ by
      rw [hy'_eq t ht, hz'_eq, hy_eq t ht]
    exact Prod.ext hz'_eq hy'_imp

/-- **Impulsive-load extension of Theorem 3.1 (`\label{hv+zxdl}`, regularized Caputo differential
formulation)**: under `(HA)`, `(Hf)`, `(HN)`, `(HJ)`, `(HO)`, and an impulsive-continuous
`m_g`-Lipschitz load `gOp`, Problem 2.1 admits a unique regularized Caputo differential solution
(`IsFIDHVIDiffSolution`). -/
theorem existsUnique_fidhvi_diff_of_impulsiveLoad
    (hrefl₂ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z₂))
    (hreflY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {κ p M₁ m_A m_J c_J m_g : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → Z₁ → Z₂ → Z₁} {A : ℝ → Z₂ → StrongDual ℝ Z₂}
    {N : Z₂ →L[ℝ] Y} {J : ℝ → Y → ℝ} {gOp : ℝ → Z₁ → StrongDual ℝ Z₂}
    (hA : HypA g m_A A) (hf : Hypf g κ p M₁ φ f) (hN : HypN N)
    (hJ : HypJ g m_J c_J J)
    (hm_g : 0 < m_g) (hg_ic : ∀ x : Z₁, IsImpulsiveCont g (fun t ↦ gOp t x))
    (hg_lip : ∀ t ∈ Icc 0 g.T, ∀ z₁ z₂ : Z₁, ‖gOp t z₁ - gOp t z₂‖ ≤ m_g * ‖z₁ - z₂‖)
    (hO : HypO g κ M₁ m_A c_J m_g N)
    (Θ : Fin m → Z₁ → Z₁) (z₀ : Z₁) :
    ∃! sol : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂,
      IsFIDHVIDiffSolution κ z₀ Θ f A N J gOp sol.1 sol.2 := by
  obtain ⟨hp, hpκ, hκ1, _, _, _, _, _, _⟩ := (hypf_iff g).mp hf
  obtain ⟨_, _, _, hJ_lip, _, _⟩ := (hypJ_iff g).mp hJ
  have hequiv : ∀ sol : ImpulsiveCont g Z₁ × ImpulsiveCont g Z₂,
      IsFIDHVIDiffSolution κ z₀ Θ f A N J gOp sol.1 sol.2 ↔
        IsFIDHVIMildSolution κ z₀ Θ f A N J gOp sol.1 sol.2 := fun sol ↦
    isFIDHVIDiffSolution_iff_isFIDHVIMildSolution (hp.trans hpκ) hκ1
      (hf.isImpulsiveCont_comp sol.1 sol.2) hJ_lip
  obtain ⟨sol, hsol, huniq⟩ := existsUnique_fidhvi_of_impulsiveLoad hrefl₂ hreflY
    hA hf hN hJ hm_g hg_ic hg_lip hO Θ z₀
  exact ⟨sol, (hequiv sol).mpr hsol, fun sol' hsol' ↦ huniq sol' ((hequiv sol').mp hsol')⟩

end ImpulsiveLoadTheorems

end Papers.arxiv_2011_07789
