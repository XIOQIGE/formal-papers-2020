module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Deep Sarkar, "Boundary behaviour of
   the Span metric and its higher-order curvatures", arXiv:2011.15022 (v1),
   https://arxiv.org/abs/2011.15022v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2011_15022.ScalingBasic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary-Distance Asymptotics and Uniform Exterior Ball Property

This module formalizes the boundary-distance identity `infDist z (frontier D) = infDist z Dᶜ`,
the exact asymptotic ratio $(-\psi(z)) / \mathrm{dist}(z, \partial D) \to \|\nabla \psi(p)\|$
near a $C^2$-smooth boundary point, and the uniform exterior ball property for bounded $C^2$-smooth
domains, under standard Lean axioms, for Amar Deep Sarkar, *Boundary behaviour of the Span
metric and its higher-order curvatures* (`arXiv:2011.15022v1`).

## Main declarations

* `Papers.arxiv_2011_15022.infDist_frontier_eq_infDist_compl`: equality of distances to the
  frontier and the complement for open proper planar domains.
* `Papers.arxiv_2011_15022.IsLocalC2DefiningFunction.tendsto_neg_div_infDist_frontier`:
  exact asymptotic ratio $(-\psi(z)) / \mathrm{dist}(z, \partial D) \to \|\nabla \psi(p)\|$.
* `Papers.arxiv_2011_15022.IsC2SmoothDomain.exists_uniform_exterior_ball`: uniform exterior ball
  property on bounded $C^2$-smooth planar domains.

## Source correspondence

* `main.tex`, Section 1 (lines 286, 290) and Section 3
  (lines 613–619): boundary-distance ratio limit and uniform exterior ball property.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2011_15022

/-! ### Boundary-distance asymptotics and uniform exterior ball property -/

/-- For an open nonempty proper planar set `D ⊆ ℂ` and `z ∈ D`, the distance to `frontier D` equals
the distance to `Dᶜ`. -/
theorem infDist_frontier_eq_infDist_compl {D : Set ℂ} (hDo : IsOpen D) (hDne : D ≠ Set.univ)
    {z : ℂ} (hz : z ∈ D) :
    Metric.infDist z (frontier D) = Metric.infDist z Dᶜ := by
  have hcompl_ne : Dᶜ.Nonempty := Set.nonempty_compl.mpr hDne
  obtain ⟨q, hq_compl, hq_dist⟩ := hDo.isClosed_compl.exists_infDist_eq_dist hcompl_ne z
  have hfr_sub : frontier D ⊆ Dᶜ := fun w hw ↦ fun hwD ↦ hw.2 (hDo.interior_eq.symm ▸ hwD)
  have hseg : ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • z + t • q ∈ frontier D := by
    let γ : ℝ → ℂ := fun t ↦ (1 - t) • z + t • q
    have hγ_cont : Continuous γ := by fun_prop
    let S : Set ℝ := Set.Icc 0 1 ∩ γ ⁻¹' D
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hz⟩
    let t₀ : ℝ := sSup S
    have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
    have ht₀_ge0 : 0 ≤ t₀ := le_csSup hS_bdd h0S
    have ht₀_le1 : t₀ ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ ht ↦ ht.1.2
    have ht₀_notD : γ t₀ ∉ D := by
      intro hmem
      have ht₀_lt1 : t₀ < 1 :=
        lt_of_le_of_ne ht₀_le1 fun h1 ↦ hq_compl (by simpa [γ, h1] using hmem)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hDo.preimage hγ_cont) t₀ hmem
      let t₁ : ℝ := min (t₀ + δ / 2) ((t₀ + 1) / 2)
      have ht₁_gt : t₀ < t₁ := lt_min (by linarith) (by linarith)
      have ht₁_S : t₁ ∈ S :=
        ⟨⟨by linarith, by linarith [min_le_right (t₀ + δ / 2) ((t₀ + 1) / 2)]⟩,
          hball (Metric.mem_ball.mpr (by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
            linarith [min_le_left (t₀ + δ / 2) ((t₀ + 1) / 2)]))⟩
      linarith [le_csSup hS_bdd ht₁_S]
    refine ⟨t₀, ⟨ht₀_ge0, ht₀_le1⟩, ?_, fun hint ↦ ht₀_notD (interior_subset hint)⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases eq_or_lt_of_le ht₀_ge0 with ht₀_eq | ht₀_pos
    · exact ⟨z, hz, by simpa [γ, ← ht₀_eq] using hε⟩
    · have hlt : t₀ - min (t₀ / 2) (ε / (2 * (‖q - z‖ + 1))) < t₀ := by
        linarith [lt_min (half_pos ht₀_pos)
          (by positivity : 0 < ε / (2 * (‖q - z‖ + 1)))]
      obtain ⟨s, ⟨hsI, hsD⟩, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt
      refine ⟨γ s, hsD, ?_⟩
      have hs_le : s ≤ t₀ := le_csSup hS_bdd ⟨hsI, hsD⟩
      rw [dist_eq_norm, show γ t₀ - γ s = (t₀ - s) • (q - z) by dsimp only [γ]; module,
        norm_smul, Real.norm_of_nonneg (by linarith)]
      have hdiff_le : t₀ - s ≤ ε / (2 * (‖q - z‖ + 1)) := by
        linarith [min_le_right (t₀ / 2) (ε / (2 * (‖q - z‖ + 1)))]
      have hmul : (t₀ - s) * (‖q - z‖ + 1) ≤ ε / 2 := by
        calc (t₀ - s) * (‖q - z‖ + 1) ≤ ε / (2 * (‖q - z‖ + 1)) * (‖q - z‖ + 1) :=
              mul_le_mul_of_nonneg_right hdiff_le (by positivity)
          _ = ε / 2 := by field_simp [(by positivity : ‖q - z‖ + 1 ≠ 0)]
      nlinarith [norm_nonneg (q - z)]
  obtain ⟨t₀, ⟨ht₀_0, ht₀_1⟩, hγ_fr⟩ := hseg
  refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset hfr_sub ⟨_, hγ_fr⟩)
  calc Metric.infDist z (frontier D)
      ≤ dist z ((1 - t₀) • z + t₀ • q) := Metric.infDist_le_dist_of_mem hγ_fr
    _ = t₀ * dist z q := by
        rw [dist_eq_norm, dist_eq_norm, show z - ((1 - t₀) • z + t₀ • q) = t₀ • (z - q) by module,
          norm_smul, Real.norm_of_nonneg ht₀_0]
    _ ≤ 1 * dist z q := mul_le_mul_of_nonneg_right ht₀_1 dist_nonneg
    _ = Metric.infDist z Dᶜ := by rw [one_mul, ← hq_dist]

/-- **Exact boundary-distance ratio limit:** near a $C^2$-smooth boundary point `p` with local
defining function `ψ`, `(-ψ z) / Metric.infDist z (frontier D) → ‖limitNormalVec ψ p‖` as `z → p`
within `D`. -/
theorem IsLocalC2DefiningFunction.tendsto_neg_div_infDist_frontier
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ} (h : IsLocalC2DefiningFunction D U p ψ) (hDo : IsOpen D) :
    Tendsto (fun z ↦ (-ψ z) / Metric.infDist z (frontier D)) (𝓝[D] p)
      (𝓝 ‖limitNormalVec ψ p‖) := by
  set ω := limitNormalVec ψ p
  have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr h.limitNormalVec_ne_zero
  set ν : ℂ := ω / (‖ω‖ : ℂ)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hω_pos.le, div_self hω_pos.ne']
  have hω_ν : fderiv ℝ ψ p ν = ‖ω‖ := by
    rw [← re_conj_limitNormalVec_mul,
      show starRingEnd ℂ (limitNormalVec ψ p) = starRingEnd ℂ ω from rfl]
    dsimp only [ν]
    rw [mul_div_assoc', Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_re, sq, mul_div_cancel_right₀ _ hω_pos.ne']
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min (‖ω‖ / 2) (ε / 4 * ‖ω‖ / (‖ω‖ + ε + 1))
  have hη_pos : 0 < η := lt_min (half_pos hω_pos) (by positivity)
  have hcont_fd : ContinuousAt (fderiv ℝ ψ) p :=
    ((h.contDiffAt h.2.1).fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁U⟩ := Metric.isOpen_iff.mp h.1 p h.2.1
  obtain ⟨r₂, hr₂_pos, hr₂_lip⟩ := Metric.continuousAt_iff.mp hcont_fd η hη_pos
  set r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hrU : Metric.ball p r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁U
  have hω_sub_pos : 0 < ‖ω‖ - η := by
    linarith [min_le_left (‖ω‖ / 2) (ε / 4 * ‖ω‖ / (‖ω‖ + ε + 1))]
  have hψ_cont : ContinuousAt ψ p := (h.differentiableAt h.2.1).continuousAt
  obtain ⟨r₃, hr₃_pos, hr₃_ψ⟩ := Metric.continuousAt_iff.mp hψ_cont (r * (‖ω‖ - η) / 4)
    (by positivity)
  set δ : ℝ := min (r / 4) r₃
  have hδ_pos : 0 < δ := lt_min (by positivity) hr₃_pos
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds p hδ_pos] with z hz_ball hzD
  have hzp_lt_r4 : dist z p < r / 4 := (Metric.mem_ball.mp hz_ball).trans_le (min_le_left _ _)
  have hz_in_r : z ∈ Metric.ball p r := Metric.mem_ball.mpr (by linarith)
  have hzU : z ∈ U := hrU hz_in_r
  have hψz_neg : ψ z < 0 := (h.mem_inter_iff.mp ⟨hzU, hzD⟩).2
  have hd_pos : 0 < Metric.infDist z (frontier D) :=
    (isClosed_frontier.notMem_iff_infDist_pos ⟨p, h.2.2.1⟩).mp fun hzfr ↦
      hzfr.2 (hDo.interior_eq.symm ▸ hzD)
  obtain ⟨q, hq_fr, hq_dist⟩ := isClosed_frontier.exists_infDist_eq_dist ⟨p, h.2.2.1⟩ z
  have hzq_le_zp : dist z q ≤ dist z p := by
    rw [← hq_dist]; exact Metric.infDist_le_dist_of_mem h.2.2.1
  have hq_in_r : q ∈ Metric.ball p r := Metric.mem_ball.mpr (by
    calc dist q p ≤ dist q z + dist z p := dist_triangle _ _ _
      _ = dist z q + dist z p := by rw [dist_comm q z]
      _ < r / 4 + r / 4 := by linarith
      _ < r := by linarith)
  have hψq_zero : ψ q = 0 := (h.mem_inter_frontier_iff.mp ⟨hrU hq_in_r, hq_fr⟩).2
  have hdiff_r : ∀ y ∈ Metric.ball p r, DifferentiableAt ℝ ψ y :=
    fun y hy ↦ h.differentiableAt (hrU hy)
  have hnorm_fd : ∀ y ∈ Metric.ball p r, ‖fderiv ℝ ψ y‖ ≤ ‖ω‖ + η := fun y hy ↦ by
    have hd_y := hr₂_lip ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _))
    rw [dist_eq_norm] at hd_y
    have htri := norm_le_insert' (fderiv ℝ ψ y) (fderiv ℝ ψ p)
    have hnorm_ω : ‖fderiv ℝ ψ p‖ = ‖ω‖ := (norm_limitNormalVec ψ p).symm
    linarith
  have hmvt_upper := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_r hnorm_fd
    (convex_ball p r) hz_in_r hq_in_r
  rw [hψq_zero, zero_sub, Real.norm_eq_abs, abs_of_pos (neg_pos.mpr hψz_neg), ← dist_eq_norm,
    dist_comm q z, ← hq_dist] at hmvt_upper
  have hratio_le : (-ψ z) / Metric.infDist z (frontier D) ≤ ‖ω‖ + η :=
    (div_le_iff₀ hd_pos).mpr hmvt_upper
  set t_step : ℝ := (-ψ z) / (‖ω‖ - η)
  have ht_step_pos : 0 < t_step := div_pos (neg_pos.mpr hψz_neg) hω_sub_pos
  have ht_step_lt : t_step < r / 4 := by
    have hψ_lt := hr₃_ψ ((Metric.mem_ball.mp hz_ball).trans_le (min_le_right _ _))
    rw [Real.dist_eq, h.apply_self, sub_zero, abs_of_neg hψz_neg] at hψ_lt
    exact (div_lt_iff₀ hω_sub_pos).mpr (by linarith)
  set w_out : ℂ := z + t_step • ν
  have hw_in_r : w_out ∈ Metric.ball p r := Metric.mem_ball.mpr (by
    calc dist w_out p ≤ dist w_out z + dist z p := dist_triangle _ _ _
      _ = t_step + dist z p := by
          rw [dist_eq_norm, show w_out - z = t_step • ν by dsimp only [w_out]; module,
            norm_smul, Real.norm_of_nonneg ht_step_pos.le, hν_norm, mul_one]
      _ < r / 4 + r / 4 := by linarith
      _ < r := by linarith)
  let g : ℂ → ℝ := fun y ↦ ψ y - fderiv ℝ ψ p y
  have hg_diff : ∀ y ∈ Metric.ball p r, DifferentiableAt ℝ g y := fun y hy ↦
    (hdiff_r y hy).sub (fderiv ℝ ψ p).differentiableAt
  have hg_bound : ∀ y ∈ Metric.ball p r, ‖fderiv ℝ g y‖ ≤ η := fun y hy ↦ by
    have hdf : HasFDerivAt g (fderiv ℝ ψ y - fderiv ℝ ψ p) y :=
      (hdiff_r y hy).hasFDerivAt.sub (fderiv ℝ ψ p).hasFDerivAt
    rw [hdf.fderiv, ← dist_eq_norm]
    exact (hr₂_lip ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _))).le
  have hmvt_g := Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bound (convex_ball p r)
    hz_in_r hw_in_r
  have hg_diff_eq : g w_out - g z = ψ w_out - ψ z - t_step * ‖ω‖ := by
    dsimp only [g, w_out]
    rw [map_add, map_smul, smul_eq_mul, hω_ν]
    ring
  have hnorm_wz : ‖w_out - z‖ = t_step := by
    rw [show w_out - z = t_step • ν by dsimp only [w_out]; module, norm_smul,
      Real.norm_of_nonneg ht_step_pos.le, hν_norm, mul_one]
  rw [hg_diff_eq, Real.norm_eq_abs, hnorm_wz] at hmvt_g
  have hψw_nonneg : 0 ≤ ψ w_out := by
    have h1 : -(η * t_step) ≤ ψ w_out - ψ z - t_step * ‖ω‖ := (abs_le.mp hmvt_g).1
    have h2 : t_step * (‖ω‖ - η) = -ψ z := div_mul_cancel₀ _ hω_sub_pos.ne'
    linarith
  have hw_not_D : w_out ∉ D := fun hwD ↦
    not_lt_of_ge hψw_nonneg (h.mem_inter_iff.mp ⟨hrU hw_in_r, hwD⟩).2
  have hD_ne_univ : D ≠ Set.univ := fun huniv ↦ hw_not_D (huniv ▸ Set.mem_univ _)
  have hd_le_step : Metric.infDist z (frontier D) ≤ t_step := by
    rw [infDist_frontier_eq_infDist_compl hDo hD_ne_univ hzD]
    calc Metric.infDist z Dᶜ ≤ dist z w_out := Metric.infDist_le_dist_of_mem hw_not_D
      _ = t_step := by rw [dist_comm, dist_eq_norm, hnorm_wz]
  have hratio_ge : ‖ω‖ - η ≤ (-ψ z) / Metric.infDist z (frontier D) := by
    rw [le_div_iff₀ hd_pos]
    calc (‖ω‖ - η) * Metric.infDist z (frontier D) ≤ (‖ω‖ - η) * t_step :=
          mul_le_mul_of_nonneg_left hd_le_step hω_sub_pos.le
      _ = -ψ z := mul_div_cancel₀ _ hω_sub_pos.ne'
  rw [Real.dist_eq, abs_lt]
  have hη_lt : η < ε := by
    have hle : η ≤ ε / 4 * ‖ω‖ / (‖ω‖ + ε + 1) := min_le_right _ _
    have h1 : ε / 4 * ‖ω‖ / (‖ω‖ + ε + 1) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma local_exterior_ball_at_boundary {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (h : IsLocalC2DefiningFunction D U p ψ) (hDo : IsOpen D) :
    ∃ r_p > 0, ∃ ρ_p > 0, ∀ q ∈ Metric.ball p r_p ∩ frontier D, ∀ z ∈ D,
      dist z q = Metric.infDist z (frontier D) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_p →
        ∃ c : ℂ, Disjoint D (Metric.ball c ρ) ∧ ‖z - c‖ = Metric.infDist z (frontier D) + ρ := by
  have hC2 := h.contDiffAt h.2.1
  have hcont_d2 : ContinuousAt (fderiv ℝ (fderiv ℝ ψ)) p :=
    (hC2.fderiv_right (by decide : (0 : WithTop ℕ∞) + 1 + 1 ≤ 2)).fderiv_right_succ.continuousAt
  have hcont_d1 : ContinuousAt (fderiv ℝ ψ) p :=
    (hC2.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt
  set m : ℝ := ‖limitNormalVec ψ p‖ / 2
  have hm_pos : 0 < m := half_pos (norm_pos_iff.mpr h.limitNormalVec_ne_zero)
  set M : ℝ := ‖fderiv ℝ (fderiv ℝ ψ) p‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨r₁, hr₁_pos, hr₁U⟩ := Metric.isOpen_iff.mp h.1 p h.2.1
  obtain ⟨r₂, hr₂_pos, hr₂_d1⟩ := Metric.continuousAt_iff.mp hcont_d1 m hm_pos
  obtain ⟨r₃, hr₃_pos, hr₃_d2⟩ := Metric.continuousAt_iff.mp hcont_d2 1 one_pos
  set r₀ : ℝ := min r₁ (min r₂ r₃)
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
  have hr₀U : Metric.ball p r₀ ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁U
  have hd2_bound : ∀ y ∈ Metric.ball p r₀, ‖fderiv ℝ (fderiv ℝ ψ) y‖ ≤ M := fun y hy ↦ by
    have hd := hr₃_d2 ((Metric.mem_ball.mp hy).trans_le
      ((min_le_right _ _).trans (min_le_right _ _)))
    rw [dist_eq_norm] at hd
    linarith [norm_le_insert' (fderiv ℝ (fderiv ℝ ψ) y) (fderiv ℝ (fderiv ℝ ψ) p)]
  refine ⟨r₀ / 2, half_pos hr₀_pos, min (r₀ / 8) (m / (2 * M)),
    lt_min (by positivity) (by positivity), ?_⟩
  intro q ⟨hq_ball, hq_fr⟩ z hzD hzq_dist ρ hρ_pos hρ_le
  have hq_in_r₀ : q ∈ Metric.ball p r₀ := Metric.ball_subset_ball (by linarith) hq_ball
  have hqU : q ∈ U := hr₀U hq_in_r₀
  have hψq : ψ q = 0 := (h.mem_inter_frontier_iff.mp ⟨hqU, hq_fr⟩).2
  set ω_q := limitNormalVec ψ q
  have hωq_ge_m : m ≤ ‖ω_q‖ := by
    have hd := hr₂_d1 ((Metric.mem_ball.mp hq_in_r₀).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
    rw [dist_eq_norm] at hd
    have htri := norm_le_insert' (fderiv ℝ ψ p) (fderiv ℝ ψ q)
    rw [norm_sub_rev, ← norm_limitNormalVec, ← norm_limitNormalVec] at htri
    dsimp only [m] at hd ⊢
    linarith
  have hωq_pos : 0 < ‖ω_q‖ := lt_of_lt_of_le hm_pos hωq_ge_m
  set ν_q : ℂ := ω_q / (‖ω_q‖ : ℂ)
  have hνq_norm : ‖ν_q‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hωq_pos.le, div_self hωq_pos.ne']
  have hinner_ωq : ∀ v : ℂ, fderiv ℝ ψ q v = ⟪ω_q, v⟫ := fun v ↦ by
    rw [← re_conj_limitNormalVec_mul, Complex.inner, mul_comm]
  set d : ℝ := Metric.infDist z (frontier D)
  have hd_pos : 0 < d := by
    rw [← hzq_dist]
    exact dist_pos.mpr fun hzq_eq ↦ hq_fr.2 (hDo.interior_eq.symm ▸ (hzq_eq ▸ hzD))
  have hqz_norm : ‖q - z‖ = d := by rw [← dist_eq_norm, dist_comm, hzq_dist]
  have hball_z_sub_D : Metric.ball z d ⊆ D := by
    have hnot : q ∉ D := fun hqD ↦ hq_fr.2 (hDo.interior_eq.symm ▸ hqD)
    have hD_ne : D ≠ Set.univ := fun huniv ↦ hnot (huniv ▸ Set.mem_univ _)
    have heq_d : d = Metric.infDist z Dᶜ := infDist_frontier_eq_infDist_compl hDo hD_ne hzD
    rw [heq_d]
    exact Metric.ball_infDist_compl_subset
  have hψ_nonpos_ball : ∀ y ∈ U ∩ Metric.ball z d, ψ y ≤ 0 := fun y ⟨hyU, hyB⟩ ↦
    le_of_lt (h.mem_inter_iff.mp ⟨hyU, hball_z_sub_D hyB⟩).2
  have hgrad_orth : ∀ v : ℂ, ⟪q - z, v⟫ = 0 → fderiv ℝ ψ q v = 0 := by
    intro v hv_orth
    rcases eq_or_ne v 0 with rfl | hv_ne
    · simp
    by_contra hfv_ne
    set sgn : ℝ := if 0 < fderiv ℝ ψ q v then 1 else -1
    have hsgn_pos : 0 < fderiv ℝ ψ q (sgn • v) := by
      rw [map_smul, smul_eq_mul]
      rcases lt_trichotomy 0 (fderiv ℝ ψ q v) with hpos | heq | hneg
      · simp [sgn, hpos]
      · exact False.elim (hfv_ne heq.symm)
      · simp [sgn, not_lt.mpr hneg.le]; linarith
    set w : ℂ := sgn • v
    have hw_orth : ⟪q - z, w⟫ = 0 := by rw [real_inner_smul_right, hv_orth, mul_zero]
    have hw_ne : w ≠ 0 := smul_ne_zero (by dsimp only [sgn]; split_ifs <;> norm_num) hv_ne
    let γ : ℝ → ℂ := fun t ↦ q + t • w - (t ^ 2 * ‖w‖ ^ 2 / d ^ 2) • (q - z)
    have hγ0 : γ 0 = q := by simp [γ]
    have hγ_deriv : HasDerivAt (ψ ∘ γ) (fderiv ℝ ψ q w) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ q + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
      have hd2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 * ‖w‖ ^ 2 / d ^ 2) • (q - z)) 0 0 := by
        have hpoly : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (‖w‖ ^ 2 / d ^ 2)) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w‖ ^ 2 / d ^ 2))
        simpa [mul_div_assoc] using hpoly.smul_const (q - z)
      have hγ_hd : HasDerivAt γ w 0 := by
        have hsub : HasDerivAt (fun t : ℝ ↦ (q + t • w) - (t ^ 2 * ‖w‖ ^ 2 / d ^ 2) • (q - z))
            (w - 0) 0 := hd1.sub hd2
        simpa only [sub_zero] using hsub
      exact (h.differentiableAt hqU).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_hd hγ0.symm
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (ψ (γ t) - ψ (γ 0)) / t > 0 := by
      have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • ((ψ ∘ γ) (0 + t) - (ψ ∘ γ) 0)) (𝓝[>] 0)
          (𝓝 (fderiv ℝ ψ q w)) := hγ_deriv.tendsto_slope_zero_right
      filter_upwards [htend (Ioi_mem_nhds hsgn_pos)] with t ht
      simpa [div_eq_inv_mul] using ht
    obtain ⟨δ_t, hδ_t, hψ_pos⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp hpos_ev)
    obtain ⟨δ_U, hδ_U, hball_qU⟩ := Metric.isOpen_iff.mp h.1 q hqU
    have hγ_cont : ContinuousAt γ 0 := by dsimp only [γ]; fun_prop
    obtain ⟨δ_γ, hδ_γ, hγ_in_U⟩ := Metric.continuousAt_iff.mp hγ_cont δ_U hδ_U
    set t₁ : ℝ := min (min (δ_t / 2) (δ_γ / 2)) (d / (2 * ‖w‖))
    have ht₁_pos : 0 < t₁ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have ht₁_δt : dist t₁ 0 < δ_t := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
      linarith [(min_le_left (min (δ_t / 2) (δ_γ / 2)) (d / (2 * ‖w‖))).trans (min_le_left _ _)]
    have hψ_gt0 := hψ_pos ht₁_δt ht₁_pos
    rw [hγ0, hψq, sub_zero, gt_iff_lt, div_pos_iff_of_pos_right ht₁_pos] at hψ_gt0
    have hγ_U : γ t₁ ∈ U := hball_qU (Metric.mem_ball.mpr (by
      rw [← hγ0]; refine hγ_in_U ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
      linarith [(min_le_left (min (δ_t / 2) (δ_γ / 2)) (d / (2 * ‖w‖))).trans (min_le_right _ _)]))
    have hγ_in_ball : γ t₁ ∈ Metric.ball z d := by
      rw [Metric.mem_ball, dist_eq_norm]
      set α : ℝ := t₁ ^ 2 * ‖w‖ ^ 2 / d ^ 2
      have hα_pos : 0 < α := by
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        dsimp only [α]; positivity
      have ht₁w : t₁ * ‖w‖ ≤ d / 2 := by
        have := mul_le_mul_of_nonneg_right
          (min_le_right (min (δ_t / 2) (δ_γ / 2)) (d / (2 * ‖w‖))) (norm_nonneg w)
        calc t₁ * ‖w‖ ≤ d / (2 * ‖w‖) * ‖w‖ := this
          _ = d / 2 := by field_simp [(norm_pos_iff.mpr hw_ne).ne']
      have hα_lt1 : α < 1 := by
        dsimp only [α]
        rw [div_lt_one (sq_pos_of_pos hd_pos)]
        nlinarith [mul_nonneg ht₁_pos.le (norm_nonneg w)]
      have hvec : γ t₁ - z = (1 - α) • (q - z) + t₁ • w := by dsimp only [γ]; module
      have hsq : ‖γ t₁ - z‖ ^ 2 = (1 - α) ^ 2 * d ^ 2 + α * d ^ 2 := by
        have hαd : α * d ^ 2 = t₁ ^ 2 * ‖w‖ ^ 2 := div_mul_cancel₀ _ (sq_pos_of_pos hd_pos).ne'
        rw [hvec, @norm_add_sq_real ℂ, norm_smul, norm_smul, hqz_norm, real_inner_smul_left,
          real_inner_smul_right, hw_orth]
        simp only [Real.norm_eq_abs, mul_zero, add_zero]
        rw [mul_pow, mul_pow, sq_abs, sq_abs, ← hαd]
      have hlt_sq : ‖γ t₁ - z‖ ^ 2 < d ^ 2 := by
        rw [hsq, show (1 - α) ^ 2 * d ^ 2 + α * d ^ 2 = d ^ 2 - α * (1 - α) * d ^ 2 by ring]
        have : 0 < α * (1 - α) * d ^ 2 :=
          mul_pos (mul_pos hα_pos (by linarith)) (sq_pos_of_pos hd_pos)
        linarith
      nlinarith [norm_nonneg (γ t₁ - z)]
    linarith [hψ_nonpos_ball _ ⟨hγ_U, hγ_in_ball⟩]
  have hν_eq : ν_q = d⁻¹ • (q - z) := by
    set u_n : ℂ := d⁻¹ • (q - z)
    have hun_norm : ‖u_n‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd_pos).le, hqz_norm,
        inv_mul_cancel₀ hd_pos.ne']
    set v_perp : ℂ := ω_q - ⟪u_n, ω_q⟫ • u_n
    have hv_orth : ⟪q - z, v_perp⟫ = 0 := by
      have hqu : q - z = d • u_n := by
        dsimp only [u_n]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hqu, real_inner_smul_left]
      dsimp only [v_perp]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hun_norm, one_pow,
        mul_one, sub_self, mul_zero]
    have hv_zero : v_perp = 0 := by
      have hf0 := hgrad_orth v_perp hv_orth
      rw [hinner_ωq] at hf0
      have hv_norm : ‖v_perp‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        have hsub : ⟪v_perp, v_perp⟫ = ⟪ω_q, v_perp⟫ - ⟪u_n, ω_q⟫ * ⟪u_n, v_perp⟫ := by
          change ⟪ω_q - ⟪u_n, ω_q⟫ • u_n, v_perp⟫ = _
          rw [inner_sub_left, real_inner_smul_left]
        have hu_orth : ⟪u_n, v_perp⟫ = 0 := by
          dsimp only [u_n]; rw [real_inner_smul_left, hv_orth, mul_zero]
        rw [hsub, hf0, hu_orth, mul_zero, sub_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv_norm)
    have hω_col : ω_q = ⟪u_n, ω_q⟫ • u_n := sub_eq_zero.mp hv_zero
    have hcoeff_nonneg : 0 ≤ ⟪u_n, ω_q⟫ := by
      have hseg_hd : HasDerivAt (fun t : ℝ ↦ ψ (q - t • u_n)) (-⟪u_n, ω_q⟫) 0 := by
        have hl : HasDerivAt (fun t : ℝ ↦ q - t • u_n) (-u_n) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u_n).const_sub q
        have hcomp := (h.differentiableAt hqU).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
          (by simp)
        refine hcomp.congr_deriv ?_
        rw [map_neg, hinner_ωq, real_inner_comm]
      by_contra hneg
      push Not at hneg
      have hpos_s : ∀ᶠ t : ℝ in 𝓝[>] 0, (ψ (q - t • u_n) - ψ q) / t > 0 := by
        have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (ψ (q - (0 + t) • u_n) - ψ (q - (0 : ℝ) • u_n)))
            (𝓝[>] 0) (𝓝 (-⟪u_n, ω_q⟫)) := hseg_hd.tendsto_slope_zero_right
        filter_upwards [htend (Ioi_mem_nhds (neg_pos.mpr hneg))] with t ht
        simpa [div_eq_inv_mul] using ht
      obtain ⟨δ₁, hδ₁, hs₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hpos_s)
      obtain ⟨δ₂, hδ₂, hs₂⟩ := Metric.isOpen_iff.mp h.1 q hqU
      set t₂ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (d / 2)
      have ht₂_pos : 0 < t₂ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have hψ_gt := hs₁ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₂_pos]
        linarith [(min_le_left (min (δ₁ / 2) (δ₂ / 2)) (d / 2)).trans (min_le_left _ _)]) ht₂_pos
      rw [hψq, sub_zero, gt_iff_lt, div_pos_iff_of_pos_right ht₂_pos] at hψ_gt
      have hyU : q - t₂ • u_n ∈ U := hs₂ (Metric.mem_ball.mpr (by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg ht₂_pos.le, hun_norm, mul_one]
        linarith [(min_le_left (min (δ₁ / 2) (δ₂ / 2)) (d / 2)).trans (min_le_right _ _)]))
      have hyB : q - t₂ • u_n ∈ Metric.ball z d := Metric.mem_ball.mpr (by
        have hqu : q - z = d • u_n := by
          dsimp only [u_n]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
        rw [dist_eq_norm,
          show q - t₂ • u_n - z = (d - t₂) • u_n by rw [sub_right_comm, hqu]; module,
          norm_smul, Real.norm_of_nonneg (by
            linarith [min_le_right (min (δ₁ / 2) (δ₂ / 2)) (d / 2)]), hun_norm, mul_one]
        linarith)
      linarith [hψ_nonpos_ball _ ⟨hyU, hyB⟩]
    have hcoeff_eq : ⟪u_n, ω_q⟫ = ‖ω_q‖ := by
      have h1 : ‖ω_q‖ = |⟪u_n, ω_q⟫| := by
        conv_lhs => rw [hω_col]
        rw [norm_smul, Real.norm_eq_abs, hun_norm, mul_one]
      rwa [abs_of_nonneg hcoeff_nonneg, eq_comm] at h1
    dsimp only [ν_q]
    rw [hω_col, hcoeff_eq, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hωq_pos.le, hun_norm, mul_one, mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr hωq_pos.ne')]
  set c : ℂ := q + ρ • ν_q
  refine ⟨c, Set.disjoint_left.mpr fun y hyD hyB ↦ ?_, ?_⟩
  · have hy_in_r₀ : y ∈ Metric.ball p r₀ := Metric.mem_ball.mpr (by
      have hρ_r8 : ρ ≤ r₀ / 8 := hρ_le.trans (min_le_left _ _)
      have hyc : dist y c < ρ := Metric.mem_ball.mp hyB
      have hcq : dist c q = ρ := by
        rw [dist_eq_norm, show c - q = ρ • ν_q by dsimp only [c]; module,
          norm_smul, Real.norm_of_nonneg hρ_pos.le, hνq_norm, mul_one]
      have hqp : dist q p < r₀ / 2 := Metric.mem_ball.mp hq_ball
      calc dist y p ≤ dist y c + dist c q + dist q p := dist_triangle4 _ _ _ _
        _ < ρ + ρ + r₀ / 2 := by linarith
        _ ≤ r₀ := by linarith)
    have hψy_neg : ψ y < 0 := (h.mem_inter_iff.mp ⟨hr₀U hy_in_r₀, hyD⟩).2
    let g : ℂ → ℝ := fun x ↦ ψ x - fderiv ℝ ψ q (x - q)
    have hg_diff : ∀ x ∈ Metric.ball p r₀, DifferentiableAt ℝ g x := fun x hx ↦
      (h.differentiableAt (hr₀U hx)).sub ((fderiv ℝ ψ q).differentiableAt.comp x
        (differentiableAt_id.sub (differentiableAt_const q)))
    have hfg_lip : ∀ x ∈ Metric.ball p r₀, ‖fderiv ℝ g x‖ ≤ M * ‖x - q‖ := fun x hx ↦ by
      have hdf : HasFDerivAt g (fderiv ℝ ψ x - fderiv ℝ ψ q) x := by
        have h2 : HasFDerivAt (fun x ↦ fderiv ℝ ψ q (x - q)) (fderiv ℝ ψ q) x := by
          have hc := (fderiv ℝ ψ q).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const q)
          rwa [ContinuousLinearMap.comp_id] at hc
        exact (h.differentiableAt (hr₀U hx)).hasFDerivAt.sub h2
      rw [hdf.fderiv]
      have hd1_diff : ∀ u ∈ Metric.ball p r₀, DifferentiableAt ℝ (fderiv ℝ ψ) u := fun u hu ↦
        ((h.contDiffAt (hr₀U hu)).fderiv_right
          (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
      exact Convex.norm_image_sub_le_of_norm_fderiv_le hd1_diff hd2_bound (convex_ball p r₀)
        hq_in_r₀ hx
    let φ_low : ℝ → ℝ := fun t ↦ -g (q + t • (y - q)) - M / 2 * ‖y - q‖ ^ 2 * t ^ 2
    have hconv_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, q + t • (y - q) ∈ Metric.ball p r₀ := fun t ht ↦ by
      have hconv := convex_ball p r₀ hq_in_r₀ hy_in_r₀ (by linarith [ht.2] : 0 ≤ 1 - t) ht.1
        (by ring)
      rwa [show (1 - t) • q + t • y = q + t • (y - q) by module] at hconv
    have hφl_cont : ContinuousOn φ_low (Set.Icc 0 1) := by
      have hcont : Continuous (fun t : ℝ ↦ q + t • (y - q)) := by fun_prop
      have hsub : Continuous (fun t : ℝ ↦ M / 2 * ‖y - q‖ ^ 2 * t ^ 2) := by fun_prop
      intro t ht
      have hg_cw : ContinuousWithinAt (fun s : ℝ ↦ g (q + s • (y - q))) (Set.Icc 0 1) t :=
        ContinuousAt.comp_continuousWithinAt
          (f := fun s : ℝ ↦ q + s • (y - q)) (g := g)
          (hg_diff _ (hconv_seg t ht)).continuousAt hcont.continuousWithinAt
      exact hg_cw.neg.sub hsub.continuousWithinAt
    have hφl_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt φ_low (-(fderiv ℝ g (q + t • (y - q)) (y - q)) - M * ‖y - q‖ ^ 2 * t) t := by
      intro t ht
      have hxt := hconv_seg t ⟨ht.1.le, ht.2.le⟩
      have hd_seg : HasDerivAt (fun s : ℝ ↦ q + s • (y - q)) (y - q) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - q)).const_add q
      have hd_g : HasDerivAt (fun s : ℝ ↦ g (q + s • (y - q)))
          (fderiv ℝ g (q + t • (y - q)) (y - q)) t := by
        have hcomp := (hg_diff _ hxt).hasFDerivAt.comp_hasDerivAt t hd_seg
        exact hcomp
      have hd_q : HasDerivAt (fun s : ℝ ↦ M / 2 * ‖y - q‖ ^ 2 * s ^ 2)
          (M * ‖y - q‖ ^ 2 * t) t :=
        ((hasDerivAt_pow 2 t).const_mul (M / 2 * ‖y - q‖ ^ 2)).congr_deriv (by ring)
      exact hd_g.neg.sub hd_q
    have hφl_anti : AntitoneOn φ_low (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hφl_cont
      · intro t ht
        rw [interior_Icc] at ht
        exact (hφl_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hxt := hconv_seg t ⟨ht.1.le, ht.2.le⟩
        rw [(hφl_deriv t ht).deriv]
        have h1 : |fderiv ℝ g (q + t • (y - q)) (y - q)| ≤
            ‖fderiv ℝ g (q + t • (y - q))‖ * ‖y - q‖ := by
          simpa [Real.norm_eq_abs] using (fderiv ℝ g (q + t • (y - q))).le_opNorm (y - q)
        have h2 : ‖fderiv ℝ g (q + t • (y - q))‖ ≤ M * (t * ‖y - q‖) := by
          have hb := hfg_lip _ hxt
          rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hb
        linarith [(neg_le_abs _).trans h1, mul_le_mul_of_nonneg_right h2 (norm_nonneg (y - q))]
    have hlow_10 := hφl_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hgy_ge : ψ y ≥ fderiv ℝ ψ q (y - q) - M / 2 * ‖y - q‖ ^ 2 := by
      dsimp only [φ_low, g] at hlow_10
      simp only [zero_smul, add_zero, one_smul, add_sub_cancel, hψq, sub_self, map_zero,
        neg_zero, sq, mul_zero, mul_one] at hlow_10
      linarith
    have hyc_sq : ‖(y - q) - ρ • ν_q‖ ^ 2 < ρ ^ 2 := by
      have hyc : ‖y - c‖ < ρ := mem_ball_iff_norm.mp hyB
      rw [show (y - q) - ρ • ν_q = y - c by dsimp only [c]; module]
      nlinarith [norm_nonneg (y - c)]
    have hexp_yc : ‖(y - q) - ρ • ν_q‖ ^ 2 = ‖y - q‖ ^ 2 - 2 * ρ * ⟪ν_q, y - q⟫ + ρ ^ 2 := by
      rw [@norm_sub_sq_real ℂ, norm_smul, Real.norm_of_nonneg hρ_pos.le, hνq_norm, mul_one,
        real_inner_smul_right, real_inner_comm]
      ring
    have hinner_yq : ‖y - q‖ ^ 2 < 2 * ρ * ⟪ν_q, y - q⟫ := by linarith
    have hfq_yq : fderiv ℝ ψ q (y - q) = ‖ω_q‖ * ⟪ν_q, y - q⟫ := by
      rw [hinner_ωq]
      have hω_ν : ω_q = ‖ω_q‖ • ν_q := by
        dsimp only [ν_q]
        rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hωq_pos.ne')]
      conv_lhs => rw [hω_ν]
      rw [real_inner_smul_left]
    have hν_pos : 0 < ⟪ν_q, y - q⟫ := by
      have : 0 ≤ ‖y - q‖ ^ 2 := sq_nonneg _
      nlinarith
    have hρM_le : M * ρ ≤ m / 2 := by
      have : ρ ≤ m / (2 * M) := hρ_le.trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left this hM_pos.le
      calc M * ρ ≤ M * (m / (2 * M)) := hmul
        _ = m / 2 := by field_simp [hM_pos.ne']
    have hψy_pos : 0 ≤ ψ y := by
      have h1 : M / 2 * ‖y - q‖ ^ 2 ≤ M * ρ * ⟪ν_q, y - q⟫ := by nlinarith
      have h2 : M * ρ * ⟪ν_q, y - q⟫ ≤ ‖ω_q‖ * ⟪ν_q, y - q⟫ :=
        mul_le_mul_of_nonneg_right (by linarith) hν_pos.le
      linarith
    linarith
  · have hzc_eq : z - c = (-(d + ρ)) • ν_q := by
      dsimp only [c]
      rw [hν_eq, smul_smul]
      have h2 : z - (q + (ρ * d⁻¹) • (q - z)) = -(1 + ρ * d⁻¹) • (q - z) := by module
      have h3 : -(d + ρ) * d⁻¹ = -(1 + ρ * d⁻¹) := by field_simp [hd_pos.ne']
      rw [h2, ← h3, smul_smul]
    rw [hzc_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hνq_norm,
      mul_one]

/-- **Uniform exterior ball property on bounded $C^2$-smooth domains:** there exists `ρ₀ > 0`
such that every `z ∈ D` admits an open disk `Metric.ball c ρ₀` disjoint from `D` at center distance
`‖z - c‖ = Metric.infDist z (frontier D) + ρ₀`. -/
theorem IsC2SmoothDomain.exists_uniform_exterior_ball {D : Set ℂ} (hD : IsC2SmoothDomain D) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ z ∈ D, ∃ c : ℂ,
      Disjoint D (Metric.ball c ρ₀) ∧ ‖z - c‖ = Metric.infDist z (frontier D) + ρ₀ := by
  rcases hD with ⟨hDo, hDc, hDb, hC2⟩
  have hfr_cpt : IsCompact (frontier D) :=
    hDb.isCompact_closure.inter_right isOpen_interior.isClosed_compl
  have hfr_ne : (frontier D).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hDc.nonempty
    obtain ⟨R, hDR⟩ := hDb.subset_closedBall z₀
    have hnot : z₀ + ((R + 1 : ℝ) : ℂ) ∉ D := fun hmem ↦ by
      have hle := mem_closedBall_iff_norm.mp (hDR hmem)
      have h0 : 0 ≤ R := (norm_nonneg (z₀ - z₀)).trans (mem_closedBall_iff_norm.mp (hDR hz₀))
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hle
      linarith
    have hD_ne : D ≠ Set.univ := fun huniv ↦ hnot (huniv ▸ Set.mem_univ _)
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hemp
    exact hD_ne (hemp.resolve_left hDc.nonempty.ne_empty)
  have hloc : ∀ p ∈ frontier D, ∃ r_p > 0, ∃ ρ_p > 0,
      ∀ q ∈ Metric.ball p r_p ∩ frontier D, ∀ z ∈ D,
        dist z q = Metric.infDist z (frontier D) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_p →
          ∃ c : ℂ, Disjoint D (Metric.ball c ρ) ∧ ‖z - c‖ = Metric.infDist z (frontier D) + ρ := by
    intro p hp
    obtain ⟨U, ψ, hψ⟩ := hC2 p hp
    exact local_exterior_ball_at_boundary hψ hDo
  choose r_p hr_pos ρ_p hρ_pos hball_loc using hloc
  obtain ⟨s, hs_cov⟩ := hfr_cpt.elim_nhds_subcover' (fun p hp ↦ Metric.ball p (r_p p hp))
    fun p hp ↦ Metric.ball_mem_nhds p (hr_pos p hp)
  have hs_ne : s.Nonempty := by
    obtain ⟨q, hq⟩ := hfr_ne
    obtain ⟨p, hps, _⟩ := Set.mem_iUnion₂.mp (hs_cov hq)
    exact ⟨p, hps⟩
  let ρ₀ : ℝ := s.inf' hs_ne fun p ↦ ρ_p p p.2
  have hρ₀_pos : 0 < ρ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ hρ_pos p p.2
  refine ⟨ρ₀, hρ₀_pos, fun z hzD ↦ ?_⟩
  obtain ⟨q, hq_fr, hq_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne z
  obtain ⟨p, hps, hqp⟩ := Set.mem_iUnion₂.mp (hs_cov hq_fr)
  exact hball_loc p p.2 q ⟨hqp, hq_fr⟩ z hzD hq_dist.symm ρ₀ hρ₀_pos
    (Finset.inf'_le _ hps)


end Papers.arxiv_2011_15022
