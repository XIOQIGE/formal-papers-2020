/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2012_06184.Defs

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Schwarz–Pick Estimates, Analytic Remainder Bounds, and Boundary Vanishing Conditions

This module develops complex-analytic Schwarz–Pick estimates on maps `ball 0 1 → closedBall 0 1`,
analytic continuation of finite Blaschke quotients, exponential `3 ^ k * M` remainder and quotient
bounds for Takenaka–Malmquist orthogonal projections of analytic Hardy functions, the Schwarz–Pick
coefficient identity, and uniform boundary vanishing conditions (BVC) for `TauCeti.HardySpace`.

## Main declarations

* `Papers.arxiv_2012_06184.mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall`,
  `Papers.arxiv_2012_06184.pseudoHyperbolicExpr_map_le_of_mapsTo_closedBall`,
  `Papers.arxiv_2012_06184.norm_deriv_mul_one_sub_norm_sq_le_of_mapsTo_closedBall`: Schwarz–Pick
  dichotomy, pseudo-hyperbolic contraction, and Poincaré-defect derivative bound for holomorphic
  maps
  `Metric.ball 0 1 → Metric.closedBall 0 1`.
* `Papers.arxiv_2012_06184.exists_analyticOnNhd_quotient_of_mul_finiteBlaschkeDisk`: analytic
  continuation and maximum-modulus bound on `Metric.closedBall 0 1` for quotients by finite
  Blaschke products.
* `Papers.arxiv_2012_06184.norm_le_of_continuousOn_closedBall_of_ball`,
  `Papers.arxiv_2012_06184.norm_one_sub_sq_div_one_sub_conj_mul_le_two`,
  `Papers.arxiv_2012_06184.exists_analyticOnNhd_starProjection_orthogonal_and_quotient`,
  `Papers.arxiv_2012_06184.norm_diskFunction_starProjection_orthogonal_le`,
  `Papers.arxiv_2012_06184.norm_quotient_diskFunction_le`: `3 ^ k * M` supremum bounds for
  orthogonal remainders `(takenakaMalmquistSpan a)ᗮ.starProjection f` and their canonical Blaschke
  quotients.
* `Papers.arxiv_2012_06184.norm_inner_takenakaMalmquist_snoc_last_le_of_analytic`,
  `Papers.arxiv_2012_06184.norm_inner_takenakaMalmquist_snoc_snoc_last_eq_schwarzPick`,
  `Papers.arxiv_2012_06184.norm_inner_takenakaMalmquist_snoc_snoc_last_le_of_schwarzPick`:
  unconditional analytic Takenaka–Malmquist coefficient bound, exact Schwarz–Pick ratio identity,
  and Schwarz–Pick bound.
* `Papers.arxiv_2012_06184.exists_lt_one_forall_norm_inner_takenakaMalmquist_singleton_lt`,
  `Papers.arxiv_2012_06184.exists_lt_one_forall_norm_inner_takenakaMalmquist_snoc_last_lt`:
  singleton and uniform $n$-best boundary vanishing conditions for arbitrary `f : HardySpace`.
* Non-vacuity and sharpness witnesses on `Function.const ℂ (1 : ℂ)`, `blaschkeFactorDisk (1 / 2)`,
  and `polyHardy (1 + Polynomial.X)`.

## Source correspondence

* `main.tex` (`arXiv:2012.06184v1`, Sections 1–2):
  - Eqs. (6)–(7) (lines 200–214):
    `Papers.arxiv_2012_06184.mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall`,
    `Papers.arxiv_2012_06184.pseudoHyperbolicExpr_map_le_of_mapsTo_closedBall`,
    `Papers.arxiv_2012_06184.norm_deriv_mul_one_sub_norm_sq_le_of_mapsTo_closedBall`.
  - Lemma 1, Eqs. (9)–(10) (lines 238–264):
    `Papers.arxiv_2012_06184.exists_analyticOnNhd_quotient_of_mul_finiteBlaschkeDisk`,
    `Papers.arxiv_2012_06184.exists_analyticOnNhd_starProjection_orthogonal_and_quotient`,
    `Papers.arxiv_2012_06184.norm_diskFunction_starProjection_orthogonal_le`,
    `Papers.arxiv_2012_06184.norm_quotient_diskFunction_le`.
  - Eq. (11) (lines 266–278):
    `Papers.arxiv_2012_06184.exists_lt_one_forall_norm_inner_takenakaMalmquist_singleton_lt`.
  - Section 2.2 Schwarz–Pick coefficient displays (lines 287–337):
    `Papers.arxiv_2012_06184.norm_inner_takenakaMalmquist_snoc_last_le_of_analytic`,
    `Papers.arxiv_2012_06184.norm_inner_takenakaMalmquist_snoc_snoc_last_eq_schwarzPick`,
    `Papers.arxiv_2012_06184.norm_inner_takenakaMalmquist_snoc_snoc_last_le_of_schwarzPick`.
  - General $n$-best uniform BVC (lines 314–337):
    `Papers.arxiv_2012_06184.exists_lt_one_forall_norm_inner_takenakaMalmquist_snoc_last_lt`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule Topology TauCeti
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2012_06184

/-! ### Schwarz–Pick lemma for holomorphic maps `ball 0 1 → closedBall 0 1` -/

section SchwarzPickClosedBall

/-- A holomorphic map sending `Metric.ball 0 1` into `Metric.closedBall 0 1` either maps
`Metric.ball 0 1` strictly into `Metric.ball 0 1` or agrees on `Metric.ball 0 1` with a
unit-modulus constant. -/
theorem mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hmaps : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1)) :
    Set.MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) ∨
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn g (Function.const ℂ c) (Metric.ball 0 1) := by
  by_cases hball : Set.MapsTo g (Metric.ball 0 1) (Metric.ball 0 1)
  · exact Or.inl hball
  · right
    simp only [Set.MapsTo, not_forall] at hball
    obtain ⟨v, hv, hv_not⟩ := hball
    have hv_le : ‖g v‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps hv)
    have hv_ge : 1 ≤ ‖g v‖ := not_lt.mp fun hlt ↦ hv_not (mem_ball_zero_iff.mpr hlt)
    have hv_norm : ‖g v‖ = 1 := le_antisymm hv_le hv_ge
    have hmax : IsMaxOn (norm ∘ g) (Metric.ball 0 1) v := fun w hw ↦ by
      change ‖g w‖ ≤ ‖g v‖
      rw [hv_norm]
      exact mem_closedBall_zero_iff.mp (hmaps hw)
    exact ⟨g v, hv_norm, Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg hv hmax⟩

/-- Schwarz–Pick contraction inequality for holomorphic maps from `Metric.ball 0 1` to
`Metric.closedBall 0 1`. -/
theorem pseudoHyperbolicExpr_map_le_of_mapsTo_closedBall {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hmaps : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1))
    {z₀ z : ℂ} (hz₀ : z₀ ∈ Metric.ball 0 1) (hz : z ∈ Metric.ball 0 1) :
    pseudoHyperbolicExpr (g z₀) (g z) ≤ pseudoHyperbolicExpr z₀ z := by
  rcases mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall hg hmaps with hball | ⟨c, _, hconst⟩
  · exact pseudoHyperbolicExpr_map_le hg hball hz₀ hz
  · rw [hconst hz₀, hconst hz, Function.const_apply, Function.const_apply,
      pseudoHyperbolicExpr_self]
    exact pseudoHyperbolicExpr_nonneg z₀ z

/-- Infinitesimal Schwarz–Pick derivative estimate `‖deriv g z‖ * (1 - ‖z‖ ^ 2) ≤ 1 - ‖g z‖ ^ 2`
for holomorphic maps from `Metric.ball 0 1` to `Metric.closedBall 0 1`. -/
theorem norm_deriv_mul_one_sub_norm_sq_le_of_mapsTo_closedBall {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hmaps : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    ‖deriv g z‖ * (1 - ‖z‖ ^ 2) ≤ 1 - ‖g z‖ ^ 2 := by
  rcases mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall hg hmaps with hball | ⟨c, hc, hconst⟩
  · have hz1 : 0 < 1 - ‖z‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
    have hgz1 : 0 < 1 - ‖g z‖ ^ 2 :=
      one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hball hz))
    have h := norm_deriv_div_one_sub_norm_sq_le hg hball hz
    rwa [div_le_div_iff₀ hgz1 hz1, one_mul] at h
  · have hev : g =ᶠ[𝓝 z] Function.const ℂ c :=
      hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hderiv : deriv g z = 0 := by
      rw [hev.deriv_eq]
      exact congrFun (deriv_const' c) z
    rw [hderiv, norm_zero, zero_mul, hconst hz, Function.const_apply, hc, one_pow, sub_self]

end SchwarzPickClosedBall

/-! ### Blaschke zero removal and analytic continuation of quotients -/

section BlaschkeQuotientContinuation

/-- If `finiteBlaschkeDisk a * g.diskFunction` agrees on `Metric.ball 0 1` with a function `G`
that is analytic on `Metric.closedBall 0 1` and bounded there by `C`, then `g.diskFunction` extends
to a function `Q` analytic on `Metric.closedBall 0 1` and bounded by `C` on `Metric.closedBall 0 1`.
-/
theorem exists_analyticOnNhd_quotient_of_mul_finiteBlaschkeDisk {n : ℕ}
    (a : Fin n → Metric.ball (0 : ℂ) 1) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 1))
    {C : ℝ} (hGC : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖G z‖ ≤ C)
    {g : HardySpace}
    (hg : ∀ z ∈ Metric.ball (0 : ℂ) 1, finiteBlaschkeDisk a z * g.diskFunction z = G z) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q (Metric.closedBall 0 1) ∧
      Set.EqOn g.diskFunction Q (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖Q z‖ ≤ C := by
  induction n generalizing G g with
  | zero =>
    refine ⟨G, hG, fun z hz ↦ ?_, hGC⟩
    have h := hg z hz
    rwa [finiteBlaschkeDisk_zero, one_mul] at h
  | succ n ih =>
    let a' : Fin n → Metric.ball (0 : ℂ) 1 := Fin.init a
    let b : Metric.ball (0 : ℂ) 1 := a (Fin.last n)
    have ha : Fin.snoc a' b = a := Fin.snoc_init_self a
    let h' : HardySpace := toeplitz (blaschkeFactorLp b) g
    have hh' : ∀ z ∈ Metric.ball (0 : ℂ) 1, finiteBlaschkeDisk a' z * h'.diskFunction z = G z :=
      fun z hz ↦ by
        have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        dsimp only [h']
        rw [diskFunction_toeplitz_blaschkeFactorLp b g hz', ← mul_assoc,
          ← finiteBlaschkeDisk_snoc, ha]
        exact hg z hz
    obtain ⟨Q', hQ'_an, hQ'_eq, hQ'_bd⟩ := ih a' hG hGC hh'
    have hQ'_zero : Q' (b : ℂ) = 0 := by
      rw [← hQ'_eq b.2]
      dsimp only [h']
      rw [diskFunction_toeplitz_blaschkeFactorLp b g (mem_ball_zero_iff.mp b.2),
        blaschkeFactorDisk_self, zero_mul]
    let Q : ℂ → ℂ := fun z ↦ (1 - starRingEnd ℂ (b : ℂ) * z) * dslope Q' (b : ℂ) z
    have hQ_an : AnalyticOnNhd ℂ Q (Metric.closedBall 0 1) :=
      (analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).mul
        (hQ'_an.dslope (b : ℂ))
    have hb_lt : ‖(b : ℂ)‖ < 1 := mem_ball_zero_iff.mp b.2
    have hQ_mul_eq : ∀ z : ℂ,
        (z - (b : ℂ)) * Q z = (1 - starRingEnd ℂ (b : ℂ) * z) * Q' z := fun z ↦ by
      dsimp only [Q]
      calc
        (z - (b : ℂ)) * ((1 - starRingEnd ℂ (b : ℂ) * z) * dslope Q' (b : ℂ) z)
            = (1 - starRingEnd ℂ (b : ℂ) * z) * ((z - (b : ℂ)) • dslope Q' (b : ℂ) z) := by
              rw [smul_eq_mul]; ring
        _ = (1 - starRingEnd ℂ (b : ℂ) * z) * Q' z := by
              rw [sub_smul_dslope_of_zero hQ'_zero]
    have hQ_eq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ (b : ℂ) → g.diskFunction z = Q z := by
      intro z hz hzb
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hden : 1 - starRingEnd ℂ (b : ℂ) * z ≠ 0 :=
        one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz'.le hb_lt
      have hmul : (z - (b : ℂ)) * Q z = (z - (b : ℂ)) * g.diskFunction z := by
        rw [hQ_mul_eq, ← hQ'_eq hz]
        dsimp only [h']
        rw [diskFunction_toeplitz_blaschkeFactorLp b g hz', blaschkeFactorDisk_def]
        field_simp [hden]
      exact (mul_left_cancel₀ (sub_ne_zero.mpr hzb) hmul).symm
    have hQ_eq : Set.EqOn g.diskFunction Q (Metric.ball 0 1) := by
      intro z hz
      rcases eq_or_ne z (b : ℂ) with rfl | hzb
      · have hg_cont : ContinuousAt g.diskFunction (b : ℂ) :=
          (g.differentiableOn_diskFunction.continuousOn.continuousAt
            (isOpen_ball.mem_nhds b.2))
        have hQ_cont : ContinuousAt Q (b : ℂ) :=
          (hQ_an.continuousOn.mono Metric.ball_subset_closedBall).continuousAt
            (isOpen_ball.mem_nhds b.2)
        have hev : g.diskFunction =ᶠ[𝓝[≠] (b : ℂ)] Q := by
          filter_upwards [eventually_nhdsWithin_of_forall fun _ hw ↦ hw,
            mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds b.2)] with w hw_ne hw_ball
          exact hQ_eq_ne w hw_ball hw_ne
        exact tendsto_nhds_unique
          ((hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
          (hQ_cont.tendsto.mono_left nhdsWithin_le_nhds)
      · exact hQ_eq_ne z hz hzb
    have hQ_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖Q z‖ ≤ C := by
      intro z hz
      rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (hQ_an.differentiableOn.diffContOnCl_ball subset_rfl) (fun w hw ↦ ?_) hz
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
      have hwb : w ≠ (b : ℂ) := by
        rintro rfl
        linarith
      have hden : 1 - starRingEnd ℂ (b : ℂ) * w ≠ 0 :=
        one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw.le hb_lt
      have hQw : Q w = (blaschkeFactorDisk (b : ℂ) w)⁻¹ * Q' w := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr hwb)
        rw [hQ_mul_eq, blaschkeFactorDisk_def]
        field_simp [hden, sub_ne_zero.mpr hwb]
      rw [hQw, norm_mul, norm_inv, norm_blaschkeFactorDisk_eq_one hb_lt hw, inv_one, one_mul]
      exact hQ'_bd w (mem_closedBall_zero_iff.mpr hw.le)
    exact ⟨Q, hQ_an, hQ_eq, hQ_bd⟩

end BlaschkeQuotientContinuation

/-! ### Analytic `3 ^ k * M` bounds for orthogonal remainders and canonical quotients -/

section LemmaOneBounds

/-- A function continuous on `Metric.closedBall 0 1` and bounded by `M` on `Metric.ball 0 1` is
bounded by `M` on all of `Metric.closedBall 0 1`. -/
theorem norm_le_of_continuousOn_closedBall_of_ball {F : ℂ → ℂ}
    (hFc : ContinuousOn F (Metric.closedBall 0 1)) {M : ℝ}
    (hFM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖F z‖ ≤ M := by
  intro z hz
  have hcl : IsClosed (Metric.closedBall (0 : ℂ) 1 ∩ (norm ∘ F) ⁻¹' Set.Iic M) :=
    hFc.norm.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 ∩ (norm ∘ F) ⁻¹' Set.Iic M :=
    fun w hw ↦ ⟨Metric.ball_subset_closedBall hw, hFM w hw⟩
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
  exact (hcl.closure_subset_iff.mpr hsub hz).2

/-- Elementary Szegő-kernel boundary estimate `(1 - ‖b‖ ^ 2) / ‖1 - conj b * z‖ ≤ 2` for `b` in
the open unit disc and `z` in the closed unit disc. -/
theorem norm_one_sub_sq_div_one_sub_conj_mul_le_two (b : Metric.ball (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall 0 1) :
    ‖((1 - ‖(b : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (b : ℂ) * z)‖ ≤ 2 := by
  have hb : ‖(b : ℂ)‖ < 1 := mem_ball_zero_iff.mp b.2
  have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hnum : 0 < 1 - ‖(b : ℂ)‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hb
  have hden : 0 < ‖1 - starRingEnd ℂ (b : ℂ) * z‖ :=
    norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz' hb
  have hlow : 1 - ‖(b : ℂ)‖ ≤ ‖1 - starRingEnd ℂ (b : ℂ) * z‖ := by
    have htri := norm_add_le (1 - starRingEnd ℂ (b : ℂ) * z) (starRingEnd ℂ (b : ℂ) * z)
    rw [sub_add_cancel, norm_one, norm_mul, Complex.norm_conj] at htri
    have hmul : ‖(b : ℂ)‖ * ‖z‖ ≤ ‖(b : ℂ)‖ := mul_le_of_le_one_right (norm_nonneg _) hz'
    linarith
  have hfac : 1 - ‖(b : ℂ)‖ ^ 2 ≤ 2 * (1 - ‖(b : ℂ)‖) := by
    have hpos : 0 ≤ 1 - ‖(b : ℂ)‖ := by linarith
    have hid : 1 - ‖(b : ℂ)‖ ^ 2 = (1 - ‖(b : ℂ)‖) * (1 + ‖(b : ℂ)‖) := by ring
    nlinarith
  rw [norm_div, Complex.norm_of_nonneg hnum.le, div_le_iff₀ hden]
  linarith

private lemma toeplitz_finiteBlaschkeLp_zero_eq_id
    (a : Fin 0 → Metric.ball (0 : ℂ) 1) (g : HardySpace) :
    toeplitz (finiteBlaschkeLp a) g = g := by
  rw [finiteBlaschkeLp_zero,
    show (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) 1 from
        (map_one (algebraMap ℂ _)).symm,
    toeplitz_algebraMap, one_smul, ContinuousLinearMap.id_apply]

/-- Combined analytic continuation and `3 ^ k * M` supremum bound on `Metric.closedBall 0 1` for
both the orthogonal remainder `(takenakaMalmquistSpan a)ᗮ.starProjection f` and its canonical
finite Blaschke quotient `g`. -/
theorem exists_analyticOnNhd_starProjection_orthogonal_and_quotient
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 1))
    {f : HardySpace} (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = F z)
    {M : ℝ} (hFM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M)
    {k : ℕ} (a : Fin k → Metric.ball (0 : ℂ) 1)
    {g : HardySpace}
    (hg : toeplitz (finiteBlaschkeLp a) g = (takenakaMalmquistSpan a)ᗮ.starProjection f) :
    ∃ R Q : ℂ → ℂ,
      AnalyticOnNhd ℂ R (Metric.closedBall 0 1) ∧
      AnalyticOnNhd ℂ Q (Metric.closedBall 0 1) ∧
      Set.EqOn ((takenakaMalmquistSpan a)ᗮ.starProjection f).diskFunction R (Metric.ball 0 1) ∧
      Set.EqOn g.diskFunction Q (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖R z‖ ≤ 3 ^ k * M) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖Q z‖ ≤ 3 ^ k * M) := by
  have hFM_cl : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖F z‖ ≤ M :=
    norm_le_of_continuousOn_closedBall_of_ball hF.continuousOn hFM
  have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hFM 0 (mem_ball_self zero_lt_one))
  induction k generalizing g with
  | zero =>
    have hproj : (takenakaMalmquistSpan a)ᗮ.starProjection f = f := by
      rw [starProjection_orthogonal_takenakaMalmquistSpan_eq_sub,
        starProjection_takenakaMalmquistSpan_eq_sum, Fin.sum_univ_zero, sub_zero]
    have hgf : g = f := by
      rwa [toeplitz_finiteBlaschkeLp_zero_eq_id, hproj] at hg
    refine ⟨F, F, hF, hF, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [hproj]
      exact hf z hz
    · intro z hz
      rw [hgf]
      exact hf z hz
    · intro z hz
      simpa using hFM_cl z hz
    · intro z hz
      simpa using hFM_cl z hz
  | succ k ih =>
    let a' : Fin k → Metric.ball (0 : ℂ) 1 := Fin.init a
    let b : Metric.ball (0 : ℂ) 1 := a (Fin.last k)
    have ha : Fin.snoc a' b = a := Fin.snoc_init_self a
    obtain ⟨g', hg', -⟩ := existsUnique_toeplitz_finiteBlaschkeLp_eq_starProjection_orthogonal a' f
    obtain ⟨R', Q', hR'_an, hQ'_an, hR'_eq, hQ'_eq, hR'_bd, hQ'_bd⟩ := ih a' hg'
    let R : ℂ → ℂ := fun z ↦
      R' z - Q' (b : ℂ) * finiteBlaschkeDisk a' z *
        (((1 - ‖(b : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (b : ℂ) * z))
    have hb_lt : ‖(b : ℂ)‖ < 1 := mem_ball_zero_iff.mp b.2
    have hker_an : AnalyticOnNhd ℂ
        (fun z : ℂ ↦ ((1 - ‖(b : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (b : ℂ) * z))
        (Metric.closedBall 0 1) := by
      intro z hz
      refine analyticAt_const.div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) ?_
      exact one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hz) hb_lt
    have hR_an : AnalyticOnNhd ℂ R (Metric.closedBall 0 1) :=
      hR'_an.sub ((analyticOnNhd_const.mul (analyticOnNhd_finiteBlaschkeDisk_closedBall a')).mul
        hker_an)
    have hR_eq : Set.EqOn ((takenakaMalmquistSpan a)ᗮ.starProjection f).diskFunction R
        (Metric.ball 0 1) := by
      intro z hz
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [← ha, starProjection_orthogonal_takenakaMalmquistSpan_snoc, sub_eq_add_neg,
        HardySpace.diskFunction_add _ _ hz', ← neg_one_smul ℂ, HardySpace.diskFunction_smul,
        HardySpace.diskFunction_smul, hR'_eq hz,
        inner_takenakaMalmquist_snoc_last_eq a' b hg', hQ'_eq b.2,
        takenakaMalmquist_last, diskFunction_toeplitz_finiteBlaschkeLp a' _ hz',
        HardySpace.diskFunction_normalize_reproducingKernel b hz']
      have hsq : (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) =
          ((1 - ‖(b : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (one_sub_sq_norm_pos_of_norm_lt_one hb_lt).le]
      dsimp only [R]
      have halg : -(1 : ℂ) * (((√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * Q' (b : ℂ)) *
          (finiteBlaschkeDisk a' z *
            ((√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * (1 - starRingEnd ℂ (b : ℂ) * z)⁻¹))) =
          -(Q' (b : ℂ) * finiteBlaschkeDisk a' z *
            (((√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ) * (√(1 - ‖(b : ℂ)‖ ^ 2) : ℂ)) *
              (1 - starRingEnd ℂ (b : ℂ) * z)⁻¹)) := by ring
      rw [halg, hsq, div_eq_mul_inv, ← sub_eq_add_neg]
    have hR_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖R z‖ ≤ 3 ^ (k + 1) * M := by
      intro z hz
      have h1 : ‖R' z‖ ≤ 3 ^ k * M := hR'_bd z hz
      have h2 : ‖Q' (b : ℂ)‖ ≤ 3 ^ k * M := hQ'_bd (b : ℂ) (Metric.ball_subset_closedBall b.2)
      have h3 : ‖finiteBlaschkeDisk a' z‖ ≤ 1 := norm_finiteBlaschkeDisk_le_one_closedBall a' hz
      have h4 : ‖((1 - ‖(b : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (b : ℂ) * z)‖ ≤ 2 :=
        norm_one_sub_sq_div_one_sub_conj_mul_le_two b hz
      have hmul : ‖Q' (b : ℂ) * finiteBlaschkeDisk a' z *
          (((1 - ‖(b : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (b : ℂ) * z))‖ ≤
          2 * (3 ^ k * M) := by
        rw [norm_mul, norm_mul]
        calc
          ‖Q' (b : ℂ)‖ * ‖finiteBlaschkeDisk a' z‖ *
              ‖((1 - ‖(b : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (b : ℂ) * z)‖
              ≤ (3 ^ k * M) * 1 * 2 := by gcongr
          _ = 2 * (3 ^ k * M) := by ring
      calc
        ‖R z‖ ≤ ‖R' z‖ + ‖Q' (b : ℂ) * finiteBlaschkeDisk a' z *
            (((1 - ‖(b : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (b : ℂ) * z))‖ := norm_sub_le _ _
        _ ≤ 3 ^ k * M + 2 * (3 ^ k * M) := add_le_add h1 hmul
        _ = 3 ^ (k + 1) * M := by rw [pow_succ]; ring
    have hmul_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        finiteBlaschkeDisk a z * g.diskFunction z = R z := fun z hz ↦ by
      rw [← diskFunction_toeplitz_finiteBlaschkeLp a g (mem_ball_zero_iff.mp hz), hg, hR_eq hz]
    obtain ⟨Q, hQ_an, hQ_eq, hQ_bd⟩ :=
      exists_analyticOnNhd_quotient_of_mul_finiteBlaschkeDisk a hR_an hR_bd hmul_eq
    exact ⟨R, Q, hR_an, hQ_an, hR_eq, hQ_eq, hR_bd, hQ_bd⟩

/-- Analytic `3 ^ k * M` supremum bound on the open unit disc for the orthogonal remainder
`(takenakaMalmquistSpan a)ᗮ.starProjection f`. -/
theorem norm_diskFunction_starProjection_orthogonal_le
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 1))
    {f : HardySpace} (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = F z)
    {M : ℝ} (hFM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M)
    {k : ℕ} (a : Fin k → Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖((takenakaMalmquistSpan a)ᗮ.starProjection f).diskFunction z‖ ≤ 3 ^ k * M := by
  obtain ⟨g, hg, -⟩ := existsUnique_toeplitz_finiteBlaschkeLp_eq_starProjection_orthogonal a f
  obtain ⟨R, _, _, _, hR_eq, _, hR_bd, _⟩ :=
    exists_analyticOnNhd_starProjection_orthogonal_and_quotient hF hf hFM a hg
  rw [hR_eq hz]
  exact hR_bd z (Metric.ball_subset_closedBall hz)

/-- Analytic `3 ^ k * M` supremum bound on the open unit disc for the canonical Blaschke quotient
`g` satisfying `toeplitz (finiteBlaschkeLp a) g = (takenakaMalmquistSpan a)ᗮ.starProjection f`. -/
theorem norm_quotient_diskFunction_le
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 1))
    {f : HardySpace} (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = F z)
    {M : ℝ} (hFM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M)
    {k : ℕ} (a : Fin k → Metric.ball (0 : ℂ) 1)
    {g : HardySpace}
    (hg : toeplitz (finiteBlaschkeLp a) g = (takenakaMalmquistSpan a)ᗮ.starProjection f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖g.diskFunction z‖ ≤ 3 ^ k * M := by
  obtain ⟨_, Q, _, _, _, hQ_eq, _, hQ_bd⟩ :=
    exists_analyticOnNhd_starProjection_orthogonal_and_quotient hF hf hFM a hg
  rw [hQ_eq hz]
  exact hQ_bd z (Metric.ball_subset_closedBall hz)

end LemmaOneBounds

/-! ### Schwarz–Pick coefficient identities and uniform boundary vanishing conditions -/

section CoefficientAndBVC

/-- Analytic coefficient estimate for the final Takenaka–Malmquist basis vector of `Fin.snoc a b`.
-/
theorem norm_inner_takenakaMalmquist_snoc_last_le_of_analytic
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 1))
    {f : HardySpace} (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = F z)
    {M : ℝ} (hFM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M)
    {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (b : Metric.ball (0 : ℂ) 1) :
    ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f⟫_ℂ‖ ≤
      3 ^ n * M * √(1 - ‖(b : ℂ)‖ ^ 2) := by
  obtain ⟨g, hg, -⟩ := existsUnique_toeplitz_finiteBlaschkeLp_eq_starProjection_orthogonal a f
  rw [inner_takenakaMalmquist_snoc_last_eq a b hg, norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_quotient_diskFunction_le hF hf hFM a hg b.2)
    (Real.sqrt_nonneg _)

/-- Exact Schwarz–Pick ratio identity for the `(n + 2)`-th Takenaka–Malmquist coefficient
`⟪takenakaMalmquist (Fin.snoc (Fin.snoc a c) b) (Fin.last (n + 1)), f⟫_ℂ`, expressed in terms
of the rescaled intermediate quotient `qFn` vanishing at `c` and mapping `Metric.ball 0 1` into
`Metric.closedBall 0 1`. -/
theorem norm_inner_takenakaMalmquist_snoc_snoc_last_eq_schwarzPick
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 1))
    {f : HardySpace} (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = F z)
    {M : ℝ} (hFM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M) (hM0 : 0 < M)
    {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (c b : Metric.ball (0 : ℂ) 1) (hcb : c ≠ b)
    {g : HardySpace}
    (hg : toeplitz (finiteBlaschkeLp (Fin.snoc a c)) g =
      (takenakaMalmquistSpan (Fin.snoc a c))ᗮ.starProjection f) :
    (let qFn : ℂ → ℂ := fun z ↦
      ((3 ^ (n + 1) * M : ℝ) : ℂ)⁻¹ * (toeplitz (blaschkeFactorLp c) g).diskFunction z
    (DifferentiableOn ℂ qFn (Metric.ball 0 1) ∧
      Set.MapsTo qFn (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
      qFn (c : ℂ) = 0) ∧
    ‖⟪takenakaMalmquist (Fin.snoc (Fin.snoc a c) b) (Fin.last (n + 1)), f⟫_ℂ‖ =
      3 ^ (n + 1) * M *
        (pseudoHyperbolicExpr (qFn (c : ℂ)) (qFn (b : ℂ)) /
          pseudoHyperbolicExpr (c : ℂ) (b : ℂ)) *
        √(1 - ‖(b : ℂ)‖ ^ 2)) := by
  let hMid : HardySpace := toeplitz (blaschkeFactorLp c) g
  let qFn : ℂ → ℂ := fun z ↦ ((3 ^ (n + 1) * M : ℝ) : ℂ)⁻¹ * hMid.diskFunction z
  change (DifferentiableOn ℂ qFn (Metric.ball 0 1) ∧
      Set.MapsTo qFn (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
      qFn (c : ℂ) = 0) ∧
    ‖⟪takenakaMalmquist (Fin.snoc (Fin.snoc a c) b) (Fin.last (n + 1)), f⟫_ℂ‖ =
      3 ^ (n + 1) * M *
        (pseudoHyperbolicExpr (qFn (c : ℂ)) (qFn (b : ℂ)) /
          pseudoHyperbolicExpr (c : ℂ) (b : ℂ)) *
        √(1 - ‖(b : ℂ)‖ ^ 2)
  have hMid_eq : toeplitz (finiteBlaschkeLp a) hMid =
      (takenakaMalmquistSpan (Fin.snoc a c))ᗮ.starProjection f := by
    dsimp only [hMid]
    rw [← ContinuousLinearMap.comp_apply,
      toeplitz_comp_of_analytic (finiteBlaschkeLp a) (blaschkeFactorLp c)
        ((mem_hardyMultiplierAlgebra_iff _).mp
          (isInnerMultiplier_blaschkeFactorLp c).mem_hardyMultiplierAlgebra),
      ← finiteBlaschkeLp_snoc, hg]
  obtain ⟨R, _, hR_an, _, hR_eq, _, hR_bd, _⟩ :=
    exists_analyticOnNhd_starProjection_orthogonal_and_quotient hF hf hFM (Fin.snoc a c) hg
  have hmul_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      finiteBlaschkeDisk a z * hMid.diskFunction z = R z := fun z hz ↦ by
    rw [← diskFunction_toeplitz_finiteBlaschkeLp a hMid (mem_ball_zero_iff.mp hz), hMid_eq,
      hR_eq hz]
  obtain ⟨QMid, _, hQMid_eq, hQMid_bd⟩ :=
    exists_analyticOnNhd_quotient_of_mul_finiteBlaschkeDisk a hR_an hR_bd hmul_eq
  have hc_lt : ‖(c : ℂ)‖ < 1 := mem_ball_zero_iff.mp c.2
  have hb_lt : ‖(b : ℂ)‖ < 1 := mem_ball_zero_iff.mp b.2
  have hqFn_diff : DifferentiableOn ℂ qFn (Metric.ball 0 1) :=
    hMid.differentiableOn_diskFunction.const_mul _
  have hCpos : 0 < 3 ^ (n + 1) * M := mul_pos (by positivity) hM0
  have hqFn_maps : Set.MapsTo qFn (Metric.ball 0 1) (Metric.closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    dsimp only [qFn]
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hCpos.le, hQMid_eq hz]
    calc
      (3 ^ (n + 1) * M)⁻¹ * ‖QMid z‖ ≤ (3 ^ (n + 1) * M)⁻¹ * (3 ^ (n + 1) * M) :=
        mul_le_mul_of_nonneg_left (hQMid_bd z (Metric.ball_subset_closedBall hz)) (by positivity)
      _ = 1 := inv_mul_cancel₀ hCpos.ne'
  have hqFn_zero : qFn (c : ℂ) = 0 := by
    dsimp only [qFn, hMid]
    rw [diskFunction_toeplitz_blaschkeFactorLp c g hc_lt, blaschkeFactorDisk_self, zero_mul,
      mul_zero]
  refine ⟨⟨hqFn_diff, hqFn_maps, hqFn_zero⟩, ?_⟩
  have hbc : (b : ℂ) ≠ (c : ℂ) := fun h ↦ hcb (Subtype.ext h.symm)
  have hBne : blaschkeFactorDisk (c : ℂ) (b : ℂ) ≠ 0 := by
    rw [blaschkeFactorDisk_def, div_ne_zero_iff]
    exact ⟨sub_ne_zero.mpr hbc,
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hb_lt.le hc_lt⟩
  have hBnorm : ‖blaschkeFactorDisk (c : ℂ) (b : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hBne
  have hden : pseudoHyperbolicExpr (c : ℂ) (b : ℂ) = ‖blaschkeFactorDisk (c : ℂ) (b : ℂ)‖ := by
    rw [pseudoHyperbolicExpr_comm, norm_blaschkeFactorDisk_eq_pseudoHyperbolicExpr]
  have hnum : pseudoHyperbolicExpr (qFn (c : ℂ)) (qFn (b : ℂ)) =
      (3 ^ (n + 1) * M)⁻¹ * (‖blaschkeFactorDisk (c : ℂ) (b : ℂ)‖ * ‖g.diskFunction (b : ℂ)‖) := by
    rw [hqFn_zero, pseudoHyperbolicExpr_zero_left]
    dsimp only [qFn, hMid]
    rw [diskFunction_toeplitz_blaschkeFactorLp c g hb_lt, norm_mul, norm_mul, norm_inv,
      Complex.norm_of_nonneg hCpos.le]
  rw [inner_takenakaMalmquist_snoc_last_eq (Fin.snoc a c) b hg, norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), hnum, hden]
  field_simp [hCpos.ne', hBnorm]

/-- Schwarz–Pick form of the `(n + 2)`-th Takenaka–Malmquist coefficient bound for an analytic
Hardy function. -/
theorem norm_inner_takenakaMalmquist_snoc_snoc_last_le_of_schwarzPick
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 1))
    {f : HardySpace} (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = F z)
    {M : ℝ} (hFM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F z‖ ≤ M) (hM0 : 0 < M)
    {n : ℕ} (a : Fin n → Metric.ball (0 : ℂ) 1) (c b : Metric.ball (0 : ℂ) 1) (hcb : c ≠ b) :
    ‖⟪takenakaMalmquist (Fin.snoc (Fin.snoc a c) b) (Fin.last (n + 1)), f⟫_ℂ‖ ≤
      3 ^ (n + 1) * M * √(1 - ‖(b : ℂ)‖ ^ 2) := by
  obtain ⟨g, hg, -⟩ :=
    existsUnique_toeplitz_finiteBlaschkeLp_eq_starProjection_orthogonal (Fin.snoc a c) f
  have hsp := norm_inner_takenakaMalmquist_snoc_snoc_last_eq_schwarzPick hF hf hFM hM0 a c b hcb hg
  dsimp only at hsp
  rcases hsp with ⟨⟨hq_diff, hq_maps, _⟩, hid⟩
  have hrho : pseudoHyperbolicExpr
      (((3 ^ (n + 1) * M : ℝ) : ℂ)⁻¹ * (toeplitz (blaschkeFactorLp c) g).diskFunction (c : ℂ))
      (((3 ^ (n + 1) * M : ℝ) : ℂ)⁻¹ * (toeplitz (blaschkeFactorLp c) g).diskFunction (b : ℂ)) /
      pseudoHyperbolicExpr (c : ℂ) (b : ℂ) ≤ 1 := by
    have hpos : 0 < pseudoHyperbolicExpr (c : ℂ) (b : ℂ) := by
      rw [pseudoHyperbolicExpr_comm, ← norm_blaschkeFactorDisk_eq_pseudoHyperbolicExpr,
        blaschkeFactorDisk_def, norm_pos_iff, div_ne_zero_iff]
      exact ⟨sub_ne_zero.mpr (fun h ↦ hcb (Subtype.ext h.symm)),
        one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp b.2).le (mem_ball_zero_iff.mp c.2)⟩
    exact (div_le_one hpos).mpr
      (pseudoHyperbolicExpr_map_le_of_mapsTo_closedBall hq_diff hq_maps c.2 b.2)
  rw [hid]
  have hCnn : 0 ≤ 3 ^ (n + 1) * M := mul_nonneg (by positivity) hM0.le
  calc
    3 ^ (n + 1) * M *
        (pseudoHyperbolicExpr
            (((3 ^ (n + 1) * M : ℝ) : ℂ)⁻¹ *
              (toeplitz (blaschkeFactorLp c) g).diskFunction (c : ℂ))
            (((3 ^ (n + 1) * M : ℝ) : ℂ)⁻¹ *
              (toeplitz (blaschkeFactorLp c) g).diskFunction (b : ℂ)) /
          pseudoHyperbolicExpr (c : ℂ) (b : ℂ)) *
        √(1 - ‖(b : ℂ)‖ ^ 2)
        ≤ 3 ^ (n + 1) * M * 1 * √(1 - ‖(b : ℂ)‖ ^ 2) := by gcongr
    _ = 3 ^ (n + 1) * M * √(1 - ‖(b : ℂ)‖ ^ 2) := by rw [mul_one]

/-- **Uniform `n`-best boundary vanishing condition (BVC).** For every `f : HardySpace`, every
`n : ℕ`, and every `ε > 0`, there exists `r < 1` such that for every prefix `a : Fin n → ball 0 1`
and every pole `b : ball 0 1` with `r < ‖(b : ℂ)‖`, the last Takenaka–Malmquist coefficient
`‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f⟫_ℂ‖` is strictly less than `ε`. -/
theorem exists_lt_one_forall_norm_inner_takenakaMalmquist_snoc_last_lt
    (f : HardySpace) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r < (1 : ℝ),
      ∀ (a : Fin n → Metric.ball (0 : ℂ) 1) (b : Metric.ball (0 : ℂ) 1),
        r < ‖(b : ℂ)‖ →
          ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f⟫_ℂ‖ < ε := by
  obtain ⟨p, hp⟩ := exists_polyHardy_norm_sub_lt f (half_pos hε)
  obtain ⟨z₀, -, hz₀_max⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ p.continuous.continuousOn.norm
  let M : ℝ := ‖p.eval z₀‖ + 1
  have hM0 : 0 < M := by positivity
  have hpM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖p.eval z‖ ≤ M := fun z hz ↦
    (hz₀_max (Metric.ball_subset_closedBall hz)).trans (by dsimp only [M]; linarith)
  have hp_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ p.eval z) (Metric.closedBall 0 1) :=
    (p.differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  let C : ℝ := 3 ^ n * M
  have hC0 : 0 < C := mul_pos (by positivity) hM0
  let δ : ℝ := min (1 / 2) ((ε / (2 * C)) ^ 2 / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨1 - δ, sub_lt_self 1 hδ0, fun a b hb ↦ ?_⟩
  have h1 : ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f - polyHardy p⟫_ℂ‖ < ε / 2 := by
    have hnorm : ‖takenakaMalmquist (Fin.snoc a b) (Fin.last n)‖ = 1 :=
      (orthonormal_takenakaMalmquist (Fin.snoc a b)).1 (Fin.last n)
    calc
      ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f - polyHardy p⟫_ℂ‖
          ≤ ‖takenakaMalmquist (Fin.snoc a b) (Fin.last n)‖ * ‖f - polyHardy p‖ :=
            norm_inner_le_norm _ _
      _ = ‖f - polyHardy p‖ := by rw [hnorm, one_mul]
      _ < ε / 2 := hp
  have h2 : ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), polyHardy p⟫_ℂ‖ ≤ ε / 2 := by
    have hpoly : ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), polyHardy p⟫_ℂ‖ ≤
        C * √(1 - ‖(b : ℂ)‖ ^ 2) :=
      norm_inner_takenakaMalmquist_snoc_last_le_of_analytic hp_an
        (fun z hz ↦ diskFunction_polyHardy p (mem_ball_zero_iff.mp hz)) hpM a b
    have hb0 : 0 ≤ ‖(b : ℂ)‖ := norm_nonneg _
    have hb1 : ‖(b : ℂ)‖ < 1 := mem_ball_zero_iff.mp b.2
    have hsq : 1 - ‖(b : ℂ)‖ ^ 2 ≤ (ε / (2 * C)) ^ 2 := by
      have hsub : 1 - ‖(b : ℂ)‖ < δ := by linarith
      have hdelta : δ ≤ (ε / (2 * C)) ^ 2 / 2 := min_le_right _ _
      have hid : 1 - ‖(b : ℂ)‖ ^ 2 = (1 - ‖(b : ℂ)‖) * (1 + ‖(b : ℂ)‖) := by ring
      have hmul : (1 - ‖(b : ℂ)‖) * (1 + ‖(b : ℂ)‖) ≤ δ * 2 :=
        mul_le_mul hsub.le (by linarith) (by linarith [hb0]) hδ0.le
      linarith
    have hsqrt : √(1 - ‖(b : ℂ)‖ ^ 2) ≤ ε / (2 * C) := by
      calc
        √(1 - ‖(b : ℂ)‖ ^ 2) ≤ √((ε / (2 * C)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ε / (2 * C) := Real.sqrt_sq (by positivity)
    calc
      ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), polyHardy p⟫_ℂ‖
          ≤ C * √(1 - ‖(b : ℂ)‖ ^ 2) := hpoly
      _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hsqrt hC0.le
      _ = ε / 2 := by field_simp [hC0.ne']
  have hsplit : f = (f - polyHardy p) + polyHardy p := (sub_add_cancel f (polyHardy p)).symm
  calc
    ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f⟫_ℂ‖
        = ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f - polyHardy p⟫_ℂ +
            ⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), polyHardy p⟫_ℂ‖ := by
          conv_lhs => rw [hsplit, inner_add_right]
    _ ≤ ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), f - polyHardy p⟫_ℂ‖ +
          ‖⟪takenakaMalmquist (Fin.snoc a b) (Fin.last n), polyHardy p⟫_ℂ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h1 h2
    _ = ε := add_halves ε

/-- **1-best boundary vanishing condition (BVC).** For every `f : HardySpace` and `ε > 0`, there
exists `r < 1` such that `‖⟪takenakaMalmquist ![a] 0, f⟫_ℂ‖ < ε` whenever `r < ‖(a : ℂ)‖`. -/
theorem exists_lt_one_forall_norm_inner_takenakaMalmquist_singleton_lt
    (f : HardySpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ r < (1 : ℝ), ∀ a : Metric.ball (0 : ℂ) 1,
      r < ‖(a : ℂ)‖ → ‖⟪takenakaMalmquist ![a] 0, f⟫_ℂ‖ < ε := by
  obtain ⟨r, hr, hbound⟩ := exists_lt_one_forall_norm_inner_takenakaMalmquist_snoc_last_lt f 0 hε
  refine ⟨r, hr, fun a ha ↦ ?_⟩
  have hsnoc : (![a] : Fin 1 → Metric.ball (0 : ℂ) 1) = Fin.snoc Fin.elim0 a := by
    ext i
    fin_cases i
    rfl
  have hlast : (0 : Fin 1) = Fin.last 0 := rfl
  rw [hsnoc, hlast]
  exact hbound Fin.elim0 a ha

end CoefficientAndBVC

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Boundary-constant Schwarz–Pick witness: `Function.const ℂ (1 : ℂ)` maps `Metric.ball 0 1`
into `Metric.closedBall 0 1` but not into `Metric.ball 0 1`, realizes the constant-modulus-one
branch of `mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall`, and saturates
`norm_deriv_mul_one_sub_norm_sq_le_of_mapsTo_closedBall` at `0`. -/
theorem schwarzPick_witness_const_one :
    ¬ Set.MapsTo (Function.const ℂ (1 : ℂ)) (Metric.ball 0 1) (Metric.ball 0 1) ∧
      (∃ c : ℂ, ‖c‖ = 1 ∧
        Set.EqOn (Function.const ℂ (1 : ℂ)) (Function.const ℂ c) (Metric.ball 0 1)) ∧
      ‖deriv (Function.const ℂ (1 : ℂ)) 0‖ * (1 - ‖(0 : ℂ)‖ ^ 2) =
        1 - ‖Function.const ℂ (1 : ℂ) 0‖ ^ 2 := by
  have hdiff : DifferentiableOn ℂ (Function.const ℂ (1 : ℂ)) (Metric.ball 0 1) :=
    differentiableOn_const 1
  have hmaps : Set.MapsTo (Function.const ℂ (1 : ℂ)) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    fun _ _ ↦ by simp
  have hnot : ¬ Set.MapsTo (Function.const ℂ (1 : ℂ)) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro h
    have h0 := h (mem_ball_self zero_lt_one)
    simp at h0
  refine ⟨hnot, (mapsTo_ball_or_eqOn_const_of_mapsTo_closedBall hdiff hmaps).resolve_left hnot, ?_⟩
  have hle := norm_deriv_mul_one_sub_norm_sq_le_of_mapsTo_closedBall hdiff hmaps
    (mem_ball_self zero_lt_one)
  simp only [Function.const_apply, norm_one, one_pow, sub_self, norm_zero, zero_pow two_ne_zero]
    at hle ⊢
  linarith [norm_nonneg (deriv (Function.const ℂ (1 : ℂ)) 0)]

/-- Nonconstant Schwarz–Pick witness: the scalar Blaschke factor `blaschkeFactorDisk (1 / 2)`
maps `Metric.ball 0 1` strictly into itself, is nonconstant (`g 0 ≠ g (1 / 2)`), contracts
`pseudoHyperbolicExpr`, and obeys `‖deriv g 0‖ * (1 - ‖0‖ ^ 2) ≤ 1 - ‖g 0‖ ^ 2`. -/
theorem schwarzPick_witness_blaschkeHalf :
    (let g : ℂ → ℂ := blaschkeFactorDisk (1 / 2 : ℂ)
    DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
      g 0 ≠ g (1 / 2 : ℂ) ∧
      pseudoHyperbolicExpr (g 0) (g (1 / 2 : ℂ)) ≤ pseudoHyperbolicExpr 0 (1 / 2 : ℂ) ∧
      ‖deriv g 0‖ * (1 - ‖(0 : ℂ)‖ ^ 2) ≤ 1 - ‖g 0‖ ^ 2) := by
  let g : ℂ → ℂ := blaschkeFactorDisk (1 / 2 : ℂ)
  change DifferentiableOn ℂ g (Metric.ball 0 1) ∧
    Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1) ∧
    g 0 ≠ g (1 / 2 : ℂ) ∧
    pseudoHyperbolicExpr (g 0) (g (1 / 2 : ℂ)) ≤ pseudoHyperbolicExpr 0 (1 / 2 : ℂ) ∧
    ‖deriv g 0‖ * (1 - ‖(0 : ℂ)‖ ^ 2) ≤ 1 - ‖g 0‖ ^ 2
  have hb : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hdiff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (analyticOnNhd_blaschkeFactorDisk_closedBall hb).differentiableOn.mono
      Metric.ball_subset_closedBall
  have hmaps : Set.MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1) := fun z hz ↦
    Metric.ball_subset_closedBall
      (mem_ball_zero_iff.mpr (norm_blaschkeFactorDisk_lt_one hb (mem_ball_zero_iff.mp hz)))
  have hne : g 0 ≠ g (1 / 2 : ℂ) := by
    dsimp only [g]
    rw [blaschkeFactorDisk_apply_zero, blaschkeFactorDisk_self]
    norm_num
  have h12 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact hb
  exact ⟨hdiff, hmaps, hne,
    pseudoHyperbolicExpr_map_le_of_mapsTo_closedBall hdiff hmaps (mem_ball_self zero_lt_one) h12,
    norm_deriv_mul_one_sub_norm_sq_le_of_mapsTo_closedBall hdiff hmaps
      (mem_ball_self zero_lt_one)⟩

/-- Analytic remainder witness on `polyHardy (1 + Polynomial.X)`: for every `k : ℕ`, every
`a : Fin k → Metric.ball 0 1`, and every `z ∈ Metric.ball 0 1`, the orthogonal remainder bound
`≤ 3 ^ k * 2` holds, and at `k = 1`, `a = ![0]`, the remainder equals `hardyBasis 1`. -/
theorem norm_diskFunction_starProjection_orthogonal_witness_one_add_X :
    (∀ (k : ℕ) (a : Fin k → Metric.ball (0 : ℂ) 1) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      ‖((takenakaMalmquistSpan a)ᗮ.starProjection
          (polyHardy (1 + Polynomial.X))).diskFunction z‖ ≤ 3 ^ k * 2) ∧
    ((takenakaMalmquistSpan (![0] : Fin 1 → Metric.ball (0 : ℂ) 1))ᗮ.starProjection
        (polyHardy (1 + Polynomial.X)) = hardyBasis 1) := by
  have hp_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 + Polynomial.X).eval z) (Metric.closedBall 0 1) :=
    ((1 + Polynomial.X).differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ _)
  have hp_bd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(1 + Polynomial.X).eval z‖ ≤ (2 : ℝ) := fun z hz ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    calc
      ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  refine ⟨fun k a z hz ↦ norm_diskFunction_starProjection_orthogonal_le hp_an
    (fun w hw ↦ diskFunction_polyHardy _ (mem_ball_zero_iff.mp hw)) hp_bd a hz, ?_⟩
  rw [starProjection_orthogonal_takenakaMalmquistSpan_eq_sub,
    starProjection_takenakaMalmquistSpan_eq_sum, Fin.sum_univ_one]
  have hrk : HardySpace.reproducingKernel (0 : Metric.ball (0 : ℂ) 1) = hardyBasis 0 := by
    symm
    refine (HardySpace.eq_reproducingKernel_iff (0 : Metric.ball (0 : ℂ) 1) (hardyBasis 0)).mpr
      fun x ↦ ?_
    rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr, Metric.unitBall.coe_zero,
      HardySpace.diskFunction_apply_zero, Nat.cast_zero]
  have hE0 : takenakaMalmquist (![0] : Fin 1 → Metric.ball (0 : ℂ) 1) 0 = hardyBasis 0 := by
    rw [takenakaMalmquist_zero_index]
    change NormedSpace.normalize (HardySpace.reproducingKernel (0 : Metric.ball (0 : ℂ) 1)) =
      hardyBasis 0
    rw [HardySpace.normalize_reproducingKernel, Metric.unitBall.coe_zero, norm_zero, hrk]
    norm_num
  have hpoly : polyHardy (1 + Polynomial.X) = hardyBasis 0 + hardyBasis 1 := by
    rw [polyHardy_add, polyHardy_one, polyHardy_X]
  have h00 : ⟪hardyBasis 0, hardyBasis 0⟫_ℂ = 1 :=
    inner_self_eq_one_of_norm_eq_one (hardyBasis.orthonormal.1 0)
  have h01 : ⟪hardyBasis 0, hardyBasis 1⟫_ℂ = 0 := by
    rw [orthonormal_iff_ite.mp hardyBasis.orthonormal 0 1]
    simp
  rw [hE0, hpoly, inner_add_right, h00, h01, add_zero, one_smul]
  abel

/-- Non-vacuity witness for `norm_inner_takenakaMalmquist_snoc_snoc_last_eq_schwarzPick` on
`polyHardy (1 + Polynomial.X)` with poles `(0, 1 / 2)`: all hypotheses hold simultaneously with
`M = 2`, `g = hardyBasis 0`, and the resulting Takenaka–Malmquist coefficient has norm
`√(1 - (1 / 2) ^ 2) > 0`. -/
theorem schwarzPick_coeff_witness_one_add_X :
    (let b : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
    (toeplitz (finiteBlaschkeLp (Fin.snoc (Fin.elim0 : Fin 0 → Metric.ball (0 : ℂ) 1) 0))
        (hardyBasis 0) =
      (takenakaMalmquistSpan
          (Fin.snoc (Fin.elim0 : Fin 0 → Metric.ball (0 : ℂ) 1) 0))ᗮ.starProjection
        (polyHardy (1 + Polynomial.X))) ∧
    ‖⟪takenakaMalmquist (Fin.snoc (Fin.snoc Fin.elim0 0) b) (Fin.last 1),
        polyHardy (1 + Polynomial.X)⟫_ℂ‖ = √(1 - ‖(b : ℂ)‖ ^ 2)) := by
  let b : Metric.ball (0 : ℂ) 1 := ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩
  change (toeplitz (finiteBlaschkeLp (Fin.snoc (Fin.elim0 : Fin 0 → Metric.ball (0 : ℂ) 1) 0))
        (hardyBasis 0) =
      (takenakaMalmquistSpan
          (Fin.snoc (Fin.elim0 : Fin 0 → Metric.ball (0 : ℂ) 1) 0))ᗮ.starProjection
        (polyHardy (1 + Polynomial.X))) ∧
    ‖⟪takenakaMalmquist (Fin.snoc (Fin.snoc Fin.elim0 0) b) (Fin.last 1),
        polyHardy (1 + Polynomial.X)⟫_ℂ‖ = √(1 - ‖(b : ℂ)‖ ^ 2)
  have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → Metric.ball (0 : ℂ) 1) 0 =
      (![0] : Fin 1 → Metric.ball (0 : ℂ) 1) := by
    ext i
    fin_cases i
    rfl
  have hproj :
      (takenakaMalmquistSpan
          (Fin.snoc (Fin.elim0 : Fin 0 → Metric.ball (0 : ℂ) 1) 0))ᗮ.starProjection
        (polyHardy (1 + Polynomial.X)) = hardyBasis 1 := by
    rw [hsnoc]
    exact norm_diskFunction_starProjection_orthogonal_witness_one_add_X.2
  have htoe : toeplitz (finiteBlaschkeLp (Fin.snoc (Fin.elim0 : Fin 0 → Metric.ball (0 : ℂ) 1) 0))
      (hardyBasis 0) = hardyBasis 1 := by
    rw [hsnoc, finiteBlaschkeLp_def, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, blaschkeFactorLp_zero]
    exact toeplitz_fourierLp_one_hardyBasis 0
  have hg : toeplitz (finiteBlaschkeLp (Fin.snoc (Fin.elim0 : Fin 0 → Metric.ball (0 : ℂ) 1) 0))
      (hardyBasis 0) =
      (takenakaMalmquistSpan
          (Fin.snoc (Fin.elim0 : Fin 0 → Metric.ball (0 : ℂ) 1) 0))ᗮ.starProjection
        (polyHardy (1 + Polynomial.X)) := htoe.trans hproj.symm
  refine ⟨hg, ?_⟩
  rw [inner_takenakaMalmquist_snoc_last_eq _ b hg, HardySpace.diskFunction_hardyBasis,
    pow_zero, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

end Witnesses

end Papers.arxiv_2012_06184
