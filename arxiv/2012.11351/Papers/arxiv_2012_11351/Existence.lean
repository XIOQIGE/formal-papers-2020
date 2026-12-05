module

/- Source paper attribution (adapted work):
   Adapted from: Dang Quang A, Dang Quang Long, "Existence results and iterative
   method for solving a fourth order nonlinear integro-differential equation",
   arXiv:2012.11351v1 (2020-12-21), https://arxiv.org/abs/2012.11351.
   Copyright (c) 2020 Dang Quang A, Dang Quang Long, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2012_11351.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Existence, Positivity, and Continuous Iteration for Fourth-Order Navier IDEs

Formalization of Section 2 (fixed-point reduction, contraction existence-uniqueness, and
positivity) and the continuous-level Picard iteration convergence theorem of Section 3 of
`arXiv:2012.11351v1` (`Paper2toArchive.tex`).

## Main declarations

* **Fixed-point equivalences (Lemma 2.1)**:
  `Papers.arxiv_2012_11351.lemma_fixedPoint_iff_isFourthOrderNavierIDESol`,
  `Papers.arxiv_2012_11351.isFourthOrderNavierIDESol_of_navierIDEOp_fixedPoint`,
  `Papers.arxiv_2012_11351.lemma_fixedPoint_ball_iff`,
  `Papers.arxiv_2012_11351.isFourthOrderNavierIDESol_of_navierIDEBallOp_fixedPoint`,
  `Papers.arxiv_2012_11351.lemma_fixedPoint_cone_iff`,
  `Papers.arxiv_2012_11351.isFourthOrderNavierIDESol_of_navierIDEConeOp_fixedPoint`.
* **Existence and uniqueness (Theorem 2.2)**:
  `Papers.arxiv_2012_11351.navierIDEBallOp_contracting`,
  `Papers.arxiv_2012_11351.navierIDESolution`, `Papers.arxiv_2012_11351.navierIDESolution_def`,
  `Papers.arxiv_2012_11351.navierIDESolution_isSol`,
  `Papers.arxiv_2012_11351.navierIDESolution_bounds`,
  `Papers.arxiv_2012_11351.navierIDESolution_unique`,
  `Papers.arxiv_2012_11351.thm1_existence_uniqueness`,
  `Papers.arxiv_2012_11351.thm1_existence_uniqueness_jointLip`.
* **Positivity of solution (Theorem 2.3)**:
  `Papers.arxiv_2012_11351.navierIDEConeOp_contracting`,
  `Papers.arxiv_2012_11351.thm2_positivity_sharp`, `Papers.arxiv_2012_11351.thm2_positivity`,
  `Papers.arxiv_2012_11351.thm2_positive_witness`.
* **Continuous iterative convergence (Theorem 3.1)**:
  `Papers.arxiv_2012_11351.navierIDEInitPhi`, `Papers.arxiv_2012_11351.navierIDEInitPhi_def`,
  `Papers.arxiv_2012_11351.navierIDEInitPhi_apply`,
  `Papers.arxiv_2012_11351.contIterPhi_eq_iterate`,
  `Papers.arxiv_2012_11351.thm3_contIter_convergence`.

## Source correspondence

`Paper2toArchive.tex`:
* Lemma 2.1 (Eq. (4)–Eq. (6)):
  `Papers.arxiv_2012_11351.lemma_fixedPoint_iff_isFourthOrderNavierIDESol`,
  `Papers.arxiv_2012_11351.lemma_fixedPoint_ball_iff`,
  `Papers.arxiv_2012_11351.lemma_fixedPoint_cone_iff`.
* Theorem 2.2: `Papers.arxiv_2012_11351.navierIDEBallOp_contracting`,
  `Papers.arxiv_2012_11351.navierIDESolution`,
  `Papers.arxiv_2012_11351.thm1_existence_uniqueness`,
  `Papers.arxiv_2012_11351.thm1_existence_uniqueness_jointLip`.
* Theorem 2.3: `Papers.arxiv_2012_11351.thm2_positivity_sharp`,
  `Papers.arxiv_2012_11351.thm2_positivity`, `Papers.arxiv_2012_11351.thm2_positive_witness`.
* Theorem 3.1 (Eq. (15)–Eq. (17), Eq. (18)):
  `Papers.arxiv_2012_11351.contIterPhi_eq_iterate`,
  `Papers.arxiv_2012_11351.thm3_contIter_convergence`.

## Formalization notes

* In Theorem 2.2(ii) and Theorem 2.3(ii), the Lipschitz bound is written across distinct first
  coordinates `x₁, x₂` rather than at a shared `x`; the distinct-coordinate condition would force
  `f` to be independent of `x`, whereas the proof and Examples 1–2 only compare values at a
  common `x`. Both the sharp same-`x` versions (`Papers.arxiv_2012_11351.thm1_existence_uniqueness`,
  `Papers.arxiv_2012_11351.thm2_positivity_sharp`) and the literal distinct-`x` corollaries
  (`Papers.arxiv_2012_11351.thm1_existence_uniqueness_jointLip`,
  `Papers.arxiv_2012_11351.thm2_positivity`) are formalized.
* In Theorem 2.3(iii), `q = L₀ M₀ + L₁ M₁ + L₂ M₂ < 1` omits the factor `M₀ = 5 / 384` in the
  third term compared to Theorem 2.2 (`L₂ M₀ M₂`); because `5 / 384 ≤ 1`, the printed inequality
  implies the sharp contraction bound.
* In Theorem 3.1, the prose writes `u_k(t)` for the iterate `u_m(x)`.
-/

public section

open Filter MeasureTheory Metric ODE Set
open scoped Interval NNReal Topology

namespace Papers.arxiv_2012_11351

/-! ### 1. Auxiliary Continuity and Equivalence Lemmas -/

section AuxLemmas

private lemma continuousOn_kernel_integral_of_continuousOn {k : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hu : ContinuousOn u (Icc 0 1)) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..1, k x t * u t) (Icc 0 1) := by
  let g : ℝ → ℝ → ℝ := fun x t ↦ k x t * u t
  have hg : ContinuousOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hk.mul (hu.comp continuousOn_snd fun _ hp ↦ hp.2)
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  refine ⟨δ, hδ_pos, fun y hy hxy ↦ ?_⟩
  have hcont : ∀ z ∈ Icc (0 : ℝ) 1, ContinuousOn (g z) (Icc 0 1) := fun z hz ↦
    hg.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hz, ht⟩
  have hint_y : IntervalIntegrable (g y) volume 0 1 :=
    (hcont y hy).intervalIntegrable_of_Icc zero_le_one
  have hint_x : IntervalIntegrable (g x) volume 0 1 :=
    (hcont x hx).intervalIntegrable_of_Icc zero_le_one
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, |g y t - g x t| ≤ ε / 2 := fun t ht ↦
    (hδ (y, t) ⟨hy, ht⟩ (x, t) ⟨hx, ht⟩ (by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hxy)).le
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_y hint_x]
  calc |∫ t in (0 : ℝ)..1, (g y t - g x t)|
      ≤ ∫ t in (0 : ℝ)..1, |g y t - g x t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, (ε / 2 : ℝ) := intervalIntegral.integral_mono_on zero_le_one
        (hint_y.sub hint_x).abs intervalIntegrable_const hdist
    _ = ε / 2 := by simp
    _ < ε := by linarith

private lemma continuousOn_rhs_map {k : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hu : ContDiffOn ℝ 4 u (Icc 0 1)) :
    ContinuousOn (fun x : ℝ ↦ (x, u x, derivWithin u (Icc 0 1) x,
      ∫ t in (0 : ℝ)..1, k x t * u t)) (Icc 0 1) :=
  continuousOn_id.prodMk (hu.continuousOn.prodMk
    ((hu.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)).prodMk
      (continuousOn_kernel_integral_of_continuousOn hk hu.continuousOn)))

private lemma isFourthOrderNavierIDESol_congr {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {u v : ℝ → ℝ} (hEq : EqOn u v (Icc 0 1)) (hv : IsFourthOrderNavierIDESol f k v) :
    IsFourthOrderNavierIDESol f k u := by
  rw [isFourthOrderNavierIDESol_iff] at hv ⊢
  obtain ⟨hv_cd, hv0, hv1, hv20, hv21, hv_ode⟩ := hv
  have hu_cd := hv_cd.congr hEq
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have hud := uniqueDiffOn_Icc zero_lt_one
  refine ⟨hu_cd, (hEq h0).trans hv0, (hEq h1).trans hv1, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [iteratedDerivWithin_congr hEq h0]; exact hv20
  · rw [iteratedDerivWithin_congr hEq h1]; exact hv21
  · have hnhds : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) hEq
    have hint : ∫ t in (0 : ℝ)..1, k x t * u t = ∫ t in (0 : ℝ)..1, k x t * v t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [hEq (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)]
    have h4 : iteratedDeriv 4 u x = iteratedDeriv 4 v x := by
      rw [← iteratedDerivWithin_eq_iteratedDeriv hud (hu_cd.contDiffAt (Icc_mem_nhds hx.1 hx.2))
          (Ioo_subset_Icc_self hx), iteratedDerivWithin_congr hEq (Ioo_subset_Icc_self hx),
        iteratedDerivWithin_eq_iteratedDeriv hud (hv_cd.contDiffAt (Icc_mem_nhds hx.1 hx.2))
          (Ioo_subset_Icc_self hx)]
    rw [h4, hEq (Ioo_subset_Icc_self hx), hnhds.deriv_eq, hint]
    exact hv_ode x hx

private lemma isFourthOrderNavierIDESol_of_eqOn_green {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    {k : ℝ → ℝ → ℝ} {φ : C(Icc (0 : ℝ) 1, ℝ)}
    (hfix : ∀ x : Icc (0 : ℝ) 1, navierIDERawOp f k (extendUnit φ) x.1 = φ x) :
    IsFourthOrderNavierIDESol f k (navierGreenOp (extendUnit φ)) := by
  let ψ := extendUnit φ
  let u := navierGreenOp ψ
  have hψ : ContinuousOn ψ (Icc 0 1) := (continuous_extendUnit φ).continuousOn
  have hrhs_eq : EqOn (fun x ↦ f x (u x) (derivWithin u (Icc 0 1) x)
      (∫ t in (0 : ℝ)..1, k x t * u t)) ψ (Icc 0 1) := fun x hx ↦ by
    dsimp only
    rw [derivWithin_navierGreenOp hψ hx, ← navierIDERawOp_def f k ψ x, hfix ⟨x, hx⟩,
      (extendUnit_of_mem φ hx).symm]
  have hrhs_cont := hψ.congr hrhs_eq
  rw [isFourthOrderNavierIDESol_iff_Icc hrhs_cont, isNavierBVPSol_iff_eqOn_navierGreenOp hrhs_cont]
  exact fun x _ ↦ (navierGreenOp_congr_Icc hrhs_eq x).symm

private lemma fixedPoint_eq_of_isFourthOrderNavierIDESol {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    {k : ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hsol : IsFourthOrderNavierIDESol f k u)
    (hg_cont : ContinuousOn (fun x ↦ f x (u x) (derivWithin u (Icc 0 1) x)
      (∫ t in (0 : ℝ)..1, k x t * u t)) (Icc 0 1)) :
    let φ : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ f x.1 (u x.1) (derivWithin u (Icc 0 1) x.1) (∫ t in (0 : ℝ)..1, k x.1 t * u t),
        continuousOn_iff_continuous_domRestrict.mp hg_cont⟩
    (∀ x : Icc (0 : ℝ) 1, navierIDERawOp f k (extendUnit φ) x.1 = φ x) ∧
      EqOn u (navierGreenOp (extendUnit φ)) (Icc 0 1) := by
  intro φ
  have hbv := (isFourthOrderNavierIDESol_iff_Icc hg_cont).mp hsol
  have hu_eq_g := (isNavierBVPSol_iff_eqOn_navierGreenOp hg_cont).mp hbv
  have hφ_eq : EqOn (extendUnit φ) (fun x ↦ f x (u x) (derivWithin u (Icc 0 1) x)
      (∫ t in (0 : ℝ)..1, k x t * u t)) (Icc 0 1) := fun x hx ↦ by
    rw [extendUnit_of_mem φ hx]; rfl
  have hu_eq : EqOn u (navierGreenOp (extendUnit φ)) (Icc 0 1) := fun x hx ↦
    (hu_eq_g hx).trans (navierGreenOp_congr_Icc hφ_eq.symm x)
  have hψ : ContinuousOn (extendUnit φ) (Icc 0 1) := (continuous_extendUnit φ).continuousOn
  have hd_eq : EqOn (derivWithin u (Icc 0 1)) (navierGreenDerivOp (extendUnit φ)) (Icc 0 1) :=
    fun x hx ↦ (derivWithin_congr hu_eq (hu_eq hx)).trans (derivWithin_navierGreenOp hψ hx)
  refine ⟨fun x ↦ ?_, hu_eq⟩
  rw [navierIDERawOp_def]
  have hint : ∫ t in (0 : ℝ)..1, k x.1 t * navierGreenOp (extendUnit φ) t =
      ∫ t in (0 : ℝ)..1, k x.1 t * u t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [hu_eq (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)]
  rw [← hu_eq x.2, ← hd_eq x.2, hint]; rfl

end AuxLemmas

/-! ### 2. Lemma 2.1: Fixed-Point Equivalence -/

section Lemma21

/-- **Lemma 2.1 (global form)**: `u` solves the fourth-order Navier IDE on `[0, 1]` iff `u` agrees
on `[0, 1]` with `ODE.navierGreenOp (ODE.extendUnit φ)` for a fixed point `φ` of
`ODE.navierIDEOp`. -/
theorem lemma_fixedPoint_iff_isFourthOrderNavierIDESol
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ × ℝ))))
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (u : ℝ → ℝ) :
    (∃ φ : C(Icc (0 : ℝ) 1, ℝ),
      navierIDEOp f k hf hk φ = φ ∧ EqOn u (navierGreenOp (extendUnit φ)) (Icc 0 1)) ↔
      IsFourthOrderNavierIDESol f k u := by
  constructor
  · rintro ⟨φ, hfix, hEq⟩
    exact isFourthOrderNavierIDESol_congr hEq <| isFourthOrderNavierIDESol_of_eqOn_green
      fun x ↦ by rw [← navierIDEOp_apply f k hf hk φ x, hfix]
  · intro hsol
    have hu_cd := ((isFourthOrderNavierIDESol_iff f k u).mp hsol).1
    have hg_cont := hf.comp (continuousOn_rhs_map hk hu_cd) fun _ hx ↦ ⟨hx, mem_univ _⟩
    obtain ⟨hfix, hu_eq⟩ := fixedPoint_eq_of_isFourthOrderNavierIDESol hsol hg_cont
    refine ⟨⟨_, continuousOn_iff_continuous_domRestrict.mp hg_cont⟩, ?_, hu_eq⟩
    ext x; rw [navierIDEOp_apply]; exact hfix x

/-- Forward direction of Lemma 2.1 for `ODE.navierIDEOp`. -/
theorem isFourthOrderNavierIDESol_of_navierIDEOp_fixedPoint
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ × ℝ))))
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {φ : C(Icc (0 : ℝ) 1, ℝ)} (hfix : navierIDEOp f k hf hk φ = φ) :
    IsFourthOrderNavierIDESol f k (navierGreenOp (extendUnit φ)) :=
  (lemma_fixedPoint_iff_isFourthOrderNavierIDESol hf hk _).mp ⟨φ, hfix, eqOn_refl _ _⟩

/-- **Lemma 2.1 (ball-restricted form)**: fixed points of `ODE.navierIDEBallOp` on
`Metric.closedBall 0 M` correspond via `u = ODE.navierGreenOp (ODE.extendUnit φ.1)` to
solutions of the fourth-order Navier IDE satisfying `|u| ≤ (5 / 384) * M` and
`|u'| ≤ (1 / 24) * M` on `[0, 1]`. -/
theorem lemma_fixedPoint_ball_iff
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hbound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (u : ℝ → ℝ) :
    (∃ φ : Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M,
      navierIDEBallOp f k M hf hbound hk φ = φ ∧
        EqOn u (navierGreenOp (extendUnit φ.1)) (Icc 0 1)) ↔
      IsFourthOrderNavierIDESol f k u ∧
        ∀ x ∈ Icc (0 : ℝ) 1,
          |u x| ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M := by
  constructor
  · rintro ⟨φ, hfix, hEq⟩
    have hφ_bd : ∀ s ∈ Icc (0 : ℝ) 1, |extendUnit φ.1 s| ≤ M := fun s hs ↦ by
      rw [extendUnit_of_mem φ.1 hs]
      exact (φ.1.norm_coe_le_norm ⟨s, hs⟩).trans (mem_closedBall_zero_iff.mp φ.2)
    have hψ : ContinuousOn (extendUnit φ.1) (Icc 0 1) := (continuous_extendUnit φ.1).continuousOn
    refine ⟨isFourthOrderNavierIDESol_congr hEq <| isFourthOrderNavierIDESol_of_eqOn_green
      fun x ↦ by rw [← navierIDEBallOp_apply f k M hf hbound hk φ x, hfix], fun x hx ↦ ?_⟩
    rw [hEq hx, derivWithin_congr hEq (hEq hx), derivWithin_navierGreenOp hψ hx]
    exact ⟨abs_navierGreenOp_le hψ hφ_bd hx, abs_navierGreenDerivOp_le hψ hφ_bd hx⟩
  · rintro ⟨hsol, hbd⟩
    have hu_cd := ((isFourthOrderNavierIDESol_iff f k u).mp hsol).1
    have hmem : ∀ x ∈ Icc (0 : ℝ) 1,
        (x, u x, derivWithin u (Icc 0 1) x, ∫ t in (0 : ℝ)..1, k x t * u t) ∈
          navierIDEDom M (kernelL1Sup k) := fun x hx ↦ by
      rw [mem_navierIDEDom_iff]
      have hker := abs_integral_kernel_mul_le hk hx hu_cd.continuousOn fun t ht ↦ (hbd t ht).1
      exact ⟨hx.1, hx.2, (hbd x hx).1, (hbd x hx).2, hker.trans_eq (by ring)⟩
    have hg_cont := hf.comp (continuousOn_rhs_map hk hu_cd) hmem
    obtain ⟨hfix, hu_eq⟩ := fixedPoint_eq_of_isFourthOrderNavierIDESol hsol hg_cont
    have hM_nn : 0 ≤ M := by linarith [(hbd 0 (left_mem_Icc.mpr zero_le_one)).1, abs_nonneg (u 0)]
    let φ₀ : C(Icc (0 : ℝ) 1, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hg_cont⟩
    refine ⟨⟨φ₀, mem_closedBall_zero_iff.mpr ((ContinuousMap.norm_le φ₀ hM_nn).mpr fun x ↦
      hbound _ (hmem x.1 x.2))⟩, ?_, hu_eq⟩
    ext x; rw [navierIDEBallOp_apply]; exact hfix x

/-- Forward direction of Lemma 2.1 for `ODE.navierIDEBallOp`. -/
theorem isFourthOrderNavierIDESol_of_navierIDEBallOp_fixedPoint
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hbound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {φ : Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M}
    (hfix : navierIDEBallOp f k M hf hbound hk φ = φ) :
    IsFourthOrderNavierIDESol f k (navierGreenOp (extendUnit φ.1)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        |navierGreenOp (extendUnit φ.1) x| ≤ (5 / 384 : ℝ) * M ∧
          |derivWithin (navierGreenOp (extendUnit φ.1)) (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M :=
  (lemma_fixedPoint_ball_iff hf hbound hk _).mp ⟨φ, hfix, eqOn_refl _ _⟩

/-- **Lemma 2.1 (cone-restricted form)**: fixed points of `ODE.navierIDEConeOp` on
`ODE.navierPosCone M` correspond via `u = ODE.navierGreenOp (ODE.extendUnit φ.1)` to nonnegative
solutions of the fourth-order Navier IDE satisfying `0 ≤ u ≤ (5 / 384) * M` and
`|u'| ≤ (1 / 24) * M` on `[0, 1]`. -/
theorem lemma_fixedPoint_cone_iff
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEPosDom M (kernelL1Sup k)))
    (hbound : ∀ p ∈ navierIDEPosDom M (kernelL1Sup k),
      0 ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ f p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ M)
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (u : ℝ → ℝ) :
    (∃ φ : navierPosCone M,
      navierIDEConeOp f k M hf hbound hk φ = φ ∧
        EqOn u (navierGreenOp (extendUnit φ.1)) (Icc 0 1)) ↔
      IsFourthOrderNavierIDESol f k u ∧
        ∀ x ∈ Icc (0 : ℝ) 1,
          0 ≤ u x ∧ u x ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M := by
  constructor
  · rintro ⟨φ, hfix, hEq⟩
    have hφ_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ extendUnit φ.1 s := fun s hs ↦ by
      rw [extendUnit_of_mem φ.1 hs]; exact (φ.2 ⟨s, hs⟩).1
    have hφ_bd : ∀ s ∈ Icc (0 : ℝ) 1, |extendUnit φ.1 s| ≤ M := fun s hs ↦ by
      rw [extendUnit_of_mem φ.1 hs, abs_of_nonneg (φ.2 ⟨s, hs⟩).1]; exact (φ.2 ⟨s, hs⟩).2
    have hψ : ContinuousOn (extendUnit φ.1) (Icc 0 1) := (continuous_extendUnit φ.1).continuousOn
    refine ⟨isFourthOrderNavierIDESol_congr hEq <| isFourthOrderNavierIDESol_of_eqOn_green
      fun x ↦ by rw [← navierIDEConeOp_apply f k M hf hbound hk φ x, hfix], fun x hx ↦ ?_⟩
    have hu_nn : 0 ≤ navierGreenOp (extendUnit φ.1) x := by
      rw [navierGreenOp_apply]
      exact intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
        mul_nonneg (navierGreen0_nonneg hx hs) (hφ_nn s hs)
    rw [hEq hx, derivWithin_congr hEq (hEq hx), derivWithin_navierGreenOp hψ hx]
    exact ⟨hu_nn, (abs_le.mp (abs_navierGreenOp_le hψ hφ_bd hx)).2,
      abs_navierGreenDerivOp_le hψ hφ_bd hx⟩
  · rintro ⟨hsol, hbd⟩
    have hu_cd := ((isFourthOrderNavierIDESol_iff f k u).mp hsol).1
    have hmem : ∀ x ∈ Icc (0 : ℝ) 1,
        (x, u x, derivWithin u (Icc 0 1) x, ∫ t in (0 : ℝ)..1, k x t * u t) ∈
          navierIDEPosDom M (kernelL1Sup k) := fun x hx ↦ by
      rw [mem_navierIDEPosDom_iff]
      have hker := abs_integral_kernel_mul_le hk hx hu_cd.continuousOn fun t ht ↦ by
        rw [abs_of_nonneg (hbd t ht).1]; exact (hbd t ht).2.1
      exact ⟨hx.1, hx.2, (hbd x hx).1, (hbd x hx).2.1, (hbd x hx).2.2, hker.trans_eq (by ring)⟩
    have hg_cont := hf.comp (continuousOn_rhs_map hk hu_cd) hmem
    obtain ⟨hfix, hu_eq⟩ := fixedPoint_eq_of_isFourthOrderNavierIDESol hsol hg_cont
    let φ₀ : C(Icc (0 : ℝ) 1, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hg_cont⟩
    refine ⟨⟨φ₀, (mem_navierPosCone_iff M φ₀).mpr fun x ↦ hbound _ (hmem x.1 x.2)⟩, ?_, hu_eq⟩
    ext x; rw [navierIDEConeOp_apply]; exact hfix x

/-- Forward direction of Lemma 2.1 for `ODE.navierIDEConeOp`. -/
theorem isFourthOrderNavierIDESol_of_navierIDEConeOp_fixedPoint
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEPosDom M (kernelL1Sup k)))
    (hbound : ∀ p ∈ navierIDEPosDom M (kernelL1Sup k),
      0 ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ f p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ M)
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {φ : navierPosCone M} (hfix : navierIDEConeOp f k M hf hbound hk φ = φ) :
    IsFourthOrderNavierIDESol f k (navierGreenOp (extendUnit φ.1)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        0 ≤ navierGreenOp (extendUnit φ.1) x ∧
          navierGreenOp (extendUnit φ.1) x ≤ (5 / 384 : ℝ) * M ∧
          |derivWithin (navierGreenOp (extendUnit φ.1)) (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M :=
  (lemma_fixedPoint_cone_iff hf hbound hk _).mp ⟨φ, hfix, eqOn_refl _ _⟩

end Lemma21

/-! ### 3. Contraction Lemma and Theorem 1 (Existence and Uniqueness) -/

section Theorem1

private lemma contractingWith_of_navierIDERawOp {α : Type*} [MetricSpace α]
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {L₀ L₁ L₂ : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hq : L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) +
      L₂ * (5 / 384 : ℝ) * kernelL1Sup k < 1)
    (coeFun : α → C(Icc (0 : ℝ) 1, ℝ)) (hdist : ∀ a b : α, dist a b = dist (coeFun a) (coeFun b))
    (T : α → α) (hT : ∀ φ x, (coeFun (T φ)) x = navierIDERawOp f k (extendUnit (coeFun φ)) x.1)
    (hdiff : ∀ a b (x : Icc (0 : ℝ) 1),
      |navierIDERawOp f k (extendUnit (coeFun a)) x.1 -
          navierIDERawOp f k (extendUnit (coeFun b)) x.1| ≤
        L₀ * |navierGreenOp (extendUnit (coeFun a)) x.1 -
          navierGreenOp (extendUnit (coeFun b)) x.1| +
        L₁ * |navierGreenDerivOp (extendUnit (coeFun a)) x.1 -
          navierGreenDerivOp (extendUnit (coeFun b)) x.1| +
        L₂ * |(∫ t in (0 : ℝ)..1, k x.1 t * navierGreenOp (extendUnit (coeFun a)) t) -
          (∫ t in (0 : ℝ)..1, k x.1 t * navierGreenOp (extendUnit (coeFun b)) t)|) :
    ContractingWith
      ⟨L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) + L₂ * (5 / 384 : ℝ) * kernelL1Sup k,
        add_nonneg (add_nonneg (mul_nonneg hL₀ (by norm_num)) (mul_nonneg hL₁ (by norm_num)))
          (mul_nonneg (mul_nonneg hL₂ (by norm_num)) (kernelL1Sup_nonneg k))⟩ T := by
  let qNN : ℝ≥0 := ⟨L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) +
    L₂ * (5 / 384 : ℝ) * kernelL1Sup k,
    add_nonneg (add_nonneg (mul_nonneg hL₀ (by norm_num)) (mul_nonneg hL₁ (by norm_num)))
      (mul_nonneg (mul_nonneg hL₂ (by norm_num)) (kernelL1Sup_nonneg k))⟩
  refine ⟨hq, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [hdist (T a) (T b), hdist a b, ContinuousMap.dist_le (mul_nonneg qNN.coe_nonneg dist_nonneg)]
  intro x
  rw [Real.dist_eq, hT a x, hT b x]
  let φ₁ := coeFun a; let φ₂ := coeFun b
  let δ : ℝ → ℝ := fun s ↦ extendUnit φ₁ s - extendUnit φ₂ s
  have hψ₁ : ContinuousOn (extendUnit φ₁) (Icc 0 1) := (continuous_extendUnit φ₁).continuousOn
  have hψ₂ : ContinuousOn (extendUnit φ₂) (Icc 0 1) := (continuous_extendUnit φ₂).continuousOn
  have hδ : ContinuousOn δ (Icc 0 1) := hψ₁.sub hψ₂
  have hδ_bd : ∀ s ∈ Icc (0 : ℝ) 1, |δ s| ≤ dist φ₁ φ₂ := fun s hs ↦ by
    dsimp only [δ]; rw [extendUnit_of_mem φ₁ hs, extendUnit_of_mem φ₂ hs, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (f := φ₁) (g := φ₂) ⟨s, hs⟩
  have hi₁ : IntervalIntegrable (extendUnit φ₁) volume 0 1 :=
    hψ₁.intervalIntegrable_of_Icc zero_le_one
  have hi₂ : IntervalIntegrable (extendUnit φ₂) volume 0 1 :=
    hψ₂.intervalIntegrable_of_Icc zero_le_one
  have hu_le : |navierGreenOp (extendUnit φ₁) x.1 - navierGreenOp (extendUnit φ₂) x.1| ≤
      (5 / 384 : ℝ) * dist φ₁ φ₂ := by
    rw [← navierGreenOp_sub hi₁ hi₂ x.1]; exact abs_navierGreenOp_le hδ hδ_bd x.2
  have hv_le : |navierGreenDerivOp (extendUnit φ₁) x.1 -
      navierGreenDerivOp (extendUnit φ₂) x.1| ≤ (1 / 24 : ℝ) * dist φ₁ φ₂ := by
    rw [← navierGreenDerivOp_sub hi₁ hi₂ x.1]; exact abs_navierGreenDerivOp_le hδ hδ_bd x.2
  have hz_le : |(∫ t in (0 : ℝ)..1, k x.1 t * navierGreenOp (extendUnit φ₁) t) -
      (∫ t in (0 : ℝ)..1, k x.1 t * navierGreenOp (extendUnit φ₂) t)| ≤
      (5 / 384 : ℝ) * kernelL1Sup k * dist φ₁ φ₂ := by
    have hk_x : ContinuousOn (k x.1) (Icc 0 1) :=
      hk.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨x.2, ht⟩
    have hg₁ : IntervalIntegrable (fun t ↦ k x.1 t * navierGreenOp (extendUnit φ₁) t)
        volume 0 1 :=
      (hk_x.mul (continuousOn_navierGreenOp hψ₁)).intervalIntegrable_of_Icc zero_le_one
    have hg₂ : IntervalIntegrable (fun t ↦ k x.1 t * navierGreenOp (extendUnit φ₂) t)
        volume 0 1 :=
      (hk_x.mul (continuousOn_navierGreenOp hψ₂)).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_sub hg₁ hg₂]
    have heq : ∫ t in (0 : ℝ)..1, (k x.1 t * navierGreenOp (extendUnit φ₁) t -
        k x.1 t * navierGreenOp (extendUnit φ₂) t) =
        ∫ t in (0 : ℝ)..1, k x.1 t * navierGreenOp δ t :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [← mul_sub, ← navierGreenOp_sub hi₁ hi₂ t]
    rw [heq]
    exact (abs_integral_kernel_mul_le hk x.2 (continuousOn_navierGreenOp hδ)
      fun t ht ↦ abs_navierGreenOp_le hδ hδ_bd ht).trans_eq (by ring)
  calc |navierIDERawOp f k (extendUnit φ₁) x.1 - navierIDERawOp f k (extendUnit φ₂) x.1|
      ≤ L₀ * |navierGreenOp (extendUnit φ₁) x.1 - navierGreenOp (extendUnit φ₂) x.1| +
          L₁ * |navierGreenDerivOp (extendUnit φ₁) x.1 -
            navierGreenDerivOp (extendUnit φ₂) x.1| +
          L₂ * |(∫ t in (0 : ℝ)..1, k x.1 t * navierGreenOp (extendUnit φ₁) t) -
            (∫ t in (0 : ℝ)..1, k x.1 t * navierGreenOp (extendUnit φ₂) t)| := hdiff a b x
    _ ≤ L₀ * ((5 / 384 : ℝ) * dist φ₁ φ₂) + L₁ * ((1 / 24 : ℝ) * dist φ₁ φ₂) +
          L₂ * ((5 / 384 : ℝ) * kernelL1Sup k * dist φ₁ φ₂) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu_le hL₀)
          (mul_le_mul_of_nonneg_left hv_le hL₁)) (mul_le_mul_of_nonneg_left hz_le hL₂)
    _ = (qNN : ℝ) * dist φ₁ φ₂ := by
        change _ = (L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) +
          L₂ * (5 / 384 : ℝ) * kernelL1Sup k) * dist φ₁ φ₂
        ring

private lemma navierGreenOp_mem_dom_of_ball {k : ℝ → ℝ → ℝ} {M : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (φ : Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) (x : Icc (0 : ℝ) 1) :
    (x.1, navierGreenOp (extendUnit φ.1) x.1, navierGreenDerivOp (extendUnit φ.1) x.1,
      ∫ t in (0 : ℝ)..1, k x.1 t * navierGreenOp (extendUnit φ.1) t) ∈
      navierIDEDom M (kernelL1Sup k) :=
  navierGreenOp_mem_navierIDEDom hk (continuous_extendUnit φ.1).continuousOn
    (fun s hs ↦ by
      rw [extendUnit_of_mem φ.1 hs]
      exact (φ.1.norm_coe_le_norm ⟨s, hs⟩).trans (mem_closedBall_zero_iff.mp φ.2)) x.2

/-- Contraction property of `ODE.navierIDEBallOp` on `Metric.closedBall 0 M`. -/
theorem navierIDEBallOp_contracting
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M L₀ L₁ L₂ : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hf_lip : ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
      (x, u₁, v₁, z₁) ∈ navierIDEDom M (kernelL1Sup k) →
      (x, u₂, v₂, z₂) ∈ navierIDEDom M (kernelL1Sup k) →
      |f x u₂ v₂ z₂ - f x u₁ v₁ z₁| ≤ L₀ * |u₂ - u₁| + L₁ * |v₂ - v₁| + L₂ * |z₂ - z₁|)
    (hq : L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) +
      L₂ * (5 / 384 : ℝ) * kernelL1Sup k < 1) :
    ContractingWith
      ⟨L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) + L₂ * (5 / 384 : ℝ) * kernelL1Sup k,
        add_nonneg (add_nonneg (mul_nonneg hL₀ (by norm_num)) (mul_nonneg hL₁ (by norm_num)))
          (mul_nonneg (mul_nonneg hL₂ (by norm_num)) (kernelL1Sup_nonneg k))⟩
      (navierIDEBallOp f k M hf_cont hf_bound hk) :=
  contractingWith_of_navierIDERawOp hk hL₀ hL₁ hL₂ hq Subtype.val (fun _ _ ↦ rfl)
    (navierIDEBallOp f k M hf_cont hf_bound hk)
    (fun φ x ↦ navierIDEBallOp_apply f k M hf_cont hf_bound hk φ x) fun a b x ↦ by
      rw [navierIDERawOp_def, navierIDERawOp_def]
      exact hf_lip x.1 _ _ _ _ _ _ (navierGreenOp_mem_dom_of_ball hk b x)
        (navierGreenOp_mem_dom_of_ball hk a x)

section

variable {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M L₀ L₁ L₂ : ℝ}
  (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
  (hM : 0 ≤ M) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
  (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
    (navierIDEDom M (kernelL1Sup k)))
  (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
  (hf_lip : ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
    (x, u₁, v₁, z₁) ∈ navierIDEDom M (kernelL1Sup k) →
    (x, u₂, v₂, z₂) ∈ navierIDEDom M (kernelL1Sup k) →
    |f x u₂ v₂ z₂ - f x u₁ v₁ z₁| ≤ L₀ * |u₂ - u₁| + L₁ * |v₂ - v₁| + L₂ * |z₂ - z₁|)
  (hq : L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) +
    L₂ * (5 / 384 : ℝ) * kernelL1Sup k < 1)

/-- Canonical unique solution constructed from the Banach fixed point of
`Papers.arxiv_2012_11351.navierIDEBallOp`. -/
@[expose] noncomputable def navierIDESolution : ℝ → ℝ :=
  let _ : Nonempty (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
    ⟨⟨0, Metric.mem_closedBall_self hM⟩⟩
  let _ : CompleteSpace (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
    Metric.isClosed_closedBall.isComplete.completeSpace_coe
  navierGreenOp (extendUnit
    ((navierIDEBallOp_contracting hk hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq).fixedPoint _).1)

/-- Definitional formula for `ODE.navierIDESolution`. -/
theorem navierIDESolution_def :
    let _ : Nonempty (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
      ⟨⟨0, Metric.mem_closedBall_self hM⟩⟩
    let _ : CompleteSpace (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
      Metric.isClosed_closedBall.isComplete.completeSpace_coe
    navierIDESolution hk hM hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq =
      navierGreenOp (extendUnit
        ((navierIDEBallOp_contracting hk hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq).fixedPoint _).1) :=
  rfl

private lemma navierIDESolution_props :
    IsFourthOrderNavierIDESol f k
        (navierIDESolution hk hM hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        |navierIDESolution hk hM hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq x| ≤ (5 / 384 : ℝ) * M ∧
          |derivWithin (navierIDESolution hk hM hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq)
            (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M := by
  let _ : Nonempty (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
    ⟨⟨0, Metric.mem_closedBall_self hM⟩⟩
  let _ : CompleteSpace (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
    Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have hcontract := navierIDEBallOp_contracting hk hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq
  rw [navierIDESolution_def]
  exact isFourthOrderNavierIDESol_of_navierIDEBallOp_fixedPoint hf_cont hf_bound hk
    hcontract.fixedPoint_isFixedPt

/-- `ODE.navierIDESolution` satisfies `ODE.IsFourthOrderNavierIDESol f k`. -/
theorem navierIDESolution_isSol :
    IsFourthOrderNavierIDESol f k
      (navierIDESolution hk hM hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq) :=
  (navierIDESolution_props hk hM hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq).1

/-- A priori solution and derivative bounds for `ODE.navierIDESolution`. -/
theorem navierIDESolution_bounds :
    let u := navierIDESolution hk hM hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq
    ∀ x ∈ Icc (0 : ℝ) 1,
      |u x| ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M :=
  (navierIDESolution_props hk hM hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq).2

/-- Any solution within the `M`-box bounds agrees with `ODE.navierIDESolution` on `[0, 1]`. -/
theorem navierIDESolution_unique {u : ℝ → ℝ} (hsol : IsFourthOrderNavierIDESol f k u)
    (hbd : ∀ x ∈ Icc (0 : ℝ) 1,
      |u x| ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) :
    EqOn u (navierIDESolution hk hM hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq) (Icc 0 1) := by
  let _ : Nonempty (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
    ⟨⟨0, Metric.mem_closedBall_self hM⟩⟩
  let _ : CompleteSpace (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
    Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have hcontract := navierIDEBallOp_contracting hk hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq
  obtain ⟨φ, hfix, hEq⟩ := (lemma_fixedPoint_ball_iff hf_cont hf_bound hk u).mpr ⟨hsol, hbd⟩
  rw [navierIDESolution_def, ← hcontract.fixedPoint_unique hfix]
  exact hEq

end

/-- **Theorem 1 (existence and uniqueness, sharp same-`x` Lipschitz form)**: under continuity,
bound `|f| ≤ M`, same-`x` Lipschitz condition on `ODE.navierIDEDom M (ODE.kernelL1Sup k)`, and
contraction condition `L₀ * (5 / 384) + L₁ * (1 / 24) + L₂ * (5 / 384) * kernelL1Sup k < 1`, the
fourth-order Navier IDE admits a solution satisfying the box bounds, unique on `[0, 1]`. -/
theorem thm1_existence_uniqueness
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M L₀ L₁ L₂ : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hM : 0 < M) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hf_lip : ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
      (x, u₁, v₁, z₁) ∈ navierIDEDom M (kernelL1Sup k) →
      (x, u₂, v₂, z₂) ∈ navierIDEDom M (kernelL1Sup k) →
      |f x u₂ v₂ z₂ - f x u₁ v₁ z₁| ≤ L₀ * |u₂ - u₁| + L₁ * |v₂ - v₁| + L₂ * |z₂ - z₁|)
    (hq : L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) +
      L₂ * (5 / 384 : ℝ) * kernelL1Sup k < 1) :
    (∃ u : ℝ → ℝ, IsFourthOrderNavierIDESol f k u ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        |u x| ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) ∧
    (∀ u₁ u₂ : ℝ → ℝ, IsFourthOrderNavierIDESol f k u₁ →
      (∀ x ∈ Icc (0 : ℝ) 1,
        |u₁ x| ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u₁ (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) →
      IsFourthOrderNavierIDESol f k u₂ →
      (∀ x ∈ Icc (0 : ℝ) 1,
        |u₂ x| ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u₂ (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) →
      EqOn u₁ u₂ (Icc 0 1)) :=
  ⟨⟨navierIDESolution hk hM.le hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq,
    navierIDESolution_isSol hk hM.le hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq,
    navierIDESolution_bounds hk hM.le hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq⟩,
    fun _ _ hs₁ hb₁ hs₂ hb₂ _ hx ↦
      (navierIDESolution_unique hk hM.le hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq hs₁ hb₁ hx).trans
        (navierIDESolution_unique hk hM.le hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq hs₂ hb₂ hx).symm⟩

/-- **Theorem 1 (literal printed distinct-`x` Lipschitz corollary)**. -/
theorem thm1_existence_uniqueness_jointLip
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M L₀ L₁ L₂ : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hM : 0 < M) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hf_lip : ∀ p₁ p₂ : ℝ × ℝ × ℝ × ℝ,
      p₁ ∈ navierIDEDom M (kernelL1Sup k) → p₂ ∈ navierIDEDom M (kernelL1Sup k) →
      |f p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2 - f p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2| ≤
        L₀ * |p₂.2.1 - p₁.2.1| + L₁ * |p₂.2.2.1 - p₁.2.2.1| + L₂ * |p₂.2.2.2 - p₁.2.2.2|)
    (hq : L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) +
      L₂ * (5 / 384 : ℝ) * kernelL1Sup k < 1) :
    (∃ u : ℝ → ℝ, IsFourthOrderNavierIDESol f k u ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        |u x| ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) ∧
    (∀ u₁ u₂ : ℝ → ℝ, IsFourthOrderNavierIDESol f k u₁ →
      (∀ x ∈ Icc (0 : ℝ) 1,
        |u₁ x| ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u₁ (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) →
      IsFourthOrderNavierIDESol f k u₂ →
      (∀ x ∈ Icc (0 : ℝ) 1,
        |u₂ x| ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u₂ (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) →
      EqOn u₁ u₂ (Icc 0 1)) :=
  thm1_existence_uniqueness hk hM hL₀ hL₁ hL₂ hf_cont hf_bound
    (fun x u₁ v₁ z₁ u₂ v₂ z₂ h₁ h₂ ↦ hf_lip (x, u₁, v₁, z₁) (x, u₂, v₂, z₂) h₁ h₂) hq

end Theorem1

/-! ### 4. Theorem 2: Positivity of Solution and Concrete Witness -/

section Theorem2

private lemma navierGreenOp_mem_posDom_of_cone {k : ℝ → ℝ → ℝ} {M : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (φ : navierPosCone M) (x : Icc (0 : ℝ) 1) :
    (x.1, navierGreenOp (extendUnit φ.1) x.1, navierGreenDerivOp (extendUnit φ.1) x.1,
      ∫ t in (0 : ℝ)..1, k x.1 t * navierGreenOp (extendUnit φ.1) t) ∈
      navierIDEPosDom M (kernelL1Sup k) :=
  navierGreenOp_mem_navierIDEPosDom hk (continuous_extendUnit φ.1).continuousOn
    (fun s hs ↦ by rw [extendUnit_of_mem φ.1 hs]; exact (φ.2 ⟨s, hs⟩).1)
    (fun s hs ↦ by rw [extendUnit_of_mem φ.1 hs]; exact (φ.2 ⟨s, hs⟩).2) x.2

/-- Contraction property of `ODE.navierIDEConeOp` on `ODE.navierPosCone M`. -/
theorem navierIDEConeOp_contracting
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M L₀ L₁ L₂ : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEPosDom M (kernelL1Sup k)))
    (hf_bound : ∀ p ∈ navierIDEPosDom M (kernelL1Sup k),
      0 ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ f p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ M)
    (hf_lip : ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
      (x, u₁, v₁, z₁) ∈ navierIDEPosDom M (kernelL1Sup k) →
      (x, u₂, v₂, z₂) ∈ navierIDEPosDom M (kernelL1Sup k) →
      |f x u₂ v₂ z₂ - f x u₁ v₁ z₁| ≤ L₀ * |u₂ - u₁| + L₁ * |v₂ - v₁| + L₂ * |z₂ - z₁|)
    (hq : L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) +
      L₂ * (5 / 384 : ℝ) * kernelL1Sup k < 1) :
    ContractingWith
      ⟨L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) + L₂ * (5 / 384 : ℝ) * kernelL1Sup k,
        add_nonneg (add_nonneg (mul_nonneg hL₀ (by norm_num)) (mul_nonneg hL₁ (by norm_num)))
          (mul_nonneg (mul_nonneg hL₂ (by norm_num)) (kernelL1Sup_nonneg k))⟩
      (navierIDEConeOp f k M hf_cont hf_bound hk) :=
  contractingWith_of_navierIDERawOp hk hL₀ hL₁ hL₂ hq Subtype.val (fun _ _ ↦ rfl)
    (navierIDEConeOp f k M hf_cont hf_bound hk)
    (fun φ x ↦ navierIDEConeOp_apply f k M hf_cont hf_bound hk φ x) fun a b x ↦ by
      rw [navierIDERawOp_def, navierIDERawOp_def]
      exact hf_lip x.1 _ _ _ _ _ _ (navierGreenOp_mem_posDom_of_cone hk b x)
        (navierGreenOp_mem_posDom_of_cone hk a x)

/-- **Theorem 2 (sharp contraction version)**: under continuity, `0 ≤ f ≤ M` on
`ODE.navierIDEPosDom M (ODE.kernelL1Sup k)`, nontriviality `∃ x ∈ [0, 1], f x 0 0 0 ≠ 0`,
same-`x` Lipschitz on `ODE.navierIDEPosDom`, and `L₀ * (5 / 384) + L₁ * (1 / 24) +
L₂ * (5 / 384) * kernelL1Sup k < 1`, there exists a solution `u` with `0 ≤ u ≤ (5 / 384) * M`,
`|u'| ≤ (1 / 24) * M`, strict interior positivity `0 < u x` on `(0, 1)`, and `EqOn` uniqueness
in the nonnegative bounded class. -/
theorem thm2_positivity_sharp
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M L₀ L₁ L₂ : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hM : 0 < M) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEPosDom M (kernelL1Sup k)))
    (hf_bound : ∀ p ∈ navierIDEPosDom M (kernelL1Sup k),
      0 ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ f p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ M)
    (hf_ne : ∃ x ∈ Icc (0 : ℝ) 1, f x 0 0 0 ≠ 0)
    (hf_lip : ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
      (x, u₁, v₁, z₁) ∈ navierIDEPosDom M (kernelL1Sup k) →
      (x, u₂, v₂, z₂) ∈ navierIDEPosDom M (kernelL1Sup k) →
      |f x u₂ v₂ z₂ - f x u₁ v₁ z₁| ≤ L₀ * |u₂ - u₁| + L₁ * |v₂ - v₁| + L₂ * |z₂ - z₁|)
    (hq : L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) +
      L₂ * (5 / 384 : ℝ) * kernelL1Sup k < 1) :
    (∃ u : ℝ → ℝ, IsFourthOrderNavierIDESol f k u ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        0 ≤ u x ∧ u x ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x)) ∧
    (∀ u₁ u₂ : ℝ → ℝ, IsFourthOrderNavierIDESol f k u₁ →
      (∀ x ∈ Icc (0 : ℝ) 1,
        0 ≤ u₁ x ∧ u₁ x ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u₁ (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) →
      IsFourthOrderNavierIDESol f k u₂ →
      (∀ x ∈ Icc (0 : ℝ) 1,
        0 ≤ u₂ x ∧ u₂ x ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u₂ (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) →
      EqOn u₁ u₂ (Icc 0 1)) := by
  let _ : Nonempty (navierPosCone M) := ⟨⟨0, fun _ ↦ ⟨le_rfl, hM.le⟩⟩⟩
  let _ : CompleteSpace (navierPosCone M) := (isComplete_navierPosCone M).completeSpace_coe
  have hcontract := navierIDEConeOp_contracting hk hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq
  let φ := hcontract.fixedPoint _
  have hfix : navierIDEConeOp f k M hf_cont hf_bound hk φ = φ := hcontract.fixedPoint_isFixedPt
  obtain ⟨hsol, hbd⟩ := isFourthOrderNavierIDESol_of_navierIDEConeOp_fixedPoint
    hf_cont hf_bound hk hfix
  have hpos_pt : ∃ s₀ ∈ Icc (0 : ℝ) 1, 0 < extendUnit φ.1 s₀ := by
    obtain ⟨x₀, hx₀, hfx₀⟩ := hf_ne; by_contra hall; push Not at hall
    have hzero : ∀ s ∈ Icc (0 : ℝ) 1, extendUnit φ.1 s = 0 := fun s hs ↦
      le_antisymm (hall s hs) (by rw [extendUnit_of_mem φ.1 hs]; exact (φ.2 ⟨s, hs⟩).1)
    have hg0 := (navierGreenOp_congr_Icc hzero x₀).trans (navierGreenOp_zero x₀)
    have hd0 := (navierGreenDerivOp_congr_Icc hzero x₀).trans (navierGreenDerivOp_zero x₀)
    have hint0 : ∫ t in (0 : ℝ)..1, k x₀ t * navierGreenOp (extendUnit φ.1) t = 0 := by
      rw [intervalIntegral.integral_congr fun t _ ↦ by
        rw [(navierGreenOp_congr_Icc hzero t).trans (navierGreenOp_zero t), mul_zero],
        intervalIntegral.integral_zero]
    have hval := congrArg (fun g : navierPosCone M ↦ g.1 ⟨x₀, hx₀⟩) hfix
    rw [navierIDEConeOp_apply, navierIDERawOp_def, hg0, hd0, hint0,
      ← extendUnit_of_mem φ.1 hx₀, hzero x₀ hx₀] at hval
    exact hfx₀ hval
  have hstrict : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < navierGreenOp (extendUnit φ.1) x := fun x hx ↦
    navierGreenOp_pos (continuous_extendUnit φ.1).continuousOn
      (fun s hs ↦ by rw [extendUnit_of_mem φ.1 hs]; exact (φ.2 ⟨s, hs⟩).1) hpos_pt hx
  refine ⟨⟨navierGreenOp (extendUnit φ.1), hsol, hbd, hstrict⟩, fun u₁ u₂ hs₁ hb₁ hs₂ hb₂ x hx ↦ ?_⟩
  obtain ⟨φ₁, hfix₁, hEq₁⟩ := (lemma_fixedPoint_cone_iff hf_cont hf_bound hk u₁).mpr ⟨hs₁, hb₁⟩
  obtain ⟨φ₂, hfix₂, hEq₂⟩ := (lemma_fixedPoint_cone_iff hf_cont hf_bound hk u₂).mpr ⟨hs₂, hb₂⟩
  have h12 : φ₁ = φ₂ := (hcontract.fixedPoint_unique hfix₁).trans
    (hcontract.fixedPoint_unique hfix₂).symm
  exact (hEq₁ hx).trans ((congrArg (fun ψ : navierPosCone M ↦
    navierGreenOp (extendUnit ψ.1) x) h12).trans (hEq₂ hx).symm)

/-- **Theorem 2 (exact printed statement `\label{thm2}`)**: under `0 ≤ f ≤ M`, nontriviality
at `0`, distinct-`x` Lipschitz on `ODE.navierIDEPosDom M (ODE.kernelL1Sup k)`, and
`L₀ * (5 / 384) + L₁ * (1 / 24) + L₂ * kernelL1Sup k < 1`, there exists a unique nonnegative
bounded solution on `[0, 1]`, and it is strictly positive on `(0, 1)`. -/
theorem thm2_positivity
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M L₀ L₁ L₂ : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hM : 0 < M) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEPosDom M (kernelL1Sup k)))
    (hf_bound : ∀ p ∈ navierIDEPosDom M (kernelL1Sup k),
      0 ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ f p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ M)
    (hf_ne : ∃ x ∈ Icc (0 : ℝ) 1, f x 0 0 0 ≠ 0)
    (hf_lip : ∀ p₁ p₂ : ℝ × ℝ × ℝ × ℝ,
      p₁ ∈ navierIDEPosDom M (kernelL1Sup k) → p₂ ∈ navierIDEPosDom M (kernelL1Sup k) →
      |f p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2 - f p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2| ≤
        L₀ * |p₂.2.1 - p₁.2.1| + L₁ * |p₂.2.2.1 - p₁.2.2.1| + L₂ * |p₂.2.2.2 - p₁.2.2.2|)
    (hq : L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) + L₂ * kernelL1Sup k < 1) :
    (∃ u : ℝ → ℝ, IsFourthOrderNavierIDESol f k u ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        0 ≤ u x ∧ u x ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x)) ∧
    (∀ u₁ u₂ : ℝ → ℝ, IsFourthOrderNavierIDESol f k u₁ →
      (∀ x ∈ Icc (0 : ℝ) 1,
        0 ≤ u₁ x ∧ u₁ x ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u₁ (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) →
      IsFourthOrderNavierIDESol f k u₂ →
      (∀ x ∈ Icc (0 : ℝ) 1,
        0 ≤ u₂ x ∧ u₂ x ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u₂ (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) →
      EqOn u₁ u₂ (Icc 0 1)) := by
  have hthird : L₂ * (5 / 384 : ℝ) * kernelL1Sup k ≤ L₂ * kernelL1Sup k := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (by norm_num)
      (kernelL1Sup_nonneg k)).trans_eq (one_mul _)) hL₂
  exact thm2_positivity_sharp hk hM hL₀ hL₁ hL₂ hf_cont hf_bound hf_ne
    (fun x u₁ v₁ z₁ u₂ v₂ z₂ h₁ h₂ ↦ hf_lip (x, u₁, v₁, z₁) (x, u₂, v₂, z₂) h₁ h₂) (by linarith)

/-- Concrete intended-domain witness verifying every hypothesis of `ODE.thm2_positivity`
simultaneously on the non-degenerate nonlinear problem `k(x, t) = x * t`,
`f(x, u, v, z) = 1 + u ^ 2 + z`, and `M = 2`. -/
theorem thm2_positive_witness :
    let k : ℝ → ℝ → ℝ := fun x t ↦ x * t
    let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun _x u _v z ↦ 1 + u ^ 2 + z
    let M : ℝ := 2
    ∃ u : ℝ → ℝ, IsFourthOrderNavierIDESol f k u ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        0 ≤ u x ∧ u x ≤ (5 / 384 : ℝ) * M ∧ |derivWithin u (Icc 0 1) x| ≤ (1 / 24 : ℝ) * M) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x) := by
  let k : ℝ → ℝ → ℝ := fun x t ↦ x * t
  let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun _x u _v z ↦ 1 + u ^ 2 + z
  have hk_cont : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (continuous_fst.mul continuous_snd).continuousOn
  have hint_t : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t * t / 2)
      (fun t _ ↦ (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2).congr_deriv (by ring))
      (continuous_id.intervalIntegrable 0 1)
    norm_num at hftc; exact hftc
  have hk_sup : kernelL1Sup k = 1 / 2 := by
    rw [kernelL1Sup_def]
    refine le_antisymm (Real.sSup_le ?_ (by norm_num)) ?_
    · rintro _ ⟨x, hx, rfl⟩
      have heq : ∫ t in (0 : ℝ)..1, |x * t| = x * (1 / 2 : ℝ) := by
        rw [intervalIntegral.integral_congr fun t ht ↦ abs_of_nonneg
          (mul_nonneg hx.1 (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht).1),
          intervalIntegral.integral_const_mul, hint_t]
      dsimp only [k]; rw [heq]; nlinarith [hx.2]
    · refine le_csSup (bddAbove_kernelL1Norm hk_cont) ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
      simpa [k, one_mul] using (intervalIntegral.integral_congr fun t ht ↦
        abs_of_nonneg (uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht).1).trans hint_t
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEPosDom 2 (kernelL1Sup k)) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ 1 + p.2.1 ^ 2 + p.2.2.2).continuousOn
  have hf_bound : ∀ p ∈ navierIDEPosDom 2 (kernelL1Sup k),
      0 ≤ f p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ f p.1 p.2.1 p.2.2.1 p.2.2.2 ≤ 2 := by
    rintro ⟨x, u, v, z⟩ hp
    rw [mem_navierIDEPosDom_iff, hk_sup] at hp
    rcases hp with ⟨_, _, hu0, hu1, _, hz⟩
    obtain ⟨hz0, hz1⟩ := abs_le.mp hz
    dsimp only [f]
    have hsq0 : 0 ≤ u ^ 2 := sq_nonneg u
    have hsq1 : u ^ 2 ≤ (5 / 192 : ℝ) ^ 2 := by nlinarith
    constructor <;> linarith
  have hf_ne : ∃ x ∈ Icc (0 : ℝ) 1, f x 0 0 0 ≠ 0 :=
    ⟨0, left_mem_Icc.mpr zero_le_one, by norm_num [f]⟩
  have hf_lip : ∀ p₁ p₂ : ℝ × ℝ × ℝ × ℝ,
      p₁ ∈ navierIDEPosDom 2 (kernelL1Sup k) → p₂ ∈ navierIDEPosDom 2 (kernelL1Sup k) →
      |f p₂.1 p₂.2.1 p₂.2.2.1 p₂.2.2.2 - f p₁.1 p₁.2.1 p₁.2.2.1 p₁.2.2.2| ≤
        (5 / 96 : ℝ) * |p₂.2.1 - p₁.2.1| + 0 * |p₂.2.2.1 - p₁.2.2.1| +
          1 * |p₂.2.2.2 - p₁.2.2.2| := by
    rintro ⟨_, u₁, v₁, z₁⟩ ⟨_, u₂, v₂, z₂⟩ hp₁ hp₂
    rw [mem_navierIDEPosDom_iff] at hp₁ hp₂; dsimp only [f]
    have hu_sum : |u₂ + u₁| ≤ 5 / 96 := by
      rw [abs_of_nonneg (add_nonneg hp₂.2.2.1 hp₁.2.2.1)]; linarith [hp₂.2.2.2.1, hp₁.2.2.2.1]
    calc |(1 + u₂ ^ 2 + z₂) - (1 + u₁ ^ 2 + z₁)|
        = |(u₂ + u₁) * (u₂ - u₁) + (z₂ - z₁)| := by ring_nf
      _ ≤ |u₂ + u₁| * |u₂ - u₁| + |z₂ - z₁| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ (5 / 96 : ℝ) * |u₂ - u₁| + 0 * |v₂ - v₁| + 1 * |z₂ - z₁| := by
          nlinarith [abs_nonneg (u₂ - u₁)]
  exact (thm2_positivity hk_cont (by norm_num) (by norm_num) le_rfl zero_le_one
    hf_cont hf_bound hf_ne hf_lip (by rw [hk_sup]; norm_num)).1

end Theorem2

/-! ### 5. Theorem 3: Convergence of the Continuous Iterative Method -/

section Theorem3

section

variable {f : ℝ → ℝ → ℝ → ℝ → ℝ} (k : ℝ → ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
  (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
    (navierIDEDom M (kernelL1Sup k)))
  (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)

/-- Initial continuous iterate `φ₀(x) = f(x, 0, 0, 0)` inside `Metric.closedBall 0 M`. -/
@[expose] noncomputable def navierIDEInitPhi : Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M :=
  have h0_mem : ∀ x ∈ Icc (0 : ℝ) 1, (x, 0, 0, 0) ∈ navierIDEDom M (kernelL1Sup k) := fun x hx ↦ by
    rw [mem_navierIDEDom_iff]
    refine ⟨hx.1, hx.2, ?_, ?_, ?_⟩ <;> · rw [abs_zero]; positivity [kernelL1Sup_nonneg k]
  have h0_cont := hf_cont.comp (continuousOn_id.prodMk (continuousOn_const.prodMk
    (continuousOn_const.prodMk continuousOn_const))) h0_mem
  let φ₀ : C(Icc (0 : ℝ) 1, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp h0_cont⟩
  ⟨φ₀, mem_closedBall_zero_iff.mpr ((ContinuousMap.norm_le φ₀ hM).mpr fun x ↦
    hf_bound _ (h0_mem x.1 x.2))⟩

/-- Definitional formula for `ODE.navierIDEInitPhi`. -/
theorem navierIDEInitPhi_def :
    ⇑(navierIDEInitPhi k M hM hf_cont hf_bound).1 = fun x : Icc (0 : ℝ) 1 ↦ f x.1 0 0 0 := rfl

@[simp, grind =] theorem navierIDEInitPhi_apply (x : Icc (0 : ℝ) 1) :
    (navierIDEInitPhi k M hM hf_cont hf_bound).1 x = f x.1 0 0 0 := rfl

end

/-- Bridge lemma: the continuous iterates `ODE.contIterPhi f k m` agree on `[0, 1]` with iterates
of `ODE.navierIDEBallOp` starting from `ODE.navierIDEInitPhi`. -/
theorem contIterPhi_eq_iterate
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (hM : 0 ≤ M)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    contIterPhi f k m x =
      ((navierIDEBallOp f k M hf_cont hf_bound hk)^[m]
        (navierIDEInitPhi k M hM hf_cont hf_bound)).1 ⟨x, hx⟩ := by
  induction m generalizing x with
  | zero => simp [contIterPhi_zero]
  | succ m ih =>
    let T := navierIDEBallOp f k M hf_cont hf_bound hk
    let φ₀ := navierIDEInitPhi k M hM hf_cont hf_bound
    have hEq : EqOn (contIterPhi f k m) (extendUnit (T^[m] φ₀).1) (Icc 0 1) := fun t ht ↦ by
      rw [extendUnit_of_mem _ ht]; exact ih ht
    have hu_eq : ∀ t, navierGreenOp (contIterPhi f k m) t =
        navierGreenOp (extendUnit (T^[m] φ₀).1) t := fun t ↦ navierGreenOp_congr_Icc hEq t
    have hd_eq := navierGreenDerivOp_congr_Icc hEq x
    have hz_eq : ∫ t in (0 : ℝ)..1, k x t * navierGreenOp (contIterPhi f k m) t =
        ∫ t in (0 : ℝ)..1, k x t * navierGreenOp (extendUnit (T^[m] φ₀).1) t :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [hu_eq t]
    rw [Function.iterate_succ_apply', navierIDEBallOp_apply, contIterPhi_succ, contIterU_def,
      contIterV_def, contIterZ_def, navierIDERawOp_def]
    simp only [contIterU_def]; rw [hu_eq x, hd_eq, hz_eq]

/-- **Theorem 3.1**: geometric convergence of the continuous iterative method Eq. (15)–Eq. (17)
to the unique solution `u = Papers.arxiv_2012_11351.navierIDESolution` on `[0, 1]`
with explicit error bounds in `C⁰([0, 1])` and `C¹([0, 1])`. -/
theorem thm3_contIter_convergence
    {f : ℝ → ℝ → ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ} {M L₀ L₁ L₂ : ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hM : 0 < M) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (navierIDEDom M (kernelL1Sup k)))
    (hf_bound : ∀ p ∈ navierIDEDom M (kernelL1Sup k), |f p.1 p.2.1 p.2.2.1 p.2.2.2| ≤ M)
    (hf_lip : ∀ x u₁ v₁ z₁ u₂ v₂ z₂,
      (x, u₁, v₁, z₁) ∈ navierIDEDom M (kernelL1Sup k) →
      (x, u₂, v₂, z₂) ∈ navierIDEDom M (kernelL1Sup k) →
      |f x u₂ v₂ z₂ - f x u₁ v₁ z₁| ≤ L₀ * |u₂ - u₁| + L₁ * |v₂ - v₁| + L₂ * |z₂ - z₁|)
    (hq : L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) +
      L₂ * (5 / 384 : ℝ) * kernelL1Sup k < 1)
    (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    let u := navierIDESolution hk hM.le hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq
    let q := L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) + L₂ * (5 / 384 : ℝ) * kernelL1Sup k
    let d := contIterRadius f k
    |contIterU f k m x - u x| ≤ (5 / 384 : ℝ) * contIterFactor q m * d ∧
      contIterV f k m x = derivWithin (contIterU f k m) (Icc 0 1) x ∧
      |derivWithin (contIterU f k m) (Icc 0 1) x - derivWithin u (Icc 0 1) x| ≤
        (1 / 24 : ℝ) * contIterFactor q m * d := by
  let _ : Nonempty (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
    ⟨⟨0, Metric.mem_closedBall_self hM.le⟩⟩
  let _ : CompleteSpace (Metric.closedBall (0 : C(Icc (0 : ℝ) 1, ℝ)) M) :=
    Metric.isClosed_closedBall.isComplete.completeSpace_coe
  let T := navierIDEBallOp f k M hf_cont hf_bound hk
  let φ₀ := navierIDEInitPhi k M hM.le hf_cont hf_bound
  have hcontract := navierIDEBallOp_contracting hk hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq
  let φ_fix := hcontract.fixedPoint T
  let q := L₀ * (5 / 384 : ℝ) + L₁ * (1 / 24 : ℝ) + L₂ * (5 / 384 : ℝ) * kernelL1Sup k
  have hiter_cont : ∀ n : ℕ, ContinuousOn (contIterPhi f k n) (Icc 0 1) := fun n ↦
    (continuous_extendUnit (T^[n] φ₀).1).continuousOn.congr fun t ht ↦ by
      rw [contIterPhi_eq_iterate hk hM.le hf_cont hf_bound n ht, extendUnit_of_mem _ ht]
  have hd_le : dist φ₀ (T φ₀) ≤ contIterRadius f k := by
    change dist φ₀.1 (T φ₀).1 ≤ contIterRadius f k
    rw [ContinuousMap.dist_le (contIterRadius_nonneg f k)]
    intro y
    rw [Real.dist_eq, abs_sub_comm, show (T φ₀).1 y = (T^[1] φ₀).1 y from rfl,
      ← contIterPhi_eq_iterate hk hM.le hf_cont hf_bound 1 y.2,
      show φ₀.1 y = (T^[0] φ₀).1 y from rfl,
      ← contIterPhi_eq_iterate hk hM.le hf_cont hf_bound 0 y.2]
    exact abs_contIterPhi_one_sub_zero_le (hiter_cont 0) (hiter_cont 1) y.2
  have hdist_iter : dist ((T^[m] φ₀).1) φ_fix.1 ≤ contIterFactor q m * contIterRadius f k := by
    have hap := hcontract.apriori_dist_iterate_fixedPoint_le φ₀ m
    change dist (T^[m] φ₀).1 φ_fix.1 ≤ dist φ₀ (T φ₀) * q ^ m / (1 - q) at hap
    refine hap.trans ?_; rw [contIterFactor_def]
    have hq1 : 0 < 1 - q := sub_pos.mpr hq
    have hq_nn : 0 ≤ q := add_nonneg (add_nonneg (mul_nonneg hL₀ (by norm_num))
      (mul_nonneg hL₁ (by norm_num))) (mul_nonneg (mul_nonneg hL₂ (by norm_num))
      (kernelL1Sup_nonneg k))
    calc dist φ₀ (T φ₀) * q ^ m / (1 - q)
        ≤ contIterRadius f k * q ^ m / (1 - q) := by gcongr
      _ = q ^ m / (1 - q) * contIterRadius f k := by ring
  let δ : ℝ → ℝ := fun s ↦ contIterPhi f k m s - extendUnit φ_fix.1 s
  have hδ_cont := (hiter_cont m).sub (continuous_extendUnit φ_fix.1).continuousOn
  have hδ_bd : ∀ s ∈ Icc (0 : ℝ) 1, |δ s| ≤ contIterFactor q m * contIterRadius f k := fun s hs ↦ by
    dsimp only [δ]
    rw [contIterPhi_eq_iterate hk hM.le hf_cont hf_bound m hs, extendUnit_of_mem φ_fix.1 hs,
      ← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (f := (T^[m] φ₀).1) (g := φ_fix.1)
      ⟨s, hs⟩).trans hdist_iter
  have hi_m : IntervalIntegrable (contIterPhi f k m) volume 0 1 :=
    (hiter_cont m).intervalIntegrable_of_Icc zero_le_one
  have hi_fix : IntervalIntegrable (extendUnit φ_fix.1) volume 0 1 :=
    (continuous_extendUnit φ_fix.1).continuousOn.intervalIntegrable_of_Icc zero_le_one
  have hu_eq : navierIDESolution hk hM.le hL₀ hL₁ hL₂ hf_cont hf_bound hf_lip hq =
      navierGreenOp (extendUnit φ_fix.1) := navierIDESolution_def _ _ _ _ _ _ _ _ _
  have hu_fun : contIterU f k m = navierGreenOp (contIterPhi f k m) := funext (contIterU_def f k m)
  have hv_eq : contIterV f k m x = derivWithin (contIterU f k m) (Icc 0 1) x := by
    rw [contIterV_def, hu_fun, derivWithin_navierGreenOp (hiter_cont m) hx]
  refine ⟨?_, hv_eq, ?_⟩
  · rw [hu_eq, contIterU_def, ← navierGreenOp_sub hi_m hi_fix x]
    exact (abs_navierGreenOp_le hδ_cont hδ_bd hx).trans_eq (by ring)
  · rw [← hv_eq, contIterV_def, hu_eq,
      derivWithin_navierGreenOp (continuous_extendUnit φ_fix.1).continuousOn hx,
      ← navierGreenDerivOp_sub hi_m hi_fix x]
    exact (abs_navierGreenDerivOp_le hδ_cont hδ_bd hx).trans_eq (by ring)

end Theorem3

end Papers.arxiv_2012_11351
